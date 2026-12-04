/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Topology.Baire.TransfiniteBorel
public import PaperLib.Topology.Baire.TransfiniteClasses

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Topology.Baire.CompleteMetrizable

/-!
# The Transfinite Lebesgue–Hausdorff–Jayne Theorem and Concrete Separation Witnesses

This module establishes the transfinite Lebesgue–Hausdorff–Jayne measurability characterization
identifying the Baire function classes $\mathcal{B}_\alpha(X, \mathbb{R})$ (`IsBaireClass α f`)
on arbitrary topological spaces `X` with the functions whose closed (respectively open) preimages
belong to `BaireZeroSet α` (respectively `BaireCozeroSet α`), together with its Borel
specialization on perfectly normal spaces and concrete separation witnesses on `ℝ`:

1. **Unconditional preimage measurability**: for any `[TopologicalSpace X]`, any `α : Ordinal.{0}`,
   and any `f : X → ℝ` with `IsBaireClass α f`, preimages of closed sets belong to
   `BaireZeroSet α` and preimages of open sets belong to `BaireCozeroSet α`. At level `1`, every
   `BaireZeroSet 1` set is unconditionally $G_\delta$, so preimages of closed subsets under
   `IsBaireClassOne` maps are unconditionally $G_\delta$.
2. **Tietze–Sierpiński uniform approximation and bounded sufficiency**: for `1 ≤ α` and any
   bounded `f : X → ℝ` (`|f x| ≤ C`) whose closed preimages lie in `BaireZeroSet α`, iterative
   Kuratowski–Srivastava separation constructs ambiguous sets `H n` in `BaireAmbiguousSet α`
   yielding uniform geometric series convergence `C * ∑ n, (2 / 3) ^ (n + 1) * (1 / 2 - 1_{H n})`
   to `f`, whence `IsBaireClass α f`.
3. **General unbounded Lebesgue–Hausdorff–Jayne characterization**: conjugating by `Real.arctan` and
   `Real.tan` via `IsBaireClass.comp_continuousOn_Ioo` removes boundedness completely, yielding the
   unconditional equivalences `IsBaireClass α f ↔ ∀ F, IsClosed F → BaireZeroSet α (f ⁻¹' F)` and
   `IsBaireClass α f ↔ ∀ U, IsOpen U → BaireCozeroSet α (f ⁻¹' U)`.
4. **Perfectly normal Borel specializations**: under `[PerfectlyNormalSpace X]`, `IsBaireClass α f`
   is equivalent to `IsBorelPi (α + 1)` preimages of closed sets (and `IsBorelSigma (α + 1)`
   preimages of open sets), and `_root_.IsBaireClassOne f` is equivalent to $G_\delta$ preimages
   of closed sets and $F_\sigma$ preimages of open sets.
5. **Concrete separation witnesses on `ℝ`**: `{0} ∈ 𝒜_1(ℝ) \ 𝒜_0(ℝ)` with
   `1_{0} ∈ ℬ_1(ℝ, ℝ) \ ℬ_0(ℝ, ℝ)`, and `ℚ ∈ 𝒜_2(ℝ) \ 𝒜_1(ℝ)` (specifically `ℚ ∈ CZ_1(ℝ) \ Z_1(ℝ)`
   by the Baire category theorem) with `1_ℚ ∈ ℬ_2(ℝ, ℝ) \ ℬ_1(ℝ, ℝ)`.

## Main results

* `TopologicalSpace.IsBaireClass.baireZeroSet_preimage`,
  `TopologicalSpace.IsBaireClass.baireCozeroSet_preimage`,
  `TopologicalSpace.BaireZeroSet.isGδ_of_one`,
  `TopologicalSpace.IsBaireClassOne.isGδ_preimage`: unconditional zero/cozero preimage
  measurability and level-$1$ $G_\delta$ preimages.
* `TopologicalSpace.exists_baireAmbiguousSet_tsum_of_bounded`,
  `TopologicalSpace.isBaireClass_of_forall_isClosed_baireZeroSet_of_bounded`: Tietze–Sierpiński
  uniform approximation and bounded sufficiency.
* `TopologicalSpace.isBaireClass_iff_forall_isClosed_baireZeroSet`,
  `TopologicalSpace.isBaireClass_iff_forall_isOpen_baireCozeroSet`: general unbounded
  Lebesgue–Hausdorff–Jayne characterization.
* `TopologicalSpace.isBaireClass_iff_forall_isClosed_isBorelPi_succ`,
  `TopologicalSpace.isBaireClass_iff_forall_isOpen_isBorelSigma_succ`,
  `TopologicalSpace.isBaireClassOne_iff_forall_isClosed_isGδ`,
  `TopologicalSpace.isBaireClassOne_iff_forall_isOpen_exists_isClosed_iUnion`: perfectly normal
  Borel specializations.
* `TopologicalSpace.baireAmbiguousSet_one_singleton_zero`,
  `TopologicalSpace.not_baireAmbiguousSet_zero_singleton_zero`,
  `TopologicalSpace.isBaireClass_one_indicator_singleton_zero`,
  `TopologicalSpace.not_isBaireClass_zero_indicator_singleton_zero`,
  `TopologicalSpace.baireCozeroSet_one_rat_range`,
  `TopologicalSpace.baireAmbiguousSet_two_rat_range`,
  `TopologicalSpace.not_baireZeroSet_one_rat_range`,
  `TopologicalSpace.not_baireAmbiguousSet_one_rat_range`,
  `TopologicalSpace.isBaireClass_two_indicator_rat_range`,
  `TopologicalSpace.not_isBaireClass_one_indicator_rat_range`: concrete separation witnesses on
  `ℝ`.

## References

* J. E. Jayne, *Space of Baire functions. I*, Ann. Inst. Fourier **24** (1974), no. 4, 47–76,
  `doi:10.5802/aif.531`.
* [A. S. Kechris, *Classical Descriptive Set Theory*][kechris1995] (1995), Springer-Verlag,
  New York, `doi:10.1007/978-1-4612-4190-4`, ISBN 0-387-94374-9, MR1321597.
* S. M. Srivastava, *A Course on Borel Sets*, Graduate Texts in Mathematics **180**,
  Springer-Verlag, New York (1998), `doi:10.1007/b98956`.
* [R. Engelking, *General Topology*][engelking1989] (1989), 2nd ed., Heldermann Verlag, Berlin,
  ISBN 3-88538-006-4, MR1039321.

## Tags

Baire class, Lebesgue-Hausdorff-Jayne theorem, Tietze-Sierpiński approximation, zero set,
perfectly normal space
-/

public section

open Filter Function Set
open scoped Topology

namespace TopologicalSpace

universe u

/-! ### 1. Unconditional closed/open preimage measurability and level-1 $G_\delta$ preimages -/

section PreimageMeasurability

variable {X : Type u} [TopologicalSpace X]

/-- **Unconditional closed-preimage measurability**: on an arbitrary topological space `X`, for
every ordinal `α : Ordinal.{0}` and every `f : X → ℝ` in `IsBaireClass α`, the preimage `f ⁻¹' F`
of any closed set `F : Set ℝ` belongs to `BaireZeroSet α`. -/
theorem IsBaireClass.baireZeroSet_preimage {α : Ordinal.{0}} {f : X → ℝ}
    (hf : IsBaireClass α f) {F : Set ℝ} (hF : IsClosed F) :
    BaireZeroSet α (f ⁻¹' F) := by
  have key : ∀ {γ : Ordinal.{0}} {φ : X → ℝ}, IsBaireClass γ φ →
      ∀ {F : Set ℝ}, IsClosed F → BaireZeroSet γ (φ ⁻¹' F) := by
    intro γ φ hφ
    induction hφ with
    | @zero φ hc =>
      intro F hF
      rcases eq_empty_or_nonempty F with rfl | hFne
      · simp
      · let ρ : C(X, ℝ) :=
          ⟨fun x ↦ Metric.infDist (φ x) F, (Metric.continuous_infDist_pt F).comp hc⟩
        refine BaireZeroSet.zero (f := ρ) ?_
        ext x
        exact hF.mem_iff_infDist_zero hFne
    | @pos γ hγ ξ g hξ _ φ hlim ih =>
      intro F hF
      -- Step 1: approximate `F` by open `1/(m+1)`-neighborhoods `V m`
      let V : ℕ → Set ℝ := fun m ↦ ⋃ z ∈ F, Metric.ball z (((m : ℝ) + 1)⁻¹)
      have hVo (m : ℕ) : IsOpen (V m) := isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball
      have hW (m k : ℕ) : BaireCozeroSet (ξ (m + k)) (g (m + k) ⁻¹' V m) := by
        rw [baireCozeroSet_iff, ← preimage_compl]
        exact ih (m + k) (hVo m).isClosed_compl
      -- Step 2: match `φ ⁻¹' F` with `⋂ m, ⋃ k, g (m + k) ⁻¹' V m`
      refine BaireZeroSet.pos hγ (fun m k ↦ ξ (m + k)) (fun m k ↦ g (m + k) ⁻¹' V m)
        (fun m k ↦ hξ (m + k)) hW ?_
      ext x
      simp only [mem_preimage, mem_iInter, mem_iUnion]
      refine ⟨fun hxF m ↦ ?_, fun hx ↦ ?_⟩
      · have hpos : (0 : ℝ) < ((m : ℝ) + 1)⁻¹ := by positivity
        obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hlim x) (((m : ℝ) + 1)⁻¹) hpos
        refine ⟨N, mem_iUnion₂.mpr ⟨φ x, hxF, ?_⟩⟩
        rw [Metric.mem_ball]
        exact hN (m + N) (Nat.le_add_left N m)
      · choose k hk using hx
        choose z hz using fun m ↦ mem_iUnion₂.mp (hk m)
        have hzF (m : ℕ) : z m ∈ F := (hz m).1
        have hzg (m : ℕ) : g (m + k m) x ∈ Metric.ball (z m) (((m : ℝ) + 1)⁻¹) := (hz m).2
        have hztend : Tendsto z atTop (𝓝 (φ x)) := by
          rw [Metric.tendsto_atTop]
          intro ε hε
          obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp (hlim x) (ε / 2) (half_pos hε)
          obtain ⟨N₂, hN₂⟩ := exists_nat_one_div_lt (half_pos hε)
          refine ⟨max N₁ N₂, fun m hm ↦ ?_⟩
          have hm₁ : N₁ ≤ m + k m := (le_max_left N₁ N₂).trans (hm.trans (Nat.le_add_right m _))
          have h1 : dist (g (m + k m) x) (φ x) < ε / 2 := hN₁ (m + k m) hm₁
          have h2 : dist (z m) (g (m + k m) x) < ((m : ℝ) + 1)⁻¹ := by
            simpa [Metric.mem_ball, dist_comm] using hzg m
          have hm₂ : (N₂ : ℝ) + 1 ≤ (m : ℝ) + 1 := by
            gcongr
            exact (le_max_right N₁ N₂).trans hm
          have h3 : ((m : ℝ) + 1)⁻¹ < ε / 2 :=
            (inv_anti₀ (by positivity) hm₂).trans_lt (by simpa [one_div] using hN₂)
          exact (dist_triangle (z m) (g (m + k m) x) (φ x)).trans_lt (by linarith)
        exact hF.mem_of_tendsto hztend (Eventually.of_forall hzF)
  exact key hf hF

/-- **Unconditional open-preimage measurability**: on an arbitrary topological space `X`, for every
ordinal `α : Ordinal.{0}` and every `f : X → ℝ` in `IsBaireClass α`, the preimage `f ⁻¹' U` of any
open set `U : Set ℝ` belongs to `BaireCozeroSet α`. -/
theorem IsBaireClass.baireCozeroSet_preimage {α : Ordinal.{0}} {f : X → ℝ}
    (hf : IsBaireClass α f) {U : Set ℝ} (hU : IsOpen U) :
    BaireCozeroSet α (f ⁻¹' U) := by
  rw [baireCozeroSet_iff, ← preimage_compl]
  exact hf.baireZeroSet_preimage hU.isClosed_compl

/-- Every set in `BaireZeroSet 1` is unconditionally a $G_\delta$ set on an arbitrary topological
space. -/
theorem BaireZeroSet.isGδ_of_one {s : Set X} (hs : BaireZeroSet 1 s) : IsGδ s := by
  rw [← zero_add (1 : Ordinal.{0})] at hs
  obtain ⟨E, hE, rfl⟩ := baireZeroSet_succ_iff.mp hs
  exact .iInter_of_isOpen fun m ↦ (hE m).isOpen

/-- On an arbitrary topological space `X`, the preimage of any closed set `F : Set ℝ` under a Baire
class one function `f : X → ℝ` is a $G_\delta$ subset of `X`. -/
theorem IsBaireClassOne.isGδ_preimage {f : X → ℝ} (hf : _root_.IsBaireClassOne f)
    {F : Set ℝ} (hF : IsClosed F) : IsGδ (f ⁻¹' F) :=
  ((isBaireClass_one_iff.mpr hf).baireZeroSet_preimage hF).isGδ_of_one

end PreimageMeasurability

/-! ### 2. Tietze–Sierpiński approximation and bounded sufficiency -/

section BoundedSufficiency

variable {X : Type u} [TopologicalSpace X]

omit [TopologicalSpace X] in
private lemma abs_half_sub_indicator_one (H : Set X) (x : X) :
    |1 / 2 - H.indicator (fun _ ↦ (1 : ℝ)) x| = 1 / 2 := by
  by_cases hx : x ∈ H
  · simp [hx]; norm_num
  · simp [hx]

omit [TopologicalSpace X] in
private lemma norm_tsum_step_le (H : Set X) (n : ℕ) (x : X) :
    ‖(2 / 3 : ℝ) ^ (n + 1) * (1 / 2 - H.indicator (fun _ ↦ (1 : ℝ)) x)‖ ≤ (2 / 3 : ℝ) ^ n := by
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity), abs_half_sub_indicator_one,
    pow_succ]
  have hpos : (0 : ℝ) ≤ (2 / 3 : ℝ) ^ n := by positivity
  linarith

private lemma tsum_step_exists {α : Ordinal.{0}} (hα : 1 ≤ α) (n : ℕ)
    (st : { r : X → ℝ // (∀ x, |r x| ≤ (2 / 3 : ℝ) ^ n) ∧
      (∀ F : Set ℝ, IsClosed F → BaireZeroSet α (r ⁻¹' F)) }) :
    ∃ (H : Set X) (st' : { r' : X → ℝ // (∀ x, |r' x| ≤ (2 / 3 : ℝ) ^ (n + 1)) ∧
      (∀ F : Set ℝ, IsClosed F → BaireZeroSet α (r' ⁻¹' F)) }),
      BaireAmbiguousSet α H ∧
      ∀ x, st'.1 x = st.1 x -
        (2 / 3 : ℝ) ^ (n + 1) * (1 / 2 - H.indicator (fun _ ↦ (1 : ℝ)) x) := by
  let r := st.1
  have hr_bdd := st.2.1
  have hr_pre := st.2.2
  let δ : ℝ := (1 / 3 : ℝ) * (2 / 3 : ℝ) ^ n
  have hdisj : Disjoint (Iic (-δ)) (Ici δ) :=
    disjoint_left.mpr fun y hy₁ hy₂ ↦ by
      have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
      linarith [mem_Iic.mp hy₁, mem_Ici.mp hy₂]
  have hM : BaireZeroSet α (r ⁻¹' Iic (-δ)) := hr_pre _ isClosed_Iic
  have hN : BaireZeroSet α (r ⁻¹' Ici δ) := hr_pre _ isClosed_Ici
  obtain ⟨H, hH, hMH, hNH⟩ := exists_baireAmbiguousSet_separating hα hM hN (hdisj.preimage r)
  let r' : X → ℝ :=
    fun x ↦ r x - (2 / 3 : ℝ) ^ (n + 1) * (1 / 2 - H.indicator (fun _ ↦ (1 : ℝ)) x)
  have hr'_mem {x : X} (hx : x ∈ H) : r' x = r x + δ := by
    simp only [r', indicator_of_mem hx, pow_succ, δ]
    ring
  have hr'_notMem {x : X} (hx : x ∉ H) : r' x = r x - δ := by
    simp only [r', indicator_of_notMem hx, pow_succ, δ]
    ring
  have hr'_bdd (x : X) : |r' x| ≤ (2 / 3 : ℝ) ^ (n + 1) := by
    by_cases hxH : x ∈ H
    · have hxN : x ∉ r ⁻¹' Ici δ := disjoint_right.mp hNH hxH
      have hrx_lt : r x < δ := lt_of_not_ge fun hge ↦ hxN hge
      have hrx_ge : -((2 / 3 : ℝ) ^ n) ≤ r x := (abs_le.mp (hr_bdd x)).1
      rw [hr'_mem hxH, abs_le, pow_succ]
      dsimp only [δ] at hrx_lt ⊢
      exact ⟨by linarith, by linarith⟩
    · have hxM : x ∉ r ⁻¹' Iic (-δ) := fun hx ↦ hxH (hMH hx)
      have hrx_gt : -δ < r x := lt_of_not_ge fun hle ↦ hxM hle
      have hrx_le : r x ≤ (2 / 3 : ℝ) ^ n := (abs_le.mp (hr_bdd x)).2
      rw [hr'_notMem hxH, abs_le, pow_succ]
      dsimp only [δ] at hrx_gt ⊢
      exact ⟨by linarith, by linarith⟩
  have hr'_pre (F : Set ℝ) (hF : IsClosed F) : BaireZeroSet α (r' ⁻¹' F) := by
    have heq : r' ⁻¹' F =
        (H ∩ r ⁻¹' ((fun y : ℝ ↦ y + δ) ⁻¹' F)) ∪
          (Hᶜ ∩ r ⁻¹' ((fun y : ℝ ↦ y - δ) ⁻¹' F)) := by
      ext x
      by_cases hxH : x ∈ H
      · simp [hxH, hr'_mem hxH]
      · simp [hxH, hr'_notMem hxH]
    rw [heq]
    exact (hH.1.inter (hr_pre _ (hF.preimage (continuous_id.add continuous_const)))).union
      (hH.compl.1.inter (hr_pre _ (hF.preimage (continuous_id.sub continuous_const))))
  exact ⟨H, ⟨r', hr'_bdd, hr'_pre⟩, hH, fun _ ↦ rfl⟩

private lemma exists_baireAmbiguousSet_tsum_unit {α : Ordinal.{0}} (hα : 1 ≤ α)
    {r₀ : X → ℝ} (hr₀_bdd : ∀ x, |r₀ x| ≤ 1)
    (hr₀ : ∀ F : Set ℝ, IsClosed F → BaireZeroSet α (r₀ ⁻¹' F)) :
    ∃ H : ℕ → Set X,
      (∀ n, BaireAmbiguousSet α (H n)) ∧
      TendstoUniformly
        (fun N x ↦ ∑ n ∈ Finset.range N,
          (2 / 3 : ℝ) ^ (n + 1) * (1 / 2 - (H n).indicator (fun _ ↦ (1 : ℝ)) x))
        r₀ atTop ∧
      ∀ x, r₀ x = ∑' n,
        (2 / 3 : ℝ) ^ (n + 1) * (1 / 2 - (H n).indicator (fun _ ↦ (1 : ℝ)) x) := by
  let State (n : ℕ) :=
    { r : X → ℝ // (∀ x, |r x| ≤ (2 / 3 : ℝ) ^ n) ∧
      (∀ F : Set ℝ, IsClosed F → BaireZeroSet α (r ⁻¹' F)) }
  let step : ∀ n, State n → Σ' H : Set X, State (n + 1) := fun n st ↦
    let ex := tsum_step_exists hα n st
    ⟨Classical.choose ex, Classical.choose (Classical.choose_spec ex)⟩
  have hstep_amb (n : ℕ) (st : State n) : BaireAmbiguousSet α (step n st).1 :=
    (Classical.choose_spec (Classical.choose_spec (tsum_step_exists hα n st))).1
  have hstep_eq (n : ℕ) (st : State n) (x : X) :
      (step n st).2.1 x = st.1 x -
        (2 / 3 : ℝ) ^ (n + 1) * (1 / 2 - (step n st).1.indicator (fun _ ↦ (1 : ℝ)) x) :=
    (Classical.choose_spec (Classical.choose_spec (tsum_step_exists hα n st))).2 x
  let st₀ : State 0 := ⟨r₀, fun x ↦ by simpa using hr₀_bdd x, hr₀⟩
  let stSeq : ∀ n : ℕ, State n := Nat.rec st₀ fun n st ↦ (step n st).2
  let H : ℕ → Set X := fun n ↦ (step n (stSeq n)).1
  let u : ℕ → X → ℝ :=
    fun n x ↦ (2 / 3 : ℝ) ^ (n + 1) * (1 / 2 - (H n).indicator (fun _ ↦ (1 : ℝ)) x)
  have hS_rem (N : ℕ) (x : X) : r₀ x - ∑ n ∈ Finset.range N, u n x = (stSeq N).1 x := by
    induction N with
    | zero => simp [stSeq, st₀]
    | succ N ih =>
      rw [Finset.sum_range_succ, sub_add_eq_sub_sub, ih]
      exact (hstep_eq N (stSeq N) x).symm
  have hpow_lim : Tendsto (fun N : ℕ ↦ (2 / 3 : ℝ) ^ N) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
  refine ⟨H, fun n ↦ hstep_amb n (stSeq n), ?_, fun x ↦ ?_⟩
  · rw [Metric.tendstoUniformly_iff]
    intro ε hε
    filter_upwards [hpow_lim.eventually (Iio_mem_nhds hε)] with N hN x
    rw [Real.dist_eq]
    change |r₀ x - ∑ n ∈ Finset.range N, u n x| < ε
    rw [hS_rem N x]
    exact ((stSeq N).2.1 x).trans_lt (mem_Iio.mp hN)
  · have hsum : Summable (fun n ↦ u n x) :=
      (summable_geometric_of_lt_one (by positivity) (by norm_num : (2 / 3 : ℝ) < 1)).of_norm_bounded
        (fun n ↦ norm_tsum_step_le (H n) n x)
    have hpart_tsum : Tendsto (fun N ↦ ∑ n ∈ Finset.range N, u n x) atTop (𝓝 (∑' n, u n x)) :=
      hsum.hasSum.tendsto_sum_nat
    have hpart_r₀ : Tendsto (fun N ↦ ∑ n ∈ Finset.range N, u n x) atTop (𝓝 (r₀ x)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hpow_lim.eventually (Iio_mem_nhds hε))
      refine ⟨N₀, fun N hN ↦ ?_⟩
      rw [Real.dist_eq, ← abs_neg, neg_sub, hS_rem N x]
      exact ((stSeq N).2.1 x).trans_lt (mem_Iio.mp (hN₀ N hN))
    exact (tendsto_nhds_unique hpart_tsum hpart_r₀).symm

/-- **Tietze–Sierpiński Uniform Approximation**: for every ordinal `1 ≤ α`, every `C ≥ 0`, and
every bounded function `f : X → ℝ` satisfying `∀ x, |f x| ≤ C` and
`∀ F, IsClosed F → BaireZeroSet α (f ⁻¹' F)`, there exists a sequence `(H n)` in
`BaireAmbiguousSet α` such that the series
`C * ∑' n, (2 / 3) ^ (n + 1) * (1 / 2 - (H n).indicator 1 x)` converges uniformly to `f`. -/
theorem exists_baireAmbiguousSet_tsum_of_bounded {α : Ordinal.{0}} (hα : 1 ≤ α)
    {f : X → ℝ} {C : ℝ} (hC : 0 ≤ C) (hf_bdd : ∀ x, |f x| ≤ C)
    (hf : ∀ F : Set ℝ, IsClosed F → BaireZeroSet α (f ⁻¹' F)) :
    ∃ H : ℕ → Set X,
      (∀ n, BaireAmbiguousSet α (H n)) ∧
      TendstoUniformly
        (fun N x ↦ C * ∑ n ∈ Finset.range N,
          (2 / 3 : ℝ) ^ (n + 1) * (1 / 2 - (H n).indicator (fun _ ↦ (1 : ℝ)) x))
        f atTop ∧
      ∀ x, f x = C * ∑' n,
        (2 / 3 : ℝ) ^ (n + 1) * (1 / 2 - (H n).indicator (fun _ ↦ (1 : ℝ)) x) := by
  rcases hC.eq_or_lt with rfl | hCpos
  · have hfx (x : X) : f x = 0 := abs_eq_zero.mp (le_antisymm (hf_bdd x) (abs_nonneg _))
    refine ⟨fun _ ↦ ∅, fun _ ↦ BaireAmbiguousSet.empty α, ?_, fun x ↦ by simp [hfx x]⟩
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    exact Eventually.of_forall fun N x ↦ by simpa [hfx x] using hε
  · let r₀ : X → ℝ := fun x ↦ C⁻¹ * f x
    have hr₀_bdd (x : X) : |r₀ x| ≤ 1 := by
      dsimp only [r₀]
      rw [abs_mul, abs_of_pos (inv_pos.mpr hCpos)]
      exact (mul_le_mul_of_nonneg_left (hf_bdd x) (inv_nonneg.mpr hCpos.le)).trans_eq
        (inv_mul_cancel₀ hCpos.ne')
    have hr₀_pre (F : Set ℝ) (hF : IsClosed F) : BaireZeroSet α (r₀ ⁻¹' F) :=
      hf _ (hF.preimage (continuous_const.mul continuous_id))
    obtain ⟨H, hH, hunif, htsum⟩ := exists_baireAmbiguousSet_tsum_unit hα hr₀_bdd hr₀_pre
    refine ⟨H, hH, ?_, fun x ↦ ?_⟩
    · rw [Metric.tendstoUniformly_iff] at hunif ⊢
      intro ε hε
      filter_upwards [hunif (ε / C) (div_pos hε hCpos)] with N hN x
      have hdist := hN x
      have hfx : C * r₀ x = f x := by
        dsimp only [r₀]
        rw [← mul_assoc, mul_inv_cancel₀ hCpos.ne', one_mul]
      rw [Real.dist_eq] at hdist ⊢
      rw [← hfx, ← mul_sub, abs_mul, abs_of_pos hCpos]
      exact (mul_lt_mul_of_pos_left hdist hCpos).trans_eq (mul_div_cancel₀ ε hCpos.ne')
    · rw [← htsum x]
      dsimp only [r₀]
      rw [← mul_assoc, mul_inv_cancel₀ hCpos.ne', one_mul]

/-- **Bounded sufficiency**: for every ordinal `α : Ordinal.{0}`, any bounded function `f : X → ℝ`
whose closed preimages lie in `BaireZeroSet α` belongs to `IsBaireClass α`. -/
theorem isBaireClass_of_forall_isClosed_baireZeroSet_of_bounded {α : Ordinal.{0}} {f : X → ℝ}
    (hf_bdd : ∃ M : ℝ, ∀ x, |f x| ≤ M)
    (hf : ∀ F : Set ℝ, IsClosed F → BaireZeroSet α (f ⁻¹' F)) :
    IsBaireClass α f := by
  rcases eq_or_ne α 0 with rfl | hα0
  · exact isBaireClass_zero_iff.mpr (continuous_iff_isClosed.mpr fun F hF ↦ (hf F hF).isClosed)
  · have hα1 : 1 ≤ α := Order.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr hα0)
    obtain ⟨M, hM⟩ := hf_bdd
    let C : ℝ := max M 0
    have hC : 0 ≤ C := le_max_right M 0
    have hC_bdd (x : X) : |f x| ≤ C := (hM x).trans (le_max_left M 0)
    obtain ⟨H, hH, -, htsum⟩ := exists_baireAmbiguousSet_tsum_of_bounded hα1 hC hC_bdd hf
    let g : ℕ → X → ℝ :=
      fun n x ↦ (2 / 3 : ℝ) ^ (n + 1) * (1 / 2 - (H n).indicator (fun _ ↦ (1 : ℝ)) x)
    have hg_class (n : ℕ) : IsBaireClass α (g n) :=
      (isBaireClass_const.sub ((hH n).isBaireClass_indicator_one hα1)).const_mul
        ((2 / 3 : ℝ) ^ (n + 1))
    have htsum_class : IsBaireClass α (fun x ↦ ∑' n, g n x) :=
      IsBaireClass.tsum_of_norm_le hg_class
        (summable_geometric_of_lt_one (by positivity) (by norm_num : (2 / 3 : ℝ) < 1))
        (fun n x ↦ norm_tsum_step_le (H n) n x)
    have hfeq : f = fun x ↦ C * ∑' n, g n x := funext htsum
    exact hfeq ▸ htsum_class.const_mul C

end BoundedSufficiency

/-! ### 3. General unbounded Lebesgue–Hausdorff–Jayne characterization -/

section UnboundedCharacterization

variable {X : Type u} [TopologicalSpace X]

/-- **Lebesgue–Hausdorff–Jayne Theorem (closed-preimage form)**: on an arbitrary topological space
`X` and for every ordinal `α : Ordinal.{0}`, a function `f : X → ℝ` (bounded or unbounded) belongs
to `IsBaireClass α` if and only if `f ⁻¹' F` belongs to `BaireZeroSet α` for every closed subset
`F : Set ℝ`. -/
theorem isBaireClass_iff_forall_isClosed_baireZeroSet {α : Ordinal.{0}} {f : X → ℝ} :
    IsBaireClass α f ↔ ∀ F : Set ℝ, IsClosed F → BaireZeroSet α (f ⁻¹' F) := by
  refine ⟨fun hf _ hF ↦ hf.baireZeroSet_preimage hF, fun hf ↦ ?_⟩
  let g : X → ℝ := Real.arctan ∘ f
  have hg_bdd : ∀ x, |g x| ≤ Real.pi / 2 := fun x ↦
    abs_le.mpr ⟨(Real.neg_pi_div_two_lt_arctan (f x)).le, (Real.arctan_lt_pi_div_two (f x)).le⟩
  have hg_pre (F : Set ℝ) (hF : IsClosed F) : BaireZeroSet α (g ⁻¹' F) :=
    hf (Real.arctan ⁻¹' F) (hF.preimage Real.continuous_arctan)
  have hg_class : IsBaireClass α g :=
    isBaireClass_of_forall_isClosed_baireZeroSet_of_bounded ⟨Real.pi / 2, hg_bdd⟩ hg_pre
  have hmem (x : X) : g x ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨Real.neg_pi_div_two_lt_arctan (f x), Real.arctan_lt_pi_div_two (f x)⟩
  have htan : IsBaireClass α (Real.tan ∘ g) :=
    hg_class.comp_continuousOn_Ioo Real.continuousOn_tan_Ioo hmem
  have hfeq : Real.tan ∘ g = f := funext fun x ↦ Real.tan_arctan (f x)
  exact hfeq ▸ htan

/-- **Lebesgue–Hausdorff–Jayne Theorem (open-preimage form)**: on an arbitrary topological space `X`
and for every ordinal `α : Ordinal.{0}`, a function `f : X → ℝ` (bounded or unbounded) belongs to
`IsBaireClass α` if and only if `f ⁻¹' U` belongs to `BaireCozeroSet α` for every open subset
`U : Set ℝ`. -/
theorem isBaireClass_iff_forall_isOpen_baireCozeroSet {α : Ordinal.{0}} {f : X → ℝ} :
    IsBaireClass α f ↔ ∀ U : Set ℝ, IsOpen U → BaireCozeroSet α (f ⁻¹' U) := by
  rw [isBaireClass_iff_forall_isClosed_baireZeroSet]
  refine ⟨fun h U hU ↦ ?_, fun h F hF ↦ ?_⟩
  · rw [baireCozeroSet_iff, ← preimage_compl]
    exact h Uᶜ hU.isClosed_compl
  · have hco := h Fᶜ hF.isOpen_compl
    rwa [baireCozeroSet_iff, ← preimage_compl, compl_compl] at hco

end UnboundedCharacterization

/-! ### 4. Perfectly normal Borel specializations -/

section PerfectlyNormal

variable {X : Type u} [TopologicalSpace X] [PerfectlyNormalSpace X]

/-- **Perfectly normal Lebesgue–Hausdorff Theorem ($\boldsymbol{\Pi}^0_{\alpha + 1}$ form)**: in a
perfectly normal space `X`, `IsBaireClass α f` holds if and only if `f ⁻¹' F` belongs to
`IsBorelPi (α + 1)` for every closed set `F : Set ℝ`. -/
theorem isBaireClass_iff_forall_isClosed_isBorelPi_succ {α : Ordinal.{0}} {f : X → ℝ} :
    IsBaireClass α f ↔ ∀ F : Set ℝ, IsClosed F → IsBorelPi (α + 1) (f ⁻¹' F) := by
  simp_rw [isBaireClass_iff_forall_isClosed_baireZeroSet, baireZeroSet_iff_isBorelPi_succ]

/-- **Perfectly normal Lebesgue–Hausdorff Theorem ($\boldsymbol{\Sigma}^0_{\alpha + 1}$ form)**: in
a perfectly normal space `X`, `IsBaireClass α f` holds if and only if `f ⁻¹' U` belongs to
`IsBorelSigma (α + 1)` for every open set `U : Set ℝ`. -/
theorem isBaireClass_iff_forall_isOpen_isBorelSigma_succ {α : Ordinal.{0}} {f : X → ℝ} :
    IsBaireClass α f ↔ ∀ U : Set ℝ, IsOpen U → IsBorelSigma (α + 1) (f ⁻¹' U) := by
  simp_rw [isBaireClass_iff_forall_isOpen_baireCozeroSet, baireCozeroSet_iff_isBorelSigma_succ]

/-- **Classical Baire–Lebesgue characterization ($G_\delta$ form)**: in a perfectly normal space
`X`, a function `f : X → ℝ` is of Baire class one if and only if `f ⁻¹' F` is a $G_\delta$ set
for every closed set `F : Set ℝ`. -/
theorem isBaireClassOne_iff_forall_isClosed_isGδ {f : X → ℝ} :
    _root_.IsBaireClassOne f ↔ ∀ F : Set ℝ, IsClosed F → IsGδ (f ⁻¹' F) := by
  rw [← isBaireClass_one_iff, isBaireClass_iff_forall_isClosed_isBorelPi_succ]
  simp_rw [one_add_one_eq_two, isBorelPi_two_iff_isGδ]

/-- **Classical Baire–Lebesgue characterization ($F_\sigma$ form)**: in a perfectly normal space
`X`, a function `f : X → ℝ` is of Baire class one if and only if `f ⁻¹' U` is an $F_\sigma$ set
(a countable union of closed sets) for every open set `U : Set ℝ`. -/
theorem isBaireClassOne_iff_forall_isOpen_exists_isClosed_iUnion {f : X → ℝ} :
    _root_.IsBaireClassOne f ↔
      ∀ U : Set ℝ, IsOpen U → ∃ F : ℕ → Set X, (∀ n, IsClosed (F n)) ∧ f ⁻¹' U = ⋃ n, F n := by
  rw [← isBaireClass_one_iff, isBaireClass_iff_forall_isOpen_isBorelSigma_succ]
  simp_rw [one_add_one_eq_two, isBorelSigma_two_iff_exists_isClosed]

end PerfectlyNormal

/-! ### 5. Concrete separation witnesses on `ℝ` -/

section Witnesses

/-- The singleton `{0}` belongs to `BaireAmbiguousSet 1` on `ℝ`. -/
theorem baireAmbiguousSet_one_singleton_zero : BaireAmbiguousSet 1 ({(0 : ℝ)} : Set ℝ) :=
  isClosed_singleton.baireZeroSet_zero.baireAmbiguousSet_of_lt zero_lt_one

/-- The singleton `{0}` does not belong to `BaireAmbiguousSet 0` on `ℝ`. -/
theorem not_baireAmbiguousSet_zero_singleton_zero : ¬ BaireAmbiguousSet 0 ({(0 : ℝ)} : Set ℝ) :=
  fun h ↦ not_isOpen_singleton (0 : ℝ) h.2.isOpen

/-- The `{0}`-indicator belongs to `IsBaireClass 1` on `ℝ`. -/
theorem isBaireClass_one_indicator_singleton_zero :
    IsBaireClass 1 (({(0 : ℝ)} : Set ℝ).indicator (fun _ ↦ (1 : ℝ))) :=
  baireAmbiguousSet_one_singleton_zero.isBaireClass_indicator_one le_rfl

/-- The `{0}`-indicator does not belong to `IsBaireClass 0` on `ℝ`. -/
theorem not_isBaireClass_zero_indicator_singleton_zero :
    ¬ IsBaireClass 0 (({(0 : ℝ)} : Set ℝ).indicator (fun _ ↦ (1 : ℝ))) := by
  rw [isBaireClass_zero_iff]
  exact _root_.not_continuous_indicator_singleton_zero

/-- The rational subset `Set.range ((↑) : ℚ → ℝ)` belongs to `BaireCozeroSet 1` on `ℝ`. -/
theorem baireCozeroSet_one_rat_range :
    BaireCozeroSet 1 (Set.range ((↑) : ℚ → ℝ)) := by
  have hrange : Set.range ((↑) : ℚ → ℝ) = ⋃ q : ℚ, {(q : ℝ)} := by
    ext x
    simp [eq_comm]
  rw [hrange]
  exact BaireCozeroSet.iUnion fun q ↦
    (isClosed_singleton.baireZeroSet_zero.baireAmbiguousSet_of_lt zero_lt_one).2

/-- The rational subset `Set.range ((↑) : ℚ → ℝ)` belongs to `BaireAmbiguousSet 2` on `ℝ`. -/
theorem baireAmbiguousSet_two_rat_range :
    BaireAmbiguousSet 2 (Set.range ((↑) : ℚ → ℝ)) :=
  baireCozeroSet_one_rat_range.baireAmbiguousSet_of_lt one_lt_two

/-- By the Baire category theorem on `ℝ`, the rational subset `Set.range ((↑) : ℚ → ℝ)` does not
belong to `BaireZeroSet 1`. -/
theorem not_baireZeroSet_one_rat_range :
    ¬ BaireZeroSet 1 (Set.range ((↑) : ℚ → ℝ)) := by
  intro h
  obtain ⟨U, hUo, hUeq⟩ := isGδ_iff_eq_iInter_nat.mp h.isGδ_of_one
  have hUdense (k : ℕ) : Dense (U k) :=
    (Rat.denseRange_cast : Dense (Set.range ((↑) : ℚ → ℝ))).mono (hUeq ▸ Set.iInter_subset U k)
  have hUres : (⋂ k : ℕ, U k) ∈ residual ℝ :=
    countable_iInter_mem.mpr fun k ↦ residual_of_dense_open (hUo k) (hUdense k)
  have hQres : (⋂ q : ℚ, ({(q : ℝ)} : Set ℝ)ᶜ) ∈ residual ℝ :=
    countable_iInter_mem.mpr fun q ↦
      residual_of_dense_open isClosed_singleton.isOpen_compl (dense_compl_singleton (q : ℝ))
  have hemp : (⋂ k : ℕ, U k) ∩ (⋂ q : ℚ, ({(q : ℝ)} : Set ℝ)ᶜ) = ∅ := by
    ext x
    simp only [← hUeq, mem_inter_iff, mem_iInter, mem_compl_iff, mem_singleton_iff,
      mem_range, mem_empty_iff_false, iff_false, not_and]
    intro ⟨q, hqx⟩ hnot
    exact hnot q hqx.symm
  have hres_emp : (∅ : Set ℝ) ∈ residual ℝ := hemp ▸ inter_mem hUres hQres
  obtain ⟨_, hx⟩ := (dense_of_mem_residual hres_emp).nonempty
  exact hx

/-- The rational subset `Set.range ((↑) : ℚ → ℝ)` does not belong to `BaireAmbiguousSet 1` on
`ℝ`. -/
theorem not_baireAmbiguousSet_one_rat_range :
    ¬ BaireAmbiguousSet 1 (Set.range ((↑) : ℚ → ℝ)) :=
  fun h ↦ not_baireZeroSet_one_rat_range h.1

/-- Dirichlet's rational indicator belongs to `IsBaireClass 2` on `ℝ`. -/
theorem isBaireClass_two_indicator_rat_range :
    IsBaireClass 2 ((Set.range ((↑) : ℚ → ℝ)).indicator (fun _ ↦ (1 : ℝ))) :=
  baireAmbiguousSet_two_rat_range.isBaireClass_indicator_one one_le_two

/-- Dirichlet's rational indicator does not belong to `IsBaireClassOne` on `ℝ`. -/
theorem not_isBaireClass_one_indicator_rat_range :
    ¬ _root_.IsBaireClassOne ((Set.range ((↑) : ℚ → ℝ)).indicator (fun _ ↦ (1 : ℝ))) := by
  intro hf
  have h1 : BaireZeroSet 1
      (((Set.range ((↑) : ℚ → ℝ)).indicator (fun _ ↦ (1 : ℝ))) ⁻¹' {1}) :=
    (isBaireClass_one_iff.mpr hf).baireZeroSet_preimage isClosed_singleton
  have heq :
      ((Set.range ((↑) : ℚ → ℝ)).indicator (fun _ ↦ (1 : ℝ))) ⁻¹' {1} =
        Set.range ((↑) : ℚ → ℝ) := by
    ext x
    by_cases hx : x ∈ Set.range ((↑) : ℚ → ℝ) <;> simp [hx]
  rw [heq] at h1
  exact not_baireZeroSet_one_rat_range h1

end Witnesses

end TopologicalSpace
