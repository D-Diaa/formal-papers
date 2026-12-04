module

public import PaperLib.Dynamics.IteratedFunctionSystem.ExponentialSeparation
public import PaperLib.Dynamics.IteratedFunctionSystem.HutchinsonMoranOSC.ContractionOperator
public import PaperLib.Topology.MetricSpace.LowerBoxDimension
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace

import PaperLib.Analysis.TwoEndsFurstenberg.Frostman
import PaperLib.Dynamics.IteratedFunctionSystem.InvariantMeasure
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Moran Similarity Exponent and Open Set Condition Dimension Theorem

Uniqueness and monotonicity for Moran's similarity dimension `Dynamics.similarityDim`, together
with the Moran--Hutchinson Open Set Condition Hausdorff measure and Hausdorff/box-counting
dimension theorem on $\mathbb{R}^d$ for bundled `Dynamics.ContractionIFS` attractors. All proofs
use standard Lean axioms only.

## Main declarations

- `Dynamics.similarityDim_uniqueRoot`, `Dynamics.similarityDim_mono`,
  `Dynamics.moranHutchinson_openSetCondition_hausdorffDim`

## Source correspondence

- `HutchinsonMoranDimension.tex`:
  - `\label{sec:hmosc_hutchinson_moran_dimension}`: section scope
  - `\label{thm:hmosc_moran_exponent_props}`: `Dynamics.similarityDim_uniqueRoot`,
    `Dynamics.similarityDim_mono`
  - `\label{thm:hmosc_moran_osc}`: `Dynamics.moranHutchinson_openSetCondition_hausdorffDim`
-/

public section

namespace Dynamics

open Set Filter Topology Metric MeasureTheory ENNReal
open scoped NNReal ENNReal MeasureTheory

universe u

/-! ### Section 1: Uniqueness and Monotonicity of Moran's Similarity Dimension -/

section MoranSimilarityExponent

variable {ι : Type u}

/-- **Uniqueness of Moran's similarity dimension**: unique $s \ge 0$ solving $\sum r_i^s = 1$. -/
theorem similarityDim_uniqueRoot [Fintype ι] [Nonempty ι] {r : ι → ℝ}
    (hr0 : ∀ i, 0 < r i) (hr1 : ∀ i, r i < 1) : ∃! s : ℝ, 0 ≤ s ∧ ∑ i : ι, (r i) ^ s = 1 :=
  ⟨Dynamics.similarityDim r,
    ⟨Dynamics.similarityDim_nonneg r, Dynamics.sum_rpow_similarityDim_eq_one hr0 hr1⟩,
    fun _ ⟨hs0, hsum⟩ ↦ Dynamics.eq_similarityDim_of_sum_rpow_eq_one hr0 hr1 hs0 hsum⟩

/-- **Monotonicity of Moran's similarity dimension** in the contraction ratios. -/
theorem similarityDim_mono [Fintype ι] [Nonempty ι] {r₁ r₂ : ι → ℝ}
    (hr₁0 : ∀ i, 0 < r₁ i) (hr₁1 : ∀ i, r₁ i < 1)
    (hr₂0 : ∀ i, 0 < r₂ i) (hr₂1 : ∀ i, r₂ i < 1) (hle : ∀ i, r₁ i ≤ r₂ i) :
    Dynamics.similarityDim r₁ ≤ Dynamics.similarityDim r₂ := by
  by_contra! hlt
  have hstrict : ∑ i : ι, (r₁ i) ^ Dynamics.similarityDim r₁ <
      ∑ i : ι, (r₂ i) ^ Dynamics.similarityDim r₂ :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦
      (Real.rpow_lt_rpow_of_exponent_gt (hr₁0 i) (hr₁1 i) hlt).trans_le
        (Real.rpow_le_rpow (hr₁0 i).le (hle i) (Dynamics.similarityDim_nonneg r₂))
  rw [Dynamics.sum_rpow_similarityDim_eq_one hr₁0 hr₁1,
    Dynamics.sum_rpow_similarityDim_eq_one hr₂0 hr₂1] at hstrict
  exact lt_irrefl _ hstrict

end MoranSimilarityExponent

/-! ### Section 2: Moran--Hutchinson Open Set Condition Dimension Theorem -/

section MoranHutchinsonOSC

private lemma wordProd_rpow {ι : Type*} {r : ι → ℝ} (hr0 : ∀ i, 0 ≤ r i) (s : ℝ)
    (v : Dynamics.Word ι) :
    (Dynamics.wordProd r v) ^ s = Dynamics.wordProd (fun i ↦ (r i) ^ s) v := by
  induction v with
  | nil => simp
  | cons i t ih => rw [Dynamics.wordProd_cons, Real.mul_rpow (hr0 i)
      (Dynamics.wordProd_nonneg hr0 t), ih, Dynamics.wordProd_cons]

private lemma wordProd_take_le {ι : Type*} {r : ι → ℝ} (hr0 : ∀ i, 0 ≤ r i) (hr1 : ∀ i, r i ≤ 1)
    (w : Dynamics.Word ι) (N : ℕ) : Dynamics.wordProd r w ≤ Dynamics.wordProd r (w.take N) := by
  conv_lhs => rw [← List.take_append_drop N w, Dynamics.wordProd_append]
  have hle1 (u : Dynamics.Word ι) : Dynamics.wordProd r u ≤ 1 := by
    induction u with
    | nil => simp
    | cons i t ih =>
      rw [Dynamics.wordProd_cons]
      exact (mul_le_mul (hr1 i) ih (Dynamics.wordProd_nonneg hr0 t) zero_le_one).trans_eq
        (one_mul 1)
  exact mul_le_of_le_one_right (Dynamics.wordProd_nonneg hr0 _) (hle1 _)

private noncomputable def swLen {ι : Type*} (r : ι → ℝ) (u : ℝ) : ℕ := by
  classical
  exact if h : ∃ N : ℕ, ∀ w : Dynamics.Word ι, w.length = N → Dynamics.wordProd r w ≤ u
  then Nat.find h else 0

private noncomputable def swWords {ι : Type*} [Fintype ι] (r : ι → ℝ) (u : ℝ) :
    Finset (Dynamics.Word ι) := by
  classical
  exact if u = 1 then {[]} else
    Finset.filter
      (fun w ↦ w ≠ [] ∧ Dynamics.wordProd r w ≤ u ∧ u < Dynamics.wordProd r w.dropLast)
      ((Finset.range (swLen r u + 1)).biUnion (Dynamics.wordsOfLengthFinset ι))

private lemma exists_swLen_spec {ι : Type*} [Finite ι] [Nonempty ι] {r : ι → ℝ}
    (hr0 : ∀ i, 0 < r i) (hr1 : ∀ i, r i < 1) {u : ℝ} (hu : 0 < u) :
    ∃ N : ℕ, (∀ w : Dynamics.Word ι, w.length = N → Dynamics.wordProd r w ≤ u) ∧ N = swLen r u := by
  classical
  cases nonempty_fintype ι
  let rmax := Finset.univ.sup' Finset.univ_nonempty r
  have hrmax : rmax < 1 := (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun i _ ↦ hr1 i
  obtain ⟨N₀, hN₀⟩ := exists_pow_lt_of_lt_one hu hrmax
  have hle_pow (w : Dynamics.Word ι) : Dynamics.wordProd r w ≤ rmax ^ w.length := by
    induction w with
    | nil => simp
    | cons i t ih =>
      rw [Dynamics.wordProd_cons, List.length_cons, pow_succ']
      exact mul_le_mul (Finset.le_sup' r (Finset.mem_univ i)) ih
        (Dynamics.wordProd_nonneg (fun j ↦ (hr0 j).le) t)
        ((hr0 i).le.trans (Finset.le_sup' r (Finset.mem_univ i)))
  have hex : ∃ N : ℕ, ∀ w : Dynamics.Word ι, w.length = N → Dynamics.wordProd r w ≤ u :=
    ⟨N₀, fun w hw ↦ (hle_pow w).trans (hw ▸ hN₀.le)⟩
  refine ⟨swLen r u, ?_, rfl⟩; rw [swLen, dite_eq_left hex]; exact Nat.find_spec hex

private lemma length_lt_swLen {ι : Type*} [Finite ι] [Nonempty ι] {r : ι → ℝ}
    (hr0 : ∀ i, 0 < r i) (hr1 : ∀ i, r i < 1) {u : ℝ} (hu : 0 < u) {v : Dynamics.Word ι}
    (hv : u < Dynamics.wordProd r v) : v.length < swLen r u := by
  obtain ⟨N, hN, hNeq⟩ := exists_swLen_spec hr0 hr1 hu; rw [← hNeq]; by_contra! hle
  linarith [(wordProd_take_le (fun i ↦ (hr0 i).le) (fun i ↦ (hr1 i).le) v N).trans
    (hN _ (List.length_take_of_le hle))]

private lemma mem_swWords_iff {ι : Type*} [Fintype ι] [Nonempty ι] {r : ι → ℝ} (hr0 : ∀ i, 0 < r i)
    (hr1 : ∀ i, r i < 1) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) (w : Dynamics.Word ι) :
    w ∈ swWords r u ↔ w ≠ [] ∧ Dynamics.wordProd r w ≤ u ∧ u < Dynamics.wordProd r w.dropLast := by
  classical
  rw [swWords]; simp only [hu.2.ne, ↓reduceIte, Finset.mem_filter, Finset.mem_biUnion]
  refine ⟨fun h ↦ h.2, fun ⟨hne, hle, hgt⟩ ↦ ⟨⟨w.length, Finset.mem_range.mpr ?_,
    Dynamics.mem_wordsOfLengthFinset_iff.mpr rfl⟩, hne, hle, hgt⟩⟩
  have hdrop := length_lt_swLen hr0 hr1 hu.1 hgt
  rw [List.length_dropLast] at hdrop; have := List.length_pos_of_ne_nil hne; omega

private lemma swWords_one {ι : Type*} [Fintype ι] (r : ι → ℝ) : swWords r 1 = {[]} := by
  classical
  rw [swWords]; simp only [↓reduceIte]

private lemma wordProd_swWords_bounds {ι : Type*} [Fintype ι] [Nonempty ι] {r : ι → ℝ}
    (hr0 : ∀ i, 0 < r i) (hr1 : ∀ i, r i < 1) {u : ℝ} (hu : u ∈ Ioc (0 : ℝ) 1)
    {w : Dynamics.Word ι} (hw : w ∈ swWords r u) :
    (Finset.univ.inf' Finset.univ_nonempty r) * u < Dynamics.wordProd r w ∧
      Dynamics.wordProd r w ≤ u := by
  let rmin := Finset.univ.inf' Finset.univ_nonempty r
  have hrmin0 : 0 < rmin := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hr0 i
  rcases eq_or_lt_of_le hu.2 with rfl | hu1
  · rw [swWords_one, Finset.mem_singleton] at hw; subst hw
    simpa [rmin] using (Finset.inf'_lt_iff Finset.univ_nonempty).mpr
      ⟨Classical.arbitrary ι, Finset.mem_univ _, hr1 _⟩
  · obtain ⟨hne, hle, hgt⟩ := (mem_swWords_iff hr0 hr1 ⟨hu.1, hu1⟩ w).mp hw; refine ⟨?_, hle⟩
    conv_rhs => rw [← List.dropLast_append_getLast hne, Dynamics.wordProd_append,
      Dynamics.wordProd_singleton]
    calc rmin * u < rmin * Dynamics.wordProd r w.dropLast := mul_lt_mul_of_pos_left hgt hrmin0
      _ ≤ r (w.getLast hne) * Dynamics.wordProd r w.dropLast := mul_le_mul_of_nonneg_right
          (Finset.inf'_le r (Finset.mem_univ _)) (Dynamics.wordProd_nonneg (fun i ↦ (hr0 i).le) _)
      _ = Dynamics.wordProd r w.dropLast * r (w.getLast hne) := mul_comm _ _

private lemma swWords_prefixFree {ι : Type*} [Fintype ι] [Nonempty ι] {r : ι → ℝ}
    (hr0 : ∀ i, 0 < r i) (hr1 : ∀ i, r i < 1) {u : ℝ} (hu : u ∈ Ioc (0 : ℝ) 1)
    {w₁ w₂ : Dynamics.Word ι} (hw₁ : w₁ ∈ swWords r u) (hw₂ : w₂ ∈ swWords r u)
    (hpref : w₁ <+: w₂) : w₁ = w₂ := by
  rcases eq_or_lt_of_le hu.2 with rfl | hu1
  · simp only [swWords_one, Finset.mem_singleton] at hw₁ hw₂; exact hw₁.trans hw₂.symm
  · obtain ⟨_, hle₁, _⟩ := (mem_swWords_iff hr0 hr1 ⟨hu.1, hu1⟩ w₁).mp hw₁
    obtain ⟨_, _, hgt₂⟩ := (mem_swWords_iff hr0 hr1 ⟨hu.1, hu1⟩ w₂).mp hw₂
    by_contra hne; rcases hpref with ⟨t, rfl⟩; have ht_ne : t ≠ [] := fun ht ↦ hne (by simp [ht])
    rw [List.dropLast_append_of_ne_nil ht_ne, Dynamics.wordProd_append] at hgt₂
    have hle1 : Dynamics.wordProd r t.dropLast ≤ 1 := by
      simpa using wordProd_take_le (fun i ↦ (hr0 i).le) (fun i ↦ (hr1 i).le) t.dropLast 0
    linarith [mul_le_of_le_one_right (Dynamics.wordProd_nonneg (fun i ↦ (hr0 i).le) w₁) hle1]

private lemma seqRestrict_getElem_aux {ι : Type*} {ω : ℕ → ι} {n k : ℕ} (hk : k < n) :
    (Dynamics.seqRestrict ω n)[k]'(by simpa using hk) = ω k := by
  induction n generalizing ω k with
  | zero => omega
  | succ n ih =>
    cases k with
    | zero => rfl
    | succ k => simp [Dynamics.seqRestrict_succ, ih (Nat.succ_lt_succ_iff.mp hk)]

private lemma seqRestrict_prefix_of_le_aux {ι : Type*} (ω : ℕ → ι) {m n : ℕ} (hmn : m ≤ n) :
    Dynamics.seqRestrict ω m <+: Dynamics.seqRestrict ω n := by
  induction hmn with
  | refl => exact List.prefix_rfl
  | @step k _ ih => rw [Dynamics.seqRestrict_succ_append]; exact ih.trans (List.prefix_append _ _)

private lemma existsUnique_swWords_prefix {ι : Type*} [Fintype ι] [Nonempty ι] {r : ι → ℝ}
    (hr0 : ∀ i, 0 < r i) (hr1 : ∀ i, r i < 1) {u : ℝ} (hu : u ∈ Ioc (0 : ℝ) 1) (ω : ℕ → ι) :
    ∃! w : Dynamics.Word ι, w ∈ swWords r u ∧ Dynamics.seqRestrict ω w.length = w := by
  classical
  rcases eq_or_lt_of_le hu.2 with rfl | hu1
  · exact ⟨[], ⟨by simp [swWords_one], rfl⟩, fun w ⟨hw, _⟩ ↦ by simpa [swWords_one] using hw⟩
  · obtain ⟨N, hN, _⟩ := exists_swLen_spec hr0 hr1 hu.1
    have hex : ∃ n : ℕ, Dynamics.wordProd r (Dynamics.seqRestrict ω n) ≤ u :=
      ⟨N, hN _ (Dynamics.length_seqRestrict ω N)⟩
    let n₀ := Nat.find hex
    have hn₀_pos : 0 < n₀ := by
      by_contra! h0
      have hspec : Dynamics.wordProd r (Dynamics.seqRestrict ω n₀) ≤ u := Nat.find_spec hex
      rw [Nat.le_zero.mp h0, Dynamics.seqRestrict_zero, Dynamics.wordProd_nil] at hspec
      linarith [hu1]
    let w₀ := Dynamics.seqRestrict ω n₀; have hw₀_ne : w₀ ≠ [] := fun h ↦ by
      have : w₀.length = 0 := by rw [h]; rfl
      rw [Dynamics.length_seqRestrict] at this; omega
    have hw₀_drop : w₀.dropLast = Dynamics.seqRestrict ω (n₀ - 1) := by
      dsimp [w₀]
      conv_lhs => rw [← Nat.succ_pred_eq_of_pos hn₀_pos, Dynamics.seqRestrict_succ_append]; simp
    have hw₀_mem : w₀ ∈ swWords r u := (mem_swWords_iff hr0 hr1 ⟨hu.1, hu1⟩ w₀).mpr
      ⟨hw₀_ne, Nat.find_spec hex, hw₀_drop ▸
        lt_of_not_ge (Nat.find_min hex (Nat.sub_lt hn₀_pos zero_lt_one))⟩
    refine ⟨w₀, ⟨hw₀_mem, by simp [w₀]⟩, fun w ⟨hw, hseq⟩ ↦ ?_⟩
    rcases le_total w.length w₀.length with hle | hle
    · exact swWords_prefixFree hr0 hr1 hu hw hw₀_mem
        (by simpa [w₀, hseq] using seqRestrict_prefix_of_le_aux ω hle)
    · exact (swWords_prefixFree hr0 hr1 hu hw₀_mem hw
        (by simpa [w₀, hseq] using seqRestrict_prefix_of_le_aux ω hle)).symm

private lemma sum_swWords_rpow_eq_one {ι : Type*} [Fintype ι] [Nonempty ι] {r : ι → ℝ}
    (hr0 : ∀ i, 0 < r i) (hr1 : ∀ i, r i < 1) {s : ℝ} (hdim : ∑ i : ι, (r i) ^ s = 1)
    {u : ℝ} (hu : u ∈ Ioc (0 : ℝ) 1) : ∑ w ∈ swWords r u, (Dynamics.wordProd r w) ^ s = 1 := by
  classical
  let F : Dynamics.Word ι → ℝ := fun w ↦ (Dynamics.wordProd r w) ^ s
  rcases eq_or_lt_of_le hu.2 with rfl | hu1
  · simp [swWords_one]
  · let T := ((Finset.range (swLen r u)).biUnion (Dynamics.wordsOfLengthFinset ι)).filter
      fun v ↦ u < Dynamics.wordProd r v
    have hT (v : Dynamics.Word ι) : v ∈ T ↔ u < Dynamics.wordProd r v := by
      rw [Finset.mem_filter, Finset.mem_biUnion]
      exact ⟨fun h ↦ h.2, fun hv ↦ ⟨⟨v.length, Finset.mem_range.mpr
        (length_lt_swLen hr0 hr1 hu.1 hv), Dynamics.mem_wordsOfLengthFinset_iff.mpr rfl⟩, hv⟩⟩
    let f : Dynamics.Word ι × ι → Dynamics.Word ι := fun p ↦ p.1 ++ [p.2]
    have hf_inj : Set.InjOn f (T ×ˢ Finset.univ : Finset (Dynamics.Word ι × ι)) := by
      rintro ⟨v₁, i₁⟩ _ ⟨v₂, i₂⟩ _ h; have hv : v₁ = v₂ := by
        simpa [f, List.dropLast_append_of_ne_nil] using congrArg List.dropLast h
      subst hv; simp [show i₁ = i₂ by simpa [f] using congrArg (List.drop v₁.length) h]
    have himg : (T ×ˢ (Finset.univ : Finset ι)).image f = (T.erase []) ∪ swWords r u := by
      ext w; simp only [Finset.mem_image, Finset.mem_product, Finset.mem_univ, and_true,
        Finset.mem_union, Finset.mem_erase, f]
      constructor
      · rintro ⟨⟨v, i⟩, hvT, rfl⟩; by_cases hgt : u < Dynamics.wordProd r (v ++ [i])
        · exact Or.inl ⟨by simp, (hT _).mpr hgt⟩
        · exact Or.inr <| (mem_swWords_iff hr0 hr1 ⟨hu.1, hu1⟩ _).mpr ⟨by simp,
            le_of_not_gt hgt, by simpa [List.dropLast_append_of_ne_nil] using (hT v).mp hvT⟩
      · rintro (⟨hne, hwT⟩ | hwW)
        · refine ⟨⟨w.dropLast, w.getLast hne⟩, (hT _).mpr ?_, List.dropLast_append_getLast hne⟩
          have hprod : Dynamics.wordProd r w ≤ Dynamics.wordProd r w.dropLast := by
            conv_lhs => rw [← List.dropLast_append_getLast hne, Dynamics.wordProd_append,
              Dynamics.wordProd_singleton]
            exact mul_le_of_le_one_right (Dynamics.wordProd_nonneg (fun i ↦ (hr0 i).le) _)
              (hr1 _).le
          exact ((hT w).mp hwT).trans_le hprod
        · obtain ⟨hne, _, hw_drop⟩ := (mem_swWords_iff hr0 hr1 ⟨hu.1, hu1⟩ w).mp hwW
          exact ⟨⟨w.dropLast, w.getLast hne⟩, (hT _).mpr hw_drop, List.dropLast_append_getLast hne⟩
    have hdisj : Disjoint (T.erase []) (swWords r u) := Finset.disjoint_left.mpr fun w hwT hwW ↦ by
      linarith [(hT w).mp (Finset.mem_of_mem_erase hwT),
        ((mem_swWords_iff hr0 hr1 ⟨hu.1, hu1⟩ w).mp hwW).2.1]
    have hnil : [] ∈ T := (hT []).mpr (by simpa using hu1)
    have hadd : F [] + ∑ v ∈ T, ∑ i : ι, F (v ++ [i]) =
        ∑ v ∈ T, F v + ∑ w ∈ swWords r u, F w := by
      have h1 : ∑ v ∈ T, ∑ i : ι, F (v ++ [i]) = ∑ w ∈ (T ×ˢ Finset.univ).image f, F w := by
        rw [Finset.sum_image hf_inj, Finset.sum_product]
      rw [h1, himg, Finset.sum_union hdisj, ← add_assoc, Finset.add_sum_erase T F hnil]
    have hstep (v : Dynamics.Word ι) : ∑ i : ι, F (v ++ [i]) = F v := by
      simp_rw [F, Dynamics.wordProd_append, Dynamics.wordProd_singleton,
        Real.mul_rpow (Dynamics.wordProd_nonneg (fun j ↦ (hr0 j).le) v) (hr0 _).le,
        ← Finset.mul_sum, hdim, mul_one]
    have hF0 : F [] = 1 := by simp [F]
    simp_rw [hstep, hF0] at hadd; linarith

private lemma dist_wordMap_of_sim {ι X : Type*} [MetricSpace X] {c : ι → ℝ} {w : ι → X → X}
    (hsim : ∀ i : ι, Dynamics.IsContractingSimilarity (c i) (w i)) (v : Dynamics.Word ι)
    (x y : X) :
    dist (Dynamics.wordMap w v x) (Dynamics.wordMap w v y) = Dynamics.wordProd c v * dist x y := by
  induction v with
  | nil => simp
  | cons i u ih => rw [Dynamics.wordMap_cons, Function.comp_apply, Function.comp_apply,
      (hsim i).dist_eq, ih, Dynamics.wordProd_cons, mul_assoc]

private lemma wordMap_image_subset_of_maps_metric {ι X : Type*} {w : ι → X → X} {S : Set X}
    (hsub : ∀ i : ι, w i '' S ⊆ S) (v : Dynamics.Word ι) : Dynamics.wordMap w v '' S ⊆ S := by
  induction v with
  | nil => simp
  | cons i u ih => rw [Dynamics.wordMap_cons, image_comp]; exact (image_mono ih).trans (hsub i)

private lemma attractor_eq_iUnion_swWords {ι X : Type*} [Fintype ι] [Nonempty ι] [MetricSpace X]
    [CompleteSpace X] [Nonempty X] {c : ι → ℝ} {w : ι → X → X}
    (hsim : ∀ i : ι, Dynamics.IsContractingSimilarity (c i) (w i)) {u : ℝ}
    (hu : u ∈ Ioc (0 : ℝ) 1) :
    ((Dynamics.isHyperbolicIFSWith_of_isContractingSimilarity hsim).attractor : Set X) =
      ⋃ v ∈ swWords c u, Dynamics.wordMap w v ''
        ((Dynamics.isHyperbolicIFSWith_of_isContractingSimilarity hsim).attractor : Set X) := by
  let hhyp := Dynamics.isHyperbolicIFSWith_of_isContractingSimilarity hsim
  obtain ⟨π, hπ, _⟩ := Dynamics.existsUnique_codingMap hhyp
  refine Subset.antisymm (fun x hx ↦ ?_) (iUnion₂_subset fun v _ ↦
    wordMap_image_subset_of_maps_metric (fun i ↦ by
      simpa [hhyp.attractor_eq] using Dynamics.image_attractor_subset hhyp.isHyperbolicIFS i) v)
  obtain ⟨ω, rfl⟩ := hπ.range_eq.symm ▸ hx
  obtain ⟨v, ⟨hvW, hvseq⟩, _⟩ :=
    existsUnique_swWords_prefix (fun i ↦ (hsim i).pos) (fun i ↦ (hsim i).lt_one) hu ω
  exact mem_iUnion₂.mpr ⟨v, hvW, by
    simpa only [hvseq, Dynamics.ifsCell_def] using hπ.mem_ifsCell_seqRestrict ω v.length⟩

private lemma upperBoxDim_attractor_le_similarityDim_aux {ι X : Type*} [Fintype ι] [Nonempty ι]
    [MetricSpace X] [CompleteSpace X] [Nonempty X] {c : ι → ℝ} {w : ι → X → X}
    (hsim : ∀ i : ι, Dynamics.IsContractingSimilarity (c i) (w i)) :
    Metric.upperBoxDim
        ((Dynamics.isHyperbolicIFSWith_of_isContractingSimilarity hsim).attractor : Set X) ≤
      ENNReal.ofReal (Dynamics.similarityDim c) := by
  classical
  let hhyp := Dynamics.isHyperbolicIFSWith_of_isContractingSimilarity hsim
  let F : Set X := (hhyp.attractor : Set X); let s : ℝ≥0 := Real.toNNReal (Dynamics.similarityDim c)
  have hs_eq : (s : ℝ) = Dynamics.similarityDim c :=
    Real.coe_toNNReal _ (Dynamics.similarityDim_nonneg c)
  rw [show ENNReal.ofReal (Dynamics.similarityDim c) = (s : ℝ≥0∞) by
    rw [← ENNReal.ofReal_coe_nnreal, hs_eq]]
  let D : ℝ := Metric.diam F + 1; have hD1 : 1 ≤ D := by linarith [Metric.diam_nonneg (s := F)]
  have hD0 : 0 < D := by linarith
  let cmin : ℝ := Finset.univ.inf' Finset.univ_nonempty c
  have hcmin0 : 0 < cmin := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ (hsim i).pos
  let C : ℝ≥0 := Real.toNNReal ((D / cmin) ^ (s : ℝ)); obtain ⟨x₀, hx₀⟩ := hhyp.attractor.nonempty
  refine Metric.upperBoxDim_le_of_hasBoxScaling (C := C) ⟨hhyp.attractor.isCompact.isBounded, ?_⟩
  intro ε hε0 hε1; let u : ℝ := (ε : ℝ) / D
  have hu0 : 0 < u := div_pos (NNReal.coe_pos.mpr hε0) hD0
  have hu : u ∈ Ioc (0 : ℝ) 1 := ⟨hu0, (div_le_one hD0).mpr ((NNReal.coe_le_coe.mpr hε1).trans hD1)⟩
  let W := swWords c u; let N : Finset X := W.image fun v ↦ Dynamics.wordMap w v x₀
  have hN_sub : (N : Set X) ⊆ F := by
    dsimp only [N, F]; rw [Finset.coe_image]; rintro _ ⟨v, _, rfl⟩
    exact wordMap_image_subset_of_maps_metric (fun i ↦ by
      simpa [hhyp.attractor_eq] using Dynamics.image_attractor_subset hhyp.isHyperbolicIFS i) v
      (mem_image_of_mem _ hx₀)
  have hN_cov : Metric.IsCover ε F (N : Set X) := by
    rw [Metric.isCover_iff_subset_iUnion_closedBall]; intro y hy
    dsimp only [F] at hy; rw [attractor_eq_iUnion_swWords hsim hu] at hy
    obtain ⟨v, hvW, z, hzF, rfl⟩ := mem_iUnion₂.mp hy
    refine mem_iUnion₂.mpr
      ⟨Dynamics.wordMap w v x₀, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hvW), ?_⟩
    rw [Metric.mem_closedBall, dist_wordMap_of_sim hsim]
    have hwu := (wordProd_swWords_bounds (fun i ↦ (hsim i).pos) (fun i ↦ (hsim i).lt_one) hu hvW).2
    have hzx₀ : dist z x₀ ≤ D :=
      (Metric.dist_le_diam_of_mem hhyp.attractor.isCompact.isBounded hzF hx₀).trans (by linarith)
    exact (mul_le_mul hwu hzx₀ dist_nonneg hu0.le).trans_eq (div_mul_cancel₀ _ hD0.ne')
  have hcard_le : (Metric.coveringNumber ε F : ℝ≥0∞) ≤ (W.card : ℝ≥0∞) := by
    have h1 := ENat.toENNReal_mono (hN_cov.coveringNumber_le_encard hN_sub)
    rw [Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe] at h1
    exact h1.trans (Nat.cast_le.mpr Finset.card_image_le)
  have hsum_dim : ∑ i : ι, (c i) ^ (s : ℝ) = 1 := hs_eq ▸
    Dynamics.sum_rpow_similarityDim_eq_one (fun i ↦ (hsim i).pos) (fun i ↦ (hsim i).lt_one)
  have hsumW : (W.card : ℝ) * (cmin * u) ^ (s : ℝ) ≤ 1 := by
    rw [show (W.card : ℝ) * (cmin * u) ^ (s : ℝ) = ∑ _ ∈ W, (cmin * u) ^ (s : ℝ) by
        simp [nsmul_eq_mul],
      ← sum_swWords_rpow_eq_one (fun i ↦ (hsim i).pos) (fun i ↦ (hsim i).lt_one) hsum_dim hu]
    exact Finset.sum_le_sum fun v hv ↦ Real.rpow_le_rpow (mul_pos hcmin0 hu0).le
      (wordProd_swWords_bounds (fun i ↦ (hsim i).pos) (fun i ↦ (hsim i).lt_one) hu hv).1.le
      s.coe_nonneg
  have hW_real : (W.card : ℝ) ≤ (C : ℝ) * ((ε : ℝ)⁻¹ ^ (s : ℝ)) := by
    rw [show (C : ℝ) = (D / cmin) ^ (s : ℝ) from
      Real.coe_toNNReal _ (Real.rpow_nonneg (div_nonneg hD0.le hcmin0.le) _)]
    refine ((le_div_iff₀ (Real.rpow_pos_of_pos (mul_pos hcmin0 hu0) _)).mpr hsumW).trans_eq ?_
    rw [one_div, ← Real.rpow_neg (mul_pos hcmin0 hu0).le, Real.mul_rpow hcmin0.le hu0.le,
      Real.rpow_neg hcmin0.le, Real.rpow_neg hu0.le, ← Real.inv_rpow hcmin0.le,
      ← Real.inv_rpow hu0.le, ← Real.mul_rpow (inv_nonneg.mpr hcmin0.le) (inv_nonneg.mpr hu0.le),
      ← Real.mul_rpow (div_nonneg hD0.le hcmin0.le) (inv_nonneg.mpr (NNReal.coe_nonneg ε))]
    congr 1; simp only [u, inv_div]; ring
  refine hcard_le.trans ?_; rw [← ENNReal.ofReal_natCast]
  refine (ENNReal.ofReal_le_ofReal hW_real).trans_eq ?_
  rw [ENNReal.ofReal_mul (NNReal.coe_nonneg C), ← ENNReal.ofReal_rpow_of_pos
      (inv_pos.mpr (NNReal.coe_pos.mpr hε0)), ENNReal.ofReal_inv_of_pos (NNReal.coe_pos.mpr hε0),
    ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal, ENNReal.coe_mul,
    ENNReal.coe_rpow_of_nonneg _ s.coe_nonneg, ENNReal.coe_inv hε0.ne']

private lemma ball_subset_image_of_sim_euclidean {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {α : ℝ} (hα : 0 < α)
    (hf : ∀ x y, dist (f x) (f y) = α * dist x y) (x₀ : EuclideanSpace ℝ (Fin d)) {r : ℝ} :
    Metric.ball (f x₀) (α * r) ⊆ f '' Metric.ball x₀ r := by
  let E := EuclideanSpace ℝ (Fin d); let g₀ : E → E := fun x ↦ α⁻¹ • f x - α⁻¹ • f 0
  have hg₀_sub (x y : E) : ‖g₀ x - g₀ y‖ = ‖x - y‖ := by
    have hsub : g₀ x - g₀ y = α⁻¹ • (f x - f y) := by
      dsimp only [g₀]; rw [sub_sub_sub_cancel_right, smul_sub]
    rw [hsub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hα.le), ← dist_eq_norm, hf,
      dist_eq_norm, ← mul_assoc, inv_mul_cancel₀ hα.ne', one_mul]
  have hg₀_norm (x : E) : ‖g₀ x‖ = ‖x‖ := by simpa [g₀, sub_self] using hg₀_sub x 0
  have hnorm_sub_sq (u v : E) : ‖u - v‖ ^ 2 = ‖u‖ ^ 2 - 2 * inner ℝ u v + ‖v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      inner_sub_left, inner_sub_right, inner_sub_right, real_inner_comm v u]; ring
  have hg₀_inner (x y : E) : inner ℝ (g₀ x) (g₀ y) = inner ℝ x y := by
    have h1 := hnorm_sub_sq (g₀ x) (g₀ y); have h2 := hnorm_sub_sq x y
    rw [hg₀_sub, hg₀_norm, hg₀_norm] at h1; linarith
  let T : E →ₗ[ℝ] E :=
    { toFun := g₀
      map_add' := fun x y ↦ by
        rw [← sub_eq_zero, ← norm_eq_zero, ← sq_eq_zero_iff, ← real_inner_self_eq_norm_sq]
        simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right, hg₀_inner]
        ring
      map_smul' := fun r x ↦ by
        rw [← sub_eq_zero, ← norm_eq_zero, ← sq_eq_zero_iff, ← real_inner_self_eq_norm_sq]
        simp only [RingHom.id_apply, inner_sub_left, inner_sub_right, real_inner_smul_left,
          real_inner_smul_right, hg₀_inner]; ring }
  have hT_inj : Function.Injective T := (injective_iff_map_eq_zero T).mpr fun x hx ↦
    norm_eq_zero.mp (by rw [← hg₀_norm x]; change ‖T x‖ = 0; rw [hx, norm_zero])
  intro z hz
  obtain ⟨x, hx⟩ := LinearMap.injective_iff_surjective.mp hT_inj (α⁻¹ • z - α⁻¹ • f 0)
  have hfz : f x = z := by
    have hgv : α⁻¹ • f x = α⁻¹ • z := sub_left_inj.mp hx
    rw [← one_smul ℝ (f x), ← mul_inv_cancel₀ hα.ne', mul_smul, hgv, smul_smul,
      mul_inv_cancel₀ hα.ne', one_smul]
  refine ⟨x, ?_, hfz⟩; rw [Metric.mem_ball, ← hfz, hf] at hz; exact lt_of_mul_lt_mul_left hz hα.le

private lemma disjoint_wordMap_image_of_not_prefix_metric {ι X : Type*} [MetricSpace X]
    {c : ι → ℝ} {w : ι → X → X} (hsim : ∀ i : ι, Dynamics.IsContractingSimilarity (c i) (w i))
    {V : Set X} (hsub : ∀ i : ι, w i '' V ⊆ V)
    (hdisj : Pairwise fun i j : ι ↦ Disjoint (w i '' V) (w j '' V))
    (v₁ v₂ : Dynamics.Word ι) (h1 : ¬ v₁ <+: v₂) (h2 : ¬ v₂ <+: v₁) :
    Disjoint (Dynamics.wordMap w v₁ '' V) (Dynamics.wordMap w v₂ '' V) := by
  induction v₁ generalizing v₂ with
  | nil => exact absurd List.nil_prefix h1
  | cons i₁ t₁ ih =>
    cases v₂ with
    | nil => exact absurd List.nil_prefix h2
    | cons i₂ t₂ =>
      rw [Dynamics.wordMap_cons, Dynamics.wordMap_cons, image_comp, image_comp]
      by_cases hij : i₁ = i₂
      · subst hij
        have hinj : Function.Injective (w i₁) := fun x y hxy ↦ dist_eq_zero.mp <|
          (mul_eq_zero.mp (by rw [← (hsim i₁).dist_eq, hxy, dist_self])).resolve_left
            (hsim i₁).pos.ne'
        have hrec := ih t₂ (fun h ↦ h1 (List.cons_prefix_cons.mpr ⟨rfl, h⟩))
          (fun h ↦ h2 (List.cons_prefix_cons.mpr ⟨rfl, h⟩))
        exact Set.disjoint_left.mpr fun z ⟨a, ha, hza⟩ ⟨b, hb, hzb⟩ ↦
          Set.disjoint_left.mp hrec ha ((hinj (hza.trans hzb.symm)) ▸ hb)
      · exact (hdisj hij).mono (image_mono (wordMap_image_subset_of_maps_metric hsub t₁))
          (image_mono (wordMap_image_subset_of_maps_metric hsub t₂))

private lemma card_swWords_active_euclidean_le {d : ℕ} [NeZero d] {ι : Type*} [Fintype ι]
    [Nonempty ι] {c : ι → ℝ} {w : ι → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hsim : ∀ i : ι, Dynamics.IsContractingSimilarity (c i) (w i))
    {V : Set (EuclideanSpace ℝ (Fin d))} (hV_open : IsOpen V) (hV_sub : ∀ i : ι, w i '' V ⊆ V)
    (hV_disj : Pairwise fun i j : ι ↦ Disjoint (w i '' V) (w j '' V))
    {x₀ : EuclideanSpace ℝ (Fin d)} {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ ≤ r₂)
    (hball_sub : Metric.ball x₀ r₁ ⊆ V) (hsub_ball : V ⊆ Metric.ball x₀ r₂)
    {u : ℝ} (hu : u ∈ Ioc (0 : ℝ) 1) (x : EuclideanSpace ℝ (Fin d))
    [DecidablePred fun v : Dynamics.Word ι ↦
      (Dynamics.wordMap w v '' _root_.closure V ∩ Metric.closedBall x u).Nonempty] :
    (((swWords c u).filter fun v ↦
        (Dynamics.wordMap w v '' _root_.closure V ∩ Metric.closedBall x u).Nonempty).card : ℝ) ≤
      ((1 + 2 * r₂) / (r₁ * Finset.univ.inf' Finset.univ_nonempty c)) ^ d := by
  let E := EuclideanSpace ℝ (Fin d)
  set W_act := (swWords c u).filter fun v ↦
    (Dynamics.wordMap w v '' _root_.closure V ∩ Metric.closedBall x u).Nonempty
  let cmin : ℝ := Finset.univ.inf' Finset.univ_nonempty c
  have hcmin0 : 0 < cmin := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ (hsim i).pos
  have hcl_sub : _root_.closure V ⊆ Metric.closedBall x₀ r₂ :=
    isClosed_closedBall.closure_subset_iff.mpr (hsub_ball.trans Metric.ball_subset_closedBall)
  have hcov_big : ∀ v ∈ W_act, Dynamics.wordMap w v '' V ⊆ Metric.ball x ((1 + 2 * r₂) * u) := by
    rintro v hv z ⟨y, hyV, rfl⟩
    obtain ⟨z₀, ⟨y₀, hy₀, rfl⟩, hz₀⟩ := (Finset.mem_filter.mp hv).2
    have hvu := (wordProd_swWords_bounds (fun i ↦ (hsim i).pos)
      (fun i ↦ (hsim i).lt_one) hu (Finset.mem_filter.mp hv).1).2
    have hyy₀ : dist y y₀ < 2 * r₂ := by
      have htri := dist_triangle y x₀ y₀; rw [dist_comm x₀ y₀] at htri
      linarith [Metric.mem_ball.mp (hsub_ball hyV), Metric.mem_closedBall.mp (hcl_sub hy₀)]
    have h1 :=
      (mul_le_mul_of_nonneg_right hvu dist_nonneg).trans_lt (mul_lt_mul_of_pos_left hyy₀ hu.1)
    have htri := dist_triangle (Dynamics.wordMap w v y) (Dynamics.wordMap w v y₀) x
    rw [dist_wordMap_of_sim hsim] at htri
    rw [Metric.mem_ball]; linarith [Metric.mem_closedBall.mp hz₀]
  have hsub_small (v : Dynamics.Word ι) (hv : v ∈ W_act) :
      Metric.ball (Dynamics.wordMap w v x₀) (r₁ * (cmin * u)) ⊆ Dynamics.wordMap w v '' V := by
    have hv_lo := (wordProd_swWords_bounds (fun i ↦ (hsim i).pos)
      (fun i ↦ (hsim i).lt_one) hu (Finset.mem_filter.mp hv).1).1
    refine (Metric.ball_subset_ball (mul_le_mul_of_nonneg_left hv_lo.le hr₁.le)).trans ?_
    rw [mul_comm r₁ (Dynamics.wordProd c v)]
    exact (ball_subset_image_of_sim_euclidean (Dynamics.wordProd_pos (fun i ↦ (hsim i).pos) v)
      (dist_wordMap_of_sim hsim v) x₀).trans (image_mono hball_sub)
  have hpw : (W_act : Set (Dynamics.Word ι)).PairwiseDisjoint fun v ↦
      Dynamics.wordMap w v '' V := fun v₁ hv₁ v₂ hv₂ hne ↦
    disjoint_wordMap_image_of_not_prefix_metric hsim hV_sub hV_disj v₁ v₂
      (fun hp ↦ hne (swWords_prefixFree (fun i ↦ (hsim i).pos) (fun i ↦ (hsim i).lt_one) hu
        (Finset.filter_subset _ _ hv₁) (Finset.filter_subset _ _ hv₂) hp))
      (fun hp ↦ hne (swWords_prefixFree (fun i ↦ (hsim i).pos) (fun i ↦ (hsim i).lt_one) hu
        (Finset.filter_subset _ _ hv₂) (Finset.filter_subset _ _ hv₁) hp).symm)
  have hopen (v : Dynamics.Word ι) : IsOpenMap (Dynamics.wordMap w v) := fun U hU ↦ by
    rw [Metric.isOpen_iff]; rintro _ ⟨a, haU, rfl⟩
    obtain ⟨r, hr0, hrU⟩ := Metric.isOpen_iff.mp hU a haU
    have hvp := Dynamics.wordProd_pos (fun i ↦ (hsim i).pos) v
    exact ⟨Dynamics.wordProd c v * r, mul_pos hvp hr0,
      (ball_subset_image_of_sim_euclidean hvp (dist_wordMap_of_sim hsim v) a).trans
        (image_mono hrU)⟩
  have hvol_unit_pos : 0 < volume (Metric.ball (0 : E) 1) :=
    Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr zero_lt_one)
  have hball_vol (y : EuclideanSpace ℝ (Fin d)) {ρ : ℝ} (hρ : 0 ≤ ρ) :
      volume (Metric.ball y ρ) = ENNReal.ofReal (ρ ^ d) * volume (Metric.ball (0 : E) 1) := by
    simpa [finrank_euclideanSpace_fin] using
      Measure.addHaar_ball (volume : Measure (EuclideanSpace ℝ (Fin d))) y hρ
  have hsum_le : (W_act.card : ℝ≥0∞) * ENNReal.ofReal ((r₁ * (cmin * u)) ^ d) *
        volume (Metric.ball (0 : E) 1) ≤
      ENNReal.ofReal (((1 + 2 * r₂) * u) ^ d) * volume (Metric.ball (0 : E) 1) := by
    have h1 : (W_act.card : ℝ≥0∞) * (ENNReal.ofReal ((r₁ * (cmin * u)) ^ d) *
          volume (Metric.ball (0 : E) 1)) ≤ ∑ v ∈ W_act, volume (Dynamics.wordMap w v '' V) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]; refine Finset.sum_le_sum fun v hv ↦ ?_
      exact (hball_vol _ (mul_nonneg hr₁.le (mul_nonneg hcmin0.le hu.1.le))).symm.trans_le
        (measure_mono (hsub_small v hv))
    rw [mul_assoc]; refine h1.trans <| (le_of_eq (measure_biUnion_finset hpw fun v _ ↦
      (hopen v V hV_open).measurableSet).symm).trans ?_
    exact (measure_mono (iUnion₂_subset hcov_big)).trans
      (hball_vol x (mul_nonneg (by linarith [hr₁.trans_le hr₁₂]) hu.1.le)).le
  have hcard_real : (W_act.card : ℝ) * (r₁ * (cmin * u)) ^ d ≤ ((1 + 2 * r₂) * u) ^ d := by
    have hcard_enn := (ENNReal.mul_le_mul_iff_left hvol_unit_pos.ne'
      Metric.isBounded_ball.measure_lt_top.ne).mp hsum_le
    have hnn : 0 ≤ ((1 + 2 * r₂) * u) ^ d :=
      pow_nonneg (mul_nonneg (by linarith [hr₁.trans_le hr₁₂]) hu.1.le) d
    rwa [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ENNReal.ofReal_le_ofReal_iff hnn] at hcard_enn
  have hcard_no_u : (W_act.card : ℝ) * (r₁ * cmin) ^ d ≤ (1 + 2 * r₂) ^ d := by
    refine le_of_mul_le_mul_right ?_ (pow_pos hu.1 d)
    rw [← mul_pow, show (W_act.card : ℝ) * (r₁ * cmin) ^ d * u ^ d =
      (W_act.card : ℝ) * (r₁ * (cmin * u)) ^ d by ring]
    exact hcard_real
  rw [div_pow]; exact (le_div_iff₀ (pow_pos (mul_pos hr₁ hcmin0) d)).mpr hcard_no_u

private lemma hausdorffMeasure_pos_and_dimH_ge_of_satisfiesOSC {d : ℕ} {ι : Type*} [Fintype ι]
    [Nonempty ι] {c : ι → ℝ} {w : ι → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hsim : ∀ i : ι, Dynamics.IsContractingSimilarity (c i) (w i))
    (hosc : Dynamics.SatisfiesOSC w) :
    let s := Dynamics.similarityDim c
    let F := ((Dynamics.isHyperbolicIFSWith_of_isContractingSimilarity hsim).attractor :
      Set (EuclideanSpace ℝ (Fin d)))
    0 < μH[s] F ∧ ENNReal.ofReal s ≤ dimH F := by
  classical
  intro s F; obtain ⟨V, hV_open, hV_bdd, hV_ne, hV_sub, hV_disj⟩ := hosc
  by_cases hd0 : d = 0
  · subst hd0; have hsub_ι : Subsingleton ι := ⟨fun i j ↦ by_contra fun hne ↦ by
      obtain ⟨v₀, hv₀⟩ := hV_ne
      exact Set.disjoint_left.mp (hV_disj hne) ⟨v₀, hv₀, rfl⟩
        ⟨v₀, hv₀, (Subsingleton.elim (w i v₀) (w j v₀)).symm⟩⟩
    let i₀ : ι := Classical.arbitrary ι
    have hdim0 : s = 0 := (Dynamics.eq_similarityDim_of_sum_rpow_eq_one (fun i ↦ (hsim i).pos)
      (fun i ↦ (hsim i).lt_one) le_rfl (by
        rw [Finset.sum_eq_single i₀ (fun i _ hi ↦ absurd (Subsingleton.elim i i₀) hi)
          (fun h ↦ absurd (Finset.mem_univ i₀) h), Real.rpow_zero])).symm
    obtain ⟨x₀, hx₀⟩ :=
      (Dynamics.isHyperbolicIFSWith_of_isContractingSimilarity hsim).attractor.nonempty
    have hFr : MeasureTheory.IsFrostmanMeasure (Measure.dirac x₀) s 1 1 :=
      MeasureTheory.isFrostmanMeasure_of_closedBall_le zero_lt_one ENNReal.one_ne_top fun _ _ _ ↦
        by rw [hdim0, ENNReal.rpow_zero, one_mul]; exact MeasureTheory.prob_le_one
    have hdirac_ne : (Measure.dirac x₀) F ≠ 0 := by
      rw [Measure.dirac_apply' _ (Dynamics.isHyperbolicIFSWith_of_isContractingSimilarity
        hsim).attractor.isCompact.measurableSet, Set.indicator_of_mem hx₀]; exact one_ne_zero
    exact ⟨pos_iff_ne_zero.mpr (hFr.hausdorffMeasure_ne_zero hdirac_ne),
      hFr.ofReal_le_dimH hdirac_ne⟩
  · have instNeZero : NeZero d := ⟨hd0⟩; let E := EuclideanSpace ℝ (Fin d)
    let hhyp := Dynamics.isHyperbolicIFSWith_of_isContractingSimilarity hsim
    have hF_clV : F ⊆ _root_.closure V := by
      dsimp only [F]; rw [hhyp.attractor_eq]
      exact Dynamics.attractor_subset_of_mapsTo hhyp.isHyperbolicIFS isClosed_closure hV_ne.closure
        fun i ↦ image_subset_iff.mp ((image_closure_subset_closure_image (hsim i).continuous).trans
          (closure_mono (hV_sub i)))
    obtain ⟨x₀, hx₀V⟩ := hV_ne; obtain ⟨r₁, hr₁, hball_sub⟩ := Metric.isOpen_iff.mp hV_open x₀ hx₀V
    obtain ⟨R₀, hR₀⟩ := hV_bdd.subset_ball x₀; let r₂ : ℝ := max R₀ r₁
    have hsub_ball : V ⊆ Metric.ball x₀ r₂ :=
      hR₀.trans (Metric.ball_subset_ball (le_max_left R₀ r₁))
    have hs0 : 0 ≤ s := Dynamics.similarityDim_nonneg c; let p : ι → ℝ := fun i ↦ (c i) ^ s
    have hp0 : ∀ i : ι, 0 < p i := fun i ↦ Real.rpow_pos_of_pos (hsim i).pos s
    have hp1 : ∑ i : ι, p i = 1 :=
      Dynamics.sum_rpow_similarityDim_eq_one (fun i ↦ (hsim i).pos) (fun i ↦ (hsim i).lt_one)
    let μ : Measure E := Dynamics.ifsInvariantMeasure hhyp p
    have hμ_F : μ F ≠ 0 := by
      have _ := Dynamics.isProbabilityMeasure_ifsInvariantMeasure hhyp (fun i ↦ (hp0 i).le) hp1
      rw [show μ F = 1 from Dynamics.ifsInvariantMeasure_attractor hhyp (fun i ↦ (hp0 i).le) hp1]
      exact one_ne_zero
    let cmin : ℝ := Finset.univ.inf' Finset.univ_nonempty c
    let C_real : ℝ := max 1 (((1 + 2 * r₂) / (r₁ * cmin)) ^ d)
    have hC1 : 1 ≤ C_real := le_max_left 1 _; let C : ℝ≥0∞ := ENNReal.ofReal C_real
    have hball_pos (x : E) (u : ℝ) (hu : u ∈ Ioc (0 : ℝ) 1) :
        μ (Metric.closedBall x u) ≤ C * ENNReal.ofReal u ^ s := by
      let _ : MeasurableSpace ι := ⊤; have _ : DiscreteMeasurableSpace ι := ⟨fun _ ↦ trivial⟩
      let ν : Measure (ℕ → ι) := Dynamics.bernoulliSymMeasure p; let π := Dynamics.ifsCodingMap hhyp
      have hπ : Dynamics.IsCodingMap w F π := Dynamics.isCodingMap_ifsCodingMap hhyp
      set W_act := (swWords c u).filter fun v ↦
        (Dynamics.wordMap w v '' _root_.closure V ∩ Metric.closedBall x u).Nonempty
      have hcov_cyl :
          π ⁻¹' Metric.closedBall x u ⊆ ⋃ v ∈ W_act, _root_.PiNat.wordCylinder v := fun ω hω ↦ by
        obtain ⟨v, ⟨hvW, hvseq⟩, _⟩ := existsUnique_swWords_prefix
          (fun i ↦ (hsim i).pos) (fun i ↦ (hsim i).lt_one) hu ω
        have hv_act : v ∈ W_act := Finset.mem_filter.mpr ⟨hvW, ⟨π ω, image_mono hF_clV (by
          simpa only [hvseq, Dynamics.ifsCell_def] using
            hπ.mem_ifsCell_seqRestrict ω v.length), hω⟩⟩
        refine mem_iUnion₂.mpr ⟨v, hv_act, _root_.PiNat.mem_wordCylinder_iff.mpr fun k hk ↦ ?_⟩
        have heq := seqRestrict_getElem_aux (ω := ω) (by simpa [hvseq] using hk)
        simp only [hvseq] at heq; exact heq.symm
      have hcyl_mass (v : Dynamics.Word ι) (hv : v ∈ swWords c u) :
          ν (_root_.PiNat.wordCylinder v) ≤ ENNReal.ofReal u ^ s := by
        rw [Dynamics.bernoulliSymMeasure_wordCylinder (fun i ↦ (hp0 i).le) hp1 v]; dsimp only [p]
        rw [← wordProd_rpow (fun i ↦ (hsim i).pos.le) s v, ENNReal.ofReal_rpow_of_pos hu.1]
        exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow
          (Dynamics.wordProd_nonneg (fun i ↦ (hsim i).pos.le) v)
          (wordProd_swWords_bounds (fun i ↦ (hsim i).pos) (fun i ↦ (hsim i).lt_one) hu hv).2 hs0)
      have hcard := card_swWords_active_euclidean_le hsim hV_open hV_sub hV_disj
        hr₁ (le_max_right R₀ r₁) hball_sub hsub_ball hu x
      have hmap : μ (Metric.closedBall x u) = ν (π ⁻¹' Metric.closedBall x u) := by
        dsimp only [μ, ν, π]; rw [Dynamics.ifsInvariantMeasure_def hhyp p,
          Measure.map_apply (Dynamics.measurable_ifsCodingMap hhyp) measurableSet_closedBall]
      refine (hmap.le.trans ((measure_mono hcov_cyl).trans
        (measure_biUnion_finset_le W_act _))).trans
        ((Finset.sum_le_sum fun v hv ↦ hcyl_mass v (Finset.filter_subset _ _ hv)).trans ?_)
      rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast]
      exact mul_le_mul_of_nonneg_right
        (ENNReal.ofReal_le_ofReal (hcard.trans (le_max_right 1 _))) zero_le
    have hFrost : MeasureTheory.IsFrostmanMeasure μ s C 1 := by
      refine MeasureTheory.isFrostmanMeasure_of_closedBall_le zero_lt_one ENNReal.ofReal_ne_top
        fun x ρ hρ1 ↦ ?_
      rcases eq_or_ne ρ 0 with rfl | hρ_ne
      · simp only [NNReal.coe_zero, ENNReal.coe_zero]
        rcases eq_or_lt_of_le hs0 with hs_zero | hs_pos
        · rw [← hs_zero, ENNReal.rpow_zero, mul_one]
          have _ := Dynamics.isProbabilityMeasure_ifsInvariantMeasure hhyp (fun i ↦ (hp0 i).le) hp1
          exact (measure_mono (subset_univ _)).trans
            (by rw [measure_univ, ← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hC1)
        · rw [ENNReal.zero_rpow_of_pos hs_pos, mul_zero]
          have h1 : Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((1 / 2 : ℝ) ^ (n + 1))) atTop (𝓝 0) :=
            ENNReal.ofReal_zero ▸ (ENNReal.continuous_ofReal.tendsto 0).comp
              ((_root_.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
                (tendsto_add_atTop_nat 1))
          have hCtop : C ≠ ⊤ := ENNReal.ofReal_ne_top
          refine le_of_tendsto_of_tendsto' tendsto_const_nhds (by
            simpa only [Function.comp_def, ENNReal.zero_rpow_of_pos hs_pos, mul_zero] using
              ENNReal.Tendsto.const_mul
                (((ENNReal.continuous_rpow_const (y := s)).tendsto 0).comp h1)
                (Or.inr hCtop)) fun n ↦ ?_
          have hu_mem : (1 / 2 : ℝ) ^ (n + 1) ∈ Ioc (0 : ℝ) 1 :=
            ⟨by positivity, pow_le_one₀ (by norm_num) (by norm_num)⟩
          exact (measure_mono (Metric.closedBall_subset_closedBall hu_mem.1.le)).trans
            (hball_pos x _ hu_mem)
      · rw [← ENNReal.ofReal_coe_nnreal]
        exact hball_pos x (ρ : ℝ)
          ⟨NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hρ_ne), NNReal.coe_le_coe.mpr hρ1⟩
    exact ⟨pos_iff_ne_zero.mpr (hFrost.hausdorffMeasure_ne_zero hμ_F), hFrost.ofReal_le_dimH hμ_F⟩

private lemma hausdorffMeasure_attractor_lt_top_of_sim {d : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι]
    {c : ι → ℝ} {w : ι → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hsim : ∀ i : ι, Dynamics.IsContractingSimilarity (c i) (w i)) :
    μH[Dynamics.similarityDim c]
      ((Dynamics.isHyperbolicIFSWith_of_isContractingSimilarity hsim).attractor :
        Set (EuclideanSpace ℝ (Fin d))) < ⊤ := by
  classical
  let E := EuclideanSpace ℝ (Fin d)
  let hhyp := Dynamics.isHyperbolicIFSWith_of_isContractingSimilarity hsim
  let F : Set E := (hhyp.attractor : Set E); let s : ℝ := Dynamics.similarityDim c
  have hs0 : 0 ≤ s := Dynamics.similarityDim_nonneg c; by_cases hD0 : Metric.diam F = 0
  · obtain ⟨x₀, hx₀⟩ := hhyp.attractor.nonempty
    have hF_sub : F ⊆ {x₀} := fun y hy ↦ dist_eq_zero.mp (le_antisymm
      ((Metric.dist_le_diam_of_mem hhyp.attractor.isCompact.isBounded hy hx₀).trans_eq hD0)
      dist_nonneg)
    refine (measure_mono hF_sub).trans_lt (lt_of_le_of_lt ?_ ENNReal.one_lt_top)
    rw [MeasureTheory.Measure.hausdorffMeasure_apply]
    refine iSup₂_le fun r _ ↦ iInf₂_le_of_le (fun n : ℕ ↦ if n = 0 then {x₀} else ∅)
      (fun y hy ↦ mem_iUnion.mpr ⟨0, by simpa using hy⟩)
      (iInf_le_of_le (fun n ↦ by dsimp only; split_ifs <;> simp) ?_)
    have h0 : (⨆ (_ : ({x₀} : Set E).Nonempty), Metric.ediam ({x₀} : Set E) ^ s) ≤ 1 := by
      simp only [Metric.ediam_singleton]
      rcases eq_or_lt_of_le hs0 with h | h
      · simp [← h]
      · simp [ENNReal.zero_rpow_of_pos h]
    exact (tsum_eq_single 0 fun n hn ↦ by simp [hn]).trans_le h0
  · have hD_pos : 0 < Metric.diam F := lt_of_le_of_ne Metric.diam_nonneg (Ne.symm hD0)
    let D : ℝ := Metric.diam F; have hsum : ∑ i : ι, (c i) ^ s = 1 :=
      Dynamics.sum_rpow_similarityDim_eq_one (fun i ↦ (hsim i).pos) (fun i ↦ (hsim i).lt_one)
    refine lt_of_le_of_lt ?_ (ENNReal.ofReal_lt_top : ENNReal.ofReal (D ^ s) < ⊤)
    rw [MeasureTheory.Measure.hausdorffMeasure_apply]; refine iSup₂_le fun r hr ↦ ?_
    let r₁ : ℝ≥0∞ := min r 1; have hr₁_pos : 0 < r₁ := lt_min hr zero_lt_one
    have hr₁_top : r₁ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
    let δ : ℝ := r₁.toReal; have hδ_pos : 0 < δ := ENNReal.toReal_pos hr₁_pos.ne' hr₁_top
    have hδ_le : ENNReal.ofReal δ ≤ r := (ENNReal.ofReal_toReal hr₁_top).symm ▸ min_le_left r 1
    let u : ℝ := min (δ / D) 1
    have hu : u ∈ Ioc (0 : ℝ) 1 := ⟨lt_min (div_pos hδ_pos hD_pos) zero_lt_one, min_le_right _ _⟩
    let W := swWords c u; let e : Fin W.card ≃ W := (Finset.equivFin W).symm
    let t : ℕ → Set E := fun n ↦ if h : n < W.card then Dynamics.wordMap w (e ⟨n, h⟩).1 '' F else ∅
    have hcov : F ⊆ ⋃ n, t n := fun x hx ↦ by
      dsimp only [F] at hx; rw [attractor_eq_iUnion_swWords hsim hu] at hx
      obtain ⟨v, hvW, y, hyF, rfl⟩ := mem_iUnion₂.mp hx
      exact mem_iUnion.mpr ⟨(e.symm ⟨v, hvW⟩).1, by
        simp only [t, (e.symm ⟨v, hvW⟩).2, ↓reduceDIte, Fin.eta, Equiv.apply_symm_apply]
        exact ⟨y, hyF, rfl⟩⟩
    have hediam_word (v : Dynamics.Word ι) :
        Metric.ediam (Dynamics.wordMap w v '' F) ≤ ENNReal.ofReal (Dynamics.wordProd c v * D) :=
      Metric.ediam_le fun a ⟨x, hxF, ha⟩ b ⟨y, hyF, hb⟩ ↦ by
        rw [← ha, ← hb, edist_dist, dist_wordMap_of_sim hsim]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
          (Metric.dist_le_diam_of_mem hhyp.attractor.isCompact.isBounded hxF hyF)
          (Dynamics.wordProd_nonneg (fun i ↦ (hsim i).pos.le) v))
    have hediam_le (n : ℕ) : Metric.ediam (t n) ≤ r := by
      dsimp only [t]; split_ifs with h
      · refine (hediam_word _).trans ((ENNReal.ofReal_le_ofReal ?_).trans hδ_le)
        calc Dynamics.wordProd c (e ⟨n, h⟩).1 * D ≤ u * D := mul_le_mul_of_nonneg_right
              (wordProd_swWords_bounds (fun i ↦ (hsim i).pos) (fun i ↦ (hsim i).lt_one) hu
                (e ⟨n, h⟩).2).2 hD_pos.le
          _ ≤ (δ / D) * D := mul_le_mul_of_nonneg_right (min_le_left _ _) hD_pos.le
          _ = δ := div_mul_cancel₀ δ hD_pos.ne'
      · simp
    refine iInf₂_le_of_le t hcov (iInf_le_of_le hediam_le ?_)
    rw [tsum_eq_sum (s := Finset.range W.card) fun n hn ↦ by
      have hnot : ¬ n < W.card := by simpa using hn
      dsimp only [t]; simp [hnot]]
    have hterm : ∑ n ∈ Finset.range W.card, ⨆ (_ : (t n).Nonempty), Metric.ediam (t n) ^ s ≤
        ∑ n ∈ Finset.range W.card, if h : n < W.card then
          ENNReal.ofReal ((Dynamics.wordProd c (e ⟨n, h⟩).1 * D) ^ s) else 0 :=
      Finset.sum_le_sum fun n hn ↦ by
        have h : n < W.card := Finset.mem_range.mp hn; simp only [t, h, ↓reduceDIte]
        refine iSup_le fun _ ↦ (ENNReal.rpow_le_rpow (hediam_word _) hs0).trans_eq ?_
        exact ENNReal.ofReal_rpow_of_pos
          (mul_pos (Dynamics.wordProd_pos (fun i ↦ (hsim i).pos) _) hD_pos)
    refine hterm.trans_eq ?_; rw [← Fin.sum_univ_eq_sum_range]
    let g : W → ℝ≥0∞ := fun v ↦ ENNReal.ofReal ((Dynamics.wordProd c v.1 * D) ^ s)
    have h1 : (∑ i : Fin W.card, if h : i.1 < W.card then g (e ⟨i.1, h⟩) else 0) =
        ∑ i : Fin W.card, g (e i) := Finset.sum_congr rfl fun i _ ↦ by simp [i.2]
    rw [h1, Fintype.sum_equiv e (fun i ↦ g (e i)) g fun _ ↦ rfl]; dsimp only [g]
    rw [Finset.sum_coe_sort W fun v ↦ ENNReal.ofReal ((Dynamics.wordProd c v * D) ^ s)]
    have hmul (v : Dynamics.Word ι) :
        ENNReal.ofReal ((Dynamics.wordProd c v * D) ^ s) =
          ENNReal.ofReal ((Dynamics.wordProd c v) ^ s * D ^ s) := by
      rw [Real.mul_rpow (Dynamics.wordProd_nonneg (fun i ↦ (hsim i).pos.le) v) hD_pos.le]
    rw [Finset.sum_congr rfl (fun v _ ↦ hmul v), ← ENNReal.ofReal_sum_of_nonneg (fun v _ ↦
      mul_nonneg (Real.rpow_nonneg (Dynamics.wordProd_nonneg (fun i ↦ (hsim i).pos.le) v) s)
        (Real.rpow_nonneg hD_pos.le s)), ← Finset.sum_mul,
      sum_swWords_rpow_eq_one (fun i ↦ (hsim i).pos) (fun i ↦ (hsim i).lt_one) hsum hu, one_mul]

/-- **Moran--Hutchinson Open Set Condition Theorem**: for a finite contracting-similarity IFS on
$\mathbb{R}^d$ satisfying the Open Set Condition, letting $s = \mathrm{similarityDim}(r)$ and $K$
be its unique compact attractor, $0 < \mu_{\mathrm{H}}^s(K) < \infty$ and
$\dim_{\mathrm{H}}(K) = \underline{\dim}_{\mathrm{B}}(K) = \overline{\dim}_{\mathrm{B}}(K) = s$. -/
theorem moranHutchinson_openSetCondition_hausdorffDim {d : ℕ} {ι : Type u} [Fintype ι]
    [Nonempty ι] (ifs : ContractionIFS ι (EuclideanSpace ℝ (Fin d)))
    (hsim : IsSimilarityIFS ifs) (hosc : Dynamics.SatisfiesOSC ifs.map) :
    let s := Dynamics.similarityDim (fun i ↦ (ifs.ratio i : ℝ))
    let K := (ifs.attractor : Set (EuclideanSpace ℝ (Fin d)))
    0 < μH[s] K ∧ μH[s] K < ⊤ ∧ dimH K = ENNReal.ofReal s ∧
      Metric.lowerBoxDim K = ENNReal.ofReal s ∧ Metric.upperBoxDim K = ENNReal.ofReal s := by
  intro s K
  have hsim' : ∀ i : ι, Dynamics.IsContractingSimilarity (ifs.ratio i : ℝ) (ifs.map i) :=
    fun i ↦ hsim.isContractingSimilarity i
  rw [show K = ((Dynamics.isHyperbolicIFSWith_of_isContractingSimilarity hsim').attractor :
      Set (EuclideanSpace ℝ (Fin d))) from
    congrArg SetLike.coe (ifs.attractor_eq_isHyperbolicIFSWith_attractor _)]
  obtain ⟨hpos, hdim_ge⟩ := hausdorffMeasure_pos_and_dimH_ge_of_satisfiesOSC hsim' hosc
  have hlt := hausdorffMeasure_attractor_lt_top_of_sim hsim'
  have hub := upperBoxDim_attractor_le_similarityDim_aux hsim'
  let F := ((Dynamics.isHyperbolicIFSWith_of_isContractingSimilarity hsim').attractor :
    Set (EuclideanSpace ℝ (Fin d)))
  exact ⟨hpos, hlt, le_antisymm ((Metric.dimH_le_lowerBoxDim F).trans
      ((Metric.lowerBoxDim_le_upperBoxDim F).trans hub)) hdim_ge,
    le_antisymm ((Metric.lowerBoxDim_le_upperBoxDim F).trans hub)
      (hdim_ge.trans (Metric.dimH_le_lowerBoxDim F)),
    le_antisymm hub (hdim_ge.trans
      ((Metric.dimH_le_lowerBoxDim F).trans (Metric.lowerBoxDim_le_upperBoxDim F)))⟩

end MoranHutchinsonOSC

end Dynamics
