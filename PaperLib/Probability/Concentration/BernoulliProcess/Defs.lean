/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.CentralLimitTheorem.RademacherSeriesCLT
public import Mathlib.Analysis.Normed.Lp.lpSpace

import PaperLib.Probability.GenericChaining.Defs
import TauCeti.Analysis.Normed.Lp.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration

/-!
# Bernoulli Processes on $\ell^2$: Canonical Series and Expectation Functional $b(T)$

Foundational layer for Bernoulli processes indexed by subsets of $\ell^2(\Lambda)$
(`lp (fun _ : Λ ↦ ℝ) 2`) on a countable coordinate set $\Lambda$:

1. **Canonical Rademacher series on $\ell^2(\Lambda)$**: builds a monotone finite exhaustion
   `canonicalExhaustion` of any `[Countable ι]` type, defines `bernoulliRV t` on
   `RademacherSeq ι` using `ProbabilityTheory.rademacherSeries` and
   `ProbabilityTheory.rademacherSeqMeasure`, proves exhaustion-invariance, `L²` isometry, linearity,
   and measure-preserving coordinate reindexing and disjoint-sum splitting.
2. **Bernoulli supremum functional $b(T)$**: defines `finsetBernoulliSup`, `ennrealBernoulliSup`,
   and `bernoulliSup`, proves translation invariance, agreement with the integrable `iSup` on
   countable subsets, and the $L^1$ Khintchine and diameter bound $\mathrm{diam}_2(T) \le 4 b(T)$
   via the fourth-moment inequality and polynomial inequality $u^4 - 3 k^2 u^2 + 2 k^3 u \ge 0$.
3. **Witnesses on $\ell^2(\mathbb{N})$**: exact evaluation `bernoulliSup_zero_single_zero` and
   positivity `bernoulliSup_zero_single_zero_pos`.

## Main declarations

* **Canonical series**: `PaperLib.ProbabilityTheory.canonicalExhaustion`,
  `rademacherSeries_ae_eq_of_exhaustion`, `bernoulliRV`, `bernoulliRV_def`,
  `measurable_bernoulliRV`, `memLp_two_bernoulliRV`, `integrable_bernoulliRV`,
  `integral_bernoulliRV`, `integral_bernoulliRV_mul`, `integral_sq_bernoulliRV_sub`,
  `integral_sq_bernoulliRV_sub_sum`, `measurePreserving_rademacherSeq_comp_equiv`,
  `measurePreserving_rademacherSeq_sum`, `bernoulliRV_sum_ae`.
* **Bernoulli supremum & Khintchine diameter**: `PaperLib.ProbabilityTheory.finsetBernoulliSup`,
  `ennrealBernoulliSup`, `bernoulliSup`, `ennrealBernoulliSup_eq_lintegral_iSup`,
  `bernoulliSup_eq_integral_iSup`, `bernoulliSup_pair_eq`,
  `norm_sub_le_four_mul_bernoulliSup_pair`, `dist_le_four_mul_bernoulliSup`,
  `diam_le_four_mul_bernoulliSup`.
* **Witnesses**: `PaperLib.ProbabilityTheory.bernoulliSup_zero_single_zero`,
  `bernoulliSup_zero_single_zero_pos`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Pointwise Topology

namespace PaperLib.ProbabilityTheory

/-! ### 1. Canonical Exhaustions and Rademacher Series on `ℓ²(ι)` -/

section CanonicalSeries

/-- Canonical monotone exhaustion by finite subsets of any countable type `ι`. -/
noncomputable def canonicalExhaustion (ι : Type*) [Countable ι] (n : ℕ) : Finset ι := by
  classical
  let _ : Encodable ι := Encodable.ofCountable ι
  exact (Finset.range n).biUnion fun k ↦ (Encodable.decode (α := ι) k).toFinset

/-- Definitional unfolding of `canonicalExhaustion`. -/
theorem canonicalExhaustion_def (ι : Type*) [Countable ι] (n : ℕ) :
    canonicalExhaustion ι n = by
      classical
      let _ : Encodable ι := Encodable.ofCountable ι
      exact (Finset.range n).biUnion fun k ↦ (Encodable.decode (α := ι) k).toFinset := by
  rfl

/-- `canonicalExhaustion ι` is monotone in `n`. -/
theorem canonicalExhaustion_mono (ι : Type*) [Countable ι] :
    Monotone (canonicalExhaustion ι) := by
  classical
  intro m n hmn
  dsimp only [canonicalExhaustion]
  exact Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.range_mono hmn)

/-- The union of `canonicalExhaustion ι n` over `n : ℕ` is `Set.univ`. -/
theorem iUnion_canonicalExhaustion (ι : Type*) [Countable ι] :
    ⋃ n : ℕ, (canonicalExhaustion ι n : Set ι) = Set.univ := by
  classical
  ext i
  simp only [Set.mem_iUnion, Finset.mem_coe, Set.mem_univ, iff_true]
  let _ : Encodable ι := Encodable.ofCountable ι
  refine ⟨Encodable.encode i + 1, ?_⟩
  simp only [canonicalExhaustion, Finset.mem_biUnion, Finset.mem_range]
  exact ⟨Encodable.encode i, Nat.lt_succ_self _, by simp⟩

private lemma exists_subset_exhaustion {ι : Type*} {F : ℕ → Finset ι} (hF_mono : Monotone F)
    (hF_cov : ⋃ n, (F n : Set ι) = Set.univ) (s : Finset ι) : ∃ N, s ⊆ F N := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨0, Finset.empty_subset _⟩
  | @insert a t _ ih =>
    obtain ⟨N₁, hN₁⟩ := ih
    have ha : a ∈ ⋃ n, (F n : Set ι) := hF_cov ▸ Set.mem_univ a
    obtain ⟨N₂, hN₂⟩ := Set.mem_iUnion.mp ha
    exact ⟨max N₁ N₂, Finset.insert_subset_iff.mpr
      ⟨hF_mono (le_max_right N₁ N₂) hN₂, hN₁.trans (hF_mono (le_max_left N₁ N₂))⟩⟩

private lemma tendsto_finset_exhaustion' {ι : Type*} {F : ℕ → Finset ι} (hF_mono : Monotone F)
    (hF_cov : ⋃ n, (F n : Set ι) = Set.univ) : Tendsto F atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro s
  obtain ⟨N, hN⟩ := exists_subset_exhaustion hF_mono hF_cov s
  exact ⟨N, fun n hn ↦ hN.trans (hF_mono hn)⟩

private lemma rademacherSeries_eq_finsetSum_of_subset {ι : Type*} [DecidableEq ι]
    {F : ℕ → Finset ι} (hF_mono : Monotone F) (hF_cov : ⋃ n, (F n : Set ι) = Set.univ)
    (w : ι → ℝ) (s : Finset ι) (ω : RademacherSeq ι) :
    rademacherSeries ι F (fun i ↦ if i ∈ s then w i else 0) ω = ∑ i ∈ s, w i * ω i := by
  obtain ⟨N, hN⟩ := exists_subset_exhaustion hF_mono hF_cov s
  rw [rademacherSeries_def]
  refine Filter.Tendsto.limUnder_eq
    (tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩))
  have hsFn : s ⊆ F n := hN.trans (hF_mono hn)
  dsimp only
  simp only [ite_mul, zero_mul]
  rw [← Finset.sum_filter]
  have hfilt : (F n).filter (fun i ↦ i ∈ s) = s := by
    ext i; simp only [Finset.mem_filter]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨hsFn h, h⟩⟩
  rw [hfilt]

private lemma integral_sq_rademacherSeries_sub_sum {ι : Type*} {F : ℕ → Finset ι}
    (hF_mono : Monotone F) (hF_cov : ⋃ n, (F n : Set ι) = Set.univ)
    {w : ι → ℝ} (hw : Summable fun i ↦ w i ^ 2) (s : Finset ι) :
    ∫ ω, (rademacherSeries ι F w ω - ∑ i ∈ s, w i * ω i) ^ 2 ∂(rademacherSeqMeasure ι) =
      (∑' i, w i ^ 2) - ∑ i ∈ s, w i ^ 2 := by
  classical
  let μ := rademacherSeqMeasure ι
  let ws : ι → ℝ := fun i ↦ if i ∈ s then w i else 0
  have hws : Summable fun i ↦ ws i ^ 2 :=
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _)
      (fun i ↦ by dsimp only [ws]; split_ifs <;> simp [sq_nonneg]) hw
  have hfs_eq : ∀ ω, rademacherSeries ι F ws ω = ∑ i ∈ s, w i * ω i :=
    rademacherSeries_eq_finsetSum_of_subset hF_mono hF_cov w s
  have hf_mem := memLp_two_rademacherSeries hF_mono hF_cov hw
  have hfs_mem := memLp_two_rademacherSeries hF_mono hF_cov hws
  have h1 : ∫ ω, rademacherSeries ι F w ω ^ 2 ∂μ = ∑' i, w i ^ 2 := by
    simpa only [sq] using integral_rademacherSeries_mul hF_mono hF_cov hw hw
  have h2 : ∫ ω, rademacherSeries ι F w ω * rademacherSeries ι F ws ω ∂μ =
      ∑ i ∈ s, w i ^ 2 := by
    rw [integral_rademacherSeries_mul hF_mono hF_cov hw hws]
    have hfin : (fun i ↦ w i * ws i) = fun i ↦ if i ∈ s then w i ^ 2 else 0 := by
      ext i; dsimp only [ws]; split_ifs <;> ring
    rw [hfin, tsum_eq_sum (s := s) (fun i hi ↦ ite_eq_right fun h ↦ hi h)]
    exact Finset.sum_congr rfl fun i hi ↦ by simp [hi]
  have h3 : ∫ ω, rademacherSeries ι F ws ω ^ 2 ∂μ = ∑ i ∈ s, w i ^ 2 := by
    simp only [hfs_eq]
    dsimp only [μ]
    exact integral_sq_sum_rademacherSeq ι s w
  have h_expand : (fun ω ↦ (rademacherSeries ι F w ω - ∑ i ∈ s, w i * ω i) ^ 2) =
      fun ω ↦ (rademacherSeries ι F w ω ^ 2 -
        2 * (rademacherSeries ι F w ω * rademacherSeries ι F ws ω)) +
        rademacherSeries ι F ws ω ^ 2 := by
    ext ω; rw [← hfs_eq ω]; ring
  have hint_sq : Integrable (fun ω ↦ rademacherSeries ι F w ω ^ 2) μ := hf_mem.integrable_sq
  have hint_cross :
      Integrable (fun ω ↦ 2 * (rademacherSeries ι F w ω * rademacherSeries ι F ws ω)) μ :=
    (hf_mem.integrable_mul hfs_mem).const_mul 2
  have hint_sub : Integrable (fun ω ↦ rademacherSeries ι F w ω ^ 2 -
      2 * (rademacherSeries ι F w ω * rademacherSeries ι F ws ω)) μ := hint_sq.sub hint_cross
  have hint_ws : Integrable (fun ω ↦ rademacherSeries ι F ws ω ^ 2) μ := hfs_mem.integrable_sq
  rw [h_expand, integral_add hint_sub hint_ws, integral_sub hint_sq hint_cross,
    integral_const_mul, h1, h2, h3]
  ring

/-- Any two monotone finite exhaustions of `ι` define almost-everywhere equal square-summable
Rademacher series under `rademacherSeqMeasure ι`. -/
theorem rademacherSeries_ae_eq_of_exhaustion {ι : Type*} {F G : ℕ → Finset ι}
    (hF_mono : Monotone F) (hF_cov : ⋃ n, (F n : Set ι) = Set.univ)
    (hG_mono : Monotone G) (hG_cov : ⋃ n, (G n : Set ι) = Set.univ)
    {w : ι → ℝ} (hw : Summable fun i ↦ w i ^ 2) :
    rademacherSeries ι F w =ᵐ[rademacherSeqMeasure ι] rademacherSeries ι G w := by
  classical
  let μ := rademacherSeqMeasure ι
  let f := rademacherSeries ι F w
  let g := rademacherSeries ι G w
  have hf_mem := memLp_two_rademacherSeries hF_mono hF_cov hw
  have hg_mem := memLp_two_rademacherSeries hG_mono hG_cov hw
  have h_int_eq_zero : ∫ ω, (f ω - g ω) ^ 2 ∂μ = 0 := by
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (integral_nonneg fun _ ↦ sq_nonneg _)
    rw [zero_add]
    have hsum_lim : Tendsto (fun n ↦ ∑ i ∈ F n, w i ^ 2) atTop (𝓝 (∑' i, w i ^ 2)) :=
      hw.hasSum.comp (tendsto_finset_exhaustion' hF_mono hF_cov)
    have htend : Tendsto (fun n ↦ (∑' i, w i ^ 2) - ∑ i ∈ F n, w i ^ 2) atTop (𝓝 0) := by
      convert (tendsto_const_nhds (x := ∑' i, w i ^ 2)).sub hsum_lim using 1
      rw [sub_self]
    obtain ⟨n, hn⟩ := (htend.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < ε / 4))).exists
    let s : Finset ι := F n
    let S : RademacherSeq ι → ℝ := fun ω ↦ ∑ i ∈ s, w i * ω i
    have hS_mem : MemLp S 2 μ := by
      have hws : Summable fun i ↦ (if i ∈ s then w i else 0) ^ 2 :=
        Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _)
          (fun _ ↦ by split_ifs <;> simp [sq_nonneg]) hw
      convert memLp_two_rademacherSeries hF_mono hF_cov hws using 1
      ext ω; exact (rademacherSeries_eq_finsetSum_of_subset hF_mono hF_cov w s ω).symm
    have h_le_pt : ∀ ω, (f ω - g ω) ^ 2 ≤ 2 * (f ω - S ω) ^ 2 + 2 * (g ω - S ω) ^ 2 := fun ω ↦ by
      nlinarith [sq_nonneg ((f ω - S ω) + (g ω - S ω))]
    have h1 : Integrable (fun ω ↦ (f ω - S ω) ^ 2) μ := (hf_mem.sub hS_mem).integrable_sq
    have h2 : Integrable (fun ω ↦ (g ω - S ω) ^ 2) μ := (hg_mem.sub hS_mem).integrable_sq
    have hmono : ∫ ω, (f ω - g ω) ^ 2 ∂μ ≤
        ∫ ω, (2 * (f ω - S ω) ^ 2 + 2 * (g ω - S ω) ^ 2) ∂μ :=
      integral_mono (hf_mem.sub hg_mem).integrable_sq ((h1.const_mul 2).add (h2.const_mul 2))
        h_le_pt
    rw [integral_add (h1.const_mul 2) (h2.const_mul 2), integral_const_mul, integral_const_mul,
      integral_sq_rademacherSeries_sub_sum hF_mono hF_cov hw s,
      integral_sq_rademacherSeries_sub_sum hG_mono hG_cov hw s] at hmono
    linarith [show (∑' i, w i ^ 2) - ∑ i ∈ s, w i ^ 2 < ε / 4 from hn]
  have hae := (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _)
    (hf_mem.sub hg_mem).integrable_sq).mp h_int_eq_zero
  filter_upwards [hae] with ω hω
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hω)

private lemma summable_sq_of_lp {ι : Type*} (t : lp (fun _ : ι ↦ ℝ) 2) :
    Summable fun i ↦ t i ^ 2 := by
  simpa [Real.rpow_two] using (lp.memℓp t).summable (by norm_num)

private lemma tsum_sq_eq_norm_sq_lp {ι : Type*} (t : lp (fun _ : ι ↦ ℝ) 2) :
    ∑' i, t i ^ 2 = ‖t‖ ^ 2 := by
  simpa [Real.rpow_two] using (lp.norm_rpow_eq_tsum (by norm_num) t).symm

/-- Canonical Rademacher random variable `X_t = ∑_i t_i ε_i` associated to `t ∈ ℓ²(ι)`. -/
noncomputable def bernoulliRV {ι : Type*} [Countable ι] (t : lp (fun _ : ι ↦ ℝ) 2) :
    RademacherSeq ι → ℝ :=
  rademacherSeries ι (canonicalExhaustion ι) t

/-- Definitional unfolding of `bernoulliRV`. -/
theorem bernoulliRV_def {ι : Type*} [Countable ι] (t : lp (fun _ : ι ↦ ℝ) 2) :
    bernoulliRV t = rademacherSeries ι (canonicalExhaustion ι) t := by
  rfl

/-- Measurability of `bernoulliRV t`. -/
@[fun_prop]
theorem measurable_bernoulliRV {ι : Type*} [Countable ι] (t : lp (fun _ : ι ↦ ℝ) 2) :
    Measurable (bernoulliRV t) :=
  measurable_rademacherSeries ι (canonicalExhaustion ι) t

/-- `bernoulliRV t` belongs to `L²(rademacherSeqMeasure ι)`. -/
theorem memLp_two_bernoulliRV {ι : Type*} [Countable ι] (t : lp (fun _ : ι ↦ ℝ) 2) :
    MemLp (bernoulliRV t) 2 (rademacherSeqMeasure ι) :=
  memLp_two_rademacherSeries (canonicalExhaustion_mono ι) (iUnion_canonicalExhaustion ι)
    (summable_sq_of_lp t)

/-- `bernoulliRV t` is integrable under `rademacherSeqMeasure ι`. -/
theorem integrable_bernoulliRV {ι : Type*} [Countable ι] (t : lp (fun _ : ι ↦ ℝ) 2) :
    Integrable (bernoulliRV t) (rademacherSeqMeasure ι) :=
  (memLp_two_bernoulliRV t).integrable one_le_two

/-- `bernoulliRV 0` is identically `0`. -/
@[simp, grind =]
theorem bernoulliRV_zero {ι : Type*} [Countable ι] (ω : RademacherSeq ι) :
    bernoulliRV (0 : lp (fun _ : ι ↦ ℝ) 2) ω = 0 :=
  rademacherSeries_zero ι (canonicalExhaustion ι) ω

/-- `bernoulliRV t` has mean `0`. -/
@[simp, grind =]
theorem integral_bernoulliRV {ι : Type*} [Countable ι] (t : lp (fun _ : ι ↦ ℝ) 2) :
    ∫ ω, bernoulliRV t ω ∂(rademacherSeqMeasure ι) = 0 :=
  integral_rademacherSeries_eq_zero (canonicalExhaustion_mono ι) (iUnion_canonicalExhaustion ι)
    (summable_sq_of_lp t)

/-- Exact `L²` inner-product covariance of `bernoulliRV t` and `bernoulliRV s`. -/
theorem integral_bernoulliRV_mul {ι : Type*} [Countable ι] (t s : lp (fun _ : ι ↦ ℝ) 2) :
    ∫ ω, bernoulliRV t ω * bernoulliRV s ω ∂(rademacherSeqMeasure ι) = ∑' i, t i * s i :=
  integral_rademacherSeries_mul (canonicalExhaustion_mono ι) (iUnion_canonicalExhaustion ι)
    (summable_sq_of_lp t) (summable_sq_of_lp s)

/-- `bernoulliRV t` converges a.e. along any monotone finite exhaustion of `ι`. -/
theorem ae_tendsto_bernoulliRV_of_exhaustion {ι : Type*} [Countable ι] {F : ℕ → Finset ι}
    (hF_mono : Monotone F) (hF_cov : ⋃ n, (F n : Set ι) = Set.univ)
    (t : lp (fun _ : ι ↦ ℝ) 2) :
    ∀ᵐ ω ∂(rademacherSeqMeasure ι),
      Tendsto (fun n ↦ ∑ i ∈ F n, t i * ω i) atTop (𝓝 (bernoulliRV t ω)) := by
  have hae1 := ae_tendsto_rademacherSeries hF_mono hF_cov (summable_sq_of_lp t)
  have hae2 := rademacherSeries_ae_eq_of_exhaustion (canonicalExhaustion_mono ι)
    (iUnion_canonicalExhaustion ι) hF_mono hF_cov (summable_sq_of_lp t)
  filter_upwards [hae1, hae2] with ω hω1 hω2
  rwa [bernoulliRV_def, hω2]

/-- `bernoulliRV t` agrees a.e. with `rademacherSeries ι F t` for any exhaustion `F`. -/
theorem bernoulliRV_ae_eq_rademacherSeries {ι : Type*} [Countable ι] {F : ℕ → Finset ι}
    (hF_mono : Monotone F) (hF_cov : ⋃ n, (F n : Set ι) = Set.univ)
    (t : lp (fun _ : ι ↦ ℝ) 2) :
    bernoulliRV t =ᵐ[rademacherSeqMeasure ι] rademacherSeries ι F t :=
  rademacherSeries_ae_eq_of_exhaustion (canonicalExhaustion_mono ι)
    (iUnion_canonicalExhaustion ι) hF_mono hF_cov (summable_sq_of_lp t)

/-- Almost-everywhere additivity of `bernoulliRV`. -/
theorem bernoulliRV_add_ae {ι : Type*} [Countable ι] (s t : lp (fun _ : ι ↦ ℝ) 2) :
    bernoulliRV (s + t) =ᵐ[rademacherSeqMeasure ι] fun ω ↦ bernoulliRV s ω + bernoulliRV t ω := by
  have hs := ae_tendsto_bernoulliRV_of_exhaustion (canonicalExhaustion_mono ι)
    (iUnion_canonicalExhaustion ι) s
  have ht := ae_tendsto_bernoulliRV_of_exhaustion (canonicalExhaustion_mono ι)
    (iUnion_canonicalExhaustion ι) t
  have hst := ae_tendsto_bernoulliRV_of_exhaustion (canonicalExhaustion_mono ι)
    (iUnion_canonicalExhaustion ι) (s + t)
  filter_upwards [hs, ht, hst] with ω hωs hωt hωst
  have hsum : Tendsto (fun n ↦ ∑ i ∈ canonicalExhaustion ι n, (s + t) i * ω i) atTop
      (𝓝 (bernoulliRV s ω + bernoulliRV t ω)) := by
    refine (hωs.add hωt).congr fun n ↦ ?_
    simp only [lp.coeFn_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  exact tendsto_nhds_unique hωst hsum

/-- Almost-everywhere negation of `bernoulliRV`. -/
theorem bernoulliRV_neg_ae {ι : Type*} [Countable ι] (t : lp (fun _ : ι ↦ ℝ) 2) :
    bernoulliRV (-t) =ᵐ[rademacherSeqMeasure ι] fun ω ↦ -bernoulliRV t ω := by
  have ht := ae_tendsto_bernoulliRV_of_exhaustion (canonicalExhaustion_mono ι)
    (iUnion_canonicalExhaustion ι) t
  have hnt := ae_tendsto_bernoulliRV_of_exhaustion (canonicalExhaustion_mono ι)
    (iUnion_canonicalExhaustion ι) (-t)
  filter_upwards [ht, hnt] with ω hωt hωnt
  have hlim : Tendsto (fun n ↦ ∑ i ∈ canonicalExhaustion ι n, (-t) i * ω i) atTop
      (𝓝 (-bernoulliRV t ω)) := by
    refine hωt.neg.congr fun n ↦ ?_
    simp only [lp.coeFn_neg, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]
  exact tendsto_nhds_unique hωnt hlim

/-- Almost-everywhere subtraction of `bernoulliRV`. -/
theorem bernoulliRV_sub_ae {ι : Type*} [Countable ι] (s t : lp (fun _ : ι ↦ ℝ) 2) :
    bernoulliRV (s - t) =ᵐ[rademacherSeqMeasure ι] fun ω ↦ bernoulliRV s ω - bernoulliRV t ω := by
  have h1 := bernoulliRV_add_ae s (-t)
  have h2 := bernoulliRV_neg_ae t
  filter_upwards [h1, h2] with ω hω1 hω2
  rw [sub_eq_add_neg, hω1, hω2, sub_eq_add_neg]

/-- Almost-everywhere scalar multiplication of `bernoulliRV`. -/
theorem bernoulliRV_smul_ae {ι : Type*} [Countable ι] (c : ℝ) (t : lp (fun _ : ι ↦ ℝ) 2) :
    bernoulliRV (c • t) =ᵐ[rademacherSeqMeasure ι] fun ω ↦ c * bernoulliRV t ω := by
  have ht := ae_tendsto_bernoulliRV_of_exhaustion (canonicalExhaustion_mono ι)
    (iUnion_canonicalExhaustion ι) t
  have hct := ae_tendsto_bernoulliRV_of_exhaustion (canonicalExhaustion_mono ι)
    (iUnion_canonicalExhaustion ι) (c • t)
  filter_upwards [ht, hct] with ω hωt hωct
  have hlim : Tendsto (fun n ↦ ∑ i ∈ canonicalExhaustion ι n, (c • t) i * ω i) atTop
      (𝓝 (c * bernoulliRV t ω)) := by
    refine (tendsto_const_nhds.mul hωt).congr fun n ↦ ?_
    simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]
  exact tendsto_nhds_unique hωct hlim

/-- Exact `L²` tail approximation error against any finite partial sum `s : Finset ι`. -/
theorem integral_sq_bernoulliRV_sub_sum {ι : Type*} [Countable ι] (t : lp (fun _ : ι ↦ ℝ) 2)
    (s : Finset ι) :
    ∫ ω, (bernoulliRV t ω - ∑ i ∈ s, t i * ω i) ^ 2 ∂(rademacherSeqMeasure ι) =
      ‖t‖ ^ 2 - ∑ i ∈ s, t i ^ 2 := by
  rw [← tsum_sq_eq_norm_sq_lp t]
  exact integral_sq_rademacherSeries_sub_sum (canonicalExhaustion_mono ι)
    (iUnion_canonicalExhaustion ι) (summable_sq_of_lp t) s

private lemma tsum_mul_self_lp {ι : Type*} (t : lp (fun _ : ι ↦ ℝ) 2) :
    ∑' i, t i * t i = ‖t‖ ^ 2 := by
  simpa only [sq] using tsum_sq_eq_norm_sq_lp t

/-- Exact `L²` increment identity `∫ (X_t - X_s)² = ‖t - s‖²`. -/
theorem integral_sq_bernoulliRV_sub {ι : Type*} [Countable ι] (t s : lp (fun _ : ι ↦ ℝ) 2) :
    ∫ ω, (bernoulliRV t ω - bernoulliRV s ω) ^ 2 ∂(rademacherSeqMeasure ι) = ‖t - s‖ ^ 2 := by
  have hsub := bernoulliRV_sub_ae t s
  have hsq : (fun ω ↦ (bernoulliRV t ω - bernoulliRV s ω) ^ 2) =ᵐ[rademacherSeqMeasure ι]
      fun ω ↦ bernoulliRV (t - s) ω * bernoulliRV (t - s) ω := by
    filter_upwards [hsub] with ω hω
    rw [← hω, sq]
  rw [integral_congr_ae hsq, integral_bernoulliRV_mul, tsum_mul_self_lp (t - s)]

/-- Reindexing coordinates along an equivalence `e : ι' ≃ ι` preserves `rademacherSeqMeasure`. -/
theorem measurePreserving_rademacherSeq_comp_equiv {ι ι' : Type*} (e : ι' ≃ ι) :
    MeasurePreserving (fun ω : RademacherSeq ι ↦ fun j : ι' ↦ ω (e j))
      (rademacherSeqMeasure ι) (rademacherSeqMeasure ι') := by
  refine ⟨measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (e j), ?_⟩
  rw [rademacherSeqMeasure_def, rademacherSeqMeasure_def]
  exact Measure.map_infinitePi_infinitePi_of_inj
    (P := fun _ : ι ↦ TauCeti.Probability.rademacherMeasure) e.injective

/-- Reindexing `bernoulliRV` along `e : ι' ≃ ι` agrees a.e. with pulling back `bernoulliRV`. -/
theorem bernoulliRV_comp_equiv_ae {ι ι' : Type*} [Countable ι] [Countable ι'] (e : ι' ≃ ι)
    (t : lp (fun _ : ι ↦ ℝ) 2) (t' : lp (fun _ : ι' ↦ ℝ) 2) (ht : ∀ j, t' j = t (e j)) :
    (fun ω : RademacherSeq ι ↦ bernoulliRV t' (fun j ↦ ω (e j))) =ᵐ[rademacherSeqMeasure ι]
      bernoulliRV t := by
  classical
  let F : ℕ → Finset ι := fun n ↦ (canonicalExhaustion ι' n).image e
  have hF_mono : Monotone F := fun m n hmn ↦
    Finset.image_subset_image (canonicalExhaustion_mono ι' hmn)
  have hF_cov : ⋃ n, (F n : Set ι) = Set.univ := by
    ext i; simp only [F, Finset.coe_image, Set.mem_iUnion, Set.mem_image, Set.mem_univ, iff_true]
    have hi : e.symm i ∈ ⋃ n, (canonicalExhaustion ι' n : Set ι') :=
      (iUnion_canonicalExhaustion ι').symm ▸ Set.mem_univ _
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hi
    exact ⟨n, e.symm i, hn, e.apply_symm_apply i⟩
  have hae1 :
      (fun ω : RademacherSeq ι ↦ bernoulliRV t' (fun j ↦ ω (e j))) =ᵐ[rademacherSeqMeasure ι]
        rademacherSeries ι F t := by
    have hmp := measurePreserving_rademacherSeq_comp_equiv e
    have ht' := hmp.quasiMeasurePreserving.ae
      (ae_tendsto_bernoulliRV_of_exhaustion (canonicalExhaustion_mono ι')
        (iUnion_canonicalExhaustion ι') t')
    have hF := ae_tendsto_rademacherSeries hF_mono hF_cov (summable_sq_of_lp t)
    filter_upwards [ht', hF] with ω hω1 hω2
    have hsum : Tendsto (fun n ↦ ∑ i ∈ F n, t i * ω i) atTop
        (𝓝 (bernoulliRV t' (fun j ↦ ω (e j)))) := by
      refine hω1.congr fun n ↦ ?_
      dsimp only [F]
      rw [Finset.sum_image (fun a _ b _ hab ↦ e.injective hab)]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [ht j]
    exact tendsto_nhds_unique hsum hω2
  exact hae1.trans (bernoulliRV_ae_eq_rademacherSeries hF_mono hF_cov t).symm

/-- Disjoint-sum splitting of `RademacherSeq (ι₁ ⊕ ι₂)` into `RademacherSeq ι₁ × RademacherSeq ι₂`
preserves the canonical Rademacher product measure. -/
theorem measurePreserving_rademacherSeq_sum (ι₁ ι₂ : Type*) :
    MeasurePreserving (fun ω : RademacherSeq (ι₁ ⊕ ι₂) ↦
        (fun i : ι₁ ↦ ω (.inl i), fun j : ι₂ ↦ ω (.inr j)))
      (rademacherSeqMeasure (ι₁ ⊕ ι₂))
      ((rademacherSeqMeasure ι₁).prod (rademacherSeqMeasure ι₂)) := by
  let e : (RademacherSeq (ι₁ ⊕ ι₂)) ≃ᵐ (RademacherSeq ι₁ × RademacherSeq ι₂) :=
    MeasurableEquiv.sumPiEquivProdPi (fun _ : ι₁ ⊕ ι₂ ↦ ℝ)
  change MeasurePreserving e (rademacherSeqMeasure (ι₁ ⊕ ι₂))
    ((rademacherSeqMeasure ι₁).prod (rademacherSeqMeasure ι₂))
  have hinv_map : Measure.map e.symm ((rademacherSeqMeasure ι₁).prod (rademacherSeqMeasure ι₂)) =
      rademacherSeqMeasure (ι₁ ⊕ ι₂) := by
    rw [rademacherSeqMeasure_def (ι₁ ⊕ ι₂)]
    refine Measure.eq_infinitePi (fun _ ↦ TauCeti.Probability.rademacherMeasure)
      fun s t mt ↦ ?_
    classical
    let s₁ : Finset ι₁ := s.preimage Sum.inl Sum.inl_injective.injOn
    let s₂ : Finset ι₂ := s.preimage Sum.inr Sum.inr_injective.injOn
    have hs_meas : MeasurableSet ((s : Set (ι₁ ⊕ ι₂)).pi t) :=
      MeasurableSet.pi s.countable_toSet fun p _ ↦ mt p
    rw [Measure.map_apply e.symm.measurable hs_meas]
    have hpre : e.symm ⁻¹' ((s : Set (ι₁ ⊕ ι₂)).pi t) =
        ((s₁ : Set ι₁).pi (t ∘ Sum.inl)) ×ˢ ((s₂ : Set ι₂).pi (t ∘ Sum.inr)) := by
      ext ⟨ω₁, ω₂⟩
      simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod, Function.comp_apply,
        e, MeasurableEquiv.coe_sumPiEquivProdPi_symm, Equiv.sumPiEquivProdPi_symm_apply]
      constructor
      · intro h
        exact ⟨fun i hi ↦ h (.inl i) (Finset.mem_preimage.mp hi),
          fun j hj ↦ h (.inr j) (Finset.mem_preimage.mp hj)⟩
      · rintro ⟨h1, h2⟩ p hp
        cases p with
        | inl i => exact h1 i (Finset.mem_preimage.mpr hp)
        | inr j => exact h2 j (Finset.mem_preimage.mpr hp)
    rw [hpre, Measure.prod_prod, rademacherSeqMeasure_def, rademacherSeqMeasure_def]
    simp only [Function.comp_def]
    rw [Measure.infinitePi_pi _ (fun i _ ↦ mt (.inl i)),
      Measure.infinitePi_pi _ (fun j _ ↦ mt (.inr j))]
    have hs_eq : s = s₁.image Sum.inl ∪ s₂.image Sum.inr := by
      ext p; cases p with
      | inl i => simp [s₁]
      | inr j => simp [s₂]
    have hdisj : Disjoint (s₁.image Sum.inl) (s₂.image Sum.inr) := by
      rw [Finset.disjoint_left]; simp
    rw [hs_eq, Finset.prod_union hdisj,
      Finset.prod_image (fun a _ b _ h ↦ Sum.inl.inj h),
      Finset.prod_image (fun a _ b _ h ↦ Sum.inr.inj h)]
  refine ⟨e.measurable, ?_⟩
  rw [← hinv_map, Measure.map_map e.measurable e.symm.measurable]
  simp

/-- Splitting `bernoulliRV` on a disjoint union `ι₁ ⊕ ι₂` into the sum of two independent
Rademacher series. -/
theorem bernoulliRV_sum_ae {ι₁ ι₂ : Type*} [Countable ι₁] [Countable ι₂]
    (x : lp (fun _ : ι₁ ↦ ℝ) 2) (y : lp (fun _ : ι₂ ↦ ℝ) 2)
    (z : lp (fun _ : ι₁ ⊕ ι₂ ↦ ℝ) 2) (hx : ∀ i, z (.inl i) = x i) (hy : ∀ j, z (.inr j) = y j) :
    bernoulliRV z =ᵐ[rademacherSeqMeasure (ι₁ ⊕ ι₂)]
      fun ω ↦ bernoulliRV x (fun i ↦ ω (.inl i)) + bernoulliRV y (fun j ↦ ω (.inr j)) := by
  classical
  let F : ℕ → Finset (ι₁ ⊕ ι₂) := fun n ↦
    (canonicalExhaustion ι₁ n).image Sum.inl ∪ (canonicalExhaustion ι₂ n).image Sum.inr
  have hF_mono : Monotone F := fun m n hmn ↦
    Finset.union_subset_union
      (Finset.image_subset_image (canonicalExhaustion_mono ι₁ hmn))
      (Finset.image_subset_image (canonicalExhaustion_mono ι₂ hmn))
  have hF_cov : ⋃ n, (F n : Set (ι₁ ⊕ ι₂)) = Set.univ := by
    ext p; simp only [F, Finset.coe_union, Finset.coe_image, Set.mem_iUnion, Set.mem_union,
      Set.mem_image, Set.mem_univ, iff_true]
    cases p with
    | inl i =>
      have hi : i ∈ ⋃ n, (canonicalExhaustion ι₁ n : Set ι₁) :=
        (iUnion_canonicalExhaustion ι₁).symm ▸ Set.mem_univ _
      obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hi
      exact ⟨n, Or.inl ⟨i, hn, rfl⟩⟩
    | inr j =>
      have hj : j ∈ ⋃ n, (canonicalExhaustion ι₂ n : Set ι₂) :=
        (iUnion_canonicalExhaustion ι₂).symm ▸ Set.mem_univ _
      obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hj
      exact ⟨n, Or.inr ⟨j, hn, rfl⟩⟩
  have hmp := measurePreserving_rademacherSeq_sum ι₁ ι₂
  have hfst := (measurePreserving_fst.comp hmp).quasiMeasurePreserving.ae
    (ae_tendsto_bernoulliRV_of_exhaustion (canonicalExhaustion_mono ι₁)
      (iUnion_canonicalExhaustion ι₁) x)
  have hsnd := (measurePreserving_snd.comp hmp).quasiMeasurePreserving.ae
    (ae_tendsto_bernoulliRV_of_exhaustion (canonicalExhaustion_mono ι₂)
      (iUnion_canonicalExhaustion ι₂) y)
  have hz := ae_tendsto_bernoulliRV_of_exhaustion hF_mono hF_cov z
  filter_upwards [hfst, hsnd, hz] with ω hω1 hω2 hω3
  have hsum : Tendsto (fun n ↦ ∑ p ∈ F n, z p * ω p) atTop
      (𝓝 (bernoulliRV x (fun i ↦ ω (.inl i)) + bernoulliRV y (fun j ↦ ω (.inr j)))) := by
    refine (hω1.add hω2).congr fun n ↦ ?_
    have hdisj : Disjoint ((canonicalExhaustion ι₁ n).image Sum.inl)
        ((canonicalExhaustion ι₂ n).image Sum.inr) := by
      rw [Finset.disjoint_left]; simp
    dsimp only [F]
    rw [Finset.sum_union hdisj,
      Finset.sum_image (fun a _ b _ h ↦ Sum.inl.inj h),
      Finset.sum_image (fun a _ b _ h ↦ Sum.inr.inj h)]
    simp_rw [Function.comp_apply, hx, hy]
  exact tendsto_nhds_unique hω3 hsum

end CanonicalSeries

/-! ### 2. Bernoulli Supremum Functional `b(T)` and `L¹`-Khintchine Diameter Bound -/

section BernoulliSupremum

variable {ι : Type*} [Countable ι]

private lemma measurable_finset_sup'_bernoulliRV (F : Finset (lp (fun _ : ι ↦ ℝ) 2))
    (hF : F.Nonempty) :
    Measurable (fun ω ↦ F.sup' hF fun t ↦ bernoulliRV t ω) := by
  refine Finset.Nonempty.cons_induction (fun t ↦ measurable_bernoulliRV t)
    (fun t s hts hs ih ↦ ?_) hF
  have h_eq : (fun ω ↦ (Finset.cons t s hts).sup' (Finset.cons_nonempty hts)
      (fun u ↦ bernoulliRV u ω)) =
      fun ω ↦ max (bernoulliRV t ω) (s.sup' hs (fun u ↦ bernoulliRV u ω)) :=
    funext fun ω ↦ by rw [Finset.sup'_cons]
  rw [h_eq]
  exact (measurable_bernoulliRV t).max ih

private lemma integrable_finset_sup'_bernoulliRV (F : Finset (lp (fun _ : ι ↦ ℝ) 2))
    (hF : F.Nonempty) :
    Integrable (fun ω ↦ F.sup' hF fun t ↦ bernoulliRV t ω) (rademacherSeqMeasure ι) := by
  refine (integrable_finsetSum F fun t _ ↦ (integrable_bernoulliRV t).norm).mono'
    (measurable_finset_sup'_bernoulliRV F hF).aestronglyMeasurable ?_
  filter_upwards with ω
  obtain ⟨t₀, ht₀, hsup⟩ := Finset.exists_mem_eq_sup' hF fun t ↦ bernoulliRV t ω
  rw [Real.norm_eq_abs, hsup]
  exact Finset.single_le_sum (f := fun t ↦ ‖bernoulliRV t ω‖) (fun _ _ ↦ norm_nonneg _) ht₀

/-- Expected supremum `𝔼[max_{t ∈ F} X_t]` of a finite subset `F ⊆ ℓ²(ι)` (with `0` for `∅`). -/
noncomputable def finsetBernoulliSup (F : Finset (lp (fun _ : ι ↦ ℝ) 2)) : ℝ :=
  if hF : F.Nonempty then
    ∫ ω, F.sup' hF (fun t ↦ bernoulliRV t ω) ∂(rademacherSeqMeasure ι)
  else 0

/-- Definitional unfolding of `finsetBernoulliSup`. -/
theorem finsetBernoulliSup_def (F : Finset (lp (fun _ : ι ↦ ℝ) 2)) :
    finsetBernoulliSup F =
      if hF : F.Nonempty then
        ∫ ω, F.sup' hF (fun t ↦ bernoulliRV t ω) ∂(rademacherSeqMeasure ι)
      else 0 := by
  rfl

@[simp, grind =]
theorem finsetBernoulliSup_empty :
    finsetBernoulliSup (∅ : Finset (lp (fun _ : ι ↦ ℝ) 2)) = 0 := by
  simp [finsetBernoulliSup_def]

@[simp, grind =]
theorem finsetBernoulliSup_singleton (t : lp (fun _ : ι ↦ ℝ) 2) :
    finsetBernoulliSup ({t} : Finset (lp (fun _ : ι ↦ ℝ) 2)) = 0 := by
  rw [finsetBernoulliSup_def, dite_eq_left (Finset.singleton_nonempty t)]
  simp

/-- `finsetBernoulliSup F` is nonnegative for every finite `F`. -/
theorem finsetBernoulliSup_nonneg (F : Finset (lp (fun _ : ι ↦ ℝ) 2)) :
    0 ≤ finsetBernoulliSup F := by
  rw [finsetBernoulliSup_def]
  by_cases hF : F.Nonempty
  · rw [dite_eq_left hF]; obtain ⟨t₀, ht₀⟩ := hF
    have hle := integral_mono (integrable_bernoulliRV t₀)
      (integrable_finset_sup'_bernoulliRV F ⟨t₀, ht₀⟩)
      fun ω ↦ Finset.le_sup' (fun t ↦ bernoulliRV t ω) ht₀
    rwa [integral_bernoulliRV] at hle
  · simp [hF]

/-- Monotonicity of `finsetBernoulliSup` under `Finset` inclusion. -/
theorem finsetBernoulliSup_mono {F G : Finset (lp (fun _ : ι ↦ ℝ) 2)} (hFG : F ⊆ G) :
    finsetBernoulliSup F ≤ finsetBernoulliSup G := by
  by_cases hF : F.Nonempty
  · rw [finsetBernoulliSup_def, finsetBernoulliSup_def, dite_eq_left hF, dite_eq_left (hF.mono hFG)]
    exact integral_mono (integrable_finset_sup'_bernoulliRV F hF)
      (integrable_finset_sup'_bernoulliRV G (hF.mono hFG))
      fun ω ↦ Finset.sup'_le hF _ fun t ht ↦ Finset.le_sup' (fun s ↦ bernoulliRV s ω) (hFG ht)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hF, finsetBernoulliSup_empty]
    exact finsetBernoulliSup_nonneg G

/-- Translation invariance of `finsetBernoulliSup` under coordinatewise addition. -/
theorem finsetBernoulliSup_map_add (F : Finset (lp (fun _ : ι ↦ ℝ) 2))
    (u : lp (fun _ : ι ↦ ℝ) 2) :
    finsetBernoulliSup (F.map (Equiv.addRight u).toEmbedding) = finsetBernoulliSup F := by
  by_cases hF : F.Nonempty
  · have hFu : (F.map (Equiv.addRight u).toEmbedding).Nonempty := Finset.map_nonempty.mpr hF
    rw [finsetBernoulliSup_def, finsetBernoulliSup_def, dite_eq_left hFu, dite_eq_left hF]
    have hae : ∀ᵐ ω ∂(rademacherSeqMeasure ι), ∀ t ∈ F,
        bernoulliRV (t + u) ω = bernoulliRV t ω + bernoulliRV u ω :=
      (ae_ball_iff F.countable_toSet).mpr fun t _ ↦ bernoulliRV_add_ae t u
    have heq :
        (fun ω ↦ (F.map (Equiv.addRight u).toEmbedding).sup' hFu (fun s ↦ bernoulliRV s ω))
          =ᵐ[rademacherSeqMeasure ι]
          fun ω ↦ F.sup' hF (fun t ↦ bernoulliRV t ω) + bernoulliRV u ω := by
      filter_upwards [hae] with ω hω
      rw [Finset.sup'_map]
      refine le_antisymm (Finset.sup'_le hF _ fun t ht ↦ ?_) ?_
      · change bernoulliRV (t + u) ω ≤ F.sup' hF (fun s ↦ bernoulliRV s ω) + bernoulliRV u ω
        rw [hω t ht]
        exact add_le_add_left (Finset.le_sup' (fun s ↦ bernoulliRV s ω) ht) _
      · obtain ⟨t₀, ht₀, hsup⟩ := Finset.exists_mem_eq_sup' hF fun t ↦ bernoulliRV t ω
        rw [hsup, ← hω t₀ ht₀]
        exact Finset.le_sup' (fun t ↦ bernoulliRV (Equiv.addRight u t) ω) ht₀
    rw [integral_congr_ae heq,
      integral_add (integrable_finset_sup'_bernoulliRV F hF) (integrable_bernoulliRV u),
      integral_bernoulliRV, add_zero]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hF]; simp

/-- Extended-real Bernoulli supremum functional `b^∞(T) = sup_{F ⊆ T finite} b_fin(F)`. -/
noncomputable def ennrealBernoulliSup (T : Set (lp (fun _ : ι ↦ ℝ) 2)) : ℝ≥0∞ :=
  ⨆ (F : Finset (lp (fun _ : ι ↦ ℝ) 2)) (_ : (F : Set (lp (fun _ : ι ↦ ℝ) 2)) ⊆ T),
    ENNReal.ofReal (finsetBernoulliSup F)

/-- Real-valued Bernoulli supremum functional `b(T) = (ennrealBernoulliSup T).toReal`
(`0` if `⊤`). -/
noncomputable def bernoulliSup (T : Set (lp (fun _ : ι ↦ ℝ) 2)) : ℝ :=
  (ennrealBernoulliSup T).toReal

/-- Definitional unfolding of `ennrealBernoulliSup`. -/
theorem ennrealBernoulliSup_def (T : Set (lp (fun _ : ι ↦ ℝ) 2)) :
    ennrealBernoulliSup T =
      ⨆ (F : Finset (lp (fun _ : ι ↦ ℝ) 2)) (_ : (F : Set (lp (fun _ : ι ↦ ℝ) 2)) ⊆ T),
        ENNReal.ofReal (finsetBernoulliSup F) := by
  rfl

/-- Definitional unfolding of `bernoulliSup`. -/
theorem bernoulliSup_def (T : Set (lp (fun _ : ι ↦ ℝ) 2)) :
    bernoulliSup T = (ennrealBernoulliSup T).toReal := by
  rfl

@[simp, grind =]
theorem ennrealBernoulliSup_empty :
    ennrealBernoulliSup (∅ : Set (lp (fun _ : ι ↦ ℝ) 2)) = 0 := by
  refine le_antisymm (iSup₂_le fun F hF ↦ ?_) bot_le
  have hFe : F = ∅ := Finset.coe_eq_empty.mp (Set.subset_empty_iff.mp hF)
  simp [hFe]

@[simp, grind =]
theorem bernoulliSup_empty :
    bernoulliSup (∅ : Set (lp (fun _ : ι ↦ ℝ) 2)) = 0 := by
  simp [bernoulliSup_def]

@[simp, grind =]
theorem ennrealBernoulliSup_singleton (t : lp (fun _ : ι ↦ ℝ) 2) :
    ennrealBernoulliSup ({t} : Set (lp (fun _ : ι ↦ ℝ) 2)) = 0 := by
  refine le_antisymm (iSup₂_le fun F hF ↦ ?_) bot_le
  by_cases hFe : F = ∅
  · simp [hFe]
  · have hsub : F ⊆ {t} := fun x hx ↦ Finset.mem_singleton.mpr (hF hx)
    have hFt : F = {t} := Finset.eq_singleton_iff_nonempty_unique_mem.mpr
      ⟨Finset.nonempty_iff_ne_empty.mpr hFe, fun x hx ↦ Finset.mem_singleton.mp (hsub hx)⟩
    simp [hFt]

@[simp, grind =]
theorem bernoulliSup_singleton (t : lp (fun _ : ι ↦ ℝ) 2) :
    bernoulliSup ({t} : Set (lp (fun _ : ι ↦ ℝ) 2)) = 0 := by
  simp [bernoulliSup_def]

theorem bernoulliSup_nonneg (T : Set (lp (fun _ : ι ↦ ℝ) 2)) : 0 ≤ bernoulliSup T :=
  ENNReal.toReal_nonneg

theorem finsetBernoulliSup_le_ennrealBernoulliSup {T : Set (lp (fun _ : ι ↦ ℝ) 2)}
    {F : Finset (lp (fun _ : ι ↦ ℝ) 2)} (hFT : (F : Set (lp (fun _ : ι ↦ ℝ) 2)) ⊆ T) :
    ENNReal.ofReal (finsetBernoulliSup F) ≤ ennrealBernoulliSup T :=
  le_iSup₂_of_le F hFT le_rfl

theorem finsetBernoulliSup_le_bernoulliSup {T : Set (lp (fun _ : ι ↦ ℝ) 2)}
    (hfin : ennrealBernoulliSup T ≠ ⊤) {F : Finset (lp (fun _ : ι ↦ ℝ) 2)}
    (hFT : (F : Set (lp (fun _ : ι ↦ ℝ) 2)) ⊆ T) :
    finsetBernoulliSup F ≤ bernoulliSup T :=
  (ENNReal.ofReal_le_iff_le_toReal hfin).mp (finsetBernoulliSup_le_ennrealBernoulliSup hFT)

theorem ennrealBernoulliSup_le_iff {T : Set (lp (fun _ : ι ↦ ℝ) 2)} {a : ℝ≥0∞} :
    ennrealBernoulliSup T ≤ a ↔
      ∀ F : Finset (lp (fun _ : ι ↦ ℝ) 2), (F : Set (lp (fun _ : ι ↦ ℝ) 2)) ⊆ T →
        ENNReal.ofReal (finsetBernoulliSup F) ≤ a :=
  iSup₂_le_iff

theorem bernoulliSup_le_of_forall {T : Set (lp (fun _ : ι ↦ ℝ) 2)} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ F : Finset (lp (fun _ : ι ↦ ℝ) 2), (F : Set (lp (fun _ : ι ↦ ℝ) 2)) ⊆ T →
      finsetBernoulliSup F ≤ B) :
    ennrealBernoulliSup T ≤ ENNReal.ofReal B ∧ bernoulliSup T ≤ B := by
  have hle : ennrealBernoulliSup T ≤ ENNReal.ofReal B :=
    ennrealBernoulliSup_le_iff.mpr fun F hF ↦ ENNReal.ofReal_le_ofReal (h F hF)
  exact ⟨hle, ENNReal.toReal_le_of_le_ofReal hB hle⟩

theorem ennrealBernoulliSup_mono {S T : Set (lp (fun _ : ι ↦ ℝ) 2)} (hST : S ⊆ T) :
    ennrealBernoulliSup S ≤ ennrealBernoulliSup T :=
  ennrealBernoulliSup_le_iff.mpr fun _ hFS ↦
    finsetBernoulliSup_le_ennrealBernoulliSup (hFS.trans hST)

theorem bernoulliSup_mono {S T : Set (lp (fun _ : ι ↦ ℝ) 2)} (hST : S ⊆ T)
    (hfin : ennrealBernoulliSup T ≠ ⊤) :
    bernoulliSup S ≤ bernoulliSup T :=
  ENNReal.toReal_mono hfin (ennrealBernoulliSup_mono hST)

@[simp]
theorem ennrealBernoulliSup_finset (F : Finset (lp (fun _ : ι ↦ ℝ) 2)) :
    ennrealBernoulliSup (F : Set (lp (fun _ : ι ↦ ℝ) 2)) =
      ENNReal.ofReal (finsetBernoulliSup F) :=
  le_antisymm (ennrealBernoulliSup_le_iff.mpr fun _ hG ↦
    ENNReal.ofReal_le_ofReal (finsetBernoulliSup_mono (Finset.coe_subset.mp hG)))
    (finsetBernoulliSup_le_ennrealBernoulliSup Subset.rfl)

@[simp]
theorem bernoulliSup_finset (F : Finset (lp (fun _ : ι ↦ ℝ) 2)) :
    bernoulliSup (F : Set (lp (fun _ : ι ↦ ℝ) 2)) = finsetBernoulliSup F := by
  rw [bernoulliSup_def, ennrealBernoulliSup_finset,
    ENNReal.toReal_ofReal (finsetBernoulliSup_nonneg F)]

/-- Translation invariance of `ennrealBernoulliSup`. -/
theorem ennrealBernoulliSup_image_add (T : Set (lp (fun _ : ι ↦ ℝ) 2))
    (u : lp (fun _ : ι ↦ ℝ) 2) :
    ennrealBernoulliSup ((· + u) '' T) = ennrealBernoulliSup T := by
  refine le_antisymm (ennrealBernoulliSup_le_iff.mpr fun G hG ↦ ?_)
    (ennrealBernoulliSup_le_iff.mpr fun F hF ↦ ?_)
  · let G' : Finset (lp (fun _ : ι ↦ ℝ) 2) := G.map (Equiv.addRight (-u)).toEmbedding
    have hsub : G = G'.map (Equiv.addRight u).toEmbedding := by
      ext x
      simp only [G', Finset.mem_map, Equiv.coe_toEmbedding]
      constructor
      · intro hx
        exact ⟨x + -u, ⟨x, hx, rfl⟩, neg_add_cancel_right x u⟩
      · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
        change (a + -u) + u ∈ G
        rwa [neg_add_cancel_right]
    have hG' : (G' : Set (lp (fun _ : ι ↦ ℝ) 2)) ⊆ T := by
      intro y hy
      obtain ⟨x, hxG, hxy⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hy)
      obtain ⟨t, htT, htx⟩ := hG hxG
      have hxy' : x + -u = y := hxy
      rwa [← hxy', ← htx, add_neg_cancel_right]
    rw [hsub, finsetBernoulliSup_map_add]
    exact finsetBernoulliSup_le_ennrealBernoulliSup hG'
  · rw [← finsetBernoulliSup_map_add F u]
    refine finsetBernoulliSup_le_ennrealBernoulliSup ?_
    rw [Finset.coe_map]
    exact Set.image_mono hF

/-- Translation invariance of `bernoulliSup`. -/
theorem bernoulliSup_image_add (T : Set (lp (fun _ : ι ↦ ℝ) 2))
    (u : lp (fun _ : ι ↦ ℝ) 2) :
    bernoulliSup ((· + u) '' T) = bernoulliSup T := by
  rw [bernoulliSup_def, bernoulliSup_def, ennrealBernoulliSup_image_add]

theorem bernoulliSup_image_sub (T : Set (lp (fun _ : ι ↦ ℝ) 2))
    (u : lp (fun _ : ι ↦ ℝ) 2) :
    bernoulliSup ((· - u) '' T) = bernoulliSup T := by
  simpa only [sub_eq_add_neg] using bernoulliSup_image_add T (-u)

/-- For countable nonempty `T` and `t₀ ∈ T`, `ennrealBernoulliSup T` equals the lower integral
of `⨆ t : T, ENNReal.ofReal (X_t - X_{t₀})`. -/
theorem ennrealBernoulliSup_eq_lintegral_iSup {T : Set (lp (fun _ : ι ↦ ℝ) 2)}
    (hTc : T.Countable) {t₀ : lp (fun _ : ι ↦ ℝ) 2} (ht₀ : t₀ ∈ T) :
    ennrealBernoulliSup T =
      ∫⁻ ω, ⨆ t : T, ENNReal.ofReal (bernoulliRV t.1 ω - bernoulliRV t₀ ω)
        ∂(rademacherSeqMeasure ι) := by
  classical
  have : Countable T := hTc.to_subtype
  have : Nonempty T := ⟨⟨t₀, ht₀⟩⟩
  obtain ⟨u, hu⟩ := exists_surjective_nat T
  let F : ℕ → Finset (lp (fun _ : ι ↦ ℝ) 2) := fun n ↦
    insert t₀ ((Finset.range (n + 1)).image fun k ↦ (u k).1)
  have hF_ne : ∀ n, (F n).Nonempty := fun n ↦ Finset.insert_nonempty t₀ _
  have ht0F : ∀ n, t₀ ∈ F n := fun n ↦ Finset.mem_insert_self t₀ _
  have hF_mono : Monotone F := fun m n hmn ↦
    Finset.insert_subset_insert _
      (Finset.image_subset_image (Finset.range_mono (Nat.add_le_add_right hmn 1)))
  have hF_sub : ∀ n, (F n : Set (lp (fun _ : ι ↦ ℝ) 2)) ⊆ T := fun n t ht ↦ by
    rcases Finset.mem_insert.mp (Finset.mem_coe.mp ht) with rfl | ht'
    · exact ht₀
    · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp ht'; exact (u k).2
  have hF_cov : ∀ t ∈ T, ∃ n, t ∈ F n := fun t ht ↦ by
    obtain ⟨k, hk⟩ := hu ⟨t, ht⟩
    exact ⟨k, Finset.mem_insert_of_mem (Finset.mem_image.mpr
      ⟨k, Finset.mem_range.mpr (Nat.lt_succ_self k), congrArg Subtype.val hk⟩)⟩
  let g : ℕ → RademacherSeq ι → ℝ := fun n ω ↦
    (F n).sup' (hF_ne n) fun t ↦ bernoulliRV t ω - bernoulliRV t₀ ω
  have hg_nn : ∀ n ω, 0 ≤ g n ω := fun n ω ↦ by
    have h0 : bernoulliRV t₀ ω - bernoulliRV t₀ ω ≤ g n ω :=
      Finset.le_sup' (fun t ↦ bernoulliRV t ω - bernoulliRV t₀ ω) (ht0F n)
    simpa only [sub_self] using h0
  have hg_mono : Monotone fun n ω ↦ ENNReal.ofReal (g n ω) := fun m n hmn ω ↦
    ENNReal.ofReal_le_ofReal (Finset.sup'_le (hF_ne m) _ fun t ht ↦
      Finset.le_sup' (fun s ↦ bernoulliRV s ω - bernoulliRV t₀ ω) (hF_mono hmn ht))
  have h_meas_sup : ∀ (G : Finset (lp (fun _ : ι ↦ ℝ) 2)) (hG : G.Nonempty),
      Measurable (fun ω ↦ G.sup' hG fun t ↦ bernoulliRV t ω - bernoulliRV t₀ ω) :=
    fun G hG ↦ by
      refine Finset.Nonempty.cons_induction
        (fun t ↦ (measurable_bernoulliRV t).sub (measurable_bernoulliRV t₀))
        (fun t s hts hs ih ↦ ?_) hG
      have h_eq : (fun ω ↦ (Finset.cons t s hts).sup' (Finset.cons_nonempty hts)
          (fun v ↦ bernoulliRV v ω - bernoulliRV t₀ ω)) =
          fun ω ↦ max (bernoulliRV t ω - bernoulliRV t₀ ω)
            (s.sup' hs (fun v ↦ bernoulliRV v ω - bernoulliRV t₀ ω)) :=
        funext fun ω ↦ by rw [Finset.sup'_cons]
      rw [h_eq]
      exact ((measurable_bernoulliRV t).sub (measurable_bernoulliRV t₀)).max ih
  have hg_meas : ∀ n, Measurable fun ω ↦ ENNReal.ofReal (g n ω) := fun n ↦
    ENNReal.measurable_ofReal.comp (h_meas_sup (F n) (hF_ne n))
  have hg_iSup : ∀ ω, (⨆ n, ENNReal.ofReal (g n ω)) =
      ⨆ t : T, ENNReal.ofReal (bernoulliRV t.1 ω - bernoulliRV t₀ ω) := fun ω ↦ by
    refine le_antisymm (iSup_le fun n ↦ ?_) (iSup_le fun t ↦ ?_)
    · obtain ⟨s, hs, hsup⟩ := Finset.exists_mem_eq_sup' (hF_ne n)
        fun t ↦ bernoulliRV t ω - bernoulliRV t₀ ω
      have hg_eq : g n ω = bernoulliRV s ω - bernoulliRV t₀ ω := hsup
      rw [hg_eq]
      exact le_iSup_of_le ⟨s, hF_sub n hs⟩ le_rfl
    · obtain ⟨n, hn⟩ := hF_cov t.1 t.2
      exact le_iSup_of_le n (ENNReal.ofReal_le_ofReal
        (Finset.le_sup' (fun s ↦ bernoulliRV s ω - bernoulliRV t₀ ω) hn))
  have hg_int_eq : ∀ n, ∫⁻ ω, ENNReal.ofReal (g n ω) ∂(rademacherSeqMeasure ι) =
      ENNReal.ofReal (finsetBernoulliSup (F n)) := fun n ↦ by
    have hg_sub : g n = fun ω ↦
        (F n).sup' (hF_ne n) (fun t ↦ bernoulliRV t ω) - bernoulliRV t₀ ω := by
      ext ω
      refine le_antisymm (Finset.sup'_le (hF_ne n) _ fun t ht ↦
        sub_le_sub_right (Finset.le_sup' (fun s ↦ bernoulliRV s ω) ht) _) ?_
      obtain ⟨t₁, ht₁, hsup⟩ := Finset.exists_mem_eq_sup' (hF_ne n) fun t ↦ bernoulliRV t ω
      rw [hsup]
      exact Finset.le_sup' (fun t ↦ bernoulliRV t ω - bernoulliRV t₀ ω) ht₁
    have hint_g : Integrable (g n) (rademacherSeqMeasure ι) := by
      rw [hg_sub]
      exact (integrable_finset_sup'_bernoulliRV (F n) (hF_ne n)).sub
        (integrable_bernoulliRV t₀)
    rw [← ofReal_integral_eq_lintegral_ofReal hint_g (ae_of_all _ (hg_nn n))]
    congr 1
    rw [finsetBernoulliSup_def, dite_eq_left (hF_ne n), hg_sub,
      integral_sub (integrable_finset_sup'_bernoulliRV (F n) (hF_ne n))
        (integrable_bernoulliRV t₀),
      integral_bernoulliRV, sub_zero]
  have hlin := lintegral_iSup (μ := rademacherSeqMeasure ι) hg_meas hg_mono
  simp_rw [hg_iSup, hg_int_eq] at hlin
  rw [hlin]
  refine le_antisymm (ennrealBernoulliSup_le_iff.mpr fun G hGT ↦ ?_)
    (iSup_le fun n ↦ finsetBernoulliSup_le_ennrealBernoulliSup (hF_sub n))
  have hGN : ∃ N, G ⊆ F N := by
    induction G using Finset.induction with
    | empty => exact ⟨0, Finset.empty_subset _⟩
    | @insert a s _ ih =>
      obtain ⟨N₁, hN₁⟩ := ih (fun x hx ↦ hGT (Finset.mem_insert_of_mem hx))
      obtain ⟨N₂, hN₂⟩ := hF_cov a (hGT (Finset.mem_insert_self a s))
      exact ⟨max N₁ N₂, Finset.insert_subset_iff.mpr
        ⟨hF_mono (le_max_right N₁ N₂) hN₂, hN₁.trans (hF_mono (le_max_left N₁ N₂))⟩⟩
  obtain ⟨N, hGN⟩ := hGN
  exact le_iSup_of_le N (ENNReal.ofReal_le_ofReal (finsetBernoulliSup_mono hGN))

/-- For countable nonempty `T` with `b^∞(T) < ∞`, `⨆ t : T, X_t` is a.s. finite, integrable,
and has expectation equal to `bernoulliSup T`. -/
theorem bernoulliSup_eq_integral_iSup {T : Set (lp (fun _ : ι ↦ ℝ) 2)}
    (hTc : T.Countable) (hTne : T.Nonempty) (hfin : ennrealBernoulliSup T ≠ ⊤) :
    (∀ᵐ ω ∂(rademacherSeqMeasure ι), BddAbove (Set.range fun t : T ↦ bernoulliRV t.1 ω)) ∧
      Integrable (fun ω ↦ ⨆ t : T, bernoulliRV t.1 ω) (rademacherSeqMeasure ι) ∧
      bernoulliSup T = ∫ ω, (⨆ t : T, bernoulliRV t.1 ω) ∂(rademacherSeqMeasure ι) := by
  classical
  obtain ⟨t₀, ht₀⟩ := hTne
  have : Nonempty T := ⟨⟨t₀, ht₀⟩⟩
  have hlin := ennrealBernoulliSup_eq_lintegral_iSup hTc ht₀
  rw [hlin] at hfin
  let M : RademacherSeq ι → ℝ≥0∞ :=
    fun ω ↦ ⨆ t : T, ENNReal.ofReal (bernoulliRV t.1 ω - bernoulliRV t₀ ω)
  have hM_meas : Measurable M := by
    have : Countable T := hTc.to_subtype
    exact Measurable.iSup fun t ↦
      ENNReal.measurable_ofReal.comp ((measurable_bernoulliRV t.1).sub (measurable_bernoulliRV t₀))
  have hae_ne_top : ∀ᵐ ω ∂(rademacherSeqMeasure ι), M ω ≠ ⊤ :=
    (ae_lt_top hM_meas hfin).mono fun _ h ↦ h.ne
  have hae_bdd : ∀ᵐ ω ∂(rademacherSeqMeasure ι),
      BddAbove (Set.range fun t : T ↦ bernoulliRV t.1 ω) := by
    filter_upwards [hae_ne_top] with ω hω
    refine ⟨(M ω).toReal + bernoulliRV t₀ ω, ?_⟩
    rintro _ ⟨t, rfl⟩
    have hle : ENNReal.ofReal (bernoulliRV t.1 ω - bernoulliRV t₀ ω) ≤ M ω :=
      le_iSup (fun t : T ↦ ENNReal.ofReal (bernoulliRV t.1 ω - bernoulliRV t₀ ω)) t
    linarith [(ENNReal.ofReal_le_iff_le_toReal hω).mp hle]
  have hM_toReal_int : Integrable (fun ω ↦ (M ω).toReal) (rademacherSeqMeasure ι) :=
    ⟨hM_meas.ennreal_toReal.aestronglyMeasurable, by
      rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg)]
      refine lt_of_le_of_lt (lintegral_mono_ae ?_) hfin.lt_top
      filter_upwards [hae_ne_top] with ω hω
      rw [ENNReal.ofReal_toReal hω]⟩
  have hae_eq : (fun ω ↦ ⨆ t : T, bernoulliRV t.1 ω) =ᵐ[rademacherSeqMeasure ι]
      fun ω ↦ (M ω).toReal + bernoulliRV t₀ ω := by
    filter_upwards [hae_ne_top, hae_bdd] with ω hω hbdd
    have hsup_eq : (⨆ t : T, bernoulliRV t.1 ω) - bernoulliRV t₀ ω = (M ω).toReal := by
      have hge0 : 0 ≤ (⨆ t : T, bernoulliRV t.1 ω) - bernoulliRV t₀ ω :=
        sub_nonneg.mpr (le_ciSup hbdd ⟨t₀, ht₀⟩)
      refine le_antisymm ?_ ?_
      · refine (ENNReal.ofReal_le_iff_le_toReal hω).mp ?_
        rw [← ENNReal.ofReal_toReal hω]
        have hle_t : ∀ t : T, bernoulliRV t.1 ω - bernoulliRV t₀ ω ≤ (M ω).toReal := fun t ↦
          (ENNReal.ofReal_le_iff_le_toReal hω).mp
            (le_iSup (fun t : T ↦ ENNReal.ofReal (bernoulliRV t.1 ω - bernoulliRV t₀ ω)) t)
        exact ENNReal.ofReal_le_ofReal
          (sub_le_iff_le_add.mpr (ciSup_le fun t ↦ by linarith [hle_t t]))
      · refine ENNReal.toReal_le_of_le_ofReal hge0 (iSup_le fun t ↦ ?_)
        exact ENNReal.ofReal_le_ofReal (sub_le_sub_right (le_ciSup hbdd t) _)
    linarith
  have hint_sup : Integrable (fun ω ↦ ⨆ t : T, bernoulliRV t.1 ω) (rademacherSeqMeasure ι) :=
    (hM_toReal_int.add (integrable_bernoulliRV t₀)).congr hae_eq.symm
  refine ⟨hae_bdd, hint_sup, ?_⟩
  rw [bernoulliSup_def, hlin, integral_congr_ae hae_eq,
    integral_add hM_toReal_int (integrable_bernoulliRV t₀), integral_bernoulliRV, add_zero]
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg)
    hM_meas.ennreal_toReal.aestronglyMeasurable]
  congr 1
  refine lintegral_congr_ae ?_
  filter_upwards [hae_ne_top] with ω hω
  exact (ENNReal.ofReal_toReal hω).symm

/-! #### Fourth-Moment Khintchine Bound and `diam_2(T) ≤ 4 b(T)` -/

omit [Countable ι] in
private lemma integral_pow_four_finset_sum_le {s : Finset ι} (w : ι → ℝ) :
    ∫ ω : RademacherSeq ι, (∑ i ∈ s, w i * ω i) ^ 4 ∂(rademacherSeqMeasure ι) ≤
      3 * (∑ i ∈ s, w i ^ 2) ^ 2 := by
  classical
  let μ := rademacherSeqMeasure ι
  induction s using Finset.induction with
  | empty => simp
  | @insert i t hit ih =>
    let S : RademacherSeq ι → ℝ := fun ω ↦ ∑ j ∈ t, w j * ω j
    let b : ℝ := w i
    have h_split : (fun ω : RademacherSeq ι ↦ (∑ j ∈ insert i t, w j * ω j) ^ 4) =
        fun ω ↦ (((b ^ 4 * ω i ^ 4 + 4 * b ^ 3 * (ω i ^ 3 * S ω)) +
          6 * b ^ 2 * (ω i ^ 2 * S ω ^ 2)) + 4 * b * (ω i * S ω ^ 3)) + S ω ^ 4 := by
      ext ω; rw [Finset.sum_insert hit]; dsimp only [b, S]; ring
    have hae_i : ∀ᵐ ω ∂μ, |ω i| = 1 := ae_abs_eval_rademacherSeq_eq_one ι i
    have hω_sq_ae : (fun ω : RademacherSeq ι ↦ ω i ^ 2) =ᵐ[μ] fun _ ↦ 1 := by
      filter_upwards [hae_i] with ω hω; rw [← sq_abs, hω, one_pow]
    have hω_four_ae : (fun ω : RademacherSeq ι ↦ ω i ^ 4) =ᵐ[μ] fun _ ↦ 1 := by
      filter_upwards [hae_i] with ω hω
      calc ω i ^ 4 = (ω i ^ 2) ^ 2 := by ring
        _ = (|ω i| ^ 2) ^ 2 := by rw [sq_abs]
        _ = 1 := by rw [hω, one_pow, one_pow]
    have hS_bdd : ∀ᵐ ω ∂μ, |S ω| ≤ ∑ j ∈ t, |w j| := by
      have hae_t : ∀ᵐ ω ∂μ, ∀ j ∈ t, |ω j| = 1 :=
        (ae_ball_iff t.countable_toSet).mpr fun j _ ↦ ae_abs_eval_rademacherSeq_eq_one ι j
      filter_upwards [hae_t] with ω hω
      refine (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun j hj ↦ ?_)
      rw [abs_mul, hω j hj, mul_one]
    have hS_meas : Measurable S :=
      Finset.measurable_sum t fun j _ ↦ (measurable_const_mul (w j)).comp (measurable_pi_apply j)
    have hint_pow : ∀ k m : ℕ, Integrable (fun ω : RademacherSeq ι ↦ ω i ^ k * S ω ^ m) μ :=
      fun k m ↦ by
        refine Integrable.mono' (integrable_const ((∑ j ∈ t, |w j|) ^ m))
          (((measurable_pi_apply i).pow_const k).mul (hS_meas.pow_const m)).aestronglyMeasurable ?_
        filter_upwards [hae_i, hS_bdd] with ω hi ht
        rw [Real.norm_eq_abs, abs_mul, abs_pow, hi, one_pow, one_mul, abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) ht m
    have hint_S4 : Integrable (fun ω : RademacherSeq ι ↦ S ω ^ 4) μ :=
      (hint_pow 0 4).congr (ae_of_all _ fun ω ↦ by simp)
    have hind : IndepFun (fun ω : RademacherSeq ι ↦ ω i) S μ := by
      have h_eq_t : S = (fun (u : t → ℝ) ↦ ∑ j : t, w j.1 * u j) ∘ fun ω j ↦ ω j.1 := by
        ext ω; dsimp only [S, Function.comp_apply]
        rw [← Finset.sum_attach t fun j ↦ w j * ω j]; rfl
      have h_disj : Disjoint ({i} : Finset ι) t := Finset.disjoint_singleton_left.mpr hit
      have hind_fin := (iIndepFun_rademacherSeq ι).indepFun_finset {i} t h_disj
        (fun j ↦ measurable_pi_apply j)
      have h_eval : (fun ω : RademacherSeq ι ↦ ω i) =
          (fun (u : ({i} : Finset ι) → ℝ) ↦ u ⟨i, Finset.mem_singleton_self i⟩) ∘
            fun ω j ↦ ω j.1 := rfl
      rw [h_eval, h_eq_t]
      exact hind_fin.comp (measurable_pi_apply _)
        (Finset.measurable_sum Finset.univ fun j _ ↦ (measurable_const_mul (w j.1)).comp
          (measurable_pi_apply j))
    have hi_odd : ∀ k : ℕ, Odd k → ∫ ω : RademacherSeq ι, ω i ^ k ∂μ = 0 := fun k hk ↦ by
      have hmp := measure_map_eval_rademacherSeq ι i
      have h := integral_map (μ := μ) (measurable_pi_apply i).aemeasurable
        (f := fun x : ℝ ↦ x ^ k) (by fun_prop)
      rw [hmp, TauCeti.Probability.integral_pow_rademacherMeasure] at h
      simp [Nat.not_even_iff_odd.mpr hk] at h
      exact h.symm
    have h_ind_odd : ∀ (k m : ℕ), Odd k →
        ∫ ω : RademacherSeq ι, ω i ^ k * S ω ^ m ∂μ = 0 := fun k m hk ↦ by
      have hind_km : IndepFun (fun ω : RademacherSeq ι ↦ ω i ^ k) (fun ω ↦ S ω ^ m) μ :=
        hind.comp (measurable_id.pow_const k) (measurable_id.pow_const m)
      have h1m : AEStronglyMeasurable (fun ω : RademacherSeq ι ↦ ω i ^ k) μ :=
        ((measurable_pi_apply i).pow_const k).aestronglyMeasurable
      have h2m : AEStronglyMeasurable (fun ω : RademacherSeq ι ↦ S ω ^ m) μ :=
        (hS_meas.pow_const m).aestronglyMeasurable
      rw [IndepFun.integral_fun_mul_eq_mul_integral hind_km h1m h2m, hi_odd k hk, zero_mul]
    have h_term0 : ∫ ω : RademacherSeq ι, b ^ 4 * ω i ^ 4 ∂μ = b ^ 4 := by
      have hae : (fun ω : RademacherSeq ι ↦ b ^ 4 * ω i ^ 4) =ᵐ[μ] fun _ ↦ b ^ 4 := by
        filter_upwards [hω_four_ae] with ω hω; simp [hω]
      rw [integral_congr_ae hae, integral_const, probReal_univ, smul_eq_mul, one_mul]
    have h_term2 : ∫ ω : RademacherSeq ι, 6 * b ^ 2 * (ω i ^ 2 * S ω ^ 2) ∂μ =
        6 * b ^ 2 * ∑ j ∈ t, w j ^ 2 := by
      have hae : (fun ω : RademacherSeq ι ↦ ω i ^ 2 * S ω ^ 2) =ᵐ[μ] fun ω ↦ S ω ^ 2 := by
        filter_upwards [hω_sq_ae] with ω hω; rw [hω, one_mul]
      rw [integral_const_mul, integral_congr_ae hae, integral_sq_sum_rademacherSeq]
    have hi0 : Integrable (fun ω : RademacherSeq ι ↦ b ^ 4 * ω i ^ 4) μ :=
      (hint_pow 4 0).congr (ae_of_all _ fun ω ↦ by simp) |>.const_mul _
    have hi1 : Integrable (fun ω : RademacherSeq ι ↦ 4 * b ^ 3 * (ω i ^ 3 * S ω)) μ :=
      (hint_pow 3 1).congr (ae_of_all _ fun ω ↦ by simp) |>.const_mul _
    have hi2 : Integrable (fun ω : RademacherSeq ι ↦ 6 * b ^ 2 * (ω i ^ 2 * S ω ^ 2)) μ :=
      (hint_pow 2 2).const_mul _
    have hi3 : Integrable (fun ω : RademacherSeq ι ↦ 4 * b * (ω i * S ω ^ 3)) μ :=
      (hint_pow 1 3).congr (ae_of_all _ fun ω ↦ by simp) |>.const_mul _
    have hi01 : Integrable (fun ω ↦ b ^ 4 * ω i ^ 4 + 4 * b ^ 3 * (ω i ^ 3 * S ω)) μ :=
      hi0.add hi1
    have hi012 : Integrable (fun ω ↦
        (b ^ 4 * ω i ^ 4 + 4 * b ^ 3 * (ω i ^ 3 * S ω)) + 6 * b ^ 2 * (ω i ^ 2 * S ω ^ 2)) μ :=
      hi01.add hi2
    have hi0123 : Integrable (fun ω ↦
        ((b ^ 4 * ω i ^ 4 + 4 * b ^ 3 * (ω i ^ 3 * S ω)) + 6 * b ^ 2 * (ω i ^ 2 * S ω ^ 2)) +
          4 * b * (ω i * S ω ^ 3)) μ :=
      hi012.add hi3
    rw [h_split, integral_add hi0123 hint_S4, integral_add hi012 hi3,
      integral_add hi01 hi2, integral_add hi0 hi1,
      h_term0, integral_const_mul, h_term2, integral_const_mul]
    have h_odd3 : ∫ ω : RademacherSeq ι, ω i ^ 3 * S ω ∂μ = 0 := by
      simpa only [pow_one] using h_ind_odd 3 1 (by decide)
    have h_odd1 : ∫ ω : RademacherSeq ι, ω i * S ω ^ 3 ∂μ = 0 := by
      simpa only [pow_one] using h_ind_odd 1 3 odd_one
    rw [h_odd3, h_odd1, mul_zero, mul_zero, Finset.sum_insert hit]
    have hnonneg : 0 ≤ ∑ j ∈ t, w j ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    nlinarith [sq_nonneg b, ih, hnonneg]

private lemma integrable_pow_four_bernoulliRV_and_le (w : lp (fun _ : ι ↦ ℝ) 2) :
    Integrable (fun ω ↦ bernoulliRV w ω ^ 4) (rademacherSeqMeasure ι) ∧
      ∫ ω, bernoulliRV w ω ^ 4 ∂(rademacherSeqMeasure ι) ≤ 3 * ‖w‖ ^ 4 := by
  let μ := rademacherSeqMeasure ι
  let E := canonicalExhaustion ι
  let S : ℕ → RademacherSeq ι → ℝ := fun n ω ↦ ∑ i ∈ E n, w i * ω i
  have hae := ae_tendsto_bernoulliRV_of_exhaustion (canonicalExhaustion_mono ι)
    (iUnion_canonicalExhaustion ι) w
  have hae_lim : (fun ω ↦ ENNReal.ofReal (bernoulliRV w ω ^ 4)) =ᵐ[μ]
      fun ω ↦ atTop.liminf fun n ↦ ENNReal.ofReal (S n ω ^ 4) := by
    filter_upwards [hae] with ω hω
    exact (((ENNReal.continuous_ofReal.comp (continuous_pow 4)).tendsto (bernoulliRV w ω)).comp
      hω).liminf_eq.symm
  have hS_meas : ∀ n, Measurable (S n) := fun n ↦
    Finset.measurable_sum (E n) fun i _ ↦ (measurable_const_mul (w i)).comp (measurable_pi_apply i)
  have hlin : ∫⁻ ω, ENNReal.ofReal (bernoulliRV w ω ^ 4) ∂μ ≤ ENNReal.ofReal (3 * ‖w‖ ^ 4) := by
    rw [lintegral_congr_ae hae_lim]
    refine (lintegral_liminf_le fun n ↦
      ENNReal.measurable_ofReal.comp ((hS_meas n).pow_const 4)).trans ?_
    refine liminf_le_of_le (by isBoundedDefault) fun b hb ↦ ?_
    obtain ⟨n, hn⟩ := hb.exists
    refine hn.trans ?_
    have hS4_int : Integrable (fun ω ↦ S n ω ^ 4) μ := by
      have hae_t : ∀ᵐ ω ∂μ, ∀ i ∈ E n, |ω i| = 1 :=
        (ae_ball_iff (E n).countable_toSet).mpr fun i _ ↦ ae_abs_eval_rademacherSeq_eq_one ι i
      refine Integrable.mono' (integrable_const ((∑ i ∈ E n, |w i|) ^ 4))
        ((hS_meas n).pow_const 4).aestronglyMeasurable ?_
      filter_upwards [hae_t] with ω hω
      have h_eq4 : ‖S n ω ^ 4‖ = |S n ω| ^ 4 := by
        calc ‖S n ω ^ 4‖ = (S n ω ^ 2) ^ 2 := by
              rw [Real.norm_of_nonneg (by positivity)]; ring
          _ = (|S n ω| ^ 2) ^ 2 := by rw [sq_abs]
          _ = |S n ω| ^ 4 := by ring
      rw [h_eq4]
      refine pow_le_pow_left₀ (abs_nonneg _) ((Finset.abs_sum_le_sum_abs _ _).trans_eq ?_) 4
      exact Finset.sum_congr rfl fun i hi ↦ by rw [abs_mul, hω i hi, mul_one]
    have hofReal := ofReal_integral_eq_lintegral_ofReal hS4_int
      (ae_of_all _ fun ω ↦ by positivity)
    dsimp only [Function.comp_apply] at hofReal ⊢
    rw [← hofReal]
    refine ENNReal.ofReal_le_ofReal ((integral_pow_four_finset_sum_le w).trans ?_)
    have hsum_le : ∑ i ∈ E n, w i ^ 2 ≤ ‖w‖ ^ 2 := by
      rw [← tsum_sq_eq_norm_sq_lp w]
      exact (summable_sq_of_lp w).sum_le_tsum (E n) fun _ _ ↦ sq_nonneg _
    exact mul_le_mul_of_nonneg_left
      ((pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hsum_le 2).trans_eq (by ring))
      (by norm_num)
  have hint4 : Integrable (fun ω ↦ bernoulliRV w ω ^ 4) μ := by
    refine ⟨((measurable_bernoulliRV w).pow_const 4).aestronglyMeasurable, ?_⟩
    change ∫⁻ ω, ‖bernoulliRV w ω ^ 4‖ₑ ∂μ < ⊤
    have h_eq : (fun ω ↦ ‖bernoulliRV w ω ^ 4‖ₑ) = fun ω ↦ ENNReal.ofReal (bernoulliRV w ω ^ 4) :=
      funext fun ω ↦ by rw [Real.eNorm_eq_ofReal (by positivity)]
    rw [h_eq]; exact lt_of_le_of_lt hlin ENNReal.ofReal_lt_top
  refine ⟨hint4, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ω ↦ by positivity)
    ((measurable_bernoulliRV w).pow_const 4).aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) hlin

/-- `L¹`-Khintchine lower bound for square-summable Rademacher series:
`(1 / 2) * ‖w‖ ≤ ∫ |bernoulliRV w|`. -/
theorem half_norm_le_integral_abs_bernoulliRV (w : lp (fun _ : ι ↦ ℝ) 2) :
    (1 / 2 : ℝ) * ‖w‖ ≤ ∫ ω, |bernoulliRV w ω| ∂(rademacherSeqMeasure ι) := by
  by_cases hw0 : ‖w‖ = 0
  · rw [hw0, mul_zero]; exact integral_nonneg fun _ ↦ abs_nonneg _
  have hw_pos : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg w) (Ne.symm hw0)
  let k : ℝ := 2 * ‖w‖
  have hk_pos : 0 < k := by positivity
  have hpoly : ∀ u : ℝ, 0 ≤ u → u ^ 2 ≤ (2 / 3 : ℝ) * k * u + (1 / (3 * k ^ 2)) * u ^ 4 :=
    fun u hu ↦ by
      have hfac : 0 ≤ u * (u - k) ^ 2 * (u + 2 * k) :=
        mul_nonneg (mul_nonneg hu (sq_nonneg _)) (by linarith)
      have h_id : u ^ 4 - 3 * k ^ 2 * u ^ 2 + 2 * k ^ 3 * u = u * (u - k) ^ 2 * (u + 2 * k) := by
        ring
      have h_ineq : 3 * k ^ 2 * u ^ 2 ≤ 2 * k ^ 3 * u + u ^ 4 := by linarith [h_id, hfac]
      have hk2_pos : 0 < 3 * k ^ 2 := by positivity
      calc u ^ 2 = (3 * k ^ 2 * u ^ 2) / (3 * k ^ 2) := by field_simp
        _ ≤ (2 * k ^ 3 * u + u ^ 4) / (3 * k ^ 2) := div_le_div_of_nonneg_right h_ineq hk2_pos.le
        _ = (2 / 3 : ℝ) * k * u + (1 / (3 * k ^ 2)) * u ^ 4 := by field_simp
  have hpt : ∀ ω, bernoulliRV w ω ^ 2 ≤
      (2 / 3 : ℝ) * k * |bernoulliRV w ω| + (1 / (3 * k ^ 2)) * bernoulliRV w ω ^ 4 := fun ω ↦ by
    simpa only [sq_abs, show |bernoulliRV w ω| ^ 4 = bernoulliRV w ω ^ 4 by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq_abs, ← pow_mul]] using
      hpoly |bernoulliRV w ω| (abs_nonneg _)
  have hint1 : Integrable (fun ω ↦ |bernoulliRV w ω|) (rademacherSeqMeasure ι) :=
    (integrable_bernoulliRV w).abs
  obtain ⟨hint4, h4_le⟩ := integrable_pow_four_bernoulliRV_and_le w
  have hint2 : Integrable (fun ω ↦ bernoulliRV w ω ^ 2) (rademacherSeqMeasure ι) :=
    (memLp_two_bernoulliRV w).integrable_sq
  have h1c : Integrable (fun ω ↦ (2 / 3 : ℝ) * k * |bernoulliRV w ω|) (rademacherSeqMeasure ι) :=
    hint1.const_mul _
  have h4c : Integrable (fun ω ↦ (1 / (3 * k ^ 2)) * bernoulliRV w ω ^ 4)
      (rademacherSeqMeasure ι) := hint4.const_mul _
  have hadd : Integrable (fun ω ↦ (2 / 3 : ℝ) * k * |bernoulliRV w ω| +
      (1 / (3 * k ^ 2)) * bernoulliRV w ω ^ 4) (rademacherSeqMeasure ι) :=
    h1c.add h4c
  have h_int := integral_mono hint2 hadd hpt
  rw [integral_add h1c h4c, integral_const_mul, integral_const_mul] at h_int
  have h2_eq : ∫ ω, bernoulliRV w ω ^ 2 ∂(rademacherSeqMeasure ι) = ‖w‖ ^ 2 := by
    simpa [sub_zero] using integral_sq_bernoulliRV_sub w 0
  rw [h2_eq] at h_int
  have h4_term : (1 / (3 * k ^ 2)) * ∫ ω, bernoulliRV w ω ^ 4 ∂(rademacherSeqMeasure ι) ≤
      (1 / 4 : ℝ) * ‖w‖ ^ 2 := by
    calc (1 / (3 * k ^ 2)) * ∫ ω, bernoulliRV w ω ^ 4 ∂(rademacherSeqMeasure ι)
        ≤ (1 / (3 * k ^ 2)) * (3 * ‖w‖ ^ 4) :=
          mul_le_mul_of_nonneg_left h4_le (by positivity)
      _ = (1 / 4 : ℝ) * ‖w‖ ^ 2 := by dsimp only [k]; field_simp; ring
  have h_lin :
      (3 / 4 : ℝ) * ‖w‖ ^ 2 ≤
        (4 / 3 : ℝ) * ‖w‖ * ∫ ω, |bernoulliRV w ω| ∂(rademacherSeqMeasure ι) := by
    have hk_eq : (2 / 3 : ℝ) * k = (4 / 3 : ℝ) * ‖w‖ := by dsimp only [k]; ring
    linarith [hk_eq, h_int, h4_term]
  nlinarith [h_lin, hw_pos]

private lemma finsetBernoulliSup_pair_eq [DecidableEq (lp (fun _ : ι ↦ ℝ) 2)]
    (s t : lp (fun _ : ι ↦ ℝ) 2) :
    finsetBernoulliSup ({s, t} : Finset (lp (fun _ : ι ↦ ℝ) 2)) =
      (1 / 2 : ℝ) * ∫ ω, |bernoulliRV (s - t) ω| ∂(rademacherSeqMeasure ι) := by
  by_cases hst : s = t
  · subst hst; simp
  have h_pair : ∀ ω, ({s, t} : Finset (lp (fun _ : ι ↦ ℝ) 2)).sup' (Finset.insert_nonempty _ _)
      (fun u ↦ bernoulliRV u ω) = max (bernoulliRV s ω) (bernoulliRV t ω) := fun ω ↦ by
    simp [Finset.sup'_insert]
  have hae : (fun ω ↦ max (bernoulliRV s ω) (bernoulliRV t ω)) =ᵐ[rademacherSeqMeasure ι]
      fun ω ↦ (bernoulliRV s ω + bernoulliRV t ω) / 2 + |bernoulliRV (s - t) ω| / 2 := by
    filter_upwards [bernoulliRV_sub_ae s t] with ω hω
    rw [hω]
    rcases le_total (bernoulliRV s ω) (bernoulliRV t ω) with h | h
    · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
    · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]; ring
  rw [finsetBernoulliSup_def, dite_eq_left (Finset.insert_nonempty _ _)]
  simp_rw [h_pair]
  have hf1 : Integrable (fun ω ↦ (bernoulliRV s ω + bernoulliRV t ω) / 2)
      (rademacherSeqMeasure ι) :=
    ((integrable_bernoulliRV s).add (integrable_bernoulliRV t)).div_const 2
  have hf2 : Integrable (fun ω ↦ |bernoulliRV (s - t) ω| / 2) (rademacherSeqMeasure ι) :=
    (integrable_bernoulliRV (s - t)).abs.div_const 2
  rw [integral_congr_ae hae,
    integral_add (f := fun ω ↦ (bernoulliRV s ω + bernoulliRV t ω) / 2)
      (g := fun ω ↦ |bernoulliRV (s - t) ω| / 2) hf1 hf2,
    integral_div,
    integral_add (f := fun ω ↦ bernoulliRV s ω) (g := fun ω ↦ bernoulliRV t ω)
      (integrable_bernoulliRV s) (integrable_bernoulliRV t),
    integral_bernoulliRV, integral_bernoulliRV, zero_add, zero_div, zero_add, integral_div]
  ring

/-- Two-point evaluation `bernoulliSup {s, t} = (1 / 2) * ∫ |bernoulliRV (s - t)|`. -/
theorem bernoulliSup_pair_eq (s t : lp (fun _ : ι ↦ ℝ) 2) :
    bernoulliSup ({s, t} : Set (lp (fun _ : ι ↦ ℝ) 2)) =
      (1 / 2 : ℝ) * ∫ ω, |bernoulliRV (s - t) ω| ∂(rademacherSeqMeasure ι) := by
  classical
  have hset : ({s, t} : Set (lp (fun _ : ι ↦ ℝ) 2)) =
      (({s, t} : Finset (lp (fun _ : ι ↦ ℝ) 2)) : Set (lp (fun _ : ι ↦ ℝ) 2)) := by
    simp
  rw [hset, bernoulliSup_finset, finsetBernoulliSup_pair_eq]

/-- Distance between two points is bounded by `4 * bernoulliSup {s, t}`. -/
theorem norm_sub_le_four_mul_bernoulliSup_pair (s t : lp (fun _ : ι ↦ ℝ) 2) :
    ‖s - t‖ ≤ 4 * bernoulliSup ({s, t} : Set (lp (fun _ : ι ↦ ℝ) 2)) := by
  rw [bernoulliSup_pair_eq]
  linarith [half_norm_le_integral_abs_bernoulliRV (s - t)]

/-- Any two points `s, t ∈ T` satisfy `dist s t ≤ 4 * bernoulliSup T` when `b^∞(T) < ∞`. -/
theorem dist_le_four_mul_bernoulliSup {T : Set (lp (fun _ : ι ↦ ℝ) 2)}
    (hfin : ennrealBernoulliSup T ≠ ⊤) {s t : lp (fun _ : ι ↦ ℝ) 2} (hs : s ∈ T) (ht : t ∈ T) :
    dist s t ≤ 4 * bernoulliSup T := by
  rw [dist_eq_norm]
  have hsub : ({s, t} : Set (lp (fun _ : ι ↦ ℝ) 2)) ⊆ T := by
    intro x hx
    rcases hx with rfl | rfl <;> assumption
  exact (norm_sub_le_four_mul_bernoulliSup_pair s t).trans
    (mul_le_mul_of_nonneg_left (bernoulliSup_mono hsub hfin) (by norm_num))

/-- Diameter bound (`\ref{prop:bp-defs-khintchine-diam}`):
`Metric.diam T ≤ 4 * bernoulliSup T` when `b^∞(T) < ∞`. -/
theorem diam_le_four_mul_bernoulliSup {T : Set (lp (fun _ : ι ↦ ℝ) 2)}
    (hfin : ennrealBernoulliSup T ≠ ⊤) :
    Metric.diam T ≤ 4 * bernoulliSup T :=
  Metric.diam_le_of_forall_dist_le (mul_nonneg (by norm_num) (bernoulliSup_nonneg T))
    fun _ hx _ hy ↦ dist_le_four_mul_bernoulliSup hfin hx hy

end BernoulliSupremum

/-! ### 3. Non-Vacuity Witness on `ℓ²(ℕ)` -/

section Witnesses

/-- Exact calculation on `ℓ²(ℕ)`: `bernoulliSup {0, lp.single 2 0 1} = 1 / 2`. -/
theorem bernoulliSup_zero_single_zero :
    bernoulliSup ({0, lp.single 2 (0 : ℕ) (1 : ℝ)} : Set (lp (fun _ : ℕ ↦ ℝ) 2)) = 1 / 2 := by
  let e₀ : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 0 1
  rw [bernoulliSup_pair_eq 0 e₀, sub_eq_add_neg, zero_add]
  have hae : (fun ω : RademacherSeq ℕ ↦ |bernoulliRV (-e₀) ω|) =ᵐ[rademacherSeqMeasure ℕ]
      fun _ ↦ (1 : ℝ) := by
    have hneg := bernoulliRV_neg_ae e₀
    have he₀ : bernoulliRV e₀ =ᵐ[rademacherSeqMeasure ℕ] fun ω ↦ ω 0 := by
      have hae_s := ae_tendsto_bernoulliRV_of_exhaustion (canonicalExhaustion_mono ℕ)
        (iUnion_canonicalExhaustion ℕ) e₀
      obtain ⟨N, hN⟩ := exists_subset_exhaustion (canonicalExhaustion_mono ℕ)
        (iUnion_canonicalExhaustion ℕ) ({0} : Finset ℕ)
      filter_upwards [hae_s] with ω hω
      have hconst : Tendsto (fun n ↦ ∑ i ∈ canonicalExhaustion ℕ n, e₀ i * ω i) atTop
          (𝓝 (ω 0)) := by
        refine tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩)
        have h0mem : (0 : ℕ) ∈ canonicalExhaustion ℕ n :=
          (hN.trans (canonicalExhaustion_mono ℕ hn)) (Finset.mem_singleton_self 0)
        have hsum_eq : ∑ i ∈ canonicalExhaustion ℕ n, e₀ i * ω i = e₀ 0 * ω 0 :=
          Finset.sum_eq_single (a := 0) (f := fun i ↦ e₀ i * ω i)
            (fun i _ hi0 ↦ by dsimp only [e₀]; rw [lp.single_apply_ne _ _ _ hi0, zero_mul])
            (fun hnot ↦ absurd h0mem hnot)
        have he00 : e₀ 0 = 1 := by dsimp only [e₀]; exact lp.single_apply_self 2 0 1
        exact (hsum_eq.trans (by rw [he00, one_mul])).symm
      exact tendsto_nhds_unique hω hconst
    have h_abs := ae_abs_eval_rademacherSeq_eq_one ℕ 0
    filter_upwards [hneg, he₀, h_abs] with ω h1 h2 h3
    rw [h1, abs_neg, h2, h3]
  rw [integral_congr_ae hae, integral_const, probReal_univ, smul_eq_mul, mul_one, mul_one]

/-- Strict positivity and non-triviality witness for `bernoulliSup` on `ℓ²(ℕ)`. -/
theorem bernoulliSup_zero_single_zero_pos :
    0 < bernoulliSup ({0, lp.single 2 (0 : ℕ) (1 : ℝ)} : Set (lp (fun _ : ℕ ↦ ℝ) 2)) := by
  rw [bernoulliSup_zero_single_zero]
  norm_num

end Witnesses

end PaperLib.ProbabilityTheory
