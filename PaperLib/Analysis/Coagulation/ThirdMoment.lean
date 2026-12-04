module

public import PaperLib.Analysis.Coagulation.Spatial
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.PNat.Interval
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Topology.Algebra.InfiniteSum.UniformOn

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.InfiniteSum.TsumUniformlyOn

/-!
# Third-Moment Propagation for Spatial Multiplicative Coagulation

This module proves third-moment Grönwall propagation (`Coagulation.globalMomentENN_three_le` and
`Coagulation.globalMoment_three_le`) for spatial multiplicative Smoluchowski solutions on
$[0, T_1)$ under condition (A1), together with reusable positive-integer uniform-summability,
term-by-term differentiation, and spatial partial-sum moment identities.

## Main declarations

* `Coagulation.summable_pnat_of_sum_Icc_le`, `Coagulation.tendsto_sum_Icc_pnat_tsum`,
  `Coagulation.tsum_sub_sum_Icc_eq_tsum_ite`: positive-integer partial-sum convergence and tail
  identities.
* `Coagulation.hasDerivWithinAt_Ico_of_hasSumUniformlyOn`,
  `Coagulation.hasSumUniformlyOn_of_nonneg_le`,
  `Coagulation.hasSumUniformlyOn_nonneg_of_tail_Icc_lt`,
  `Coagulation.hasSumUniformlyOn_sub`, `Coagulation.hasSumUniformlyOn_mul_const`,
  `Coagulation.exists_tail_Icc_lt_of_hasSumUniformlyOn`,
  `Coagulation.exists_finset_tail_lt_of_hasSumUniformlyOn`: uniform-convergence and term-by-term
  differentiation criteria on $[0, T_1)$.
* `Coagulation.sum_Icc_pow_mul_spatialCoagGain`,
  `Coagulation.sum_Icc_pow_mul_spatialCoagLoss`: finite-cutoff moment identities for the
  spatial coagulation gain and loss operators.
* `Coagulation.globalMomentENN_three_le`, `Coagulation.globalMoment_three_le`: finite third
  moment and Grönwall bound $M_3(t) \le M_3(0) \exp(3 B \int_0^t M_2(s)\,ds)$ under (A1).
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Coagulation

/-! ### Helper Lemmas for Positive-Integer Sums, Uniform Convergence, and Derivatives -/

private lemma sum_pnat_Icc_eq_sum_range {α : Type*} [AddCommMonoid α] (f : ℕ+ → α) (N : ℕ+) :
    ∑ n ∈ Finset.range (N : ℕ), f n.succPNat = ∑ i ∈ Finset.Icc (1 : ℕ+) N, f i := by
  refine Finset.sum_nbij' (fun n ↦ n.succPNat) (fun i ↦ i.natPred) ?_ ?_ ?_ ?_ ?_
  · intro n hn
    rw [Finset.mem_range] at hn
    rw [Finset.mem_Icc]
    refine ⟨one_le, ?_⟩
    change (n.succPNat : ℕ) ≤ (N : ℕ)
    rw [Nat.succPNat_coe]
    omega
  · intro i hi
    rw [Finset.mem_Icc] at hi
    rw [Finset.mem_range, PNat.natPred]
    have hle : (i : ℕ) ≤ (N : ℕ) := hi.2
    have hpos : 0 < (i : ℕ) := i.pos
    omega
  · intro n _
    simp
  · intro i _
    simp
  · intro n _
    rfl

/-- Summability on $\mathbb{N}_+$ for a nonnegative sequence with bounded partial sums
$\sum_{i=1}^N f(i) \le C$. -/
lemma summable_pnat_of_sum_Icc_le {f : ℕ+ → ℝ} (hf : ∀ i, 0 ≤ f i) {C : ℝ}
    (hC : ∀ N : ℕ+, ∑ i ∈ Finset.Icc (1 : ℕ+) N, f i ≤ C) : Summable f := by
  rw [← OrderIso.pnatIsoNat.symm.summable_iff]
  refine summable_of_sum_range_le (c := C) (fun n ↦ hf _) fun N ↦ ?_
  cases N with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    exact (hf 1).trans (by simpa using hC 1)
  | succ m =>
    have hN := sum_pnat_Icc_eq_sum_range f ⟨m + 1, Nat.succ_pos m⟩
    simp only [PNat.mk_coe] at hN
    change ∑ n ∈ Finset.range (m + 1), f n.succPNat ≤ C
    rw [hN]
    exact hC ⟨m + 1, Nat.succ_pos m⟩

/-- Convergence of the $\mathbb{N}_+$ partial sums $\sum_{i=1}^N f(i)$ to $\sum_{i \ge 1} f(i)$
for any summable sequence $f : \mathbb{N}_+ \to \mathbb{R}$. -/
lemma tendsto_sum_Icc_pnat_tsum {f : ℕ+ → ℝ} (hs : Summable f) :
    Tendsto (fun N : ℕ+ ↦ ∑ i ∈ Finset.Icc (1 : ℕ+) N, f i) atTop (𝓝 (∑' i : ℕ+, f i)) := by
  have hs' : Summable (fun n : ℕ ↦ f n.succPNat) :=
    OrderIso.pnatIsoNat.symm.summable_iff.2 hs
  have ht : Tendsto (fun n ↦ ∑ k ∈ Finset.range n, f k.succPNat) atTop
      (𝓝 (∑' k : ℕ, f k.succPNat)) := hs'.hasSum.tendsto_sum_nat
  have htsum : (∑' k : ℕ, f k.succPNat) = ∑' i : ℕ+, f i :=
    Equiv.tsum_eq OrderIso.pnatIsoNat.symm.toEquiv f
  rw [htsum] at ht
  have hcomp : Tendsto (fun N : ℕ+ ↦ (N : ℕ)) atTop atTop :=
    tendsto_atTop_atTop.2 fun b ↦ ⟨⟨max b 1, by omega⟩, fun N hN ↦ by
      have : max b 1 ≤ (N : ℕ) := hN
      omega⟩
  refine (ht.comp hcomp).congr' ?_
  filter_upwards with N
  exact sum_pnat_Icc_eq_sum_range f N

private lemma sum_Icc_sum_Ico_eq_sum_filter {α : Type*} [AddCommMonoid α]
    (N : ℕ+) (F : ℕ+ → ℕ+ → α) :
    ∑ i ∈ Finset.Icc (1 : ℕ+) N, ∑ j ∈ Finset.Ico (1 : ℕ+) i, F j (i - j) =
      ∑ j ∈ Finset.Icc (1 : ℕ+) N,
        ∑ z ∈ (Finset.Icc (1 : ℕ+) N).filter (fun z : ℕ+ ↦ j + z ≤ N), F j z := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_nbij'
    (fun p : Σ _ : ℕ+, ℕ+ ↦ (⟨p.2, p.1 - p.2⟩ : Σ _ : ℕ+, ℕ+))
    (fun q : Σ _ : ℕ+, ℕ+ ↦ (⟨q.1 + q.2, q.1⟩ : Σ _ : ℕ+, ℕ+)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨i, j⟩ hp
    rw [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_Ico] at hp
    rw [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨one_le, hp.2.2.le.trans hp.1.2⟩,
      ⟨one_le, (PNat.sub_le i j).trans hp.1.2⟩, ?_⟩
    change j + (i - j) ≤ N
    rw [PNat.add_sub_of_lt hp.2.2]
    exact hp.1.2
  · rintro ⟨j, z⟩ hq
    rw [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter, Finset.mem_Icc] at hq
    rw [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_Ico]
    exact ⟨⟨one_le, hq.2.2⟩, ⟨one_le, PNat.lt_add_right j z⟩⟩
  · rintro ⟨i, j⟩ hp
    rw [Finset.mem_sigma, Finset.mem_Ico] at hp
    ext
    · simp only [PNat.add_sub_of_lt hp.2.2]
    · rfl
  · rintro ⟨j, z⟩ _
    ext
    · rfl
    · simp only [add_comm j z, PNat.add_sub]
  · intro _ _
    rfl

private lemma hasDerivWithinAt_Icc_of_tendstoUniformlyOn {ι : Type*} {l : Filter ι} [NeBot l]
    {f f' : ι → ℝ → ℝ} {g g' : ℝ → ℝ} {a b t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b)
    (hf' : TendstoUniformlyOn f' g' l (Icc a b))
    (hf : ∀ᶠ n in l, ∀ t ∈ Icc a b, HasDerivWithinAt (f n) (f' n t) (Icc a b) t)
    (hfg : ∀ t ∈ Icc a b, Tendsto (fun n ↦ f n t) l (𝓝 (g t))) :
    HasDerivWithinAt g (g' t₀) (Icc a b) t₀ := by
  rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  have hε4 : 0 < ε / 4 := by positivity
  have htail := (Metric.tendstoUniformlyOn_iff.1 hf') (ε / 4) hε4
  obtain ⟨n₀, hn₀_unif, hn₀_der⟩ := (htail.and hf).exists
  have hdiff_bound :
      ∀ y ∈ Icc a b, ‖(g y - f n₀ y) - (g t₀ - f n₀ t₀)‖ ≤ 2 * (ε / 4) * ‖y - t₀‖ := by
    intro y hy
    have hlim : Tendsto (fun n ↦ ‖(f n y - f n₀ y) - (f n t₀ - f n₀ t₀)‖) l
        (𝓝 ‖(g y - f n₀ y) - (g t₀ - f n₀ t₀)‖) :=
      (((hfg y hy).sub_const _).sub ((hfg t₀ ht₀).sub_const _)).norm
    refine le_of_tendsto hlim ?_
    filter_upwards [htail, hf] with n hn_unif hn_der
    have hsub : ∀ z ∈ Icc a b,
        HasDerivWithinAt (fun s ↦ f n s - f n₀ s) (f' n z - f' n₀ z) (Icc a b) z :=
      fun z hz ↦ (hn_der z hz).sub (hn₀_der z hz)
    have hbd : ∀ z ∈ Icc a b, ‖f' n z - f' n₀ z‖ ≤ 2 * (ε / 4) := by
      intro z hz
      have h1 : ‖g' z - f' n z‖ < ε / 4 := by
        simpa [Real.dist_eq, abs_sub_comm] using hn_unif z hz
      have h2 : ‖g' z - f' n₀ z‖ < ε / 4 := by
        simpa [Real.dist_eq, abs_sub_comm] using hn₀_unif z hz
      calc ‖f' n z - f' n₀ z‖
          = ‖(g' z - f' n₀ z) - (g' z - f' n z)‖ := by ring_nf
        _ ≤ ‖g' z - f' n₀ z‖ + ‖g' z - f' n z‖ := norm_sub_le _ _
        _ ≤ ε / 4 + ε / 4 := add_le_add h2.le h1.le
        _ = 2 * (ε / 4) := by ring
    exact (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le hsub hbd ht₀ hy
  have hn₀_o := Asymptotics.isLittleO_iff.1 (hasDerivWithinAt_iff_isLittleO.1 (hn₀_der t₀ ht₀))
    hε4
  filter_upwards [hn₀_o, self_mem_nhdsWithin] with y hy_o hy_mem
  have h1 := hdiff_bound y hy_mem
  have h2 : ‖f n₀ y - f n₀ t₀ - (y - t₀) • f' n₀ t₀‖ ≤ (ε / 4) * ‖y - t₀‖ := hy_o
  have h3 : ‖(y - t₀) • (f' n₀ t₀ - g' t₀)‖ ≤ (ε / 4) * ‖y - t₀‖ := by
    have h0 : ‖f' n₀ t₀ - g' t₀‖ < ε / 4 := by
      simpa [Real.dist_eq, abs_sub_comm] using hn₀_unif t₀ ht₀
    rw [norm_smul, mul_comm]
    exact mul_le_mul_of_nonneg_right h0.le (norm_nonneg _)
  have hid : g y - g t₀ - (y - t₀) • g' t₀ =
      ((g y - f n₀ y) - (g t₀ - f n₀ t₀)) + (f n₀ y - f n₀ t₀ - (y - t₀) • f' n₀ t₀) +
        (y - t₀) • (f' n₀ t₀ - g' t₀) := by
    simp only [smul_eq_mul]
    ring
  rw [hid]
  have htri : ‖((g y - f n₀ y) - (g t₀ - f n₀ t₀)) +
        (f n₀ y - f n₀ t₀ - (y - t₀) • f' n₀ t₀) + (y - t₀) • (f' n₀ t₀ - g' t₀)‖ ≤
      ‖(g y - f n₀ y) - (g t₀ - f n₀ t₀)‖ + ‖f n₀ y - f n₀ t₀ - (y - t₀) • f' n₀ t₀‖ +
        ‖(y - t₀) • (f' n₀ t₀ - g' t₀)‖ :=
    (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  linarith

/-- Term-by-term right differentiation on $[0, T_1)$ from uniform convergence of the derivative
series on every compact subinterval $[0, T] \subset [0, T_1)$. -/
lemma hasDerivWithinAt_Ico_of_hasSumUniformlyOn {ι : Type*} {T₁ : ℝ}
    {f f' : ι → ℝ → ℝ} {g g' : ℝ → ℝ} {t₀ : ℝ} (ht₀ : t₀ ∈ Ico 0 T₁)
    (hsum : ∀ T ∈ Ico 0 T₁, HasSumUniformlyOn f' g' (Icc 0 T))
    (hf : ∀ i t, t ∈ Ico 0 T₁ → HasDerivWithinAt (f i) (f' i t) (Ico 0 T₁) t)
    (hfg : ∀ t ∈ Ico 0 T₁, HasSum (fun i ↦ f i t) (g t)) :
    HasDerivWithinAt g (g' t₀) (Ico 0 T₁) t₀ := by
  let T := (t₀ + T₁) / 2
  have htT : t₀ < T := by
    dsimp [T]
    linarith [ht₀.2]
  have hTT₁ : T < T₁ := by
    dsimp [T]
    linarith [ht₀.2]
  have hTmem : T ∈ Ico 0 T₁ := ⟨ht₀.1.trans htT.le, hTT₁⟩
  have hsub : Icc 0 T ⊆ Ico 0 T₁ := Icc_subset_Ico_right hTT₁
  have hderiv : HasDerivWithinAt g (g' t₀) (Icc 0 T) t₀ := by
    refine hasDerivWithinAt_Icc_of_tendstoUniformlyOn (a := 0) (b := T)
      ⟨ht₀.1, htT.le⟩ (hsum T hTmem).tendstoUniformlyOn
      (Eventually.of_forall fun F t ht ↦ HasDerivWithinAt.fun_sum fun i _ ↦
        (hf i t (hsub ht)).mono hsub)
      (fun t ht ↦ hfg t (hsub ht))
  refine hderiv.mono_of_mem_nhdsWithin ?_
  exact Filter.mem_of_superset (inter_mem_nhdsWithin (Ico 0 T₁) (Iio_mem_nhds htT))
    fun u hu ↦ ⟨hu.1.1, hu.2.le⟩

/-- Comparison test for `HasSumUniformlyOn`: if $0 \le f(i, x) \le C g(i, x)$ on $s$ with
$C \ge 0$ and $\sum_i g(i, x)$ converges uniformly on $s$, then $\sum_i f(i, x)$ converges
uniformly on $s$. -/
lemma hasSumUniformlyOn_of_nonneg_le {ι β : Type*} {f g : ι → β → ℝ} {s : Set β}
    {C : ℝ} (hC : 0 ≤ C) (hf : ∀ i x, x ∈ s → 0 ≤ f i x)
    (hle : ∀ i x, x ∈ s → f i x ≤ C * g i x)
    (hg : HasSumUniformlyOn g (fun x ↦ ∑' i, g i x) s) :
    HasSumUniformlyOn f (fun x ↦ ∑' i, f i x) s := by
  have hg_sum : ∀ x ∈ s, Summable (fun i ↦ g i x) :=
    fun x hx ↦ (hg.hasSum hx).summable
  rw [hasSumUniformlyOn_iff_tendstoUniformlyOn, Metric.tendstoUniformlyOn_iff] at hg ⊢
  intro ε hε
  by_cases hC0 : C = 0
  · refine Eventually.of_forall fun F x hx ↦ ?_
    have hf0 : ∀ i, f i x = 0 := fun i ↦ le_antisymm (by simpa [hC0] using hle i x hx) (hf i x hx)
    simpa [hf0] using hε
  · have hCpos : 0 < C := lt_of_le_of_ne hC (Ne.symm hC0)
    filter_upwards [hg (ε / C) (div_pos hε hCpos)] with F hF x hx
    have hgs := hg_sum x hx
    have hfs : Summable (fun i ↦ f i x) :=
      Summable.of_nonneg_of_le (fun i ↦ hf i x hx) (fun i ↦ hle i x hx) (hgs.mul_left C)
    have hfn : 0 ≤ ∑' i : {i : ι // i ∉ F}, f i x := tsum_nonneg fun i ↦ hf i x hx
    rw [Real.dist_eq, ← hfs.sum_add_tsum_subtype_compl F, add_sub_cancel_left,
      abs_of_nonneg hfn]
    have hgn : 0 ≤ ∑' i : {i : ι // i ∉ F}, g i x :=
      tsum_nonneg fun i ↦ nonneg_of_mul_nonneg_right ((hf i x hx).trans (hle i x hx)) hCpos
    have hle_tail : ∑' i : {i : ι // i ∉ F}, f i x ≤ C * ∑' i : {i : ι // i ∉ F}, g i x := by
      have hmul : C * ∑' i : {i : ι // i ∉ F}, g i x =
          ∑' i : {i : ι // i ∉ F}, C * g i x :=
        ((hgs.subtype (fun i ↦ i ∉ F)).tsum_mul_left C).symm
      rw [hmul]
      exact (hfs.subtype (fun i ↦ i ∉ F)).tsum_le_tsum (fun i ↦ hle i x hx)
        ((hgs.subtype (fun i ↦ i ∉ F)).mul_left C)
    have hdist_g : ∑' i : {i : ι // i ∉ F}, g i x < ε / C := by
      have hx' : dist (∑' i, g i x) (∑ i ∈ F, g i x) < ε / C := hF x hx
      rwa [Real.dist_eq, ← hgs.sum_add_tsum_subtype_compl F, add_sub_cancel_left,
        abs_of_nonneg hgn] at hx'
    calc ∑' i : {i : ι // i ∉ F}, f i x
        ≤ C * ∑' i : {i : ι // i ∉ F}, g i x := hle_tail
      _ < C * (ε / C) := mul_lt_mul_of_pos_left hdist_g hCpos
      _ = ε := mul_div_cancel₀ ε hCpos.ne'

/-- Uniform convergence on $s$ of a nonnegative $\mathbb{N}_+$-indexed series whose interval tail
$\sum_{i > N} f(i, x)$ vanishes uniformly on $s$. -/
lemma hasSumUniformlyOn_nonneg_of_tail_Icc_lt {β : Type*} {f : ℕ+ → β → ℝ} {s : Set β}
    (hf : ∀ i x, x ∈ s → 0 ≤ f i x)
    (hsum : ∀ x ∈ s, Summable (fun i : ℕ+ ↦ f i x))
    (htail : ∀ ε > 0, ∃ N : ℕ+, ∀ x ∈ s, ∑' i : ℕ+, (if N < i then f i x else 0) < ε) :
    HasSumUniformlyOn f (fun x ↦ ∑' i : ℕ+, f i x) s := by
  classical
  rw [hasSumUniformlyOn_iff_tendstoUniformlyOn, Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := htail ε hε
  rw [eventually_atTop]
  refine ⟨Finset.Icc (1 : ℕ+) N, fun F hF x hx ↦ ?_⟩
  have hfs := hsum x hx
  have hfn : 0 ≤ ∑' i : {i : ℕ+ // i ∉ F}, f i x := tsum_nonneg fun i ↦ hf i x hx
  rw [Real.dist_eq, ← hfs.sum_add_tsum_subtype_compl F, add_sub_cancel_left,
    abs_of_nonneg hfn]
  have hsub : (∑' i : {i : ℕ+ // i ∉ F}, f i x) =
      ∑' i : ℕ+, (F : Set ℕ+)ᶜ.indicator (fun i ↦ f i x) i :=
    tsum_subtype (F : Set ℕ+)ᶜ (fun i ↦ f i x)
  rw [hsub]
  have hle : ∑' i : ℕ+, (F : Set ℕ+)ᶜ.indicator (fun i ↦ f i x) i ≤
      ∑' i : ℕ+, (if N < i then f i x else 0) := by
    refine (hfs.indicator _).tsum_le_tsum (fun i ↦ ?_) ?_
    · by_cases hiF : i ∈ (F : Set ℕ+)ᶜ
      · rw [Set.indicator_of_mem hiF]
        have hiN : N < i := by
          by_contra hnot
          exact hiF (hF (Finset.mem_Icc.2 ⟨one_le, le_of_not_gt hnot⟩))
        simp [hiN]
      · rw [Set.indicator_of_notMem hiF]
        split_ifs
        · exact hf i x hx
        · exact le_rfl
    · refine hfs.of_nonneg_of_le (fun i ↦ by split_ifs <;> [exact hf i x hx; exact le_rfl])
        (fun i ↦ by split_ifs <;> [exact le_rfl; exact hf i x hx])
  exact hle.trans_lt (hN x hx)

/-- Linearity of `HasSumUniformlyOn` under subtraction. -/
lemma hasSumUniformlyOn_sub {ι β : Type*} {f g : ι → β → ℝ} {F G : β → ℝ} {s : Set β}
    (hf : HasSumUniformlyOn f F s) (hg : HasSumUniformlyOn g G s) :
    HasSumUniformlyOn (fun i x ↦ f i x - g i x) (fun x ↦ F x - G x) s := by
  rw [hasSumUniformlyOn_iff_tendstoUniformlyOn] at hf hg ⊢
  refine (hf.sub hg).congr ?_
  filter_upwards with U x _
  exact (Finset.sum_sub_distrib (f := fun i ↦ f i x) (g := fun i ↦ g i x)).symm

/-- Right scalar multiplication preserves `HasSumUniformlyOn`. -/
lemma hasSumUniformlyOn_mul_const {ι β : Type*} {f : ι → β → ℝ} {F : β → ℝ} {s : Set β}
    (hf : HasSumUniformlyOn f F s) (c : ℝ) :
    HasSumUniformlyOn (fun i x ↦ f i x * c) (fun x ↦ F x * c) s := by
  rw [hasSumUniformlyOn_iff_tendstoUniformlyOn, Metric.tendstoUniformlyOn_iff] at hf ⊢
  intro ε hε
  by_cases hc : c = 0
  · refine Eventually.of_forall fun U x _ ↦ by simpa [hc] using hε
  · have hc_pos : 0 < |c| := abs_pos.2 hc
    filter_upwards [hf (ε / |c|) (div_pos hε hc_pos)] with U hU x hx
    have h1 := hU x hx
    rw [Real.dist_eq] at h1 ⊢
    rw [← Finset.sum_mul, ← sub_mul, abs_mul]
    calc |F x - ∑ i ∈ U, f i x| * |c| < (ε / |c|) * |c| := mul_lt_mul_of_pos_right h1 hc_pos
      _ = ε := div_mul_cancel₀ ε hc_pos.ne'

/-- Reindexing identity for the $m$-th power partial sum ($m \ge 1$) of `spatialCoagGain`
over $1 \le k \le N$. -/
lemma sum_Icc_pow_mul_spatialCoagGain {S : Type*} {G : S → S → ℝ}
    {lam : ℝ → ℕ+ → S → ℝ} {T₁ : ℝ} (hsol : IsSpatialCoagSol G lam T₁)
    {s : ℝ} (hs : s ∈ Ico 0 T₁) {m : ℕ} (hm : 1 ≤ m) (N : ℕ+) (x : S) :
    ∑ k ∈ Finset.Icc (1 : ℕ+) N, ((k : ℕ) : ℝ) ^ m * spatialCoagGain G lam s k x =
      ∑' y : S, ∑ j ∈ Finset.Icc (1 : ℕ+) N,
        ∑ z ∈ (Finset.Icc (1 : ℕ+) N).filter (fun z : ℕ+ ↦ j + z ≤ N),
          (((j + z : ℕ+) : ℕ) : ℝ) ^ (m - 1) * ((j : ℕ) : ℝ) ^ 2 * ((z : ℕ) : ℝ) *
            G x y * lam s j x * lam s z y := by
  have hgain_sum : ∀ k ∈ Finset.Icc (1 : ℕ+) N,
      Summable fun y : S ↦ ((k : ℕ) : ℝ) ^ m * ∑ j ∈ Finset.Ico (1 : ℕ+) k,
        (((j : ℕ) : ℝ) / ((k : ℕ) : ℝ)) * (((j : ℕ) : ℝ) * (((k - j : ℕ+) : ℕ) : ℝ)) *
          G x y * lam s j x * lam s (k - j) y :=
    fun k _ ↦ (hsol.2.1 s hs k x).mul_left _
  have hterm (k : ℕ+) (y : S) :
      ((k : ℕ) : ℝ) ^ m * ∑ j ∈ Finset.Ico (1 : ℕ+) k,
        (((j : ℕ) : ℝ) / ((k : ℕ) : ℝ)) * (((j : ℕ) : ℝ) * (((k - j : ℕ+) : ℕ) : ℝ)) *
          G x y * lam s j x * lam s (k - j) y =
        ∑ j ∈ Finset.Ico (1 : ℕ+) k,
          ((k : ℕ) : ℝ) ^ (m - 1) * ((j : ℕ) : ℝ) ^ 2 * (((k - j : ℕ+) : ℕ) : ℝ) *
            G x y * lam s j x * lam s (k - j) y := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hk0 : ((k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 k.ne_zero
    have hm' : ((k : ℕ) : ℝ) ^ m = ((k : ℕ) : ℝ) ^ (m - 1) * ((k : ℕ) : ℝ) := by
      rw [← pow_succ, Nat.sub_add_cancel hm]
    rw [hm']
    field_simp
  simp_rw [spatialCoagGain_def, ← Summable.tsum_mul_left _ (hsol.2.1 s hs _ x)]
  rw [← Summable.tsum_finsetSum hgain_sum]
  refine tsum_congr fun y ↦ ?_
  simp_rw [hterm _ y]
  have hrew := sum_Icc_sum_Ico_eq_sum_filter N
    (fun j z ↦ (((j + z : ℕ+) : ℕ) : ℝ) ^ (m - 1) * ((j : ℕ) : ℝ) ^ 2 * ((z : ℕ) : ℝ) *
      G x y * lam s j x * lam s z y)
  refine Eq.trans ?_ hrew
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_Ico] at hj
  have hadd : j + (k - j) = k := PNat.add_sub_of_lt hj.2
  simp_rw [hadd]

/-- Expansion identity for the $m$-th power partial sum of `spatialCoagLoss` over
$1 \le k \le N$. -/
lemma sum_Icc_pow_mul_spatialCoagLoss {S : Type*} {G : S → S → ℝ}
    {lam : ℝ → ℕ+ → S → ℝ} {T₁ : ℝ} (hsol : IsSpatialCoagSol G lam T₁)
    {s : ℝ} (hs : s ∈ Ico 0 T₁) (m : ℕ) (N : ℕ+) (x : S) :
    ∑ k ∈ Finset.Icc (1 : ℕ+) N, ((k : ℕ) : ℝ) ^ m * spatialCoagLoss G lam s k x =
      ∑' y : S, ∑ j ∈ Finset.Icc (1 : ℕ+) N,
        ∑' z : ℕ+, ((j : ℕ) : ℝ) ^ (m + 1) * ((z : ℕ) : ℝ) * G x y * lam s j x * lam s z y := by
  have hloss_sum : ∀ j ∈ Finset.Icc (1 : ℕ+) N,
      Summable fun y : S ↦ ((j : ℕ) : ℝ) ^ (m + 1) * lam s j x *
        ∑' z : ℕ+, ((z : ℕ) : ℝ) * G x y * lam s z y :=
    fun j _ ↦ (hsol.2.2.2.1 s hs x).mul_left (((j : ℕ) : ℝ) ^ (m + 1) * lam s j x)
  have h1 (j : ℕ+) : ((j : ℕ) : ℝ) ^ m * spatialCoagLoss G lam s j x =
      ∑' y : S, ((j : ℕ) : ℝ) ^ (m + 1) * lam s j x *
        ∑' z : ℕ+, ((z : ℕ) : ℝ) * G x y * lam s z y := by
    rw [spatialCoagLoss_def]
    calc ((j : ℕ) : ℝ) ^ m * (((j : ℕ) : ℝ) * lam s j x *
          ∑' y : S, ∑' z : ℕ+, ((z : ℕ) : ℝ) * G x y * lam s z y)
        = (((j : ℕ) : ℝ) ^ (m + 1) * lam s j x) *
            ∑' y : S, ∑' z : ℕ+, ((z : ℕ) : ℝ) * G x y * lam s z y := by
          rw [pow_succ]; ring
      _ = ∑' y : S, ((j : ℕ) : ℝ) ^ (m + 1) * lam s j x *
            ∑' z : ℕ+, ((z : ℕ) : ℝ) * G x y * lam s z y :=
          ((hsol.2.2.2.1 s hs x).tsum_mul_left _).symm
  simp_rw [h1]
  rw [← Summable.tsum_finsetSum hloss_sum]
  refine tsum_congr fun y ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← (hsol.2.2.1 s hs x y).tsum_mul_left (((j : ℕ) : ℝ) ^ (m + 1) * lam s j x)]
  exact tsum_congr fun z ↦ by ring

/-- Tail expression $\sum_{k \ge 1} f(k) - \sum_{k=1}^K f(k) = \sum_{k > K} f(k)$ for a
summable function $f : \mathbb{N}_+ \to \mathbb{R}$. -/
lemma tsum_sub_sum_Icc_eq_tsum_ite {f : ℕ+ → ℝ} (hf : Summable f) (K : ℕ+) :
    (∑' k : ℕ+, f k) - ∑ k ∈ Finset.Icc (1 : ℕ+) K, f k =
      ∑' k : ℕ+, (if K < k then f k else 0) := by
  have h1 : (∑' k : ℕ+, f k) - ∑ k ∈ Finset.Icc (1 : ℕ+) K, f k =
      ∑' k : {k : ℕ+ // k ∉ Finset.Icc (1 : ℕ+) K}, f k := by
    rw [← hf.sum_add_tsum_subtype_compl (Finset.Icc (1 : ℕ+) K), add_sub_cancel_left]
  have hsub : (∑' k : {k : ℕ+ // k ∉ Finset.Icc (1 : ℕ+) K}, f k) =
      ∑' k : ℕ+, (Finset.Icc (1 : ℕ+) K : Set ℕ+)ᶜ.indicator f k :=
    tsum_subtype (Finset.Icc (1 : ℕ+) K : Set ℕ+)ᶜ f
  rw [h1, hsub]
  refine tsum_congr fun k ↦ ?_
  by_cases hk : k ∈ (Finset.Icc (1 : ℕ+) K : Set ℕ+)ᶜ
  · have hlt : K < k := by
      by_contra hnot
      exact hk (Finset.mem_Icc.2 ⟨one_le, le_of_not_gt hnot⟩)
    rw [Set.indicator_of_mem hk, ite_eq_left_iff.2 fun h ↦ absurd hlt h]
  · have hle : ¬ K < k := by
      rw [Set.mem_compl_iff, Finset.mem_coe, not_not, Finset.mem_Icc] at hk
      exact not_lt.2 hk.2
    rw [Set.indicator_of_notMem hk, ite_eq_right_iff.2 fun h ↦ absurd h hle]

/-- Uniform smallness of interval tails $F(x) - \sum_{i=1}^M f(i, x) < \varepsilon$ from
`HasSumUniformlyOn` for nonnegative $\mathbb{N}_+$-indexed terms. -/
lemma exists_tail_Icc_lt_of_hasSumUniformlyOn {β : Type*} {f : ℕ+ → β → ℝ} {F : β → ℝ}
    {s : Set β} (hf : ∀ i x, x ∈ s → 0 ≤ f i x)
    (hsum : HasSumUniformlyOn f F s) (ε : ℝ) (hε : 0 < ε) :
    ∃ M₀ : ℕ+, ∀ M : ℕ+, M₀ ≤ M → ∀ x ∈ s, F x - ∑ i ∈ Finset.Icc (1 : ℕ+) M, f i x < ε := by
  have hf_sum : ∀ x ∈ s, Summable (fun i : ℕ+ ↦ f i x) := fun x hx ↦ (hsum.hasSum hx).summable
  have hF_eq : ∀ x ∈ s, F x = ∑' i : ℕ+, f i x := fun x hx ↦ (hsum.hasSum hx).tsum_eq.symm
  rw [hasSumUniformlyOn_iff_tendstoUniformlyOn, Metric.tendstoUniformlyOn_iff] at hsum
  obtain ⟨U₀, hU₀⟩ := (hsum ε hε).exists
  refine ⟨max (U₀.sup id) 1, fun M hM x hx ↦ ?_⟩
  have hsub : U₀ ⊆ Finset.Icc (1 : ℕ+) M := fun i hi ↦ Finset.mem_Icc.2
    ⟨one_le, (Finset.le_sup (f := id) hi).trans ((le_max_left _ _).trans hM)⟩
  have hfs := hf_sum x hx
  have hdiff : F x - ∑ i ∈ Finset.Icc (1 : ℕ+) M, f i x ≤ F x - ∑ i ∈ U₀, f i x :=
    sub_le_sub_left (Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ ↦ hf i x hx) (F x)
  have h0 : 0 ≤ F x - ∑ i ∈ U₀, f i x := by
    rw [hF_eq x hx, sub_nonneg]
    exact hfs.sum_le_tsum U₀ fun i _ ↦ hf i x hx
  have hdist : dist (F x) (∑ i ∈ U₀, f i x) < ε := hU₀ x hx
  rw [Real.dist_eq, abs_of_nonneg h0] at hdist
  exact hdiff.trans_lt hdist

/-- Uniform smallness of finite-complement tails $\sum_{y \notin U} f(y, x) < \varepsilon$ from
`HasSumUniformlyOn` for nonnegative terms. -/
lemma exists_finset_tail_lt_of_hasSumUniformlyOn {S β : Type*} {f : S → β → ℝ}
    {F : β → ℝ} {s : Set β} (hf : ∀ y x, x ∈ s → 0 ≤ f y x)
    (hsum : HasSumUniformlyOn f F s) (ε : ℝ) (hε : 0 < ε) :
    ∃ U : Finset S, ∀ x ∈ s, ∑' y : {y : S // y ∉ U}, f y x < ε := by
  have hf_sum : ∀ x ∈ s, Summable (fun y : S ↦ f y x) := fun x hx ↦ (hsum.hasSum hx).summable
  have hF_eq : ∀ x ∈ s, F x = ∑' y : S, f y x := fun x hx ↦ (hsum.hasSum hx).tsum_eq.symm
  rw [hasSumUniformlyOn_iff_tendstoUniformlyOn, Metric.tendstoUniformlyOn_iff] at hsum
  obtain ⟨U, hU⟩ := (hsum ε hε).exists
  refine ⟨U, fun x hx ↦ ?_⟩
  have hdist := hU x hx
  have hnn : 0 ≤ ∑' y : {y : S // y ∉ U}, f y x := tsum_nonneg fun y ↦ hf y x hx
  rw [Real.dist_eq, hF_eq x hx, ← (hf_sum x hx).sum_add_tsum_subtype_compl U,
    add_sub_cancel_left, abs_of_nonneg hnn] at hdist
  exact hdist

/-! ### Section 1: Third-Moment Grönwall Bound -/

section ThirdMoment

variable {S : Type*}

private noncomputable def cutoffLocalMoment (lam : ℝ → ℕ+ → S → ℝ) (m : ℕ) (N : ℕ+)
    (x : S) (s : ℝ) : ℝ :=
  ∑ i ∈ Finset.Icc (1 : ℕ+) N, ((i : ℕ) : ℝ) ^ m * lam s i x

private noncomputable def cutoffGlobalMoment (lam : ℝ → ℕ+ → S → ℝ) (m : ℕ) (N : ℕ+)
    (s : ℝ) : ℝ :=
  ∑' x : S, cutoffLocalMoment lam m N x s

private lemma cutoffLocalMoment_le_localMoment {lam : ℝ → ℕ+ → S → ℝ} {m : ℕ} {N : ℕ+}
    {x : S} {s : ℝ} (hnn : ∀ i : ℕ+, 0 ≤ lam s i x) (hfin : localMomentENN lam m x s < ⊤) :
    cutoffLocalMoment lam m N x s ≤ localMoment lam m x s := by
  have hs := (localMomentENN_lt_top_iff hnn).1 hfin
  exact hs.sum_le_tsum (Finset.Icc (1 : ℕ+) N) fun i _ ↦ mul_nonneg (by positivity) (hnn i)

private lemma cutoffLocalMoment_le_pow_mul {G : S → S → ℝ} {lam : ℝ → ℕ+ → S → ℝ} {T₁ : ℝ}
    (hsol : IsSpatialCoagSol G lam T₁) (hG : ∀ x y, 0 ≤ G x y)
    (hIC1_loc : ∀ x, localMomentENN lam 1 x 0 < ⊤) {m : ℕ} (hm : 1 ≤ m) (N : ℕ+)
    (x : S) {s : ℝ} (hs : s ∈ Ico 0 T₁) :
    cutoffLocalMoment lam m N x s ≤ ((N : ℕ) : ℝ) ^ (m - 1) * localMoment lam 1 x 0 := by
  have hm1x := localMoment_one_le_init hsol hG hIC1_loc hs x
  have hm1xs : Summable fun i : ℕ+ ↦ ((i : ℕ) : ℝ) * lam s i x := by
    simpa only [pow_one] using (localMomentENN_lt_top_iff (fun i ↦ hsol.1 s hs i x)).1 hm1x.1
  calc cutoffLocalMoment lam m N x s
      = ∑ k ∈ Finset.Icc (1 : ℕ+) N, ((k : ℕ) : ℝ) ^ (m - 1) * (((k : ℕ) : ℝ) * lam s k x) :=
        Finset.sum_congr rfl fun k _ ↦ by
          rw [← mul_assoc, ← pow_succ, Nat.sub_add_cancel hm]
    _ ≤ ∑ k ∈ Finset.Icc (1 : ℕ+) N, ((N : ℕ) : ℝ) ^ (m - 1) * (((k : ℕ) : ℝ) * lam s k x) := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        rw [Finset.mem_Icc] at hk
        have hkN : ((k : ℕ) : ℝ) ≤ ((N : ℕ) : ℝ) := Nat.cast_le.2 hk.2
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hkN _)
          (mul_nonneg (by positivity) (hsol.1 s hs k x))
    _ = ((N : ℕ) : ℝ) ^ (m - 1) * ∑ k ∈ Finset.Icc (1 : ℕ+) N, ((k : ℕ) : ℝ) * lam s k x := by
        rw [← Finset.mul_sum]
    _ ≤ ((N : ℕ) : ℝ) ^ (m - 1) * localMoment lam 1 x 0 := by
        have h1 : ∑ k ∈ Finset.Icc (1 : ℕ+) N, ((k : ℕ) : ℝ) * lam s k x ≤
            localMoment lam 1 x s := by
          rw [localMoment_def]
          simpa only [pow_one] using hm1xs.sum_le_tsum (Finset.Icc (1 : ℕ+) N) fun k _ ↦
            mul_nonneg (by positivity) (hsol.1 s hs k x)
        exact mul_le_mul_of_nonneg_left (h1.trans hm1x.2) (by positivity)

private lemma summable_cutoffLocalMoment {G : S → S → ℝ} {lam : ℝ → ℕ+ → S → ℝ} {T₁ : ℝ}
    (hsol : IsSpatialCoagSol G lam T₁) (hG : ∀ x y, 0 ≤ G x y)
    (hIC1 : globalMomentENN lam 1 0 < ⊤) {m : ℕ} (hm : 1 ≤ m) (N : ℕ+)
    {s : ℝ} (hs : s ∈ Ico 0 T₁) :
    Summable fun x : S ↦ cutoffLocalMoment lam m N x s := by
  have hT₁ : 0 < T₁ := hs.1.trans_lt hs.2
  have hIC_loc : ∀ x, localMomentENN lam 1 x 0 < ⊤ :=
    fun x ↦ ENNReal.lt_top_of_tsum_ne_top hIC1.ne x
  have hIC_sum : Summable fun x : S ↦ localMoment lam 1 x 0 :=
    ((globalMomentENN_lt_top_iff (fun i x ↦ hsol.1 0 ⟨le_rfl, hT₁⟩ i x)).1 hIC1).2
  exact Summable.of_nonneg_of_le
    (fun x ↦ Finset.sum_nonneg fun k _ ↦ mul_nonneg (by positivity) (hsol.1 s hs k x))
    (fun x ↦ cutoffLocalMoment_le_pow_mul hsol hG hIC_loc hm N x hs)
    (hIC_sum.mul_left (((N : ℕ) : ℝ) ^ (m - 1)))

private lemma spatialCoagGain_le_bound {G : S → S → ℝ} {B : ℝ} {lam : ℝ → ℕ+ → S → ℝ} {T₁ : ℝ}
    (hsol : IsSpatialCoagSol G lam T₁) (hG : IsBoundedNonnegKernel G B)
    (hIC1 : globalMomentENN lam 1 0 < ⊤)
    {s : ℝ} (hs : s ∈ Ico 0 T₁) (k : ℕ+) (x : S) :
    spatialCoagGain G lam s k x ≤ B * localMoment lam 1 x 0 * globalMoment lam 1 0 := by
  have hT₁ : 0 < T₁ := hs.1.trans_lt hs.2
  have hIC_loc : ∀ y, localMomentENN lam 1 y 0 < ⊤ :=
    fun y ↦ ENNReal.lt_top_of_tsum_ne_top hIC1.ne y
  have hIC_sum : Summable fun y : S ↦ localMoment lam 1 y 0 :=
    ((globalMomentENN_lt_top_iff (fun i y ↦ hsol.1 0 ⟨le_rfl, hT₁⟩ i y)).1 hIC1).2
  have hm1_x := localMoment_one_le_init hsol hG.1 hIC_loc hs x
  have hm1_xs : Summable fun i : ℕ+ ↦ ((i : ℕ) : ℝ) * lam s i x := by
    simpa only [pow_one] using (localMomentENN_lt_top_iff (fun i ↦ hsol.1 s hs i x)).1 hm1_x.1
  have hterm_le (y : S) :
      (∑ j ∈ Finset.Ico (1 : ℕ+) k,
        (((j : ℕ) : ℝ) / ((k : ℕ) : ℝ)) * (((j : ℕ) : ℝ) * (((k - j : ℕ+) : ℕ) : ℝ)) *
          G x y * lam s j x * lam s (k - j) y) ≤
        B * localMoment lam 1 x 0 * localMoment lam 1 y 0 := by
    have hm1_y := localMoment_one_le_init hsol hG.1 hIC_loc hs y
    have hm1_ys : Summable fun i : ℕ+ ↦ ((i : ℕ) : ℝ) * lam s i y := by
      simpa only [pow_one] using (localMomentENN_lt_top_iff (fun i ↦ hsol.1 s hs i y)).1 hm1_y.1
    calc ∑ j ∈ Finset.Ico (1 : ℕ+) k,
          (((j : ℕ) : ℝ) / ((k : ℕ) : ℝ)) * (((j : ℕ) : ℝ) * (((k - j : ℕ+) : ℕ) : ℝ)) *
            G x y * lam s j x * lam s (k - j) y
        ≤ ∑ j ∈ Finset.Ico (1 : ℕ+) k,
            B * (((j : ℕ) : ℝ) * lam s j x) * localMoment lam 1 y 0 := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          rw [Finset.mem_Ico] at hj
          have hjk : ((j : ℕ) : ℝ) / ((k : ℕ) : ℝ) ≤ 1 :=
            (div_le_one (by positivity : (0 : ℝ) < ((k : ℕ) : ℝ))).2 (Nat.cast_le.2 hj.2.le)
          have hkj_le : (((k - j : ℕ+) : ℕ) : ℝ) * lam s (k - j) y ≤ localMoment lam 1 y 0 := by
            have h1 : (((k - j : ℕ+) : ℕ) : ℝ) * lam s (k - j) y ≤ localMoment lam 1 y s := by
              rw [localMoment_def]
              simpa only [pow_one] using hm1_ys.le_tsum (k - j) fun i _ ↦
                mul_nonneg (by positivity) (hsol.1 s hs i y)
            exact h1.trans hm1_y.2
          have hkj0 : 0 ≤ (((k - j : ℕ+) : ℕ) : ℝ) * lam s (k - j) y :=
            mul_nonneg (by positivity) (hsol.1 s hs (k - j) y)
          have hj0 : 0 ≤ ((j : ℕ) : ℝ) * lam s j x :=
            mul_nonneg (by positivity) (hsol.1 s hs j x)
          have hB0 : 0 ≤ B := (hG.nonneg x y).trans (hG.le x y)
          calc (((j : ℕ) : ℝ) / ((k : ℕ) : ℝ)) * (((j : ℕ) : ℝ) * (((k - j : ℕ+) : ℕ) : ℝ)) *
                G x y * lam s j x * lam s (k - j) y
              = (((j : ℕ) : ℝ) / ((k : ℕ) : ℝ)) * G x y *
                  (((j : ℕ) : ℝ) * lam s j x) * ((((k - j : ℕ+) : ℕ) : ℝ) * lam s (k - j) y) := by
                ring
            _ ≤ (1 * B) * (((j : ℕ) : ℝ) * lam s j x) * localMoment lam 1 y 0 :=
                mul_le_mul
                  (mul_le_mul (mul_le_mul hjk (hG.le x y) (hG.nonneg x y) zero_le_one) le_rfl
                    hj0 (mul_nonneg zero_le_one hB0))
                  hkj_le hkj0 (mul_nonneg (mul_nonneg zero_le_one hB0) hj0)
            _ = B * (((j : ℕ) : ℝ) * lam s j x) * localMoment lam 1 y 0 := by ring
      _ = B * (∑ j ∈ Finset.Ico (1 : ℕ+) k, ((j : ℕ) : ℝ) * lam s j x) *
            localMoment lam 1 y 0 := by
          rw [← Finset.sum_mul, ← Finset.mul_sum]
      _ ≤ B * localMoment lam 1 x 0 * localMoment lam 1 y 0 := by
          have hsum_j : ∑ j ∈ Finset.Ico (1 : ℕ+) k, ((j : ℕ) : ℝ) * lam s j x ≤
              localMoment lam 1 x 0 := by
            have h1 : ∑ j ∈ Finset.Ico (1 : ℕ+) k, ((j : ℕ) : ℝ) * lam s j x ≤
                localMoment lam 1 x s := by
              rw [localMoment_def]
              simpa only [pow_one] using hm1_xs.sum_le_tsum (Finset.Ico (1 : ℕ+) k) fun j _ ↦
                mul_nonneg (by positivity) (hsol.1 s hs j x)
            exact h1.trans hm1_x.2
          have hB0 : 0 ≤ B := (hG.nonneg x y).trans (hG.le x y)
          have hm1_y0 : 0 ≤ localMoment lam 1 y 0 :=
            localMoment_nonneg fun i ↦ hsol.1 0 ⟨le_rfl, hT₁⟩ i y
          gcongr
  rw [spatialCoagGain_def]
  have htsum_le := (hsol.2.1 s hs k x).tsum_le_tsum hterm_le
    ((hIC_sum.mul_left (B * localMoment lam 1 x 0)).congr fun y ↦ by ring)
  rw [(hIC_sum.tsum_mul_left (B * localMoment lam 1 x 0))] at htsum_le
  simpa [globalMoment_def] using htsum_le

private lemma spatialCoagLoss_le_bound {G : S → S → ℝ} {B : ℝ} {lam : ℝ → ℕ+ → S → ℝ} {T₁ : ℝ}
    (hsol : IsSpatialCoagSol G lam T₁) (hG : IsBoundedNonnegKernel G B)
    (hIC1 : globalMomentENN lam 1 0 < ⊤)
    {s : ℝ} (hs : s ∈ Ico 0 T₁) (k : ℕ+) (x : S) :
    spatialCoagLoss G lam s k x ≤ B * localMoment lam 1 x 0 * globalMoment lam 1 0 := by
  have hT₁ : 0 < T₁ := hs.1.trans_lt hs.2
  have hIC_loc : ∀ y, localMomentENN lam 1 y 0 < ⊤ :=
    fun y ↦ ENNReal.lt_top_of_tsum_ne_top hIC1.ne y
  have hIC_sum : Summable fun y : S ↦ localMoment lam 1 y 0 :=
    ((globalMomentENN_lt_top_iff (fun i y ↦ hsol.1 0 ⟨le_rfl, hT₁⟩ i y)).1 hIC1).2
  have hm1_x := localMoment_one_le_init hsol hG.1 hIC_loc hs x
  have hm1_xs : Summable fun i : ℕ+ ↦ ((i : ℕ) : ℝ) * lam s i x := by
    simpa only [pow_one] using (localMomentENN_lt_top_iff (fun i ↦ hsol.1 s hs i x)).1 hm1_x.1
  have hk_le : ((k : ℕ) : ℝ) * lam s k x ≤ localMoment lam 1 x 0 := by
    have h1 : ((k : ℕ) : ℝ) * lam s k x ≤ localMoment lam 1 x s := by
      rw [localMoment_def]
      simpa only [pow_one] using hm1_xs.le_tsum k fun i _ ↦
        mul_nonneg (by positivity) (hsol.1 s hs i x)
    exact h1.trans hm1_x.2
  have hloss_y (y : S) :
      (∑' j : ℕ+, ((j : ℕ) : ℝ) * G x y * lam s j y) ≤ B * localMoment lam 1 y 0 := by
    have hm1_y := localMoment_one_le_init hsol hG.1 hIC_loc hs y
    have hm1_ys : Summable fun j : ℕ+ ↦ ((j : ℕ) : ℝ) * lam s j y := by
      simpa only [pow_one] using (localMomentENN_lt_top_iff (fun i ↦ hsol.1 s hs i y)).1 hm1_y.1
    have hrew : (∑' j : ℕ+, ((j : ℕ) : ℝ) * G x y * lam s j y) = G x y * localMoment lam 1 y s := by
      rw [localMoment_def]
      simp_rw [pow_one, ← hm1_ys.tsum_mul_left (G x y)]
      exact tsum_congr fun j ↦ by ring
    rw [hrew]
    have hm1_y0 : 0 ≤ localMoment lam 1 y s := localMoment_nonneg fun i ↦ hsol.1 s hs i y
    exact mul_le_mul (hG.le x y) hm1_y.2 hm1_y0 ((hG.nonneg x y).trans (hG.le x y))
  have hsum_y : (∑' y : S, ∑' j : ℕ+, ((j : ℕ) : ℝ) * G x y * lam s j y) ≤
      B * globalMoment lam 1 0 := by
    have h := (hsol.2.2.2.1 s hs x).tsum_le_tsum hloss_y (hIC_sum.mul_left B)
    rwa [hIC_sum.tsum_mul_left B, ← globalMoment_def] at h
  have hnonneg_loss : 0 ≤ ∑' y : S, ∑' j : ℕ+, ((j : ℕ) : ℝ) * G x y * lam s j y :=
    tsum_nonneg fun y ↦ tsum_nonneg fun j ↦
      mul_nonneg (mul_nonneg (by positivity) (hG.nonneg x y)) (hsol.1 s hs j y)
  rw [spatialCoagLoss_def]
  calc ((k : ℕ) : ℝ) * lam s k x * ∑' y : S, ∑' j : ℕ+, ((j : ℕ) : ℝ) * G x y * lam s j y
      ≤ localMoment lam 1 x 0 * (B * globalMoment lam 1 0) :=
        mul_le_mul hk_le hsum_y hnonneg_loss (localMoment_nonneg fun i ↦ hsol.1 0 ⟨le_rfl, hT₁⟩ i x)
    _ = B * localMoment lam 1 x 0 * globalMoment lam 1 0 := by ring

private lemma norm_sum_cutoffRHS_le [Nonempty S] {G : S → S → ℝ} {B : ℝ}
    {lam : ℝ → ℕ+ → S → ℝ} {T₁ : ℝ}
    (hsol : IsSpatialCoagSol G lam T₁) (hG : IsBoundedNonnegKernel G B)
    (hIC1 : globalMomentENN lam 1 0 < ⊤) (N : ℕ+) {s : ℝ} (hs : s ∈ Ico 0 T₁) (x : S) :
    ‖∑ k ∈ Finset.Icc (1 : ℕ+) N, ((k : ℕ) : ℝ) ^ 3 * spatialCoagRHS G lam s k x‖ ≤
      ((N : ℕ) : ℝ) ^ 4 * (2 * B * globalMoment lam 1 0) * localMoment lam 1 x 0 := by
  have hT₁ : 0 < T₁ := hs.1.trans_lt hs.2
  have hB0 : 0 ≤ B := hG.nonneg_bound
  have hm1_nn : 0 ≤ localMoment lam 1 x 0 := localMoment_nonneg fun i ↦ hsol.1 0 ⟨le_rfl, hT₁⟩ i x
  have hM1_nn : 0 ≤ globalMoment lam 1 0 := globalMoment_nonneg fun i y ↦ hsol.1 0 ⟨le_rfl, hT₁⟩ i y
  have hcard : (Finset.Icc (1 : ℕ+) N).card ≤ (N : ℕ) := by
    have h := sum_pnat_Icc_eq_sum_range (fun _ : ℕ+ ↦ (1 : ℕ)) N
    simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_range] at h
    omega
  calc ‖∑ k ∈ Finset.Icc (1 : ℕ+) N, ((k : ℕ) : ℝ) ^ 3 * spatialCoagRHS G lam s k x‖
      ≤ ∑ k ∈ Finset.Icc (1 : ℕ+) N, ‖((k : ℕ) : ℝ) ^ 3 * spatialCoagRHS G lam s k x‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _k ∈ Finset.Icc (1 : ℕ+) N,
          ((N : ℕ) : ℝ) ^ 3 * (2 * B * globalMoment lam 1 0) * localMoment lam 1 x 0 := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        rw [Finset.mem_Icc] at hk
        have hkN : ((k : ℕ) : ℝ) ≤ ((N : ℕ) : ℝ) := Nat.cast_le.2 hk.2
        have h1 := spatialCoagGain_le_bound hsol hG hIC1 hs k x
        have h2 := spatialCoagLoss_le_bound hsol hG hIC1 hs k x
        have hgain_nn : 0 ≤ spatialCoagGain G lam s k x := by
          rw [spatialCoagGain_def]
          exact tsum_nonneg fun y ↦ Finset.sum_nonneg fun j _ ↦
            mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (hG.nonneg x y)) (hsol.1 s hs j x))
              (hsol.1 s hs (k - j) y)
        have hloss_nn : 0 ≤ spatialCoagLoss G lam s k x := by
          rw [spatialCoagLoss_def]
          exact mul_nonneg (mul_nonneg (by positivity) (hsol.1 s hs k x))
            (tsum_nonneg fun y ↦ tsum_nonneg fun j ↦
              mul_nonneg (mul_nonneg (by positivity) (hG.nonneg x y)) (hsol.1 s hs j y))
        have hrhs : ‖spatialCoagRHS G lam s k x‖ ≤
            2 * B * globalMoment lam 1 0 * localMoment lam 1 x 0 := by
          rw [spatialCoagRHS_def, Real.norm_eq_abs, abs_le]
          constructor <;> linarith
        rw [norm_mul, Real.norm_of_nonneg (by positivity)]
        calc ((k : ℕ) : ℝ) ^ 3 * ‖spatialCoagRHS G lam s k x‖
            ≤ ((N : ℕ) : ℝ) ^ 3 * (2 * B * globalMoment lam 1 0 * localMoment lam 1 x 0) :=
              mul_le_mul (pow_le_pow_left₀ (by positivity) hkN 3) hrhs (norm_nonneg _)
                (by positivity)
          _ = ((N : ℕ) : ℝ) ^ 3 * (2 * B * globalMoment lam 1 0) * localMoment lam 1 x 0 := by
              ring
    _ = (Finset.Icc (1 : ℕ+) N).card •
          (((N : ℕ) : ℝ) ^ 3 * (2 * B * globalMoment lam 1 0) * localMoment lam 1 x 0) :=
        Finset.sum_const _
    _ ≤ ((N : ℕ) : ℝ) ^ 4 * (2 * B * globalMoment lam 1 0) * localMoment lam 1 x 0 := by
        rw [nsmul_eq_mul]
        have hcard' : ((Finset.Icc (1 : ℕ+) N).card : ℝ) ≤ ((N : ℕ) : ℝ) := Nat.cast_le.2 hcard
        have hnn : 0 ≤ ((N : ℕ) : ℝ) ^ 3 * (2 * B * globalMoment lam 1 0) *
            localMoment lam 1 x 0 := by positivity
        calc ((Finset.Icc (1 : ℕ+) N).card : ℝ) *
              (((N : ℕ) : ℝ) ^ 3 * (2 * B * globalMoment lam 1 0) * localMoment lam 1 x 0)
            ≤ ((N : ℕ) : ℝ) *
                (((N : ℕ) : ℝ) ^ 3 * (2 * B * globalMoment lam 1 0) * localMoment lam 1 x 0) :=
              mul_le_mul_of_nonneg_right hcard' hnn
          _ = ((N : ℕ) : ℝ) ^ 4 * (2 * B * globalMoment lam 1 0) * localMoment lam 1 x 0 := by ring

private lemma hasDerivWithinAt_cutoffGlobalMoment_three {G : S → S → ℝ} {B : ℝ}
    {lam : ℝ → ℕ+ → S → ℝ} {T₁ : ℝ}
    (hsol : IsSpatialCoagSol G lam T₁) (hG : IsBoundedNonnegKernel G B)
    (hIC1 : globalMomentENN lam 1 0 < ⊤) (N : ℕ+) {t₀ : ℝ} (ht₀ : t₀ ∈ Ico 0 T₁) :
    HasDerivWithinAt (cutoffGlobalMoment lam 3 N)
      (∑' x : S, ∑ k ∈ Finset.Icc (1 : ℕ+) N, ((k : ℕ) : ℝ) ^ 3 * spatialCoagRHS G lam t₀ k x)
      (Ico 0 T₁) t₀ := by
  have hT₁ : 0 < T₁ := ht₀.1.trans_lt ht₀.2
  have hIC_sum : Summable fun x : S ↦ localMoment lam 1 x 0 :=
    ((globalMomentENN_lt_top_iff (fun i x ↦ hsol.1 0 ⟨le_rfl, hT₁⟩ i x)).1 hIC1).2
  have hunif (T : ℝ) (hT : T ∈ Ico 0 T₁) :
      HasSumUniformlyOn
        (fun x s ↦ ∑ k ∈ Finset.Icc (1 : ℕ+) N, ((k : ℕ) : ℝ) ^ 3 * spatialCoagRHS G lam s k x)
        (fun s ↦ ∑' x : S,
          ∑ k ∈ Finset.Icc (1 : ℕ+) N, ((k : ℕ) : ℝ) ^ 3 * spatialCoagRHS G lam s k x)
        (Icc 0 T) := by
    by_cases hS : IsEmpty S
    · rw [hasSumUniformlyOn_iff_tendstoUniformlyOn, Metric.tendstoUniformlyOn_iff]
      intro ε hε
      refine Eventually.of_forall fun F s _ ↦ ?_
      have hF0 : F = ∅ := Finset.eq_empty_of_isEmpty F
      simp [hF0, hε]
    · rw [not_isEmpty_iff] at hS
      let C : ℝ := ((N : ℕ) : ℝ) ^ 4 * (2 * B * globalMoment lam 1 0)
      refine HasSumUniformlyOn.of_norm_le_summable (u := fun x ↦ C * localMoment lam 1 x 0)
        (hIC_sum.mul_left C) fun x s hs ↦
        norm_sum_cutoffRHS_le hsol hG hIC1 N ⟨hs.1, hs.2.trans_lt hT.2⟩ x
  refine hasDerivWithinAt_Ico_of_hasSumUniformlyOn ht₀ hunif (fun x s hs ↦ ?_) fun s hs ↦
    (summable_cutoffLocalMoment hsol hG.1 hIC1 (by omega) N hs).hasSum
  exact HasDerivWithinAt.fun_sum fun k _ ↦ (hsol.2.2.2.2 s hs k x).const_mul _

private lemma deriv_cutoffGlobalMoment_three_le [Nonempty S] {G : S → S → ℝ} {B : ℝ}
    {lam : ℝ → ℕ+ → S → ℝ} {T₁ : ℝ}
    (hsol : IsSpatialCoagSol G lam T₁) (hG : IsBoundedNonnegKernel G B)
    (hIC1 : globalMomentENN lam 1 0 < ⊤)
    (hM2_fin : ∀ t ∈ Ico 0 T₁, globalMomentENN lam 2 t < ⊤)
    (N : ℕ+) {s : ℝ} (hs : s ∈ Ico 0 T₁) :
    (∑' x : S, ∑ k ∈ Finset.Icc (1 : ℕ+) N, ((k : ℕ) : ℝ) ^ 3 * spatialCoagRHS G lam s k x) ≤
      3 * B * globalMoment lam 2 s * cutoffGlobalMoment lam 3 N s := by
  have hT₁ : 0 < T₁ := hs.1.trans_lt hs.2
  have hB0 : 0 ≤ B := hG.nonneg_bound
  have hIC_sum : Summable fun x : S ↦ localMoment lam 1 x 0 :=
    ((globalMomentENN_lt_top_iff (fun i x ↦ hsol.1 0 ⟨le_rfl, hT₁⟩ i x)).1 hIC1).2
  have hM2_loc : ∀ x, localMomentENN lam 2 x s < ⊤ :=
    fun x ↦ ENNReal.lt_top_of_tsum_ne_top (hM2_fin s hs).ne x
  have hcut_sum (m : ℕ) (hm : 1 ≤ m) :
      Summable fun x : S ↦ cutoffLocalMoment lam m N x s :=
    summable_cutoffLocalMoment hsol hG.1 hIC1 hm N hs
  have hM2_N_le : cutoffGlobalMoment lam 2 N s ≤ globalMoment lam 2 s := by
    have hM2_sum := ((globalMomentENN_lt_top_iff (fun i x ↦ hsol.1 s hs i x)).1
      (hM2_fin s hs)).2
    exact (hcut_sum 2 (by omega)).tsum_le_tsum
      (fun x ↦ cutoffLocalMoment_le_localMoment (fun k ↦ hsol.1 s hs k x) (hM2_loc x)) hM2_sum
  have hx_le (x : S) :
      (∑ k ∈ Finset.Icc (1 : ℕ+) N, ((k : ℕ) : ℝ) ^ 3 * spatialCoagRHS G lam s k x) ≤
        B * (2 * cutoffLocalMoment lam 3 N x s * cutoffGlobalMoment lam 2 N s +
          cutoffLocalMoment lam 2 N x s * cutoffGlobalMoment lam 3 N s) := by
    simp only [spatialCoagRHS_def, mul_sub, Finset.sum_sub_distrib]
    rw [sum_Icc_pow_mul_spatialCoagGain hsol hs (by decide) N x,
      sum_Icc_pow_mul_spatialCoagLoss hsol hs 3 N x]
    have hgain_y : Summable fun y : S ↦ ∑ j ∈ Finset.Icc (1 : ℕ+) N,
        ∑ z ∈ (Finset.Icc (1 : ℕ+) N).filter (fun z : ℕ+ ↦ j + z ≤ N),
          (((j + z : ℕ+) : ℕ) : ℝ) ^ 2 * ((j : ℕ) : ℝ) ^ 2 * ((z : ℕ) : ℝ) *
            G x y * lam s j x * lam s z y := by
      have hterm (k : ℕ+) (y : S) :
          ((k : ℕ) : ℝ) ^ 3 * ∑ j ∈ Finset.Ico (1 : ℕ+) k,
            (((j : ℕ) : ℝ) / ((k : ℕ) : ℝ)) * (((j : ℕ) : ℝ) * (((k - j : ℕ+) : ℕ) : ℝ)) *
              G x y * lam s j x * lam s (k - j) y =
            ∑ j ∈ Finset.Ico (1 : ℕ+) k,
              ((k : ℕ) : ℝ) ^ 2 * ((j : ℕ) : ℝ) ^ 2 * (((k - j : ℕ+) : ℕ) : ℝ) *
                G x y * lam s j x * lam s (k - j) y := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hk0 : ((k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 k.ne_zero
        field_simp
      refine (hasSum_sum fun k (_ : k ∈ Finset.Icc (1 : ℕ+) N) ↦
          ((hsol.2.1 s hs k x).mul_left (((k : ℕ) : ℝ) ^ 3)).hasSum).summable.congr fun y ↦ ?_
      simp_rw [hterm _ y]
      have hrew := sum_Icc_sum_Ico_eq_sum_filter N
        (fun j z ↦ (((j + z : ℕ+) : ℕ) : ℝ) ^ 2 * ((j : ℕ) : ℝ) ^ 2 * ((z : ℕ) : ℝ) *
          G x y * lam s j x * lam s z y)
      refine Eq.trans ?_ hrew
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_Ico] at hj
      simp_rw [PNat.add_sub_of_lt hj.2]
    have hloss_y : Summable fun y : S ↦ ∑ j ∈ Finset.Icc (1 : ℕ+) N,
        ∑' z : ℕ+, ((j : ℕ) : ℝ) ^ 4 * ((z : ℕ) : ℝ) * G x y * lam s j x * lam s z y := by
      refine (hasSum_sum fun j (_ : j ∈ Finset.Icc (1 : ℕ+) N) ↦
          ((hsol.2.2.2.1 s hs x).mul_left (((j : ℕ) : ℝ) ^ 4 * lam s j x)).hasSum).summable.congr
        fun y ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← (hsol.2.2.1 s hs x y).tsum_mul_left (((j : ℕ) : ℝ) ^ 4 * lam s j x)]
      exact tsum_congr fun z ↦ by ring
    have hloss_ge (y : S) :
        (∑ j ∈ Finset.Icc (1 : ℕ+) N,
          ∑ z ∈ (Finset.Icc (1 : ℕ+) N).filter (fun z : ℕ+ ↦ j + z ≤ N),
            ((j : ℕ) : ℝ) ^ 4 * ((z : ℕ) : ℝ) * G x y * lam s j x * lam s z y) ≤
          ∑ j ∈ Finset.Icc (1 : ℕ+) N,
            ∑' z : ℕ+, ((j : ℕ) : ℝ) ^ 4 * ((z : ℕ) : ℝ) * G x y * lam s j x * lam s z y := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hzs : Summable fun z : ℕ+ ↦
          ((j : ℕ) : ℝ) ^ 4 * ((z : ℕ) : ℝ) * G x y * lam s j x * lam s z y :=
        ((hsol.2.2.1 s hs x y).mul_left (((j : ℕ) : ℝ) ^ 4 * lam s j x)).congr fun z ↦ by ring
      exact hzs.sum_le_tsum _ fun z _ ↦
        mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (by positivity))
          (hG.nonneg x y)) (hsol.1 s hs j x)) (hsol.1 s hs z y)
    have hdiff_le (y : S) :
        ((∑ j ∈ Finset.Icc (1 : ℕ+) N,
          ∑ z ∈ (Finset.Icc (1 : ℕ+) N).filter (fun z : ℕ+ ↦ j + z ≤ N),
            (((j + z : ℕ+) : ℕ) : ℝ) ^ 2 * ((j : ℕ) : ℝ) ^ 2 * ((z : ℕ) : ℝ) *
              G x y * lam s j x * lam s z y) -
          ∑ j ∈ Finset.Icc (1 : ℕ+) N,
            ∑' z : ℕ+, ((j : ℕ) : ℝ) ^ 4 * ((z : ℕ) : ℝ) * G x y * lam s j x * lam s z y) ≤
          B * (2 * cutoffLocalMoment lam 3 N x s * cutoffLocalMoment lam 2 N y s +
            cutoffLocalMoment lam 2 N x s * cutoffLocalMoment lam 3 N y s) := by
      have hsub1 :
          ((∑ j ∈ Finset.Icc (1 : ℕ+) N,
            ∑ z ∈ (Finset.Icc (1 : ℕ+) N).filter (fun z : ℕ+ ↦ j + z ≤ N),
              (((j + z : ℕ+) : ℕ) : ℝ) ^ 2 * ((j : ℕ) : ℝ) ^ 2 * ((z : ℕ) : ℝ) *
                G x y * lam s j x * lam s z y) -
            ∑ j ∈ Finset.Icc (1 : ℕ+) N,
              ∑' z : ℕ+, ((j : ℕ) : ℝ) ^ 4 * ((z : ℕ) : ℝ) * G x y * lam s j x * lam s z y) ≤
            ∑ j ∈ Finset.Icc (1 : ℕ+) N,
              ∑ z ∈ (Finset.Icc (1 : ℕ+) N).filter (fun z : ℕ+ ↦ j + z ≤ N),
                (2 * ((j : ℕ) : ℝ) ^ 3 * ((z : ℕ) : ℝ) ^ 2 +
                  ((j : ℕ) : ℝ) ^ 2 * ((z : ℕ) : ℝ) ^ 3) *
                  G x y * lam s j x * lam s z y := by
        refine (sub_le_sub_left (hloss_ge y) _).trans_eq ?_
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        have hjz : (((j + z : ℕ+) : ℕ) : ℝ) = ((j : ℕ) : ℝ) + ((z : ℕ) : ℝ) := by norm_cast
        simp only [hjz]
        ring
      refine hsub1.trans ?_
      have hdrop :
          (∑ j ∈ Finset.Icc (1 : ℕ+) N,
            ∑ z ∈ (Finset.Icc (1 : ℕ+) N).filter (fun z : ℕ+ ↦ j + z ≤ N),
              (2 * ((j : ℕ) : ℝ) ^ 3 * ((z : ℕ) : ℝ) ^ 2 +
                ((j : ℕ) : ℝ) ^ 2 * ((z : ℕ) : ℝ) ^ 3) *
                G x y * lam s j x * lam s z y) ≤
            ∑ j ∈ Finset.Icc (1 : ℕ+) N, ∑ z ∈ Finset.Icc (1 : ℕ+) N,
              (2 * ((j : ℕ) : ℝ) ^ 3 * ((z : ℕ) : ℝ) ^ 2 +
                ((j : ℕ) : ℝ) ^ 2 * ((z : ℕ) : ℝ) ^ 3) *
                G x y * lam s j x * lam s z y :=
        Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.filter_subset _ _) fun z _ _ ↦
          mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (hG.nonneg x y))
            (hsol.1 s hs j x)) (hsol.1 s hs z y)
      refine hdrop.trans ?_
      have hG_le :
          (∑ j ∈ Finset.Icc (1 : ℕ+) N, ∑ z ∈ Finset.Icc (1 : ℕ+) N,
            (2 * ((j : ℕ) : ℝ) ^ 3 * ((z : ℕ) : ℝ) ^ 2 +
              ((j : ℕ) : ℝ) ^ 2 * ((z : ℕ) : ℝ) ^ 3) *
              G x y * lam s j x * lam s z y) ≤
            ∑ j ∈ Finset.Icc (1 : ℕ+) N, ∑ z ∈ Finset.Icc (1 : ℕ+) N,
              B * (2 * (((j : ℕ) : ℝ) ^ 3 * lam s j x) * (((z : ℕ) : ℝ) ^ 2 * lam s z y) +
                (((j : ℕ) : ℝ) ^ 2 * lam s j x) * (((z : ℕ) : ℝ) ^ 3 * lam s z y)) := by
        refine Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun z _ ↦ ?_
        have hrew : (2 * ((j : ℕ) : ℝ) ^ 3 * ((z : ℕ) : ℝ) ^ 2 +
              ((j : ℕ) : ℝ) ^ 2 * ((z : ℕ) : ℝ) ^ 3) * G x y * lam s j x * lam s z y =
            G x y * (2 * (((j : ℕ) : ℝ) ^ 3 * lam s j x) * (((z : ℕ) : ℝ) ^ 2 * lam s z y) +
              (((j : ℕ) : ℝ) ^ 2 * lam s j x) * (((z : ℕ) : ℝ) ^ 3 * lam s z y)) := by ring
        rw [hrew]
        refine mul_le_mul_of_nonneg_right (hG.le x y) ?_
        have h1 : 0 ≤ ((j : ℕ) : ℝ) ^ 3 * lam s j x := mul_nonneg (by positivity) (hsol.1 s hs j x)
        have h2 : 0 ≤ ((z : ℕ) : ℝ) ^ 2 * lam s z y := mul_nonneg (by positivity) (hsol.1 s hs z y)
        have h3 : 0 ≤ ((j : ℕ) : ℝ) ^ 2 * lam s j x := mul_nonneg (by positivity) (hsol.1 s hs j x)
        have h4 : 0 ≤ ((z : ℕ) : ℝ) ^ 3 * lam s z y := mul_nonneg (by positivity) (hsol.1 s hs z y)
        positivity
      refine hG_le.trans_eq ?_
      dsimp only [cutoffLocalMoment]
      simp only [Finset.mul_sum, Finset.sum_mul]
      simp_rw [← Finset.mul_sum]
      congr 1
      simp only [Finset.sum_add_distrib]
      congr 1 <;> rw [Finset.sum_comm]
    rw [← hgain_y.tsum_sub hloss_y]
    have hsum_inner : Summable fun y : S ↦
        2 * cutoffLocalMoment lam 3 N x s * cutoffLocalMoment lam 2 N y s +
          cutoffLocalMoment lam 2 N x s * cutoffLocalMoment lam 3 N y s :=
      ((hcut_sum 2 (by omega)).mul_left _).add ((hcut_sum 3 (by omega)).mul_left _)
    have hsum_rhs : Summable fun y : S ↦
        B * (2 * cutoffLocalMoment lam 3 N x s * cutoffLocalMoment lam 2 N y s +
          cutoffLocalMoment lam 2 N x s * cutoffLocalMoment lam 3 N y s) :=
      hsum_inner.mul_left B
    refine ((hgain_y.sub hloss_y).tsum_le_tsum hdiff_le hsum_rhs).trans_eq ?_
    rw [hsum_inner.tsum_mul_left B,
      ((hcut_sum 2 (by omega)).mul_left _).tsum_add ((hcut_sum 3 (by omega)).mul_left _),
      (hcut_sum 2 (by omega)).tsum_mul_left, (hcut_sum 3 (by omega)).tsum_mul_left]
    rfl
  have hsum_lhs : Summable fun x : S ↦
      ∑ k ∈ Finset.Icc (1 : ℕ+) N, ((k : ℕ) : ℝ) ^ 3 * spatialCoagRHS G lam s k x :=
    Summable.of_norm_bounded (hIC_sum.mul_left (((N : ℕ) : ℝ) ^ 4 * (2 * B * globalMoment lam 1 0)))
      fun x ↦ norm_sum_cutoffRHS_le hsol hG hIC1 N hs x
  have hsum_inner_x : Summable fun x : S ↦
      2 * cutoffLocalMoment lam 3 N x s * cutoffGlobalMoment lam 2 N s +
        cutoffLocalMoment lam 2 N x s * cutoffGlobalMoment lam 3 N s :=
    (((hcut_sum 3 (by omega)).mul_left 2).mul_right _ |>.congr (fun x ↦ by ring)).add
      ((hcut_sum 2 (by omega)).mul_right _)
  have hsum_rhs : Summable fun x : S ↦
      B * (2 * cutoffLocalMoment lam 3 N x s * cutoffGlobalMoment lam 2 N s +
        cutoffLocalMoment lam 2 N x s * cutoffGlobalMoment lam 3 N s) :=
    hsum_inner_x.mul_left B
  calc (∑' x : S, ∑ k ∈ Finset.Icc (1 : ℕ+) N, ((k : ℕ) : ℝ) ^ 3 * spatialCoagRHS G lam s k x)
      ≤ ∑' x : S, B * (2 * cutoffLocalMoment lam 3 N x s * cutoffGlobalMoment lam 2 N s +
          cutoffLocalMoment lam 2 N x s * cutoffGlobalMoment lam 3 N s) :=
        hsum_lhs.tsum_le_tsum hx_le hsum_rhs
    _ = 3 * B * cutoffGlobalMoment lam 2 N s * cutoffGlobalMoment lam 3 N s := by
        rw [hsum_inner_x.tsum_mul_left B]
        have ha : Summable fun x : S ↦ 2 * cutoffLocalMoment lam 3 N x s *
            cutoffGlobalMoment lam 2 N s :=
          ((hcut_sum 3 (by omega)).mul_left 2).mul_right _ |>.congr (fun x ↦ by ring)
        have hb : Summable fun x : S ↦ cutoffLocalMoment lam 2 N x s *
            cutoffGlobalMoment lam 3 N s := (hcut_sum 2 (by omega)).mul_right _
        rw [ha.tsum_add hb]
        have ha' : (∑' x : S, 2 * cutoffLocalMoment lam 3 N x s * cutoffGlobalMoment lam 2 N s) =
            2 * cutoffGlobalMoment lam 3 N s * cutoffGlobalMoment lam 2 N s := by
          simp_rw [mul_assoc]
          rw [((hcut_sum 3 (by omega)).mul_right _).tsum_mul_left 2,
            (hcut_sum 3 (by omega)).tsum_mul_right]
          rfl
        have hb' : (∑' x : S, cutoffLocalMoment lam 2 N x s * cutoffGlobalMoment lam 3 N s) =
            cutoffGlobalMoment lam 2 N s * cutoffGlobalMoment lam 3 N s :=
          (hcut_sum 2 (by omega)).tsum_mul_right _
        rw [ha', hb']
        ring
    _ ≤ 3 * B * globalMoment lam 2 s * cutoffGlobalMoment lam 3 N s := by
        have hM3_nn : 0 ≤ cutoffGlobalMoment lam 3 N s :=
          tsum_nonneg fun x ↦ Finset.sum_nonneg fun k _ ↦
            mul_nonneg (by positivity) (hsol.1 s hs k x)
        gcongr

/-- **Third-moment Grönwall bound** (`ENNReal` and real forms): under condition (A1), finite
initial third moment $M_3(0) < \infty$, and local boundedness of $M_2$ on $[0, T_1)$, the global
third moment remains finite on $[0, T_1)$ and satisfies
$M_3(t) \le M_3(0) \exp\left(3 B \int_0^t M_2(s)\,ds\right)$. -/
theorem globalMomentENN_three_le {G : S → S → ℝ} {B : ℝ} {lam : ℝ → ℕ+ → S → ℝ} {T₁ : ℝ}
    (hsol : IsSpatialCoagSol G lam T₁) (hG : IsBoundedNonnegKernel G B)
    (hIC1 : globalMomentENN lam 1 0 < ⊤) (hIC3 : globalMomentENN lam 3 0 < ⊤)
    (hM2_fin : ∀ t ∈ Ico 0 T₁, globalMomentENN lam 2 t < ⊤)
    (hM2_bdd : ∀ T ∈ Ico 0 T₁, BddAbove (globalMoment lam 2 '' Icc 0 T))
    {t : ℝ} (ht : t ∈ Ico 0 T₁) :
    globalMomentENN lam 3 t < ⊤ ∧
      globalMoment lam 3 t ≤
        globalMoment lam 3 0 * Real.exp (3 * B * ∫ s in 0..t, globalMoment lam 2 s) := by
  by_cases hS : IsEmpty S
  · simp [globalMomentENN_def, globalMoment_def]
  · rw [not_isEmpty_iff] at hS
    have hT₁ : 0 < T₁ := ht.1.trans_lt ht.2
    have hB0 : 0 ≤ B := hG.nonneg_bound
    have hIC_loc : ∀ x, localMomentENN lam 1 x 0 < ⊤ :=
      fun x ↦ ENNReal.lt_top_of_tsum_ne_top hIC1.ne x
    have hIC3_loc : ∀ x, localMomentENN lam 3 x 0 < ⊤ :=
      fun x ↦ ENNReal.lt_top_of_tsum_ne_top hIC3.ne x
    have hM2_int : IntegrableOn (fun s ↦ 3 * B * globalMoment lam 2 s) (Icc 0 t) := by
      have hM2_meas : AEStronglyMeasurable (globalMoment lam 2) (volume.restrict (Icc 0 t)) := by
        have hcontN (N : ℕ+) : ContinuousOn (cutoffGlobalMoment lam 2 N) (Icc 0 t) := by
          have hIC_sum : Summable fun x : S ↦ localMoment lam 1 x 0 :=
            ((globalMomentENN_lt_top_iff (fun i x ↦ hsol.1 0 ⟨le_rfl, hT₁⟩ i x)).1 hIC1).2
          refine continuousOn_tsum (fun x ↦ continuousOn_finsetSum _ fun k _ ↦ ?_)
            (hIC_sum.mul_left ((N : ℕ) : ℝ)) fun x s hs ↦ ?_
          · exact continuousOn_const.mul (fun s hs ↦
              (hsol.2.2.2.2 s ⟨hs.1, hs.2.trans_lt ht.2⟩ k x).continuousWithinAt.mono
                (Icc_subset_Ico_right ht.2))
          · have hs' : s ∈ Ico 0 T₁ := ⟨hs.1, hs.2.trans_lt ht.2⟩
            have hnn : 0 ≤ cutoffLocalMoment lam 2 N x s :=
              Finset.sum_nonneg fun k _ ↦ mul_nonneg (by positivity) (hsol.1 s hs' k x)
            rw [Real.norm_of_nonneg hnn]
            simpa using cutoffLocalMoment_le_pow_mul hsol hG.1 hIC_loc (m := 2) (by decide) N x hs'
        have hlim : ∀ s ∈ Icc 0 t, Tendsto (fun N : ℕ+ ↦ cutoffGlobalMoment lam 2 N s) atTop
            (𝓝 (globalMoment lam 2 s)) := by
          intro s hs
          have hs' : s ∈ Ico 0 T₁ := ⟨hs.1, hs.2.trans_lt ht.2⟩
          have hM2_s := ((globalMomentENN_lt_top_iff (fun i x ↦ hsol.1 s hs' i x)).1
            (hM2_fin s hs')).2
          have hloc_s (x : S) : localMomentENN lam 2 x s < ⊤ :=
            ENNReal.lt_top_of_tsum_ne_top (hM2_fin s hs').ne x
          rw [globalMoment_def]
          refine tendsto_tsum_of_dominated_convergence hM2_s (fun x ↦ ?_) ?_
          · have hsx := (localMomentENN_lt_top_iff (fun i ↦ hsol.1 s hs' i x)).1 (hloc_s x)
            simpa [cutoffLocalMoment, localMoment_def] using tendsto_sum_Icc_pnat_tsum hsx
          · filter_upwards with N x
            have hnn : 0 ≤ cutoffLocalMoment lam 2 N x s :=
              Finset.sum_nonneg fun k _ ↦ mul_nonneg (by positivity) (hsol.1 s hs' k x)
            rw [Real.norm_of_nonneg hnn]
            exact cutoffLocalMoment_le_localMoment (fun i ↦ hsol.1 s hs' i x) (hloc_s x)
        have hcomp : Tendsto (fun n : ℕ ↦ (n.succPNat : ℕ+)) atTop atTop :=
          tendsto_atTop_atTop.2 fun b ↦ ⟨(b : ℕ), fun n hn ↦ by
            change (b : ℕ) ≤ (n.succPNat : ℕ)
            rw [Nat.succPNat_coe]
            omega⟩
        refine aestronglyMeasurable_of_tendsto_ae (μ := volume.restrict (Icc 0 t)) atTop
          (f := fun n : ℕ ↦ cutoffGlobalMoment lam 2 n.succPNat) ?_ ?_
        · exact fun n ↦ (hcontN n.succPNat).aestronglyMeasurable measurableSet_Icc
        · filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
          exact (hlim s hs).comp hcomp
      obtain ⟨C2, hC2⟩ := hM2_bdd t ht
      refine ⟨hM2_meas.const_mul (3 * B), HasFiniteIntegral.of_bounded (C := 3 * B * C2) ?_⟩
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      have hs' : s ∈ Ico 0 T₁ := ⟨hs.1, hs.2.trans_lt ht.2⟩
      have hM2_nn : 0 ≤ globalMoment lam 2 s := globalMoment_nonneg fun i x ↦ hsol.1 s hs' i x
      have hM2_le : globalMoment lam 2 s ≤ C2 := hC2 ⟨s, hs, rfl⟩
      rw [Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left hM2_le (by positivity)
    have hN_le (N : ℕ+) :
        cutoffGlobalMoment lam 3 N t ≤
          globalMoment lam 3 0 * Real.exp (3 * B * ∫ s in 0..t, globalMoment lam 2 s) := by
      have hcut0_le : cutoffGlobalMoment lam 3 N 0 ≤ globalMoment lam 3 0 := by
        have hM3_0_sum := ((globalMomentENN_lt_top_iff (fun i x ↦ hsol.1 0 ⟨le_rfl, hT₁⟩ i x)).1
          hIC3).2
        exact (summable_cutoffLocalMoment hsol hG.1 hIC1 (by omega) N ⟨le_rfl, hT₁⟩).tsum_le_tsum
          (fun x ↦ cutoffLocalMoment_le_localMoment (fun k ↦ hsol.1 0 ⟨le_rfl, hT₁⟩ k x)
            (hIC3_loc x)) hM3_0_sum
      have hM3_nn (s : ℝ) (hs : s ∈ Ico 0 T₁) : 0 ≤ cutoffGlobalMoment lam 3 N s :=
        tsum_nonneg fun x ↦ Finset.sum_nonneg fun k _ ↦
          mul_nonneg (by positivity) (hsol.1 s hs k x)
      have heps (ε : ℝ) (hε : 0 < ε) :
          cutoffGlobalMoment lam 3 N t + ε ≤
            (cutoffGlobalMoment lam 3 N 0 + ε) *
              Real.exp (3 * B * ∫ s in 0..t, globalMoment lam 2 s) := by
        let dM3 : ℝ → ℝ := fun s ↦ ∑' x : S,
          ∑ k ∈ Finset.Icc (1 : ℕ+) N, ((k : ℕ) : ℝ) ^ 3 * spatialCoagRHS G lam s k x
        have hcont : ContinuousOn (fun s ↦ Real.log (cutoffGlobalMoment lam 3 N s + ε))
            (Icc 0 t) := by
          refine ContinuousOn.log ?_ fun s hs ↦ ?_
          · refine ContinuousOn.add (fun s hs ↦ ?_) continuousOn_const
            have hs' : s ∈ Ico 0 T₁ := ⟨hs.1, hs.2.trans_lt ht.2⟩
            have hd := hasDerivWithinAt_cutoffGlobalMoment_three hsol hG hIC1 N hs'
            exact hd.continuousWithinAt.mono (Icc_subset_Ico_right ht.2)
          · have hnn := hM3_nn s ⟨hs.1, hs.2.trans_lt ht.2⟩
            linarith
        have hderiv : ∀ s ∈ Ico 0 t,
            HasDerivWithinAt (fun r ↦ Real.log (cutoffGlobalMoment lam 3 N r + ε))
              (dM3 s / (cutoffGlobalMoment lam 3 N s + ε)) (Ioi s) s := by
          intro s hs
          have hs' : s ∈ Ico 0 T₁ := ⟨hs.1, hs.2.trans ht.2⟩
          have hd0 := hasDerivWithinAt_cutoffGlobalMoment_three hsol hG hIC1 N hs'
          have hd := (hd0.mono_of_mem_nhdsWithin
            (Filter.mem_of_superset (inter_mem_nhdsWithin (Ici s) (Iio_mem_nhds hs'.2))
              fun u hu ↦ ⟨hs'.1.trans hu.1, hu.2⟩)).Ioi_of_Ici
          have hpos : cutoffGlobalMoment lam 3 N s + ε ≠ 0 := by
            have hnn := hM3_nn s hs'
            linarith
          exact ((hd.add_const ε).log hpos).congr_deriv (by simp [dM3])
        have hbound : ∀ s ∈ Ico 0 t,
            dM3 s / (cutoffGlobalMoment lam 3 N s + ε) ≤ 3 * B * globalMoment lam 2 s := by
          intro s hs
          have hs' : s ∈ Ico 0 T₁ := ⟨hs.1, hs.2.trans ht.2⟩
          have hpos : 0 < cutoffGlobalMoment lam 3 N s + ε := by
            have hnn := hM3_nn s hs'
            linarith
          have hM2_nn : 0 ≤ globalMoment lam 2 s := globalMoment_nonneg fun i x ↦ hsol.1 s hs' i x
          rw [div_le_iff₀ hpos]
          calc dM3 s
              ≤ 3 * B * globalMoment lam 2 s * cutoffGlobalMoment lam 3 N s :=
                deriv_cutoffGlobalMoment_three_le hsol hG hIC1 hM2_fin N hs'
            _ ≤ 3 * B * globalMoment lam 2 s * (cutoffGlobalMoment lam 3 N s + ε) := by
                gcongr
                linarith
        have hlog := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le_Ico ht.1 hcont
          hderiv hM2_int hbound
        rw [intervalIntegral.integral_const_mul] at hlog
        have hexp := Real.exp_le_exp.2 hlog
        have hpos0 : 0 < cutoffGlobalMoment lam 3 N 0 + ε := by
          have hnn := hM3_nn 0 ⟨le_rfl, hT₁⟩
          linarith
        have hpost : 0 < cutoffGlobalMoment lam 3 N t + ε := by
          have hnn := hM3_nn t ht
          linarith
        rw [Real.exp_sub, Real.exp_log hpost, Real.exp_log hpos0, div_le_iff₀ hpos0] at hexp
        simpa [mul_comm (Real.exp _)] using hexp
      have hlim : Tendsto (fun ε : ℝ ↦
          (cutoffGlobalMoment lam 3 N 0 + ε) *
            Real.exp (3 * B * ∫ s in 0..t, globalMoment lam 2 s) - ε) (𝓝[>] 0)
          (𝓝 (cutoffGlobalMoment lam 3 N 0 *
            Real.exp (3 * B * ∫ s in 0..t, globalMoment lam 2 s))) := by
        have hc : ContinuousAt (fun ε : ℝ ↦
            (cutoffGlobalMoment lam 3 N 0 + ε) *
              Real.exp (3 * B * ∫ s in 0..t, globalMoment lam 2 s) - ε) 0 := by fun_prop
        simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
      have hle_c0 : cutoffGlobalMoment lam 3 N t ≤
          cutoffGlobalMoment lam 3 N 0 * Real.exp (3 * B * ∫ s in 0..t, globalMoment lam 2 s) := by
        refine ge_of_tendsto hlim ?_
        filter_upwards [self_mem_nhdsWithin] with ε hε
        linarith [heps ε hε]
      exact hle_c0.trans (mul_le_mul_of_nonneg_right hcut0_le (Real.exp_pos _).le)
    let C : ℝ := globalMoment lam 3 0 * Real.exp (3 * B * ∫ s in 0..t, globalMoment lam 2 s)
    have hloc_sum (x : S) : Summable fun k : ℕ+ ↦ ((k : ℕ) : ℝ) ^ 3 * lam t k x := by
      refine summable_pnat_of_sum_Icc_le (C := C)
        (fun k ↦ mul_nonneg (by positivity) (hsol.1 t ht k x)) fun N ↦ ?_
      have h1 : cutoffLocalMoment lam 3 N x t ≤ cutoffGlobalMoment lam 3 N t :=
        (summable_cutoffLocalMoment hsol hG.1 hIC1 (by omega) N ht).le_tsum x fun y _ ↦
          Finset.sum_nonneg fun k _ ↦ mul_nonneg (by positivity) (hsol.1 t ht k y)
      exact h1.trans (hN_le N)
    have hfinset_le (F : Finset S) : ∑ x ∈ F, localMoment lam 3 x t ≤ C := by
      have hlim : Tendsto (fun N : ℕ+ ↦ ∑ x ∈ F, cutoffLocalMoment lam 3 N x t) atTop
          (𝓝 (∑ x ∈ F, localMoment lam 3 x t)) := by
        refine tendsto_finsetSum F fun x _ ↦ ?_
        simpa [cutoffLocalMoment, localMoment_def] using tendsto_sum_Icc_pnat_tsum (hloc_sum x)
      refine le_of_tendsto hlim (Eventually.of_forall fun N ↦ ?_)
      exact ((summable_cutoffLocalMoment hsol hG.1 hIC1 (by omega) N ht).sum_le_tsum F
        fun y _ ↦ Finset.sum_nonneg fun k _ ↦ mul_nonneg (by positivity) (hsol.1 t ht k y)).trans
        (hN_le N)
    have hglob_sum : Summable fun x : S ↦ localMoment lam 3 x t :=
      summable_of_sum_le (fun x ↦ localMoment_nonneg fun k ↦ hsol.1 t ht k x) hfinset_le
    refine ⟨(globalMomentENN_lt_top_iff (fun k x ↦ hsol.1 t ht k x)).2 ⟨hloc_sum, hglob_sum⟩, ?_⟩
    rw [globalMoment_def]
    exact hglob_sum.tsum_le_of_sum_le hfinset_le

/-- Real-valued third-moment Grönwall bound on $[0, T_1)$ under condition (A1). -/
theorem globalMoment_three_le {G : S → S → ℝ} {B : ℝ} {lam : ℝ → ℕ+ → S → ℝ} {T₁ : ℝ}
    (hsol : IsSpatialCoagSol G lam T₁) (hG : IsBoundedNonnegKernel G B)
    (hIC1 : globalMomentENN lam 1 0 < ⊤) (hIC3 : globalMomentENN lam 3 0 < ⊤)
    (hM2_fin : ∀ t ∈ Ico 0 T₁, globalMomentENN lam 2 t < ⊤)
    (hM2_bdd : ∀ T ∈ Ico 0 T₁, BddAbove (globalMoment lam 2 '' Icc 0 T))
    {t : ℝ} (ht : t ∈ Ico 0 T₁) :
    globalMoment lam 3 t ≤
      globalMoment lam 3 0 * Real.exp (3 * B * ∫ s in 0..t, globalMoment lam 2 s) :=
  (globalMomentENN_three_le hsol hG hIC1 hIC3 hM2_fin hM2_bdd ht).2

end ThirdMoment


end Coagulation
