module

public import PaperLib.Analysis.Coagulation.AbelCayley

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.InfiniteSum.TsumUniformlyOn
import TauCeti.Analysis.ODE.Gronwall

/-!
# Unconditional Local Existence and Uniqueness for Spatial Coagulation

This module proves uniform moment convergence, classical ODE satisfaction, and moment control for
`Coagulation.spatialRecSeq` from summable cluster-mass majorants, yielding unconditional local
existence of solutions on $[0, 1 / (e B))$ for monodisperse unit-mass initial data together with
uniqueness under first-moment control.

## Main declarations

* `Coagulation.spatialRecSeq_sol_of_majorant`: uniform moment convergence, classical solution, and
  first- and second-moment control from a summable mass majorant.
* `Coagulation.spatialRecSeq_isSpatialCoagSol_local`: unconditional local classical solution on
  $[0, 1 / (e B))$ for monodisperse unit-mass initial data.
* `Coagulation.eq_spatialRecSeq_of_isSpatialCoagSol`: uniqueness on $[0, T_1)$ among spatial
  solutions with monodisperse initial data and first-moment control.
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Coagulation

section LocalSpatialExistence

variable {S : Type*}
private lemma summable_pnat_of_sum_Icc_le {f : ℕ+ → ℝ} (hf : ∀ i, 0 ≤ f i) {C : ℝ}
    (hC : ∀ N : ℕ+, ∑ i ∈ Finset.Icc (1 : ℕ+) N, f i ≤ C) : Summable f := by
  refine summable_of_sum_le (c := C) hf fun s ↦ ?_
  by_cases hs : s.Nonempty
  · refine (Finset.sum_le_sum_of_subset_of_nonneg (fun i hi ↦
      Finset.mem_Icc.2 ⟨one_le, s.le_max' i hi⟩) fun i _ _ ↦ hf i).trans (hC (s.max' hs))
  · rw [Finset.not_nonempty_iff_eq_empty.1 hs, Finset.sum_empty]
    exact (hf 1).trans (by simpa using hC 1)

private lemma exists_finset_tail_lt_of_summable {ι : Type*} {f : ι → ℝ}
    (hf : ∀ i, 0 ≤ f i) (hs : Summable f) {ε : ℝ} (hε : 0 < ε) :
    ∃ F : Finset ι, (∑' i, f i) - ∑ i ∈ F, f i < ε := by
  obtain ⟨F, hF⟩ := Filter.eventually_atTop.1 (Metric.tendsto_nhds.1 hs.hasSum ε hε)
  refine ⟨F, ?_⟩
  have h := hF F subset_rfl
  rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (hs.sum_le_tsum F fun _ _ ↦ hf _))]
    at h
  exact h

lemma hasDerivWithinAt_Icc_of_tendstoUniformlyOn {ι : Type*} {l : Filter ι} [NeBot l]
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
    simp only [smul_eq_mul]; ring
  rw [hid]
  have htri : ‖((g y - f n₀ y) - (g t₀ - f n₀ t₀)) +
        (f n₀ y - f n₀ t₀ - (y - t₀) • f' n₀ t₀) + (y - t₀) • (f' n₀ t₀ - g' t₀)‖ ≤
      ‖(g y - f n₀ y) - (g t₀ - f n₀ t₀)‖ + ‖f n₀ y - f n₀ t₀ - (y - t₀) • f' n₀ t₀‖ +
        ‖(y - t₀) • (f' n₀ t₀ - g' t₀)‖ :=
    (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  linarith

lemma cayley_coeff_le_exp (k : ℕ+) :
    (((k : ℕ) : ℝ) ^ ((k : ℕ) - 2) / ((k : ℕ).factorial : ℝ)) ≤ Real.exp (k : ℕ) := by
  have hk1 : (1 : ℝ) ≤ ((k : ℕ) : ℝ) := by exact_mod_cast k.pos
  calc (((k : ℕ) : ℝ) ^ ((k : ℕ) - 2) / ((k : ℕ).factorial : ℝ))
      ≤ (((k : ℕ) : ℝ) ^ (k : ℕ) / ((k : ℕ).factorial : ℝ)) :=
        div_le_div_of_nonneg_right (pow_le_pow_right₀ hk1 (Nat.sub_le (k : ℕ) 2)) (by positivity)
    _ ≤ Real.exp (k : ℕ) := Real.pow_div_factorial_le_exp ((k : ℕ) : ℝ) (Nat.cast_nonneg _) (k : ℕ)

lemma summable_pnat_pow_mul_geom {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (m : ℕ) :
    Summable fun k : ℕ+ ↦ ((k : ℕ) : ℝ) ^ m * r ^ ((k : ℕ) - 1) := by
  have hs := (summable_pow_mul_geometric hr0 hr1 m).comp_injective PNat.coe_injective
  by_cases hr : r = 0
  · subst hr
    refine summable_of_ne_finset_zero (s := {1}) fun k hk ↦ ?_
    rw [Finset.mem_singleton] at hk
    have hk2 : 2 ≤ (k : ℕ) := by
      obtain ⟨n, hn⟩ := k; change 2 ≤ n; have : n ≠ 1 := fun h ↦ hk (Subtype.ext h); omega
    rw [zero_pow (by omega), mul_zero]
  · refine (hs.mul_left r⁻¹).congr fun k ↦ ?_
    have hk1 : 1 ≤ (k : ℕ) := k.pos
    have hpow : r ^ (k : ℕ) = r * r ^ ((k : ℕ) - 1) := by
      conv_lhs => rw [show (k : ℕ) = 1 + ((k : ℕ) - 1) by omega, pow_add, pow_one]
    simp only [Function.comp_apply, hpow]
    field_simp

private lemma hasSumUniformlyOn_of_nonneg_tail {ι β : Type*} {f : ι → β → ℝ} {s : Set β}
    (hf_nn : ∀ i t, t ∈ s → 0 ≤ f i t) (hf_sum : ∀ t ∈ s, Summable (f · t))
    (htail : ∀ ε > 0, ∃ F₀ : Finset ι, ∀ F ⊇ F₀, ∀ t ∈ s,
      (∑' i, f i t) - ∑ i ∈ F, f i t < ε) :
    HasSumUniformlyOn f (fun t ↦ ∑' i, f i t) s := by
  rw [hasSumUniformlyOn_iff_tendstoUniformlyOn, Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨F₀, hF₀⟩ := htail ε hε
  refine Filter.eventually_atTop.2 ⟨F₀, fun F hF t ht ↦ ?_⟩
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 ((hf_sum t ht).sum_le_tsum F fun i _ ↦
    hf_nn i t ht))]
  exact hF₀ F hF t ht

private lemma hasSumUniformlyOn_of_nonneg_le {ι β : Type*} {f g : ι → β → ℝ} {s : Set β}
    {C : ℝ} (hC : 0 ≤ C) (hf_nn : ∀ i t, t ∈ s → 0 ≤ f i t)
    (hle : ∀ i t, t ∈ s → f i t ≤ C * g i t)
    (hg : HasSumUniformlyOn g (fun t ↦ ∑' i, g i t) s) :
    HasSumUniformlyOn f (fun t ↦ ∑' i, f i t) s := by
  have hg_sum : ∀ t ∈ s, Summable (g · t) := fun t ht ↦ (hg.hasSum ht).summable
  have hf_sum : ∀ t ∈ s, Summable (f · t) := fun t ht ↦
    ((hg_sum t ht).mul_left C).of_nonneg_of_le (fun i ↦ hf_nn i t ht) (fun i ↦ hle i t ht)
  by_cases hC0 : C = 0
  · refine hasSumUniformlyOn_of_nonneg_tail hf_nn hf_sum fun ε hε ↦ ⟨∅, fun F _ t ht ↦ ?_⟩
    have hf0 (i : ι) : f i t = 0 :=
      le_antisymm (by simpa [hC0] using hle i t ht) (hf_nn i t ht)
    simpa [hf0] using hε
  · have hCpos : 0 < C := lt_of_le_of_ne hC (Ne.symm hC0)
    refine hasSumUniformlyOn_of_nonneg_tail hf_nn hf_sum fun ε hε ↦ ?_
    rw [hasSumUniformlyOn_iff_tendstoUniformlyOn, Metric.tendstoUniformlyOn_iff] at hg
    obtain ⟨F₀, hF₀⟩ := Filter.eventually_atTop.1 (hg (ε / C) (div_pos hε hCpos))
    refine ⟨F₀, fun F hF t ht ↦ ?_⟩
    have hgnn (i : ι) : 0 ≤ g i t :=
      nonneg_of_mul_nonneg_right ((hf_nn i t ht).trans (hle i t ht)) hCpos
    have h1 : (∑' i, f i t) - ∑ i ∈ F, f i t ≤ C * ((∑' i, g i t) - ∑ i ∈ F, g i t) := by
      rw [← (hf_sum t ht).sum_add_tsum_compl (s := F),
        ← (hg_sum t ht).sum_add_tsum_compl (s := F), add_sub_cancel_left, add_sub_cancel_left,
        tsum_subtype (F : Set ι)ᶜ fun i ↦ f i t, tsum_subtype (F : Set ι)ᶜ fun i ↦ g i t,
        ← ((hg_sum t ht).indicator (F : Set ι)ᶜ).tsum_mul_left]
      refine ((hf_sum t ht).indicator _).tsum_le_tsum (fun i ↦ ?_)
        (((hg_sum t ht).indicator _).mul_left C)
      by_cases hi : i ∈ (F : Set ι)ᶜ
      · simp only [Set.indicator_of_mem hi]; exact hle i t ht
      · simp [Set.indicator_of_notMem hi]
    have h2 : (∑' i, g i t) - ∑ i ∈ F, g i t < ε / C := by
      have hd := hF₀ F hF t ht
      rwa [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 ((hg_sum t ht).sum_le_tsum F fun i _ ↦
        hgnn i))] at hd
    calc (∑' i, f i t) - ∑ i ∈ F, f i t
        ≤ C * ((∑' i, g i t) - ∑ i ∈ F, g i t) := h1
      _ < C * (ε / C) := mul_lt_mul_of_pos_left h2 hCpos
      _ = ε := mul_div_cancel₀ ε hCpos.ne'

private lemma spatialRecSeq_gain_eq {G : S → S → ℝ} {B : ℝ} (hG : IsBoundedNonnegKernel G B)
    {lam0 : ℕ+ → S → ℝ} {M10 : ℝ} (h0 : ∀ i x, 0 ≤ lam0 i x)
    (hmono : ∀ i x, 2 ≤ i → lam0 i x = 0) (hM10 : HasSum (lam0 1) M10)
    {s : ℝ} (hs : 0 ≤ s) (k : ℕ+) (x : S) :
    spatialCoagGain G (spatialRecSeq G lam0) s k x =
      ∑ j ∈ Finset.Ico (1 : ℕ+) k,
        (((j : ℕ) : ℝ) / ((k : ℕ) : ℝ)) * (((j : ℕ) : ℝ) * (((k - j : ℕ+) : ℕ) : ℝ)) *
          spatialRecSeq G lam0 s j x * ∑' y : S, G x y * spatialRecSeq G lam0 s (k - j) y := by
  have hpkg (j : ℕ+) := spatialRecSeq_inductive_package hG h0 hmono hM10 (j : ℕ) j.pos j rfl
  have hge := spatialCoagGain_summable_and_eq hG (k := k) (fun j _ y ↦ (hpkg j).1 s hs y)
    (fun j _ ↦ ((hpkg j).2.2.2.1 s hs).1) x
  simpa [spatialCoagGain_def] using hge.2

private lemma spatialRecSeq_loc_unif {G : S → S → ℝ} {B : ℝ}
    (hG : IsBoundedNonnegKernel G B) {lam0 : ℕ+ → S → ℝ} {M10 : ℝ}
    (h0 : ∀ i x, 0 ≤ lam0 i x) (hmono : ∀ i x, 2 ≤ i → lam0 i x = 0)
    (hM10 : HasSum (lam0 1) M10) {T₀ : ℝ} {a : ℕ+ → ℝ}
    (ha_pow : ∀ m : ℕ, Summable fun k : ℕ+ ↦ ((k : ℕ) : ℝ) ^ m * a k)
    (ha_le : ∀ t ∈ Icc 0 T₀, ∀ k, ∑' x : S, spatialRecSeq G lam0 t k x ≤ a k)
    (m : ℕ) (x : S) :
    HasSumUniformlyOn
      (fun (k : ℕ+) t ↦ ((k : ℕ) : ℝ) ^ m * spatialRecSeq G lam0 t k x)
      (fun t ↦ localMoment (spatialRecSeq G lam0) m x t) (Icc 0 T₀) := by
  have hpkg (k : ℕ+) := spatialRecSeq_inductive_package hG h0 hmono hM10 (k : ℕ) k.pos k rfl
  exact (HasSumUniformlyOn.of_norm_le_summable (s := Icc 0 T₀) (ha_pow m) fun k t ht ↦ by
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) ((hpkg k).1 t ht.1 x))]
    exact mul_le_mul_of_nonneg_left
      (((hpkg k).2.2.2.1 t ht.1).1.le_tsum x (fun y _ ↦ (hpkg k).1 t ht.1 y)
        |>.trans (ha_le t ht k)) (by positivity)).congr_right
    fun t _ ↦ (localMoment_def _ m x t).symm

private lemma spatialRecSeq_glob_sum {G : S → S → ℝ} {B : ℝ}
    (hG : IsBoundedNonnegKernel G B) {lam0 : ℕ+ → S → ℝ} {M10 : ℝ}
    (h0 : ∀ i x, 0 ≤ lam0 i x) (hmono : ∀ i x, 2 ≤ i → lam0 i x = 0)
    (hM10 : HasSum (lam0 1) M10) {T₀ : ℝ} {a : ℕ+ → ℝ}
    (ha_pow : ∀ m : ℕ, Summable fun k : ℕ+ ↦ ((k : ℕ) : ℝ) ^ m * a k)
    (ha_le : ∀ t ∈ Icc 0 T₀, ∀ k, ∑' x : S, spatialRecSeq G lam0 t k x ≤ a k)
    (m : ℕ) {t : ℝ} (ht : t ∈ Icc 0 T₀) :
    Summable fun x : S ↦ localMoment (spatialRecSeq G lam0) m x t := by
  have hpkg (k : ℕ+) := spatialRecSeq_inductive_package hG h0 hmono hM10 (k : ℕ) k.pos k rfl
  have hnn_k (k : ℕ+) (x : S) : 0 ≤ ((k : ℕ) : ℝ) ^ m * spatialRecSeq G lam0 t k x :=
    mul_nonneg (by positivity) ((hpkg k).1 t ht.1 x)
  have hsum_k (k : ℕ+) : Summable fun x : S ↦ ((k : ℕ) : ℝ) ^ m * spatialRecSeq G lam0 t k x :=
    ((hpkg k).2.2.2.1 t ht.1).1.mul_left (((k : ℕ) : ℝ) ^ m)
  have hsum_tsum : Summable fun k : ℕ+ ↦
      ∑' x : S, ((k : ℕ) : ℝ) ^ m * spatialRecSeq G lam0 t k x :=
    (ha_pow m).of_nonneg_of_le (fun k ↦ tsum_nonneg (hnn_k k)) fun k ↦ by
      rw [((hpkg k).2.2.2.1 t ht.1).1.tsum_mul_left]
      exact mul_le_mul_of_nonneg_left (ha_le t ht k) (by positivity)
  exact ((summable_prod_of_nonneg (fun p : ℕ+ × S ↦ hnn_k p.1 p.2)).2
    ⟨hsum_k, hsum_tsum⟩).prod_symm.prod.congr fun x ↦ (localMoment_def _ m x t).symm

private lemma spatialRecSeq_glob_unif {G : S → S → ℝ} {B : ℝ}
    (hG : IsBoundedNonnegKernel G B) {lam0 : ℕ+ → S → ℝ} {M10 : ℝ}
    (h0 : ∀ i x, 0 ≤ lam0 i x) (hmono : ∀ i x, 2 ≤ i → lam0 i x = 0)
    (hM10 : HasSum (lam0 1) M10) {T₀ : ℝ} (hT₀ : 0 ≤ T₀) {a : ℕ+ → ℝ} (ha0 : ∀ k, 0 ≤ a k)
    (ha_pow : ∀ m : ℕ, Summable fun k : ℕ+ ↦ ((k : ℕ) : ℝ) ^ m * a k)
    (ha_le : ∀ t ∈ Icc 0 T₀, ∀ k, ∑' x : S, spatialRecSeq G lam0 t k x ≤ a k) (m : ℕ) :
    HasSumUniformlyOn (fun x t ↦ localMoment (spatialRecSeq G lam0) m x t)
      (fun t ↦ globalMoment (spatialRecSeq G lam0) m t) (Icc 0 T₀) := by
  classical
  have hpkg (k : ℕ+) := spatialRecSeq_inductive_package hG h0 hmono hM10 (k : ℕ) k.pos k rfl
  have hloc_unif := spatialRecSeq_loc_unif hG h0 hmono hM10 ha_pow ha_le m
  have hglob_sum (t : ℝ) (ht : t ∈ Icc 0 T₀) :=
    spatialRecSeq_glob_sum hG h0 hmono hM10 ha_pow ha_le m ht
  refine hasSumUniformlyOn_of_nonneg_tail
    (fun x t ht ↦ localMoment_nonneg fun k ↦ (hpkg k).1 t ht.1 x)
    hglob_sum fun ε hε ↦ ?_
  obtain ⟨s, hs⟩ := exists_finset_tail_lt_of_summable
    (fun k : ℕ+ ↦ mul_nonneg (by positivity) (ha0 k)) (ha_pow m) (half_pos hε)
  choose U hU0 hUs hUle using fun k : ℕ+ ↦ (hpkg k).2.1 T₀ hT₀
  let V : S → ℝ := fun x ↦ ∑ k ∈ s, ((k : ℕ) : ℝ) ^ m * U k x
  have hVs : Summable V := summable_sum fun k _ ↦ (hUs k).mul_left _
  obtain ⟨F₀, hF₀⟩ := exists_finset_tail_lt_of_summable
    (fun x ↦ Finset.sum_nonneg fun k _ ↦ mul_nonneg (by positivity) (hU0 k x)) hVs (half_pos hε)
  refine ⟨F₀, fun F hF t ht ↦ ?_⟩
  rw [← (hglob_sum t ht).sum_add_tsum_compl (s := F), add_sub_cancel_left]
  have hloc_split (x : S) : localMoment (spatialRecSeq G lam0) m x t =
      (∑ k ∈ s, ((k : ℕ) : ℝ) ^ m * spatialRecSeq G lam0 t k x) +
        ∑' k : ℕ+, (if k ∈ s then 0 else ((k : ℕ) : ℝ) ^ m * spatialRecSeq G lam0 t k x) := by
    have hk_sum := ((hloc_unif x).hasSum ht).summable
    rw [localMoment_def, ← hk_sum.sum_add_tsum_compl (s := s),
      tsum_subtype (s : Set ℕ+)ᶜ fun k : ℕ+ ↦ ((k : ℕ) : ℝ) ^ m * spatialRecSeq G lam0 t k x]
    congr 1; refine tsum_congr fun k ↦ by by_cases hk : k ∈ s <;> simp [Set.indicator, hk]
  have hs1 : Summable fun x : ↥(F : Set S)ᶜ ↦
      ∑ k ∈ s, ((k : ℕ) : ℝ) ^ m * spatialRecSeq G lam0 t k x.1 :=
    (hVs.subtype _).of_nonneg_of_le
      (fun x ↦ Finset.sum_nonneg fun k _ ↦ mul_nonneg (by positivity) ((hpkg k).1 t ht.1 x.1))
      fun x ↦ Finset.sum_le_sum fun k _ ↦
        mul_le_mul_of_nonneg_left (hUle k t ht x.1) (by positivity)
  have h1 : ∑' x : ↥(F : Set S)ᶜ,
      (∑ k ∈ s, ((k : ℕ) : ℝ) ^ m * spatialRecSeq G lam0 t k x.1) < ε / 2 := by
    refine (hs1.tsum_le_tsum (fun x ↦ Finset.sum_le_sum fun k _ ↦
      mul_le_mul_of_nonneg_left (hUle k t ht x.1) (by positivity))
      (hVs.subtype _)).trans_lt ?_
    have htsum_le : (∑' x : ↥(F : Set S)ᶜ, V x.1) ≤ ∑' x : ↥(F₀ : Set S)ᶜ, V x.1 := by
      rw [tsum_subtype (F : Set S)ᶜ V, tsum_subtype (F₀ : Set S)ᶜ V]
      refine (hVs.indicator _).tsum_le_tsum (fun x ↦ ?_) (hVs.indicator _)
      by_cases hx : x ∈ (F : Set S)ᶜ
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem fun h ↦ hx (hF h)]
      · rw [Set.indicator_of_notMem hx]
        exact Set.indicator_apply_nonneg fun _ ↦ Finset.sum_nonneg fun k _ ↦
          mul_nonneg (by positivity) (hU0 k x)
    refine htsum_le.trans_lt ?_
    rwa [← hVs.sum_add_tsum_compl (s := F₀), add_sub_cancel_left] at hF₀
  let g : ℕ+ → ↥(F : Set S)ᶜ → ℝ := fun k x ↦
    if k ∈ s then 0 else ((k : ℕ) : ℝ) ^ m * spatialRecSeq G lam0 t k x.1
  have hsum_kt_le (k : ℕ+) : (∑' x : ↥(F : Set S)ᶜ, g k x) ≤
      if k ∈ s then 0 else ((k : ℕ) : ℝ) ^ m * a k := by
    dsimp [g]
    split_ifs
    · simp
    · rw [tsum_subtype (F : Set S)ᶜ fun x ↦ ((k : ℕ) : ℝ) ^ m * spatialRecSeq G lam0 t k x]
      have hsx := ((hpkg k).2.2.2.1 t ht.1).1.mul_left (((k : ℕ) : ℝ) ^ m)
      refine (hsx.indicator (F : Set S)ᶜ |>.tsum_le_tsum (fun x ↦ Set.indicator_le_self'
        (fun _ _ ↦ mul_nonneg (by positivity) ((hpkg k).1 t ht.1 x)) x) hsx).trans ?_
      rw [((hpkg k).2.2.2.1 t ht.1).1.tsum_mul_left]
      exact mul_le_mul_of_nonneg_left (ha_le t ht k) (by positivity)
  have hsum_kt : Summable fun k : ℕ+ ↦ ∑' x : ↥(F : Set S)ᶜ, g k x :=
    (ha_pow m).of_nonneg_of_le (fun k ↦ tsum_nonneg fun x ↦ by
      dsimp [g]; split_ifs
      · exact le_rfl
      · exact mul_nonneg (by positivity) ((hpkg k).1 t ht.1 x.1))
      fun k ↦ (hsum_kt_le k).trans (by
        by_cases hk : k ∈ s
        · simp only [hk, ↓reduceIte]; exact mul_nonneg (by positivity) (ha0 k)
        · simp only [hk, ↓reduceIte]; exact le_rfl)
  have hg_sum_x (k : ℕ+) : Summable (g k) := by
    by_cases hk : k ∈ s
    · simp [g, hk]
    · have hs' : Summable fun x : S ↦ ((k : ℕ) : ℝ) ^ m * spatialRecSeq G lam0 t k x :=
        ((hpkg k).2.2.2.1 t ht.1).1.mul_left (((k : ℕ) : ℝ) ^ m)
      have hs'' : Summable fun x : ↥(F : Set S)ᶜ ↦
          ((k : ℕ) : ℝ) ^ m * spatialRecSeq G lam0 t k x.1 :=
        hs'.comp_injective Subtype.val_injective
      simpa [g, hk] using hs''
  have hs2 : Summable fun x : ↥(F : Set S)ᶜ ↦ ∑' k : ℕ+, g k x :=
    ((hglob_sum t ht).subtype _).of_nonneg_of_le (fun x ↦ tsum_nonneg fun k ↦ by
      dsimp [g]; split_ifs
      · exact le_rfl
      · exact mul_nonneg (by positivity) ((hpkg k).1 t ht.1 x.1))
      fun x ↦ by
        change (∑' k : ℕ+, g k x) ≤ localMoment (spatialRecSeq G lam0) m x.1 t
        rw [hloc_split x.1]
        exact le_add_of_nonneg_left (Finset.sum_nonneg fun k _ ↦
          mul_nonneg (by positivity) ((hpkg k).1 t ht.1 x.1))
  have h2 : ∑' x : ↥(F : Set S)ᶜ, (∑' k : ℕ+, g k x) < ε / 2 := by
    let gProd : ℕ+ × ↥(F : Set S)ᶜ → ℝ := fun p ↦ g p.1 p.2
    have hgProd_nn : 0 ≤ gProd := fun p ↦ by
      dsimp [gProd, g]; split_ifs <;>
        [exact le_rfl; exact mul_nonneg (by positivity) ((hpkg p.1).1 t ht.1 p.2.1)]
    have hprod : Summable gProd :=
      (summable_prod_of_nonneg (f := gProd) hgProd_nn).2 ⟨hg_sum_x, hsum_kt⟩
    have hg_sum_k (x : ↥(F : Set S)ᶜ) : Summable fun k : ℕ+ ↦ gProd (x, k).swap := by
      refine ((hloc_unif x.1).hasSum ht).summable.of_nonneg_of_le (fun k ↦ by
        dsimp [gProd, g]; split_ifs <;>
          [exact le_rfl; exact mul_nonneg (by positivity) ((hpkg k).1 t ht.1 x.1)]) fun k ↦ by
        dsimp [gProd, g]; split_ifs <;>
          [exact mul_nonneg (by positivity) ((hpkg k).1 t ht.1 x.1); exact le_rfl]
    have hswap : (∑' x : ↥(F : Set S)ᶜ, ∑' k : ℕ+, g k x) =
        ∑' k : ℕ+, ∑' x : ↥(F : Set S)ᶜ, g k x := by
      have h1 : (∑' x : ↥(F : Set S)ᶜ, ∑' k : ℕ+, g k x) =
          ∑' p : ↥(F : Set S)ᶜ × ℕ+, gProd p.swap :=
        (hprod.prod_symm.tsum_prod' (f := fun p ↦ gProd p.swap) hg_sum_k).symm
      have h2' : (∑' p : ℕ+ × ↥(F : Set S)ᶜ, gProd p) =
          ∑' k : ℕ+, ∑' x : ↥(F : Set S)ᶜ, g k x :=
        hprod.tsum_prod' hg_sum_x
      have hcomm : (∑' p : ↥(F : Set S)ᶜ × ℕ+, gProd p.swap) =
          ∑' p : ℕ+ × ↥(F : Set S)ᶜ, gProd p :=
        Equiv.tsum_eq (Equiv.prodComm ↥(F : Set S)ᶜ ℕ+) gProd
      rw [h1, hcomm, h2']
    rw [hswap]
    refine lt_of_le_of_lt ?_ hs
    rw [← (ha_pow m).sum_add_tsum_compl (s := s), add_sub_cancel_left,
      tsum_subtype (s : Set ℕ+)ᶜ fun k : ℕ+ ↦ ((k : ℕ) : ℝ) ^ m * a k]
    refine hsum_kt.tsum_le_tsum (fun k ↦ (hsum_kt_le k).trans_eq ?_) ((ha_pow m).indicator _)
    by_cases hk : k ∈ s <;> simp [Set.indicator, hk]
  calc (∑' x : ↥(F : Set S)ᶜ, localMoment (spatialRecSeq G lam0) m x.1 t)
      = (∑' x : ↥(F : Set S)ᶜ, ∑ k ∈ s, ((k : ℕ) : ℝ) ^ m * spatialRecSeq G lam0 t k x.1) +
          ∑' x : ↥(F : Set S)ᶜ, ∑' k : ℕ+, g k x := by
        rw [← hs1.tsum_add hs2]; exact tsum_congr fun x ↦ hloc_split x.1
    _ < ε / 2 + ε / 2 := add_lt_add h1 h2
    _ = ε := add_halves ε

private lemma spatialRecSeq_m1_deriv [Nonempty S] {G : S → S → ℝ} {B : ℝ}
    (hG : IsBoundedNonnegKernel G B) {lam0 : ℕ+ → S → ℝ} {M10 : ℝ}
    (h0 : ∀ i x, 0 ≤ lam0 i x) (hmono : ∀ i x, 2 ≤ i → lam0 i x = 0)
    (hM10 : HasSum (lam0 1) M10) {T₀ : ℝ} {a : ℕ+ → ℝ} (ha0 : ∀ k, 0 ≤ a k)
    (ha_pow : ∀ m : ℕ, Summable fun k : ℕ+ ↦ ((k : ℕ) : ℝ) ^ m * a k)
    (ha_le : ∀ t ∈ Icc 0 T₀, ∀ k, ∑' x : S, spatialRecSeq G lam0 t k x ≤ a k)
    (x : S) {t : ℝ} (ht : t ∈ Icc 0 T₀) :
    HasDerivWithinAt (fun s ↦ localMoment (spatialRecSeq G lam0) 1 x s)
      (localMoment (spatialRecSeq G lam0) 2 x t *
        ∑' y : S, G x y * (localMoment (spatialRecSeq G lam0) 1 y t - lam0 1 y))
      (Icc 0 T₀) t := by
  have hpkg (k : ℕ+) := spatialRecSeq_inductive_package hG h0 hmono hM10 (k : ℕ) k.pos k rfl
  have hloc_unif (m : ℕ) (y : S) :=
    spatialRecSeq_loc_unif hG h0 hmono hM10 ha_pow ha_le m y
  have hglob_sum (m : ℕ) (s : ℝ) (hs : s ∈ Icc 0 T₀) :=
    spatialRecSeq_glob_sum hG h0 hmono hM10 ha_pow ha_le m hs
  have hB0 : 0 ≤ B := hG.nonneg_bound
  let b : ℕ+ → ℝ := fun k ↦
    ∑ j ∈ Finset.Ico (1 : ℕ+) k, ((j : ℕ) : ℝ) ^ 2 * (((k - j : ℕ+) : ℕ) : ℝ) * a j * a (k - j)
  have hb_nn (k : ℕ+) : 0 ≤ b k := Finset.sum_nonneg fun j _ ↦
    mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (by positivity)) (ha0 j)) (ha0 (k - j))
  have hb_sum : Summable b := by
    refine summable_pnat_of_sum_Icc_le hb_nn (C := (∑' j : ℕ+, ((j : ℕ) : ℝ) ^ 2 * a j) *
      ∑' l : ℕ+, ((l : ℕ) : ℝ) * a l) fun N ↦ ?_
    have hinj : ∀ k ∈ Finset.Icc (1 : ℕ+) N, b k =
        ∑ p ∈ (Finset.Icc (1 : ℕ+) N ×ˢ Finset.Icc (1 : ℕ+) N).filter (fun p ↦ p.1 + p.2 = k),
          ((p.1 : ℕ) : ℝ) ^ 2 * ((p.2 : ℕ) : ℝ) * a p.1 * a p.2 := fun k hk ↦
      Finset.sum_nbij' (fun j ↦ (j, k - j)) (fun p ↦ p.1)
        (fun j hj ↦ by
          rw [Finset.mem_Ico] at hj
          rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
          exact ⟨⟨⟨one_le, hj.2.le.trans (Finset.mem_Icc.1 hk).2⟩,
            ⟨one_le, (pnat_sub_lt hj.2).le.trans (Finset.mem_Icc.1 hk).2⟩⟩,
            PNat.add_sub_of_lt hj.2⟩)
        (fun p hp ↦ by
          rw [Finset.mem_filter] at hp; rw [Finset.mem_Ico, ← hp.2]
          exact ⟨one_le, PNat.lt_add_right p.1 p.2⟩)
        (fun _ _ ↦ rfl)
        (fun p hp ↦ by
          rw [Finset.mem_filter] at hp
          exact Prod.ext rfl (by rw [← hp.2, add_comm, PNat.add_sub]))
        (fun _ _ ↦ rfl)
    calc ∑ k ∈ Finset.Icc (1 : ℕ+) N, b k
        = ∑ k ∈ Finset.Icc (1 : ℕ+) N,
            ∑ p ∈ (Finset.Icc (1 : ℕ+) N ×ˢ Finset.Icc (1 : ℕ+) N).filter
              (fun p ↦ p.1 + p.2 = k),
              ((p.1 : ℕ) : ℝ) ^ 2 * ((p.2 : ℕ) : ℝ) * a p.1 * a p.2 := Finset.sum_congr rfl hinj
      _ ≤ ∑ p ∈ Finset.Icc (1 : ℕ+) N ×ˢ Finset.Icc (1 : ℕ+) N,
            ((p.1 : ℕ) : ℝ) ^ 2 * ((p.2 : ℕ) : ℝ) * a p.1 * a p.2 := by
          rw [← Finset.sum_biUnion]
          · refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp ↦ ?_)
              (fun p _ _ ↦ mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (by positivity))
                (ha0 p.1)) (ha0 p.2))
            rw [Finset.mem_biUnion] at hp
            obtain ⟨_, _, hp'⟩ := hp
            exact (Finset.mem_filter.1 hp').1
          · intro k₁ _ k₂ _ hne
            exact Finset.disjoint_left.2 fun p hp₁ hp₂ ↦
              hne ((Finset.mem_filter.1 hp₁).2.symm.trans (Finset.mem_filter.1 hp₂).2)
      _ = (∑ j ∈ Finset.Icc (1 : ℕ+) N, ((j : ℕ) : ℝ) ^ 2 * a j) *
            (∑ l ∈ Finset.Icc (1 : ℕ+) N, ((l : ℕ) : ℝ) * a l) := by
          rw [Finset.sum_product, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ ↦ by ring
      _ ≤ (∑' j : ℕ+, ((j : ℕ) : ℝ) ^ 2 * a j) * (∑' l : ℕ+, ((l : ℕ) : ℝ) * a l) := by
          have ha1 : Summable fun l : ℕ+ ↦ ((l : ℕ) : ℝ) * a l := by
            simpa only [pow_one] using ha_pow 1
          exact mul_le_mul ((ha_pow 2).sum_le_tsum _ fun j _ ↦ mul_nonneg (by positivity) (ha0 j))
            (ha1.sum_le_tsum _ fun l _ ↦ mul_nonneg (by positivity) (ha0 l))
            (Finset.sum_nonneg fun l _ ↦ mul_nonneg (by positivity) (ha0 l))
            (tsum_nonneg fun j ↦ mul_nonneg (by positivity) (ha0 j))
  have hgain_nn (k : ℕ+) (s : ℝ) (hs : 0 ≤ s) :
      0 ≤ spatialCoagGain G (spatialRecSeq G lam0) s k x := by
    rw [spatialRecSeq_gain_eq hG h0 hmono hM10 hs k x]
    exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (mul_nonneg (by positivity) ((hpkg j).1 s hs x))
      (tsum_nonneg fun y ↦ mul_nonneg (hG.nonneg x y) ((hpkg _).1 s hs y))
  have hgain_le (k : ℕ+) (s : ℝ) (hs : s ∈ Icc 0 T₀) :
      ((k : ℕ) : ℝ) * spatialCoagGain G (spatialRecSeq G lam0) s k x ≤ B * b k := by
    rw [spatialRecSeq_gain_eq hG h0 hmono hM10 hs.1 k x, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    rw [Finset.mem_Ico] at hj
    have hk0 : ((k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 k.ne_zero
    have hterm_eq : ((k : ℕ) : ℝ) * ((((j : ℕ) : ℝ) / ((k : ℕ) : ℝ)) *
          (((j : ℕ) : ℝ) * (((k - j : ℕ+) : ℕ) : ℝ)) * spatialRecSeq G lam0 s j x *
          ∑' y : S, G x y * spatialRecSeq G lam0 s (k - j) y) =
        ((j : ℕ) : ℝ) ^ 2 * (((k - j : ℕ+) : ℕ) : ℝ) * spatialRecSeq G lam0 s j x *
          ∑' y : S, G x y * spatialRecSeq G lam0 s (k - j) y := by field_simp
    rw [hterm_eq]
    have hsy : Summable fun y : S ↦ G x y * spatialRecSeq G lam0 s (k - j) y :=
      (((hpkg (k - j)).2.2.2.1 s hs.1).1.mul_left B).of_nonneg_of_le
        (fun y ↦ mul_nonneg (hG.nonneg x y) ((hpkg _).1 s hs.1 y))
        (fun y ↦ mul_le_mul_of_nonneg_right (hG.le x y) ((hpkg _).1 s hs.1 y))
    have hy_le : ∑' y : S, G x y * spatialRecSeq G lam0 s (k - j) y ≤ B * a (k - j) := by
      refine (hsy.tsum_le_tsum (fun y ↦ mul_le_mul_of_nonneg_right (hG.le x y)
        ((hpkg _).1 s hs.1 y)) (((hpkg (k - j)).2.2.2.1 s hs.1).1.mul_left B)).trans ?_
      rw [((hpkg (k - j)).2.2.2.1 s hs.1).1.tsum_mul_left]
      exact mul_le_mul_of_nonneg_left (ha_le s hs (k - j)) hB0
    have hj_le : spatialRecSeq G lam0 s j x ≤ a j :=
      (((hpkg j).2.2.2.1 s hs.1).1.le_tsum x (fun y _ ↦ (hpkg j).1 s hs.1 y)).trans (ha_le s hs j)
    calc ((j : ℕ) : ℝ) ^ 2 * (((k - j : ℕ+) : ℕ) : ℝ) * spatialRecSeq G lam0 s j x *
          ∑' y : S, G x y * spatialRecSeq G lam0 s (k - j) y
        ≤ ((j : ℕ) : ℝ) ^ 2 * (((k - j : ℕ+) : ℕ) : ℝ) * a j * (B * a (k - j)) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hj_le (by positivity)) hy_le
            (tsum_nonneg fun y ↦ mul_nonneg (hG.nonneg x y) ((hpkg _).1 s hs.1 y))
            (mul_nonneg (by positivity) (ha0 j))
      _ = B * (((j : ℕ) : ℝ) ^ 2 * (((k - j : ℕ+) : ℕ) : ℝ) * a j * a (k - j)) := by ring
  let f' : ℕ+ → ℝ → ℝ := fun k s ↦
    ((k : ℕ) : ℝ) * spatialCoagGain G (spatialRecSeq G lam0) s k x -
      ((k : ℕ) : ℝ) ^ 2 * spatialRecDepletion G lam0 x * spatialRecSeq G lam0 s k x
  have hf'_unif : HasSumUniformlyOn f' (fun s ↦ ∑' k : ℕ+, f' k s) (Icc 0 T₀) :=
    HasSumUniformlyOn.of_norm_le_summable (s := Icc 0 T₀)
      ((hb_sum.mul_left B).add ((ha_pow 2).mul_left (spatialRecDepletion G lam0 x)))
      fun k s hs ↦ by
        have hle_k := (((hpkg k).2.2.2.1 s hs.1).1.le_tsum x (fun y _ ↦ (hpkg k).1 s hs.1 y)).trans
          (ha_le s hs k)
        have hp0 := spatialRecDepletion_nonneg hG (h0 1) x
        have hloss_le : ((k : ℕ) : ℝ) ^ 2 * spatialRecDepletion G lam0 x *
            spatialRecSeq G lam0 s k x ≤ spatialRecDepletion G lam0 x * (((k : ℕ) : ℝ) ^ 2 * a k) :=
          calc ((k : ℕ) : ℝ) ^ 2 * spatialRecDepletion G lam0 x * spatialRecSeq G lam0 s k x
              ≤ ((k : ℕ) : ℝ) ^ 2 * spatialRecDepletion G lam0 x * a k := by gcongr
            _ = spatialRecDepletion G lam0 x * (((k : ℕ) : ℝ) ^ 2 * a k) := by ring
        calc ‖f' k s‖
            ≤ ‖((k : ℕ) : ℝ) * spatialCoagGain G (spatialRecSeq G lam0) s k x‖ +
                ‖((k : ℕ) : ℝ) ^ 2 * spatialRecDepletion G lam0 x *
                  spatialRecSeq G lam0 s k x‖ := norm_sub_le _ _
          _ = ((k : ℕ) : ℝ) * spatialCoagGain G (spatialRecSeq G lam0) s k x +
                ((k : ℕ) : ℝ) ^ 2 * spatialRecDepletion G lam0 x * spatialRecSeq G lam0 s k x := by
              rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (hgain_nn k s hs.1)),
                Real.norm_of_nonneg (mul_nonneg (mul_nonneg (by positivity) hp0)
                  ((hpkg k).1 s hs.1 x))]
          _ ≤ B * b k + spatialRecDepletion G lam0 x * (((k : ℕ) : ℝ) ^ 2 * a k) :=
              add_le_add (hgain_le k s hs) hloss_le
  have hder_all : HasDerivWithinAt (fun s ↦ localMoment (spatialRecSeq G lam0) 1 x s)
      (∑' k : ℕ+, f' k t) (Icc 0 T₀) t := by
    refine hasDerivWithinAt_Icc_of_tendstoUniformlyOn ht hf'_unif.tendstoUniformlyOn
      (Eventually.of_forall fun F s hs ↦ HasDerivWithinAt.fun_sum fun k _ ↦ ?_)
      fun s hs ↦ (hloc_unif 1 x).hasSum hs
    have hdk : HasDerivWithinAt (fun r ↦ spatialRecSeq G lam0 r k x)
        (spatialCoagGain G (spatialRecSeq G lam0) s k x -
          ((k : ℕ) : ℝ) * spatialRecDepletion G lam0 x * spatialRecSeq G lam0 s k x)
        (Icc 0 T₀) s :=
      ((hpkg k).2.2.2.2.2 s hs.1 x).mono Icc_subset_Ici_self
    simpa [f', mul_sub, mul_assoc, pow_two] using hdk.const_mul ((k : ℕ) : ℝ)
  refine hder_all.congr_deriv ?_
  have hm2x_sum : Summable fun j : ℕ+ ↦ ((j : ℕ) : ℝ) ^ 2 * spatialRecSeq G lam0 t j x :=
    ((hloc_unif 2 x).hasSum ht).summable
  have hm1_sum (y : S) : Summable fun l : ℕ+ ↦ ((l : ℕ) : ℝ) * spatialRecSeq G lam0 t l y := by
    simpa using ((hloc_unif 1 y).hasSum ht).summable
  have hGy_sum : Summable fun y : S ↦ G x y * localMoment (spatialRecSeq G lam0) 1 y t :=
    ((hglob_sum 1 t ht).mul_left B).of_nonneg_of_le
      (fun y ↦ mul_nonneg (hG.nonneg x y) (localMoment_nonneg fun l ↦ (hpkg l).1 t ht.1 y))
      (fun y ↦ mul_le_mul_of_nonneg_right (hG.le x y)
        (localMoment_nonneg fun l ↦ (hpkg l).1 t ht.1 y))
  have hg_fac (j : ℕ+) (y : S) :
      (∑' l : ℕ+, ((j : ℕ) : ℝ) ^ 2 * ((l : ℕ) : ℝ) * G x y * spatialRecSeq G lam0 t j x *
          spatialRecSeq G lam0 t l y) =
        (((j : ℕ) : ℝ) ^ 2 * spatialRecSeq G lam0 t j x) *
          (G x y * localMoment (spatialRecSeq G lam0) 1 y t) := by
    rw [localMoment_def]; simp only [pow_one]
    calc (∑' l : ℕ+, ((j : ℕ) : ℝ) ^ 2 * ((l : ℕ) : ℝ) * G x y *
          spatialRecSeq G lam0 t j x * spatialRecSeq G lam0 t l y)
        = ∑' l : ℕ+, (((j : ℕ) : ℝ) ^ 2 * spatialRecSeq G lam0 t j x * G x y) *
            (((l : ℕ) : ℝ) * spatialRecSeq G lam0 t l y) := tsum_congr fun l ↦ by ring
      _ = (((j : ℕ) : ℝ) ^ 2 * spatialRecSeq G lam0 t j x * G x y) *
            ∑' l : ℕ+, ((l : ℕ) : ℝ) * spatialRecSeq G lam0 t l y := (hm1_sum y).tsum_mul_left _
      _ = _ := by ring
  have hq_sum (j : ℕ+) : Summable fun q : S × ℕ+ ↦
      ((j : ℕ) : ℝ) ^ 2 * ((q.2 : ℕ) : ℝ) * G x q.1 * spatialRecSeq G lam0 t j x *
        spatialRecSeq G lam0 t q.2 q.1 := by
    refine (summable_prod_of_nonneg fun q : S × ℕ+ ↦ mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
      (by positivity) (by positivity)) (hG.nonneg x q.1)) ((hpkg j).1 t ht.1 x))
      ((hpkg q.2).1 t ht.1 q.1)).2
      ⟨fun y ↦ ((hm1_sum y).mul_left
        (((j : ℕ) : ℝ) ^ 2 * G x y * spatialRecSeq G lam0 t j x)).congr (fun l ↦ by ring), ?_⟩
    simp_rw [hg_fac]; exact hGy_sum.mul_left _
  have h1_j (j : ℕ+) : (∑' q : S × ℕ+, ((j : ℕ) : ℝ) ^ 2 * ((q.2 : ℕ) : ℝ) * G x q.1 *
      spatialRecSeq G lam0 t j x * spatialRecSeq G lam0 t q.2 q.1) =
      (((j : ℕ) : ℝ) ^ 2 * spatialRecSeq G lam0 t j x) *
        ∑' y : S, G x y * localMoment (spatialRecSeq G lam0) 1 y t := by
    rw [(hq_sum j).tsum_prod' (fun y ↦ (hq_sum j).prod_factor y)]
    simp_rw [hg_fac, hGy_sum.tsum_mul_left]
  let gBig : ℕ+ × S × ℕ+ → ℝ := fun p ↦
    ((p.1 : ℕ) : ℝ) ^ 2 * ((p.2.2 : ℕ) : ℝ) * G x p.2.1 * spatialRecSeq G lam0 t p.1 x *
      spatialRecSeq G lam0 t p.2.2 p.2.1
  have hg_sum : Summable gBig := by
    refine (summable_prod_of_nonneg (f := gBig) fun p ↦
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (by positivity))
        (hG.nonneg x p.2.1)) ((hpkg p.1).1 t ht.1 x)) ((hpkg p.2.2).1 t ht.1 p.2.1)).2
      ⟨hq_sum, ?_⟩
    dsimp [gBig]; simp_rw [h1_j]; exact hm2x_sum.mul_right _
  have htsum_g : (∑' p : ℕ+ × S × ℕ+, gBig p) =
      localMoment (spatialRecSeq G lam0) 2 x t *
        ∑' y : S, G x y * localMoment (spatialRecSeq G lam0) 1 y t := by
    rw [hg_sum.tsum_prod' (fun j ↦ hg_sum.prod_factor j)]
    dsimp [gBig]; simp_rw [h1_j, hm2x_sum.tsum_mul_right, ← localMoment_def]
  let eProd : (ℕ+ × S × ℕ+) ≃ ↥{r : S × (ℕ+ × ℕ+) | r.2.2 < r.2.1} :=
    ⟨fun p ↦ ⟨(p.2.1, (p.1 + p.2.2, p.1)), PNat.lt_add_right p.1 p.2.2⟩,
     fun r ↦ ⟨r.1.2.2, r.1.1, r.1.2.1 - r.1.2.2⟩,
     fun p ↦ Prod.ext rfl (Prod.ext rfl (by dsimp only; rw [add_comm p.1 p.2.2, PNat.add_sub])),
     fun r ↦ Subtype.ext (Prod.ext rfl (Prod.ext (PNat.add_sub_of_lt r.2) rfl))⟩
  let F : (ℕ+ × ℕ+) → S → ℝ := fun q y ↦
    if q.2 < q.1 then ((q.2 : ℕ) : ℝ) ^ 2 * (((q.1 - q.2 : ℕ+) : ℕ) : ℝ) * G x y *
      spatialRecSeq G lam0 t q.2 x * spatialRecSeq G lam0 t (q.1 - q.2) y else 0
  have hF_ind : (fun p : S × (ℕ+ × ℕ+) ↦ F p.2 p.1) =
      ({r : S × (ℕ+ × ℕ+) | r.2.2 < r.2.1}).indicator (fun r ↦ F r.2 r.1) := by
    ext p; by_cases hp : p.2.2 < p.2.1 <;> simp [Set.indicator, hp, F]
  have hF_sub : Summable fun r : ↥{r : S × (ℕ+ × ℕ+) | r.2.2 < r.2.1} ↦ F r.1.2 r.1.1 :=
    ((Equiv.summable_iff eProd.symm).2 hg_sum).congr fun r ↦ by
      have hr : r.1.2.2 < r.1.2.1 := r.2
      dsimp [gBig, F, eProd]; simp [hr]
  have hF_sum : Summable fun p : S × (ℕ+ × ℕ+) ↦ F p.2 p.1 := by
    rw [hF_ind, ← summable_subtype_iff_indicator]; exact hF_sub
  let e2 : (ℕ+ × (ℕ+ × S)) ≃ (S × (ℕ+ × ℕ+)) :=
    ⟨fun p ↦ (p.2.2, (p.1, p.2.1)), fun q ↦ (q.2.1, (q.2.2, q.1)), fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hF_k2 : Summable fun p : ℕ+ × (ℕ+ × S) ↦ F (p.1, p.2.1) p.2.2 :=
    (Equiv.summable_iff e2).2 hF_sum
  have hgain_tsum : (∑' k : ℕ+, ((k : ℕ) : ℝ) * spatialCoagGain G (spatialRecSeq G lam0) t k x) =
      localMoment (spatialRecSeq G lam0) 2 x t *
        ∑' y : S, G x y * localMoment (spatialRecSeq G lam0) 1 y t := by
    have heq_sub :
        (∑' r : ↥{r : S × (ℕ+ × ℕ+) | r.2.2 < r.2.1}, gBig (eProd.symm r)) =
          ∑' p : S × (ℕ+ × ℕ+), F p.2 p.1 := by
      have h1 : (∑' r : ↥{r : S × (ℕ+ × ℕ+) | r.2.2 < r.2.1}, gBig (eProd.symm r)) =
          ∑' r : ↥{r : S × (ℕ+ × ℕ+) | r.2.2 < r.2.1}, F r.1.2 r.1.1 :=
        tsum_congr fun r ↦ by
          have hr : r.1.2.2 < r.1.2.1 := r.2
          dsimp [gBig, F, eProd]; simp [hr]
      rw [h1, hF_ind, tsum_subtype {r : S × (ℕ+ × ℕ+) | r.2.2 < r.2.1} (fun r ↦ F r.2 r.1)]
    have heq_e2 : (∑' p : S × (ℕ+ × ℕ+), F p.2 p.1) =
        ∑' p : ℕ+ × (ℕ+ × S), F (p.1, p.2.1) p.2.2 :=
      (Equiv.tsum_eq e2 (fun p ↦ F p.2 p.1)).symm
    rw [← htsum_g, ← Equiv.tsum_eq eProd.symm, heq_sub, heq_e2,
      hF_k2.tsum_prod' (fun k ↦ hF_k2.prod_factor k)]
    refine tsum_congr fun k ↦ ?_
    have hfk := hF_k2.prod_factor k
    rw [hfk.tsum_prod' (fun j ↦ hfk.prod_factor j)]
    have hj_fin : (∑' j : ℕ+, ∑' y : S, F (k, j) y) =
        ∑ j ∈ Finset.Ico (1 : ℕ+) k, ∑' y : S, F (k, j) y :=
      tsum_eq_sum fun j hj ↦ by
        rw [Finset.mem_Ico] at hj; have hnot : ¬ j < k := fun h ↦ hj ⟨one_le, h⟩; simp [F, hnot]
    rw [hj_fin, spatialRecSeq_gain_eq hG h0 hmono hM10 ht.1 k x, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Ico] at hj
    have hk0 : ((k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 k.ne_zero
    have hsy : Summable fun y : S ↦ G x y * spatialRecSeq G lam0 t (k - j) y :=
      (((hpkg (k - j)).2.2.2.1 t ht.1).1.mul_left B).of_nonneg_of_le
        (fun y ↦ mul_nonneg (hG.nonneg x y) ((hpkg _).1 t ht.1 y))
        (fun y ↦ mul_le_mul_of_nonneg_right (hG.le x y) ((hpkg _).1 t ht.1 y))
    have hterm : (∑' y : S, F (k, j) y) = ((j : ℕ) : ℝ) ^ 2 * (((k - j : ℕ+) : ℕ) : ℝ) *
        spatialRecSeq G lam0 t j x * ∑' y : S, G x y * spatialRecSeq G lam0 t (k - j) y := by
      rw [← hsy.tsum_mul_left]; refine tsum_congr fun y ↦ ?_; simp only [F, hj.2, ↓reduceIte]; ring
    rw [hterm]; field_simp
  have hf'1_sum : Summable fun k : ℕ+ ↦
      ((k : ℕ) : ℝ) * spatialCoagGain G (spatialRecSeq G lam0) t k x :=
    (hb_sum.mul_left B).of_nonneg_of_le (fun k ↦ mul_nonneg (by positivity) (hgain_nn k t ht.1))
      (fun k ↦ hgain_le k t ht)
  have hf'2_sum : Summable fun k : ℕ+ ↦
      ((k : ℕ) : ℝ) ^ 2 * spatialRecDepletion G lam0 x * spatialRecSeq G lam0 t k x :=
    (hm2x_sum.mul_right (spatialRecDepletion G lam0 x)).congr fun k ↦ by ring
  have hloss_tsum : (∑' k : ℕ+, ((k : ℕ) : ℝ) ^ 2 * spatialRecDepletion G lam0 x *
        spatialRecSeq G lam0 t k x) =
      localMoment (spatialRecSeq G lam0) 2 x t * ∑' y : S, G x y * lam0 1 y := by
    rw [← spatialRecDepletion_def]
    calc (∑' k : ℕ+, ((k : ℕ) : ℝ) ^ 2 * spatialRecDepletion G lam0 x *
          spatialRecSeq G lam0 t k x)
        = ∑' k : ℕ+, (((k : ℕ) : ℝ) ^ 2 * spatialRecSeq G lam0 t k x) *
            spatialRecDepletion G lam0 x := tsum_congr fun k ↦ by ring
      _ = (∑' k : ℕ+, ((k : ℕ) : ℝ) ^ 2 * spatialRecSeq G lam0 t k x) *
            spatialRecDepletion G lam0 x := hm2x_sum.tsum_mul_right _
      _ = _ := by rw [← localMoment_def]
  have hGy0_sum : Summable fun y : S ↦ G x y * lam0 1 y :=
    (hM10.summable.mul_left B).of_nonneg_of_le (fun y ↦ mul_nonneg (hG.nonneg x y) (h0 1 y))
      (fun y ↦ mul_le_mul_of_nonneg_right (hG.le x y) (h0 1 y))
  rw [hf'1_sum.tsum_sub hf'2_sum, hgain_tsum, hloss_tsum, ← mul_sub, ← hGy_sum.tsum_sub hGy0_sum]
  congr 1; exact tsum_congr fun y ↦ by ring

private lemma spatialRecSeq_m1_eq_of_majorant {G : S → S → ℝ} {B : ℝ}
    (hG : IsBoundedNonnegKernel G B) {lam0 : ℕ+ → S → ℝ} {M10 : ℝ}
    (h0 : ∀ i x, 0 ≤ lam0 i x) (hmono : ∀ i x, 2 ≤ i → lam0 i x = 0)
    (hM10 : HasSum (lam0 1) M10) {T₀ : ℝ} (hT₀ : 0 ≤ T₀) {a : ℕ+ → ℝ} (ha0 : ∀ k, 0 ≤ a k)
    (ha_pow : ∀ m : ℕ, Summable fun k : ℕ+ ↦ ((k : ℕ) : ℝ) ^ m * a k)
    (ha_le : ∀ t ∈ Icc 0 T₀, ∀ k, ∑' x : S, spatialRecSeq G lam0 t k x ≤ a k) :
    ∀ t ∈ Icc 0 T₀, ∀ x, localMoment (spatialRecSeq G lam0) 1 x t = lam0 1 x := by
  intro t ht x
  have : Nonempty S := ⟨x⟩
  have hpkg (k : ℕ+) := spatialRecSeq_inductive_package hG h0 hmono hM10 (k : ℕ) k.pos k rfl
  have hloc_unif (m : ℕ) (y : S) :=
    spatialRecSeq_loc_unif hG h0 hmono hM10 ha_pow ha_le m y
  have hloc_cont (m : ℕ) (y : S) :
      ContinuousOn (fun s ↦ localMoment (spatialRecSeq G lam0) m y s) (Icc 0 T₀) :=
    (hloc_unif m y).tendstoUniformlyOn.continuousOn
      (.of_forall fun F ↦ continuousOn_finsetSum F fun k _ ↦
        continuousOn_const.mul (((hpkg k).2.2.1 y).mono fun _ h ↦ h.1))
  have hglob_sum (m : ℕ) (s : ℝ) (hs : s ∈ Icc 0 T₀) :=
    spatialRecSeq_glob_sum hG h0 hmono hM10 ha_pow ha_le m hs
  have hglob_unif (m : ℕ) :=
    spatialRecSeq_glob_unif hG h0 hmono hM10 hT₀ ha0 ha_pow ha_le m
  have hB0 : 0 ≤ B := hG.nonneg_bound
  let f : S → ℝ → ℝ := fun y s ↦ localMoment (spatialRecSeq G lam0) 1 y s - lam0 1 y
  have hf0 (y : S) : f y 0 = 0 := by
    have hsum0 : (∑' k : ℕ+, ((k : ℕ) : ℝ) * lam0 k y) = lam0 1 y := by
      rw [tsum_eq_single (1 : ℕ+)]
      · simp
      · intro k hk
        have hk2 : 2 ≤ k := by
          obtain ⟨n, hn⟩ := k; change 2 ≤ n; have : n ≠ 1 := fun h ↦ hk (Subtype.ext h); omega
        simp [hmono k y hk2]
    simp [f, localMoment_def, spatialRecSeq_zero_time, hsum0]
  let Δ : ℝ → ℝ := fun s ↦ ∑' y : S, |f y s|
  have hf_sum (s : ℝ) (hs : s ∈ Icc 0 T₀) : Summable fun y : S ↦ |f y s| :=
    ((hglob_sum 1 s hs).add hM10.summable).of_nonneg_of_le (fun _ ↦ abs_nonneg _)
      fun y ↦ (abs_sub _ _).trans (add_le_add
        (abs_of_nonneg (localMoment_nonneg fun k ↦ (hpkg k).1 s hs.1 y)).le
        (abs_of_nonneg (h0 1 y)).le)
  have hΔ_unif : HasSumUniformlyOn (fun y s ↦ |f y s|) Δ (Icc 0 T₀) := by
    have hlam0_unif : HasSumUniformlyOn (fun y (_ : ℝ) ↦ lam0 1 y) (fun _ ↦ M10) (Icc 0 T₀) :=
      (HasSumUniformlyOn.of_norm_le_summable (s := Icc 0 T₀) hM10.summable fun y _ _ ↦ by
        rw [Real.norm_of_nonneg (h0 1 y)]).congr_right fun _ _ ↦ hM10.tsum_eq
    have hg_unif : HasSumUniformlyOn
        (fun y s ↦ localMoment (spatialRecSeq G lam0) 1 y s + lam0 1 y)
        (fun s ↦ globalMoment (spatialRecSeq G lam0) 1 s + M10) (Icc 0 T₀) :=
      (hglob_unif 1).add hlam0_unif
    refine (hasSumUniformlyOn_of_nonneg_le (s := Icc 0 T₀) zero_le_one (fun _ _ _ ↦ abs_nonneg _)
      (fun y s hs ↦ by
        rw [one_mul]
        exact (abs_sub _ _).trans (add_le_add
          (abs_of_nonneg (localMoment_nonneg fun k ↦ (hpkg k).1 s hs.1 y)).le
          (abs_of_nonneg (h0 1 y)).le))
      (hg_unif.congr_right fun s hs ↦ by
        change globalMoment (spatialRecSeq G lam0) 1 s + M10 =
          ∑' i : S, (localMoment (spatialRecSeq G lam0) 1 i s + lam0 1 i)
        rw [globalMoment_def, ← hM10.tsum_eq,
          ((hglob_sum 1 s hs).tsum_add hM10.summable).symm])).congr_right fun _ _ ↦ rfl
  have hΔ_cont : ContinuousOn Δ (Icc 0 T₀) :=
    hΔ_unif.tendstoUniformlyOn.continuousOn
      (.of_forall fun F ↦ continuousOn_finsetSum F fun y _ ↦
        ((hloc_cont 1 y).sub continuousOn_const).abs)
  have hRHS_cont (z : S) : ContinuousOn
      (fun s ↦ localMoment (spatialRecSeq G lam0) 2 z s * ∑' y : S, G z y * f y s) (Icc 0 T₀) := by
    have hG1 : HasSumUniformlyOn (fun y s ↦ G z y * localMoment (spatialRecSeq G lam0) 1 y s)
        (fun s ↦ ∑' y : S, G z y * localMoment (spatialRecSeq G lam0) 1 y s) (Icc 0 T₀) :=
      hasSumUniformlyOn_of_nonneg_le hB0
        (fun y s hs ↦ mul_nonneg (hG.nonneg z y) (localMoment_nonneg fun k ↦ (hpkg k).1 s hs.1 y))
        (fun y s hs ↦ mul_le_mul_of_nonneg_right (hG.le z y)
          (localMoment_nonneg fun k ↦ (hpkg k).1 s hs.1 y))
        (hglob_unif 1)
    have hsum_1 (s : ℝ) (hs : s ∈ Icc 0 T₀) :
        Summable fun y : S ↦ G z y * localMoment (spatialRecSeq G lam0) 1 y s :=
      ((hglob_sum 1 s hs).mul_left B).of_nonneg_of_le
        (fun y ↦ mul_nonneg (hG.nonneg z y) (localMoment_nonneg fun k ↦ (hpkg k).1 s hs.1 y))
        (fun y ↦ mul_le_mul_of_nonneg_right (hG.le z y)
          (localMoment_nonneg fun k ↦ (hpkg k).1 s hs.1 y))
    have hsum_0 : Summable fun y : S ↦ G z y * lam0 1 y :=
      (hM10.summable.mul_left B).of_nonneg_of_le (fun y ↦ mul_nonneg (hG.nonneg z y) (h0 1 y))
        (fun y ↦ mul_le_mul_of_nonneg_right (hG.le z y) (h0 1 y))
    have hGc : ContinuousOn (fun s ↦ ∑' y : S, G z y * localMoment (spatialRecSeq G lam0) 1 y s)
        (Icc 0 T₀) :=
      hG1.tendstoUniformlyOn.continuousOn
        (.of_forall fun F ↦ continuousOn_finsetSum F fun y _ ↦
          continuousOn_const.mul (hloc_cont 1 y))
    exact (hloc_cont 2 z).mul
      ((hGc.sub (continuousOn_const (c := ∑' y : S, G z y * lam0 1 y))).congr fun s hs ↦ by
        change (∑' y : S, G z y * f y s) =
          (∑' y : S, G z y * localMoment (spatialRecSeq G lam0) 1 y s) -
            ∑' y : S, G z y * lam0 1 y
        rw [← (hsum_1 s hs).tsum_sub hsum_0]
        exact tsum_congr fun y ↦ by simp only [f]; ring)
  let C₂ : ℝ := ∑' k : ℕ+, ((k : ℕ) : ℝ) ^ 2 * a k
  have hC₂_nn : 0 ≤ C₂ := tsum_nonneg fun k ↦ mul_nonneg (by positivity) (ha0 k)
  have hm2_le (s : ℝ) (hs : s ∈ Icc 0 T₀) : globalMoment (spatialRecSeq G lam0) 2 s ≤ C₂ := by
    let g2 : ℕ+ → S → ℝ := fun k y ↦ ((k : ℕ) : ℝ) ^ 2 * spatialRecSeq G lam0 s k y
    have hnn_k (k : ℕ+) (y : S) : 0 ≤ g2 k y :=
      mul_nonneg (by positivity) ((hpkg k).1 s hs.1 y)
    have hsum_k (k : ℕ+) : Summable (g2 k) :=
      ((hpkg k).2.2.2.1 s hs.1).1.mul_left (((k : ℕ) : ℝ) ^ 2)
    have hsum_tsum : Summable fun k : ℕ+ ↦ ∑' y : S, g2 k y :=
      (ha_pow 2).of_nonneg_of_le (fun k ↦ tsum_nonneg (hnn_k k)) fun k ↦ by
        dsimp [g2]
        rw [((hpkg k).2.2.2.1 s hs.1).1.tsum_mul_left]
        exact mul_le_mul_of_nonneg_left (ha_le s hs k) (by positivity)
    have hprod := (summable_prod_of_nonneg (fun p : ℕ+ × S ↦ hnn_k p.1 p.2)).2 ⟨hsum_k, hsum_tsum⟩
    have hswap : (∑' x : S, ∑' i : ℕ+, g2 i x) = ∑' k : ℕ+, ∑' y : S, g2 k y := by
      have h1 : (∑' x : S, ∑' i : ℕ+, g2 i x) = ∑' p : S × ℕ+, g2 p.2 p.1 :=
        ((hprod.prod_symm).tsum_prod' (f := fun p : S × ℕ+ ↦ g2 p.2 p.1)
          (fun y ↦ ((hloc_unif 2 y).hasSum hs).summable)).symm
      have h2 : (∑' p : S × ℕ+, g2 p.2 p.1) = ∑' p : ℕ+ × S, g2 p.1 p.2 :=
        Equiv.tsum_eq (Equiv.prodComm S ℕ+) (fun p : ℕ+ × S ↦ g2 p.1 p.2)
      rw [h1, h2, hprod.tsum_prod' hsum_k]
    simp_rw [globalMoment_def, localMoment_def]
    change (∑' x : S, ∑' i : ℕ+, g2 i x) ≤ C₂
    rw [hswap]
    refine hsum_tsum.tsum_le_tsum (fun k ↦ ?_) (ha_pow 2)
    dsimp only [g2]
    rw [((hpkg k).2.2.2.1 s hs.1).1.tsum_mul_left]
    exact mul_le_mul_of_nonneg_left (ha_le s hs k) (by positivity)
  have hΔ_gron : ∀ s ∈ Icc 0 T₀, Δ s ≤ 0 + (B * C₂) * ∫ r in (0 : ℝ)..s, Δ r := by
    intro s hs
    have hF_le (F : Finset S) : ∑ z ∈ F, |f z s| ≤ (B * C₂) * ∫ r in (0 : ℝ)..s, Δ r := by
      have hfz_le (z : S) :
          |f z s| ≤ ∫ r in (0 : ℝ)..s, localMoment (spatialRecSeq G lam0) 2 z r * (B * Δ r) := by
        have hcont_fz : ContinuousOn (f z) (Icc 0 s) :=
          ((hloc_cont 1 z).sub continuousOn_const).mono (Icc_subset_Icc_right hs.2)
        have hder_fz : ∀ r ∈ Ioo 0 s, HasDerivWithinAt (f z)
            (localMoment (spatialRecSeq G lam0) 2 z r * ∑' y : S, G z y * f y r) (Ioi r) r :=
          fun r hr ↦ (((spatialRecSeq_m1_deriv hG h0 hmono hM10 ha0 ha_pow ha_le z
            ⟨hr.1.le, hr.2.le.trans hs.2⟩).hasDerivAt
            (Icc_mem_nhds hr.1 (hr.2.trans_le hs.2))).sub_const (lam0 1 z)).hasDerivWithinAt
        have hint_eq := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hs.1 hcont_fz
          hder_fz (((hRHS_cont z).mono (Icc_subset_Icc_right hs.2)).intervalIntegrable_of_Icc hs.1)
        rw [hf0 z, sub_zero] at hint_eq
        rw [← hint_eq, ← Real.norm_eq_abs]
        refine intervalIntegral.norm_integral_le_of_norm_le (μ := volume) hs.1
          (.of_forall fun r hr ↦ ?_)
          (((hloc_cont 2 z).mono (Icc_subset_Icc_right hs.2)).mul
            (continuousOn_const.mul (hΔ_cont.mono (Icc_subset_Icc_right hs.2)))
            |>.intervalIntegrable_of_Icc hs.1)
        have hr0 : r ∈ Icc 0 T₀ := ⟨hr.1.le, hr.2.trans hs.2⟩
        rw [Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (localMoment_nonneg fun k ↦ (hpkg k).1 r hr0.1 z)]
        refine mul_le_mul_of_nonneg_left ?_ (localMoment_nonneg fun k ↦ (hpkg k).1 r hr0.1 z)
        have hsum_abs : Summable fun y : S ↦ ‖G z y * f y r‖ :=
          ((hf_sum r hr0).mul_left B).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun y ↦ by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hG.nonneg z y)]
            exact mul_le_mul_of_nonneg_right (hG.le z y) (abs_nonneg _)
        refine (norm_tsum_le_tsum_norm hsum_abs).trans ?_
        rw [← (hf_sum r hr0).tsum_mul_left B]
        exact hsum_abs.tsum_le_tsum (fun y ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hG.nonneg z y)]
          exact mul_le_mul_of_nonneg_right (hG.le z y) (abs_nonneg _))
          ((hf_sum r hr0).mul_left B)
      have hF_sum : ∑ z ∈ F, |f z s| ≤
          ∫ r in (0 : ℝ)..s, ∑ z ∈ F, localMoment (spatialRecSeq G lam0) 2 z r * (B * Δ r) :=
        (Finset.sum_le_sum fun z _ ↦ hfz_le z).trans_eq
          (intervalIntegral.integral_finsetSum fun z _ ↦
            (((hloc_cont 2 z).mono (Icc_subset_Icc_right hs.2)).mul
              (continuousOn_const.mul (hΔ_cont.mono (Icc_subset_Icc_right hs.2)))
              |>.intervalIntegrable_of_Icc hs.1)).symm
      refine hF_sum.trans (intervalIntegral.integral_mono_on hs.1
        ((continuousOn_finsetSum _ fun z _ ↦
          ((hloc_cont 2 z).mono (Icc_subset_Icc_right hs.2)).mul
            (continuousOn_const.mul (hΔ_cont.mono (Icc_subset_Icc_right hs.2))))
          |>.intervalIntegrable_of_Icc hs.1)
        ((continuousOn_const.mul (hΔ_cont.mono (Icc_subset_Icc_right hs.2)))
          |>.intervalIntegrable_of_Icc hs.1) fun r hr ↦ ?_) |>.trans_eq
          (intervalIntegral.integral_const_mul _ _)
      have hr0 : r ∈ Icc 0 T₀ := ⟨hr.1, hr.2.trans hs.2⟩
      rw [← Finset.sum_mul]
      have hΔ0 : 0 ≤ Δ r := tsum_nonneg fun _ ↦ abs_nonneg _
      have hF_le_C2 : ∑ z ∈ F, localMoment (spatialRecSeq G lam0) 2 z r ≤ C₂ :=
        ((hglob_sum 2 r hr0).sum_le_tsum F fun z _ ↦
          localMoment_nonneg fun k ↦ (hpkg k).1 r hr0.1 z).trans (hm2_le r hr0)
      calc (∑ z ∈ F, localMoment (spatialRecSeq G lam0) 2 z r) * (B * Δ r)
          ≤ C₂ * (B * Δ r) := mul_le_mul_of_nonneg_right hF_le_C2 (mul_nonneg hB0 hΔ0)
        _ = B * C₂ * Δ r := by ring
    rw [zero_add]
    exact Real.tsum_le_of_sum_le (fun _ ↦ abs_nonneg _) hF_le
  have hΔ_zero : Δ t = 0 := by
    have hgr := TauCeti.le_mul_exp_of_le_add_mul_integral hΔ_cont
      (mul_nonneg hB0 hC₂_nn) hΔ_gron t ht
    rw [zero_mul] at hgr
    exact le_antisymm hgr (tsum_nonneg fun _ ↦ abs_nonneg _)
  have hfx : |f x t| = 0 := le_antisymm
    (((hf_sum t ht).le_tsum x fun _ _ ↦ abs_nonneg _).trans_eq hΔ_zero) (abs_nonneg _)
  exact sub_eq_zero.1 (abs_eq_zero.1 hfx)

lemma spatialRecSeq_sol_of_majorant {G : S → S → ℝ} {B : ℝ}
    (hG : IsBoundedNonnegKernel G B) {lam0 : ℕ+ → S → ℝ} {M10 : ℝ}
    (h0 : ∀ i x, 0 ≤ lam0 i x) (hmono : ∀ i x, 2 ≤ i → lam0 i x = 0)
    (hM10 : HasSum (lam0 1) M10) {T₀ : ℝ} (hT₀ : 0 ≤ T₀) {a : ℕ+ → ℝ} (ha0 : ∀ k, 0 ≤ a k)
    (ha_pow : ∀ m : ℕ, Summable fun k : ℕ+ ↦ ((k : ℕ) : ℝ) ^ m * a k)
    (ha_le : ∀ t ∈ Icc 0 T₀, ∀ k, ∑' x : S, spatialRecSeq G lam0 t k x ≤ a k) :
    (∀ m : ℕ, HasSumUniformlyOn (fun x t ↦ localMoment (spatialRecSeq G lam0) m x t)
      (fun t ↦ globalMoment (spatialRecSeq G lam0) m t) (Icc 0 T₀)) ∧
    (IsSpatialCoagSol G (spatialRecSeq G lam0) T₀) ∧
    (HasUniformFirstMomentControl G (spatialRecSeq G lam0) T₀) ∧
    (HasUniformSecondMomentControl G (spatialRecSeq G lam0) T₀) := by
  have hpkg (k : ℕ+) := spatialRecSeq_inductive_package hG h0 hmono hM10 (k : ℕ) k.pos k rfl
  have hloc_unif (m : ℕ) (x : S) :=
    spatialRecSeq_loc_unif hG h0 hmono hM10 ha_pow ha_le m x
  have hglob_sum (m : ℕ) (t : ℝ) (ht : t ∈ Icc 0 T₀) :=
    spatialRecSeq_glob_sum hG h0 hmono hM10 ha_pow ha_le m ht
  have hglob_unif (m : ℕ) :=
    spatialRecSeq_glob_unif hG h0 hmono hM10 hT₀ ha0 ha_pow ha_le m
  have hm1_eq := spatialRecSeq_m1_eq_of_majorant hG h0 hmono hM10 hT₀ ha0 ha_pow ha_le
  have hsol : IsSpatialCoagSol G (spatialRecSeq G lam0) T₀ := by
    refine ⟨fun t ht i x ↦ (hpkg i).1 t ht.1 x, fun t ht i x ↦ ?_,
      fun t ht x y ↦ ?_, fun t ht x ↦ ?_, fun t ht i x ↦ ?_⟩
    · exact (spatialCoagGain_summable_and_eq hG (fun j _ z ↦ (hpkg j).1 t ht.1 z)
        (fun j _ ↦ ((hpkg j).2.2.2.1 t ht.1).1) x).1
    · have hm1 := ((hloc_unif 1 y).hasSum ⟨ht.1, ht.2.le⟩).summable
      simpa only [pow_one, mul_assoc] using (hm1.mul_left (G x y)).congr fun j ↦ by ring
    · have hm1_eq' (y : S) :
          (∑' j : ℕ+, ((j : ℕ) : ℝ) * G x y * spatialRecSeq G lam0 t j y) =
            G x y * lam0 1 y := by
        have hm1 := ((hloc_unif 1 y).hasSum ⟨ht.1, ht.2.le⟩).summable
        have heq : (∑' j : ℕ+, ((j : ℕ) : ℝ) * G x y * spatialRecSeq G lam0 t j y) =
            G x y * localMoment (spatialRecSeq G lam0) 1 y t := by
          rw [localMoment_def]
          have hcongr : (∑' j : ℕ+, ((j : ℕ) : ℝ) * G x y * spatialRecSeq G lam0 t j y) =
              ∑' j : ℕ+, G x y * (((j : ℕ) : ℝ) ^ 1 * spatialRecSeq G lam0 t j y) :=
            tsum_congr fun j ↦ by simp only [pow_one]; ring
          rw [hcongr, hm1.tsum_mul_left (G x y)]
        rw [heq, hm1_eq t ⟨ht.1, ht.2.le⟩ y]
      simp_rw [hm1_eq']
      have : Nonempty S := ⟨x⟩
      exact (hM10.summable.mul_left B).of_nonneg_of_le (fun y ↦ mul_nonneg (hG.nonneg x y) (h0 1 y))
        (fun y ↦ mul_le_mul_of_nonneg_right (hG.le x y) (h0 1 y))
    · have hd : HasDerivWithinAt (fun s ↦ spatialRecSeq G lam0 s i x)
          (spatialCoagGain G (spatialRecSeq G lam0) t i x -
            ((i : ℕ) : ℝ) * spatialRecDepletion G lam0 x * spatialRecSeq G lam0 t i x)
          (Ico 0 T₀) t :=
        ((hpkg i).2.2.2.2.2 t ht.1 x).mono Ico_subset_Ici_self
      refine hd.congr_deriv ?_
      rw [spatialCoagRHS_def, spatialCoagLoss_def, spatialRecDepletion_def]
      have hsum_y : (∑' y : S, ∑' j : ℕ+, ((j : ℕ) : ℝ) * G x y * spatialRecSeq G lam0 t j y) =
          ∑' y : S, G x y * lam0 1 y := by
        refine tsum_congr fun y ↦ ?_
        have hm1 := ((hloc_unif 1 y).hasSum ⟨ht.1, ht.2.le⟩).summable
        have heq : (∑' j : ℕ+, ((j : ℕ) : ℝ) * G x y * spatialRecSeq G lam0 t j y) =
            G x y * localMoment (spatialRecSeq G lam0) 1 y t := by
          rw [localMoment_def]
          have hcongr : (∑' j : ℕ+, ((j : ℕ) : ℝ) * G x y * spatialRecSeq G lam0 t j y) =
              ∑' j : ℕ+, G x y * (((j : ℕ) : ℝ) ^ 1 * spatialRecSeq G lam0 t j y) :=
            tsum_congr fun j ↦ by simp only [pow_one]; ring
          rw [hcongr, hm1.tsum_mul_left (G x y)]
        rw [heq, hm1_eq t ⟨ht.1, ht.2.le⟩ y]
      rw [hsum_y]; ring
  let C₂ : ℝ := ∑' k : ℕ+, ((k : ℕ) : ℝ) ^ 2 * a k
  have hC₂_nn : 0 ≤ C₂ := tsum_nonneg fun k ↦ mul_nonneg (by positivity) (ha0 k)
  have hm2_le_C₂ : ∀ t ∈ Icc 0 T₀, ∀ x, localMoment (spatialRecSeq G lam0) 2 x t ≤ C₂ :=
    fun t ht x ↦ ((hloc_unif 2 x).hasSum ht).summable.tsum_le_tsum
      (fun k ↦ mul_le_mul_of_nonneg_left ((((hpkg k).2.2.2.1 t ht.1).1.le_tsum x
        (fun y _ ↦ (hpkg k).1 t ht.1 y)).trans (ha_le t ht k)) (by positivity)) (ha_pow 2)
  have hM2_le_C₂ : ∀ t ∈ Icc 0 T₀, globalMoment (spatialRecSeq G lam0) 2 t ≤ C₂ := fun t ht ↦ by
    let g2 : ℕ+ → S → ℝ := fun k y ↦ ((k : ℕ) : ℝ) ^ 2 * spatialRecSeq G lam0 t k y
    have hnn_k (k : ℕ+) (y : S) : 0 ≤ g2 k y :=
      mul_nonneg (by positivity) ((hpkg k).1 t ht.1 y)
    have hsum_k (k : ℕ+) : Summable (g2 k) :=
      ((hpkg k).2.2.2.1 t ht.1).1.mul_left (((k : ℕ) : ℝ) ^ 2)
    have hsum_tsum : Summable fun k : ℕ+ ↦ ∑' y : S, g2 k y :=
      (ha_pow 2).of_nonneg_of_le (fun k ↦ tsum_nonneg (hnn_k k)) fun k ↦ by
        dsimp [g2]
        rw [((hpkg k).2.2.2.1 t ht.1).1.tsum_mul_left]
        exact mul_le_mul_of_nonneg_left (ha_le t ht k) (by positivity)
    have hprod := (summable_prod_of_nonneg (fun p : ℕ+ × S ↦ hnn_k p.1 p.2)).2 ⟨hsum_k, hsum_tsum⟩
    have hswap : (∑' x : S, ∑' i : ℕ+, g2 i x) = ∑' k : ℕ+, ∑' y : S, g2 k y := by
      have h1 : (∑' x : S, ∑' i : ℕ+, g2 i x) = ∑' p : S × ℕ+, g2 p.2 p.1 :=
        ((hprod.prod_symm).tsum_prod' (f := fun p : S × ℕ+ ↦ g2 p.2 p.1)
          (fun y ↦ ((hloc_unif 2 y).hasSum ht).summable)).symm
      have h2 : (∑' p : S × ℕ+, g2 p.2 p.1) = ∑' p : ℕ+ × S, g2 p.1 p.2 :=
        Equiv.tsum_eq (Equiv.prodComm S ℕ+) (fun p : ℕ+ × S ↦ g2 p.1 p.2)
      rw [h1, h2, hprod.tsum_prod' hsum_k]
    simp_rw [globalMoment_def, localMoment_def]
    change (∑' x : S, ∑' i : ℕ+, g2 i x) ≤ C₂
    rw [hswap]
    refine hsum_tsum.tsum_le_tsum (fun k ↦ ?_) (ha_pow 2)
    dsimp only [g2]
    rw [((hpkg k).2.2.2.1 t ht.1).1.tsum_mul_left]
    exact mul_le_mul_of_nonneg_left (ha_le t ht k) (by positivity)
  have hIC1 : globalMomentENN (spatialRecSeq G lam0) 1 0 < ⊤ :=
    (globalMomentENN_lt_top_iff (fun i x ↦ (hpkg i).1 0 le_rfl x)).2
      ⟨fun x ↦ ((hloc_unif 1 x).hasSum ⟨le_rfl, hT₀⟩).summable,
        hglob_sum 1 0 ⟨le_rfl, hT₀⟩⟩
  have hA1 : HasUniformFirstMomentControl G (spatialRecSeq G lam0) T₀ :=
    hasUniformFirstMomentControl_of_bdd hsol hG hIC1
      (fun t ht x ↦ (localMomentENN_lt_top_iff (fun i ↦ (hpkg i).1 t ht.1 x)).2
        (((hloc_unif 2 x).hasSum ⟨ht.1, ht.2.le⟩).summable))
      fun x ↦ ⟨C₂, by rintro _ ⟨t, ht, rfl⟩; exact hm2_le_C₂ t ⟨ht.1, ht.2.le⟩ x⟩
  have hA2 : HasUniformSecondMomentControl G (spatialRecSeq G lam0) T₀ := by
    refine ⟨fun t ht ↦ (globalMomentENN_lt_top_iff (fun i x ↦ (hpkg i).1 t ht.1 x)).2
      ⟨fun x ↦ ((hloc_unif 2 x).hasSum ⟨ht.1, ht.2.le⟩).summable,
        hglob_sum 2 t ⟨ht.1, ht.2.le⟩⟩,
      fun T hT ↦ ⟨C₂, by rintro _ ⟨t, ht, rfl⟩; exact hM2_le_C₂ t ⟨ht.1, (ht.2.trans_lt hT.2).le⟩⟩,
      fun x ↦ ?_⟩
    have : Nonempty S := ⟨x⟩
    exact (hasSumUniformlyOn_of_nonneg_le (s := Ico 0 T₀) (mul_nonneg hG.nonneg_bound hC₂_nn)
      (fun y t ht ↦ mul_nonneg (mul_nonneg (hG.nonneg x y)
        (localMoment_nonneg fun k ↦ (hpkg k).1 t ht.1 x))
        (localMoment_nonneg fun k ↦ (hpkg k).1 t ht.1 y))
      (fun y t ht ↦ mul_le_mul_of_nonneg_right
        (mul_le_mul (hG.le x y) (hm2_le_C₂ t ⟨ht.1, ht.2.le⟩ x)
          (localMoment_nonneg fun k ↦ (hpkg k).1 t ht.1 x) hG.nonneg_bound)
        (localMoment_nonneg fun k ↦ (hpkg k).1 t ht.1 y))
      (((hglob_unif 2).mono Ico_subset_Icc_self).congr_right fun _ _ ↦ rfl)).congr_right
      fun _ _ ↦ rfl
  exact ⟨hglob_unif, hsol, hA1, hA2⟩

private lemma local_majorant_package {G : S → S → ℝ} {B : ℝ}
    (hG : IsBoundedNonnegKernel G B) (hB : 0 < B) {lam0 : ℕ+ → S → ℝ}
    (hIC : IsMonodisperseIC lam0) {T₀ : ℝ} (hT₀0 : 0 ≤ T₀) (hT₀ : T₀ < (Real.exp 1 * B)⁻¹) :
    let r : ℝ := Real.exp 1 * B * T₀
    let a : ℕ+ → ℝ := fun k ↦ Real.exp 1 * r ^ ((k : ℕ) - 1)
    (∀ k, 0 ≤ a k) ∧
      (∀ m : ℕ, Summable fun k : ℕ+ ↦ ((k : ℕ) : ℝ) ^ m * a k) ∧
      (∀ t ∈ Icc 0 T₀, ∀ k, ∑' x : S, spatialRecSeq G lam0 t k x ≤ a k) := by
  intro r a
  have hr0 : 0 ≤ r := by dsimp [r]; positivity
  have hr1 : r < 1 := by
    dsimp [r]
    calc Real.exp 1 * B * T₀ < (Real.exp 1 * B) * (Real.exp 1 * B)⁻¹ :=
          mul_lt_mul_of_pos_left hT₀ (by positivity)
      _ = 1 := mul_inv_cancel₀ (by positivity)
  refine ⟨fun k ↦ by dsimp [a]; positivity, fun m ↦ ?_, fun t ht k ↦ ?_⟩
  · simpa [a, mul_left_comm, mul_assoc] using (summable_pnat_pow_mul_geom hr0 hr1 m).mul_left
      (Real.exp 1)
  · have hc := (spatialRecSeq_cayley_bound hG hIC ht.1 k).2.2
    have hk_exp : (((k : ℕ) : ℝ) ^ ((k : ℕ) - 2) / ((k : ℕ).factorial : ℝ)) ≤
        Real.exp (k : ℕ) := cayley_coeff_le_exp k
    have hexp_pow : Real.exp (k : ℕ) = Real.exp 1 * (Real.exp 1) ^ ((k : ℕ) - 1) := by
      have hk1 : 1 ≤ (k : ℕ) := k.pos
      conv_lhs => rw [show (k : ℕ) = 1 + ((k : ℕ) - 1) by omega]
      rw [Nat.cast_add, Nat.cast_one, Real.exp_add,
        show (((k : ℕ) - 1 : ℕ) : ℝ) = (((k : ℕ) - 1 : ℕ) : ℝ) * 1 by ring, Real.exp_nat_mul]
    calc ∑' x : S, spatialRecSeq G lam0 t k x
        ≤ (((k : ℕ) : ℝ) ^ ((k : ℕ) - 2) / ((k : ℕ).factorial : ℝ)) *
            (B * t) ^ ((k : ℕ) - 1) := hc
      _ ≤ Real.exp (k : ℕ) * (B * T₀) ^ ((k : ℕ) - 1) :=
          mul_le_mul hk_exp (pow_le_pow_left₀ (mul_nonneg hB.le ht.1)
            (mul_le_mul_of_nonneg_left ht.2 hB.le) _)
            (pow_nonneg (mul_nonneg hB.le ht.1) _) (Real.exp_pos _).le
      _ = Real.exp 1 * ((Real.exp 1) ^ ((k : ℕ) - 1) * (B * T₀) ^ ((k : ℕ) - 1)) := by
          rw [hexp_pow, mul_assoc]
      _ = a k := by dsimp [a, r]; rw [← mul_pow, ← mul_assoc]

/-- **Unconditional local solution on $[0, 1/(eB))$ (`thm:coag-spatial-local-sol`).**
For a monodisperse unit-mass initial datum and bounded nonnegative kernel $0 \le G \le B$ with
$B > 0$, `spatialRecSeq G lam0` is a classical solution of the spatial Smoluchowski equation on
$[0, 1/(eB))$, with uniform moment convergence and first- and second-moment control on every
compact subinterval $[0, T_0] \subset [0, 1/(eB))$. -/
theorem spatialRecSeq_isSpatialCoagSol_local {G : S → S → ℝ} {B : ℝ}
    (hG : IsBoundedNonnegKernel G B) (hB : 0 < B) {lam0 : ℕ+ → S → ℝ}
    (hIC : IsMonodisperseIC lam0) :
    IsSpatialCoagSol G (spatialRecSeq G lam0) (Real.exp 1 * B)⁻¹ ∧
      (∀ T₀, 0 ≤ T₀ → T₀ < (Real.exp 1 * B)⁻¹ →
        (∀ m : ℕ, HasSumUniformlyOn (fun x t ↦ localMoment (spatialRecSeq G lam0) m x t)
          (fun t ↦ globalMoment (spatialRecSeq G lam0) m t) (Icc 0 T₀)) ∧
        HasUniformFirstMomentControl G (spatialRecSeq G lam0) T₀ ∧
        HasUniformSecondMomentControl G (spatialRecSeq G lam0) T₀) := by
  have hpkg_T (T₀ : ℝ) (hT₀0 : 0 ≤ T₀) (hT₀ : T₀ < (Real.exp 1 * B)⁻¹) :=
    let ⟨ha0, ha_pow, ha_le⟩ := local_majorant_package hG hB hIC hT₀0 hT₀
    spatialRecSeq_sol_of_majorant hG hIC.nonneg (fun i x hi ↦ hIC.eq_zero_of_two_le hi x)
      hIC.hasSum_global hT₀0 ha0 ha_pow ha_le
  refine ⟨⟨fun t ht i x ↦ ?_, fun t ht i x ↦ ?_, fun t ht x y ↦ ?_, fun t ht x ↦ ?_,
      fun t ht i x ↦ ?_⟩, fun T₀ hT₀0 hT₀ ↦
      ⟨(hpkg_T T₀ hT₀0 hT₀).1, (hpkg_T T₀ hT₀0 hT₀).2.2.1, (hpkg_T T₀ hT₀0 hT₀).2.2.2⟩⟩
  · exact (spatialRecSeq_cayley_bound hG hIC ht.1 i).1 x
  · exact (hpkg_T ((t + (Real.exp 1 * B)⁻¹) / 2) (by linarith [ht.1, ht.2])
      (by linarith [ht.2])).2.1.2.1 t ⟨ht.1, by linarith [ht.2]⟩ i x
  · exact (hpkg_T ((t + (Real.exp 1 * B)⁻¹) / 2) (by linarith [ht.1, ht.2])
      (by linarith [ht.2])).2.1.2.2.1 t ⟨ht.1, by linarith [ht.2]⟩ x y
  · exact (hpkg_T ((t + (Real.exp 1 * B)⁻¹) / 2) (by linarith [ht.1, ht.2])
      (by linarith [ht.2])).2.1.2.2.2.1 t ⟨ht.1, by linarith [ht.2]⟩ x
  · set T₀ := (t + (Real.exp 1 * B)⁻¹) / 2
    have hT₀0 : 0 ≤ T₀ := by dsimp [T₀]; linarith [ht.1, ht.2]
    have hT₀ : T₀ < (Real.exp 1 * B)⁻¹ := by dsimp [T₀]; linarith [ht.2]
    have hd := (hpkg_T T₀ hT₀0 hT₀).2.1.2.2.2.2 t ⟨ht.1, by dsimp [T₀]; linarith [ht.2]⟩ i x
    exact hd.mono_of_mem_nhdsWithin (Filter.mem_of_superset
      (inter_mem_nhdsWithin (Ico 0 (Real.exp 1 * B)⁻¹)
        (Iio_mem_nhds (by dsimp [T₀]; linarith [ht.2])))
      fun u hu ↦ ⟨hu.1.1, hu.2⟩)

/-- **Uniqueness under first-moment control (`thm:coag-spatial-local-sol`).** Any spatial
solution on $[0, T_1)$ with monodisperse initial datum `lam0` satisfying condition (A1) coincides
with `spatialRecSeq G lam0` on $[0, T_1) \times \mathbb{N}_+ \times S$. -/
theorem eq_spatialRecSeq_of_isSpatialCoagSol {G : S → S → ℝ} {B : ℝ}
    (hG : IsBoundedNonnegKernel G B) {lam0 : ℕ+ → S → ℝ} (hIC : IsMonodisperseIC lam0)
    {lam' : ℝ → ℕ+ → S → ℝ} {T₁ : ℝ} (hsol : IsSpatialCoagSol G lam' T₁)
    (hA1 : HasUniformFirstMomentControl G lam' T₁) (h0 : ∀ k x, lam' 0 k x = lam0 k x)
    {t : ℝ} (ht : t ∈ Ico 0 T₁) (k : ℕ+) (x : S) :
    lam' t k x = spatialRecSeq G lam0 t k x := by
  have hT₁ : 0 < T₁ := ht.1.trans_lt ht.2
  have hIC1 : globalMomentENN lam' 1 0 < ⊤ := by
    rw [globalMomentENN_def]
    have heq : (fun y : S ↦ localMomentENN lam' 1 y 0) =
        fun y : S ↦ ENNReal.ofReal (lam0 1 y) := by
      ext y
      rw [localMomentENN_def]
      refine (tsum_eq_single (1 : ℕ+) fun j hj ↦ ?_).trans ?_
      · have hj2 : 2 ≤ j := by
          obtain ⟨n, hn⟩ := j; change 2 ≤ n; have : n ≠ 1 := fun h ↦ hj (Subtype.ext h); omega
        simp [h0 j y, hIC.eq_zero_of_two_le hj2 y]
      · simp [h0 1 y]
    rw [heq, ← ENNReal.ofReal_tsum_of_nonneg (hIC.nonneg 1) hIC.hasSum_global.summable,
      hIC.tsum_one_eq_one]
    simp
  have hm1_eq (s : ℝ) (hs : s ∈ Ico 0 T₁) (y : S) : localMoment lam' 1 y s = lam0 1 y := by
    rw [localMoment_one_eq_init hsol hG hIC1 hA1 hs y, localMoment_def]
    rw [tsum_eq_single (1 : ℕ+)]
    · simp [h0]
    · intro j hj
      have hj2 : 2 ≤ j := by
        obtain ⟨n, hn⟩ := j; change 2 ≤ n; have : n ≠ 1 := fun h ↦ hj (Subtype.ext h); omega
      simp [h0, hIC.eq_zero_of_two_le hj2 y]
  have hloss_eq (s : ℝ) (hs : s ∈ Ico 0 T₁) (i : ℕ+) (z : S) :
      spatialCoagLoss G lam' s i z =
        ((i : ℕ) : ℝ) * spatialRecDepletion G lam0 z * lam' s i z := by
    rw [spatialCoagLoss_def, spatialRecDepletion_def]
    have heq : (∑' y : S, ∑' j : ℕ+, ((j : ℕ) : ℝ) * G z y * lam' s j y) =
        ∑' y : S, G z y * lam0 1 y := by
      refine tsum_congr fun y ↦ ?_
      have hsy : Summable fun j : ℕ+ ↦ ((j : ℕ) : ℝ) * lam' s j y := by
        have h1 := (localMomentENN_lt_top_iff (fun j ↦ hsol.1 s hs j y)).1 (hA1.1 s hs y).1
        simpa only [pow_one] using h1
      have heqj : (∑' j : ℕ+, ((j : ℕ) : ℝ) * G z y * lam' s j y) =
          G z y * localMoment lam' 1 y s := by
        rw [localMoment_def]; simp only [pow_one, ← hsy.tsum_mul_left (G z y)]
        exact tsum_congr fun j ↦ by ring
      rw [heqj, hm1_eq s hs y]
    rw [heq]; ring
  suffices H : ∀ n : ℕ, ∀ k : ℕ+, (k : ℕ) = n →
      ∀ t ∈ Ico 0 T₁, ∀ x, lam' t k x = spatialRecSeq G lam0 t k x from
    H (k : ℕ) k rfl t ht x
  intro n
  refine Nat.strong_induction_on n fun n ih k hk t ht x ↦ ?_
  have hgain_eq (s : ℝ) (hs : s ∈ Icc 0 t) :
      spatialCoagGain G lam' s k x = spatialCoagGain G (spatialRecSeq G lam0) s k x := by
    have hs' : s ∈ Ico 0 T₁ := ⟨hs.1, hs.2.trans_lt ht.2⟩
    rw [spatialCoagGain_def, spatialCoagGain_def]
    refine tsum_congr fun y ↦ Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Ico] at hj
    have hj_lt : (j : ℕ) < n := hk ▸ hj.2
    have hkj_lt : ((k - j : ℕ+) : ℕ) < n := by
      have hadd := congrArg PNat.val (PNat.add_sub_of_lt hj.2)
      change (j : ℕ) + ((k - j : ℕ+) : ℕ) = (k : ℕ) at hadd
      have hjpos : 0 < (j : ℕ) := j.pos
      omega
    rw [ih (j : ℕ) hj_lt j rfl s hs' x, ih ((k - j : ℕ+) : ℕ) hkj_lt (k - j) rfl s hs' y]
  have hpkg := spatialRecSeq_inductive_package hG hIC.nonneg
    (fun i z hi ↦ hIC.eq_zero_of_two_le hi z) hIC.hasSum_global (k : ℕ) k.pos k rfl
  have hder_int : ∀ s ∈ Icc 0 t,
      HasDerivWithinAt (fun r ↦ Real.exp (((k : ℕ) : ℝ) * r * spatialRecDepletion G lam0 x) *
          lam' r k x)
        (Real.exp (((k : ℕ) : ℝ) * s * spatialRecDepletion G lam0 x) *
          spatialCoagGain G (spatialRecSeq G lam0) s k x) (Icc 0 t) s := by
    intro s hs
    have hs' : s ∈ Ico 0 T₁ := ⟨hs.1, hs.2.trans_lt ht.2⟩
    have hexp_d :
        HasDerivAt (fun r : ℝ ↦ Real.exp (((k : ℕ) : ℝ) * r * spatialRecDepletion G lam0 x))
          (((k : ℕ) : ℝ) * spatialRecDepletion G lam0 x *
            Real.exp (((k : ℕ) : ℝ) * s * spatialRecDepletion G lam0 x)) s := by
      have hlin : HasDerivAt (fun r : ℝ ↦ ((k : ℕ) : ℝ) * r * spatialRecDepletion G lam0 x)
          (((k : ℕ) : ℝ) * spatialRecDepletion G lam0 x) s := by
        simpa [mul_assoc] using ((hasDerivAt_id s).const_mul ((k : ℕ) : ℝ)).mul_const
          (spatialRecDepletion G lam0 x)
      exact hlin.exp.congr_deriv (by ring)
    have hlam_d : HasDerivWithinAt (fun r ↦ lam' r k x)
        (spatialCoagGain G lam' s k x - ((k : ℕ) : ℝ) * spatialRecDepletion G lam0 x * lam' s k x)
        (Icc 0 t) s := by
      have hd := (hsol.2.2.2.2 s hs' k x).mono (Icc_subset_Ico_right ht.2)
      rwa [spatialCoagRHS_def, hloss_eq s hs' k x] at hd
    refine (hexp_d.hasDerivWithinAt.fun_mul hlam_d).congr_deriv ?_
    rw [hgain_eq s hs]; ring
  have hcont_g : ContinuousOn (fun s ↦
      Real.exp (((k : ℕ) : ℝ) * s * spatialRecDepletion G lam0 x) *
        spatialCoagGain G (spatialRecSeq G lam0) s k x) (Icc 0 t) :=
    (Continuous.continuousOn (by fun_prop)).fun_mul ((hpkg.2.2.2.2.1 x).mono fun _ h ↦ h.1)
  have hint := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht.1
    (fun s hs ↦ (hder_int s hs).continuousWithinAt)
    (fun s hs ↦ ((hder_int s (Ioo_subset_Icc_self hs)).hasDerivAt
      (Icc_mem_nhds hs.1 hs.2)).hasDerivWithinAt)
    (hcont_g.intervalIntegrable_of_Icc ht.1)
  simp only [mul_zero, zero_mul, Real.exp_zero, one_mul, h0 k x] at hint
  have hmul : lam' t k x = Real.exp (-((k : ℕ) : ℝ) * t * spatialRecDepletion G lam0 x) *
      (lam0 k x + ∫ s in (0 : ℝ)..t,
        Real.exp (((k : ℕ) : ℝ) * s * spatialRecDepletion G lam0 x) *
          spatialCoagGain G (spatialRecSeq G lam0) s k x) := by
    calc lam' t k x
        = Real.exp (-((k : ℕ) : ℝ) * t * spatialRecDepletion G lam0 x) *
            (Real.exp (((k : ℕ) : ℝ) * t * spatialRecDepletion G lam0 x) * lam' t k x) := by
          rw [← mul_assoc, ← Real.exp_add,
            show -((k : ℕ) : ℝ) * t * spatialRecDepletion G lam0 x +
              ((k : ℕ) : ℝ) * t * spatialRecDepletion G lam0 x = 0 by ring,
            Real.exp_zero, one_mul]
      _ = _ := by rw [hint, add_sub_cancel]
  rw [hmul, spatialRecSeq_def, mul_add, ← intervalIntegral.integral_const_mul]
  congr 1
  exact intervalIntegral.integral_congr fun s _ ↦ by
    rw [← mul_assoc, ← Real.exp_add]; congr 2; ring


end LocalSpatialExistence

end Coagulation
