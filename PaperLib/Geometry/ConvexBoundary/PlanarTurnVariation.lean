/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Geometry.ConvexBoundary.PlanarAngleLift

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Basic

/-!
# Universal 2π Derivative Variation Bound for Planar Convex Curves

Proof of the universal `2 * π` upper bound on the derivative total variation of any closed
unit-speed planar convex curve `r : PlanarConvexCurve D` (`Analysis.eDerivVariationOn r.curve 0 r.T
≤ ENNReal.ofReal (2 * Real.pi)` and `Analysis.derivVariationOn r.curve 0 r.T ≤ 2 * Real.pi`).

## Main declarations

* `Convex.PlanarConvexCurve.eDerivVariationOn_le_two_pi`: extended derivative total variation bound
  `Analysis.eDerivVariationOn r.curve 0 r.T ≤ ENNReal.ofReal (2 * Real.pi)`.
* `Convex.PlanarConvexCurve.eDerivVariationOn_lt_top`: finiteness of the extended derivative total
  variation along any planar convex curve.
* `Convex.PlanarConvexCurve.derivVariationOn_le_two_pi`: real-valued derivative total variation
  bound `Analysis.derivVariationOn r.curve 0 r.T ≤ 2 * Real.pi`.
-/

@[expose] public section

open scoped ENNReal NNReal Topology
open Filter Metric Set

namespace Convex

private noncomputable abbrev toComplex (x : EuclideanSpace ℝ (Fin 2)) : ℂ := planarToComplex x

private lemma toComplex_sub (x y : EuclideanSpace ℝ (Fin 2)) :
    toComplex (x - y) = toComplex x - toComplex y :=
  planarToComplex.map_sub x y

private lemma toComplex_neg (x : EuclideanSpace ℝ (Fin 2)) :
    toComplex (-x) = -toComplex x :=
  planarToComplex.map_neg x

private lemma norm_toComplex (x : EuclideanSpace ℝ (Fin 2)) : ‖toComplex x‖ = ‖x‖ :=
  norm_planarToComplex x

private lemma toComplex_injective : Function.Injective toComplex :=
  planarToComplex_injective

private lemma norm_exp_ofReal_mul_I_sub_one_le (φ : ℝ) :
    ‖Complex.exp ((φ : ℂ) * Complex.I) - 1‖ ≤ |φ| := by
  let f : ℝ → ℂ := fun t ↦ Complex.exp ((t : ℂ) * Complex.I)
  have hf_deriv : ∀ t : ℝ, HasDerivAt f (Complex.exp ((t : ℂ) * Complex.I) * Complex.I) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * Complex.I) (1 * Complex.I) t :=
      (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_id t)).mul_const Complex.I
    simpa only [one_mul, f] using h1.cexp
  have hlip : LipschitzWith 1 f := by
    refine lipschitzWith_of_nnNorm_deriv_le (fun t ↦ (hf_deriv t).differentiableAt) fun t ↦ ?_
    rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one, (hf_deriv t).deriv, norm_mul,
      Complex.norm_exp_ofReal_mul_I, Complex.norm_I, mul_one]
  simpa [f, dist_eq_norm, Real.dist_eq] using hlip.dist_le_mul φ 0

private lemma mem_Ioo_pi_of_im_pos {z : ℂ} (hz : 0 < z.im) :
    Complex.arg z ∈ Set.Ioo 0 Real.pi := by
  refine ⟨?_, Complex.arg_lt_pi_iff.mpr (Or.inr hz.ne')⟩
  refine lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr hz.le) ?_
  intro h0
  exact hz.ne' (Complex.arg_eq_zero_iff.mp h0.symm).2

/-! ### 1. Density of differentiability, mesh refinement, and polygonal-chord telescope -/

private lemma exists_mem_diff_Ioo {D : Set (EuclideanSpace ℝ (Fin 2))}
    (r : PlanarConvexCurve D) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ r.T) :
    ∃ τ ∈ Set.Ioo a b, DifferentiableAt ℝ r.curve τ := by
  have hr_ac : AbsolutelyContinuousOnInterval r.curve 0 r.T :=
    (r.lipschitzOnWith.mono (Set.uIcc_of_le r.hT.le).subset).absolutelyContinuousOnInterval
  have hae : ∀ᵐ t ∂MeasureTheory.volume, t ∈ Set.Icc 0 r.T → DifferentiableAt ℝ r.curve t := by
    filter_upwards [hr_ac.boundedVariationOn.ae_differentiableAt_of_mem_uIcc] with t ht htIcc
    exact ht ((Set.uIcc_of_le r.hT.le).symm ▸ htIcc)
  by_contra! hnone
  have hnull : Set.Ioo a b ⊆ {t | ¬ (t ∈ Set.Icc 0 r.T → DifferentiableAt ℝ r.curve t)} := by
    intro t ht hmem
    exact hnone t ht (hmem ⟨ha.trans ht.1.le, ht.2.le.trans hb⟩)
  have hvol : MeasureTheory.volume (Set.Ioo a b) = 0 :=
    MeasureTheory.measure_mono_null hnull (MeasureTheory.ae_iff.mp hae)
  rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at hvol
  linarith

private lemma edist_le_sum_Ico {E : Type*} [PseudoEMetricSpace E]
    (g : ℕ → E) {a b : ℕ} (hab : a ≤ b) :
    edist (g b) (g a) ≤ ∑ k ∈ Finset.Ico a b, edist (g (k + 1)) (g k) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  clear hab
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← add_assoc, Finset.sum_Ico_succ_top (Nat.le_add_right a d)]
    calc edist (g (a + d + 1)) (g a)
        ≤ edist (g (a + d + 1)) (g (a + d)) + edist (g (a + d)) (g a) := edist_triangle _ _ _
      _ ≤ edist (g (a + d + 1)) (g (a + d)) +
            ∑ k ∈ Finset.Ico a (a + d), edist (g (k + 1)) (g k) := add_le_add le_rfl ih
      _ = (∑ k ∈ Finset.Ico a (a + d), edist (g (k + 1)) (g k)) +
            edist (g (a + d + 1)) (g (a + d)) := add_comm _ _

private lemma sum_edist_subseq_le {E : Type*} [PseudoEMetricSpace E]
    (g : ℕ → E) {m N : ℕ} (φ : Fin (m + 1) → Fin (N + 1)) (hφ : StrictMono φ) :
    ∑ j : Fin m, edist (g (φ j.succ)) (g (φ j.castSucc)) ≤
      ∑ k ∈ Finset.range N, edist (g (k + 1)) (g k) := by
  let ψ : ℕ → ℕ := fun k ↦ (φ ⟨min k m, Nat.lt_succ_of_le (min_le_right k m)⟩).val
  have hψ_eq : ∀ (k : ℕ) (hk : k ≤ m), ψ k = (φ ⟨k, Nat.lt_succ_of_le hk⟩).val := fun k hk ↦ by
    dsimp [ψ]
    congr 2
    ext
    exact min_eq_left hk
  have hind : ∀ n : ℕ, n ≤ m →
      ∑ j ∈ Finset.range n, edist (g (ψ (j + 1))) (g (ψ j)) ≤
        ∑ k ∈ Finset.Ico (ψ 0) (ψ n), edist (g (k + 1)) (g k) := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      rw [Finset.sum_range_succ]
      have hn' : n ≤ m := Nat.le_of_succ_le hn
      have h1 := ih hn'
      have hle_nm : ψ n ≤ ψ (n + 1) := by
        rw [hψ_eq n hn', hψ_eq (n + 1) hn]
        exact hφ.monotone (Fin.mk_le_mk.mpr (Nat.le_succ n))
      have hle_0n : ψ 0 ≤ ψ n := by
        rw [hψ_eq 0 (Nat.zero_le m), hψ_eq n hn']
        exact hφ.monotone (Fin.zero_le _)
      have h2 := edist_le_sum_Ico g hle_nm
      calc (∑ j ∈ Finset.range n, edist (g (ψ (j + 1))) (g (ψ j))) +
            edist (g (ψ (n + 1))) (g (ψ n))
          ≤ (∑ k ∈ Finset.Ico (ψ 0) (ψ n), edist (g (k + 1)) (g k)) +
            ∑ k ∈ Finset.Ico (ψ n) (ψ (n + 1)), edist (g (k + 1)) (g k) := add_le_add h1 h2
        _ = ∑ k ∈ Finset.Ico (ψ 0) (ψ (n + 1)), edist (g (k + 1)) (g k) :=
            Finset.sum_Ico_consecutive _ hle_0n hle_nm
  have htop := hind m le_rfl
  have hdom : ∑ j : Fin m, edist (g (φ j.succ)) (g (φ j.castSucc)) =
      ∑ j ∈ Finset.range m, edist (g (ψ (j + 1))) (g (ψ j)) := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hψ_eq (j.val + 1) j.2, hψ_eq j.val j.2.le]
    rfl
  have hsub : Finset.Ico (ψ 0) (ψ m) ⊆ Finset.range N := by
    intro k hk
    rw [Finset.mem_range]
    have hlt := (Finset.mem_Ico.mp hk).2
    rw [hψ_eq m le_rfl] at hlt
    exact hlt.trans_le (Nat.lt_succ_iff.mp (φ ⟨m, Nat.lt_succ_self m⟩).2)
  rw [hdom]
  exact htop.trans (Finset.sum_le_sum_of_subset hsub)

private lemma fin_val_one_of_pos {N : ℕ} (hN : 1 ≤ N) : (1 : Fin (N + 1)).val = 1 := by
  have : NeZero (N + 1) := ⟨Nat.succ_ne_zero N⟩
  rw [Fin.val_one']
  exact Nat.mod_eq_of_lt (by omega)

private noncomputable def cyclicDelta {N : ℕ} (θ : ℝ → ℝ) (τ : Fin (N + 1) → ℝ)
    (i : Fin (N + 1)) : ℝ :=
  if (i : ℕ) + 1 < N + 1 then θ (τ (i + 1)) - θ (τ i) else (θ (τ 0) + 2 * Real.pi) - θ (τ i)

private lemma sum_cyclicDelta {N : ℕ} (θ : ℝ → ℝ) (τ : Fin (N + 1) → ℝ) :
    ∑ i : Fin (N + 1), cyclicDelta θ τ i = 2 * Real.pi := by
  rw [Fin.sum_univ_castSucc]
  have hcast : ∑ j : Fin N, cyclicDelta θ τ j.castSucc =
      ∑ j : Fin N, (θ (τ j.succ) - θ (τ j.castSucc)) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj_lt : j.val + 1 < N + 1 := Nat.succ_lt_succ j.2
    have hN : 1 ≤ N := by omega
    have hj_succ : (j.castSucc : Fin (N + 1)) + 1 = j.succ := by
      ext
      simp only [Fin.val_add, Fin.val_castSucc, fin_val_one_of_pos hN, Fin.val_succ]
      exact Nat.mod_eq_of_lt hj_lt
    dsimp [cyclicDelta]
    rw [ite_eq_left hj_lt, hj_succ]
  have hlast : cyclicDelta θ τ (Fin.last N) = (θ (τ 0) + 2 * Real.pi) - θ (τ (Fin.last N)) := by
    have hnot : ¬ (N + 1 < N + 1) := lt_irrefl _
    dsimp [cyclicDelta]
    rw [ite_eq_right hnot]
  have htele : (∑ j : Fin N, (θ (τ j.succ) - θ (τ j.castSucc))) =
      θ (τ (Fin.last N)) - θ (τ 0) := by
    have hind : ∀ K : ℕ, ∀ f : Fin (K + 1) → ℝ,
        (∑ j : Fin K, (f j.succ - f j.castSucc)) = f (Fin.last K) - f 0 := by
      intro K
      induction K with
      | zero => intro f; simp
      | succ K ih =>
        intro f
        rw [Fin.sum_univ_castSucc]
        have hstep : ∑ i : Fin K, (f i.castSucc.succ - f i.castSucc.castSucc) =
            ∑ i : Fin K, (f i.succ.castSucc - f i.castSucc.castSucc) :=
          Finset.sum_congr rfl fun i _ ↦ by rw [Fin.succ_castSucc]
        rw [hstep, ih (fun i : Fin (K + 1) ↦ f i.castSucc)]
        simp only [Fin.castSucc_zero, Fin.succ_last]
        ring
    exact hind N (fun i ↦ θ (τ i))
  rw [hcast, hlast, htele]
  ring

private lemma refine_partition_small_angle {D : Set (EuclideanSpace ℝ (Fin 2))}
    (r : PlanarConvexCurve D) {θ : ℝ → ℝ}
    (hθ_cont : Continuous θ) (hθ_mono : StrictMonoOn θ (Set.Icc 0 r.T))
    (hθ_end : θ r.T = θ 0 + 2 * Real.pi)
    {m : ℕ} (hm : 1 ≤ m) {t : ℕ → ℝ} (ht_mono : StrictMonoOn t (Set.Iic m))
    (ht_mem : ∀ j ∈ Set.Iic m, t j ∈ {x ∈ Set.Ioo 0 r.T | DifferentiableAt ℝ r.curve x}) :
    ∃ (N : ℕ) (_ : 1 ≤ N) (τ : Fin (N + 1) ↪o ℝ) (φ : Fin (m + 1) → Fin (N + 1)),
      StrictMono φ ∧
      (∀ j : Fin (m + 1), τ (φ j) = t j.val) ∧
      (∀ i : Fin (N + 1), τ i ∈ {x ∈ Set.Ioo 0 r.T | DifferentiableAt ℝ r.curve x}) ∧
      (∀ i : Fin (N + 1), cyclicDelta θ τ i ∈ Set.Ioo 0 (Real.pi / 2)) := by
  have hunif : UniformContinuousOn θ (Set.Icc 0 r.T) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hθ_cont.continuousOn
  obtain ⟨δ, hδ, hδ_bound⟩ := Metric.uniformContinuousOn_iff.mp hunif (Real.pi / 4) (by positivity)
  obtain ⟨K₀, hK₀⟩ := exists_nat_gt (2 * r.T / δ)
  let K : ℕ := max K₀ 2
  have hK_pos : 0 < K := by positivity
  have hK_real : (0 : ℝ) < K := Nat.cast_pos.mpr hK_pos
  let h : ℝ := r.T / K
  have hh_pos : 0 < h := div_pos r.hT hK_real
  have hh_lt : h < δ / 2 := by
    have h1 : 2 * r.T / δ < K := hK₀.trans_le (Nat.cast_le.mpr (le_max_left K₀ 2))
    dsimp [h]
    rw [div_lt_div_iff₀ hK_real zero_lt_two]
    have h2 : 2 * r.T < K * δ := (div_lt_iff₀ hδ).mp h1
    linarith
  have hgrid : ∀ k : ℕ, ∃ s ∈ Set.Ioo ((k : ℝ) * h) (((k + 1 : ℕ) : ℝ) * h),
      k < K → DifferentiableAt ℝ r.curve s := by
    intro k
    by_cases hk : k < K
    · have ha : 0 ≤ (k : ℝ) * h := by positivity
      have hab : (k : ℝ) * h < ((k + 1 : ℕ) : ℝ) * h := by
        push_cast; nlinarith
      have hb : ((k + 1 : ℕ) : ℝ) * h ≤ r.T := by
        have hk1 : ((k + 1 : ℕ) : ℝ) ≤ K := by exact_mod_cast hk
        calc ((k + 1 : ℕ) : ℝ) * h ≤ K * (r.T / K) :=
              mul_le_mul_of_nonneg_right hk1 hh_pos.le
          _ = r.T := mul_div_cancel₀ r.T hK_real.ne'
      obtain ⟨s, hs, hds⟩ := exists_mem_diff_Ioo r ha hab hb
      exact ⟨s, hs, fun _ ↦ hds⟩
    · exact ⟨((k : ℝ) + 1 / 2) * h, ⟨by nlinarith, by push_cast; nlinarith⟩,
        fun hlt ↦ False.elim (hk hlt)⟩
  choose s hs_mem hs_diff using hgrid
  let S : Set ℝ := {x ∈ Set.Ioo 0 r.T | DifferentiableAt ℝ r.curve x}
  have hs_S : ∀ k < K, s k ∈ S := by
    intro k hk
    have hm1 := hs_mem k
    have ha : 0 ≤ (k : ℝ) * h := by positivity
    have hb : ((k + 1 : ℕ) : ℝ) * h ≤ r.T := by
      have hk1 : ((k + 1 : ℕ) : ℝ) ≤ K := by exact_mod_cast hk
      calc ((k + 1 : ℕ) : ℝ) * h ≤ K * (r.T / K) := mul_le_mul_of_nonneg_right hk1 hh_pos.le
        _ = r.T := mul_div_cancel₀ r.T hK_real.ne'
    exact ⟨⟨ha.trans_lt hm1.1, hm1.2.trans_le hb⟩, hs_diff k hk⟩
  let A : Finset ℝ := (Finset.range (m + 1)).image t ∪ (Finset.range K).image s
  have hA_S : ∀ x ∈ A, x ∈ S := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx1 | hx2
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx1
      exact ht_mem j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
    · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx2
      exact hs_S k (Finset.mem_range.mp hk)
  have ht0_A : t 0 ∈ A := Finset.mem_union_left _
    (Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ m), rfl⟩)
  have ht1_A : t 1 ∈ A := Finset.mem_union_left _
    (Finset.mem_image.mpr ⟨1, Finset.mem_range.mpr (Nat.succ_lt_succ hm), rfl⟩)
  have hcard_ge : 2 ≤ A.card := by
    have hlt01 : t 0 < t 1 := ht_mono (Nat.zero_le m) hm zero_lt_one
    have hsub : ({t 0, t 1} : Finset ℝ) ⊆ A := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact ht0_A
      · rw [Finset.mem_singleton.mp hx']; exact ht1_A
    simpa [Finset.card_pair hlt01.ne] using Finset.card_le_card hsub
  obtain ⟨N, hN_eq⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : A.card ≠ 0)
  have hN : 1 ≤ N := by omega
  let τ : Fin (N + 1) ↪o ℝ := A.orderEmbOfFin hN_eq
  have hτ_mem : ∀ i : Fin (N + 1), τ i ∈ A := fun i ↦ Finset.orderEmbOfFin_mem A hN_eq i
  have hτ_S : ∀ i : Fin (N + 1), τ i ∈ S := fun i ↦ hA_S (τ i) (hτ_mem i)
  have hτ_Icc : ∀ i : Fin (N + 1), τ i ∈ Set.Icc 0 r.T :=
    fun i ↦ Set.Ioo_subset_Icc_self (hτ_S i).1
  have hA_eq_range : ∀ x ∈ A, ∃ i : Fin (N + 1), τ i = x := by
    have hrange := Finset.range_orderEmbOfFin A hN_eq
    intro x hx
    have hx' : x ∈ Set.range τ := hrange.symm ▸ Finset.mem_coe.mpr hx
    exact hx'
  have hex_φ : ∀ j : Fin (m + 1), ∃ i : Fin (N + 1), τ i = t j.val := by
    intro j
    have hj_A : t j.val ∈ A := Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨j.val, Finset.mem_range.mpr j.2, rfl⟩)
    exact hA_eq_range (t j.val) hj_A
  choose φ hφ_eq using hex_φ
  have hφ_mono : StrictMono φ := by
    intro j₁ j₂ hj₁₂
    have hj₁_le : j₁.val ≤ m := Nat.lt_succ_iff.mp j₁.2
    have hj₂_le : j₂.val ≤ m := Nat.lt_succ_iff.mp j₂.2
    have ht_lt : t j₁.val < t j₂.val := ht_mono hj₁_le hj₂_le hj₁₂
    rw [← hφ_eq j₁, ← hφ_eq j₂] at ht_lt
    exact τ.lt_iff_lt.mp ht_lt
  have hgap_lt : ∀ j : Fin N, τ j.succ - τ j.castSucc < δ := by
    intro j
    by_contra! hge
    have h2h_lt : 2 * h < τ j.succ - τ j.castSucc := lt_of_lt_of_le (by linarith) hge
    have hj0_pos : 0 < τ j.castSucc := (hτ_S j.castSucc).1.1
    let k : ℕ := ⌊τ j.castSucc / h⌋₊
    have hk_le : (k : ℝ) * h ≤ τ j.castSucc := by
      have h1 := Nat.floor_le (div_nonneg hj0_pos.le hh_pos.le)
      exact (le_div_iff₀ hh_pos).mp h1
    have hk_lt : τ j.castSucc < ((k + 1 : ℕ) : ℝ) * h := by
      have h1 := Nat.lt_floor_add_one (τ j.castSucc / h)
      push_cast
      exact (div_lt_iff₀ hh_pos).mp h1
    have hk_lt_K : k + 1 < K := by
      by_contra! hge_K
      have hK_le : (K : ℝ) * h ≤ ((k + 1 : ℕ) : ℝ) * h :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hge_K) hh_pos.le
      have hKh_eq : (K : ℝ) * h = r.T := mul_div_cancel₀ r.T hK_real.ne'
      have hjsucc_lt : τ j.succ < r.T := (hτ_S j.succ).1.2
      have hkp1_le : ((k + 1 : ℕ) : ℝ) * h ≤ (k : ℝ) * h + h := by
        push_cast; linarith
      linarith
    have hsk1_A : s (k + 1) ∈ A :=
      Finset.mem_union_right _ (Finset.mem_image.mpr ⟨k + 1, Finset.mem_range.mpr hk_lt_K, rfl⟩)
    obtain ⟨idx, hidx⟩ := hA_eq_range (s (k + 1)) hsk1_A
    have hsk1_gt : τ j.castSucc < τ idx := by
      rw [hidx]
      exact hk_lt.trans (hs_mem (k + 1)).1
    have hsk1_lt : τ idx < τ j.succ := by
      rw [hidx]
      have h1 := (hs_mem (k + 1)).2
      have h2 : (((k + 1 + 1 : ℕ) : ℝ) * h) = (k : ℝ) * h + 2 * h := by
        push_cast; ring
      linarith
    have hlt1 : j.val < idx.val := by
      simpa [Fin.val_castSucc] using Fin.lt_def.mp (τ.lt_iff_lt.mp hsk1_gt)
    have hlt2 : idx.val < j.val + 1 := by
      simpa [Fin.val_succ] using Fin.lt_def.mp (τ.lt_iff_lt.mp hsk1_lt)
    omega
  have hs0_A : s 0 ∈ A :=
    Finset.mem_union_right _ (Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hK_pos, rfl⟩)
  have hsK_A : s (K - 1) ∈ A := Finset.mem_union_right _
    (Finset.mem_image.mpr ⟨K - 1, Finset.mem_range.mpr (Nat.sub_lt hK_pos zero_lt_one), rfl⟩)
  have hτ0_lt : τ 0 < δ / 2 := by
    obtain ⟨idx, hidx⟩ := hA_eq_range (s 0) hs0_A
    have hle : τ 0 ≤ τ idx := τ.monotone (Fin.zero_le idx)
    have hs0_lt : s 0 < h := by
      simpa using (hs_mem 0).2
    linarith
  have hτN_gt : r.T - δ / 2 < τ (Fin.last N) := by
    obtain ⟨idx, hidx⟩ := hA_eq_range (s (K - 1)) hsK_A
    have hle : τ idx ≤ τ (Fin.last N) := τ.monotone (Fin.le_last idx)
    have hsK_gt : r.T - h < s (K - 1) := by
      have h1 := (hs_mem (K - 1)).1
      have heq1 : ((K - 1 : ℕ) : ℝ) * h = r.T - h := by
        have hK1 : ((K - 1 : ℕ) : ℝ) = (K : ℝ) - 1 := by
          simpa using (Nat.cast_sub (R := ℝ) (Nat.succ_le_of_lt hK_pos))
        rw [hK1, sub_mul, one_mul, mul_div_cancel₀ r.T hK_real.ne']
      linarith
    linarith
  refine ⟨N, hN, τ, φ, hφ_mono, hφ_eq, hτ_S, fun i ↦ ?_⟩
  by_cases hi : (i : ℕ) + 1 < N + 1
  · have hiN : (i : ℕ) < N := Nat.lt_of_succ_lt_succ hi
    let j : Fin N := ⟨i.val, hiN⟩
    have hij : i = j.castSucc := by ext; rfl
    have hisucc : i + 1 = j.succ := by
      ext
      simp only [Fin.val_add, fin_val_one_of_pos hN, Fin.val_succ]
      exact Nat.mod_eq_of_lt hi
    dsimp [cyclicDelta]
    rw [ite_eq_left hi, hisucc, hij]
    refine ⟨sub_pos.mpr
      (hθ_mono (hτ_Icc j.castSucc) (hτ_Icc j.succ) (τ.strictMono j.castSucc_lt_succ)), ?_⟩
    have hdist : dist (τ j.succ) (τ j.castSucc) < δ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr (τ.strictMono j.castSucc_lt_succ))]
      exact hgap_lt j
    have hθ_lt := hδ_bound (τ j.succ) (hτ_Icc j.succ) (τ j.castSucc) (hτ_Icc j.castSucc) hdist
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr
      (hθ_mono (hτ_Icc j.castSucc) (hτ_Icc j.succ) (τ.strictMono j.castSucc_lt_succ)))] at hθ_lt
    linarith [Real.pi_pos]
  · have hi_eq : i = Fin.last N := by
      ext
      have hi_le : i.val ≤ N := Nat.lt_succ_iff.mp i.2
      have hge_N : N + 1 ≤ i.val + 1 := Nat.not_lt.mp hi
      simp only [Fin.val_last]
      omega
    dsimp [cyclicDelta]
    rw [ite_eq_right hi, hi_eq]
    have h0_lt : θ 0 < θ (τ 0) :=
      hθ_mono (Set.left_mem_Icc.mpr r.hT.le) (hτ_Icc 0) (hτ_S 0).1.1
    have hN_lt : θ (τ (Fin.last N)) < θ r.T :=
      hθ_mono (hτ_Icc (Fin.last N)) (Set.right_mem_Icc.mpr r.hT.le) (hτ_S (Fin.last N)).1.2
    have hpos : 0 < (θ (τ 0) + 2 * Real.pi) - θ (τ (Fin.last N)) := by linarith
    have hdist0 : dist (τ 0) 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos (hτ_S 0).1.1]
      linarith
    have hdistN : dist r.T (τ (Fin.last N)) < δ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr (hτ_S (Fin.last N)).1.2)]
      linarith
    have hθ0_lt := hδ_bound (τ 0) (hτ_Icc 0) 0 (Set.left_mem_Icc.mpr r.hT.le) hdist0
    have hθN_lt := hδ_bound r.T (Set.right_mem_Icc.mpr r.hT.le) (τ (Fin.last N))
      (hτ_Icc (Fin.last N)) hdistN
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr h0_lt)] at hθ0_lt
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hN_lt)] at hθN_lt
    refine ⟨hpos, by linarith⟩

private lemma sum_norm_deriv_sub_le_two_pi_of_fine {D : Set (EuclideanSpace ℝ (Fin 2))}
    (r : PlanarConvexCurve D) {p₀ : EuclideanSpace ℝ (Fin 2)} (hp₀ : p₀ ∈ interior r.convexBody)
    {δ₀ : ℝ} (hδ₀ : 0 < δ₀) (hball : Metric.ball p₀ δ₀ ⊆ interior r.convexBody)
    {θ : ℝ → ℝ} (hθ_cont : Continuous θ) (hθ_mono : StrictMonoOn θ (Set.Icc 0 r.T))
    (hθ_eq : ∀ s ∈ Set.Icc 0 r.T,
      toComplex (r.curve s - p₀) =
        (‖toComplex (r.curve s - p₀)‖ : ℂ) * Complex.exp ((θ s : ℂ) * Complex.I))
    {N : ℕ} (hN : 1 ≤ N) (τ : Fin (N + 1) ↪o ℝ)
    (hτ_S : ∀ i : Fin (N + 1), τ i ∈ {x ∈ Set.Ioo 0 r.T | DifferentiableAt ℝ r.curve x})
    (hΔθ : ∀ i : Fin (N + 1), cyclicDelta θ τ i ∈ Set.Ioo 0 (Real.pi / 2)) :
    ∑ i : Fin (N + 1), ‖deriv r.curve (τ (i + 1)) - deriv r.curve (τ i)‖ ≤ 2 * Real.pi := by
  let q : Fin (N + 1) → EuclideanSpace ℝ (Fin 2) := fun i ↦ r.curve (τ i)
  let w : Fin (N + 1) → ℂ := fun i ↦ toComplex (q i - p₀)
  let ρ : Fin (N + 1) → ℝ := fun i ↦ ‖w i‖
  let u : Fin (N + 1) → ℂ := fun i ↦ Complex.exp ((θ (τ i) : ℂ) * Complex.I)
  let v : Fin (N + 1) → ℂ := fun i ↦ toComplex (deriv r.curve (τ i))
  let Δθ : Fin (N + 1) → ℝ := cyclicDelta θ τ
  have hρ_pos : ∀ i : Fin (N + 1), 0 < ρ i := by
    intro i
    have h1 := r.norm_sub_interior_ge hball (Set.Ioo_subset_Icc_self (hτ_S i).1)
    dsimp [ρ, w, q]; rw [norm_toComplex]; linarith
  have hw_polar : ∀ i : Fin (N + 1), w i = (ρ i : ℂ) * u i :=
    fun i ↦ hθ_eq (τ i) (Set.Ioo_subset_Icc_self (hτ_S i).1)
  have hu_norm : ∀ i : Fin (N + 1), ‖u i‖ = 1 := fun i ↦ Complex.norm_exp_ofReal_mul_I _
  have hv_norm : ∀ i : Fin (N + 1), ‖v i‖ = 1 := by
    intro i; dsimp [v]; rw [norm_toComplex, r.unitDeriv (τ i) (hτ_S i).1 (hτ_S i).2]
  have hu_step : ∀ i : Fin (N + 1), u (i + 1) = Complex.exp ((Δθ i : ℂ) * Complex.I) * u i := by
    intro i
    dsimp [u, Δθ, cyclicDelta]
    by_cases hi : (i : ℕ) + 1 < N + 1
    · rw [ite_eq_left hi, Complex.ofReal_sub, sub_mul, Complex.exp_sub,
        div_mul_cancel₀ _ (Complex.exp_ne_zero _)]
    · rw [ite_eq_right hi]
      have hi_eq : i = Fin.last N := by
        ext
        have hi_le : i.val ≤ N := Nat.lt_succ_iff.mp i.2
        have hge_N : N + 1 ≤ i.val + 1 := Nat.not_lt.mp hi
        simp only [Fin.val_last]
        omega
      have hi1 : i + 1 = 0 := by rw [hi_eq]; ext; simp
      rw [hi1, ← Complex.exp_add]
      have harg : ((((θ (τ 0) + 2 * Real.pi) - θ (τ i) : ℝ) : ℂ) * Complex.I) +
          (θ (τ i) : ℂ) * Complex.I =
          (θ (τ 0) : ℂ) * Complex.I + 2 * Real.pi * Complex.I := by
        push_cast; ring
      rw [harg, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have hne_succ : ∀ i : Fin (N + 1), i + 1 ≠ i := by
    intro i h
    have h1 : (1 : Fin (N + 1)) = 0 := by
      have h0 := congrArg (· - i) h
      simpa using h0
    have hval := congrArg Fin.val h1
    rw [fin_val_one_of_pos hN, Fin.val_zero] at hval
    exact one_ne_zero hval
  let d : Fin (N + 1) → ℂ := fun i ↦ w (i + 1) - w i
  have hd_ne : ∀ i : Fin (N + 1), d i ≠ 0 := by
    intro i hd0
    have hq_eq : q (i + 1) = q i := by
      have h1 : w (i + 1) = w i := sub_eq_zero.mp hd0
      exact sub_left_inj.mp (toComplex_injective h1)
    have hτ_eq : τ (i + 1) = τ i :=
      r.injOn (Set.Ioo_subset_Ico_self (hτ_S (i + 1)).1)
        (Set.Ioo_subset_Ico_self (hτ_S i).1) hq_eq
    exact hne_succ i (τ.injective hτ_eq)
  let c : Fin (N + 1) → ℂ := fun i ↦ d i / (‖d i‖ : ℂ)
  have hc_norm : ∀ i : Fin (N + 1), ‖c i‖ = 1 := by
    intro i
    dsimp [c]
    rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.mpr (hd_ne i))]
  have hstar_exp : ∀ x : ℝ, star (Complex.exp ((x : ℂ) * Complex.I)) =
      Complex.exp (((-x : ℝ) : ℂ) * Complex.I) := by
    intro x
    rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
      Complex.ofReal_neg]
    ring_nf
  have hcu_pos : ∀ i : Fin (N + 1), 0 < (c i * star (u i)).im := by
    intro i
    have h1 : d i * star (u i) = (ρ (i + 1) : ℂ) * Complex.exp ((Δθ i : ℂ) * Complex.I) -
        (ρ i : ℂ) := by
      dsimp [d]
      rw [hw_polar (i + 1), hw_polar i, hu_step i]
      have huu : u i * star (u i) = 1 := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu_norm i, one_pow,
          Complex.ofReal_one]
      calc ((ρ (i + 1) : ℂ) * (Complex.exp ((Δθ i : ℂ) * Complex.I) * u i) -
              (ρ i : ℂ) * u i) * star (u i)
          = (ρ (i + 1) : ℂ) * Complex.exp ((Δθ i : ℂ) * Complex.I) * (u i * star (u i)) -
              (ρ i : ℂ) * (u i * star (u i)) := by ring
        _ = (ρ (i + 1) : ℂ) * Complex.exp ((Δθ i : ℂ) * Complex.I) - (ρ i : ℂ) := by
              rw [huu, mul_one, mul_one]
    have him : (d i * star (u i)).im = ρ (i + 1) * Real.sin (Δθ i) := by
      rw [h1, Complex.sub_im, Complex.ofReal_im, sub_zero, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero, Complex.exp_ofReal_mul_I_im]
    have hsin : 0 < Real.sin (Δθ i) :=
      Real.sin_pos_of_pos_of_lt_pi (hΔθ i).1 ((hΔθ i).2.trans (half_lt_self Real.pi_pos))
    have hci : c i * star (u i) = (((‖d i‖⁻¹ : ℝ) : ℂ) * (d i * star (u i))) := by
      dsimp [c]
      rw [Complex.ofReal_inv]
      ring
    rw [hci, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, him]
    exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr (hd_ne i))) (mul_pos (hρ_pos (i + 1)) hsin)
  have hcu1_pos : ∀ i : Fin (N + 1), 0 < (c i * star (u (i + 1))).im := by
    intro i
    have h1 : d i * star (u (i + 1)) = (ρ (i + 1) : ℂ) -
        (ρ i : ℂ) * Complex.exp (((-Δθ i : ℝ) : ℂ) * Complex.I) := by
      have hstar_u1 : star (u (i + 1)) =
          Complex.exp (((-Δθ i : ℝ) : ℂ) * Complex.I) * star (u i) := by
        rw [hu_step i, star_mul, hstar_exp (Δθ i), mul_comm]
      have hd_val : d i = ((ρ (i + 1) : ℂ) * (Complex.exp ((Δθ i : ℂ) * Complex.I) * u i) -
          (ρ i : ℂ) * u i) := by
        dsimp [d]; rw [hw_polar (i + 1), hw_polar i, hu_step i]
      have huu : u i * star (u i) = 1 := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu_norm i, one_pow,
          Complex.ofReal_one]
      calc d i * star (u (i + 1))
          = ((ρ (i + 1) : ℂ) * (Complex.exp ((Δθ i : ℂ) * Complex.I) * u i) -
              (ρ i : ℂ) * u i) *
              (Complex.exp (((-Δθ i : ℝ) : ℂ) * Complex.I) * star (u i)) := by
              rw [hd_val, hstar_u1]
        _ = (ρ (i + 1) : ℂ) *
              (Complex.exp ((Δθ i : ℂ) * Complex.I) * Complex.exp (((-Δθ i : ℝ) : ℂ) * Complex.I)) *
              (u i * star (u i)) -
            (ρ i : ℂ) * Complex.exp (((-Δθ i : ℝ) : ℂ) * Complex.I) * (u i * star (u i)) := by
              ring
        _ = (ρ (i + 1) : ℂ) - (ρ i : ℂ) * Complex.exp (((-Δθ i : ℝ) : ℂ) * Complex.I) := by
              rw [huu, mul_one, mul_one, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add,
                add_neg_cancel, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one]
    have him : (d i * star (u (i + 1))).im = ρ i * Real.sin (Δθ i) := by
      rw [h1, Complex.sub_im, Complex.ofReal_im, zero_sub, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero, Complex.exp_ofReal_mul_I_im, Real.sin_neg]
      ring
    have hsin : 0 < Real.sin (Δθ i) :=
      Real.sin_pos_of_pos_of_lt_pi (hΔθ i).1 ((hΔθ i).2.trans (half_lt_self Real.pi_pos))
    have hci : c i * star (u (i + 1)) = (((‖d i‖⁻¹ : ℝ) : ℂ) * (d i * star (u (i + 1)))) := by
      dsimp [c]
      rw [Complex.ofReal_inv]
      ring
    rw [hci, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, him]
    exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr (hd_ne i))) (mul_pos (hρ_pos i) hsin)
  let α : Fin (N + 1) → ℝ := fun i ↦ Complex.arg (c i * star (u i))
  let β : Fin (N + 1) → ℝ := fun i ↦ Complex.arg (c (i - 1) * star (u i))
  have hα_mem : ∀ i : Fin (N + 1), α i ∈ Set.Ioo 0 Real.pi :=
    fun i ↦ mem_Ioo_pi_of_im_pos (hcu_pos i)
  have hβ_mem : ∀ i : Fin (N + 1), β i ∈ Set.Ioo 0 Real.pi := by
    intro i
    have h1 := hcu1_pos (i - 1)
    rw [sub_add_cancel] at h1
    exact mem_Ioo_pi_of_im_pos h1
  have hc_α : ∀ i : Fin (N + 1), c i = Complex.exp ((α i : ℂ) * Complex.I) * u i := by
    intro i
    have hnorm1 : ‖c i * star (u i)‖ = 1 := by
      rw [norm_mul, hc_norm i, Complex.star_def, Complex.norm_conj, hu_norm i, mul_one]
    have harg := Complex.norm_mul_exp_arg_mul_I (c i * star (u i))
    rw [hnorm1, Complex.ofReal_one, one_mul] at harg
    have huu : star (u i) * u i = 1 := by
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu_norm i,
        one_pow, Complex.ofReal_one]
    calc c i = c i * (star (u i) * u i) := by rw [huu, mul_one]
      _ = (c i * star (u i)) * u i := (mul_assoc _ _ _).symm
      _ = Complex.exp ((α i : ℂ) * Complex.I) * u i := by rw [harg]
  have hc_β : ∀ i : Fin (N + 1), c (i - 1) = Complex.exp ((β i : ℂ) * Complex.I) * u i := by
    intro i
    have hnorm1 : ‖c (i - 1) * star (u i)‖ = 1 := by
      rw [norm_mul, hc_norm (i - 1), Complex.star_def, Complex.norm_conj, hu_norm i, mul_one]
    have harg := Complex.norm_mul_exp_arg_mul_I (c (i - 1) * star (u i))
    rw [hnorm1, Complex.ofReal_one, one_mul] at harg
    have huu : star (u i) * u i = 1 := by
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu_norm i,
        one_pow, Complex.ofReal_one]
    calc c (i - 1) = c (i - 1) * (star (u i) * u i) := by rw [huu, mul_one]
      _ = (c (i - 1) * star (u i)) * u i := (mul_assoc _ _ _).symm
      _ = Complex.exp ((β i : ℂ) * Complex.I) * u i := by rw [harg]
  have hαβ_Δθ : ∀ i : Fin (N + 1), α i - β (i + 1) = Δθ i := by
    intro i
    have hexp_eq : Complex.exp (((α i - β (i + 1) : ℝ) : ℂ) * Complex.I) =
        Complex.exp ((Δθ i : ℂ) * Complex.I) := by
      have h1 := hc_α i
      have h2 := hc_β (i + 1)
      rw [add_sub_cancel_right] at h2
      have huu : u i * star (u i) = 1 := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu_norm i, one_pow,
          Complex.ofReal_one]
      have h3 : Complex.exp ((α i : ℂ) * Complex.I) * u i =
          Complex.exp ((β (i + 1) : ℂ) * Complex.I) * u (i + 1) := h1.symm.trans h2
      rw [hu_step i] at h3
      have h4 : (Complex.exp ((α i : ℂ) * Complex.I) * u i) * star (u i) =
          (Complex.exp ((β (i + 1) : ℂ) * Complex.I) *
            (Complex.exp ((Δθ i : ℂ) * Complex.I) * u i)) * star (u i) :=
        congrArg (· * star (u i)) h3
      rw [mul_assoc, huu, mul_one, mul_assoc, mul_assoc, huu, mul_one] at h4
      rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub, h4, mul_div_cancel_left₀ _
        (Complex.exp_ne_zero _)]
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp_eq
    have hdiff : α i - β (i + 1) = Δθ i + (k : ℝ) * (2 * Real.pi) := by
      have him := congrArg Complex.im hk
      have hrhs : ((Δθ i : ℂ) * Complex.I + (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)).im =
          Δθ i + (k : ℝ) * (2 * Real.pi) := by
        have hrewrite : (Δθ i : ℂ) * Complex.I + (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) =
            (((Δθ i + (k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) := by
          push_cast; ring
        rw [hrewrite, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
          Complex.I_im, mul_one, mul_zero, add_zero]
      rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        mul_one, mul_zero, add_zero, hrhs] at him
      exact him
    have hΔ_pos : 0 < Δθ i := (hΔθ i).1
    have hΔ_lt : Δθ i < Real.pi / 2 := (hΔθ i).2
    have hlt1 : α i - β (i + 1) - Δθ i < 2 * Real.pi := by
      linarith [(hα_mem i).2, (hβ_mem (i + 1)).1, hΔ_pos, Real.pi_pos]
    have hgt1 : -(2 * Real.pi) < α i - β (i + 1) - Δθ i := by
      linarith [(hα_mem i).1, (hβ_mem (i + 1)).2, hΔ_lt, Real.pi_pos]
    have hk_lt : (k : ℝ) < (1 : ℤ) := by norm_num; nlinarith [Real.pi_pos]
    have hk_gt : ((-1 : ℤ) : ℝ) < k := by norm_num; nlinarith [Real.pi_pos]
    have hk0 : k = 0 := by
      have h1 : k < 1 := Int.cast_lt.mp hk_lt
      have h2 : -1 < k := Int.cast_lt.mp hk_gt
      omega
    rw [hk0, Int.cast_zero] at hdiff
    linarith
  have hsup : ∀ i : Fin (N + 1),
      0 < (star (v i) * toComplex (p₀ - q i)).im ∧
        ∀ x ∈ r.convexBody, 0 ≤ (star (v i) * toComplex (x - q i)).im :=
    fun i ↦ r.supporting_halfplane_of_strictMonoOn hp₀ hδ₀ hball hθ_cont hθ_mono hθ_eq
      (hτ_S i).1 (hτ_S i).2
  have hvu_pos : ∀ i : Fin (N + 1), 0 < (v i * star (u i)).im := by
    intro i
    have h1 := (hsup i).1
    have hconj := Complex.conj_im (star (v i) * toComplex (p₀ - q i))
    rw [← Complex.star_def, star_mul, star_star] at hconj
    have hw_neg : toComplex (p₀ - q i) = -w i := by
      dsimp [w]; rw [← neg_sub (q i) p₀, toComplex_neg]
    have hstar_w : star (w i) = (ρ i : ℂ) * star (u i) := by
      rw [hw_polar i, Complex.star_def, map_mul, Complex.conj_ofReal]
    rw [hw_neg] at h1
    rw [hw_neg, star_neg, hstar_w, neg_mul, Complex.neg_im] at hconj
    have h2 : 0 < (((ρ i : ℂ) * star (u i)) * v i).im := by linarith
    have hcomm : ((ρ i : ℂ) * star (u i)) * v i = (ρ i : ℂ) * (v i * star (u i)) := by ring
    rw [hcomm, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] at h2
    exact pos_of_mul_pos_right h2 (hρ_pos i).le
  let η : Fin (N + 1) → ℝ := fun i ↦ Complex.arg (v i * star (u i))
  have hη_mem : ∀ i : Fin (N + 1), η i ∈ Set.Ioo 0 Real.pi :=
    fun i ↦ mem_Ioo_pi_of_im_pos (hvu_pos i)
  have hv_η : ∀ i : Fin (N + 1), v i = Complex.exp ((η i : ℂ) * Complex.I) * u i := by
    intro i
    have hnorm1 : ‖v i * star (u i)‖ = 1 := by
      rw [norm_mul, hv_norm i, Complex.star_def, Complex.norm_conj, hu_norm i, mul_one]
    have harg := Complex.norm_mul_exp_arg_mul_I (v i * star (u i))
    rw [hnorm1, Complex.ofReal_one, one_mul] at harg
    have huu : star (u i) * u i = 1 := by
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu_norm i,
        one_pow, Complex.ofReal_one]
    calc v i = v i * (star (u i) * u i) := by rw [huu, mul_one]
      _ = (v i * star (u i)) * u i := (mul_assoc _ _ _).symm
      _ = Complex.exp ((η i : ℂ) * Complex.I) * u i := by rw [harg]
  have hcv_nonneg : ∀ i : Fin (N + 1), 0 ≤ (c i * star (v i)).im := by
    intro i
    have h1 := (hsup i).2 (q (i + 1))
      (r.mapsTo_convexBody (Set.Ioo_subset_Icc_self (hτ_S (i + 1)).1))
    have hd_eq : toComplex (q (i + 1) - q i) = d i := by
      dsimp [d, w]; rw [← toComplex_sub]; congr 1; module
    rw [hd_eq] at h1
    have hci : c i * star (v i) = (((‖d i‖⁻¹ : ℝ) : ℂ) * (star (v i) * d i)) := by
      dsimp [c]; rw [Complex.ofReal_inv]; ring
    rw [hci, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    exact mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) h1
  have hvc_nonneg : ∀ i : Fin (N + 1), 0 ≤ (v i * star (c (i - 1))).im := by
    intro i
    have h1 := (hsup i).2 (q (i - 1))
      (r.mapsTo_convexBody (Set.Ioo_subset_Icc_self (hτ_S (i - 1)).1))
    have hd_eq : toComplex (q (i - 1) - q i) = -d (i - 1) := by
      dsimp [d, w]
      rw [sub_add_cancel, ← toComplex_sub, ← toComplex_neg]
      congr 1; module
    rw [hd_eq, mul_neg, Complex.neg_im] at h1
    have hconj := Complex.conj_im (star (v i) * d (i - 1))
    rw [← Complex.star_def, star_mul, star_star, mul_comm (star (d (i - 1)))] at hconj
    have h2 : 0 ≤ (v i * star (d (i - 1))).im := by linarith
    have hc_def : v i * star (c (i - 1)) =
        (((‖d (i - 1)‖⁻¹ : ℝ) : ℂ) * (v i * star (d (i - 1)))) := by
      have hstar_c : star (c (i - 1)) = star (d (i - 1)) / (‖d (i - 1)‖ : ℂ) := by
        dsimp [c]
        rw [map_div₀, Complex.conj_ofReal]
      rw [hstar_c, Complex.ofReal_inv]
      ring
    rw [hc_def, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    exact mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) h2
  have hηβ_nonneg : ∀ i : Fin (N + 1), 0 ≤ η i - β i := by
    intro i
    have hexp : v i * star (c (i - 1)) =
        Complex.exp (((η i - β i : ℝ) : ℂ) * Complex.I) := by
      have hstar_c : star (c (i - 1)) =
          Complex.exp (((-β i : ℝ) : ℂ) * Complex.I) * star (u i) := by
        rw [hc_β i, star_mul, hstar_exp (β i), mul_comm]
      rw [hv_η i, hstar_c]
      have huu : u i * star (u i) = 1 := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu_norm i, one_pow,
          Complex.ofReal_one]
      calc Complex.exp ((η i : ℂ) * Complex.I) * u i *
            (Complex.exp (((-β i : ℝ) : ℂ) * Complex.I) * star (u i))
          = Complex.exp ((η i : ℂ) * Complex.I) * Complex.exp (((-β i : ℝ) : ℂ) * Complex.I) *
              (u i * star (u i)) := by ring
        _ = Complex.exp (((η i - β i : ℝ) : ℂ) * Complex.I) := by
              rw [huu, mul_one, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add,
                ← sub_eq_add_neg]
    have hsin_nonneg : 0 ≤ Real.sin (η i - β i) := by
      have h1 := hvc_nonneg i
      rw [hexp, Complex.exp_ofReal_mul_I_im] at h1
      exact h1
    by_contra! hneg
    have hgt_neg_pi : -Real.pi < η i - β i := by linarith [(hη_mem i).1, (hβ_mem i).2]
    exact (Real.sin_neg_of_neg_of_neg_pi_lt hneg hgt_neg_pi).not_ge hsin_nonneg
  have haη_nonneg : ∀ i : Fin (N + 1), 0 ≤ α i - η i := by
    intro i
    have hexp : c i * star (v i) =
        Complex.exp (((α i - η i : ℝ) : ℂ) * Complex.I) := by
      have hstar_v : star (v i) =
          Complex.exp (((-η i : ℝ) : ℂ) * Complex.I) * star (u i) := by
        rw [hv_η i, star_mul, hstar_exp (η i), mul_comm]
      rw [hc_α i, hstar_v]
      have huu : u i * star (u i) = 1 := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu_norm i, one_pow,
          Complex.ofReal_one]
      calc Complex.exp ((α i : ℂ) * Complex.I) * u i *
            (Complex.exp (((-η i : ℝ) : ℂ) * Complex.I) * star (u i))
          = Complex.exp ((α i : ℂ) * Complex.I) * Complex.exp (((-η i : ℝ) : ℂ) * Complex.I) *
              (u i * star (u i)) := by ring
        _ = Complex.exp (((α i - η i : ℝ) : ℂ) * Complex.I) := by
              rw [huu, mul_one, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add,
                ← sub_eq_add_neg]
    have hsin_nonneg : 0 ≤ Real.sin (α i - η i) := by
      have h1 := hcv_nonneg i
      rw [hexp, Complex.exp_ofReal_mul_I_im] at h1
      exact h1
    by_contra! hneg
    have hgt_neg_pi : -Real.pi < α i - η i := by linarith [(hα_mem i).1, (hη_mem i).2]
    exact (Real.sin_neg_of_neg_of_neg_pi_lt hneg hgt_neg_pi).not_ge hsin_nonneg
  have hnorm_v : ∀ i : Fin (N + 1),
      ‖deriv r.curve (τ (i + 1)) - deriv r.curve (τ i)‖ ≤
        (η (i + 1) - β (i + 1)) + (α i - η i) := by
    intro i
    have h1 : ‖deriv r.curve (τ (i + 1)) - deriv r.curve (τ i)‖ = ‖v (i + 1) - v i‖ := by
      dsimp [v]; rw [← toComplex_sub, norm_toComplex]
    have h2 : ‖v (i + 1) - v i‖ = ‖v (i + 1) * star (v i) - 1‖ := by
      have hvv : v i * star (v i) = 1 := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hv_norm i, one_pow,
          Complex.ofReal_one]
      calc ‖v (i + 1) - v i‖
          = ‖v (i + 1) - v i‖ * ‖star (v i)‖ := by
              rw [Complex.star_def, Complex.norm_conj, hv_norm i, mul_one]
        _ = ‖(v (i + 1) - v i) * star (v i)‖ := (norm_mul _ _).symm
        _ = ‖v (i + 1) * star (v i) - 1‖ := by rw [sub_mul, hvv]
    have h3 : v (i + 1) * star (v i) =
        Complex.exp ((((η (i + 1) - β (i + 1)) + (α i - η i) : ℝ) : ℂ) * Complex.I) := by
      have hcc : star (c i) * c i = 1 := by
        rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hc_norm i,
          one_pow, Complex.ofReal_one]
      have hA : v (i + 1) * star (c i) =
          Complex.exp (((η (i + 1) - β (i + 1) : ℝ) : ℂ) * Complex.I) := by
        have hstar_c : star (c i) =
            Complex.exp (((-β (i + 1) : ℝ) : ℂ) * Complex.I) * star (u (i + 1)) := by
          have hic : i = (i + 1) - 1 := (add_sub_cancel_right i 1).symm
          rw [hic, hc_β (i + 1), add_sub_cancel_right, star_mul, hstar_exp (β (i + 1)), mul_comm]
        rw [hv_η (i + 1), hstar_c]
        have huu : u (i + 1) * star (u (i + 1)) = 1 := by
          rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu_norm (i + 1),
            one_pow, Complex.ofReal_one]
        calc _ = Complex.exp ((η (i + 1) : ℂ) * Complex.I) *
              Complex.exp (((-β (i + 1) : ℝ) : ℂ) * Complex.I) * (u (i + 1) * star (u (i + 1))) :=
              by ring
          _ = _ := by
              rw [huu, mul_one, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add,
                ← sub_eq_add_neg]
      have hB : c i * star (v i) = Complex.exp (((α i - η i : ℝ) : ℂ) * Complex.I) := by
        have hstar_v : star (v i) =
            Complex.exp (((-η i : ℝ) : ℂ) * Complex.I) * star (u i) := by
          rw [hv_η i, star_mul, hstar_exp (η i), mul_comm]
        rw [hc_α i, hstar_v]
        have huu : u i * star (u i) = 1 := by
          rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu_norm i, one_pow,
            Complex.ofReal_one]
        calc _ = Complex.exp ((α i : ℂ) * Complex.I) *
              Complex.exp (((-η i : ℝ) : ℂ) * Complex.I) * (u i * star (u i)) := by ring
          _ = _ := by
              rw [huu, mul_one, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add,
                ← sub_eq_add_neg]
      calc v (i + 1) * star (v i)
          = v (i + 1) * (star (c i) * c i) * star (v i) := by rw [hcc, mul_one]
        _ = (v (i + 1) * star (c i)) * (c i * star (v i)) := by ring
        _ = Complex.exp (((η (i + 1) - β (i + 1) : ℝ) : ℂ) * Complex.I) *
              Complex.exp (((α i - η i : ℝ) : ℂ) * Complex.I) := by rw [hA, hB]
        _ = Complex.exp ((((η (i + 1) - β (i + 1)) + (α i - η i) : ℝ) : ℂ) * Complex.I) := by
              rw [← Complex.exp_add, ← add_mul, ← Complex.ofReal_add]
    rw [h1, h2, h3]
    have hnonneg : 0 ≤ (η (i + 1) - β (i + 1)) + (α i - η i) :=
      add_nonneg (hηβ_nonneg (i + 1)) (haη_nonneg i)
    exact (norm_exp_ofReal_mul_I_sub_one_le _).trans_eq (abs_of_nonneg hnonneg)
  have hshift1 : ∑ i : Fin (N + 1), (η (i + 1) - β (i + 1)) = ∑ i : Fin (N + 1), (η i - β i) :=
    Fintype.sum_equiv (Equiv.addRight 1) _ _ fun _ ↦ rfl
  have hshift2 : ∑ i : Fin (N + 1), β (i + 1) = ∑ i : Fin (N + 1), β i :=
    Fintype.sum_equiv (Equiv.addRight 1) _ _ fun _ ↦ rfl
  have hsub_eq : (∑ i : Fin (N + 1), α i) - ∑ i : Fin (N + 1), β (i + 1) =
      ∑ i : Fin (N + 1), (α i - β (i + 1)) := by
    rw [Finset.sum_sub_distrib]
  calc ∑ i : Fin (N + 1), ‖deriv r.curve (τ (i + 1)) - deriv r.curve (τ i)‖
      ≤ ∑ i : Fin (N + 1), ((η (i + 1) - β (i + 1)) + (α i - η i)) :=
        Finset.sum_le_sum fun i _ ↦ hnorm_v i
    _ = (∑ i : Fin (N + 1), (η (i + 1) - β (i + 1))) + ∑ i : Fin (N + 1), (α i - η i) :=
        Finset.sum_add_distrib
    _ = (∑ i : Fin (N + 1), (η i - β i)) + ∑ i : Fin (N + 1), (α i - η i) := by rw [hshift1]
    _ = ∑ i : Fin (N + 1), ((η i - β i) + (α i - η i)) := Finset.sum_add_distrib.symm
    _ = ∑ i : Fin (N + 1), (α i - β i) :=
        Finset.sum_congr rfl fun i _ ↦ by ring
    _ = (∑ i : Fin (N + 1), α i) - ∑ i : Fin (N + 1), β i := by rw [Finset.sum_sub_distrib]
    _ = (∑ i : Fin (N + 1), α i) - ∑ i : Fin (N + 1), β (i + 1) := by rw [← hshift2]
    _ = ∑ i : Fin (N + 1), (α i - β (i + 1)) := hsub_eq
    _ = ∑ i : Fin (N + 1), Δθ i := Finset.sum_congr rfl fun i _ ↦ hαβ_Δθ i
    _ = 2 * Real.pi := sum_cyclicDelta θ τ

private lemma eDerivVariationOn_le_two_pi_of_strictMonoOn
    {D : Set (EuclideanSpace ℝ (Fin 2))} (r : PlanarConvexCurve D)
    {p₀ : EuclideanSpace ℝ (Fin 2)} (hp₀ : p₀ ∈ interior r.convexBody)
    {δ₀ : ℝ} (hδ₀ : 0 < δ₀) (hball : Metric.ball p₀ δ₀ ⊆ interior r.convexBody)
    {θ : ℝ → ℝ} (hθ_cont : Continuous θ) (hθ_mono : StrictMonoOn θ (Set.Icc 0 r.T))
    (hθ_end : θ r.T = θ 0 + 2 * Real.pi)
    (hθ_eq : ∀ s ∈ Set.Icc 0 r.T,
      toComplex (r.curve s - p₀) =
        (‖toComplex (r.curve s - p₀)‖ : ℂ) * Complex.exp ((θ s : ℂ) * Complex.I)) :
    Analysis.eDerivVariationOn r.curve 0 r.T ≤ ENNReal.ofReal (2 * Real.pi) := by
  rw [Analysis.eDerivVariationOn_def, eVariationOn.eVariationOn_eq_strictMonoOn]
  refine iSup_le fun ⟨m, t, ht_mono, ht_mem⟩ ↦ ?_
  rcases eq_or_ne m 0 with rfl | hm0
  · simp
  have hm : 1 ≤ m := Nat.pos_of_ne_zero hm0
  obtain ⟨N, hN, τ, φ, hφ_mono, hφ_eq, hτ_S, hΔθ⟩ :=
    refine_partition_small_angle r hθ_cont hθ_mono hθ_end hm ht_mono ht_mem
  let g : ℕ → EuclideanSpace ℝ (Fin 2) :=
    fun k ↦ deriv r.curve (τ ⟨min k N, Nat.lt_succ_of_le (min_le_right k N)⟩)
  have hg_eq : ∀ i : Fin (N + 1), g i.val = deriv r.curve (τ i) := fun i ↦ by
    dsimp [g]; congr 2; ext; exact min_eq_left (Nat.lt_succ_iff.mp i.2)
  have hsum_edist :
      ∑ j ∈ Finset.range m, edist (deriv r.curve (t (j + 1))) (deriv r.curve (t j)) ≤
        ∑ k ∈ Finset.range N, edist (g (k + 1)) (g k) := by
    have h1 := sum_edist_subseq_le g φ hφ_mono
    have hdom : ∑ j ∈ Finset.range m, edist (deriv r.curve (t (j + 1))) (deriv r.curve (t j)) =
        ∑ j : Fin m, edist (g (φ j.succ)) (g (φ j.castSucc)) := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hg_eq (φ j.succ), hg_eq (φ j.castSucc), hφ_eq j.succ, hφ_eq j.castSucc]
      rfl
    rw [hdom]
    exact h1
  have hsum_cast :
      (∑ k ∈ Finset.range N, edist (g (k + 1)) (g k)) =
      ∑ j : Fin N, edist (deriv r.curve (τ (j.castSucc + 1))) (deriv r.curve (τ j.castSucc)) := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hisucc : (j.castSucc : Fin (N + 1)) + 1 = j.succ := by
      ext
      simp only [Fin.val_add, Fin.val_castSucc, fin_val_one_of_pos hN, Fin.val_succ]
      exact Nat.mod_eq_of_lt (Nat.succ_lt_succ j.2)
    rw [hisucc, ← hg_eq j.succ, ← hg_eq j.castSucc]
    rfl
  have hsum_fin :
      (∑ j : Fin N, edist (deriv r.curve (τ (j.castSucc + 1))) (deriv r.curve (τ j.castSucc))) ≤
        ∑ i : Fin (N + 1), edist (deriv r.curve (τ (i + 1))) (deriv r.curve (τ i)) := by
    rw [Fin.sum_univ_castSucc (fun i : Fin (N + 1) ↦
      edist (deriv r.curve (τ (i + 1))) (deriv r.curve (τ i)))]
    exact le_add_of_nonneg_right zero_le
  have hsum_real := sum_norm_deriv_sub_le_two_pi_of_fine r hp₀ hδ₀ hball hθ_cont hθ_mono hθ_eq
    hN τ hτ_S hΔθ
  have hsum_enn :
      (∑ i : Fin (N + 1), edist (deriv r.curve (τ (i + 1))) (deriv r.curve (τ i))) ≤
        ENNReal.ofReal (2 * Real.pi) := by
    have heq : (∑ i : Fin (N + 1), edist (deriv r.curve (τ (i + 1))) (deriv r.curve (τ i))) =
        ENNReal.ofReal (∑ i : Fin (N + 1),
          ‖deriv r.curve (τ (i + 1)) - deriv r.curve (τ i)‖) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ norm_nonneg _]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [edist_dist, dist_eq_norm]
    rw [heq]
    exact ENNReal.ofReal_le_ofReal hsum_real
  exact hsum_edist.trans (hsum_cast.le.trans (hsum_fin.trans hsum_enn))

/-! ### 2. Time-reversal reduction and public variation API -/

private noncomputable def reversePlanarConvexCurve {D : Set (EuclideanSpace ℝ (Fin 2))}
    (r : PlanarConvexCurve D) : PlanarConvexCurve D where
  T := r.T
  hT := r.hT
  curve := fun t ↦ r.curve (r.T - t)
  closed := by simp [r.closed]
  unitSpeed := by
    rw [HasUnitSpeedOn, hasConstantSpeedOnWith_iff_ordered]
    intro x hx y hy hxy
    have hinter : Set.Icc 0 r.T ∩ Set.Icc x y = Set.Icc x y :=
      Set.inter_eq_right.mpr (Set.Icc_subset_Icc hx.1 hy.2)
    rw [hinter]
    let ψ : ℝ → ℝ := fun t ↦ r.T - t
    have hanti : AntitoneOn ψ (Set.Icc x y) := fun a _ b _ hab ↦ by dsimp [ψ]; linarith
    have him : ψ '' Set.Icc x y = Set.Icc (r.T - y) (r.T - x) := by
      ext u
      simp only [Set.mem_image, Set.mem_Icc, ψ]
      constructor
      · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩; exact ⟨by linarith, by linarith⟩
      · rintro ⟨hu1, hu2⟩; exact ⟨r.T - u, ⟨by linarith, by linarith⟩, by ring⟩
    change eVariationOn (r.curve ∘ ψ) (Set.Icc x y) = ENNReal.ofReal ((1 : ℝ≥0) * (y - x))
    rw [eVariationOn.comp_eq_of_antitoneOn r.curve ψ hanti, him]
    have hsub1 : r.T - y ∈ Set.Icc 0 r.T := ⟨by linarith [hy.2], by linarith [hy.1]⟩
    have hsub2 : r.T - x ∈ Set.Icc 0 r.T := ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have h1 := r.unitSpeed hsub1 hsub2
    have hinter2 : Set.Icc 0 r.T ∩ Set.Icc (r.T - y) (r.T - x) = Set.Icc (r.T - y) (r.T - x) :=
      Set.inter_eq_right.mpr (Set.Icc_subset_Icc hsub1.1 hsub2.2)
    rw [hinter2] at h1
    rw [h1]
    congr 1
    ring
  unitDeriv := by
    intro t ht hd
    let ψ : ℝ → ℝ := fun s ↦ r.T - s
    have hψ_deriv : HasDerivAt ψ (-1) t := by
      simpa [ψ] using (hasDerivAt_id t).const_sub r.T
    have hφ_deriv : HasDerivAt ψ (-1) (ψ t) := by
      simpa [ψ] using (hasDerivAt_id (ψ t)).const_sub r.T
    have hψψ : ψ (ψ t) = t := by dsimp [ψ]; ring
    have hd_ψt : DifferentiableAt ℝ (fun s ↦ r.curve (r.T - s)) (ψ (ψ t)) := hψψ.symm ▸ hd
    have hcomp_diff : DifferentiableAt ℝ ((fun s ↦ r.curve (r.T - s)) ∘ ψ) (ψ t) :=
      hd_ψt.comp (ψ t) hφ_deriv.differentiableAt
    have hcomp_eq : (fun s ↦ r.curve (r.T - s)) ∘ ψ = r.curve := funext fun u ↦ by
      simp only [Function.comp_apply, ψ]; ring_nf
    have hdr : DifferentiableAt ℝ r.curve (ψ t) := hcomp_eq ▸ hcomp_diff
    have hderiv_eq : deriv (fun s ↦ r.curve (r.T - s)) t = (-1 : ℝ) • deriv r.curve (r.T - t) :=
      (hdr.hasDerivAt.scomp t hψ_deriv).deriv
    rw [hderiv_eq, norm_smul, norm_neg, norm_one, one_mul]
    exact r.unitDeriv (r.T - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩ hdr
  convexBody := r.convexBody
  isConvexBody := r.isConvexBody
  subset_domain := r.subset_domain
  bijOn_frontier := by
    refine ⟨?_, ?_, ?_⟩
    · intro t ht
      by_cases ht0 : t = 0
      · subst ht0; simpa [r.closed] using r.mapsTo_frontier ⟨le_rfl, r.hT⟩
      · have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
        exact r.mapsTo_frontier ⟨by linarith [ht.2], by linarith⟩
    · intro t₁ ht₁ t₂ ht₂ heq
      let s₁ : ℝ := if t₁ = 0 then 0 else r.T - t₁
      let s₂ : ℝ := if t₂ = 0 then 0 else r.T - t₂
      have hs₁_mem : s₁ ∈ Set.Ico 0 r.T := by
        dsimp [s₁]; split_ifs with h
        · exact ⟨le_rfl, r.hT⟩
        · have hpos : 0 < t₁ := lt_of_le_of_ne ht₁.1 (Ne.symm h)
          exact ⟨by linarith [ht₁.2], by linarith⟩
      have hs₂_mem : s₂ ∈ Set.Ico 0 r.T := by
        dsimp [s₂]; split_ifs with h
        · exact ⟨le_rfl, r.hT⟩
        · have hpos : 0 < t₂ := lt_of_le_of_ne ht₂.1 (Ne.symm h)
          exact ⟨by linarith [ht₂.2], by linarith⟩
      have hcur₁ : r.curve s₁ = r.curve (r.T - t₁) := by
        dsimp [s₁]; split_ifs with h
        · rw [h, sub_zero, r.closed]
        · rfl
      have hcur₂ : r.curve s₂ = r.curve (r.T - t₂) := by
        dsimp [s₂]; split_ifs with h
        · rw [h, sub_zero, r.closed]
        · rfl
      have hs_eq : s₁ = s₂ := r.injOn hs₁_mem hs₂_mem (hcur₁.trans (heq.trans hcur₂.symm))
      dsimp [s₁, s₂] at hs_eq
      split_ifs at hs_eq with h1 h2 h2
      · exact h1.trans h2.symm
      · exfalso; linarith [ht₂.2]
      · exfalso; linarith [ht₁.2]
      · linarith
    · intro y hy
      obtain ⟨s, hs, rfl⟩ := r.surjOn hy
      by_cases hs0 : s = 0
      · subst hs0
        refine ⟨0, ⟨le_rfl, r.hT⟩, ?_⟩
        simp [r.closed]
      · have hs_pos : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hs0)
        refine ⟨r.T - s, ⟨by linarith [hs.2], by linarith⟩, ?_⟩
        simp

/-- **Universal `2 * π` derivative total variation bound** for planar convex curves: for every
`r : PlanarConvexCurve D`,
`Analysis.eDerivVariationOn r.curve 0 r.T ≤ ENNReal.ofReal (2 * Real.pi)`. -/
theorem PlanarConvexCurve.eDerivVariationOn_le_two_pi {D : Set (EuclideanSpace ℝ (Fin 2))}
    (r : PlanarConvexCurve D) :
    Analysis.eDerivVariationOn r.curve 0 r.T ≤ ENNReal.ofReal (2 * Real.pi) := by
  obtain ⟨p₀, hp₀, δ₀, hδ₀, hball, θ, hθ_cont, hθ_eq, horient⟩ := r.exists_monotone_angle_lift
  rcases horient with ⟨hmono, hend⟩ | ⟨hanti, hend⟩
  · exact eDerivVariationOn_le_two_pi_of_strictMonoOn r hp₀ hδ₀ hball hθ_cont hmono hend hθ_eq
  · let r_rev := reversePlanarConvexCurve r
    let θ_rev : ℝ → ℝ := fun t ↦ θ (r.T - t)
    have hθ_rev_cont : Continuous θ_rev := hθ_cont.comp (continuous_const.sub continuous_id)
    have hθ_rev_mono : StrictMonoOn θ_rev (Set.Icc 0 r_rev.T) := by
      intro t₁ ht₁ t₂ ht₂ h
      have hT : r_rev.T = r.T := rfl
      rw [hT] at ht₁ ht₂
      exact hanti ⟨by linarith [ht₂.2], by linarith [ht₂.1]⟩
        ⟨by linarith [ht₁.2], by linarith [ht₁.1]⟩ (by linarith)
    have hθ_rev_end : θ_rev r_rev.T = θ_rev 0 + 2 * Real.pi := by
      have hT : r_rev.T = r.T := rfl
      dsimp [θ_rev]
      rw [hT, sub_self, sub_zero]
      linarith
    have hθ_rev_eq : ∀ s ∈ Set.Icc 0 r_rev.T,
        toComplex (r_rev.curve s - p₀) =
          (‖toComplex (r_rev.curve s - p₀)‖ : ℂ) * Complex.exp ((θ_rev s : ℂ) * Complex.I) := by
      intro s hs
      have hT : r_rev.T = r.T := rfl
      rw [hT] at hs
      exact hθ_eq (r.T - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have hvar_rev := eDerivVariationOn_le_two_pi_of_strictMonoOn r_rev hp₀ hδ₀ hball
      hθ_rev_cont hθ_rev_mono hθ_rev_end hθ_rev_eq
    have hcomp_sub := Analysis.eDerivVariationOn_comp_sub r.curve 0 r.T
    rw [zero_add] at hcomp_sub
    have hcurve_rev : r_rev.curve = fun s ↦ r.curve (r.T - s) := rfl
    have hT : r_rev.T = r.T := rfl
    rw [hcurve_rev, hT, hcomp_sub] at hvar_rev
    exact hvar_rev

/-- Every planar convex arc-length curve has finite derivative total variation on `(0, r.T)`. -/
theorem PlanarConvexCurve.eDerivVariationOn_lt_top {D : Set (EuclideanSpace ℝ (Fin 2))}
    (r : PlanarConvexCurve D) :
    Analysis.eDerivVariationOn r.curve 0 r.T < ⊤ :=
  r.eDerivVariationOn_le_two_pi.trans_lt ENNReal.ofReal_lt_top

/-- **Real-valued `2 * π` derivative total variation bound** for planar convex curves:
`Analysis.derivVariationOn r.curve 0 r.T ≤ 2 * Real.pi`. -/
theorem PlanarConvexCurve.derivVariationOn_le_two_pi {D : Set (EuclideanSpace ℝ (Fin 2))}
    (r : PlanarConvexCurve D) :
    Analysis.derivVariationOn r.curve 0 r.T ≤ 2 * Real.pi := by
  rw [Analysis.derivVariationOn_def]
  have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top r.eDerivVariationOn_le_two_pi
  rwa [ENNReal.toReal_ofReal (by positivity)] at hle

end Convex
