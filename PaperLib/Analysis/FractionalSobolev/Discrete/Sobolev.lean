module

public import PaperLib.Analysis.FractionalSobolev.Discrete.Defs

import PaperLib.Analysis.FractionalSobolev.Discrete.CutoffKernel
import PaperLib.Analysis.FractionalSobolev.DiscreteHolder
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Order.Filter.AtTopBot.Finset
import TauCeti.Analysis.MeanInequalities

/-!
# Discrete Fractional Sobolev Embeddings on `hℤ`

This module proves the discrete fractional Sobolev inequalities on the uniform grid `hℤ` (`h > 0`)
with scale-invariant constants independent of the mesh size `h`.

## Main definitions

* `PaperLib.DiscreteSobolev.discreteFractionalExp`: critical discrete fractional Sobolev exponent
  `p_θ^* = p / max (1 - p * θ) 0`.

## Main results

* `PaperLib.DiscreteSobolev.dyadic_tail_algebra_le`: dyadic level-set tail inequality for bounded
  nonnegative non-increasing sequences vanishing for `k ≥ N`.
* `PaperLib.DiscreteSobolev.discreteSobolev_subcritical`: for `p ≥ 1`, `θ > 0`, `p * θ < 1`,
  `‖f‖_{ℓ^{p_θ^*}_h} ≤ C(p, θ) * [f]_{W^{θ,p}_h}` uniformly in `h > 0`.
* `PaperLib.DiscreteSobolev.discreteSobolev_critical_or_super`,
  `PaperLib.DiscreteSobolev.discreteSobolev_p2`: critical and supercritical embeddings (`1 ≤ p * θ`)
  into `ℓ^q_h` for all `q ≥ p`, and the `p = 2` specialization.

## References

* E. Di Nezza, G. Palatucci, E. Valdinoci, *Hitchhiker's guide to the fractional Sobolev spaces*,
  Bull. Sci. Math. 136 (2012), 521–573, DOI `10.1016/j.bulsci.2011.12.004`.
* G. Palatucci, A. Pisante, *Improved Sobolev embeddings, profile decomposition, and
  concentration-compactness for fractional Sobolev spaces*, Calc. Var. Partial Differential
  Equations 50 (2014), 799–829, DOI `10.1007/s00526-013-0656-y`.
-/

public section

noncomputable section

open Filter Finset
open scoped Topology

namespace PaperLib.DiscreteSobolev

/-! ### 1. Dyadic Level-Set Algebra and Discrete Fractional Sobolev Inequalities -/

/-- Critical discrete fractional Sobolev exponent `p_θ^* = p / max (1 - p * θ) 0`. -/
def discreteFractionalExp (p θ : ℝ) : ℝ :=
  p / max (1 - p * θ) 0

@[grind =]
theorem discreteFractionalExp_def (p θ : ℝ) :
    discreteFractionalExp p θ = p / max (1 - p * θ) 0 := by
  rfl

theorem discreteFractionalExp_eq_div {p θ : ℝ} (h : p * θ < 1) :
    discreteFractionalExp p θ = p / (1 - p * θ) := by
  rw [discreteFractionalExp_def, max_eq_left (sub_nonneg.mpr h.le)]

theorem lt_discreteFractionalExp {p θ : ℝ} (hp : 0 < p) (hθ : 0 < θ) (h : p * θ < 1) :
    p < discreteFractionalExp p θ := by
  rw [discreteFractionalExp_eq_div h]
  have hden_pos : 0 < 1 - p * θ := sub_pos.mpr h
  have hden_lt : 1 - p * θ < 1 := by linarith [mul_pos hp hθ]
  exact lt_div_iff₀ hden_pos |>.mpr (by nlinarith)

theorem discreteFractionalExp_pos {p θ : ℝ} (hp : 0 < p) (h : p * θ < 1) :
    0 < discreteFractionalExp p θ := by
  rw [discreteFractionalExp_eq_div h]
  exact div_pos hp (sub_pos.mpr h)

/-- Dyadic level-set algebra inequality: for `s ∈ (0, 1)`, `T > 1`, and a bounded nonnegative
non-increasing sequence `a : ℤ → ℝ` vanishing for `k ≥ N`,
`∑' k : ℤ, a k ^ (1 - s) * T ^ k` is bounded by `T ^ (1 / (1 - s))` times
`∑' k : ℤ, (if a k = 0 then 0 else a (k + 1) * a k ^ (-s) * T ^ k)`. -/
theorem dyadic_tail_algebra_le {s T : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hT : 1 < T)
    {a : ℤ → ℝ} {N : ℤ} (ha : ∀ k : ℤ, 0 ≤ a k) (hM : ∃ M : ℝ, ∀ k : ℤ, a k ≤ M)
    (hanti : Antitone a) (hzero : ∀ k ≥ N, a k = 0) :
    Summable (fun k : ℤ ↦ a k ^ (1 - s) * T ^ k) ∧
      Summable (fun k : ℤ ↦ if a k = 0 then 0 else a (k + 1) * a k ^ (-s) * T ^ k) ∧
      ∑' k : ℤ, a k ^ (1 - s) * T ^ k ≤
        T ^ (1 / (1 - s)) *
          ∑' k : ℤ, (if a k = 0 then 0 else a (k + 1) * a k ^ (-s) * T ^ k) := by
  obtain ⟨M, hMle⟩ := hM
  have h1s : 0 < 1 - s := sub_pos.mpr hs1
  have hTpos : 0 < T := zero_lt_one.trans hT
  let eN : ℕ ≃ {k : ℤ // k < N} :=
    { toFun := fun m ↦ ⟨N - 1 - (m : ℤ), by omega⟩
      invFun := fun ⟨k, hk⟩ ↦ (N - 1 - k).toNat
      left_inv := fun m ↦ by simp
      right_inv := fun ⟨k, hk⟩ ↦ by ext; simp; omega }
  let g : ℤ → ℝ := fun k ↦ if k < N then M ^ (1 - s) * T ^ k else 0
  have hg_sub : Summable fun m : ℕ ↦ g (eN m).1 := by
    have hgeom : Summable fun m : ℕ ↦ (M ^ (1 - s) * T ^ (N - 1)) * (T⁻¹) ^ m :=
      (summable_geometric_of_lt_one (inv_nonneg.mpr hTpos.le)
        (inv_lt_one_of_one_lt₀ hT)).mul_left _
    refine hgeom.congr fun m ↦ ?_
    have hlt : N - 1 - (m : ℤ) < N := by omega
    simp only [g, eN, Equiv.coe_fn_mk, sub_eq_add_neg, zpow_add₀ hTpos.ne',
      zpow_neg, zpow_natCast, inv_pow, mul_assoc]
    exact (ite_eq_left_iff.mpr fun hnot ↦ absurd hlt hnot).symm
  have hg_sub' : Summable (fun x : {k : ℤ // k < N} ↦ g x.1) := eN.summable_iff.mp hg_sub
  have hg_sum : Summable g := by
    rw [← (Subtype.val_injective (p := fun k : ℤ ↦ k < N)).summable_iff (by
      intro k hk
      simp only [Set.mem_range, Subtype.exists, exists_prop, exists_eq_right, not_lt] at hk
      simp [g, not_lt.mpr hk])]
    exact hg_sub'
  have hterm1_nn : ∀ k : ℤ, 0 ≤ a k ^ (1 - s) * T ^ k := fun k ↦
    mul_nonneg (Real.rpow_nonneg (ha k) _) (zpow_nonneg hTpos.le k)
  have hsum1 : Summable fun k : ℤ ↦ a k ^ (1 - s) * T ^ k := by
    refine Summable.of_nonneg_of_le hterm1_nn (fun k ↦ ?_) hg_sum
    by_cases hk : k < N
    · simp only [g, hk, ↓reduceIte]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (ha k) (hMle k) h1s.le) (zpow_nonneg hTpos.le k)
    · have hge : k ≥ N := not_lt.mp hk
      simp [g, hk, hzero k hge, Real.zero_rpow h1s.ne']
  have hterm2_nn : ∀ k : ℤ,
      0 ≤ (if a k = 0 then (0 : ℝ) else a (k + 1) * a k ^ (-s) * T ^ k) := fun k ↦ by
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (mul_nonneg (ha (k + 1)) (Real.rpow_nonneg (ha k) _))
        (zpow_nonneg hTpos.le k)
  have hterm2_le : ∀ k : ℤ,
      (if a k = 0 then (0 : ℝ) else a (k + 1) * a k ^ (-s) * T ^ k) ≤
        a k ^ (1 - s) * T ^ k := fun k ↦ by
    split_ifs with h0
    · exact hterm1_nn k
    · have hak : 0 < a k := lt_of_le_of_ne (ha k) (Ne.symm h0)
      have hpow : a k * a k ^ (-s) = a k ^ (1 - s) := by
        rw [← Real.rpow_one_add' hak.le (by linarith [hs1]), sub_eq_add_neg]
      have hle : a (k + 1) * a k ^ (-s) ≤ a k * a k ^ (-s) :=
        mul_le_mul_of_nonneg_right (hanti (by omega : k ≤ k + 1)) (Real.rpow_nonneg hak.le _)
      rw [hpow] at hle
      exact mul_le_mul_of_nonneg_right hle (zpow_nonneg hTpos.le k)
  have hsum2 : Summable fun k : ℤ ↦ if a k = 0 then (0 : ℝ) else a (k + 1) * a k ^ (-s) * T ^ k :=
    Summable.of_nonneg_of_le hterm2_nn hterm2_le hsum1
  refine ⟨hsum1, hsum2, ?_⟩
  set S : ℝ := ∑' k : ℤ, a k ^ (1 - s) * T ^ k
  set R : ℝ := ∑' k : ℤ, if a k = 0 then (0 : ℝ) else a (k + 1) * a k ^ (-s) * T ^ k
  have hS_nn : 0 ≤ S := tsum_nonneg hterm1_nn
  have hR_nn : 0 ≤ R := tsum_nonneg hterm2_nn
  rcases hS_nn.eq_or_lt with hS0 | hSpos
  · rw [← hS0]
    exact mul_nonneg (Real.rpow_nonneg hTpos.le _) hR_nn
  have hS_shift : S / T = ∑' k : ℤ, a (k + 1) ^ (1 - s) * T ^ k := by
    have h1 : S = T * ∑' k : ℤ, a (k + 1) ^ (1 - s) * T ^ k := by
      calc S = ∑' k : ℤ, a (k + 1) ^ (1 - s) * T ^ (k + 1) :=
            ((Equiv.addRight (1 : ℤ)).tsum_eq fun k ↦ a k ^ (1 - s) * T ^ k).symm
        _ = ∑' k : ℤ, T * (a (k + 1) ^ (1 - s) * T ^ k) := by
            congr 1 with k
            rw [zpow_add_one₀ hTpos.ne']
            ring
        _ = T * ∑' k : ℤ, a (k + 1) ^ (1 - s) * T ^ k := tsum_mul_left
    rw [h1, mul_div_cancel_left₀ _ hTpos.ne']
  let x : ℤ → ℝ := fun k ↦ if a k = 0 then 0 else a (k + 1) * a k ^ (-s) * T ^ k
  let y : ℤ → ℝ := fun k ↦ a k ^ (1 - s) * T ^ k
  have hfactor : ∀ k : ℤ, a (k + 1) ^ (1 - s) * T ^ k = x k ^ (1 - s) * y k ^ s := fun k ↦ by
    by_cases hak : a k = 0
    · have hak1 : a (k + 1) = 0 := le_antisymm ((hanti (by omega : k ≤ k + 1)).trans_eq hak)
        (ha (k + 1))
      simp [x, hak, hak1, Real.zero_rpow h1s.ne']
    · have hak_pos : 0 < a k := lt_of_le_of_ne (ha k) (Ne.symm hak)
      dsimp [x, y]
      rw [ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hak)]
      rw [Real.mul_rpow (mul_nonneg (ha (k + 1)) (Real.rpow_nonneg hak_pos.le _))
        (zpow_nonneg hTpos.le k),
        Real.mul_rpow (ha (k + 1)) (Real.rpow_nonneg hak_pos.le _),
        Real.mul_rpow (Real.rpow_nonneg hak_pos.le _) (zpow_nonneg hTpos.le k),
        ← Real.rpow_mul hak_pos.le, ← Real.rpow_mul hak_pos.le]
      have hT1 : ((T ^ k) ^ (1 - s)) * ((T ^ k) ^ s) = T ^ k := by
        rw [← Real.rpow_add (zpow_pos hTpos k), sub_add_cancel, Real.rpow_one]
      have ha_pow : a k ^ (-s * (1 - s)) * a k ^ ((1 - s) * s) = 1 := by
        rw [← Real.rpow_add hak_pos, show -s * (1 - s) + (1 - s) * s = 0 by ring, Real.rpow_zero]
      calc a (k + 1) ^ (1 - s) * T ^ k
          = a (k + 1) ^ (1 - s) * (a k ^ (-s * (1 - s)) * a k ^ ((1 - s) * s)) *
              ((T ^ k) ^ (1 - s) * (T ^ k) ^ s) := by rw [ha_pow, hT1, mul_one]
        _ = a (k + 1) ^ (1 - s) * a k ^ (-s * (1 - s)) * (T ^ k) ^ (1 - s) *
              (a k ^ ((1 - s) * s) * (T ^ k) ^ s) := by ring
  have hholder := PaperLib.Real.tsum_rpow_mul_rpow_le hterm2_nn hterm1_nn hsum2 hsum1 h1s.le hs0.le
    (by linarith)
  have hST_le : S / T ≤ R ^ (1 - s) * S ^ s := by
    rw [hS_shift]
    exact (tsum_congr hfactor).le.trans hholder
  have hS1s : S ^ (1 - s) ≤ T * R ^ (1 - s) := by
    have hSs_pos : 0 < S ^ s := Real.rpow_pos_of_pos hSpos s
    have hsplit : S = S ^ (1 - s) * S ^ s := by
      rw [← Real.rpow_add hSpos, sub_add_cancel, Real.rpow_one]
    have hdiv : S / (T * S ^ s) ≤ R ^ (1 - s) := by
      rw [div_mul_eq_div_div, div_le_iff₀ hSs_pos]
      exact hST_le
    have hEq : S ^ (1 - s) = S / S ^ s := by
      rw [eq_div_iff hSs_pos.ne']
      exact hsplit.symm
    calc S ^ (1 - s) = S / S ^ s := hEq
      _ = T * (S / (T * S ^ s)) := by field_simp [hTpos.ne', hSs_pos.ne']
      _ ≤ T * R ^ (1 - s) := mul_le_mul_of_nonneg_left hdiv hTpos.le
  have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg hS_nn _) hS1s (one_div_nonneg.mpr h1s.le)
  rw [← Real.rpow_mul hS_nn, mul_one_div_cancel h1s.ne', Real.rpow_one,
    Real.mul_rpow hTpos.le (Real.rpow_nonneg hR_nn _),
    ← Real.rpow_mul hR_nn, mul_one_div_cancel h1s.ne', Real.rpow_one] at hrpow
  exact hrpow

private lemma discreteSobolev_subcritical_finite_support {p θ h : ℝ} (hp : 1 ≤ p) (hθ0 : 0 < θ)
    (hpθ : p * θ < 1) (hh : 0 < h) {f : ℤ → ℝ} {M : ℕ}
    (hf : ∀ i : ℤ, (M : ℤ) < |i| → f i = 0) :
    discreteLpNorm h (discreteFractionalExp p θ) f ≤
      (4 * ((2 ^ p / (2 * ((2 / (p * θ)) * (3 / 2 : ℝ) ^ (-p * θ)) * (2 ^ p - 1))) *
        (2 ^ p) ^ (1 / (1 - p * θ))) ^ (1 / p)) * discreteWspSeminorm θ h p f := by
  have hppos : 0 < p := zero_lt_one.trans_le hp
  have hpθ_pos : 0 < p * θ := mul_pos hppos hθ0
  set q : ℝ := discreteFractionalExp p θ
  have hq_eq : q = p / (1 - p * θ) := discreteFractionalExp_eq_div hpθ
  have hq_pos : 0 < q := discreteFractionalExp_pos hppos hpθ
  have h1pθ : 0 < 1 - p * θ := sub_pos.mpr hpθ
  have hdiv_q : p / q = 1 - p * θ := by rw [hq_eq]; field_simp [hppos.ne', h1pθ.ne']
  have hmem_wsp : MemDiscreteWsp θ h p f := memDiscreteWsp_of_finite_support hθ0 hh hppos M hf
  set S_box : Finset ℤ := Finset.Icc (-(M : ℤ)) M
  have hf_outside : ∀ i : ℤ, i ∉ S_box → f i = 0 := fun i hi ↦ by
    apply hf
    simp only [S_box, Finset.mem_Icc, not_and, not_le] at hi
    by_cases hi0 : 0 ≤ i
    · rw [abs_of_nonneg hi0]; exact hi (by omega)
    · rw [abs_of_neg (not_le.mp hi0)]; omega
  let A : ℤ → Finset ℤ := fun k ↦ S_box.filter fun i ↦ (2 : ℝ) ^ k < |f i|
  let D : ℤ → Finset ℤ := fun k ↦ A k \ A (k + 1)
  let a : ℤ → ℝ := fun k ↦ ((A k).card : ℝ) * h
  let d : ℤ → ℝ := fun k ↦ ((D k).card : ℝ) * h
  have hA_sub : ∀ {k l : ℤ}, k ≤ l → A l ⊆ A k := fun {k l} hkl i hi ↦ by
    simp only [A, Finset.mem_filter] at hi ⊢
    refine ⟨hi.1, lt_of_le_of_lt (zpow_le_zpow_right₀ one_le_two hkl) hi.2⟩
  have ha_nn : ∀ k : ℤ, 0 ≤ a k := fun k ↦ mul_nonneg (Nat.cast_nonneg _) hh.le
  have ha_anti : Antitone a := fun k l hkl ↦
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card (hA_sub hkl))) hh.le
  have ha_le : ∀ k : ℤ, a k ≤ (S_box.card : ℝ) * h := fun k ↦
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _)))
      hh.le
  let Bmax : ℝ := 1 + ∑ i ∈ S_box, |f i|
  have hBmax_pos : 0 < Bmax := by
    have hs : 0 ≤ ∑ i ∈ S_box, |f i| := Finset.sum_nonneg fun i _ ↦ abs_nonneg (f i)
    dsimp [Bmax]; linarith
  obtain ⟨K, hK⟩ := exists_gt (Real.log Bmax / Real.log 2)
  have hK_pow : Bmax < (2 : ℝ) ^ (⌈K⌉ : ℤ) := by
    have h1 : Real.log Bmax < (⌈K⌉ : ℝ) * Real.log 2 := by
      have hk1 : K ≤ (⌈K⌉ : ℝ) := Int.le_ceil K
      calc Real.log Bmax = (Real.log Bmax / Real.log 2) * Real.log 2 := by
            field_simp [(Real.log_pos one_lt_two).ne']
        _ < K * Real.log 2 := mul_lt_mul_of_pos_right hK (Real.log_pos one_lt_two)
        _ ≤ (⌈K⌉ : ℝ) * Real.log 2 := mul_le_mul_of_nonneg_right hk1 (Real.log_pos one_lt_two).le
    rw [← Real.log_lt_log_iff hBmax_pos (by positivity), Real.log_zpow]
    exact h1
  have hA_zero : ∀ k ≥ ⌈K⌉, A k = ∅ := fun k hk ↦ by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro i hi
    simp only [A, Finset.mem_filter] at hi
    have hfi_le : |f i| ≤ Bmax := by
      have h1 : |f i| ≤ ∑ j ∈ S_box, |f j| :=
        Finset.single_le_sum (fun (j : ℤ) (_ : j ∈ S_box) ↦ abs_nonneg (f j)) hi.1
      dsimp [Bmax]; linarith
    have hpow_le : (2 : ℝ) ^ (⌈K⌉ : ℤ) ≤ (2 : ℝ) ^ k :=
      zpow_le_zpow_right₀ one_le_two hk
    linarith [hi.2]
  have ha_zero : ∀ k ≥ ⌈K⌉, a k = 0 := fun k hk ↦ by simp [a, hA_zero k hk]
  have hD_sub : ∀ k : ℤ, D k ⊆ A k := fun k ↦ Finset.sdiff_subset
  have hD_disj : Pairwise fun k l : ℤ ↦ Disjoint (D k) (D l) := by
    intro k l hne
    rcases lt_or_gt_of_ne hne with hkl | hlk
    · rw [Finset.disjoint_left]
      intro i hik hil
      have hk1 : k + 1 ≤ l := by omega
      have hi_Ak1 : i ∈ A (k + 1) := hA_sub hk1 (hD_sub l hil)
      exact (Finset.mem_sdiff.mp hik).2 hi_Ak1
    · rw [Finset.disjoint_left]
      intro i hik hil
      have hl1 : l + 1 ≤ k := by omega
      have hi_Al1 : i ∈ A (l + 1) := hA_sub hl1 (hD_sub k hik)
      exact (Finset.mem_sdiff.mp hil).2 hi_Al1
  have h_exists_D : ∀ i ∈ S_box, f i ≠ 0 → ∃ k : ℤ, k < ⌈K⌉ ∧ i ∈ D k := by
    intro i hiS hfi
    have hfi_pos : 0 < |f i| := abs_pos.mpr hfi
    obtain ⟨k0, hk0⟩ := exists_lt (Real.log |f i| / Real.log 2)
    let k_lo : ℤ := ⌊k0⌋
    have hk_lo_pow : (2 : ℝ) ^ k_lo < |f i| := by
      have h1 : (k_lo : ℝ) * Real.log 2 < Real.log |f i| := by
        calc (k_lo : ℝ) * Real.log 2 ≤ k0 * Real.log 2 :=
              mul_le_mul_of_nonneg_right (Int.floor_le k0) (Real.log_pos one_lt_two).le
          _ < (Real.log |f i| / Real.log 2) * Real.log 2 :=
              mul_lt_mul_of_pos_right hk0 (Real.log_pos one_lt_two)
          _ = Real.log |f i| := by field_simp [(Real.log_pos one_lt_two).ne']
      rw [← Real.log_lt_log_iff (by positivity) hfi_pos, Real.log_zpow]
      exact h1
    have hi_lo : i ∈ A k_lo := Finset.mem_filter.mpr ⟨hiS, hk_lo_pow⟩
    have hi_not_K : i ∉ A ⌈K⌉ := by simp [hA_zero ⌈K⌉ le_rfl]
    have hlt_K : k_lo < ⌈K⌉ := by
      by_contra! hge
      exact hi_not_K (hA_sub hge hi_lo)
    let S_idx : Finset ℤ := (Finset.Ico k_lo ⌈K⌉).filter fun k ↦ i ∈ A k
    have hS_ne : S_idx.Nonempty :=
      ⟨k_lo, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨le_rfl, hlt_K⟩, hi_lo⟩⟩
    let kmax : ℤ := S_idx.max' hS_ne
    have hkmax_mem := Finset.mem_filter.mp (Finset.max'_mem S_idx hS_ne)
    have hkmax_lt : kmax < ⌈K⌉ := (Finset.mem_Ico.mp hkmax_mem.1).2
    have hi_not_next : i ∉ A (kmax + 1) := by
      by_cases heq : kmax + 1 = ⌈K⌉
      · rw [heq]; exact hi_not_K
      · intro hmem
        have hmem_idx : kmax + 1 ∈ S_idx := Finset.mem_filter.mpr
          ⟨Finset.mem_Ico.mpr ⟨by have := (Finset.mem_Ico.mp hkmax_mem.1).1; omega,
            by omega⟩, hmem⟩
        have hle := Finset.le_max' S_idx (kmax + 1) hmem_idx
        omega
    exact ⟨kmax, hkmax_lt, Finset.mem_sdiff.mpr ⟨hkmax_mem.2, hi_not_next⟩⟩
  have ha_eq_sum_d : ∀ k : ℤ,
      a k = ∑ l ∈ Finset.Ico k ⌈K⌉, d l := by
    intro k
    have hpart : A k = (Finset.Ico k ⌈K⌉).biUnion D := by
      ext i
      rw [Finset.mem_biUnion]
      constructor
      · intro hiA
        have hiS : i ∈ S_box := (Finset.mem_filter.mp hiA).1
        have hfi : f i ≠ 0 := by
          have hpos : 0 < |f i| := lt_trans (by positivity) (Finset.mem_filter.mp hiA).2
          exact abs_pos.mp hpos
        obtain ⟨l, hlK, hiDl⟩ := h_exists_D i hiS hfi
        have hkl : k ≤ l := by
          by_contra! hlt
          have hge : l + 1 ≤ k := by omega
          exact (Finset.mem_sdiff.mp hiDl).2 (hA_sub hge hiA)
        exact ⟨l, Finset.mem_Ico.mpr ⟨hkl, hlK⟩, hiDl⟩
      · rintro ⟨l, hl, hiDl⟩
        exact hA_sub (Finset.mem_Ico.mp hl).1 (hD_sub l hiDl)
    have hcard_eq : (A k).card = ∑ l ∈ Finset.Ico k ⌈K⌉, (D l).card := by
      rw [hpart, Finset.card_biUnion]
      intro l₁ _ l₂ _ hne
      exact hD_disj hne
    dsimp [a, d]
    rw [hcard_eq, Nat.cast_sum, Finset.sum_mul]
  set c_ker : ℝ := (2 / (p * θ)) * ((3 / 2 : ℝ) ^ (-p * θ))
  have hcker_pos : 0 < c_ker := by dsimp [c_ker]; positivity
  have hD_fin : ∃ K_min : ℤ, ∀ k : ℤ, (k < K_min ∨ ⌈K⌉ ≤ k) → D k = ∅ := by
    let S_nz := S_box.filter fun i ↦ f i ≠ 0
    by_cases hSne : S_nz.Nonempty
    · obtain ⟨i₀, hi₀, hmin⟩ := S_nz.exists_min_image (fun i ↦ |f i|) hSne
      have hmin_pos : 0 < |f i₀| := abs_pos.mpr (Finset.mem_filter.mp hi₀).2
      obtain ⟨k_lo, hk_lo⟩ := exists_lt (Real.log |f i₀| / Real.log 2)
      refine ⟨⌊k_lo⌋, fun k hk ↦ ?_⟩
      rcases hk with hlt | hge
      · have hk1 : k + 1 ≤ ⌊k_lo⌋ := by omega
        have hk_pow : (2 : ℝ) ^ (k + 1) < |f i₀| := by
          have h1 : ((k + 1 : ℤ) : ℝ) * Real.log 2 < Real.log |f i₀| := by
            calc ((k + 1 : ℤ) : ℝ) * Real.log 2 ≤ (⌊k_lo⌋ : ℝ) * Real.log 2 :=
                  mul_le_mul_of_nonneg_right (by exact_mod_cast hk1) (Real.log_pos one_lt_two).le
              _ ≤ k_lo * Real.log 2 :=
                  mul_le_mul_of_nonneg_right (Int.floor_le k_lo) (Real.log_pos one_lt_two).le
              _ < (Real.log |f i₀| / Real.log 2) * Real.log 2 :=
                  mul_lt_mul_of_pos_right hk_lo (Real.log_pos one_lt_two)
              _ = Real.log |f i₀| := by field_simp [(Real.log_pos one_lt_two).ne']
          rw [← Real.log_lt_log_iff (by positivity) hmin_pos, Real.log_zpow]
          exact h1
        rw [Finset.eq_empty_iff_forall_notMem]
        intro i hiD
        have hiA := Finset.mem_filter.mp (hD_sub k hiD)
        have hi_nz : i ∈ S_nz := Finset.mem_filter.mpr
          ⟨hiA.1, abs_pos.mp (lt_trans (by positivity) hiA.2)⟩
        have hle := hmin i hi_nz
        exact (Finset.mem_sdiff.mp hiD).2 (Finset.mem_filter.mpr ⟨hiA.1, hk_pow.trans_le hle⟩)
      · exact Finset.subset_empty.mp ((hD_sub k).trans (Finset.subset_of_eq (hA_zero k hge)))
    · refine ⟨0, fun k _ ↦ ?_⟩
      rw [Finset.not_nonempty_iff_eq_empty] at hSne
      rw [Finset.eq_empty_iff_forall_notMem]
      intro i hiD
      have hiA := Finset.mem_filter.mp (hD_sub k hiD)
      have hi_nz : i ∈ S_nz := Finset.mem_filter.mpr
        ⟨hiA.1, abs_pos.mp (lt_trans (by positivity) hiA.2)⟩
      rw [hSne] at hi_nz
      simp at hi_nz
  obtain ⟨K_min, hD_empty⟩ := hD_fin
  let K_range : Finset ℤ := Finset.Ico K_min ⌈K⌉
  have hd_outside : ∀ k : ℤ, k ∉ K_range → d k = 0 := fun k hk ↦ by
    have hor : k < K_min ∨ ⌈K⌉ ≤ k := by
      simp only [K_range, Finset.mem_Ico, not_and, not_lt] at hk
      by_cases h1 : K_min ≤ k
      · exact Or.inr (hk h1)
      · exact Or.inl (not_le.mp h1)
    simp [d, hD_empty k hor]
  have hwsp_lower_d :
      2 * c_ker * ∑ i ∈ K_range, (if a (i - 1) = 0 then (0 : ℝ) else
        (2 : ℝ) ^ (p * ((i - 1 : ℤ) : ℝ)) * a (i - 1) ^ (-p * θ) * d i) ≤
        discreteWspSeminorm θ h p f ^ p := by
    let term : ℤ × ℤ → ℝ := fun z ↦
      if z.2 = z.1 then 0
      else h ^ 2 * |f z.1 - f z.2| ^ p / |h * ((z.1 : ℝ) - z.2)| ^ (1 + p * θ)
    have hsum_term : Summable term :=
      (memDiscreteWsp_def θ h p f).mp hmem_wsp |>.2
    have hterm_nn : ∀ z : ℤ × ℤ, 0 ≤ term z := fun z ↦ by
      dsimp [term]
      split_ifs
      · exact le_rfl
      · positivity
    have hsem_eq : discreteWspSeminorm θ h p f ^ p = ∑' z : ℤ × ℤ, term z :=
      discreteWspSeminorm_rpow_eq_tsum_prod hppos hmem_wsp
    let P₁ : ℤ × ℤ → Prop := fun z ↦ ∃ i ∈ K_range, z.1 ∈ D i ∧ z.2 ∉ A (i - 1)
    let P₂ : ℤ × ℤ → Prop := fun z ↦ ∃ i ∈ K_range, z.2 ∈ D i ∧ z.1 ∉ A (i - 1)
    have hP_disj : ∀ z : ℤ × ℤ, ¬ (P₁ z ∧ P₂ z) := by
      rintro z ⟨⟨i₁, _, hz1D, hz2A⟩, ⟨i₂, _, hz2D, hz1A⟩⟩
      have hz1A' : z.1 ∈ A i₁ := hD_sub i₁ hz1D
      have hz2A' : z.2 ∈ A i₂ := hD_sub i₂ hz2D
      rcases le_total i₁ i₂ with h12 | h21
      · exact hz2A (hA_sub (by omega : i₁ - 1 ≤ i₂) hz2A')
      · exact hz1A (hA_sub (by omega : i₂ - 1 ≤ i₁) hz1A')
    have hterm_ge_split : ∀ z : ℤ × ℤ,
        (if P₁ z then term z else 0) + (if P₂ z then term z else 0) ≤ term z := fun z ↦ by
      by_cases h1 : P₁ z <;> by_cases h2 : P₂ z
      · exact False.elim (hP_disj z ⟨h1, h2⟩)
      · simp [h1, h2]
      · simp [h1, h2]
      · simp [h1, h2, hterm_nn z]
    have hsum_P₁ : Summable fun z : ℤ × ℤ ↦ if P₁ z then term z else 0 :=
      Summable.of_nonneg_of_le
        (fun z ↦ by
          split_ifs
          · exact hterm_nn z
          · exact le_rfl)
        (fun z ↦ by
          split_ifs
          · exact le_rfl
          · exact hterm_nn z)
        hsum_term
    have hsum_P₂ : Summable fun z : ℤ × ℤ ↦ if P₂ z then term z else 0 :=
      Summable.of_nonneg_of_le
        (fun z ↦ by
          split_ifs
          · exact hterm_nn z
          · exact le_rfl)
        (fun z ↦ by
          split_ifs
          · exact le_rfl
          · exact hterm_nn z)
        hsum_term
    have hsym_eq : (∑' z : ℤ × ℤ, if P₂ z then term z else 0) =
        ∑' z : ℤ × ℤ, if P₁ z then term z else 0 := by
      have hterm_sym : ∀ z : ℤ × ℤ, term (z.2, z.1) = term z := fun z ↦ by
        dsimp [term]
        by_cases hz : z.2 = z.1
        · simp [hz]
        · have hz' : z.1 ≠ z.2 := Ne.symm hz
          simp only [hz, hz', ↓reduceIte]
          rw [abs_sub_comm (f z.2) (f z.1),
            show h * ((z.2 : ℝ) - z.1) = -(h * ((z.1 : ℝ) - z.2)) by ring, abs_neg]
      rw [← (Equiv.prodComm ℤ ℤ).tsum_eq]
      refine tsum_congr fun z ↦ ?_
      change (if P₂ (z.2, z.1) then term (z.2, z.1) else 0) = if P₁ z then term z else 0
      rw [hterm_sym z]
    have h_two_P₁ : 2 * ∑' z : ℤ × ℤ, (if P₁ z then term z else 0) ≤
        discreteWspSeminorm θ h p f ^ p := by
      rw [hsem_eq]
      calc 2 * ∑' z : ℤ × ℤ, (if P₁ z then term z else 0)
          = (∑' z : ℤ × ℤ, if P₁ z then term z else 0) +
              (∑' z : ℤ × ℤ, if P₂ z then term z else 0) := by rw [hsym_eq, two_mul]
        _ = ∑' z : ℤ × ℤ, ((if P₁ z then term z else 0) + (if P₂ z then term z else 0)) :=
            (hsum_P₁.tsum_add hsum_P₂).symm
        _ ≤ ∑' z : ℤ × ℤ, term z := (hsum_P₁.add hsum_P₂).tsum_le_tsum hterm_ge_split hsum_term
    have hP₁_sum : ∀ z : ℤ × ℤ,
        (if P₁ z then term z else 0) =
          ∑ i ∈ K_range, (if z.1 ∈ D i ∧ z.2 ∉ A (i - 1) then term z else 0) := fun z ↦ by
      by_cases hP : P₁ z
      · obtain ⟨i₀, hi₀K, hz1D₀, hz2A₀⟩ := hP
        rw [ite_eq_left_iff.mpr (fun hnot ↦ absurd ⟨i₀, hi₀K, hz1D₀, hz2A₀⟩ hnot),
          Finset.sum_eq_single i₀]
        · simp [hz1D₀, hz2A₀]
        · intro i _ hne
          have hdisj : z.1 ∉ D i := Finset.disjoint_left.mp (hD_disj hne.symm) hz1D₀
          simp [hdisj]
        · intro hmem; exact False.elim (hmem hi₀K)
      · rw [ite_eq_right_iff.mpr (fun hmem ↦ absurd hmem hP), Finset.sum_eq_zero]
        intro i hiK
        have hnot : ¬ (z.1 ∈ D i ∧ z.2 ∉ A (i - 1)) := fun h ↦ hP ⟨i, hiK, h.1, h.2⟩
        simp [hnot]
    have hterm_single : ∀ i : ℤ,
        Summable fun z : ℤ × ℤ ↦ if z.1 ∈ D i ∧ z.2 ∉ A (i - 1) then term z else 0 := fun i ↦
      Summable.of_nonneg_of_le
        (fun z ↦ by
          split_ifs
          · exact hterm_nn z
          · exact le_rfl)
        (fun z ↦ by
          split_ifs
          · exact le_rfl
          · exact hterm_nn z)
        hsum_term
    have hP₁_eq : (∑' z : ℤ × ℤ, if P₁ z then term z else 0) =
        ∑ i ∈ K_range, ∑' z : ℤ × ℤ, if z.1 ∈ D i ∧ z.2 ∉ A (i - 1) then term z else 0 := by
      simp_rw [hP₁_sum]
      exact Summable.tsum_finsetSum fun i _ ↦ hterm_single i
    have h_each_i : ∀ i ∈ K_range,
        (if a (i - 1) = 0 then (0 : ℝ) else
          c_ker * ((2 : ℝ) ^ (p * ((i - 1 : ℤ) : ℝ)) * a (i - 1) ^ (-p * θ) * d i)) ≤
          ∑' z : ℤ × ℤ, if z.1 ∈ D i ∧ z.2 ∉ A (i - 1) then term z else 0 := by
      intro i _
      by_cases ha0 : a (i - 1) = 0
      · rw [ite_eq_left_iff.mpr (fun hne ↦ absurd ha0 hne)]
        exact tsum_nonneg fun z ↦ by
          split_ifs
          · exact hterm_nn z
          · exact le_rfl
      · rw [ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 ha0)]
        have hA_ne : (A (i - 1)).Nonempty := by
          by_contra hEmp
          rw [Finset.not_nonempty_iff_eq_empty] at hEmp
          exact ha0 (by simp [a, hEmp])
        let Fi : ℤ → ℤ → ℝ := fun u v ↦
          if u ∈ D i ∧ v ∉ A (i - 1) then term (u, v) else 0
        have hFi_row : ∀ u : ℤ, Summable (Fi u) := fun u ↦ by
          have hinj : Function.Injective (Prod.mk u : ℤ → ℤ × ℤ) := fun _ _ h ↦ (Prod.mk.inj h).2
          exact ((hterm_single i).comp_injective hinj).congr fun v ↦ rfl
        have hFi_eq : (∑' z : ℤ × ℤ, Fi z.1 z.2) = ∑ u ∈ D i, ∑' v : ℤ, Fi u v := by
          rw [(hterm_single i).tsum_prod' hFi_row]
          refine tsum_eq_sum fun u hu ↦ ?_
          have h0 : ∀ v : ℤ, Fi u v = 0 := fun v ↦ by simp [Fi, hu]
          change (∑' v : ℤ, Fi u v) = 0
          simp [h0]
        change (c_ker * ((2 : ℝ) ^ (p * ((i - 1 : ℤ) : ℝ)) * a (i - 1) ^ (-p * θ) * d i)) ≤
            ∑' z : ℤ × ℤ, Fi z.1 z.2
        rw [hFi_eq]
        have h_each_u : ∀ u ∈ D i,
            h * (2 : ℝ) ^ (p * ((i - 1 : ℤ) : ℝ)) * (c_ker * a (i - 1) ^ (-p * θ)) ≤
              ∑' v : ℤ, Fi u v := by
          intro u huD
          have huA : u ∈ A (i - 1) := hA_sub (by omega) (hD_sub i huD)
          have hker_lb := discreteKernel_lower_bound hppos hθ0 hh (A (i - 1)) hA_ne huA
          have h_term_lb : ∀ v : ℤ,
              (h * (2 : ℝ) ^ (p * ((i - 1 : ℤ) : ℝ))) *
                (if v ∈ A (i - 1) then (0 : ℝ)
                  else h / |h * ((u : ℝ) - v)| ^ (1 + p * θ)) ≤ Fi u v := fun v ↦ by
            by_cases hvA : v ∈ A (i - 1)
            · simp [Fi, hvA]
            · have hv_le : |f v| ≤ (2 : ℝ) ^ (i - 1) := by
                by_contra! hgt
                by_cases hvS : v ∈ S_box
                · exact hvA (Finset.mem_filter.mpr ⟨hvS, hgt⟩)
                · have hfv0 : f v = 0 := hf_outside v hvS
                  rw [hfv0, abs_zero] at hgt
                  linarith [zpow_pos (two_pos : (0 : ℝ) < 2) (i - 1)]
              have hu_gt : (2 : ℝ) ^ i < |f u| := (Finset.mem_filter.mp (hD_sub i huD)).2
              have h2_eq : (2 : ℝ) ^ i - (2 : ℝ) ^ (i - 1) = (2 : ℝ) ^ (i - 1) := by
                have h2i : (2 : ℝ) ^ i = 2 * (2 : ℝ) ^ (i - 1) := by
                  have h := zpow_add_one₀ (two_ne_zero : (2 : ℝ) ≠ 0) (i - 1)
                  rw [sub_add_cancel] at h
                  linarith
                linarith
              have hdiff_ge : (2 : ℝ) ^ (i - 1) ≤ |f u - f v| := by
                have hrev := abs_sub_abs_le_abs_sub (f u) (f v)
                linarith
              have hpow_ge : (2 : ℝ) ^ (p * ((i - 1 : ℤ) : ℝ)) ≤ |f u - f v| ^ p := by
                rw [mul_comm p ((i - 1 : ℤ) : ℝ), Real.rpow_mul zero_le_two, Real.rpow_intCast]
                exact Real.rpow_le_rpow (by positivity) hdiff_ge hppos.le
              have hvu : v ≠ u := fun hEq ↦ hvA (hEq ▸ huA)
              simp only [Fi, huD, hvA, not_false_eq_true, and_self, ↓reduceIte, term, hvu]
              calc (h * (2 : ℝ) ^ (p * ((i - 1 : ℤ) : ℝ))) *
                    (h / |h * ((u : ℝ) - v)| ^ (1 + p * θ))
                  = h ^ 2 * (2 : ℝ) ^ (p * ((i - 1 : ℤ) : ℝ)) /
                      |h * ((u : ℝ) - v)| ^ (1 + p * θ) := by ring
                _ ≤ h ^ 2 * |f u - f v| ^ p / |h * ((u : ℝ) - v)| ^ (1 + p * θ) := by gcongr
          have hker_sum : Summable fun v : ℤ ↦
              if v ∈ A (i - 1) then (0 : ℝ) else h / |h * ((u : ℝ) - v)| ^ (1 + p * θ) := by
            have hker := summable_int_kernel hh (by linarith : 1 < 1 + p * θ)
            have hinj : Function.Injective (fun v : ℤ ↦ u - v) := fun _ _ h ↦ sub_right_inj.mp h
            refine Summable.of_nonneg_of_le
              (fun v ↦ by
                split_ifs
                · exact le_rfl
                · positivity)
              (fun v ↦ ?_) (hker.comp_injective hinj)
            by_cases hv : v ∈ A (i - 1)
            · simp only [hv, ↓reduceIte, Function.comp_apply]
              split_ifs
              · exact le_rfl
              · positivity
            · have huv : u - v ≠ 0 := sub_ne_zero.mpr fun hEq ↦ hv (hEq ▸ huA)
              simp [hv, huv, Int.cast_sub]
          calc h * (2 : ℝ) ^ (p * ((i - 1 : ℤ) : ℝ)) * (c_ker * a (i - 1) ^ (-p * θ))
              ≤ (h * (2 : ℝ) ^ (p * ((i - 1 : ℤ) : ℝ))) *
                  ∑' v : ℤ, (if v ∈ A (i - 1) then (0 : ℝ)
                    else h / |h * ((u : ℝ) - v)| ^ (1 + p * θ)) := by
                exact mul_le_mul_of_nonneg_left hker_lb (by positivity)
            _ = ∑' v : ℤ, (h * (2 : ℝ) ^ (p * ((i - 1 : ℤ) : ℝ))) *
                  (if v ∈ A (i - 1) then (0 : ℝ)
                    else h / |h * ((u : ℝ) - v)| ^ (1 + p * θ)) := tsum_mul_left.symm
            _ ≤ ∑' v : ℤ, Fi u v :=
                (hker_sum.mul_left _).tsum_le_tsum h_term_lb (hFi_row u)
        have hsum_u := Finset.card_nsmul_le_sum (D i) (fun u ↦ ∑' v : ℤ, Fi u v)
          (h * (2 : ℝ) ^ (p * ((i - 1 : ℤ) : ℝ)) * (c_ker * a (i - 1) ^ (-p * θ))) h_each_u
        refine le_trans ?_ hsum_u
        simp only [nsmul_eq_mul]
        dsimp [d]
        ring_nf
        exact le_rfl
    have hsum_each := Finset.sum_le_sum h_each_i
    have hmul_sum :
        (2 * c_ker * ∑ i ∈ K_range, if a (i - 1) = 0 then (0 : ℝ) else
            (2 : ℝ) ^ (p * ((i - 1 : ℤ) : ℝ)) * a (i - 1) ^ (-p * θ) * d i) =
          2 * ∑ i ∈ K_range, (if a (i - 1) = 0 then (0 : ℝ) else
            c_ker * ((2 : ℝ) ^ (p * ((i - 1 : ℤ) : ℝ)) * a (i - 1) ^ (-p * θ) * d i)) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs <;> ring
    calc 2 * c_ker * ∑ i ∈ K_range, (if a (i - 1) = 0 then (0 : ℝ) else
            (2 : ℝ) ^ (p * ((i - 1 : ℤ) : ℝ)) * a (i - 1) ^ (-p * θ) * d i)
        = 2 * ∑ i ∈ K_range, (if a (i - 1) = 0 then (0 : ℝ) else
            c_ker * ((2 : ℝ) ^ (p * ((i - 1 : ℤ) : ℝ)) * a (i - 1) ^ (-p * θ) * d i)) := hmul_sum
      _ ≤ 2 * ∑ i ∈ K_range, ∑' z : ℤ × ℤ,
            (if z.1 ∈ D i ∧ z.2 ∉ A (i - 1) then term z else 0) :=
          mul_le_mul_of_nonneg_left hsum_each zero_le_two
      _ = 2 * ∑' z : ℤ × ℤ, (if P₁ z then term z else 0) := by rw [hP₁_eq]
      _ ≤ discreteWspSeminorm θ h p f ^ p := h_two_P₁
  let L : ℤ → ℝ := fun i ↦ if a (i - 1) = 0 then 0 else
    (2 : ℝ) ^ (p * ((i - 1 : ℤ) : ℝ)) * a (i - 1) ^ (-p * θ) * d i
  have hL_nn : ∀ i : ℤ, 0 ≤ L i := fun i ↦ by
    dsimp [L]; split_ifs
    · exact le_rfl
    · positivity
  have hL_sum_bound : 2 * c_ker * ∑ i ∈ K_range, L i ≤ discreteWspSeminorm θ h p f ^ p :=
    hwsp_lower_d
  have h2p_gt1 : (1 : ℝ) < (2 : ℝ) ^ p := Real.one_lt_rpow one_lt_two hppos
  have hgeom_val : (∑' m : ℕ, ((2 : ℝ) ^ (-p)) ^ m) = 2 ^ p / (2 ^ p - 1) := by
    have hinv : (2 : ℝ) ^ (-p) = ((2 : ℝ) ^ p)⁻¹ := Real.rpow_neg zero_le_two p
    rw [hinv, tsum_geometric_of_lt_one (inv_nonneg.mpr (by positivity))
      (inv_lt_one_of_one_lt₀ h2p_gt1)]
    field_simp [(sub_pos.mpr h2p_gt1).ne']
  let A_rhs : ℤ → ℝ := fun i ↦
    if a (i - 1) = 0 then 0 else (2 : ℝ) ^ (p * ((i - 1 : ℤ) : ℝ)) * a (i - 1) ^ (-p * θ) * a i
  have hA_rhs_nn : ∀ i : ℤ, 0 ≤ A_rhs i := fun i ↦ by
    dsimp [A_rhs]; split_ifs
    · exact le_rfl
    · positivity
  have hA_rhs_sum_fin : ∀ K_bot : ℤ, K_bot ≤ K_min →
      ∑ i ∈ Finset.Ico K_bot ⌈K⌉, A_rhs i ≤
        (2 ^ p / (2 ^ p - 1)) * ∑ l ∈ K_range, L l := by
    intro K_bot _
    have h_each : ∀ i ∈ Finset.Ico K_bot ⌈K⌉,
        A_rhs i ≤ ∑ l ∈ K_range, (if i ≤ l then
          (if a (l - 1) = 0 then 0 else
            (2 : ℝ) ^ (p * ((i - 1 : ℤ) : ℝ)) * a (l - 1) ^ (-p * θ) * d l) else 0) := by
      intro i _
      dsimp [A_rhs]
      by_cases ha0 : a (i - 1) = 0
      · rw [ite_eq_left_iff.mpr fun hne ↦ absurd ha0 hne]
        exact Finset.sum_nonneg fun l _ ↦ by split_ifs <;> positivity
      · rw [ite_eq_right_iff.mpr fun h0 ↦ absurd h0 ha0]
        have ha_i_eq : a i = ∑ l ∈ K_range, (if i ≤ l then d l else 0) := by
          rw [ha_eq_sum_d i, ← Finset.sum_filter]
          let S_union : Finset ℤ := Finset.Ico i ⌈K⌉ ∪ K_range.filter (fun l ↦ i ≤ l)
          have hs1 : ∑ l ∈ Finset.Ico i ⌈K⌉, d l = ∑ l ∈ S_union, d l := by
            refine Finset.sum_subset Finset.subset_union_left fun l hlU hlI ↦ ?_
            have hlK : l ∈ K_range :=
              Finset.mem_filter.mp ((Finset.mem_union.mp hlU).resolve_left hlI) |>.1
            have hi_l : i ≤ l :=
              Finset.mem_filter.mp ((Finset.mem_union.mp hlU).resolve_left hlI) |>.2
            exfalso
            exact hlI (Finset.mem_Ico.mpr ⟨hi_l, (Finset.mem_Ico.mp hlK).2⟩)
          have hs2 : ∑ l ∈ K_range.filter (fun l ↦ i ≤ l), d l = ∑ l ∈ S_union, d l := by
            refine Finset.sum_subset Finset.subset_union_right fun l hlU hlF ↦ ?_
            have hlI : l ∈ Finset.Ico i ⌈K⌉ := (Finset.mem_union.mp hlU).resolve_right hlF
            apply hd_outside
            intro hlK
            exact hlF (Finset.mem_filter.mpr ⟨hlK, (Finset.mem_Ico.mp hlI).1⟩)
          rw [hs1, hs2]
        rw [ha_i_eq, Finset.mul_sum]
        refine Finset.sum_le_sum fun l _ ↦ ?_
        by_cases hil : i ≤ l
        · simp only [hil, ↓reduceIte]
          by_cases hal0 : a (l - 1) = 0
          · have hDl_empty : D l = ∅ := by
              rw [Finset.eq_empty_iff_forall_notMem]
              intro u hu
              have huA : u ∈ A (l - 1) := hA_sub (by omega) (hD_sub l hu)
              have hc : 0 < (A (l - 1)).card := Finset.card_pos.mpr ⟨u, huA⟩
              have hpos : 0 < a (l - 1) := mul_pos (Nat.cast_pos.mpr hc) hh
              linarith
            have hdl0 : d l = 0 := by simp [d, hDl_empty]
            simp [hal0, hdl0]
          · rw [ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hal0)]
            have hal_pos : 0 < a (l - 1) := lt_of_le_of_ne (ha_nn (l - 1)) (Ne.symm hal0)
            have hmono : a (i - 1) ^ (-p * θ) ≤ a (l - 1) ^ (-p * θ) :=
              Real.rpow_le_rpow_of_nonpos hal_pos (ha_anti (by omega : i - 1 ≤ l - 1))
                (by linarith)
            have hdn : 0 ≤ d l := mul_nonneg (Nat.cast_nonneg _) hh.le
            have h2nn : 0 ≤ (2 : ℝ) ^ (p * ((i - 1 : ℤ) : ℝ)) := by positivity
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hmono h2nn) hdn
        · simp [hil]
    calc ∑ i ∈ Finset.Ico K_bot ⌈K⌉, A_rhs i
        ≤ ∑ i ∈ Finset.Ico K_bot ⌈K⌉, ∑ l ∈ K_range, (if i ≤ l then
            (if a (l - 1) = 0 then 0 else
              (2 : ℝ) ^ (p * ((i - 1 : ℤ) : ℝ)) * a (l - 1) ^ (-p * θ) * d l) else 0) :=
          Finset.sum_le_sum h_each
      _ = ∑ l ∈ K_range, ∑ i ∈ Finset.Ico K_bot ⌈K⌉, (if i ≤ l then
            (if a (l - 1) = 0 then 0 else
              (2 : ℝ) ^ (p * ((i - 1 : ℤ) : ℝ)) * a (l - 1) ^ (-p * θ) * d l) else 0) :=
          Finset.sum_comm
      _ ≤ ∑ l ∈ K_range, (2 ^ p / (2 ^ p - 1)) * L l := by
          refine Finset.sum_le_sum fun l hlK ↦ ?_
          have hlK_bounds := Finset.mem_Ico.mp hlK
          by_cases hal0 : a (l - 1) = 0
          · simp [L, hal0]
          · simp only [L, hal0, ↓reduceIte]
            have hsplit_sum :
                (∑ i ∈ Finset.Ico K_bot ⌈K⌉, if i ≤ l then
                    (2 : ℝ) ^ (p * ((i - 1 : ℤ) : ℝ)) * a (l - 1) ^ (-p * θ) * d l else 0) =
                  (a (l - 1) ^ (-p * θ) * d l) *
                    ∑ i ∈ Finset.Ico K_bot (l + 1), (2 : ℝ) ^ (p * ((i - 1 : ℤ) : ℝ)) := by
              have hfilt : (Finset.Ico K_bot ⌈K⌉).filter (fun i ↦ i ≤ l) =
                  Finset.Ico K_bot (l + 1) := by
                ext i; simp only [Finset.mem_filter, Finset.mem_Ico]; omega
              rw [← Finset.sum_filter, hfilt, Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              ring
            rw [hsplit_sum]
            have hIco_le :
                (∑ i ∈ Finset.Ico K_bot (l + 1), (2 : ℝ) ^ (p * ((i - 1 : ℤ) : ℝ))) ≤
                  (2 ^ p / (2 ^ p - 1)) * (2 : ℝ) ^ (p * ((l - 1 : ℤ) : ℝ)) := by
              let mFun : ℤ → ℕ := fun i ↦ (l - i).toNat
              have hm_inj : Set.InjOn mFun (Finset.Ico K_bot (l + 1)) := by
                intro i₁ hi₁ i₂ hi₂ hEq
                have h1 := (Finset.mem_Ico.mp hi₁).2
                have h2 := (Finset.mem_Ico.mp hi₂).2
                dsimp [mFun] at hEq
                omega
              have hterm_eq : ∀ i ∈ Finset.Ico K_bot (l + 1),
                  (2 : ℝ) ^ (p * ((i - 1 : ℤ) : ℝ)) =
                    (2 : ℝ) ^ (p * ((l - 1 : ℤ) : ℝ)) * ((2 : ℝ) ^ (-p)) ^ (mFun i) := by
                intro i hi
                have hi2 := (Finset.mem_Ico.mp hi).2
                have hm_cast : (mFun i : ℝ) = ((l - i : ℤ) : ℝ) := by
                  dsimp [mFun]; exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ l - i)
                rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
                  ← Real.rpow_add two_pos, hm_cast]
                congr 1
                push_cast
                ring
              have hsum_img :
                  (∑ i ∈ Finset.Ico K_bot (l + 1), (2 : ℝ) ^ (p * ((i - 1 : ℤ) : ℝ))) =
                    (2 : ℝ) ^ (p * ((l - 1 : ℤ) : ℝ)) *
                      ∑ m ∈ (Finset.Ico K_bot (l + 1)).image mFun, ((2 : ℝ) ^ (-p)) ^ m := by
                rw [Finset.sum_congr rfl hterm_eq, ← Finset.mul_sum,
                  ← Finset.sum_image (f := fun m ↦ ((2 : ℝ) ^ (-p)) ^ m) hm_inj]
              rw [hsum_img]
              have hgeom_sum : Summable fun m : ℕ ↦ ((2 : ℝ) ^ (-p)) ^ m := by
                rw [Real.rpow_neg zero_le_two]
                exact summable_geometric_of_lt_one (inv_nonneg.mpr (by positivity))
                  (inv_lt_one_of_one_lt₀ h2p_gt1)
              have hfin_le :
                  (∑ m ∈ (Finset.Ico K_bot (l + 1)).image mFun, ((2 : ℝ) ^ (-p)) ^ m) ≤
                    ∑' m : ℕ, ((2 : ℝ) ^ (-p)) ^ m :=
                hgeom_sum.sum_le_tsum _ fun m _ ↦ pow_nonneg (by positivity) m
              rw [hgeom_val] at hfin_le
              calc (2 : ℝ) ^ (p * ((l - 1 : ℤ) : ℝ)) *
                    ∑ m ∈ (Finset.Ico K_bot (l + 1)).image mFun, ((2 : ℝ) ^ (-p)) ^ m
                  ≤ (2 : ℝ) ^ (p * ((l - 1 : ℤ) : ℝ)) * (2 ^ p / (2 ^ p - 1)) :=
                    mul_le_mul_of_nonneg_left hfin_le (by positivity)
                _ = (2 ^ p / (2 ^ p - 1)) * (2 : ℝ) ^ (p * ((l - 1 : ℤ) : ℝ)) := by ring
            have hcoeff_nn : 0 ≤ a (l - 1) ^ (-p * θ) * d l := by positivity
            calc a (l - 1) ^ (-p * θ) * d l *
                  ∑ i ∈ Finset.Ico K_bot (l + 1), (2 : ℝ) ^ (p * ((i - 1 : ℤ) : ℝ))
                ≤ a (l - 1) ^ (-p * θ) * d l *
                    ((2 ^ p / (2 ^ p - 1)) * (2 : ℝ) ^ (p * ((l - 1 : ℤ) : ℝ))) :=
                  mul_le_mul_of_nonneg_left hIco_le hcoeff_nn
              _ = (2 ^ p / (2 ^ p - 1)) *
                    ((2 : ℝ) ^ (p * ((l - 1 : ℤ) : ℝ)) * a (l - 1) ^ (-p * θ) * d l) := by ring
      _ = (2 ^ p / (2 ^ p - 1)) * ∑ l ∈ K_range, L l := (Finset.mul_sum _ _ _).symm
  have halg := dyadic_tail_algebra_le hpθ_pos hpθ h2p_gt1 ha_nn
    ⟨(S_box.card : ℝ) * h, ha_le⟩ ha_anti ha_zero
  have hArhs_tsum :
      (∑' k : ℤ, if a k = 0 then 0 else a (k + 1) * a k ^ (-p * θ) * (2 ^ p) ^ k) =
        ∑' i : ℤ, A_rhs i := by
    have hshift :
        (∑' k : ℤ, if a k = 0 then 0 else a (k + 1) * a k ^ (-p * θ) * (2 ^ p) ^ k) =
          ∑' i : ℤ, if a (i - 1) = 0 then 0
            else a i * a (i - 1) ^ (-p * θ) * (2 ^ p) ^ (i - 1) := by
      have h := ((Equiv.subRight (1 : ℤ)).tsum_eq
        fun k ↦ if a k = 0 then 0 else a (k + 1) * a k ^ (-p * θ) * (2 ^ p) ^ k).symm
      refine h.trans (tsum_congr fun i ↦ ?_)
      simp [Equiv.subRight_apply]
    rw [hshift]
    refine tsum_congr fun i ↦ ?_
    dsimp [A_rhs]
    by_cases ha0 : a (i - 1) = 0
    · simp [ha0]
    · simp only [ha0, ↓reduceIte]
      have hpow : (2 : ℝ) ^ (p * ((i - 1 : ℤ) : ℝ)) = ((2 : ℝ) ^ p) ^ (i - 1) := by
        rw [← Real.rpow_intCast ((2 : ℝ) ^ p) (i - 1), ← Real.rpow_mul (by positivity)]
      rw [hpow]
      ring
  have hArhs_summable : Summable A_rhs := by
    have hsum2 : Summable fun i : ℤ ↦
        if a (i - 1) = 0 then 0 else a i * a (i - 1) ^ (-p * θ) * (2 ^ p) ^ (i - 1) := by
      have hsub := ((Equiv.subRight (1 : ℤ)).summable_iff).mpr halg.2.1
      refine hsub.congr fun i ↦ ?_
      simp [Equiv.subRight_apply]
    refine hsum2.congr fun i ↦ ?_
    dsimp [A_rhs]
    by_cases ha0 : a (i - 1) = 0
    · simp [ha0]
    · simp only [ha0, ↓reduceIte]
      have hpow : (2 : ℝ) ^ (p * ((i - 1 : ℤ) : ℝ)) = ((2 : ℝ) ^ p) ^ (i - 1) := by
        rw [← Real.rpow_intCast ((2 : ℝ) ^ p) (i - 1), ← Real.rpow_mul (by positivity)]
      rw [hpow]
      ring
  have hArhs_tsum_le :
      ∑' i : ℤ, A_rhs i ≤ (2 ^ p / (2 ^ p - 1)) * ∑ l ∈ K_range, L l := by
    refine hArhs_summable.tsum_le_of_sum_le fun s ↦ ?_
    by_cases hsne : s.Nonempty
    · let K_bot : ℤ := min K_min (s.min' hsne)
      have hKbot : K_bot ≤ K_min := min_le_left _ _
      have hs_sub : s.filter (fun i ↦ i < ⌈K⌉) ⊆ Finset.Ico K_bot ⌈K⌉ := by
        intro i hi
        rw [Finset.mem_filter] at hi
        exact Finset.mem_Ico.mpr ⟨(min_le_right _ _).trans (Finset.min'_le s i hi.1), hi.2⟩
      have hsum_filt : ∑ i ∈ s, A_rhs i = ∑ i ∈ s.filter (fun i ↦ i < ⌈K⌉), A_rhs i := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hiK : i < ⌈K⌉
        · simp [hiK]
        · have hge : i ≥ ⌈K⌉ := not_lt.mp hiK
          simp [hiK, A_rhs, ha_zero i hge]
      rw [hsum_filt]
      calc ∑ i ∈ s.filter (fun i ↦ i < ⌈K⌉), A_rhs i
          ≤ ∑ i ∈ Finset.Ico K_bot ⌈K⌉, A_rhs i :=
            Finset.sum_le_sum_of_subset_of_nonneg hs_sub fun i _ _ ↦ hA_rhs_nn i
        _ ≤ (2 ^ p / (2 ^ p - 1)) * ∑ l ∈ K_range, L l := hA_rhs_sum_fin K_bot hKbot
    · rw [Finset.not_nonempty_iff_eq_empty] at hsne
      rw [hsne, Finset.sum_empty]
      exact mul_nonneg (div_nonneg (by positivity) (sub_nonneg.mpr h2p_gt1.le))
        (Finset.sum_nonneg fun l _ ↦ hL_nn l)
  have hnorm_upper :
      discreteLpNorm h q f ^ p ≤ 2 ^ p * ∑' k : ℤ, a k ^ (1 - p * θ) * (2 ^ p) ^ k := by
    have hsum_box : discreteLpSum h q f = ∑ i ∈ S_box, h * |f i| ^ q := by
      rw [discreteLpSum_def, ← tsum_mul_left]
      exact tsum_eq_sum fun i hi ↦ by simp [hf_outside i hi, Real.zero_rpow hq_pos.ne']
    have h_nz_part : ∑ i ∈ S_box, h * |f i| ^ q = ∑ k ∈ K_range, ∑ i ∈ D k, h * |f i| ^ q := by
      have hdisj_sum :
          ∑ k ∈ K_range, ∑ i ∈ D k, h * |f i| ^ q =
            ∑ i ∈ K_range.biUnion D, h * |f i| ^ q :=
        (Finset.sum_biUnion fun k₁ _ k₂ _ hne ↦ hD_disj hne).symm
      rw [hdisj_sum]
      refine (Finset.sum_subset_zero_on_sdiff ?_ ?_ ?_).symm
      · intro i hi
        rw [Finset.mem_biUnion] at hi
        rcases hi with ⟨k, _, hiD⟩
        exact (Finset.mem_filter.mp (hD_sub k hiD)).1
      · intro i hi
        rw [Finset.mem_sdiff, Finset.mem_biUnion] at hi
        by_cases hfi0 : f i = 0
        · simp [hfi0, Real.zero_rpow hq_pos.ne']
        · exfalso
          obtain ⟨k, _, hiD⟩ := h_exists_D i hi.1 hfi0
          have hkK : k ∈ K_range := by
            by_contra hkNot
            have hDk : D k = ∅ := by
              have hor : k < K_min ∨ ⌈K⌉ ≤ k := by
                simp only [K_range, Finset.mem_Ico, not_and, not_lt] at hkNot
                by_cases h1 : K_min ≤ k
                · exact Or.inr (hkNot h1)
                · exact Or.inl (not_le.mp h1)
              exact hD_empty k hor
            rw [hDk] at hiD; simp at hiD
          exact hi.2 ⟨k, hkK, hiD⟩
      · intro i _; rfl
    have h_each_k : ∀ k ∈ K_range,
        ∑ i ∈ D k, h * |f i| ^ q ≤ (2 : ℝ) ^ (((k : ℝ) + 1) * q) * d k := by
      intro k _
      have hterm_le : ∀ i ∈ D k, h * |f i| ^ q ≤ h * (2 : ℝ) ^ (((k : ℝ) + 1) * q) := by
        intro i hiD
        have hnot : i ∉ A (k + 1) := (Finset.mem_sdiff.mp hiD).2
        have hle : |f i| ≤ (2 : ℝ) ^ (k + 1) := by
          by_contra! hgt
          exact hnot (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (hD_sub k hiD)).1, hgt⟩)
        have hpow : |f i| ^ q ≤ (2 : ℝ) ^ (((k : ℝ) + 1) * q) := by
          calc |f i| ^ q ≤ ((2 : ℝ) ^ (k + 1)) ^ q :=
                Real.rpow_le_rpow (abs_nonneg _) hle hq_pos.le
            _ = (2 : ℝ) ^ (((k : ℝ) + 1) * q) := by
                rw [← Real.rpow_intCast (2 : ℝ) (k + 1), ← Real.rpow_mul zero_le_two]
                push_cast
                rfl
        exact mul_le_mul_of_nonneg_left hpow hh.le
      calc ∑ i ∈ D k, h * |f i| ^ q
          ≤ (D k).card • (h * (2 : ℝ) ^ (((k : ℝ) + 1) * q)) :=
            Finset.sum_le_card_nsmul _ _ _ hterm_le
        _ = (2 : ℝ) ^ (((k : ℝ) + 1) * q) * d k := by
            simp only [nsmul_eq_mul, d]; ring
    have h_lp_le_a : discreteLpSum h q f ≤
        (2 : ℝ) ^ q * ∑ k ∈ K_range, (2 : ℝ) ^ ((k : ℝ) * q) * a k := by
      rw [hsum_box, h_nz_part]
      calc ∑ k ∈ K_range, ∑ i ∈ D k, h * |f i| ^ q
          ≤ ∑ k ∈ K_range, (2 : ℝ) ^ (((k : ℝ) + 1) * q) * d k := Finset.sum_le_sum h_each_k
        _ ≤ ∑ k ∈ K_range, (2 : ℝ) ^ (((k : ℝ) + 1) * q) * a k := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            have hda : d k ≤ a k := mul_le_mul_of_nonneg_right
              (Nat.cast_le.mpr (Finset.card_le_card (hD_sub k))) hh.le
            exact mul_le_mul_of_nonneg_left hda (by positivity)
        _ = (2 : ℝ) ^ q * ∑ k ∈ K_range, (2 : ℝ) ^ ((k : ℝ) * q) * a k := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            have hexp : ((k : ℝ) + 1) * q = q + (k : ℝ) * q := by ring
            rw [hexp, Real.rpow_add two_pos, mul_assoc]
    have hnorm_p : discreteLpNorm h q f ^ p = discreteLpSum h q f ^ (1 - p * θ) := by
      rw [discreteLpNorm_eq_discreteLpSum_rpow,
        ← Real.rpow_mul (discreteLpSum_nonneg hh.le q f), one_div_mul_eq_div, hdiv_q]
    rw [hnorm_p]
    have hpow1 := Real.rpow_le_rpow (discreteLpSum_nonneg hh.le q f) h_lp_le_a h1pθ.le
    rw [Real.mul_rpow (by positivity) (Finset.sum_nonneg fun k _ ↦ by positivity),
      ← Real.rpow_mul zero_le_two, mul_comm q (1 - p * θ), ← hdiv_q,
      div_mul_cancel₀ _ hq_pos.ne', hdiv_q] at hpow1
    have hinv_le : ((∑ k ∈ K_range, (2 : ℝ) ^ ((k : ℝ) * q) * a k) ^ (1 - p * θ)) ≤
        ∑ k ∈ K_range, ((2 : ℝ) ^ ((k : ℝ) * q) * a k) ^ (1 - p * θ) := by
      have hinv1 : 1 ≤ 1 / (1 - p * θ) := (one_le_div h1pθ).mpr (by linarith)
      let x : K_range → ℝ := fun k ↦ (2 : ℝ) ^ ((k.1 : ℝ) * q) * a k.1
      let y : K_range → ℝ := fun k ↦ (x k) ^ (1 - p * θ)
      have hy_nn : ∀ k : K_range, 0 ≤ y k := fun k ↦ by dsimp [y, x]; positivity
      have hsup := PaperLib.Real.tsum_rpow_le_rpow_tsum hy_nn Summable.of_finite hinv1
      simp only [tsum_fintype] at hsup
      have hy_rpow : ∀ k : K_range, y k ^ (1 / (1 - p * θ)) = x k := fun ⟨k, _⟩ ↦ by
        dsimp [y]
        rw [← Real.rpow_mul (by dsimp [x]; positivity), mul_one_div_cancel h1pθ.ne',
          Real.rpow_one]
      simp_rw [hy_rpow] at hsup
      have hsum_x_eq : (∑ k : K_range, x k) = ∑ k ∈ K_range, (2 : ℝ) ^ ((k : ℝ) * q) * a k :=
        Finset.sum_coe_sort K_range (fun k ↦ (2 : ℝ) ^ ((k : ℝ) * q) * a k)
      have hsum_y_eq : (∑ k : K_range, y k) =
          ∑ k ∈ K_range, ((2 : ℝ) ^ ((k : ℝ) * q) * a k) ^ (1 - p * θ) :=
        Finset.sum_coe_sort K_range (fun k ↦ ((2 : ℝ) ^ ((k : ℝ) * q) * a k) ^ (1 - p * θ))
      rw [hsum_x_eq, hsum_y_eq] at hsup
      have hr := Real.rpow_le_rpow (Finset.sum_nonneg fun k _ ↦ by positivity) hsup h1pθ.le
      rwa [← Real.rpow_mul (Finset.sum_nonneg fun k _ ↦ by positivity),
        one_div_mul_cancel h1pθ.ne', Real.rpow_one] at hr
    have hterm_simp : ∀ k ∈ K_range,
        ((2 : ℝ) ^ ((k : ℝ) * q) * a k) ^ (1 - p * θ) = a k ^ (1 - p * θ) * (2 ^ p) ^ k := by
      intro k _
      have hexp_k : ((k : ℝ) * q) * (1 - p * θ) = (k : ℝ) * p := by
        rw [mul_assoc, mul_comm q, ← hdiv_q, div_mul_cancel₀ _ hq_pos.ne']
      rw [Real.mul_rpow (by positivity) (ha_nn k), ← Real.rpow_mul zero_le_two, hexp_k,
        Real.rpow_mul zero_le_two, Real.rpow_intCast, mul_comm]
      have hcomm : ((2 : ℝ) ^ k) ^ p = (2 ^ p) ^ k := by
        rw [← Real.rpow_intCast (2 : ℝ) k, ← Real.rpow_mul zero_le_two, mul_comm (k : ℝ) p,
          Real.rpow_mul zero_le_two, Real.rpow_intCast]
      rw [hcomm]
    have hfin_tsum : (∑ k ∈ K_range, a k ^ (1 - p * θ) * (2 ^ p) ^ k) ≤
        ∑' k : ℤ, a k ^ (1 - p * θ) * (2 ^ p) ^ k :=
      halg.1.sum_le_tsum K_range fun k _ ↦ by positivity
    calc discreteLpSum h q f ^ (1 - p * θ)
        ≤ 2 ^ p * (∑ k ∈ K_range, (2 : ℝ) ^ ((k : ℝ) * q) * a k) ^ (1 - p * θ) := hpow1
      _ ≤ 2 ^ p * ∑ k ∈ K_range, ((2 : ℝ) ^ ((k : ℝ) * q) * a k) ^ (1 - p * θ) :=
          mul_le_mul_of_nonneg_left hinv_le (by positivity)
      _ = 2 ^ p * ∑ k ∈ K_range, a k ^ (1 - p * θ) * (2 ^ p) ^ k := by
          rw [Finset.sum_congr rfl hterm_simp]
      _ ≤ 2 ^ p * ∑' k : ℤ, a k ^ (1 - p * θ) * (2 ^ p) ^ k :=
          mul_le_mul_of_nonneg_left hfin_tsum (by positivity)
  have hp_bound :
      discreteLpNorm h q f ^ p ≤
        (2 ^ p * (2 ^ p) ^ (1 / (1 - p * θ)) * (2 ^ p * (2 ^ p / (2 ^ p - 1)) / (2 * c_ker))) *
          discreteWspSeminorm θ h p f ^ p := by
    have halg_bound := halg.2.2
    rw [show -(p * θ) = -p * θ by ring] at halg_bound
    have hA_nonneg : 0 ≤ ∑' i : ℤ, A_rhs i := tsum_nonneg hA_rhs_nn
    have hA_mul_2p : ∑' i : ℤ, A_rhs i ≤ 2 ^ p * ∑' i : ℤ, A_rhs i :=
      le_mul_of_one_le_left hA_nonneg h2p_gt1.le
    calc discreteLpNorm h q f ^ p
        ≤ 2 ^ p * ∑' k : ℤ, a k ^ (1 - p * θ) * (2 ^ p) ^ k := hnorm_upper
      _ ≤ 2 ^ p * ((2 ^ p) ^ (1 / (1 - p * θ)) *
            ∑' k : ℤ, (if a k = 0 then 0 else a (k + 1) * a k ^ (-p * θ) * (2 ^ p) ^ k)) :=
          mul_le_mul_of_nonneg_left halg_bound (by positivity)
      _ = 2 ^ p * (2 ^ p) ^ (1 / (1 - p * θ)) * (∑' i : ℤ, A_rhs i) := by
          rw [hArhs_tsum]; ring
      _ ≤ 2 ^ p * (2 ^ p) ^ (1 / (1 - p * θ)) * (2 ^ p * ∑' i : ℤ, A_rhs i) := by
          gcongr
      _ ≤ 2 ^ p * (2 ^ p) ^ (1 / (1 - p * θ)) *
            (2 ^ p * ((2 ^ p / (2 ^ p - 1)) * ∑ l ∈ K_range, L l)) := by
          gcongr
      _ ≤ 2 ^ p * (2 ^ p) ^ (1 / (1 - p * θ)) *
            (2 ^ p * ((2 ^ p / (2 ^ p - 1)) *
              (discreteWspSeminorm θ h p f ^ p / (2 * c_ker)))) := by
          gcongr
          rw [le_div_iff₀ (by positivity), mul_comm]
          exact hL_sum_bound
      _ = (2 ^ p * (2 ^ p) ^ (1 / (1 - p * θ)) * (2 ^ p * (2 ^ p / (2 ^ p - 1)) / (2 * c_ker))) *
            discreteWspSeminorm θ h p f ^ p := by ring
  have hC_eq :
      2 ^ p * (2 ^ p) ^ (1 / (1 - p * θ)) * (2 ^ p * (2 ^ p / (2 ^ p - 1)) / (2 * c_ker)) =
        (4 * ((2 ^ p / (2 * c_ker * (2 ^ p - 1))) *
          (2 ^ p) ^ (1 / (1 - p * θ))) ^ (1 / p)) ^ p := by
    have hsub : (0 : ℝ) < (2 : ℝ) ^ p - 1 := sub_pos.mpr h2p_gt1
    have hinner_nn : 0 ≤ (2 ^ p / (2 * c_ker * (2 ^ p - 1))) * (2 ^ p) ^ (1 / (1 - p * θ)) := by
      positivity
    rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hinner_nn _),
      ← Real.rpow_mul hinner_nn, one_div_mul_cancel hppos.ne', Real.rpow_one,
      show (4 : ℝ) ^ p = (2 * 2 : ℝ) ^ p by norm_num, Real.mul_rpow zero_le_two zero_le_two]
    have hc_ne : c_ker ≠ 0 := hcker_pos.ne'
    have hsub_ne : (2 : ℝ) ^ p - 1 ≠ 0 := hsub.ne'
    field_simp [hc_ne, hsub_ne]
  rw [hC_eq] at hp_bound
  have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg (discreteLpNorm_nonneg hh.le q f) p)
    hp_bound (one_div_nonneg.mpr hppos.le)
  rw [← Real.rpow_mul (discreteLpNorm_nonneg hh.le q f), mul_one_div_cancel hppos.ne',
    Real.rpow_one,
    Real.mul_rpow (by positivity) (Real.rpow_nonneg (discreteWspSeminorm_nonneg θ h p f) p),
    ← Real.rpow_mul (by positivity), mul_one_div_cancel hppos.ne', Real.rpow_one,
    ← Real.rpow_mul (discreteWspSeminorm_nonneg θ h p f), mul_one_div_cancel hppos.ne',
    Real.rpow_one] at hrpow
  exact hrpow

/-- **Discrete subcritical fractional Sobolev inequality** (`p ≥ 1`, `θ > 0`, `p * θ < 1`):
every `f ∈ W^{θ,p}_h(ℤ)` belongs to `ℓ^{p_θ^*}_h(ℤ)` and satisfies
`‖f‖_{ℓ^{p_θ^*}_h} ≤ C(p, θ) * [f]_{W^{θ,p}_h}` with a constant independent of `h > 0`. -/
theorem discreteSobolev_subcritical {p θ : ℝ} (hp : 1 ≤ p) (hθ0 : 0 < θ)
    (hpθ : p * θ < 1) :
    ∃ C > 0, ∀ {h : ℝ}, 0 < h → ∀ {f : ℤ → ℝ}, MemDiscreteWsp θ h p f →
      MemDiscreteLp h (discreteFractionalExp p θ) f ∧
        discreteLpNorm h (discreteFractionalExp p θ) f ≤ C * discreteWspSeminorm θ h p f := by
  have hppos : 0 < p := zero_lt_one.trans_le hp
  set c_ker : ℝ := (2 / (p * θ)) * ((3 / 2 : ℝ) ^ (-p * θ))
  have h2p_gt1 : (1 : ℝ) < (2 : ℝ) ^ p := Real.one_lt_rpow one_lt_two hppos
  set C : ℝ := 4 * ((2 ^ p / (2 * c_ker * (2 ^ p - 1))) * (2 ^ p) ^ (1 / (1 - p * θ))) ^ (1 / p)
  have hC_pos : 0 < C := by
    have hcker : 0 < c_ker := by dsimp [c_ker]; positivity
    have hsub : (0 : ℝ) < (2 : ℝ) ^ p - 1 := sub_pos.mpr h2p_gt1
    dsimp [C]
    exact mul_pos (by norm_num) (Real.rpow_pos_of_pos
      (mul_pos (div_pos (by positivity) (mul_pos (mul_pos two_pos hcker) hsub)) (by positivity)) _)
  refine ⟨C, hC_pos, fun {h} hh {f} hf ↦ ?_⟩
  set q : ℝ := discreteFractionalExp p θ
  have hq_pos : 0 < q := discreteFractionalExp_pos hppos hpθ
  have hfin_bound : ∀ N : ℕ,
      discreteLpNorm h q (cutoffSeq N f) ≤ C * discreteWspSeminorm θ h p (cutoffSeq N f) :=
    fun N ↦ discreteSobolev_subcritical_finite_support hp hθ0 hpθ hh
      (fun _ hi ↦ cutoffSeq_of_gt N f hi)
  have htend_sem :
      Tendsto (fun N : ℕ ↦ discreteWspSeminorm θ h p (cutoffSeq N f)) atTop
        (𝓝 (discreteWspSeminorm θ h p f)) := by
    have hlim0 := tendsto_discreteWspSeminorm_sub_cutoffSeq hθ0 hh hp hf
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _) ?_ hlim0)
    intro N
    rw [Real.norm_eq_abs, abs_sub_comm]
    have hmemN := memDiscreteWsp_cutoffSeq hθ0 hh hppos N f
    have hmemSub := memDiscreteWsp_sub hp hf hmemN
    have h1 := discreteWspSeminorm_triangle hp hmemN hmemSub
    have hsub1 : cutoffSeq N f + (f - cutoffSeq N f) = f := add_sub_cancel _ _
    rw [hsub1] at h1
    have h2 := discreteWspSeminorm_triangle hp hf
      ((memDiscreteWsp_neg θ h p _).mpr hmemSub)
    have hsub2 : f + -(f - cutoffSeq N f) = cutoffSeq N f := by ring
    rw [hsub2, discreteWspSeminorm_neg] at h2
    exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  have hsum_fin : ∀ s : Finset ℤ,
      ∑ i ∈ s, h * |f i| ^ q ≤ (C * discreteWspSeminorm θ h p f) ^ q := by
    intro s
    by_cases hsne : s.Nonempty
    · let N₀ : ℕ := (s.image Int.natAbs).max' (hsne.image _)
      have hN₀ : ∀ N ≥ N₀, ∀ i ∈ s, cutoffSeq N f i = f i := fun N hN i hi ↦ by
        apply cutoffSeq_of_le
        have hle : i.natAbs ≤ N₀ :=
          Finset.le_max' (s.image Int.natAbs) _ (Finset.mem_image_of_mem _ hi)
        rw [abs_le]; omega
      have hle_ev : ∀ N ≥ N₀,
          ∑ i ∈ s, h * |f i| ^ q ≤ (C * discreteWspSeminorm θ h p (cutoffSeq N f)) ^ q := by
        intro N hN
        have hsum_eq : ∑ i ∈ s, h * |f i| ^ q = ∑ i ∈ s, h * |cutoffSeq N f i| ^ q :=
          Finset.sum_congr rfl fun i hi ↦ by rw [hN₀ N hN i hi]
        have hmem_lp := memDiscreteLp_cutoffSeq h q hq_pos.ne' (N := N) f
        have htsum_ge : ∑ i ∈ s, h * |cutoffSeq N f i| ^ q ≤ discreteLpSum h q (cutoffSeq N f) := by
          rw [discreteLpSum_def, ← tsum_mul_left]
          exact ((memDiscreteLp_def h q _).mp hmem_lp).sum_le_tsum s fun _ _ ↦
            mul_nonneg hh.le (Real.rpow_nonneg (abs_nonneg _) q)
        have hlpsum_eq : discreteLpSum h q (cutoffSeq N f) =
            discreteLpNorm h q (cutoffSeq N f) ^ q :=
          (discreteLpNorm_rpow_eq hh.le hq_pos _).symm
        calc ∑ i ∈ s, h * |f i| ^ q
            = ∑ i ∈ s, h * |cutoffSeq N f i| ^ q := hsum_eq
          _ ≤ discreteLpSum h q (cutoffSeq N f) := htsum_ge
          _ = discreteLpNorm h q (cutoffSeq N f) ^ q := hlpsum_eq
          _ ≤ (C * discreteWspSeminorm θ h p (cutoffSeq N f)) ^ q :=
              Real.rpow_le_rpow (discreteLpNorm_nonneg hh.le q _) (hfin_bound N) hq_pos.le
      have htend_rhs :
          Tendsto (fun N : ℕ ↦ (C * discreteWspSeminorm θ h p (cutoffSeq N f)) ^ q) atTop
            (𝓝 ((C * discreteWspSeminorm θ h p f) ^ q)) :=
        ((Real.continuous_rpow_const hq_pos.le).continuousAt.tendsto).comp
          (tendsto_const_nhds.mul htend_sem)
      exact le_of_tendsto_of_tendsto tendsto_const_nhds htend_rhs
        (eventually_atTop.mpr ⟨N₀, fun N hN ↦ hle_ev N hN⟩)
    · rw [Finset.not_nonempty_iff_eq_empty] at hsne
      rw [hsne, Finset.sum_empty]
      exact Real.rpow_nonneg (mul_nonneg hC_pos.le (discreteWspSeminorm_nonneg θ h p f)) q
  have hmem_q : MemDiscreteLp h q f := by
    rw [memDiscreteLp_def]
    exact summable_of_sum_le (fun i ↦ mul_nonneg hh.le (Real.rpow_nonneg (abs_nonneg _) q)) hsum_fin
  have htsum_le : discreteLpSum h q f ≤ (C * discreteWspSeminorm θ h p f) ^ q := by
    rw [discreteLpSum_def, ← tsum_mul_left]
    exact ((memDiscreteLp_def h q f).mp hmem_q).tsum_le_of_sum_le hsum_fin
  refine ⟨hmem_q, ?_⟩
  rw [← discreteLpNorm_rpow_eq hh.le hq_pos f] at htsum_le
  have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg (discreteLpNorm_nonneg hh.le q f) q)
    htsum_le (one_div_nonneg.mpr hq_pos.le)
  rw [← Real.rpow_mul (discreteLpNorm_nonneg hh.le q f), mul_one_div_cancel hq_pos.ne',
    Real.rpow_one, ← Real.rpow_mul (mul_nonneg hC_pos.le (discreteWspSeminorm_nonneg θ h p f)),
    mul_one_div_cancel hq_pos.ne', Real.rpow_one] at hrpow
  exact hrpow

/-- **Discrete critical/supercritical fractional Sobolev inequality** (`p ≥ 1`, `1 ≤ p * θ`, hence
`θ > 0`, and `p ≤ q`): every `f ∈ W^{θ,p}_h(ℤ)` belongs to `ℓ^q_h(ℤ)` and satisfies
`‖f‖_{ℓ^q_h} ≤ C(p, θ, q) * ‖f‖_{W^{θ,p}_h}` with `C` independent of `h > 0`. -/
theorem discreteSobolev_critical_or_super {p θ q : ℝ} (hp : 1 ≤ p)
    (hpθ : 1 ≤ p * θ) (hq : p ≤ q) :
    ∃ C > 0, ∀ {h : ℝ}, 0 < h → ∀ {f : ℤ → ℝ}, MemDiscreteWsp θ h p f →
      MemDiscreteLp h q f ∧ discreteLpNorm h q f ≤ C * discreteWspNorm θ h p f := by
  have hppos : 0 < p := zero_lt_one.trans_le hp
  rcases eq_or_lt_of_le hq with rfl | hpq
  · refine ⟨1, zero_lt_one, fun {h} _ {f} hf ↦ ⟨((memDiscreteWsp_def θ h p f).mp hf).1, ?_⟩⟩
    rw [one_mul, discreteWspNorm_def]
    linarith [discreteWspSeminorm_nonneg θ h p f]
  · set θ₀ : ℝ := (1 - p / (q + 1)) / p
    have hq1_pos : 0 < q + 1 := by linarith
    have hp_lt_q1 : p < q + 1 := by linarith
    have hθ₀_pos : 0 < θ₀ := by
      dsimp [θ₀]
      exact div_pos (sub_pos.mpr ((div_lt_one hq1_pos).mpr hp_lt_q1)) hppos
    have hpθ₀ : p * θ₀ < 1 := by
      dsimp [θ₀]
      rw [mul_div_cancel₀ _ hppos.ne']
      linarith [div_pos hppos hq1_pos]
    have hθ₀_le_θ : θ₀ ≤ θ := by
      have : p * θ₀ ≤ p * θ := hpθ₀.le.trans hpθ
      exact le_of_mul_le_mul_left this hppos
    have hexp_eq : discreteFractionalExp p θ₀ = q + 1 := by
      rw [discreteFractionalExp_eq_div hpθ₀]
      dsimp [θ₀]
      rw [mul_div_cancel₀ _ hppos.ne']
      have h1 : 1 - (1 - p / (q + 1)) = p / (q + 1) := by ring
      rw [h1, div_div_eq_mul_div, mul_div_cancel_left₀ _ hppos.ne']
    obtain ⟨C₁, hC₁_pos, hsob⟩ := discreteSobolev_subcritical hp hθ₀_pos hpθ₀
    set C_emb : ℝ := (1 + 2 ^ (p + 1) * (1 + 1 / (p * θ₀))) ^ (1 / p)
    set C : ℝ := max 1 (C₁ * C_emb)
    have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    refine ⟨C, hC_pos, fun {h} hh {f} hf ↦ ?_⟩
    have hf₀ : MemDiscreteWsp θ₀ h p f :=
      memDiscreteWsp_of_le hθ₀_pos hθ₀_le_θ hh hp hf
    have hsob_f := hsob hh hf₀
    rw [hexp_eq] at hsob_f
    have hlp_p : MemDiscreteLp h p f := ((memDiscreteWsp_def θ h p f).mp hf).1
    obtain ⟨hlp_q, hnorm_interp⟩ := memDiscreteLp_and_norm_le_interp hh.le hppos hpq.le
      (by linarith : q ≤ q + 1) (by linarith : p < q + 1) hlp_p hsob_f.1
    have hsem_le : discreteWspSeminorm θ₀ h p f ≤ C_emb * discreteWspNorm θ h p f :=
      (memDiscreteWsp_of_le_and_seminorm_le hθ₀_pos hθ₀_le_θ hh hp hf).2
    have hq1_le : discreteLpNorm h (q + 1) f ≤ (C₁ * C_emb) * discreteWspNorm θ h p f := by
      calc discreteLpNorm h (q + 1) f
          ≤ C₁ * discreteWspSeminorm θ₀ h p f := hsob_f.2
        _ ≤ C₁ * (C_emb * discreteWspNorm θ h p f) := mul_le_mul_of_nonneg_left hsem_le hC₁_pos.le
        _ = (C₁ * C_emb) * discreteWspNorm θ h p f := by ring
    have hp_le : discreteLpNorm h p f ≤ C * discreteWspNorm θ h p f := by
      have h1 : discreteLpNorm h p f ≤ 1 * discreteWspNorm θ h p f := by
        rw [one_mul, discreteWspNorm_def]; linarith [discreteWspSeminorm_nonneg θ h p f]
      exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (discreteWspNorm_nonneg θ p hh.le f))
    have hq1_le' : discreteLpNorm h (q + 1) f ≤ C * discreteWspNorm θ h p f :=
      hq1_le.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (discreteWspNorm_nonneg θ p hh.le f))
    refine ⟨hlp_q, hnorm_interp.trans (max_le hp_le hq1_le')⟩

/-- `p = 2` specialization of the discrete fractional Sobolev inequality, combining the
subcritical (`2 * θ < 1`) and critical/supercritical (`1 ≤ 2 * θ`) regimes. -/
theorem discreteSobolev_p2 {θ : ℝ} (hθ0 : 0 < θ) :
    (2 * θ < 1 → ∃ C > 0, ∀ {h : ℝ}, 0 < h → ∀ {f : ℤ → ℝ}, MemDiscreteWsp θ h 2 f →
      MemDiscreteLp h (discreteFractionalExp 2 θ) f ∧
        discreteLpNorm h (discreteFractionalExp 2 θ) f ≤ C * discreteWspSeminorm θ h 2 f) ∧
    (1 ≤ 2 * θ → ∀ {q : ℝ}, 2 ≤ q → ∃ C > 0, ∀ {h : ℝ}, 0 < h → ∀ {f : ℤ → ℝ},
      MemDiscreteWsp θ h 2 f →
        MemDiscreteLp h q f ∧ discreteLpNorm h q f ≤ C * discreteWspNorm θ h 2 f) :=
  ⟨fun hsub ↦ discreteSobolev_subcritical one_le_two hθ0 hsub,
   fun hsup _ hq ↦ discreteSobolev_critical_or_super one_le_two hsup hq⟩

end PaperLib.DiscreteSobolev

