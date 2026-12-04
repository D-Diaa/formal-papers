module

public import PaperLib.Analysis.TranslationalTiling.Periodicity

import PaperLib.Analysis.TranslationalTiling.BandLimitedTiling
import PaperLib.Analysis.TranslationalTiling.HolomorphicStripGlue
import PaperLib.Analysis.TranslationalTiling.SubshiftPeriodicity
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.PSeries

/-!
# Periodicity of Finite-Local-Complexity `L¹` Translational Tilings

Pure-proof under standard Lean axioms of the Iosevich--Kolountzakis / Kolountzakis--Lev
periodicity theorem for
one-dimensional `L¹` translational tilings along sets of finite local complexity
(`HasFLCL1TilingPeriodic`), combining:

1. **Neumann band-limited inversion** (`BandLimitedTiling`): every Schwartz function with Fourier
   support in `(-a, a)` tiles `ℝ` along `S` at constant level `D = (∫ ψ)⁻¹`.
2. **Orbit-closure stability**: every gap sequence `y ∈ orbitClosureGapSeq s` yields a cumulative
   enumeration `cumulEnumOfGapSeq y` satisfying the same band-limited tiling identity.
3. **Laplace–Dirichlet gluing and half-line uniqueness** (`HolomorphicStripGlue` +
   `BandLimitedTiling`): for any two sequences `y₁, y₂ ∈ orbitClosureGapSeq s`, agreeing on either
   `(-∞, 0)` or `[0, ∞)` forces their glued strip transforms to coincide identically, proving
   two-sided unique determination.
4. **Symbolic subshift periodicity** (`SubshiftPeriodicity`): two-sided unique determination on
   `orbitClosureGapSeq s` forces `S` to be periodic.

## Main declarations

* `MeasureTheory.hasFLCL1TilingPeriodic`
-/

@[expose] public section
noncomputable section

open Complex Filter Metric Set
open scoped FourierTransform SchwartzMap Topology

namespace MeasureTheory

private lemma step_lower_zero_nat {r : ℤ → ℝ} {δ₀ : ℝ} (hr0 : r 0 = 0)
    (hlo : ∀ n : ℤ, δ₀ ≤ r (n + 1) - r n) (k : ℕ) : (k : ℝ) * δ₀ ≤ r k := by
  induction k with
  | zero => simp [hr0]
  | succ k ih =>
    have hg := hlo (k : ℤ)
    push_cast at hg ⊢
    linarith

private lemma step_lower_zero_neg {r : ℤ → ℝ} {δ₀ : ℝ} (hr0 : r 0 = 0)
    (hlo : ∀ n : ℤ, δ₀ ≤ r (n + 1) - r n) (k : ℕ) : r (-(k : ℤ)) ≤ -((k : ℝ) * δ₀) := by
  induction k with
  | zero => simp [hr0]
  | succ k ih =>
    have hg := hlo (-((k + 1 : ℕ) : ℤ))
    have heq : -((k + 1 : ℕ) : ℤ) + 1 = -(k : ℤ) := by omega
    rw [heq] at hg
    push_cast at hg ⊢
    linarith

private lemma step_abs_lower_bound {r : ℤ → ℝ} {δ₀ : ℝ} (hδ₀ : 0 < δ₀) (hr0 : r 0 = 0)
    (hlo : ∀ n : ℤ, δ₀ ≤ r (n + 1) - r n) (n : ℤ) : (n.natAbs : ℝ) * δ₀ ≤ |r n| := by
  rcases le_or_gt 0 n with hge | hlt
  · have hk : (n.natAbs : ℝ) = (n : ℝ) := by
      have hna : (n.natAbs : ℤ) = n := Int.ofNat_natAbs_of_nonneg hge
      rw [← Int.cast_natCast, hna]
    have h1 := step_lower_zero_nat hr0 hlo n.toNat
    have hkn : ((n.toNat : ℕ) : ℤ) = n := Int.toNat_of_nonneg hge
    rw [hkn] at h1
    have hnn : 0 ≤ r n := le_trans (mul_nonneg (Nat.cast_nonneg _) hδ₀.le) h1
    rw [abs_of_nonneg hnn, hk]
    have hcast : ((n.toNat : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast hkn
    rwa [← hcast]
  · have h1 := step_lower_zero_neg hr0 hlo (-n).toNat
    have hkn : -((-n).toNat : ℤ) = n := by omega
    rw [hkn] at h1
    have hnp : r n ≤ 0 := h1.trans (neg_nonpos.mpr (mul_nonneg (Nat.cast_nonneg _) hδ₀.le))
    rw [abs_of_nonpos hnp]
    have hka : n.natAbs = (-n).toNat := by omega
    rw [hka]; linarith

private lemma schwartz_tail_sum_bound {f : 𝓢(ℝ, ℂ)} {δ₀ : ℝ} (hδ₀ : 0 < δ₀) (x : ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ (r : ℤ → ℝ), r 0 = 0 → (∀ n : ℤ, δ₀ ≤ r (n + 1) - r n) →
      (Summable fun n : ℤ ↦ f (x - r n)) ∧
        ∑' n : ℤ, (if (N₀ : ℤ) < |n| then ‖f (x - r n)‖ else 0) < ε := by
  let C₀ := SchwartzMap.seminorm ℝ 0 0 f
  let C₂ := SchwartzMap.seminorm ℝ 2 0 f
  let C : ℝ := C₀ + C₂
  have hC : 0 ≤ C := add_nonneg (apply_nonneg _ _) (apply_nonneg _ _)
  have hfb (u : ℝ) : ‖f u‖ ≤ C / (1 + u ^ 2) := by
    have h0 : ‖f u‖ ≤ C₀ := by simpa [C₀] using SchwartzMap.le_seminorm ℝ 0 0 f u
    have h2 : |u| ^ 2 * ‖f u‖ ≤ C₂ := by
      simpa [C₂, Real.norm_eq_abs] using SchwartzMap.le_seminorm ℝ 2 0 f u
    rw [sq_abs] at h2
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 1 + u ^ 2)]
    linarith [h0, h2]
  let B : ℕ → ℝ := fun k ↦ C / (1 + (max ((k : ℝ) * δ₀ - |x|) 0) ^ 2)
  have hB_nn (k : ℕ) : 0 ≤ B k := by positivity
  have hB_summ : Summable B := by
    have h1 : Summable fun k : ℕ ↦ 4 * C / δ₀ ^ 2 * (1 / ((k : ℝ) ^ 2)) :=
      (Real.summable_one_div_nat_pow.mpr one_lt_two).mul_left (4 * C / δ₀ ^ 2)
    refine Summable.of_norm_bounded_eventually_nat h1 ?_
    let K₀ : ℕ := ⌈(2 * |x| + 1) / δ₀⌉₊ + 1
    filter_upwards [eventually_ge_atTop K₀] with k hk
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
    have hk_ge : (2 * |x| + 1) / δ₀ ≤ k := by
      have : (⌈(2 * |x| + 1) / δ₀⌉₊ : ℝ) ≤ k := by
        exact_mod_cast (by omega : ⌈(2 * |x| + 1) / δ₀⌉₊ ≤ k)
      exact (Nat.le_ceil _).trans this
    have hkx : (k : ℝ) * δ₀ / 2 ≤ (k : ℝ) * δ₀ - |x| := by
      have := (div_le_iff₀ hδ₀).mp hk_ge
      linarith
    have hmax_pos : (k : ℝ) * δ₀ / 2 ≤ max ((k : ℝ) * δ₀ - |x|) 0 :=
      hkx.trans (le_max_left _ _)
    have hden_pos : 0 < 1 + (max ((k : ℝ) * δ₀ - |x|) 0) ^ 2 := by positivity
    rw [Real.norm_of_nonneg (div_nonneg hC hden_pos.le)]
    calc B k ≤ C / (((k : ℝ) * δ₀ / 2) ^ 2) := by
          refine div_le_div_of_nonneg_left hC (by positivity) ?_
          nlinarith [mul_pos hk_pos hδ₀]
      _ = 4 * C / δ₀ ^ 2 * (1 / ((k : ℝ) ^ 2)) := by
          field_simp [hk_pos.ne', hδ₀.ne']; ring
  have htend : Tendsto (fun N : ℕ ↦ 2 * ∑' m : ℕ, B (N + 1 + m)) atTop (𝓝 0) := by
    have hrem : Tendsto (fun M : ℕ ↦ ∑' m : ℕ, B (M + m)) atTop (𝓝 0) := by
      have hsub : (fun M : ℕ ↦ ∑' m : ℕ, B (M + m)) =
          fun M : ℕ ↦ (∑' k : ℕ, B k) - ∑ k ∈ Finset.range M, B k := by
        ext M
        rw [show (fun m : ℕ ↦ B (M + m)) = fun m : ℕ ↦ B (m + M) from
          funext fun m ↦ by rw [add_comm]]
        exact eq_sub_of_add_eq' (hB_summ.sum_add_tsum_nat_add M)
      rw [hsub]
      simpa using (tendsto_const_nhds (x := ∑' k : ℕ, B k)).sub hB_summ.hasSum.tendsto_sum_nat
    simpa [mul_zero] using (hrem.comp (tendsto_add_atTop_nat 1)).const_mul 2
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (htend.eventually (Iio_mem_nhds hε))
  refine ⟨N₀, fun r hr0 hlo ↦ ?_⟩
  have hterm_le (n : ℤ) : ‖f (x - r n)‖ ≤ B n.natAbs := by
    refine (hfb _).trans (div_le_div_of_nonneg_left hC (by positivity) ?_)
    have hstep_abs := step_abs_lower_bound hδ₀ hr0 hlo n
    have hmax_le : max ((n.natAbs : ℝ) * δ₀ - |x|) 0 ≤ |x - r n| := by
      refine max_le ?_ (abs_nonneg _)
      have htri : |r n| - |x| ≤ |x - r n| := by
        have := abs_sub_abs_le_abs_sub (r n) x
        rw [abs_sub_comm] at this
        exact this
      linarith
    have hsq : (max ((n.natAbs : ℝ) * δ₀ - |x|) 0) ^ 2 ≤ (x - r n) ^ 2 := by
      rw [← sq_abs (x - r n)]
      exact pow_le_pow_left₀ (le_max_right _ _) hmax_le 2
    linarith
  let e : ℕ ⊕ ℕ ≃ ℤ :=
    { toFun := Sum.elim (fun k : ℕ ↦ (k : ℤ)) (fun k : ℕ ↦ -(k + 1 : ℤ))
      invFun := fun n ↦ if 0 ≤ n then Sum.inl n.toNat else Sum.inr ((-n - 1).toNat)
      left_inv := by rintro (k | k) <;> [simp; (simp; omega)]
      right_inv := by intro n; dsimp only; split_ifs <;> (simp; omega) }
  have hB_Z : Summable fun n : ℤ ↦ B n.natAbs := by
    rw [summable_int_iff_summable_nat_and_neg]
    exact ⟨hB_summ.congr fun k ↦ by simp,
      hB_summ.congr fun k ↦ by rw [show (-(k : ℤ)).natAbs = k by omega]⟩
  have hnorm_summ : Summable fun n : ℤ ↦ ‖f (x - r n)‖ :=
    hB_Z.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le
  have htail_summ : Summable fun n : ℤ ↦ (if (N₀ : ℤ) < |n| then ‖f (x - r n)‖ else 0) :=
    hnorm_summ.of_nonneg_of_le (fun n ↦ by split_ifs <;> positivity) fun n ↦ by
      split_ifs <;> simp [norm_nonneg]
  have htail_B : Summable fun n : ℤ ↦ (if (N₀ : ℤ) < |n| then B n.natAbs else 0) :=
    hB_Z.of_nonneg_of_le (fun n ↦ by split_ifs <;> positivity) fun n ↦ by
      split_ifs <;> simp [hB_nn]
  refine ⟨hnorm_summ.of_norm, ?_⟩
  have h1 : (∑' n : ℤ, (if (N₀ : ℤ) < |n| then ‖f (x - r n)‖ else 0)) ≤
      ∑' n : ℤ, (if (N₀ : ℤ) < |n| then B n.natAbs else 0) :=
    htail_summ.tsum_le_tsum (fun n ↦ by split_ifs with h <;> [exact hterm_le n; exact le_rfl])
      htail_B
  have h2 : (∑' n : ℤ, (if (N₀ : ℤ) < |n| then B n.natAbs else 0)) =
      2 * ∑' m : ℕ, B (N₀ + 1 + m) := by
    let gL : ℕ → ℝ := fun k ↦ if (N₀ : ℤ) < |(k : ℤ)| then B (k : ℤ).natAbs else 0
    let gR : ℕ → ℝ := fun k ↦ if (N₀ : ℤ) < |-(k + 1 : ℤ)| then B (-(k + 1 : ℤ)).natAbs else 0
    have hL : Summable gL := htail_B.comp_injective fun _ _ h ↦ by exact_mod_cast h
    have hR : Summable gR := htail_B.comp_injective fun _ _ h ↦ by omega
    have heq_sum : (∑' n : ℤ, (if (N₀ : ℤ) < |n| then B n.natAbs else 0)) =
        (∑' k : ℕ, gL k) + ∑' k : ℕ, gR k := by
      rw [← e.tsum_eq]
      exact hL.tsum_sum hR
    have hpos : (∑' k : ℕ, gL k) = ∑' m : ℕ, B (N₀ + 1 + m) := by
      have hsh := hL.sum_add_tsum_nat_add (N₀ + 1)
      have hfin0 : ∑ k ∈ Finset.range (N₀ + 1), gL k = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by
          have hk_lt : k ≤ N₀ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          change (if (N₀ : ℤ) < |(k : ℤ)| then B (k : ℤ).natAbs else 0) = 0
          rw [ite_eq_right (fun h ↦ by rw [abs_of_nonneg (by positivity)] at h; omega)]
      rw [hfin0, zero_add] at hsh
      rw [← hsh]
      refine tsum_congr fun m ↦ ?_
      change (if (N₀ : ℤ) < |((m + (N₀ + 1) : ℕ) : ℤ)| then B ((m + (N₀ + 1) : ℕ) : ℤ).natAbs
        else 0) = B (N₀ + 1 + m)
      have hgt : (N₀ : ℤ) < |((m + (N₀ + 1) : ℕ) : ℤ)| := by
        rw [abs_of_nonneg (by positivity)]; omega
      rw [ite_eq_left hgt]
      have hna : ((m + (N₀ + 1) : ℕ) : ℤ).natAbs = N₀ + 1 + m := by omega
      rw [hna]
    have hneg : (∑' k : ℕ, gR k) = ∑' m : ℕ, B (N₀ + 1 + m) := by
      have hsh := hR.sum_add_tsum_nat_add N₀
      have hfin0 : ∑ k ∈ Finset.range N₀, gR k = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by
          have hk_lt : k < N₀ := Finset.mem_range.mp hk
          change (if (N₀ : ℤ) < |-(k + 1 : ℤ)| then B (-(k + 1 : ℤ)).natAbs else 0) = 0
          rw [ite_eq_right (fun h ↦ by rw [abs_neg, abs_of_nonneg (by positivity)] at h; omega)]
      rw [hfin0, zero_add] at hsh
      rw [← hsh]
      refine tsum_congr fun m ↦ ?_
      change (if (N₀ : ℤ) < |-((m + N₀ : ℕ) + 1 : ℤ)| then B (-((m + N₀ : ℕ) + 1 : ℤ)).natAbs
        else 0) = B (N₀ + 1 + m)
      have hgt : (N₀ : ℤ) < |-((m + N₀ : ℕ) + 1 : ℤ)| := by
        rw [abs_neg, abs_of_nonneg (by positivity)]; omega
      rw [ite_eq_left hgt]
      have hna : (-((m + N₀ : ℕ) + 1 : ℤ)).natAbs = N₀ + 1 + m := by omega
      rw [hna]
    rw [heq_sum, hpos, hneg, two_mul]
  exact h1.trans_lt (h2 ▸ hN₀ N₀ le_rfl)

private lemma orbitClosure_bandLimited_tiling {s : ℤ → ℝ} {δ₀ a : ℝ} {D : ℂ}
    (hδ₀ : 0 < δ₀) (hlo : ∀ n : ℤ, δ₀ ≤ s (n + 1) - s n)
    (hs_fin : (Set.range (gapSeq s)).Finite)
    (hs_tile : ∀ f : 𝓢(ℝ, ℂ), Function.support (𝓕 (f : ℝ → ℂ)) ⊆ Set.Ioo (-a) a →
      ∀ x : ℝ, Summable (fun n : ℤ ↦ f (x - s n)) ∧ (∑' n : ℤ, f (x - s n)) = D * ∫ u : ℝ, f u)
    {y : ℤ → ℝ} (hy : y ∈ orbitClosureGapSeq s)
    (hy_lo : ∀ n : ℤ, δ₀ ≤ y n)
    {f : 𝓢(ℝ, ℂ)} (hf_tsupp : tsupport (𝓕 (f : ℝ → ℂ)) ⊆ Set.Ioo (-a) a) (x : ℝ) :
    (∑' n : ℤ, f (x - cumulEnumOfGapSeq y n)) = D * ∫ u : ℝ, f u := by
  have hf_supp : Function.support (𝓕 (f : ℝ → ℂ)) ⊆ Set.Ioo (-a) a :=
    subset_tsupport (𝓕 (f : ℝ → ℂ)) |>.trans hf_tsupp
  have hy_step : ∀ n : ℤ, δ₀ ≤ cumulEnumOfGapSeq y (n + 1) - cumulEnumOfGapSeq y n := by
    intro n; rw [cumulEnumOfGapSeq_add_one, add_sub_cancel_left]; exact hy_lo n
  refine eq_of_forall_dist_le fun ε hε ↦ ?_
  obtain ⟨N₀, hN₀⟩ := schwartz_tail_sum_bound (f := f) hδ₀ x (half_pos hε)
  obtain ⟨k, -, hk_cumul⟩ := exists_shift_window_eq_of_mem_orbitClosureGapSeq hs_fin hy N₀
  let r : ℤ → ℝ := fun n ↦ s (n + k) - s k
  have hr0 : r 0 = 0 := by simp [r]
  have hr_step : ∀ n : ℤ, δ₀ ≤ r (n + 1) - r n := fun n ↦ by
    dsimp only [r]
    rw [show n + 1 + k = n + k + 1 by omega]
    linarith [hlo (n + k)]
  have h1 := hN₀ (cumulEnumOfGapSeq y) (cumulEnumOfGapSeq_zero y) hy_step
  have h2 := hN₀ r hr0 hr_step
  have hr_sum : (∑' n : ℤ, f (x - r n)) = D * ∫ u : ℝ, f u := by
    have hre : (fun n : ℤ ↦ f (x - r n)) = fun n : ℤ ↦ f ((x + s k) - s (n + k)) := by
      ext n; dsimp only [r]; ring_nf
    have hts : (∑' n : ℤ, f ((x + s k) - s (n + k))) = ∑' m : ℤ, f ((x + s k) - s m) :=
      (Equiv.addRight k).tsum_eq (fun m : ℤ ↦ f ((x + s k) - s m))
    rw [hre, hts]
    exact (hs_tile f hf_supp (x + s k)).2
  rw [dist_eq_norm, ← hr_sum, ← h1.1.tsum_sub h2.1]
  have hdiff_summ : Summable fun n : ℤ ↦ ‖f (x - cumulEnumOfGapSeq y n) - f (x - r n)‖ :=
    (h1.1.sub h2.1).norm
  have htail_summ : Summable fun n : ℤ ↦
      (if (N₀ : ℤ) < |n| then ‖f (x - cumulEnumOfGapSeq y n)‖ else 0) +
        (if (N₀ : ℤ) < |n| then ‖f (x - r n)‖ else 0) :=
    (h1.1.norm.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
      (fun _ ↦ by split_ifs <;> simp [norm_nonneg])).add
      (h2.1.norm.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
        (fun _ ↦ by split_ifs <;> simp [norm_nonneg]))
  have hle_sum : ‖∑' n : ℤ, (f (x - cumulEnumOfGapSeq y n) - f (x - r n))‖ ≤
      (∑' n : ℤ, if (N₀ : ℤ) < |n| then ‖f (x - cumulEnumOfGapSeq y n)‖ else 0) +
        (∑' n : ℤ, if (N₀ : ℤ) < |n| then ‖f (x - r n)‖ else 0) := by
    calc ‖∑' n : ℤ, (f (x - cumulEnumOfGapSeq y n) - f (x - r n))‖
        ≤ ∑' n : ℤ, ‖f (x - cumulEnumOfGapSeq y n) - f (x - r n)‖ :=
          norm_tsum_le_tsum_norm hdiff_summ
      _ ≤ ∑' n : ℤ, ((if (N₀ : ℤ) < |n| then ‖f (x - cumulEnumOfGapSeq y n)‖ else 0) +
            (if (N₀ : ℤ) < |n| then ‖f (x - r n)‖ else 0)) := by
          refine hdiff_summ.tsum_le_tsum (fun n ↦ ?_) htail_summ
          by_cases hn : (N₀ : ℤ) < |n|
          · simp only [hn, ↓reduceIte]; exact norm_sub_le _ _
          · have hle : |n| ≤ (N₀ : ℤ) := not_lt.mp hn
            have heq : cumulEnumOfGapSeq y n = r n := hk_cumul n hle
            simp only [hn, ↓reduceIte, heq, sub_self, norm_zero, add_zero, le_rfl]
      _ = _ := (h1.1.norm.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
            (fun _ ↦ by split_ifs <;> simp [norm_nonneg])).tsum_add
            (h2.1.norm.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
              (fun _ ↦ by split_ifs <;> simp [norm_nonneg]))
  exact (hle_sum.trans (add_le_add h1.2.le h2.2.le)).trans_eq (add_halves ε)

private lemma strip_analytic_identity {a : ℝ} {H₁ H₂ : ℂ → ℂ}
    (hH₁ : DifferentiableOn ℂ H₁ {z : ℂ | |z.re| < a})
    (hH₂ : DifferentiableOn ℂ H₂ {z : ℂ | |z.re| < a})
    (hz₀ : ∃ z₀ : ℂ, |z₀.re| < a ∧ H₁ =ᶠ[𝓝 z₀] H₂) :
    ∀ z : ℂ, |z.re| < a → H₁ z = H₂ z := by
  let U : Set ℂ := {z : ℂ | |z.re| < a}
  have hU_open : IsOpen U := isOpen_lt (continuous_abs.comp Complex.continuous_re) continuous_const
  have hU_conv : Convex ℝ U := by
    intro u hu v hv a₀ b₀ ha₀ hb₀ hab
    simp only [U, Set.mem_ofPred_eq] at hu hv ⊢
    have hre : ((a₀ • u + b₀ • v : ℂ)).re = a₀ * u.re + b₀ * v.re := by simp [real_smul]
    rw [hre]
    calc |a₀ * u.re + b₀ * v.re| ≤ |a₀ * u.re| + |b₀ * v.re| := abs_add_le _ _
      _ = a₀ * |u.re| + b₀ * |v.re| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha₀, abs_of_nonneg hb₀]
      _ < a₀ * a + b₀ * a := by
          rcases eq_or_lt_of_le ha₀ with rfl | ha₀_pos
          · rw [zero_add] at hab; subst hab; nlinarith
          · rcases eq_or_lt_of_le hb₀ with rfl | hb₀_pos
            · rw [add_zero] at hab; subst hab; nlinarith
            · exact add_lt_add (mul_lt_mul_of_pos_left hu ha₀_pos)
                (mul_lt_mul_of_pos_left hv hb₀_pos)
      _ = (a₀ + b₀) * a := by ring
      _ = a := by rw [hab, one_mul]
  have hana : AnalyticOnNhd ℂ (fun z ↦ H₁ z - H₂ z) U :=
    (hH₁.sub hH₂).analyticOnNhd hU_open
  obtain ⟨z₀, hz₀_mem, hev⟩ := hz₀
  have hzero : EqOn (fun z ↦ H₁ z - H₂ z) 0 U :=
    hana.eqOn_zero_of_preconnected_of_eventuallyEq_zero hU_conv.isPreconnected hz₀_mem
      (hev.mono fun z hz ↦ by simp [hz])
  intro z hz
  exact sub_eq_zero.mp (hzero hz)

/-- **Iosevich–Kolountzakis / Kolountzakis–Lev periodicity theorem (`[IK13, KL16]`).**
Every integrable function `ψ : ℝ → ℝ` (not necessarily nonnegative) that tiles `ℝ` at level `1`
almost everywhere along a set `S ⊆ ℝ` of finite local complexity forces `S` to be periodic. -/
theorem hasFLCL1TilingPeriodic : HasFLCL1TilingPeriodic := by
  intro ψ S hψ hS htile
  obtain ⟨a, ha, hband⟩ := exists_bandRadius_tsum_eq_inv_integral_mul_integral hψ hS htile
  obtain ⟨s, hs_mono, hs_range, hs_fin⟩ := hasFiniteLocalComplexity_iff.mp hS
  obtain ⟨δ₀, _, hδ₀, -, hbd⟩ := exists_uniform_bounds_of_mem_orbitClosureGapSeq hs_mono hs_fin
  have hlo : ∀ n : ℤ, δ₀ ≤ s (n + 1) - s n := by
    intro n
    have := (hbd (gapSeq s) (self_mem_orbitClosureGapSeq s) n).1
    simpa [gapSeq_apply] using this
  let eS : ℤ ≃ S := Equiv.ofBijective (fun n ↦ ⟨s n, hs_range ▸ ⟨n, rfl⟩⟩)
    ⟨fun _ _ h ↦ hs_mono.injective (congrArg Subtype.val h),
     fun ⟨y, hy⟩ ↦ by obtain ⟨n, rfl⟩ := hs_range ▸ hy; exact ⟨n, rfl⟩⟩
  let D : ℂ := ((∫ u : ℝ, ψ u : ℝ) : ℂ)⁻¹
  have hs_band : ∀ f : 𝓢(ℝ, ℂ), Function.support (𝓕 (f : ℝ → ℂ)) ⊆ Set.Ioo (-a) a →
      ∀ x : ℝ, Summable (fun n : ℤ ↦ f (x - s n)) ∧ (∑' n : ℤ, f (x - s n)) = D * ∫ u : ℝ, f u :=
    fun f hf x ↦ by
      obtain ⟨hsumm, hsum⟩ := hband f hf x
      refine ⟨hsumm.comp_injective eS.injective, ?_⟩
      change (∑' n : ℤ, f (x - (eS n).1)) = D * ∫ u : ℝ, f u
      rw [eS.tsum_eq (fun p : S ↦ f (x - p.1)), hsum]
  have hglue (y : ℤ → ℝ) (hy : y ∈ orbitClosureGapSeq s) :
      ∃ H : ℂ → ℂ, DifferentiableOn ℂ H {z : ℂ | |z.re| < a} ∧
        (∀ z : ℂ, |z.re| < a → 0 < z.im → H z = laplaceTilingPlus (cumulEnumOfGapSeq y) D z) ∧
        (∀ z : ℂ, |z.re| < a → z.im < 0 → H z = laplaceTilingMinus (cumulEnumOfGapSeq y) D z) := by
    have hy_step : ∀ n : ℤ, δ₀ ≤ cumulEnumOfGapSeq y (n + 1) - cumulEnumOfGapSeq y n := fun n ↦ by
      rw [cumulEnumOfGapSeq_add_one, add_sub_cancel_left]; exact (hbd y hy n).1
    obtain ⟨C₁, _, hB₁⟩ := norm_laplaceTilingPlus_le (s := cumulEnumOfGapSeq y) hδ₀ hy_step D
    obtain ⟨C₂, _, hB₂⟩ := norm_laplaceTilingMinus_le (s := cumulEnumOfGapSeq y) hδ₀ hy_step D
    refine Complex.exists_differentiableOn_strip_of_tendsto_jump_zero ha
      ((differentiableOn_laplaceTilingPlus hδ₀ hy_step D).mono fun _ h ↦ h.2)
      ((differentiableOn_laplaceTilingMinus hδ₀ hy_step D).mono fun _ h ↦ h.2)
      ⟨max C₁ C₂,
        fun z _ hz1 hz2 ↦ (hB₁ z hz1 hz2).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
          (by positivity)),
        fun z _ hz1 hz2 ↦ (hB₂ z hz1 hz2).trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
          (add_nonneg zero_le_one (inv_nonneg.mpr (neg_pos.mpr hz2).le)))⟩
      fun η hη_smooth hη_supp hη_sub ↦
        tendsto_integral_laplaceTiling_jump D hδ₀ hy_step
          (fun f hf x ↦ orbitClosure_bandLimited_tiling hδ₀ hlo hs_fin hs_band hy
            (fun n ↦ (hbd y hy n).1) hf x)
          hη_smooth hη_supp hη_sub
  refine isPeriodicSet_of_twoSidedDetermination_orbitClosureGapSeq hs_mono hs_range hs_fin ?_ ?_
  · intro x hx y hy hlt
    obtain ⟨H₁, hH₁, hH₁_plus, hH₁_minus⟩ := hglue x hx
    obtain ⟨H₂, hH₂, hH₂_plus, hH₂_minus⟩ := hglue y hy
    have hcm : ∀ n : ℤ, n ≤ 0 → cumulEnumOfGapSeq x n = cumulEnumOfGapSeq y n :=
      cumulEnumOfGapSeq_eq_on_nonpos_iff.mpr hlt
    have hminus_eq : ∀ z : ℂ, z.im < 0 →
        laplaceTilingMinus (cumulEnumOfGapSeq x) D z =
          laplaceTilingMinus (cumulEnumOfGapSeq y) D z := fun z _ ↦ by
      simp only [laplaceTilingMinus_def]
      congr 1; congr 1
      refine tsum_congr fun k ↦ ?_
      rw [hcm (-(k + 1 : ℤ)) (by omega)]
    have hopen : IsOpen {z : ℂ | |z.re| < a ∧ z.im < 0} :=
      (isOpen_lt (continuous_abs.comp Complex.continuous_re) continuous_const).inter
        (isOpen_lt Complex.continuous_im continuous_const)
    have hz₀_mem : (-(1 / 2 : ℝ) * Complex.I) ∈ {z : ℂ | |z.re| < a ∧ z.im < 0} := by
      simp [ha]
    have hstrip_eq : ∀ z : ℂ, |z.re| < a → H₁ z = H₂ z :=
      strip_analytic_identity hH₁ hH₂ ⟨-(1 / 2 : ℝ) * Complex.I, by simp [ha],
        Filter.eventually_of_mem (hopen.mem_nhds hz₀_mem) fun z hz ↦ by
          rw [hH₁_minus z hz.1 hz.2, hH₂_minus z hz.1 hz.2, hminus_eq z hz.2]⟩
    have hx_step : ∀ n : ℤ, δ₀ ≤ cumulEnumOfGapSeq x (n + 1) - cumulEnumOfGapSeq x n := fun n ↦ by
      rw [cumulEnumOfGapSeq_add_one, add_sub_cancel_left]; exact (hbd x hx n).1
    have hy_step : ∀ n : ℤ, δ₀ ≤ cumulEnumOfGapSeq y (n + 1) - cumulEnumOfGapSeq y n := fun n ↦ by
      rw [cumulEnumOfGapSeq_add_one, add_sub_cancel_left]; exact (hbd y hy n).1
    have hnat := eq_on_nat_of_laplaceTilingPlus_eq hδ₀ hx_step hy_step (D := D) fun t ht ↦ by
      have h1 := hH₁_plus (Complex.I * t) (by simp [ha]) (by simp [ht])
      have h2 := hH₂_plus (Complex.I * t) (by simp [ha]) (by simp [ht])
      rw [← h1, ← h2, hstrip_eq (Complex.I * t) (by simp [ha])]
    have hge : ∀ n : ℤ, 0 ≤ n → cumulEnumOfGapSeq x n = cumulEnumOfGapSeq y n := fun n hn ↦ by
      have hkn : ((n.toNat : ℕ) : ℤ) = n := Int.toNat_of_nonneg hn
      rw [← hkn]; exact hnat n.toNat
    have hall : ∀ n : ℤ, cumulEnumOfGapSeq x n = cumulEnumOfGapSeq y n := fun n ↦ by
      rcases le_or_gt 0 n with hn | hn
      · exact hge n hn
      · exact hcm n hn.le
    intro n
    have h1 := hall (n + 1); have h0 := hall n
    rw [cumulEnumOfGapSeq_add_one, cumulEnumOfGapSeq_add_one] at h1
    linarith
  · intro x hx y hy hge
    obtain ⟨H₁, hH₁, hH₁_plus, hH₁_minus⟩ := hglue x hx
    obtain ⟨H₂, hH₂, hH₂_plus, hH₂_minus⟩ := hglue y hy
    have hcp : ∀ n : ℤ, 0 ≤ n → cumulEnumOfGapSeq x n = cumulEnumOfGapSeq y n :=
      cumulEnumOfGapSeq_eq_on_nonneg_iff.mpr hge
    have hplus_eq : ∀ z : ℂ, 0 < z.im →
        laplaceTilingPlus (cumulEnumOfGapSeq x) D z =
          laplaceTilingPlus (cumulEnumOfGapSeq y) D z := fun z _ ↦ by
      simp only [laplaceTilingPlus_def]
      congr 1
      refine tsum_congr fun k ↦ ?_
      rw [hcp k (by omega)]
    have hopen : IsOpen {z : ℂ | |z.re| < a ∧ 0 < z.im} :=
      (isOpen_lt (continuous_abs.comp Complex.continuous_re) continuous_const).inter
        (isOpen_lt continuous_const Complex.continuous_im)
    have hz₀_mem : ((1 / 2 : ℝ) * Complex.I) ∈ {z : ℂ | |z.re| < a ∧ 0 < z.im} := by
      simp [ha]
    have hstrip_eq : ∀ z : ℂ, |z.re| < a → H₁ z = H₂ z :=
      strip_analytic_identity hH₁ hH₂ ⟨(1 / 2 : ℝ) * Complex.I, by simp [ha],
        Filter.eventually_of_mem (hopen.mem_nhds hz₀_mem) fun z hz ↦ by
          rw [hH₁_plus z hz.1 hz.2, hH₂_plus z hz.1 hz.2, hplus_eq z hz.2]⟩
    have hx_step : ∀ n : ℤ, δ₀ ≤ cumulEnumOfGapSeq x (n + 1) - cumulEnumOfGapSeq x n := fun n ↦ by
      rw [cumulEnumOfGapSeq_add_one, add_sub_cancel_left]; exact (hbd x hx n).1
    have hy_step : ∀ n : ℤ, δ₀ ≤ cumulEnumOfGapSeq y (n + 1) - cumulEnumOfGapSeq y n := fun n ↦ by
      rw [cumulEnumOfGapSeq_add_one, add_sub_cancel_left]; exact (hbd y hy n).1
    have hneg := eq_on_negSucc_of_laplaceTilingMinus_eq hδ₀ hx_step hy_step (D := D) fun t ht ↦ by
      have h1 := hH₁_minus (-Complex.I * t) (by simp [ha]) (by simp [ht])
      have h2 := hH₂_minus (-Complex.I * t) (by simp [ha]) (by simp [ht])
      rw [← h1, ← h2, hstrip_eq (-Complex.I * t) (by simp [ha])]
    have hle : ∀ n : ℤ, n ≤ 0 → cumulEnumOfGapSeq x n = cumulEnumOfGapSeq y n := fun n hn ↦ by
      rcases eq_or_lt_of_le hn with rfl | hlt
      · simp
      · have hkn : -(((-n - 1).toNat : ℕ) + 1 : ℤ) = n := by omega
        rw [← hkn]; exact hneg (-n - 1).toNat
    have hall : ∀ n : ℤ, cumulEnumOfGapSeq x n = cumulEnumOfGapSeq y n := fun n ↦ by
      rcases le_or_gt 0 n with hn | hn
      · exact hcp n hn
      · exact hle n hn.le
    intro n
    have h1 := hall (n + 1); have h0 := hall n
    rw [cumulEnumOfGapSeq_add_one, cumulEnumOfGapSeq_add_one] at h1
    linarith

end MeasureTheory
