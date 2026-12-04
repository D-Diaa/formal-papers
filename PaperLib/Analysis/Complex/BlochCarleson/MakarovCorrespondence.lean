module

public import PaperLib.Analysis.Complex.BlochCarleson.BlochMartingale
public import PaperLib.Analysis.Complex.BlochCarleson.DyadicHerglotz

import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Makarov's Characterization of Real Bloch Martingales

Establishes convergence of the generation-`N` dyadic Herglotz stage real-part averages
`Complex.tendsto_re_dyadicHerglotzStage_avg` and Makarov's characterization
`Complex.isBlochMartingale_iff_exists_blochDyadicAvg_re`: a real dyadic martingale
`S : ℕ → ℕ → ℝ` is a Bloch martingale (`Complex.IsBlochMartingale S`) if and only if there exists
`b : Complex.DiskBlochSpace` such that `(Complex.blochDyadicAvg b n k).re = S n k` for all
`n : ℕ` and `k < 2 ^ n`.

## Main declarations

* `Complex.tendsto_re_dyadicHerglotzStage_avg`: convergence of the dyadic averages of the
  real part of `dyadicHerglotzStage S N` to `S N j`.
* `Complex.isBlochMartingale_iff_exists_blochDyadicAvg_re`: Makarov's bijective correspondence
  between real Bloch martingales and real parts of radial dyadic boundary averages of Bloch
  functions.
-/

@[expose] public section

namespace Complex

open Filter MeasureTheory Metric Set Topology
open scoped Real

section MakarovCorrespondence

private lemma continuous_finset_sum_aux {X E : Type*} [TopologicalSpace X] [AddCommMonoid E]
    [TopologicalSpace E] [ContinuousAdd E] (s : Finset ℕ) {g : ℕ → X → E}
    (hg : ∀ i ∈ s, Continuous (g i)) : Continuous fun x ↦ ∑ i ∈ s, g i x := by
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hg a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

private lemma tendsto_finset_sum_aux {α E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] {l : Filter α} (s : Finset ℕ) {g : ℕ → α → E} {f : ℕ → E}
    (hg : ∀ i ∈ s, Tendsto (g i) l (𝓝 (f i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, g i x) l (𝓝 (∑ i ∈ s, f i)) := by
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hg a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

private lemma abs_re_dyadicHerglotzStage_le (S : ℕ → ℕ → ℝ) (N : ℕ) {r : ℝ} (hr0 : 0 < r)
    (hr1 : r < 1) (φ : ℝ) :
    |(dyadicHerglotzStage S N ((r : ℂ) * unitCircleTurn φ)).re| ≤
      ∑ i ∈ Finset.range (2 ^ N), |S N i| := by
  have hp_cont := continuous_poissonTurn hr0.le hr1
  have hp_nn := poissonTurn_nonneg hr0.le hr1
  have hp_per := poissonTurn_periodic r
  have hcs : Continuous fun θ : ℝ ↦ poissonTurn r (θ - φ) :=
    hp_cont.comp (continuous_id.sub continuous_const)
  rw [dyadicHerglotzStage_def, Complex.re_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
  rw [Finset.mem_range] at hi
  rw [Complex.re_ofReal_mul, abs_mul]
  have hcont_h := continuous_herglotzTurn (r_mul_unitCircleTurn_mem_ball hr0.le hr1 φ)
  have hre_i := (Complex.reCLM.intervalIntegral_comp_comm
    (hcont_h.intervalIntegrable (μ := volume)
      ((i : ℝ) / (2 : ℝ) ^ N) (((i + 1 : ℕ) : ℝ) / (2 : ℝ) ^ N))).symm
  simp only [Complex.reCLM_apply] at hre_i
  rw [hre_i, intervalIntegral.integral_congr fun θ _ ↦ re_herglotzTurn_eq_poissonTurn r φ θ]
  set ui : ℝ := (i : ℝ) / (2 : ℝ) ^ N
  set vi : ℝ := ((i + 1 : ℕ) : ℝ) / (2 : ℝ) ^ N
  have huivi : ui ≤ vi := by dsimp [ui, vi]; gcongr; omega
  have hnn : 0 ≤ ∫ θ in ui..vi, poissonTurn r (θ - φ) :=
    intervalIntegral.integral_nonneg huivi fun θ _ ↦ hp_nn _
  have hub : ∫ θ in ui..vi, poissonTurn r (θ - φ) ≤ 1 := by
    have h0 : 0 ≤ ui := by positivity
    have hv1 : vi ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hi)
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hcs.intervalIntegrable (μ := volume) 0 ui) (hcs.intervalIntegrable (μ := volume) ui vi)
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hcs.intervalIntegrable (μ := volume) 0 vi) (hcs.intervalIntegrable (μ := volume) vi 1)
    have hn1 : 0 ≤ ∫ θ in (0 : ℝ)..ui, poissonTurn r (θ - φ) :=
      intervalIntegral.integral_nonneg h0 fun θ _ ↦ hp_nn _
    have hn2 : 0 ≤ ∫ θ in vi..1, poissonTurn r (θ - φ) :=
      intervalIntegral.integral_nonneg hv1 fun θ _ ↦ hp_nn _
    have hfull : ∫ θ in (0 : ℝ)..1, poissonTurn r (θ - φ) = 1 := by
      rw [intervalIntegral.integral_comp_sub_right (poissonTurn r) φ, zero_sub,
        show 1 - φ = -φ + 1 by ring, hp_per.intervalIntegral_add_eq (-φ) 0, zero_add,
        integral_poissonTurn_eq_one hr0 hr1]
    linarith
  rw [abs_of_nonneg hnn]
  exact mul_le_of_le_one_right (abs_nonneg _) hub

/-- Convergence of the generation-`N` dyadic Herglotz stage real-part average over the `j`-th
dyadic interval to `S N j` as `r → 1⁻`. -/
lemma tendsto_re_dyadicHerglotzStage_avg (S : ℕ → ℕ → ℝ) (N : ℕ) {j : ℕ}
    (hj : j < 2 ^ N) :
    Tendsto (fun r : ℝ ↦ (2 : ℝ) ^ N *
      ∫ φ in ((j : ℝ) / (2 : ℝ) ^ N)..(((j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ N),
        (dyadicHerglotzStage S N ((r : ℂ) * unitCircleTurn φ)).re)
      (𝓝[<] (1 : ℝ)) (𝓝 (S N j)) := by
  set u : ℝ := (j : ℝ) / (2 : ℝ) ^ N
  set v : ℝ := ((j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ N
  have huv_len : v - u = (2 : ℝ)⁻¹ ^ N := by dsimp [u, v]; push_cast; rw [inv_pow]; ring
  have huv : u < v := by linarith [show (0 : ℝ) < (2 : ℝ)⁻¹ ^ N by positivity]
  have hpt_tendsto : ∀ φ ∈ Ioo u v,
      Tendsto (fun r : ℝ ↦ (dyadicHerglotzStage S N ((r : ℂ) * unitCircleTurn φ)).re)
        (𝓝[<] (1 : ℝ)) (𝓝 (S N j)) := by
    intro φ ⟨hφu, hφv⟩
    have hterm_tendsto : ∀ i ∈ Finset.range (2 ^ N),
        Tendsto (fun r : ℝ ↦ (S N i) *
          ∫ θ in ((i : ℝ) / (2 : ℝ) ^ N)..(((i + 1 : ℕ) : ℝ) / (2 : ℝ) ^ N),
            poissonTurn r (θ - φ))
          (𝓝[<] (1 : ℝ)) (𝓝 (if i = j then S N j else 0)) := by
      intro i hi
      have ht := (tendsto_poissonTurn_dyadic_term hj (Finset.mem_range.mp hi) hφu hφv).const_mul
        (S N i)
      by_cases hij : i = j
      · subst hij; simpa using ht
      · simpa [hij] using ht
    have hsum := tendsto_finset_sum_aux (Finset.range (2 ^ N)) hterm_tendsto
    have hite : (∑ i ∈ Finset.range (2 ^ N), if i = j then S N j else 0) = S N j := by simp [hj]
    rw [hite] at hsum
    refine hsum.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r ⟨hr0, hr1⟩
    rw [dyadicHerglotzStage_def, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Complex.re_ofReal_mul]
    congr 1
    have hcont_h := continuous_herglotzTurn (r_mul_unitCircleTurn_mem_ball hr0.le hr1 φ)
    have hre_i := (Complex.reCLM.intervalIntegral_comp_comm
      (hcont_h.intervalIntegrable (μ := volume)
        ((i : ℝ) / (2 : ℝ) ^ N) (((i + 1 : ℕ) : ℝ) / (2 : ℝ) ^ N))).symm
    simp only [Complex.reCLM_apply] at hre_i
    rw [hre_i]
    exact intervalIntegral.integral_congr fun θ _ ↦
      (re_herglotzTurn_eq_poissonTurn r φ θ).symm
  set M : ℝ := ∑ i ∈ Finset.range (2 ^ N), |S N i|
  have hdom : Tendsto (fun r : ℝ ↦ ∫ φ in u..v,
      (dyadicHerglotzStage S N ((r : ℂ) * unitCircleTurn φ)).re)
      (𝓝[<] (1 : ℝ)) (𝓝 (∫ _φ in u..v, S N j)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ ↦ M) ?_ ?_ intervalIntegrable_const ?_
    · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r ⟨hr0, hr1⟩
      exact (Complex.continuous_re.comp
        ((differentiableOn_dyadicHerglotzStage S N).continuousOn.comp_continuous
          (by fun_prop) fun φ ↦ r_mul_unitCircleTurn_mem_ball hr0.le hr1 φ)).aestronglyMeasurable
    · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r ⟨hr0, hr1⟩
      exact ae_of_all _ fun φ _ ↦ by
        simpa [Real.norm_eq_abs] using abs_re_dyadicHerglotzStage_le S N hr0 hr1 φ
    · have hae : ∀ᵐ φ ∂volume, φ ∈ uIoc u v → φ ∈ Ioo u v := by
        rw [uIoc_of_le huv.le, eventually_iff_exists_mem]
        exact ⟨{v}ᶜ, mem_ae_iff.mpr (by simp), fun φ hφ ⟨h1, h2⟩ ↦ ⟨h1, lt_of_le_of_ne h2 hφ⟩⟩
      filter_upwards [hae] with φ hφ hmem
      exact hpt_tendsto φ (hφ hmem)
  rw [intervalIntegral.integral_const, huv_len, smul_eq_mul] at hdom
  have hmul := hdom.const_mul ((2 : ℝ) ^ N)
  have h2N : (2 : ℝ) ^ N * ((2 : ℝ)⁻¹ ^ N * S N j) = S N j := by
    rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow, one_mul]
  rwa [h2N] at hmul

private noncomputable def dyadicHerglotzLimit (S : ℕ → ℕ → ℝ) (z : ℂ) : ℂ :=
  dyadicHerglotzStage S 0 z + ∑' n : ℕ, dyadicHerglotzDiff S n z

private lemma summable_norm_dyadicHerglotzDiff_ball {S : ℕ → ℕ → ℝ} (hM : IsDyadicMartingale S)
    {C : ℝ} (hC : 0 ≤ C) (hadj : ∀ n : ℕ, ∀ k < 2 ^ n, |S n ((k + 1) % 2 ^ n) - S n k| ≤ C)
    {R : ℝ} (hR : R < 1) :
    Summable (fun n : ℕ ↦ Real.pi * C * (2 : ℝ)⁻¹ ^ n / (1 - R) ^ 2) ∧
    ∀ (n : ℕ) (w : ℂ), w ∈ ball (0 : ℂ) R →
      ‖dyadicHerglotzDiff S n w‖ ≤ Real.pi * C * (2 : ℝ)⁻¹ ^ n / (1 - R) ^ 2 := by
  refine ⟨?_, fun n w hw ↦ ?_⟩
  · have hgeom : Summable fun n : ℕ ↦ ((2 : ℝ)⁻¹) ^ n :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    simpa [mul_div_assoc] using hgeom.mul_left (Real.pi * C) |>.div_const ((1 - R) ^ 2)
  · have hw1 : w ∈ ball (0 : ℂ) 1 := ball_subset_ball hR.le hw
    have hwR : ‖w‖ < R := mem_ball_zero_iff.mp hw
    exact (norm_dyadicHerglotzDiff_le hM hC hadj n hw1).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_left₀ (by linarith [norm_nonneg w]) (by linarith) 2))

private lemma differentiableOn_dyadicHerglotzLimit {S : ℕ → ℕ → ℝ} (hM : IsDyadicMartingale S)
    {C : ℝ} (hC : 0 ≤ C) (hadj : ∀ n : ℕ, ∀ k < 2 ^ n, |S n ((k + 1) % 2 ^ n) - S n k| ≤ C) :
    DifferentiableOn ℂ (dyadicHerglotzLimit S) (ball (0 : ℂ) 1) := by
  have hdiff_d : ∀ n : ℕ, DifferentiableOn ℂ (dyadicHerglotzDiff S n) (ball (0 : ℂ) 1) :=
    fun n ↦ (differentiableOn_dyadicHerglotzStage S (n + 1)).sub
      (differentiableOn_dyadicHerglotzStage S n)
  refine (differentiableOn_dyadicHerglotzStage S 0).add fun z hz ↦ ?_
  set R : ℝ := (1 + ‖z‖) / 2
  have hR : R < 1 := by dsimp [R]; linarith [mem_ball_zero_iff.mp hz]
  have hzR : z ∈ ball (0 : ℂ) R := by
    rw [mem_ball_zero_iff]; dsimp [R]; linarith [mem_ball_zero_iff.mp hz]
  obtain ⟨hsumR, hbdR⟩ := summable_norm_dyadicHerglotzDiff_ball hM hC hadj hR
  have hts := Complex.differentiableOn_tsum_of_summable_norm hsumR
    (fun n ↦ (hdiff_d n).mono (ball_subset_ball hR.le)) isOpen_ball hbdR
  exact (hts.differentiableAt (isOpen_ball.mem_nhds hzR)).differentiableWithinAt

private lemma satisfiesBlochBound_dyadicHerglotzLimit {S : ℕ → ℕ → ℝ} (hM : IsDyadicMartingale S)
    {C : ℝ} (hC : 0 ≤ C) (hadj : ∀ n : ℕ, ∀ k < 2 ^ n, |S n ((k + 1) % 2 ^ n) - S n k| ≤ C) :
    SatisfiesBlochBound (dyadicHerglotzLimit S) := by
  have hdiff_d : ∀ n : ℕ, DifferentiableOn ℂ (dyadicHerglotzDiff S n) (ball (0 : ℂ) 1) :=
    fun n ↦ (differentiableOn_dyadicHerglotzStage S (n + 1)).sub
      (differentiableOn_dyadicHerglotzStage S n)
  refine ⟨14000 * C, fun z hz ↦ ?_⟩
  set R : ℝ := (1 + ‖z‖) / 2
  have hR : R < 1 := by dsimp [R]; linarith [mem_ball_zero_iff.mp hz]
  have hzR : z ∈ ball (0 : ℂ) R := by
    rw [mem_ball_zero_iff]; dsimp [R]; linarith [mem_ball_zero_iff.mp hz]
  obtain ⟨hsumR, hbdR⟩ := summable_norm_dyadicHerglotzDiff_ball hM hC hadj hR
  have hhasSum_d : HasSum (fun n : ℕ ↦ deriv (dyadicHerglotzDiff S n) z)
      (deriv (fun w : ℂ ↦ ∑' n : ℕ, dyadicHerglotzDiff S n w) z) :=
    Complex.hasSum_deriv_of_summable_norm hsumR
      (fun n ↦ (hdiff_d n).mono (ball_subset_ball hR.le)) isOpen_ball hbdR hzR
  have hex_m : ∃ m : ℕ, (2 : ℝ)⁻¹ ^ (m + 1) ≤ 1 - ‖z‖ ∧ 1 - ‖z‖ ≤ (2 : ℝ)⁻¹ ^ m := by
    have hpos : 0 < 1 - ‖z‖ := sub_pos.mpr (mem_ball_zero_iff.mp hz)
    have hle1 : 1 - ‖z‖ ≤ 1 := by linarith [norm_nonneg z]
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hpos (by norm_num : (2 : ℝ)⁻¹ < 1)
    let P : ℕ → Prop := fun j ↦ (2 : ℝ)⁻¹ ^ (j + 1) ≤ 1 - ‖z‖
    have hexP : ∃ j, P j := by
      rcases eq_or_ne N 0 with rfl | hN0
      · exact ⟨0, by dsimp [P]; linarith [pow_zero (2 : ℝ)⁻¹]⟩
      · refine ⟨N - 1, ?_⟩
        dsimp [P]; rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hN0)]; exact hN.le
    classical
    set m := Nat.find hexP
    refine ⟨m, Nat.find_spec hexP, ?_⟩
    rcases eq_or_ne m 0 with hm0 | hm0
    · rw [hm0, pow_zero]; exact hle1
    · have hnot := Nat.find_min hexP (Nat.sub_lt (Nat.pos_of_ne_zero hm0) zero_lt_one)
      dsimp [P] at hnot; push Not at hnot
      rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hm0)] at hnot
      exact hnot.le
  obtain ⟨m, hm_lo, hm_hi⟩ := hex_m
  have hF_deriv : deriv (dyadicHerglotzLimit S) z = deriv (dyadicHerglotzStage S m) z +
      ∑' j : ℕ, deriv (dyadicHerglotzDiff S (m + j)) z := by
    have hd0 := ((differentiableOn_dyadicHerglotzStage S 0).differentiableAt
      (isOpen_ball.mem_nhds hz)).hasDerivAt
    have hd_tsum : HasDerivAt (fun w : ℂ ↦ ∑' n : ℕ, dyadicHerglotzDiff S n w)
        (deriv (fun w : ℂ ↦ ∑' n : ℕ, dyadicHerglotzDiff S n w) z) z := by
      have hts := Complex.differentiableOn_tsum_of_summable_norm hsumR
        (fun n ↦ (hdiff_d n).mono (ball_subset_ball hR.le)) isOpen_ball hbdR
      exact (hts.differentiableAt (isOpen_ball.mem_nhds hzR)).hasDerivAt
    have hF_eq : deriv (dyadicHerglotzLimit S) z = deriv (dyadicHerglotzStage S 0) z +
        ∑' n : ℕ, deriv (dyadicHerglotzDiff S n) z := by
      rw [show dyadicHerglotzLimit S =
          dyadicHerglotzStage S 0 + fun w ↦ ∑' n : ℕ, dyadicHerglotzDiff S n w from rfl,
        (hd0.add hd_tsum).deriv, hhasSum_d.tsum_eq]
    have hsplit_tsum := (hhasSum_d.summable.sum_add_tsum_nat_add m).symm
    have htel : ∀ K : ℕ, deriv (dyadicHerglotzStage S 0) z +
        ∑ n ∈ Finset.range K, deriv (dyadicHerglotzDiff S n) z =
        deriv (dyadicHerglotzStage S K) z := by
      intro K; induction K with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, ← add_assoc, ih]
        have hdk1 := hasDerivAt_dyadicHerglotzStage S (k + 1) hz
        have hdk0 := hasDerivAt_dyadicHerglotzStage S k hz
        have hdd : deriv (dyadicHerglotzDiff S k) z =
            deriv (dyadicHerglotzStage S (k + 1)) z - deriv (dyadicHerglotzStage S k) z := by
          rw [dyadicHerglotzDiff_def, (hdk1.sub hdk0).deriv, hdk1.deriv, hdk0.deriv]
        rw [hdd]; ring
    rw [hF_eq, hsplit_tsum, ← add_assoc, htel m]
    exact congrArg _ (tsum_congr fun j ↦ by rw [add_comm])
  have hhead := norm_deriv_dyadicHerglotzStage_le hM hC hadj m hz hm_lo
  have htail : ‖∑' j : ℕ, deriv (dyadicHerglotzDiff S (m + j)) z‖ ≤
      128 * Real.pi * C / (1 - ‖z‖) := by
    have hsum_maj : Summable fun j : ℕ ↦
        32 * Real.pi * C * (2 : ℝ)⁻¹ ^ (m + j) / (1 - ‖z‖) ^ 2 := by
      have hg : Summable fun j : ℕ ↦ ((2 : ℝ)⁻¹) ^ j :=
        summable_geometric_of_lt_one (by norm_num) (by norm_num)
      simpa [pow_add, mul_assoc, mul_div_assoc] using
        (hg.mul_left (32 * Real.pi * C * (2 : ℝ)⁻¹ ^ m)).div_const ((1 - ‖z‖) ^ 2)
    have hsum_norm : Summable fun j : ℕ ↦ ‖deriv (dyadicHerglotzDiff S (m + j)) z‖ :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        (fun j ↦ norm_deriv_dyadicHerglotzDiff_le hM hC hadj (m + j) hz) hsum_maj
    have hts_le := (norm_tsum_le_tsum_norm hsum_norm).trans
      (hsum_norm.tsum_le_tsum (fun j ↦ norm_deriv_dyadicHerglotzDiff_le hM hC hadj (m + j) hz)
        hsum_maj)
    have hts_eq : (∑' j : ℕ, 32 * Real.pi * C * (2 : ℝ)⁻¹ ^ (m + j) / (1 - ‖z‖) ^ 2) =
        64 * Real.pi * C * (2 : ℝ)⁻¹ ^ m / (1 - ‖z‖) ^ 2 := by
      have hpull : (fun j : ℕ ↦ 32 * Real.pi * C * (2 : ℝ)⁻¹ ^ (m + j) / (1 - ‖z‖) ^ 2) =
          fun j : ℕ ↦ (32 * Real.pi * C * (2 : ℝ)⁻¹ ^ m / (1 - ‖z‖) ^ 2) * ((2 : ℝ)⁻¹) ^ j := by
        funext j; rw [pow_add]; ring
      rw [hpull, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      norm_num; ring
    refine hts_le.trans (hts_eq.trans_le ?_)
    have hpos : 0 < 1 - ‖z‖ := sub_pos.mpr (mem_ball_zero_iff.mp hz)
    have hm_pow : (2 : ℝ)⁻¹ ^ m ≤ 2 * (1 - ‖z‖) := by
      have : (2 : ℝ)⁻¹ ^ m = 2 * (2 : ℝ)⁻¹ ^ (m + 1) := by rw [pow_succ]; ring
      linarith
    rw [div_le_div_iff₀ (pow_pos hpos 2) hpos]
    have hmul := mul_le_mul_of_nonneg_left hm_pow
      (by positivity : 0 ≤ 64 * Real.pi * C * (1 - ‖z‖))
    nlinarith
  rw [hF_deriv]
  have htri := norm_add_le (deriv (dyadicHerglotzStage S m) z)
    (∑' j : ℕ, deriv (dyadicHerglotzDiff S (m + j)) z)
  have h1z_pos : 0 < 1 - ‖z‖ := sub_pos.mpr (mem_ball_zero_iff.mp hz)
  have h1z_le2 : 1 + ‖z‖ ≤ 2 := by linarith [mem_ball_zero_iff.mp hz]
  have hsq_split : 1 - ‖z‖ ^ 2 ≤ 2 * (1 - ‖z‖) := by nlinarith
  have h2m_mul : (1 - ‖z‖) * (2 : ℝ) ^ m ≤ 1 := by
    have hinv : (2 : ℝ)⁻¹ ^ m * (2 : ℝ) ^ m = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ two_ne_zero, one_pow]
    calc (1 - ‖z‖) * (2 : ℝ) ^ m ≤ (2 : ℝ)⁻¹ ^ m * (2 : ℝ) ^ m :=
          mul_le_mul_of_nonneg_right hm_hi (by positivity)
      _ = 1 := hinv
  have htail_mul : (1 - ‖z‖) * (128 * Real.pi * C / (1 - ‖z‖)) = 128 * Real.pi * C := by
    field_simp [h1z_pos.ne']
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  calc (1 - ‖z‖ ^ 2) * ‖deriv (dyadicHerglotzStage S m) z +
          ∑' j : ℕ, deriv (dyadicHerglotzDiff S (m + j)) z‖
      ≤ 2 * (1 - ‖z‖) * (6400 * C * (2 : ℝ) ^ m + 128 * Real.pi * C / (1 - ‖z‖)) := by
        have hsum_le : ‖deriv (dyadicHerglotzStage S m) z +
            ∑' j : ℕ, deriv (dyadicHerglotzDiff S (m + j)) z‖ ≤
            6400 * C * (2 : ℝ) ^ m + 128 * Real.pi * C / (1 - ‖z‖) := by linarith
        exact mul_le_mul hsq_split hsum_le (norm_nonneg _) (by positivity)
    _ = 12800 * C * ((1 - ‖z‖) * (2 : ℝ) ^ m) +
          2 * ((1 - ‖z‖) * (128 * Real.pi * C / (1 - ‖z‖))) := by ring
    _ ≤ 12800 * C * 1 + 2 * (128 * Real.pi * C) := by
        rw [htail_mul]
        nlinarith [mul_le_mul_of_nonneg_left h2m_mul (by positivity : 0 ≤ 12800 * C)]
    _ ≤ 14000 * C := by nlinarith

private lemma tendsto_re_dyadicHerglotzStage_subinterval {S : ℕ → ℕ → ℝ}
    (hM : IsDyadicMartingale S) {m k N : ℕ} (hk : k < 2 ^ m) (hNm : m ≤ N) :
    Tendsto (fun r : ℝ ↦ (2 : ℝ) ^ m *
        ∫ φ in ((k : ℝ) / (2 : ℝ) ^ m)..(((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m),
          (dyadicHerglotzStage S N ((r : ℂ) * unitCircleTurn φ)).re)
      (𝓝[<] (1 : ℝ)) (𝓝 (S m k)) := by
  set q := N - m
  have hN_eq : N = m + q := by omega
  rw [hM.eq_average_descendants m q hk]
  simp only [smul_eq_mul]
  have hdesc : ∀ j ∈ Finset.range (2 ^ q),
      Tendsto (fun r : ℝ ↦ (2 : ℝ) ^ N *
        ∫ φ in (((2 ^ q * k + j : ℕ) : ℝ) / (2 : ℝ) ^ N)..
          (((2 ^ q * k + j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ N),
          (dyadicHerglotzStage S N ((r : ℂ) * unitCircleTurn φ)).re)
        (𝓝[<] (1 : ℝ)) (𝓝 (S (m + q) (2 ^ q * k + j))) := by
    intro j hj; rw [Finset.mem_range] at hj
    have hjN : 2 ^ q * k + j < 2 ^ N := by rw [hN_eq, pow_add]; nlinarith
    simpa [hN_eq] using tendsto_re_dyadicHerglotzStage_avg S N hjN
  have hsum_lim := (tendsto_finset_sum_aux (Finset.range (2 ^ q)) hdesc).const_mul ((2 : ℝ)⁻¹ ^ q)
  refine hsum_lim.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r ⟨hr0, hr1⟩
  have hcont_st : Continuous fun φ : ℝ ↦
      (dyadicHerglotzStage S N ((r : ℂ) * unitCircleTurn φ)).re :=
    Complex.continuous_re.comp
      ((differentiableOn_dyadicHerglotzStage S N).continuousOn.comp_continuous
        (by fun_prop) fun φ ↦ r_mul_unitCircleTurn_mem_ball hr0.le hr1 φ)
  have hpart : ∀ L : ℕ, ∑ j ∈ Finset.range L,
      (∫ φ in (((2 ^ q * k + j : ℕ) : ℝ) / (2 : ℝ) ^ N)..
        (((2 ^ q * k + j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ N),
        (dyadicHerglotzStage S N ((r : ℂ) * unitCircleTurn φ)).re) =
      ∫ φ in (((2 ^ q * k : ℕ) : ℝ) / (2 : ℝ) ^ N)..
        (((2 ^ q * k + L : ℕ) : ℝ) / (2 : ℝ) ^ N),
        (dyadicHerglotzStage S N ((r : ℂ) * unitCircleTurn φ)).re := by
    intro L; induction L with
    | zero => simp
    | succ L ih =>
      rw [Finset.sum_range_succ, ih, show 2 ^ q * k + (L + 1) = 2 ^ q * k + L + 1 by omega,
        intervalIntegral.integral_add_adjacent_intervals
          (hcont_st.intervalIntegrable (μ := volume) _ _)
          (hcont_st.intervalIntegrable (μ := volume) _ _)]
  rw [← Finset.mul_sum, hpart (2 ^ q)]
  have ha_eq : (((2 ^ q * k : ℕ) : ℝ) / (2 : ℝ) ^ N) = (k : ℝ) / (2 : ℝ) ^ m := by
    rw [hN_eq, pow_add]; push_cast; field_simp
  have hb_eq : (((2 ^ q * k + 2 ^ q : ℕ) : ℝ) / (2 : ℝ) ^ N) =
      (((k + 1 : ℕ) : ℝ)) / (2 : ℝ) ^ m := by
    rw [hN_eq, pow_add]; push_cast; field_simp
  have hpow_c : (2 : ℝ)⁻¹ ^ q * (2 : ℝ) ^ N = (2 : ℝ) ^ m := by
    rw [hN_eq, pow_add, mul_comm ((2 : ℝ) ^ m), ← mul_assoc, ← mul_pow,
      inv_mul_cancel₀ two_ne_zero, one_pow, one_mul]
  rw [ha_eq, hb_eq, ← mul_assoc, hpow_c]

private lemma re_dyadicHerglotzLimit_eq_stage_add_tsum {S : ℕ → ℕ → ℝ} (hM : IsDyadicMartingale S)
    {C : ℝ} (hC : 0 ≤ C) (hadj : ∀ n : ℕ, ∀ k < 2 ^ n, |S n ((k + 1) % 2 ^ n) - S n k| ≤ C)
    {b : DiskBlochSpace}
    (hb : b = DiskBlochSpace.mkOfDifferentiableOn (dyadicHerglotzLimit S)
      (differentiableOn_dyadicHerglotzLimit hM hC hadj)
      (satisfiesBlochBound_dyadicHerglotzLimit hM hC hadj))
    (N : ℕ) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (φ : ℝ) :
    (b ((r : ℂ) * unitCircleTurn φ)).re =
      (dyadicHerglotzStage S N ((r : ℂ) * unitCircleTurn φ)).re +
        ∑' j : ℕ, (dyadicHerglotzDiff S (N + j) ((r : ℂ) * unitCircleTurn φ)).re := by
  obtain ⟨hsum_r, hbd_r⟩ := summable_norm_dyadicHerglotzDiff_ball hM hC hadj
    (R := (1 + r) / 2) (by linarith)
  have hr_in_R : (r : ℂ) * unitCircleTurn φ ∈ ball (0 : ℂ) ((1 + r) / 2) := by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hr0.le, norm_unitCircleTurn, mul_one]
    linarith
  have hmem1 := r_mul_unitCircleTurn_mem_ball hr0.le hr1 φ
  have hb_val : b ((r : ℂ) * unitCircleTurn φ) =
      dyadicHerglotzLimit S ((r : ℂ) * unitCircleTurn φ) := by
    rw [hb]; exact DiskBlochSpace.mkOfDifferentiableOn_of_mem _ _ _ hmem1
  have hsum_z : Summable fun n : ℕ ↦ dyadicHerglotzDiff S n ((r : ℂ) * unitCircleTurn φ) :=
    Summable.of_norm_bounded hsum_r fun n ↦ hbd_r n _ hr_in_R
  have hsplit := (hsum_z.sum_add_tsum_nat_add N).symm
  have htel : ∀ K : ℕ, dyadicHerglotzStage S 0 ((r : ℂ) * unitCircleTurn φ) +
      ∑ n ∈ Finset.range K, dyadicHerglotzDiff S n ((r : ℂ) * unitCircleTurn φ) =
      dyadicHerglotzStage S K ((r : ℂ) * unitCircleTurn φ) := by
    intro K; induction K with
    | zero => simp
    | succ L ih =>
      rw [Finset.sum_range_succ, ← add_assoc, ih, dyadicHerglotzDiff_apply]; ring
  have hF_eq : b ((r : ℂ) * unitCircleTurn φ) =
      dyadicHerglotzStage S N ((r : ℂ) * unitCircleTurn φ) +
        ∑' j : ℕ, dyadicHerglotzDiff S (N + j) ((r : ℂ) * unitCircleTurn φ) := by
    rw [hb_val, dyadicHerglotzLimit, hsplit, ← add_assoc, htel N]
    exact congrArg _ (tsum_congr fun j ↦ by rw [add_comm])
  have hsum_re : Summable fun j : ℕ ↦
      dyadicHerglotzDiff S (N + j) ((r : ℂ) * unitCircleTurn φ) := by
    simpa [add_comm] using (_root_.summable_nat_add_iff N).mpr hsum_z
  have hre_tsum : (∑' j : ℕ, dyadicHerglotzDiff S (N + j) ((r : ℂ) * unitCircleTurn φ)).re =
      ∑' j : ℕ, (dyadicHerglotzDiff S (N + j) ((r : ℂ) * unitCircleTurn φ)).re := by
    simpa only [Complex.reCLM_apply] using (hsum_re.hasSum.mapL Complex.reCLM).tsum_eq.symm
  rw [hF_eq, Complex.add_re, hre_tsum]

private lemma integral_tsum_re_dyadicHerglotzDiff_eq {S : ℕ → ℕ → ℝ} (hM : IsDyadicMartingale S)
    {C : ℝ} (hC : 0 ≤ C) (hadj : ∀ n : ℕ, ∀ k < 2 ^ n, |S n ((k + 1) % 2 ^ n) - S n k| ≤ C)
    (a b_end : ℝ) (N : ℕ) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (htail_term_le : ∀ j : ℕ,
      |∫ φ in a..b_end, (dyadicHerglotzDiff S (N + j) ((r : ℂ) * unitCircleTurn φ)).re| ≤
        C * (2 : ℝ)⁻¹ ^ (N + 1) * ((2 : ℝ)⁻¹) ^ j) :
    (∫ φ in a..b_end,
        ∑' j : ℕ, (dyadicHerglotzDiff S (N + j) ((r : ℂ) * unitCircleTurn φ)).re) =
      ∑' j : ℕ, ∫ φ in a..b_end,
        (dyadicHerglotzDiff S (N + j) ((r : ℂ) * unitCircleTurn φ)).re := by
  have hdiff_d : ∀ n : ℕ, DifferentiableOn ℂ (dyadicHerglotzDiff S n) (ball (0 : ℂ) 1) :=
    fun n ↦ (differentiableOn_dyadicHerglotzStage S (n + 1)).sub
      (differentiableOn_dyadicHerglotzStage S n)
  obtain ⟨hsum_r, hbd_r⟩ := summable_norm_dyadicHerglotzDiff_ball hM hC hadj
    (R := (1 + r) / 2) (by linarith)
  have hr_in_R : ∀ φ : ℝ, (r : ℂ) * unitCircleTurn φ ∈ ball (0 : ℂ) ((1 + r) / 2) := fun φ ↦ by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hr0.le, norm_unitCircleTurn, mul_one]
    linarith
  have hsum_shift : Summable fun j : ℕ ↦
      Real.pi * C * (2 : ℝ)⁻¹ ^ (N + j) / (1 - (1 + r) / 2) ^ 2 := by
    simpa [add_comm] using (_root_.summable_nat_add_iff N).mpr hsum_r
  have hunif : TendstoUniformly
      (fun K φ ↦ ∑ j ∈ Finset.range K,
        (dyadicHerglotzDiff S (N + j) ((r : ℂ) * unitCircleTurn φ)).re)
      (fun φ ↦ ∑' j : ℕ, (dyadicHerglotzDiff S (N + j) ((r : ℂ) * unitCircleTurn φ)).re)
      atTop :=
    tendstoUniformly_tsum_nat hsum_shift fun j φ ↦ by
      rw [Real.norm_eq_abs]
      exact (Complex.abs_re_le_norm _).trans (hbd_r (N + j) _ (hr_in_R φ))
  have hcont_term : ∀ j : ℕ, Continuous fun φ : ℝ ↦
      (dyadicHerglotzDiff S (N + j) ((r : ℂ) * unitCircleTurn φ)).re := fun j ↦
    Complex.continuous_re.comp ((hdiff_d (N + j)).continuousOn.comp_continuous
      (by fun_prop) fun φ ↦ r_mul_unitCircleTurn_mem_ball hr0.le hr1 φ)
  have hint_lim := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun _ ↦ ∑' j : ℕ, Real.pi * C * (2 : ℝ)⁻¹ ^ (N + j) / (1 - (1 + r) / 2) ^ 2)
    (Eventually.of_forall fun K ↦
      (continuous_finset_sum_aux _ fun j _ ↦ hcont_term j).aestronglyMeasurable)
    (Eventually.of_forall fun K ↦ ae_of_all _ fun φ _ ↦ by
      rw [Real.norm_eq_abs]
      refine (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum fun j _ ↦
          (Complex.abs_re_le_norm _).trans (hbd_r (N + j) _ (hr_in_R φ))).trans
          (hsum_shift.sum_le_tsum _ fun _ _ ↦ by positivity)))
    (intervalIntegrable_const (μ := volume))
    (ae_of_all _ fun φ _ ↦ hunif.tendsto_at φ) (a := a) (b := b_end)
  have hsum_ivl : ∀ K : ℕ, (∫ φ in a..b_end,
        ∑ j ∈ Finset.range K, (dyadicHerglotzDiff S (N + j) ((r : ℂ) * unitCircleTurn φ)).re) =
      ∑ j ∈ Finset.range K,
        ∫ φ in a..b_end, (dyadicHerglotzDiff S (N + j) ((r : ℂ) * unitCircleTurn φ)).re := by
    intro K; induction K with
    | zero => simp
    | succ K ih =>
      simp_rw [Finset.sum_range_succ]
      rw [intervalIntegral.integral_add
        ((continuous_finset_sum_aux _ fun j _ ↦ hcont_term j).intervalIntegrable
          (μ := volume) a b_end)
        ((hcont_term K).intervalIntegrable (μ := volume) a b_end), ih]
  simp_rw [hsum_ivl] at hint_lim
  have hsum_int : Summable fun j : ℕ ↦
      ∫ φ in a..b_end, (dyadicHerglotzDiff S (N + j) ((r : ℂ) * unitCircleTurn φ)).re := by
    have hg : Summable fun j : ℕ ↦ C * (2 : ℝ)⁻¹ ^ (N + 1) * ((2 : ℝ)⁻¹) ^ j :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    exact Summable.of_norm_bounded hg fun j ↦ by
      rw [Real.norm_eq_abs]; exact htail_term_le j
  exact tendsto_nhds_unique hint_lim hsum_int.hasSum.tendsto_sum_nat

private lemma re_blochDyadicAvg_dyadicHerglotzLimit_eq {S : ℕ → ℕ → ℝ}
    (hM : IsDyadicMartingale S) {C : ℝ} (hC : 0 ≤ C)
    (hadj : ∀ n : ℕ, ∀ k < 2 ^ n, |S n ((k + 1) % 2 ^ n) - S n k| ≤ C)
    {b : DiskBlochSpace}
    (hb : b = DiskBlochSpace.mkOfDifferentiableOn (dyadicHerglotzLimit S)
      (differentiableOn_dyadicHerglotzLimit hM hC hadj)
      (satisfiesBlochBound_dyadicHerglotzLimit hM hC hadj))
    {m k : ℕ} (hk : k < 2 ^ m) : (blochDyadicAvg b m k).re = S m k := by
  have hdiff_d : ∀ n : ℕ, DifferentiableOn ℂ (dyadicHerglotzDiff S n) (ball (0 : ℂ) 1) :=
    fun n ↦ (differentiableOn_dyadicHerglotzStage S (n + 1)).sub
      (differentiableOn_dyadicHerglotzStage S n)
  have hne : (𝓝[<] (1 : ℝ)).NeBot := nhdsLT_neBot (1 : ℝ)
  have ht_b := (Complex.continuous_re.tendsto _).comp (tendsto_blochDyadicAvg b hk)
  refine tendsto_nhds_unique ht_b ?_
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := exists_pow_lt_of_lt_one (div_pos (half_pos hε)
    (by positivity : (0 : ℝ) < (2 : ℝ) ^ m * (C + 1))) (by norm_num : (2 : ℝ)⁻¹ < 1)
  set N := max m N₀
  have htail_small : (2 : ℝ) ^ m * C * (2 : ℝ)⁻¹ ^ N < ε / 2 := by
    have hpow_le : (2 : ℝ)⁻¹ ^ N ≤ (2 : ℝ)⁻¹ ^ N₀ :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) (le_max_right m N₀)
    have h1 : (2 : ℝ) ^ m * C * (2 : ℝ)⁻¹ ^ N ≤ (2 : ℝ) ^ m * (C + 1) * (2 : ℝ)⁻¹ ^ N₀ :=
      mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
        hpow_le (by positivity) (by positivity)
    have h2 : (2 : ℝ) ^ m * (C + 1) * (2 : ℝ)⁻¹ ^ N₀ < ε / 2 :=
      (lt_div_iff₀' (by positivity)).mp hN₀
    linarith
  have hstage_lim := tendsto_re_dyadicHerglotzStage_subinterval hM hk (le_max_left m N₀)
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one,
    (Metric.tendsto_nhds.mp hstage_lim (ε / 2) (half_pos hε))] with r ⟨hr0, hr1⟩ hr_st
  set a : ℝ := (k : ℝ) / (2 : ℝ) ^ m
  set b_end : ℝ := ((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m
  have hb_eq_re : ((2 : ℝ) ^ m *
        ∫ φ in a..b_end, (b ((r : ℂ) * unitCircleTurn φ)).re) =
      (((2 : ℝ) ^ m : ℂ) * ∫ φ in a..b_end,
        b ((r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * φ))).re := by
    have hcont_b : Continuous fun φ : ℝ ↦
        b ((r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * φ)) :=
      b.differentiableOn.continuousOn.comp_continuous (by fun_prop) fun φ ↦ by
        simpa [unitCircleTurn_def] using r_mul_unitCircleTurn_mem_ball hr0.le hr1 φ
    have hre_i := Complex.reCLM.intervalIntegral_comp_comm
      (hcont_b.intervalIntegrable (μ := volume) a b_end)
    simp only [Complex.reCLM_apply] at hre_i
    rw [← Complex.ofReal_pow, Complex.re_ofReal_mul]
    exact congrArg ((2 : ℝ) ^ m * ·) hre_i
  obtain ⟨hsum_r, hbd_r⟩ := summable_norm_dyadicHerglotzDiff_ball hM hC hadj
    (R := (1 + r) / 2) (by linarith)
  have hr_in_R : ∀ φ : ℝ, (r : ℂ) * unitCircleTurn φ ∈ ball (0 : ℂ) ((1 + r) / 2) := fun φ ↦ by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hr0.le, norm_unitCircleTurn, mul_one]
    linarith
  have htail_term_le : ∀ j : ℕ,
      |∫ φ in a..b_end, (dyadicHerglotzDiff S (N + j) ((r : ℂ) * unitCircleTurn φ)).re| ≤
        C * (2 : ℝ)⁻¹ ^ (N + 1) * ((2 : ℝ)⁻¹) ^ j := fun j ↦ by
    have h := abs_re_integral_dyadicHerglotzDiff_le hM hC hadj (m := m) (k := k) hr0 hr1
      (n := N + j)
    have hrhs : C * (2 : ℝ)⁻¹ ^ (N + j + 1) = C * (2 : ℝ)⁻¹ ^ (N + 1) * ((2 : ℝ)⁻¹) ^ j := by
      rw [show N + j + 1 = (N + 1) + j by omega, pow_add]; ring
    rwa [hrhs] at h
  have hint_tsum := integral_tsum_re_dyadicHerglotzDiff_eq hM hC hadj a b_end N hr0 hr1
    htail_term_le
  have hcont_st : Continuous fun φ : ℝ ↦
      (dyadicHerglotzStage S N ((r : ℂ) * unitCircleTurn φ)).re :=
    Complex.continuous_re.comp
      ((differentiableOn_dyadicHerglotzStage S N).continuousOn.comp_continuous
        (by fun_prop) fun φ ↦ r_mul_unitCircleTurn_mem_ball hr0.le hr1 φ)
  have hcont_tail : Continuous fun φ : ℝ ↦
      ∑' j : ℕ, (dyadicHerglotzDiff S (N + j) ((r : ℂ) * unitCircleTurn φ)).re := by
    have hsum_shift : Summable fun j : ℕ ↦
        Real.pi * C * (2 : ℝ)⁻¹ ^ (N + j) / (1 - (1 + r) / 2) ^ 2 := by
      simpa [add_comm] using (_root_.summable_nat_add_iff N).mpr hsum_r
    exact continuous_tsum (fun j ↦ Complex.continuous_re.comp
      ((hdiff_d (N + j)).continuousOn.comp_continuous (by fun_prop) fun φ ↦
        r_mul_unitCircleTurn_mem_ball hr0.le hr1 φ)) hsum_shift fun j φ ↦ by
      rw [Real.norm_eq_abs]
      exact (Complex.abs_re_le_norm _).trans (hbd_r (N + j) _ (hr_in_R φ))
  have hint_b : (∫ φ in a..b_end, (b ((r : ℂ) * unitCircleTurn φ)).re) =
      (∫ φ in a..b_end, (dyadicHerglotzStage S N ((r : ℂ) * unitCircleTurn φ)).re) +
        ∑' j : ℕ, ∫ φ in a..b_end,
          (dyadicHerglotzDiff S (N + j) ((r : ℂ) * unitCircleTurn φ)).re := by
    rw [intervalIntegral.integral_congr fun φ _ ↦
        re_dyadicHerglotzLimit_eq_stage_add_tsum hM hC hadj hb N hr0 hr1 φ,
      intervalIntegral.integral_add (hcont_st.intervalIntegrable (μ := volume) a b_end)
        (hcont_tail.intervalIntegrable (μ := volume) a b_end), hint_tsum]
  have htail_bd : |(2 : ℝ) ^ m * ∑' j : ℕ, ∫ φ in a..b_end,
        (dyadicHerglotzDiff S (N + j) ((r : ℂ) * unitCircleTurn φ)).re| ≤
      (2 : ℝ) ^ m * C * (2 : ℝ)⁻¹ ^ N := by
    have hg : Summable fun j : ℕ ↦ C * (2 : ℝ)⁻¹ ^ (N + 1) * ((2 : ℝ)⁻¹) ^ j :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    have hsum_abs : Summable fun j : ℕ ↦
        |∫ φ in a..b_end, (dyadicHerglotzDiff S (N + j) ((r : ℂ) * unitCircleTurn φ)).re| :=
      Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) htail_term_le hg
    have hts_le := (Real.norm_eq_abs _ ▸ norm_tsum_le_tsum_norm hsum_abs).trans
      (hsum_abs.tsum_le_tsum htail_term_le hg)
    have hts_eq : (∑' j : ℕ, C * (2 : ℝ)⁻¹ ^ (N + 1) * ((2 : ℝ)⁻¹) ^ j) = C * (2 : ℝ)⁻¹ ^ N := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num), pow_succ]; ring
    rw [abs_mul, abs_of_pos (by positivity)]
    calc (2 : ℝ) ^ m * |∑' j : ℕ, _|
        ≤ (2 : ℝ) ^ m * (C * (2 : ℝ)⁻¹ ^ N) :=
          mul_le_mul_of_nonneg_left (hts_le.trans_eq hts_eq) (by positivity)
      _ = (2 : ℝ) ^ m * C * (2 : ℝ)⁻¹ ^ N := by ring
  dsimp only [Function.comp_apply]
  rw [← hb_eq_re, hint_b, mul_add, Real.dist_eq]
  rw [Real.dist_eq] at hr_st
  have htri := abs_add_le
    ((2 : ℝ) ^ m * (∫ φ in a..b_end,
      (dyadicHerglotzStage S N ((r : ℂ) * unitCircleTurn φ)).re) - S m k)
    ((2 : ℝ) ^ m * ∑' j : ℕ, ∫ φ in a..b_end,
      (dyadicHerglotzDiff S (N + j) ((r : ℂ) * unitCircleTurn φ)).re)
  have heq_sub : (2 : ℝ) ^ m * (∫ φ in a..b_end,
        (dyadicHerglotzStage S N ((r : ℂ) * unitCircleTurn φ)).re) +
      (2 : ℝ) ^ m * (∑' j : ℕ, ∫ φ in a..b_end,
        (dyadicHerglotzDiff S (N + j) ((r : ℂ) * unitCircleTurn φ)).re) - S m k =
    ((2 : ℝ) ^ m * (∫ φ in a..b_end,
        (dyadicHerglotzStage S N ((r : ℂ) * unitCircleTurn φ)).re) - S m k) +
      (2 : ℝ) ^ m * ∑' j : ℕ, ∫ φ in a..b_end,
        (dyadicHerglotzDiff S (N + j) ((r : ℂ) * unitCircleTurn φ)).re := by ring
  rw [heq_sub]
  linarith

/-- **Makarov's Correspondence for Real Bloch Martingales**: a doubly-indexed sequence `S` is a
Bloch martingale if and only if it is the real part of the radial boundary dyadic averages of some
`b : DiskBlochSpace`. -/
theorem isBlochMartingale_iff_exists_blochDyadicAvg_re (S : ℕ → ℕ → ℝ) :
    IsBlochMartingale S ↔
      ∃ b : DiskBlochSpace, ∀ n : ℕ, ∀ k < 2 ^ n, (blochDyadicAvg b n k).re = S n k := by
  refine ⟨?_, fun ⟨b, hb⟩ ↦ ?_⟩
  · rintro ⟨hM, C, hC, hadj⟩
    let b : DiskBlochSpace := DiskBlochSpace.mkOfDifferentiableOn (dyadicHerglotzLimit S)
      (differentiableOn_dyadicHerglotzLimit hM hC hadj)
      (satisfiesBlochBound_dyadicHerglotzLimit hM hC hadj)
    exact ⟨b, fun m k hk ↦ re_blochDyadicAvg_dyadicHerglotzLimit_eq hM hC hadj rfl hk⟩
  · obtain ⟨hMb, C, hC, hadjb⟩ := isBlochMartingale_re_blochDyadicAvg b
    refine ⟨fun n k hk ↦ ?_, C, hC, fun n k hk ↦ ?_⟩
    · have hk0 : 2 * k < 2 ^ (n + 1) := by rw [pow_succ]; omega
      have hk1 : 2 * k + 1 < 2 ^ (n + 1) := by rw [pow_succ]; omega
      rw [← hb n k hk, ← hb (n + 1) (2 * k) hk0, ← hb (n + 1) (2 * k + 1) hk1]
      exact hMb n k hk
    · rw [← hb n ((k + 1) % 2 ^ n) (Nat.mod_lt _ (Nat.two_pow_pos n)), ← hb n k hk]
      exact hadjb n k hk

end MakarovCorrespondence

end Complex
