module

public import PaperLib.Analysis.SeveralComplexVariablesDbar.NoellFrobenius

import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Weighted Wiener Algebra and Bishop Discs on Generic CR Graphs

Using the weighted Wiener algebra `WSeq := lp (fun _ : ℤ ↦ ℂ) 1` (`wgt k = 1 + |k|`), this module
solves Bishop's functional equation via the Banach contraction principle to attach a nontrivial
holomorphic disc with Lipschitz boundary to any real-analytic generic CR graph (`p ≥ 1`).

## Main declarations

* `Complex.exists_bishop_disc`: attaches a nontrivial holomorphic disc with Lipschitz boundary
  to a real-analytic generic CR graph `packCRGraph h` when `p ≥ 1`.
-/

open Set Metric Filter Topology
open scoped BigOperators ContDiff NNReal ENNReal ComplexConjugate

namespace Complex

open PaperLib.Analysis.SeveralComplexVariablesDbar

public section


private noncomputable abbrev WSeq := lp (fun _ : ℤ ↦ ℂ) 1

private def wgt (k : ℤ) : ℝ := 1 + |(k : ℝ)|

private lemma wgt_pos (k : ℤ) : 0 < wgt k := by simp only [wgt]; positivity

private lemma one_le_wgt (k : ℤ) : 1 ≤ wgt k := by
  simp only [wgt]; linarith [abs_nonneg (k : ℝ)]

private lemma wgt_neg (k : ℤ) : wgt (-k) = wgt k := by simp [wgt]

private lemma wgt_add_le (j k : ℤ) : wgt (j + k) ≤ wgt j * wgt k := by
  have h1 : |((j + k : ℤ) : ℝ)| ≤ |(j : ℝ)| + |(k : ℝ)| := by
    push_cast; exact abs_add_le _ _
  have h2 : 0 ≤ |(j : ℝ)| * |(k : ℝ)| := by positivity
  simp only [wgt]; nlinarith

private lemma wgt_div_le (k j : ℤ) : wgt k / (wgt j * wgt (k - j)) ≤ 1 := by
  rw [div_le_one (mul_pos (wgt_pos j) (wgt_pos (k - j)))]
  simpa [add_sub_cancel] using wgt_add_le j (k - j)

private lemma wseq_summable (x : WSeq) : Summable (fun k : ℤ ↦ ‖x k‖) := by
  have h := (lp.memℓp x).summable (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)
  simpa using h

private lemma wseq_norm_eq_tsum (x : WSeq) : ‖x‖ = ∑' k : ℤ, ‖x k‖ := by
  have h := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal) x
  simpa using h

private noncomputable def wseqMk (f : ℤ → ℂ) (hf : Summable (fun k : ℤ ↦ ‖f k‖)) : WSeq :=
  ⟨f, memℓp_gen (by simpa using hf)⟩

private lemma wseqMk_apply (f : ℤ → ℂ) (hf : Summable (fun k : ℤ ↦ ‖f k‖)) (k : ℤ) :
    wseqMk f hf k = f k := rfl

private lemma wseq_norm_le_of_tsum {x : WSeq} {C : ℝ}
    (h : ∑' k : ℤ, ‖x k‖ ≤ C) : ‖x‖ ≤ C := by
  rw [wseq_norm_eq_tsum]; exact h

private def IsRealSeq (x : WSeq) : Prop := ∀ k : ℤ, x (-k) = star (x k)

private lemma isClosed_isRealSeq : IsClosed {x : WSeq | IsRealSeq x} := by
  have h : {x : WSeq | IsRealSeq x} = ⋂ k : ℤ, {x : WSeq | x (-k) = star (x k)} := by
    ext x; simp [IsRealSeq]
  rw [h]
  refine isClosed_iInter fun k ↦ isClosed_eq
    ((lp.lipschitzWith_one_eval 1 (-k)).continuous)
    (continuous_star.comp (lp.lipschitzWith_one_eval 1 k).continuous)

private lemma isRealSeq_zero : IsRealSeq 0 := fun _ ↦ by simp

private lemma IsRealSeq.add {x y : WSeq} (hx : IsRealSeq x) (hy : IsRealSeq y) :
    IsRealSeq (x + y) := fun k ↦ by simp [hx k, hy k]

private lemma IsRealSeq.neg {x : WSeq} (hx : IsRealSeq x) : IsRealSeq (-x) :=
  fun k ↦ by simp [hx k]

private lemma IsRealSeq.smul_real {x : WSeq} (c : ℝ) (hx : IsRealSeq x) :
    IsRealSeq (c • x) := fun k ↦ by
  change (c : ℂ) * x (-k) = star ((c : ℂ) * x k)
  rw [hx k, star_mul', RCLike.star_def, Complex.conj_ofReal, mul_comm]

private lemma isRealSeq_sum {ι : Type*} (s : Finset ι) {f : ι → WSeq}
    (hf : ∀ i ∈ s, IsRealSeq (f i)) : IsRealSeq (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isRealSeq_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self _ _)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma isRealSeq_tsum {f : ℕ → WSeq} (hs : Summable f)
    (hf : ∀ n, IsRealSeq (f n)) : IsRealSeq (∑' n : ℕ, f n) := by
  have hmem : ∀ s : Finset ℕ, (∑ n ∈ s, f n) ∈ {x : WSeq | IsRealSeq x} :=
    fun s ↦ isRealSeq_sum s fun n _ ↦ hf n
  exact isClosed_isRealSeq.mem_of_tendsto hs.hasSum (Filter.Eventually.of_forall hmem)

private lemma wmul_term_summable (x y : WSeq) (k : ℤ) :
    Summable (fun j : ℤ ↦
      (((wgt k / (wgt j * wgt (k - j)) : ℝ) : ℂ) * (x j * y (k - j)))) := by
  refine Summable.of_norm_bounded (g := fun j ↦ ‖x j‖ * ‖y‖)
    ((wseq_summable x).mul_right ‖y‖) fun j ↦ ?_
  rw [norm_mul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (div_nonneg (wgt_pos k).le (mul_pos (wgt_pos j) (wgt_pos (k - j))).le)]
  calc wgt k / (wgt j * wgt (k - j)) * (‖x j‖ * ‖y (k - j)‖)
      ≤ 1 * (‖x j‖ * ‖y (k - j)‖) :=
        mul_le_mul_of_nonneg_right (wgt_div_le k j) (by positivity)
    _ = ‖x j‖ * ‖y (k - j)‖ := one_mul _
    _ ≤ ‖x j‖ * ‖y‖ :=
        mul_le_mul_of_nonneg_left (lp.norm_apply_le_norm one_ne_zero y (k - j)) (norm_nonneg _)

private noncomputable def wmulRaw (x y : WSeq) (k : ℤ) : ℂ :=
  ∑' j : ℤ, (((wgt k / (wgt j * wgt (k - j)) : ℝ) : ℂ) * (x j * y (k - j)))

private lemma wmulRaw_norm_summable_and_le (x y : WSeq) :
    Summable (fun k : ℤ ↦ ‖wmulRaw x y k‖) ∧ ∑' k : ℤ, ‖wmulRaw x y k‖ ≤ ‖x‖ * ‖y‖ := by
  have hmaj : ∀ k : ℤ, Summable (fun j : ℤ ↦ ‖x j‖ * ‖y (k - j)‖) := fun k ↦
    Summable.of_nonneg_of_le (fun j ↦ by positivity)
      (fun j ↦ mul_le_mul_of_nonneg_left
        (lp.norm_apply_le_norm one_ne_zero y (k - j)) (norm_nonneg _))
      ((wseq_summable x).mul_right ‖y‖)
  have hfin : ∀ s : Finset ℤ, ∑ k ∈ s, ‖wmulRaw x y k‖ ≤ ‖x‖ * ‖y‖ := fun s ↦ by
    have h1 : ∑ k ∈ s, ‖wmulRaw x y k‖ ≤ ∑ k ∈ s, ∑' j : ℤ, ‖x j‖ * ‖y (k - j)‖ := by
      refine Finset.sum_le_sum fun k _ ↦ ?_
      refine (norm_tsum_le_tsum_norm (wmul_term_summable x y k).norm).trans ?_
      refine Summable.tsum_le_tsum (fun j ↦ ?_) (wmul_term_summable x y k).norm (hmaj k)
      rw [norm_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (div_nonneg (wgt_pos k).le
          (mul_pos (wgt_pos j) (wgt_pos (k - j))).le)]
      calc wgt k / (wgt j * wgt (k - j)) * (‖x j‖ * ‖y (k - j)‖)
          ≤ 1 * (‖x j‖ * ‖y (k - j)‖) :=
            mul_le_mul_of_nonneg_right (wgt_div_le k j) (by positivity)
        _ = ‖x j‖ * ‖y (k - j)‖ := one_mul _
    have h2 : ∑ k ∈ s, ∑' j : ℤ, ‖x j‖ * ‖y (k - j)‖ =
        ∑' j : ℤ, ∑ k ∈ s, ‖x j‖ * ‖y (k - j)‖ :=
      (Summable.tsum_finsetSum fun k _ ↦ hmaj k).symm
    have h3 : ∑' j : ℤ, ∑ k ∈ s, ‖x j‖ * ‖y (k - j)‖ ≤ ∑' j : ℤ, ‖x j‖ * ‖y‖ := by
      refine Summable.tsum_le_tsum (fun j ↦ ?_)
        (summable_sum fun k _ ↦ hmaj k) ((wseq_summable x).mul_right ‖y‖)
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      have hinj : Set.InjOn (fun k : ℤ ↦ k - j) (s : Set ℤ) :=
        fun a _ b _ h ↦ sub_left_inj.mp h
      rw [← Finset.sum_image (f := fun m : ℤ ↦ ‖y m‖) (fun a ha b hb h ↦ hinj ha hb h),
        wseq_norm_eq_tsum]
      exact (wseq_summable y).sum_le_tsum _ (fun _ _ ↦ norm_nonneg _)
    calc ∑ k ∈ s, ‖wmulRaw x y k‖
        ≤ ∑' j : ℤ, ‖x j‖ * ‖y‖ := h1.trans (h2.le.trans h3)
      _ = ‖x‖ * ‖y‖ := by rw [tsum_mul_right, ← wseq_norm_eq_tsum]
  have hs : Summable (fun k : ℤ ↦ ‖wmulRaw x y k‖) :=
    summable_of_sum_le (fun _ ↦ norm_nonneg _) hfin
  exact ⟨hs, hs.tsum_le_of_sum_le hfin⟩

private noncomputable def wmul (x y : WSeq) : WSeq :=
  wseqMk (wmulRaw x y) (wmulRaw_norm_summable_and_le x y).1

private lemma wmul_apply (x y : WSeq) (k : ℤ) : wmul x y k = wmulRaw x y k := rfl

private lemma norm_wmul_le (x y : WSeq) : ‖wmul x y‖ ≤ ‖x‖ * ‖y‖ :=
  wseq_norm_le_of_tsum (wmulRaw_norm_summable_and_le x y).2

private lemma wmul_sub_left (x₁ x₂ y : WSeq) :
    wmul (x₁ - x₂) y = wmul x₁ y - wmul x₂ y := by
  ext k; simp only [lp.coeFn_sub, Pi.sub_apply, wmul, wseqMk_apply, wmulRaw]
  rw [← (wmul_term_summable x₁ y k).tsum_sub (wmul_term_summable x₂ y k)]
  congr 1; ext j; ring

private lemma wmul_sub_right (x y₁ y₂ : WSeq) :
    wmul x (y₁ - y₂) = wmul x y₁ - wmul x y₂ := by
  ext k; simp only [lp.coeFn_sub, Pi.sub_apply, wmul, wseqMk_apply, wmulRaw]
  rw [← (wmul_term_summable x y₁ k).tsum_sub (wmul_term_summable x y₂ k)]
  congr 1; ext j; ring

private lemma IsRealSeq.wmul {x y : WSeq} (hx : IsRealSeq x) (hy : IsRealSeq y) :
    IsRealSeq (wmul x y) := fun k ↦ by
  change wmulRaw x y (-k) = star (wmulRaw x y k)
  simp only [wmulRaw, RCLike.star_def, Complex.conj_tsum]
  rw [← (Equiv.neg ℤ).tsum_eq]
  refine tsum_congr fun j ↦ ?_
  have hsub : -k - -j = -(k - j) := by ring
  rw [Equiv.neg_apply, hsub, wgt_neg, wgt_neg, wgt_neg, hx j, hy (k - j)]
  simp only [RCLike.star_def, map_mul, Complex.conj_ofReal]

private noncomputable def wOne : WSeq :=
  wseqMk (fun k : ℤ ↦ if k = 0 then (1 : ℂ) else 0)
    (summable_of_ne_finset_zero (s := {0}) fun k hk ↦ by
      simp [Finset.mem_singleton.not.mp hk])

private lemma norm_wOne : ‖wOne‖ = 1 := by
  rw [wseq_norm_eq_tsum, tsum_eq_single (0 : ℤ)]
  · simp [wOne, wseqMk_apply]
  · intro k hk; simp [wOne, wseqMk_apply, hk]

private lemma isRealSeq_wOne : IsRealSeq wOne := fun k ↦ by
  by_cases hk : k = 0 <;> simp [wOne, wseqMk_apply, hk]

private noncomputable def wCos : WSeq :=
  wseqMk (fun k : ℤ ↦ if k = 1 ∨ k = -1 then (1 : ℂ) else 0)
    (summable_of_ne_finset_zero (s := {1, -1}) fun k hk ↦ by
      have h1 : k ≠ 1 ∧ k ≠ -1 := by simpa using hk
      simp [h1.1, h1.2])

private lemma norm_wCos : ‖wCos‖ = 2 := by
  rw [wseq_norm_eq_tsum, tsum_eq_sum (s := ({1, -1} : Finset ℤ))]
  · simp [wCos, wseqMk_apply]; norm_num
  · intro k hk; have h1 : k ≠ 1 ∧ k ≠ -1 := by simpa using hk
    simp [wCos, wseqMk_apply, h1.1, h1.2]

private lemma isRealSeq_wCos : IsRealSeq wCos := fun k ↦ by
  by_cases h1 : k = 1
  · subst h1; simp [wCos, wseqMk_apply]
  · by_cases h2 : k = -1
    · subst h2; simp [wCos, wseqMk_apply]
    · have h3 : -k ≠ 1 := fun h ↦ h2 (by omega)
      have h4 : -k ≠ -1 := fun h ↦ h1 (by omega)
      simp [wCos, wseqMk_apply, h1, h2, h3, h4]

private noncomputable def wSin : WSeq :=
  wseqMk (fun k : ℤ ↦ if k = 1 then -I else if k = -1 then I else 0)
    (summable_of_ne_finset_zero (s := {1, -1}) fun k hk ↦ by
      have h1 : k ≠ 1 ∧ k ≠ -1 := by simpa using hk
      simp [h1.1, h1.2])

private lemma norm_wSin : ‖wSin‖ = 2 := by
  rw [wseq_norm_eq_tsum, tsum_eq_sum (s := ({1, -1} : Finset ℤ))]
  · simp [wSin, wseqMk_apply]; norm_num
  · intro k hk; have h1 : k ≠ 1 ∧ k ≠ -1 := by simpa using hk
    simp [wSin, wseqMk_apply, h1.1, h1.2]

private lemma isRealSeq_wSin : IsRealSeq wSin := fun k ↦ by
  by_cases h1 : k = 1
  · subst h1; simp [wSin, wseqMk_apply]
  · by_cases h2 : k = -1
    · subst h2; simp [wSin, wseqMk_apply]
    · have h3 : -k ≠ 1 := fun h ↦ h2 (by omega)
      have h4 : -k ≠ -1 := fun h ↦ h1 (by omega)
      simp [wSin, wseqMk_apply, h1, h2, h3, h4]

private noncomputable def hilbT (x : WSeq) : WSeq :=
  wseqMk (fun k : ℤ ↦ if 0 < k then -I * x k else if k < 0 then I * x k else 0)
    (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ by
      split_ifs <;> simp) (wseq_summable x))

private lemma norm_hilbT_le (x : WSeq) : ‖hilbT x‖ ≤ ‖x‖ := by
  refine lp.norm_mono one_ne_zero fun k ↦ ?_
  simp only [hilbT, wseqMk_apply]
  split_ifs <;> simp

private lemma hilbT_sub (x y : WSeq) : hilbT (x - y) = hilbT x - hilbT y := by
  ext k; simp only [lp.coeFn_sub, Pi.sub_apply, hilbT, wseqMk_apply]
  split_ifs <;> ring

private lemma IsRealSeq.hilbT {x : WSeq} (hx : IsRealSeq x) : IsRealSeq (hilbT x) := fun k ↦ by
  change (if 0 < -k then -I * x (-k) else if -k < 0 then I * x (-k) else 0) =
    star (if 0 < k then -I * x k else if k < 0 then I * x k else 0)
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · simp [hk, not_lt.mpr hk.le, hx k, RCLike.star_def]
  · simp
  · simp [hk, not_lt.mpr hk.le, hx k, RCLike.star_def]

private lemma exp_I_mul_int_norm (k : ℤ) (θ : ℝ) :
    ‖Complex.exp (I * (k : ℂ) * (θ : ℂ))‖ = 1 := by
  rw [show I * (k : ℂ) * (θ : ℂ) = (((k : ℝ) * θ : ℝ) : ℂ) * I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

private lemma ev_term_summable (θ : ℝ) (x : WSeq) :
    Summable (fun k : ℤ ↦ ((wgt k : ℂ)⁻¹ * x k) * Complex.exp (I * (k : ℂ) * (θ : ℂ))) := by
  refine Summable.of_norm_bounded (wseq_summable x) fun k ↦ ?_
  rw [norm_mul, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (wgt_pos k).le,
    exp_I_mul_int_norm, mul_one]
  exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ (one_le_wgt k))

private noncomputable def ev (θ : ℝ) (x : WSeq) : ℂ :=
  ∑' k : ℤ, ((wgt k : ℂ)⁻¹ * x k) * Complex.exp (I * (k : ℂ) * (θ : ℂ))

private lemma norm_ev_le (θ : ℝ) (x : WSeq) : ‖ev θ x‖ ≤ ‖x‖ := by
  rw [ev, wseq_norm_eq_tsum]
  refine (norm_tsum_le_tsum_norm (ev_term_summable θ x).norm).trans ?_
  refine Summable.tsum_le_tsum (fun k ↦ ?_) (ev_term_summable θ x).norm (wseq_summable x)
  rw [norm_mul, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (wgt_pos k).le,
    exp_I_mul_int_norm, mul_one]
  exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ (one_le_wgt k))

private lemma ev_zero (θ : ℝ) : ev θ 0 = 0 := by simp [ev]

private lemma ev_add (θ : ℝ) (x y : WSeq) : ev θ (x + y) = ev θ x + ev θ y := by
  simp only [ev]
  rw [← (ev_term_summable θ x).tsum_add (ev_term_summable θ y)]
  congr 1; ext k; simp only [lp.coeFn_add, Pi.add_apply]; ring

private lemma ev_neg (θ : ℝ) (x : WSeq) : ev θ (-x) = -ev θ x := by
  simp only [ev, ← tsum_neg]
  congr 1; ext k; simp only [lp.coeFn_neg, Pi.neg_apply]; ring

private lemma ev_sub (θ : ℝ) (x y : WSeq) : ev θ (x - y) = ev θ x - ev θ y := by
  rw [sub_eq_add_neg, ev_add, ev_neg, sub_eq_add_neg]

private lemma ev_smul_real (θ : ℝ) (c : ℝ) (x : WSeq) : ev θ (c • x) = (c : ℂ) * ev θ x := by
  simp only [ev, ← tsum_mul_left]
  congr 1; ext k
  change ((wgt k : ℂ)⁻¹ * ((c : ℂ) * x k)) * _ = _
  ring

private lemma ev_sum {ι : Type*} (s : Finset ι) (θ : ℝ) (f : ι → WSeq) :
    ev θ (∑ i ∈ s, f i) = ∑ i ∈ s, ev θ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ev_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, ev_add, ih, Finset.sum_insert ha]

private lemma ev_continuous (θ : ℝ) : Continuous (ev θ) := by
  refine Metric.continuous_iff.mpr fun x ε hε ↦ ⟨ε, hε, fun y hy ↦ ?_⟩
  rw [dist_eq_norm, ← ev_sub]
  exact (norm_ev_le θ (y - x)).trans_lt (by simpa [dist_eq_norm] using hy)

private lemma ev_tsum (θ : ℝ) {f : ℕ → WSeq} (hf : Summable f) :
    ev θ (∑' n : ℕ, f n) = ∑' n : ℕ, ev θ (f n) := by
  have ht := (ev_continuous θ).continuousAt.tendsto.comp hf.hasSum
  have h1 : HasSum (fun n ↦ ev θ (f n)) (ev θ (∑' n, f n)) := by
    rw [HasSum]
    simpa [Function.comp_def, ev_sum] using ht
  exact h1.tsum_eq.symm

private lemma ev_wOne (θ : ℝ) : ev θ wOne = 1 := by
  rw [ev, tsum_eq_single (0 : ℤ)]
  · simp [wOne, wseqMk_apply, wgt]
  · intro k hk; simp [wOne, wseqMk_apply, hk]

private lemma ev_wCos (θ : ℝ) : ev θ wCos = (Real.cos θ : ℂ) := by
  rw [ev, tsum_eq_sum (s := ({1, -1} : Finset ℤ))]
  · simp only [Finset.sum_pair (by decide : (1 : ℤ) ≠ -1), wCos, wseqMk_apply,
      or_true, true_or, ↓reduceIte, mul_one, wgt, Int.cast_one, Int.cast_neg, abs_one, abs_neg]
    rw [Complex.ofReal_cos, Complex.cos]
    have h1 : (1 + 1 : ℝ) = 2 := by norm_num
    rw [h1, show I * (θ : ℂ) = (θ : ℂ) * I by ring,
      show I * (-1 : ℂ) * (θ : ℂ) = -(θ : ℂ) * I by ring]
    push_cast; ring
  · intro k hk; have h1 : k ≠ 1 ∧ k ≠ -1 := by simpa using hk
    simp [wCos, wseqMk_apply, h1.1, h1.2]

private lemma ev_wSin (θ : ℝ) : ev θ wSin = (Real.sin θ : ℂ) := by
  rw [ev, tsum_eq_sum (s := ({1, -1} : Finset ℤ))]
  · simp only [Finset.sum_pair (by decide : (1 : ℤ) ≠ -1), wSin, wseqMk_apply,
      ↓reduceIte, (by decide : (-1 : ℤ) ≠ 1), wgt, Int.cast_one, Int.cast_neg, abs_one, abs_neg]
    rw [Complex.ofReal_sin, Complex.sin]
    have h1 : (1 + 1 : ℝ) = 2 := by norm_num
    rw [h1, show I * (1 : ℂ) * (θ : ℂ) = (θ : ℂ) * I by ring,
      show I * (-1 : ℂ) * (θ : ℂ) = -(θ : ℂ) * I by ring]
    push_cast
    have hI : (2 * I : ℂ) ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
    field_simp [hI]; ring
  · intro k hk; have h1 : k ≠ 1 ∧ k ≠ -1 := by simpa using hk
    simp [wSin, wseqMk_apply, h1.1, h1.2]

private lemma ev_eq_ofReal_re_of_isRealSeq {θ : ℝ} {x : WSeq} (hx : IsRealSeq x) :
    ev θ x = ((ev θ x).re : ℂ) := by
  have hconj : conj (ev θ x) = ev θ x := by
    rw [ev, Complex.conj_tsum, ← (Equiv.neg ℤ).tsum_eq]
    refine tsum_congr fun k ↦ ?_
    rw [Equiv.neg_apply, wgt_neg, hx k, RCLike.star_def, map_mul, map_mul,
      map_inv₀, Complex.conj_ofReal, Complex.conj_conj, ← Complex.exp_conj]
    congr 2
    simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, map_intCast, Int.cast_neg]
    ring
  exact (Complex.conj_eq_iff_re.mp hconj).symm

private lemma ev_wmul_pt (θ : ℝ) (x y : WSeq) (k j : ℤ) :
    ((wgt k : ℂ)⁻¹ * (((wgt k / (wgt j * wgt (k - j)) : ℝ) : ℂ) * (x j * y (k - j)))) *
        Complex.exp (I * (k : ℂ) * (θ : ℂ)) =
      (((wgt j : ℂ)⁻¹ * x j) * Complex.exp (I * (j : ℂ) * (θ : ℂ))) *
        (((wgt (k - j) : ℂ)⁻¹ * y (k - j)) *
          Complex.exp (I * ((k - j : ℤ) : ℂ) * (θ : ℂ))) := by
  have hw : (wgt k : ℂ) ≠ 0 := by exact_mod_cast (wgt_pos k).ne'
  have hwk : (wgt k : ℂ)⁻¹ * (wgt k : ℂ) = 1 := inv_mul_cancel₀ hw
  have hcast : ((wgt k / (wgt j * wgt (k - j)) : ℝ) : ℂ) =
      (wgt k : ℂ) * ((wgt j : ℂ)⁻¹ * (wgt (k - j) : ℂ)⁻¹) := by
    rw [Complex.ofReal_div, Complex.ofReal_mul, div_eq_mul_inv, mul_inv]
  have hexp : Complex.exp (I * (k : ℂ) * (θ : ℂ)) =
      Complex.exp (I * (j : ℂ) * (θ : ℂ)) *
        Complex.exp (I * ((k - j : ℤ) : ℂ) * (θ : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hcast, hexp]
  calc (wgt k : ℂ)⁻¹ * ((wgt k : ℂ) * ((wgt j : ℂ)⁻¹ * (wgt (k - j) : ℂ)⁻¹) * (x j * y (k - j))) *
          (Complex.exp (I * (j : ℂ) * (θ : ℂ)) *
            Complex.exp (I * ((k - j : ℤ) : ℂ) * (θ : ℂ)))
      = ((wgt k : ℂ)⁻¹ * (wgt k : ℂ)) *
          ((((wgt j : ℂ)⁻¹ * x j) * Complex.exp (I * (j : ℂ) * (θ : ℂ))) *
            (((wgt (k - j) : ℂ)⁻¹ * y (k - j)) *
              Complex.exp (I * ((k - j : ℤ) : ℂ) * (θ : ℂ)))) := by ring
    _ = _ := by rw [hwk, one_mul]

private def convEquiv : ℤ × ℤ ≃ ℤ × ℤ where
  toFun p := (p.2, p.1 - p.2)
  invFun p := (p.1 + p.2, p.1)
  left_inv p := Prod.ext (by simp) (by simp)
  right_inv p := Prod.ext (by simp) (by simp)

private lemma tsum_mul_tsum_conv {a b : ℤ → ℂ}
    (ha : Summable fun j : ℤ ↦ ‖a j‖) (hb : Summable fun m : ℤ ↦ ‖b m‖) :
    (∑' j : ℤ, a j) * (∑' m : ℤ, b m) = ∑' k : ℤ, ∑' j : ℤ, a j * b (k - j) := by
  rw [tsum_mul_tsum_of_summable_norm ha hb]
  have hsum_ab : Summable (fun p : ℤ × ℤ ↦ a p.1 * b p.2) :=
    Summable.of_norm (by
      simpa [norm_mul] using
        ha.mul_of_nonneg hb (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _))
  have hsum_e : Summable (fun p : ℤ × ℤ ↦ a p.2 * b (p.1 - p.2)) :=
    hsum_ab.comp_injective convEquiv.injective
  have hinner : ∀ k : ℤ, Summable (fun j : ℤ ↦ a j * b (k - j)) := fun k ↦
    Summable.comp_injective hsum_e (show Function.Injective (fun j : ℤ ↦ (k, j)) from
      fun _ _ h ↦ (Prod.mk.inj h).2)
  rw [← convEquiv.tsum_eq]
  exact hsum_e.tsum_prod' hinner

private lemma ev_wmul (θ : ℝ) (x y : WSeq) : ev θ (wmul x y) = ev θ x * ev θ y := by
  simp only [ev]
  rw [tsum_mul_tsum_conv (ev_term_summable θ x).norm (ev_term_summable θ y).norm]
  refine tsum_congr fun k ↦ ?_
  rw [wmul_apply, wmulRaw, ← tsum_mul_left, ← tsum_mul_right]
  exact tsum_congr fun j ↦ ev_wmul_pt θ x y k j

private noncomputable def holoExt (w : WSeq) (ζ : ℂ) : ℂ :=
  I * w 0 + ∑' n : ℕ, (((2 : ℂ) * I / (wgt (n + 1 : ℤ) : ℂ)) * w (n + 1 : ℤ)) * ζ ^ (n + 1)

private lemma holoExt_coeff_summable (w : WSeq) {ζ : ℂ} (hζ : ‖ζ‖ ≤ 1) :
    Summable (fun n : ℕ ↦
      (((2 : ℂ) * I / (wgt (n + 1 : ℤ) : ℂ)) * w (n + 1 : ℤ)) * ζ ^ (n + 1)) := by
  have hnat : Summable (fun n : ℕ ↦ 2 * ‖w (n + 1 : ℤ)‖) :=
    ((wseq_summable w).comp_injective (fun a b h ↦ by omega)).mul_left 2
  refine Summable.of_norm_bounded hnat fun n ↦ ?_
  rw [norm_mul, norm_mul, norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one,
    Complex.norm_real, Real.norm_of_nonneg (wgt_pos _).le, norm_pow]
  have h1 : 2 / wgt (n + 1 : ℤ) ≤ 2 :=
    div_le_self (by norm_num) (one_le_wgt _)
  have h2 : ‖ζ‖ ^ (n + 1) ≤ 1 := pow_le_one₀ (norm_nonneg _) hζ
  calc 2 / wgt (n + 1 : ℤ) * ‖w (n + 1 : ℤ)‖ * ‖ζ‖ ^ (n + 1)
      ≤ 2 * ‖w (n + 1 : ℤ)‖ * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)) h2
          (by positivity) (by positivity)
    _ = 2 * ‖w (n + 1 : ℤ)‖ := mul_one _

private lemma norm_holoExt_le (w : WSeq) {ζ : ℂ} (hζ : ‖ζ‖ ≤ 1) :
    ‖holoExt w ζ‖ ≤ 2 * ‖w‖ := by
  have hnat : Summable (fun n : ℕ ↦ 2 * ‖w (n + 1 : ℤ)‖) :=
    ((wseq_summable w).comp_injective (fun a b h ↦ by omega)).mul_left 2
  have hsum : ‖∑' n : ℕ, (((2 : ℂ) * I / (wgt (n + 1 : ℤ) : ℂ)) * w (n + 1 : ℤ)) * ζ ^ (n + 1)‖ ≤
      ∑' n : ℕ, 2 * ‖w (n + 1 : ℤ)‖ := by
    refine (norm_tsum_le_tsum_norm (holoExt_coeff_summable w hζ).norm).trans ?_
    refine Summable.tsum_le_tsum (fun n ↦ ?_) (holoExt_coeff_summable w hζ).norm hnat
    rw [norm_mul, norm_mul, norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_of_nonneg (wgt_pos _).le, norm_pow]
    have h1 : 2 / wgt (n + 1 : ℤ) ≤ 2 := div_le_self (by norm_num) (one_le_wgt _)
    have h2 : ‖ζ‖ ^ (n + 1) ≤ 1 := pow_le_one₀ (norm_nonneg _) hζ
    calc 2 / wgt (n + 1 : ℤ) * ‖w (n + 1 : ℤ)‖ * ‖ζ‖ ^ (n + 1)
        ≤ 2 * ‖w (n + 1 : ℤ)‖ * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)) h2
          (by positivity) (by positivity)
      _ = 2 * ‖w (n + 1 : ℤ)‖ := mul_one _
  have hle_w : ‖w 0‖ + ∑' n : ℕ, ‖w (n + 1 : ℤ)‖ ≤ ‖w‖ := by
    rw [wseq_norm_eq_tsum]
    have hpos : Summable (fun n : ℕ ↦ ‖w (n + 1 : ℤ)‖) :=
      (wseq_summable w).comp_injective (fun a b h ↦ by omega)
    have hf : ∀ s : Finset ℕ, ‖w 0‖ + ∑ n ∈ s, ‖w (n + 1 : ℤ)‖ ≤ ∑' k : ℤ, ‖w k‖ := fun s ↦ by
      let S : Finset ℤ := insert 0 (s.image fun n : ℕ ↦ (n + 1 : ℤ))
      have h0_not : (0 : ℤ) ∉ s.image (fun n : ℕ ↦ (n + 1 : ℤ)) := by
        simp only [Finset.mem_image]; rintro ⟨n, _, hn⟩; omega
      have hS : ∑ k ∈ S, ‖w k‖ = ‖w 0‖ + ∑ n ∈ s, ‖w (n + 1 : ℤ)‖ := by
        rw [Finset.sum_insert h0_not, Finset.sum_image (fun a _ b _ h ↦ by omega)]
      rw [← hS]
      exact (wseq_summable w).sum_le_tsum S (fun _ _ ↦ norm_nonneg _)
    have hts : ∑' n : ℕ, ‖w (n + 1 : ℤ)‖ ≤ (∑' k : ℤ, ‖w k‖) - ‖w 0‖ :=
      hpos.tsum_le_of_sum_le fun s ↦ by linarith [hf s]
    linarith
  have htri := norm_add_le (I * w 0)
    (∑' n : ℕ, (((2 : ℂ) * I / (wgt (n + 1 : ℤ) : ℂ)) * w (n + 1 : ℤ)) * ζ ^ (n + 1))
  rw [norm_mul, Complex.norm_I, one_mul] at htri
  rw [tsum_mul_left] at hsum
  have h0_nn : 0 ≤ ‖w 0‖ := norm_nonneg _
  rw [holoExt]; linarith

private lemma holoExt_lipschitz (w : WSeq) {ζ₁ ζ₂ : ℂ} (h₁ : ‖ζ₁‖ ≤ 1) (h₂ : ‖ζ₂‖ ≤ 1) :
    ‖holoExt w ζ₁ - holoExt w ζ₂‖ ≤ 2 * ‖w‖ * ‖ζ₁ - ζ₂‖ := by
  have hpow : ∀ m : ℕ, ‖ζ₁ ^ m - ζ₂ ^ m‖ ≤ (m : ℝ) * ‖ζ₁ - ζ₂‖ := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      have hdecomp : ζ₁ ^ (m + 1) - ζ₂ ^ (m + 1) =
          (ζ₁ - ζ₂) * ζ₁ ^ m + ζ₂ * (ζ₁ ^ m - ζ₂ ^ m) := by ring
      rw [hdecomp]
      calc ‖(ζ₁ - ζ₂) * ζ₁ ^ m + ζ₂ * (ζ₁ ^ m - ζ₂ ^ m)‖
          ≤ ‖ζ₁ - ζ₂‖ * ‖ζ₁‖ ^ m + ‖ζ₂‖ * ‖ζ₁ ^ m - ζ₂ ^ m‖ := by
            simpa [norm_mul, norm_pow] using
              norm_add_le ((ζ₁ - ζ₂) * ζ₁ ^ m) (ζ₂ * (ζ₁ ^ m - ζ₂ ^ m))
        _ ≤ ‖ζ₁ - ζ₂‖ * 1 + 1 * ((m : ℝ) * ‖ζ₁ - ζ₂‖) := by
            gcongr
            · exact pow_le_one₀ (norm_nonneg _) h₁
        _ = ((m + 1 : ℕ) : ℝ) * ‖ζ₁ - ζ₂‖ := by push_cast; ring
  have hsub : holoExt w ζ₁ - holoExt w ζ₂ =
      ∑' n : ℕ, (((2 : ℂ) * I / (wgt (n + 1 : ℤ) : ℂ)) * w (n + 1 : ℤ)) *
        (ζ₁ ^ (n + 1) - ζ₂ ^ (n + 1)) := by
    simp only [holoExt, add_sub_add_left_eq_sub]
    rw [← (holoExt_coeff_summable w h₁).tsum_sub (holoExt_coeff_summable w h₂)]
    congr 1; ext n; ring
  rw [hsub]
  have hdom : Summable (fun n : ℕ ↦ 2 * ‖w (n + 1 : ℤ)‖ * ‖ζ₁ - ζ₂‖) :=
    (((wseq_summable w).comp_injective (fun a b h ↦ by omega)).mul_left 2).mul_right _
  have hterm : Summable (fun n : ℕ ↦
      (((2 : ℂ) * I / (wgt (n + 1 : ℤ) : ℂ)) * w (n + 1 : ℤ)) *
        (ζ₁ ^ (n + 1) - ζ₂ ^ (n + 1))) := by
    refine Summable.of_norm_bounded hdom fun n ↦ ?_
    rw [norm_mul, norm_mul, norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_of_nonneg (wgt_pos _).le]
    have hwgt_ge : ((n + 1 : ℕ) : ℝ) ≤ wgt (n + 1 : ℤ) := by
      simp only [wgt, Int.cast_add, Int.cast_natCast, Int.cast_one]
      rw [abs_of_nonneg (by positivity)]; push_cast; linarith
    have hfrac : 2 / wgt (n + 1 : ℤ) * ((n + 1 : ℕ) : ℝ) ≤ 2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (wgt_pos _)]; linarith
    calc 2 / wgt (n + 1 : ℤ) * ‖w (n + 1 : ℤ)‖ * ‖ζ₁ ^ (n + 1) - ζ₂ ^ (n + 1)‖
        ≤ 2 / wgt (n + 1 : ℤ) * ‖w (n + 1 : ℤ)‖ * (((n + 1 : ℕ) : ℝ) * ‖ζ₁ - ζ₂‖) := by
          exact mul_le_mul_of_nonneg_left (hpow (n + 1))
            (mul_nonneg (div_nonneg (by norm_num) (wgt_pos _).le) (norm_nonneg _))
      _ = (2 / wgt (n + 1 : ℤ) * ((n + 1 : ℕ) : ℝ)) * (‖w (n + 1 : ℤ)‖ * ‖ζ₁ - ζ₂‖) := by ring
      _ ≤ 2 * (‖w (n + 1 : ℤ)‖ * ‖ζ₁ - ζ₂‖) :=
          mul_le_mul_of_nonneg_right hfrac (by positivity)
      _ = 2 * ‖w (n + 1 : ℤ)‖ * ‖ζ₁ - ζ₂‖ := by ring
  refine (norm_tsum_le_tsum_norm hterm.norm).trans ?_
  refine (Summable.tsum_le_tsum (fun n ↦ ?_) hterm.norm hdom).trans ?_
  · rw [norm_mul, norm_mul, norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_of_nonneg (wgt_pos _).le]
    have hwgt_ge : ((n + 1 : ℕ) : ℝ) ≤ wgt (n + 1 : ℤ) := by
      simp only [wgt, Int.cast_add, Int.cast_natCast, Int.cast_one]
      rw [abs_of_nonneg (by positivity)]; push_cast; linarith
    have hfrac : 2 / wgt (n + 1 : ℤ) * ((n + 1 : ℕ) : ℝ) ≤ 2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (wgt_pos _)]; linarith
    calc 2 / wgt (n + 1 : ℤ) * ‖w (n + 1 : ℤ)‖ * ‖ζ₁ ^ (n + 1) - ζ₂ ^ (n + 1)‖
        ≤ 2 / wgt (n + 1 : ℤ) * ‖w (n + 1 : ℤ)‖ * (((n + 1 : ℕ) : ℝ) * ‖ζ₁ - ζ₂‖) := by
          exact mul_le_mul_of_nonneg_left (hpow (n + 1))
            (mul_nonneg (div_nonneg (by norm_num) (wgt_pos _).le) (norm_nonneg _))
      _ = (2 / wgt (n + 1 : ℤ) * ((n + 1 : ℕ) : ℝ)) * (‖w (n + 1 : ℤ)‖ * ‖ζ₁ - ζ₂‖) := by ring
      _ ≤ 2 * (‖w (n + 1 : ℤ)‖ * ‖ζ₁ - ζ₂‖) :=
          mul_le_mul_of_nonneg_right hfrac (by positivity)
      _ = 2 * ‖w (n + 1 : ℤ)‖ * ‖ζ₁ - ζ₂‖ := by ring
  · rw [tsum_mul_right, tsum_mul_left]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by norm_num)) (norm_nonneg _)
    rw [wseq_norm_eq_tsum]
    have hpos : Summable (fun n : ℕ ↦ ‖w (n + 1 : ℤ)‖) :=
      (wseq_summable w).comp_injective (fun a b h ↦ by omega)
    refine hpos.tsum_le_of_sum_le fun s ↦ ?_
    rw [← Finset.sum_image (f := fun k : ℤ ↦ ‖w k‖) (fun a _ b _ h ↦ by omega)]
    exact (wseq_summable w).sum_le_tsum _ (fun _ _ ↦ norm_nonneg _)

private lemma analyticOnNhd_holoExt (w : WSeq) :
    AnalyticOnNhd ℂ (holoExt w) (ball (0 : ℂ) 1) := by
  let c : ℕ → ℂ := fun n ↦
    match n with
    | 0 => I * w 0
    | m + 1 => ((2 : ℂ) * I / (wgt (m + 1 : ℤ) : ℂ)) * w (m + 1 : ℤ)
  let p : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ c
  have hrad : (1 : ℝ≥0∞) ≤ p.radius := by
    refine p.le_radius_of_bound (2 * ‖w‖) fun n ↦ ?_
    rw [show ‖p n‖ = ‖c n‖ by simp [p]]; simp only [NNReal.coe_one, one_pow, mul_one]
    cases n with
    | zero =>
      simp only [c, norm_mul, Complex.norm_I, one_mul]
      linarith [lp.norm_apply_le_norm one_ne_zero w 0, norm_nonneg w]
    | succ m =>
      simp only [c, norm_mul, norm_div, Complex.norm_ofNat, Complex.norm_I, mul_one,
        Complex.norm_real, Real.norm_of_nonneg (wgt_pos _).le]
      have h1 : 2 / wgt (m + 1 : ℤ) ≤ 2 := div_le_self (by norm_num) (one_le_wgt _)
      have h2 := lp.norm_apply_le_norm one_ne_zero w (m + 1 : ℤ)
      nlinarith [norm_nonneg (w (m + 1 : ℤ))]
  have hfp : HasFPowerSeriesOnBall (holoExt w) p 0 1 := by
    refine ⟨hrad, by norm_num, fun {ζ} hζ ↦ ?_⟩
    rw [Metric.mem_eball, edist_zero_right] at hζ
    have hζ_lt : ‖ζ‖ < 1 := by
      have : ENNReal.ofReal ‖ζ‖ < ENNReal.ofReal 1 := by simpa [ofReal_norm] using hζ
      exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mp this
    have heq : (fun n : ℕ ↦ p n (fun _ ↦ ζ)) = fun n ↦ c n * ζ ^ n := by
      ext n; simp [p, mul_comm]
    rw [heq, zero_add]
    have hs : HasSum (fun n : ℕ ↦ c (n + 1) * ζ ^ (n + 1))
        (holoExt w ζ - ∑ i ∈ Finset.range 1, c i * ζ ^ i) := by
      simpa [Finset.sum_range_one, holoExt, c] using (holoExt_coeff_summable w hζ_lt.le).hasSum
    exact (hasSum_nat_add_iff' 1 (f := fun n ↦ c n * ζ ^ n)).mp hs
  intro ζ hζ
  refine hfp.analyticAt_of_mem ?_
  rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm]
  rw [mem_ball_zero_iff] at hζ
  simpa using (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hζ

private lemma holoExt_exp_I_mul (w : WSeq) (θ : ℝ) :
    holoExt w (Complex.exp (I * (θ : ℂ))) = ev θ (-hilbT w) + I * ev θ w := by
  let f : ℤ → ℂ := fun k ↦
    ((wgt k : ℂ)⁻¹ * ((-hilbT w) k + I * w k)) * Complex.exp (I * (k : ℂ) * (θ : ℂ))
  have hf_eq : ev θ (-hilbT w) + I * ev θ w = ∑' k : ℤ, f k := by
    simp only [ev, ← tsum_mul_left]
    rw [← (ev_term_summable θ (-hilbT w)).tsum_add ((ev_term_summable θ w).mul_left I)]
    congr 1; ext k; simp only [f]; ring
  rw [hf_eq]
  have hf_val : ∀ k : ℤ, f k =
      (if k = 0 then I * w 0 else 0) +
        (if 0 < k then (((2 : ℂ) * I / (wgt k : ℂ)) * w k) *
          Complex.exp (I * (k : ℂ) * (θ : ℂ)) else 0) := fun k ↦ by
    dsimp only [f]
    simp only [lp.coeFn_neg, Pi.neg_apply, hilbT, wseqMk_apply]
    rcases lt_trichotomy k 0 with hk | rfl | hk
    · simp [hk, hk.ne, not_lt.mpr hk.le]
    · simp [wgt]
    · simp [hk, hk.ne']; ring
  have hf_sum : Summable f := by
    have h1 := (ev_term_summable θ (-hilbT w)).add ((ev_term_summable θ w).mul_left I)
    refine h1.congr fun k ↦ ?_; dsimp only [f]; ring
  have h0_sum : Summable (fun k : ℤ ↦ if k = 0 then I * w 0 else 0) :=
    summable_of_ne_finset_zero (s := {0}) fun k hk ↦ by simp [Finset.mem_singleton.not.mp hk]
  have hp_sum : Summable (fun k : ℤ ↦
      if 0 < k then (((2 : ℂ) * I / (wgt k : ℂ)) * w k) *
        Complex.exp (I * (k : ℂ) * (θ : ℂ)) else 0) := by
    have hsub : (fun k : ℤ ↦ if 0 < k then (((2 : ℂ) * I / (wgt k : ℂ)) * w k) *
        Complex.exp (I * (k : ℂ) * (θ : ℂ)) else 0) =
        fun k ↦ f k - (if k = 0 then I * w 0 else 0) := by
      ext k; rw [hf_val k]; ring
    rw [hsub]; exact hf_sum.sub h0_sum
  rw [tsum_congr hf_val, h0_sum.tsum_add hp_sum, tsum_ite_eq]
  rw [holoExt]; congr 1
  symm
  refine tsum_eq_tsum_of_ne_zero_bij (fun n ↦ ((n : ℕ) + 1 : ℤ))
    (fun a b h ↦ Subtype.ext (by
      have : ((a : ℕ) : ℤ) = ((b : ℕ) : ℤ) := by linarith
      exact_mod_cast this)) ?_ ?_
  · intro k hk
    have hk_pos : 0 < k := by
      by_contra hle; simp [hle] at hk
    have hmem : (k - 1).toNat ∈ Function.support (fun n : ℕ ↦
        (((2 : ℂ) * I / (wgt (n + 1 : ℤ) : ℂ)) * w (n + 1 : ℤ)) *
          Complex.exp (I * (θ : ℂ)) ^ (n + 1)) := by
      have hk_eq : (((k - 1).toNat : ℤ) + 1) = k := by omega
      have hne : (((2 : ℂ) * I / (wgt k : ℂ)) * w k) *
          Complex.exp (I * (k : ℂ) * (θ : ℂ)) ≠ 0 := by
        simpa [hk_pos] using hk
      have hexp : Complex.exp (I * (θ : ℂ)) ^ ((k - 1).toNat + 1) =
          Complex.exp (I * (k : ℂ) * (θ : ℂ)) := by
        rw [← Complex.exp_nat_mul]; congr 1
        have hk_c : ((((k - 1).toNat + 1 : ℕ) : ℂ)) = (k : ℂ) := by exact_mod_cast hk_eq
        rw [hk_c]; ring
      simp only [Function.mem_support, ne_eq]
      rw [hk_eq, hexp]; exact hne
    exact ⟨⟨(k - 1).toNat, hmem⟩, by dsimp only; omega⟩
  · intro n
    have hpos : (0 : ℤ) < ((n : ℕ) + 1 : ℤ) := by omega
    simp only [hpos, ↓reduceIte, ← Complex.exp_nat_mul]
    congr 2; push_cast; ring

private noncomputable def wprod : ∀ {m : ℕ}, (Fin m → WSeq) → WSeq
  | 0, _ => wOne
  | _ + 1, f => wmul (f 0) (wprod (fun i ↦ f i.succ))

private lemma norm_wprod_le : ∀ {m : ℕ} (f : Fin m → WSeq), ‖wprod f‖ ≤ ∏ i : Fin m, ‖f i‖
  | 0, _ => by simp [wprod, norm_wOne]
  | _ + 1, f => by
    rw [wprod, Fin.prod_univ_succ]
    exact (norm_wmul_le _ _).trans (mul_le_mul_of_nonneg_left (norm_wprod_le _) (norm_nonneg _))

private lemma isRealSeq_wprod : ∀ {m : ℕ} {f : Fin m → WSeq},
    (∀ i, IsRealSeq (f i)) → IsRealSeq (wprod f)
  | 0, _, _ => isRealSeq_wOne
  | _ + 1, _, hf => (hf 0).wmul (isRealSeq_wprod fun i ↦ hf i.succ)

private lemma ev_wprod (θ : ℝ) : ∀ {m : ℕ} (f : Fin m → WSeq),
    ev θ (wprod f) = ∏ i : Fin m, ev θ (f i)
  | 0, _ => by simp [wprod, ev_wOne]
  | _ + 1, f => by rw [wprod, ev_wmul, ev_wprod θ, Fin.prod_univ_succ]

private lemma norm_wprod_sub_le : ∀ {m : ℕ} {r : ℝ}, 0 ≤ r →
    ∀ {f g : Fin m → WSeq}, (∀ i, ‖f i‖ ≤ r) → (∀ i, ‖g i‖ ≤ r) →
      ‖wprod f - wprod g‖ ≤ (m : ℝ) * r ^ (m - 1) * ‖f - g‖
  | 0, _, _, _, _, _, _ => by simp [wprod]
  | 1, r, _, f, g, _, _ => by
    simp only [wprod, Nat.cast_one, Nat.sub_self, pow_zero, mul_one, one_mul]
    rw [← wmul_sub_left]
    calc ‖wmul (f 0 - g 0) wOne‖ ≤ ‖f 0 - g 0‖ * ‖wOne‖ := norm_wmul_le _ _
      _ = ‖(f - g) 0‖ := by rw [norm_wOne, mul_one]; rfl
      _ ≤ ‖f - g‖ := norm_le_pi_norm (f - g) 0
  | n + 2, r, hr, f, g, hf, hg => by
    let ft : Fin (n + 1) → WSeq := fun i ↦ f i.succ
    let gt : Fin (n + 1) → WSeq := fun i ↦ g i.succ
    have hsplit : wprod f - wprod g =
        wmul (f 0 - g 0) (wprod ft) + wmul (g 0) (wprod ft - wprod gt) := by
      simp only [wprod, wmul_sub_left, wmul_sub_right, ft, gt]; abel
    rw [hsplit]
    have h1 : ‖wmul (f 0 - g 0) (wprod ft)‖ ≤ r ^ (n + 1) * ‖f - g‖ := by
      calc ‖wmul (f 0 - g 0) (wprod ft)‖
          ≤ ‖f 0 - g 0‖ * ‖wprod ft‖ := norm_wmul_le _ _
        _ ≤ ‖f - g‖ * ∏ i : Fin (n + 1), ‖ft i‖ :=
            mul_le_mul (norm_le_pi_norm (f - g) 0) (norm_wprod_le ft)
              (norm_nonneg _) (norm_nonneg _)
        _ ≤ ‖f - g‖ * ∏ _i : Fin (n + 1), r :=
            mul_le_mul_of_nonneg_left
              (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
                (fun i _ ↦ hf i.succ)) (norm_nonneg _)
        _ = r ^ (n + 1) * ‖f - g‖ := by simp [mul_comm]
    have h2 : ‖wmul (g 0) (wprod ft - wprod gt)‖ ≤
        ((n + 1 : ℕ) : ℝ) * r ^ (n + 1) * ‖f - g‖ := by
      have ih := norm_wprod_sub_le hr (f := ft) (g := gt) (fun i ↦ hf i.succ) (fun i ↦ hg i.succ)
      have hfg_t : ‖ft - gt‖ ≤ ‖f - g‖ :=
        (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i ↦ norm_le_pi_norm (f - g) i.succ
      calc ‖wmul (g 0) (wprod ft - wprod gt)‖
          ≤ ‖g 0‖ * ‖wprod ft - wprod gt‖ := norm_wmul_le _ _
        _ ≤ r * (((n + 1 : ℕ) : ℝ) * r ^ n * ‖f - g‖) := by
            refine mul_le_mul (hg 0) (ih.trans ?_) (norm_nonneg _) hr
            exact mul_le_mul_of_nonneg_left hfg_t (by positivity)
        _ = ((n + 1 : ℕ) : ℝ) * r ^ (n + 1) * ‖f - g‖ := by rw [pow_succ]; ring
    calc ‖wmul (f 0 - g 0) (wprod ft) + wmul (g 0) (wprod ft - wprod gt)‖
        ≤ ‖wmul (f 0 - g 0) (wprod ft)‖ + ‖wmul (g 0) (wprod ft - wprod gt)‖ := norm_add_le _ _
      _ ≤ r ^ (n + 1) * ‖f - g‖ + ((n + 1 : ℕ) : ℝ) * r ^ (n + 1) * ‖f - g‖ := add_le_add h1 h2
      _ = ((n + 2 : ℕ) : ℝ) * r ^ (n + 2 - 1) * ‖f - g‖ := by push_cast; ring

/-! ### Part 2: Power-series lift to `WSeq` and Bishop fixed-point disc -/

private lemma multilinear_expand_coord {d : ℕ} :
    ∀ {m : ℕ} (M : ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ Fin d → ℝ) ℝ)
      (v : Fin m → Fin d → ℝ),
      M v = ∑ α : Fin m → Fin d, (∏ i : Fin m, v i (α i)) *
        M (fun i ↦ Pi.single (α i) (1 : ℝ))
  | 0, M, v => by
    rw [Fintype.sum_unique]; simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul]
    congr 1; exact Subsingleton.elim _ _
  | n + 1, M, v => by
    have hv0 : v 0 = ∑ j : Fin d, v 0 j • Pi.single j (1 : ℝ) := by
      ext k; simp [Finset.sum_apply, Pi.single_apply]
    have hupd : v = Function.update v 0 (∑ j : Fin d, v 0 j • Pi.single j (1 : ℝ)) := by
      ext i k; by_cases hi : i = 0
      · subst hi; simp [← hv0]
      · simp [Function.update_of_ne hi]
    change M.toMultilinearMap v = _; conv_lhs => rw [hupd, M.toMultilinearMap.map_update_sum]
    have hterm : ∀ j : Fin d,
        M.toMultilinearMap (Function.update v 0 (v 0 j • Pi.single j (1 : ℝ))) =
          v 0 j * ∑ β : Fin n → Fin d, (∏ i : Fin n, v i.succ (β i)) *
            M (Fin.cons (Pi.single j (1 : ℝ)) fun i ↦ Pi.single (β i) (1 : ℝ)) := fun j ↦ by
      change M (Function.update v 0 (v 0 j • Pi.single j (1 : ℝ))) = _
      rw [M.map_update_smul, smul_eq_mul]
      congr 1
      let Mj : ContinuousMultilinearMap ℝ (fun _ : Fin n ↦ Fin d → ℝ) ℝ :=
        M.curryLeft (Pi.single j (1 : ℝ))
      have hMj_eq : M (Function.update v 0 (Pi.single j (1 : ℝ))) = Mj (fun i ↦ v i.succ) := by
        simp only [Mj, ContinuousMultilinearMap.curryLeft_apply]
        congr 1; ext i; refine Fin.cases ?_ (fun r ↦ ?_) i <;> simp
      rw [hMj_eq, multilinear_expand_coord Mj (fun i ↦ v i.succ)]
      rfl
    simp_rw [hterm, Finset.mul_sum]
    let e : (Fin d × (Fin n → Fin d)) ≃ (Fin (n + 1) → Fin d) :=
      { toFun := fun p ↦ Fin.cons p.1 p.2
        invFun := fun α ↦ (α 0, fun i ↦ α i.succ)
        left_inv := fun ⟨j, β⟩ ↦ by ext <;> simp
        right_inv := fun α ↦ by ext i; refine Fin.cases ?_ (fun r ↦ ?_) i <;> simp }
    rw [← e.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
    simp only [e, Equiv.coe_fn_mk, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    have hcons : (fun i : Fin (n + 1) ↦
          (Pi.single (Fin.cons (α := fun _ ↦ Fin d) j β i) (1 : ℝ) : Fin d → ℝ)) =
        Fin.cons (Pi.single j (1 : ℝ)) (fun i ↦ (Pi.single (β i) (1 : ℝ) : Fin d → ℝ)) := by
      ext i; refine Fin.cases ?_ (fun r ↦ ?_) i <;> simp
    rw [hcons, mul_assoc]

private lemma nat_add_two_le_four_mul_pow (m : ℕ) : (m + 2 : ℝ) ≤ 4 * (3 / 2 : ℝ) ^ m := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [pow_succ]; push_cast
    have h1 : (m : ℝ) + 1 + 2 ≤ (3 / 2 : ℝ) * ((m : ℝ) + 2) := by linarith
    linarith

theorem exists_bishop_disc {p q : ℕ} (hp : 1 ≤ p) {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    {h : (Fin p → ℝ) × (Fin p → ℝ) × (Fin q → ℝ) → (Fin q → ℝ)}
    (hh_an : AnalyticOnNhd ℝ h (ball (0 : (Fin p → ℝ) × (Fin p → ℝ) × (Fin q → ℝ)) r₂))
    (hh0 : h 0 = 0) (hDh0 : fderiv ℝ h 0 = 0) :
    ∃ (φ : ℂ → (Fin (p + q) → ℂ)) (L_φ : ℝ),
      0 ≤ L_φ ∧
      AnalyticOnNhd ℂ φ (ball (0 : ℂ) 1) ∧
      deriv φ 0 ≠ 0 ∧
      (∀ ζ ∈ closedBall (0 : ℂ) 1, φ ζ ∈ ball (0 : Fin (p + q) → ℂ) r₁) ∧
      (∀ ζ₁ ∈ closedBall (0 : ℂ) 1, ∀ ζ₂ ∈ closedBall (0 : ℂ) 1,
        ‖φ ζ₁ - φ ζ₂‖ ≤ L_φ * ‖ζ₁ - ζ₂‖) ∧
      (∀ ζ ∈ sphere (0 : ℂ) 1,
        ∃ t ∈ ball (0 : (Fin p → ℝ) × (Fin p → ℝ) × (Fin q → ℝ)) r₂,
          φ ζ = packCRGraph h t) := by
  let a₀ : Fin p := ⟨0, by omega⟩
  let d2 : ℕ := 2 + q
  let emb : (Fin d2 → ℝ) →L[ℝ] ((Fin p → ℝ) × (Fin p → ℝ) × (Fin q → ℝ)) :=
    (ContinuousLinearMap.pi fun a : Fin p ↦
        if ha : a = a₀ then
          ContinuousLinearMap.proj (R := ℝ) (⟨0, by omega⟩ : Fin d2)
        else 0).prod
      ((ContinuousLinearMap.pi fun a : Fin p ↦
          if ha : a = a₀ then
            ContinuousLinearMap.proj (R := ℝ) (⟨1, by omega⟩ : Fin d2)
          else 0).prod
        (ContinuousLinearMap.pi fun b : Fin q ↦
          ContinuousLinearMap.proj (R := ℝ) (⟨2 + b.1, by omega⟩ : Fin d2)))
  have hemb_norm : ∀ v : Fin d2 → ℝ, ‖emb v‖ ≤ ‖v‖ := fun v ↦ by
    rw [Prod.norm_def, Prod.norm_def, max_le_iff, max_le_iff]
    refine ⟨(pi_norm_le_iff_of_nonneg (norm_nonneg v)).mpr fun a ↦ ?_,
      (pi_norm_le_iff_of_nonneg (norm_nonneg v)).mpr fun a ↦ ?_,
      (pi_norm_le_iff_of_nonneg (norm_nonneg v)).mpr fun b ↦ ?_⟩
    · simp only [emb, ContinuousLinearMap.prod_apply, ContinuousLinearMap.pi_apply]
      split_ifs
      · simpa [Real.norm_eq_abs] using norm_le_pi_norm v (⟨0, by omega⟩ : Fin d2)
      · simp
    · simp only [emb, ContinuousLinearMap.prod_apply, ContinuousLinearMap.pi_apply]
      split_ifs
      · simpa [Real.norm_eq_abs] using norm_le_pi_norm v (⟨1, by omega⟩ : Fin d2)
      · simp
    · simp only [emb, ContinuousLinearMap.prod_apply, ContinuousLinearMap.pi_apply,
        ContinuousLinearMap.proj_apply]
      exact norm_le_pi_norm v _
  let hSlice : (Fin d2 → ℝ) → (Fin q → ℝ) := h ∘ emb
  have hhS_an : AnalyticAt ℝ hSlice 0 := by
    have h0 : emb 0 = 0 := map_zero emb
    exact (hh_an 0 (mem_ball_self hr₂)).comp_of_eq (emb.analyticAt 0) h0
  have hhS0 : hSlice 0 = 0 := by simp [hSlice, hh0]
  have hDhS0 : fderiv ℝ hSlice 0 = 0 := by
    have h0 : emb 0 = 0 := map_zero emb
    have hd0 : HasFDerivAt h (fderiv ℝ h 0) (emb 0) :=
      h0.symm ▸ (hh_an 0 (mem_ball_self hr₂)).differentiableAt.hasFDerivAt
    have hd : HasFDerivAt hSlice ((fderiv ℝ h 0).comp emb) 0 := hd0.comp 0 emb.hasFDerivAt
    rw [hd.fderiv, hDh0, ContinuousLinearMap.zero_comp]
  obtain ⟨p_h, R_h, hp_h⟩ := hhS_an
  have hR_pos : 0 < R_h := hp_h.r_pos
  obtain ⟨ρ_nn, hρ_pos, hρ_ltR⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hR_pos
  let ρ_ser : ℝ := min (ρ_nn : ℝ) r₂
  have hρ_ser_pos : 0 < ρ_ser := lt_min (NNReal.coe_pos.mpr (by exact_mod_cast hρ_pos)) hr₂
  let ρ_ser_nn : ℝ≥0 := ⟨ρ_ser, hρ_ser_pos.le⟩
  have hρ_ser_lt : (ρ_ser_nn : ℝ≥0∞) < p_h.radius := by
    have hle : ρ_ser_nn ≤ ρ_nn := NNReal.coe_le_coe.mp (min_le_left _ _)
    exact (ENNReal.coe_le_coe.mpr hle).trans_lt (hρ_ltR.trans_le hp_h.r_le)
  obtain ⟨C_h, hCh_pos, hCh_bd'⟩ := p_h.norm_mul_pow_le_of_lt_radius hρ_ser_lt
  have hCh_bd : ∀ n : ℕ, ‖p_h n‖ * ρ_ser ^ n ≤ C_h := fun n ↦ hCh_bd' n
  have hph0 : p_h 0 = 0 := by
    ext v; have h0 := hp_h.coeff_zero (fun _ ↦ 0)
    have hv : v = fun _ ↦ 0 := Subsingleton.elim _ _
    rw [hv, h0, hhS0]; rfl
  have hph1 : p_h 1 = 0 := by
    ext v b
    have h1 := hp_h.hasFPowerSeriesAt.fderiv_eq
    have hv : v = ![v 0] := by ext i; fin_cases i; rfl
    have heq := congrArg (fun L : (Fin d2 → ℝ) →L[ℝ] (Fin q → ℝ) ↦ L (v 0) b) h1
    rw [hDhS0] at heq
    rw [hv]
    simpa using heq.symm
  let cCoef (m : ℕ) (b : Fin q) (α : Fin m → Fin d2) : ℝ :=
    p_h m (fun i ↦ Pi.single (α i) (1 : ℝ)) b
  have hcCoef_le : ∀ m b α, |cCoef m b α| ≤ ‖p_h m‖ := fun m b α ↦ by
    calc |cCoef m b α|
        ≤ ‖p_h m (fun i ↦ Pi.single (α i) (1 : ℝ))‖ := by
          simpa [Real.norm_eq_abs] using
            norm_le_pi_norm (p_h m (fun i ↦ Pi.single (α i) (1 : ℝ))) b
      _ ≤ ‖p_h m‖ * ∏ i : Fin m, ‖(Pi.single (α i) (1 : ℝ) : Fin d2 → ℝ)‖ :=
          (p_h m).le_opNorm _
      _ = ‖p_h m‖ := by simp [Pi.norm_single]
  let HTerm (m : ℕ) (w : Fin d2 → WSeq) (b : Fin q) : WSeq :=
    ∑ α : Fin m → Fin d2, (cCoef m b α) • wprod (fun i ↦ w (α i))
  have hHTerm_real : ∀ m {w : Fin d2 → WSeq} (_ : ∀ j, IsRealSeq (w j)) (b : Fin q),
      IsRealSeq (HTerm m w b) := fun m w hw b ↦
    isRealSeq_sum Finset.univ fun α _ ↦ (isRealSeq_wprod fun i ↦ hw (α i)).smul_real _
  have hHTerm_ev : ∀ m (θ : ℝ) {w : Fin d2 → WSeq} (_ : ∀ j, IsRealSeq (w j)) (b : Fin q),
      ev θ (HTerm m w b) = ((p_h m (fun _ ↦ fun j ↦ (ev θ (w j)).re) b : ℝ) : ℂ) := by
    intro m θ w hw b
    let v : Fin d2 → ℝ := fun j ↦ (ev θ (w j)).re
    let pr : (Fin q → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) b
    let Mb : ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ Fin d2 → ℝ) ℝ :=
      pr.compContinuousMultilinearMap (p_h m)
    have hMb := multilinear_expand_coord Mb (fun _ ↦ v)
    change ev θ (HTerm m w b) = ((Mb (fun _ ↦ v) : ℝ) : ℂ)
    rw [hMb, ev_sum, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [ev_smul_real, ev_wprod, Complex.ofReal_mul, Complex.ofReal_prod, mul_comm]
    congr 1
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    exact ev_eq_ofReal_re_of_isRealSeq (hw (α i))
  have hHTerm_norm : ∀ (m : ℕ) {r : ℝ} (_ : 0 ≤ r) {w : Fin d2 → WSeq}
      (_ : ‖w‖ ≤ r) (b : Fin q),
      ‖HTerm m w b‖ ≤ C_h * ((d2 : ℝ) * r / ρ_ser) ^ m := by
    intro m r hr w hw b
    have hcard : (Fintype.card (Fin m → Fin d2) : ℝ) = (d2 : ℝ) ^ m := by
      simp [Fintype.card_fin]
    have h1 : ‖HTerm m w b‖ ≤ ∑ α : Fin m → Fin d2, ‖p_h m‖ * r ^ m := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun α _ ↦ ?_)
      rw [norm_smul, Real.norm_eq_abs]
      refine mul_le_mul (hcCoef_le m b α) ?_ (norm_nonneg _) (norm_nonneg _)
      calc ‖wprod (fun i ↦ w (α i))‖
          ≤ ∏ i : Fin m, ‖w (α i)‖ := norm_wprod_le _
        _ ≤ ∏ _i : Fin m, r := Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
            fun i _ ↦ (norm_le_pi_norm w (α i)).trans hw
        _ = r ^ m := by simp
    calc ‖HTerm m w b‖
        ≤ (d2 : ℝ) ^ m * (‖p_h m‖ * r ^ m) := by
          simpa [Finset.sum_const, nsmul_eq_mul, hcard] using h1
      _ = (‖p_h m‖ * ρ_ser ^ m) * ((d2 : ℝ) * r / ρ_ser) ^ m := by
          rw [div_pow, mul_pow]; field_simp [hρ_ser_pos.ne']
      _ ≤ C_h * ((d2 : ℝ) * r / ρ_ser) ^ m :=
          mul_le_mul_of_nonneg_right (hCh_bd m) (by positivity)
  have hHTerm_lip : ∀ (m : ℕ) {r : ℝ} (_ : 0 ≤ r) {w₁ w₂ : Fin d2 → WSeq}
      (_ : ‖w₁‖ ≤ r) (_ : ‖w₂‖ ≤ r) (b : Fin q),
      ‖HTerm (m + 2) w₁ b - HTerm (m + 2) w₂ b‖ ≤
        C_h * ((d2 : ℝ) / ρ_ser) ^ 2 * ((m + 2 : ℝ) * ((d2 : ℝ) * r / ρ_ser) ^ m) *
          r * ‖w₁ - w₂‖ := by
    intro m r hr w₁ w₂ hw₁ hw₂ b
    have hcard : (Fintype.card (Fin (m + 2) → Fin d2) : ℝ) = (d2 : ℝ) ^ (m + 2) := by
      simp [Fintype.card_fin]
    have hsub : HTerm (m + 2) w₁ b - HTerm (m + 2) w₂ b =
        ∑ α : Fin (m + 2) → Fin d2,
          (cCoef (m + 2) b α) • (wprod (fun i ↦ w₁ (α i)) - wprod (fun i ↦ w₂ (α i))) := by
      simp only [HTerm, ← Finset.sum_sub_distrib, smul_sub]
    rw [hsub]
    have h1 : ‖∑ α : Fin (m + 2) → Fin d2,
        (cCoef (m + 2) b α) • (wprod (fun i ↦ w₁ (α i)) - wprod (fun i ↦ w₂ (α i)))‖ ≤
        ∑ _α : Fin (m + 2) → Fin d2,
          ‖p_h (m + 2)‖ * (((m + 2 : ℕ) : ℝ) * r ^ (m + 1) * ‖w₁ - w₂‖) := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun α _ ↦ ?_)
      rw [norm_smul, Real.norm_eq_abs]
      refine mul_le_mul (hcCoef_le (m + 2) b α) ?_ (norm_nonneg _) (norm_nonneg _)
      have hlip := norm_wprod_sub_le hr (f := fun i ↦ w₁ (α i)) (g := fun i ↦ w₂ (α i))
        (fun i ↦ (norm_le_pi_norm w₁ (α i)).trans hw₁)
        (fun i ↦ (norm_le_pi_norm w₂ (α i)).trans hw₂)
      have hd_le : ‖(fun i ↦ w₁ (α i)) - (fun i ↦ w₂ (α i))‖ ≤ ‖w₁ - w₂‖ :=
        (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i ↦ norm_le_pi_norm (w₁ - w₂) (α i)
      exact hlip.trans (mul_le_mul_of_nonneg_left hd_le (by positivity))
    calc _ ≤ (d2 : ℝ) ^ (m + 2) *
          (‖p_h (m + 2)‖ * (((m + 2 : ℕ) : ℝ) * r ^ (m + 1) * ‖w₁ - w₂‖)) := by
          simpa [Finset.sum_const, nsmul_eq_mul, hcard] using h1
      _ = (‖p_h (m + 2)‖ * ρ_ser ^ (m + 2)) * ((d2 : ℝ) / ρ_ser) ^ 2 *
          ((m + 2 : ℝ) * ((d2 : ℝ) * r / ρ_ser) ^ m) * r * ‖w₁ - w₂‖ := by
          rw [div_pow, div_pow, mul_pow]; push_cast; field_simp [hρ_ser_pos.ne']; ring
      _ ≤ C_h * ((d2 : ℝ) / ρ_ser) ^ 2 * ((m + 2 : ℝ) * ((d2 : ℝ) * r / ρ_ser) ^ m) *
          r * ‖w₁ - w₂‖ := by
          have hnn : 0 ≤ ((d2 : ℝ) / ρ_ser) ^ 2 *
              ((m + 2 : ℝ) * ((d2 : ℝ) * r / ρ_ser) ^ m) * r * ‖w₁ - w₂‖ := by positivity
          have hmul := mul_le_mul_of_nonneg_right (hCh_bd (m + 2)) hnn
          linarith
  let r₀ : ℝ := ρ_ser / (2 * (d2 : ℝ))
  have hd2_pos : (0 : ℝ) < (d2 : ℝ) := by exact_mod_cast (show 0 < d2 by omega)
  have hr₀_pos : 0 < r₀ := div_pos hρ_ser_pos (by positivity)
  have hr₀_lt_ρ : r₀ < ρ_ser := by
    have h2 : (1 : ℝ) < 2 * (d2 : ℝ) := by
      have : (2 : ℝ) ≤ (d2 : ℝ) := by exact_mod_cast (show 2 ≤ d2 by omega)
      linarith
    exact (div_lt_self hρ_ser_pos h2)
  let HMap (w : Fin d2 → WSeq) (b : Fin q) : WSeq := ∑' m : ℕ, HTerm (m + 2) w b
  let M₂ : ℝ := 2 * C_h * ((d2 : ℝ) / ρ_ser) ^ 2
  let L₂ : ℝ := 16 * C_h * ((d2 : ℝ) / ρ_ser) ^ 2
  have hM₂_nn : 0 ≤ M₂ := by positivity
  have hL₂_nn : 0 ≤ L₂ := by positivity
  have hHMap_sum : ∀ {r : ℝ}, 0 ≤ r → r ≤ r₀ → ∀ {w : Fin d2 → WSeq}, ‖w‖ ≤ r → ∀ b : Fin q,
      Summable (fun m : ℕ ↦ HTerm (m + 2) w b) ∧ ‖HMap w b‖ ≤ M₂ * r ^ 2 := by
    intro r hr hrr₀ w hw b
    let s : ℝ := (d2 : ℝ) * r / ρ_ser
    have hs_nn : 0 ≤ s := by positivity
    have hs_le : s ≤ 1 / 2 := by
      dsimp only [s, r₀] at hrr₀ ⊢
      rw [div_le_iff₀ hρ_ser_pos]
      have hmul := mul_le_mul_of_nonneg_left hrr₀ (by positivity : (0 : ℝ) ≤ 2 * (d2 : ℝ))
      rw [mul_div_cancel₀ _ (by positivity)] at hmul
      linarith
    have hgeo : Summable (fun m : ℕ ↦ (C_h * s ^ 2) * (1 / 2 : ℝ) ^ m) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    have hdom : ∀ m : ℕ, ‖HTerm (m + 2) w b‖ ≤ (C_h * s ^ 2) * (1 / 2 : ℝ) ^ m := fun m ↦ by
      refine (hHTerm_norm (m + 2) hr hw b).trans ?_
      change C_h * s ^ (m + 2) ≤ C_h * s ^ 2 * (1 / 2 : ℝ) ^ m
      rw [pow_add, show C_h * (s ^ m * s ^ 2) = (C_h * s ^ 2) * s ^ m by ring]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs_nn hs_le m) (by positivity)
    have hsum_norm : Summable (fun m : ℕ ↦ ‖HTerm (m + 2) w b‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hdom hgeo
    have hsum : Summable (fun m : ℕ ↦ HTerm (m + 2) w b) := Summable.of_norm hsum_norm
    refine ⟨hsum, (norm_tsum_le_tsum_norm hsum_norm).trans ?_⟩
    refine (Summable.tsum_le_tsum hdom hsum_norm hgeo).trans ?_
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    have h1 : (1 - (1 / 2 : ℝ))⁻¹ = 2 := by norm_num
    rw [h1]
    dsimp only [M₂, s]; rw [div_pow, mul_pow, div_pow]; ring_nf; exact le_rfl
  have hHMap_lip : ∀ {r : ℝ}, 0 ≤ r → r ≤ r₀ → ∀ {w₁ w₂ : Fin d2 → WSeq},
      ‖w₁‖ ≤ r → ‖w₂‖ ≤ r → ∀ b : Fin q,
      ‖HMap w₁ b - HMap w₂ b‖ ≤ L₂ * r * ‖w₁ - w₂‖ := by
    intro r hr hrr₀ w₁ w₂ hw₁ hw₂ b
    let s : ℝ := (d2 : ℝ) * r / ρ_ser
    have hs_nn : 0 ≤ s := by positivity
    have hs_le : s ≤ 1 / 2 := by
      dsimp only [s, r₀] at hrr₀ ⊢
      rw [div_le_iff₀ hρ_ser_pos]
      have hmul := mul_le_mul_of_nonneg_left hrr₀ (by positivity : (0 : ℝ) ≤ 2 * (d2 : ℝ))
      rw [mul_div_cancel₀ _ (by positivity)] at hmul
      linarith
    have hs1 := (hHMap_sum hr hrr₀ hw₁ b).1
    have hs2 := (hHMap_sum hr hrr₀ hw₂ b).1
    have hsub : HMap w₁ b - HMap w₂ b = ∑' m : ℕ, (HTerm (m + 2) w₁ b - HTerm (m + 2) w₂ b) :=
      (hs1.tsum_sub hs2).symm
    rw [hsub]
    let K0 : ℝ := 4 * C_h * ((d2 : ℝ) / ρ_ser) ^ 2 * r * ‖w₁ - w₂‖
    have hgeo : Summable (fun m : ℕ ↦ K0 * (3 / 4 : ℝ) ^ m) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    have hdom : ∀ m : ℕ, ‖HTerm (m + 2) w₁ b - HTerm (m + 2) w₂ b‖ ≤ K0 * (3 / 4 : ℝ) ^ m :=
      fun m ↦ by
      refine (hHTerm_lip m hr hw₁ hw₂ b).trans ?_
      have hms : (m + 2 : ℝ) * s ^ m ≤ 4 * (3 / 4 : ℝ) ^ m := by
        calc (m + 2 : ℝ) * s ^ m
            ≤ (4 * (3 / 2 : ℝ) ^ m) * (1 / 2 : ℝ) ^ m :=
              mul_le_mul (nat_add_two_le_four_mul_pow m) (pow_le_pow_left₀ hs_nn hs_le m)
                (by positivity) (by positivity)
          _ = 4 * ((3 / 2 : ℝ) * (1 / 2 : ℝ)) ^ m := by rw [mul_assoc, ← mul_pow]
          _ = 4 * (3 / 4 : ℝ) ^ m := by norm_num
      have hnn : 0 ≤ C_h * ((d2 : ℝ) / ρ_ser) ^ 2 := by positivity
      have hnn2 : 0 ≤ r * ‖w₁ - w₂‖ := by positivity
      change C_h * ((d2 : ℝ) / ρ_ser) ^ 2 * ((m + 2 : ℝ) * s ^ m) * r * ‖w₁ - w₂‖ ≤ _
      calc C_h * ((d2 : ℝ) / ρ_ser) ^ 2 * ((m + 2 : ℝ) * s ^ m) * r * ‖w₁ - w₂‖
          = (C_h * ((d2 : ℝ) / ρ_ser) ^ 2) * ((m + 2 : ℝ) * s ^ m) * (r * ‖w₁ - w₂‖) := by ring
        _ ≤ (C_h * ((d2 : ℝ) / ρ_ser) ^ 2) * (4 * (3 / 4 : ℝ) ^ m) * (r * ‖w₁ - w₂‖) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hms hnn) hnn2
        _ = K0 * (3 / 4 : ℝ) ^ m := by dsimp only [K0]; ring
    have hdiff_norm : Summable (fun m : ℕ ↦ ‖HTerm (m + 2) w₁ b - HTerm (m + 2) w₂ b‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hdom hgeo
    refine (norm_tsum_le_tsum_norm hdiff_norm).trans ?_
    refine (Summable.tsum_le_tsum hdom hdiff_norm hgeo).trans ?_
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    have h1 : (1 - (3 / 4 : ℝ))⁻¹ = 4 := by norm_num
    rw [h1]; dsimp only [K0, L₂]; ring_nf; exact le_rfl
  have hHMap_ev : ∀ {w : Fin d2 → WSeq}, ‖w‖ ≤ r₀ → (∀ j, IsRealSeq (w j)) →
      ∀ (θ : ℝ) (b : Fin q),
        ev θ (HMap w b) = ((hSlice (fun j ↦ (ev θ (w j)).re) b : ℝ) : ℂ) := by
    intro w hw hreal θ b
    let v : Fin d2 → ℝ := fun j ↦ (ev θ (w j)).re
    have hv_norm : ‖v‖ < ρ_ser := by
      calc ‖v‖ ≤ ‖w‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg w)).mpr fun j ↦
              ((Complex.abs_re_le_norm _).trans (norm_ev_le θ (w j))).trans (norm_le_pi_norm w j)
        _ ≤ r₀ := hw
        _ < ρ_ser := hr₀_lt_ρ
    have hv_R : v ∈ Metric.eball (0 : Fin d2 → ℝ) R_h := by
      rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm]
      have h1 : ENNReal.ofReal ‖v‖ < ENNReal.ofReal (ρ_nn : ℝ) :=
        (ENNReal.ofReal_lt_ofReal_iff (NNReal.coe_pos.mpr (by exact_mod_cast hρ_pos))).mpr
          (hv_norm.trans_le (min_le_left _ _))
      rw [ENNReal.ofReal_coe_nnreal] at h1; exact h1.trans hρ_ltR
    have hsum_v : HasSum (fun m : ℕ ↦ p_h m (fun _ ↦ v) b) (hSlice v b) := by
      have hraw := hp_h.hasSum hv_R
      rw [zero_add] at hraw
      have hproj := (ContinuousLinearMap.proj (R := ℝ) b).hasSum hraw
      exact hproj
    have hshift : HasSum (fun m : ℕ ↦ p_h (m + 2) (fun _ ↦ v) b) (hSlice v b) := by
      have h := (hasSum_nat_add_iff' 2 (f := fun m : ℕ ↦ p_h m (fun _ ↦ v) b)).mpr hsum_v
      simpa [Finset.sum_range_succ, hph0, hph1] using h
    rw [ev_tsum θ (hHMap_sum hr₀_pos.le le_rfl hw b).1]
    simp_rw [hHTerm_ev _ θ hreal b]
    exact (Complex.ofRealCLM.hasSum hshift).tsum_eq
  -- Choose `ε > 0` small enough for contraction and domain bounds.
  let ε : ℝ := min (r₀ / 2)
    (min (r₁ / 4) (min (r₂ / 4) (min (1 / (8 * (M₂ + 1))) (1 / (4 * (L₂ + 1))))))
  have hε_pos : 0 < ε := lt_min (by positivity)
    (lt_min (by positivity) (lt_min (by positivity)
      (lt_min (by positivity) (by positivity))))
  have h2ε_r₀ : 2 * ε ≤ r₀ := by
    have hε_le : ε ≤ r₀ / 2 := min_le_left _ _
    linarith
  have h4ε_r₁ : 4 * ε ≤ r₁ := by
    have hε : ε ≤ r₁ / 4 := le_trans (min_le_right _ _) (min_le_left _ _)
    linarith
  have h4ε_r₂ : 4 * ε ≤ r₂ := by
    have hε : ε ≤ r₂ / 4 := le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
      (min_le_left _ _))
    linarith
  have hM₂_ε : M₂ * (2 * ε) ^ 2 ≤ ε / 2 := by
    have hε : ε ≤ 1 / (8 * (M₂ + 1)) :=
      le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
        (le_trans (min_le_right _ _) (min_le_left _ _)))
    have h1 : 8 * (M₂ + 1) * ε ≤ 1 := by
      have := (le_div_iff₀ (by positivity : (0 : ℝ) < 8 * (M₂ + 1))).mp hε
      linarith
    have h2 : 8 * M₂ * ε ≤ 1 := by nlinarith
    nlinarith
  have hL₂_ε : L₂ * (2 * ε) ≤ 1 / 2 := by
    have hε : ε ≤ 1 / (4 * (L₂ + 1)) :=
      le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
        (le_trans (min_le_right _ _) (min_le_right _ _)))
    have h1 : 4 * (L₂ + 1) * ε ≤ 1 := by
      have := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * (L₂ + 1))).mp hε
      linarith
    nlinarith
  let packW (u : Fin q → WSeq) : Fin d2 → WSeq := fun j ↦
    if hj0 : j.1 = 0 then ε • wCos
    else if hj1 : j.1 = 1 then ε • wSin
    else u ⟨j.1 - 2, by omega⟩
  have hpackW_norm : ∀ {u : Fin q → WSeq}, ‖u‖ ≤ 2 * ε → ‖packW u‖ ≤ 2 * ε := fun {u} hu ↦ by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j ↦ ?_
    dsimp only [packW]
    split_ifs
    · rw [norm_smul, Real.norm_of_nonneg hε_pos.le, norm_wCos]; ring_nf; exact le_rfl
    · rw [norm_smul, Real.norm_of_nonneg hε_pos.le, norm_wSin]; ring_nf; exact le_rfl
    · exact (norm_le_pi_norm u _).trans hu
  have hpackW_real : ∀ {u : Fin q → WSeq}, (∀ b, IsRealSeq (u b)) →
      ∀ j, IsRealSeq (packW u j) := fun hu j ↦ by
    dsimp only [packW]
    split_ifs
    · exact isRealSeq_wCos.smul_real ε
    · exact isRealSeq_wSin.smul_real ε
    · exact hu _
  have hpackW_sub : ∀ u₁ u₂ : Fin q → WSeq, ‖packW u₁ - packW u₂‖ ≤ ‖u₁ - u₂‖ := fun u₁ u₂ ↦ by
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j ↦ ?_
    simp only [Pi.sub_apply, packW]
    split_ifs
    · simp
    · simp
    · exact norm_le_pi_norm (u₁ - u₂) _
  let S : Set (Fin q → WSeq) := {u | (∀ b, IsRealSeq (u b)) ∧ ‖u‖ ≤ 2 * ε}
  have hS_closed : IsClosed S := by
    have h1 : IsClosed {u : Fin q → WSeq | ∀ b, IsRealSeq (u b)} := by
      have heq : {u : Fin q → WSeq | ∀ b, IsRealSeq (u b)} =
          ⋂ b : Fin q, (fun u : Fin q → WSeq ↦ u b) ⁻¹' {x : WSeq | IsRealSeq x} := by
        ext u; simp
      rw [heq]; exact isClosed_iInter fun b ↦ isClosed_isRealSeq.preimage (continuous_apply b)
    have h2 : IsClosed {u : Fin q → WSeq | ‖u‖ ≤ 2 * ε} :=
      isClosed_le continuous_norm continuous_const
    exact h1.inter h2
  let T : S → S := fun u ↦ ⟨fun b ↦ -hilbT (HMap (packW u.1) b), by
    refine ⟨fun b ↦ (isRealSeq_tsum (hHMap_sum (by positivity) h2ε_r₀ (hpackW_norm u.2.2) b).1
      fun m ↦ hHTerm_real (m + 2) (hpackW_real u.2.1) b).hilbT.neg, ?_⟩
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun b ↦ ?_
    rw [norm_neg]
    calc ‖hilbT (HMap (packW u.1) b)‖
        ≤ ‖HMap (packW u.1) b‖ := norm_hilbT_le _
      _ ≤ M₂ * (2 * ε) ^ 2 := (hHMap_sum (by positivity) h2ε_r₀ (hpackW_norm u.2.2) b).2
      _ ≤ 2 * ε := by linarith⟩
  have hT_contr : ContractingWith (1 / 2 : ℝ≥0) T := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun u₁ u₂ ↦ ?_⟩
    rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun b ↦ ?_
    simp only [T, Pi.sub_apply, neg_sub_neg]
    rw [← hilbT_sub]
    calc ‖hilbT (HMap (packW u₂.1) b - HMap (packW u₁.1) b)‖
        ≤ ‖HMap (packW u₂.1) b - HMap (packW u₁.1) b‖ := norm_hilbT_le _
      _ ≤ L₂ * (2 * ε) * ‖packW u₂.1 - packW u₁.1‖ :=
          hHMap_lip (by positivity) h2ε_r₀ (hpackW_norm u₂.2.2) (hpackW_norm u₁.2.2) b
      _ ≤ (1 / 2 : ℝ) * ‖u₁.1 - u₂.1‖ := by
          rw [norm_sub_rev u₁.1 u₂.1]
          exact mul_le_mul hL₂_ε (hpackW_sub u₂.1 u₁.1) (norm_nonneg _) (by norm_num)
      _ = ((1 / 2 : ℝ≥0) : ℝ) * ‖u₁.1 - u₂.1‖ := by norm_num
  let u0S : S := ⟨0, fun _ ↦ isRealSeq_zero, by rw [norm_zero]; positivity⟩
  obtain ⟨uStarS, huStar_fix, _, _⟩ :=
    @ContractingWith.exists_fixedPoint S _ (1 / 2 : ℝ≥0) T hS_closed.completeSpace_coe
      hT_contr u0S (edist_ne_top _ _)
  let uStar : Fin q → WSeq := uStarS.1
  let wStar : Fin q → WSeq := fun b ↦ HMap (packW uStar) b
  have huStar_eq : ∀ b : Fin q, uStar b = -hilbT (wStar b) := fun b ↦
    (congrArg (fun s : S ↦ s.1 b) huStar_fix).symm
  have hwStar_norm : ∀ b : Fin q, ‖wStar b‖ ≤ ε / 2 := fun b ↦
    (hHMap_sum (by positivity) h2ε_r₀ (hpackW_norm uStarS.2.2) b).2.trans hM₂_ε
  let φ : ℂ → (Fin (p + q) → ℂ) := fun ζ ↦
    Fin.addCases (fun a : Fin p ↦ if a = a₀ then (ε : ℂ) * ζ else 0)
      (fun b : Fin q ↦ holoExt (wStar b) ζ)
  have hφ_an : AnalyticOnNhd ℂ φ (ball (0 : ℂ) 1) := fun ζ hζ ↦
    analyticAt_pi_iff.mpr fun k ↦ by
      refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) k
      · by_cases ha : a = a₀
        · simp only [Fin.addCases_left, ha, ↓reduceIte]
          exact analyticAt_const.mul analyticAt_id
        · simp only [Fin.addCases_left, ha, ↓reduceIte]; exact analyticAt_const
      · simp only [Fin.addCases_right]
        exact analyticOnNhd_holoExt (wStar b) ζ hζ
  refine ⟨φ, ε, hε_pos.le, hφ_an, ?_, ?_, ?_, ?_⟩
  · intro hderiv0
    have hcomp : deriv (fun ζ ↦ φ ζ (Fin.castAdd q a₀)) 0 = 0 := by
      let pr₀ : (Fin (p + q) → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj (R := ℂ) (Fin.castAdd q a₀)
      have hd := pr₀.hasFDerivAt.comp_hasDerivAt 0
        (hφ_an 0 (mem_ball_self zero_lt_one)).differentiableAt.hasDerivAt
      rw [hderiv0, map_zero] at hd
      exact hd.deriv
    have hlin : (fun ζ : ℂ ↦ φ ζ (Fin.castAdd q a₀)) = fun ζ ↦ (ε : ℂ) * ζ := by
      ext ζ; simp [φ]
    rw [hlin] at hcomp
    have hε0 : (ε : ℂ) = 0 := by simpa using hcomp
    exact hε_pos.ne' (Complex.ofReal_eq_zero.mp hε0)
  · intro ζ hζ
    rw [mem_closedBall_zero_iff] at hζ
    rw [mem_ball_zero_iff]
    have hle : ‖φ ζ‖ ≤ ε := by
      refine (pi_norm_le_iff_of_nonneg hε_pos.le).mpr fun k ↦ ?_
      refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) k
      · simp only [φ, Fin.addCases_left]
        split_ifs
        · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hε_pos.le]
          exact mul_le_of_le_one_right hε_pos.le hζ
        · simp [hε_pos.le]
      · simp only [φ, Fin.addCases_right]
        exact (norm_holoExt_le (wStar b) hζ).trans (by linarith [hwStar_norm b])
    linarith
  · intro ζ₁ hζ₁ ζ₂ hζ₂
    rw [mem_closedBall_zero_iff] at hζ₁ hζ₂
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun k ↦ ?_
    refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) k
    · simp only [Pi.sub_apply, φ, Fin.addCases_left]
      split_ifs
      · rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hε_pos.le]
      · rw [sub_self, norm_zero]; positivity
    · simp only [Pi.sub_apply, φ, Fin.addCases_right]
      exact (holoExt_lipschitz (wStar b) hζ₁ hζ₂).trans
        (mul_le_mul_of_nonneg_right (by linarith [hwStar_norm b]) (norm_nonneg _))
  · intro ζ hζ
    rw [mem_sphere_zero_iff_norm] at hζ
    let θ : ℝ := Complex.arg ζ
    have hζ_eq : ζ = Complex.exp (I * (θ : ℂ)) := by
      have h := Complex.norm_mul_exp_arg_mul_I ζ
      rw [hζ, Complex.ofReal_one, one_mul] at h
      simpa [θ, mul_comm] using h.symm
    let v : Fin d2 → ℝ := fun j ↦ (ev θ (packW uStar j)).re
    refine ⟨emb v, ?_, ?_⟩
    · rw [mem_ball_zero_iff]
      have hv_le : ‖v‖ ≤ 2 * ε := by
        refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j ↦ ?_
        exact ((Complex.abs_re_le_norm _).trans (norm_ev_le θ _)).trans
          ((norm_le_pi_norm _ j).trans (hpackW_norm uStarS.2.2))
      exact (hemb_norm v).trans_lt (hv_le.trans_lt (by linarith))
    · ext k
      rw [hζ_eq]
      refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) k
      · rw [packCRGraph_castAdd]
        simp only [φ, Fin.addCases_left, emb, ContinuousLinearMap.prod_apply,
          ContinuousLinearMap.pi_apply]
        by_cases ha : a = a₀
        · subst ha
          simp only [↓reduceIte, ↓reduceDIte, ContinuousLinearMap.proj_apply]
          have hv0 : v ⟨0, by omega⟩ = ε * Real.cos θ := by
            have hp0 : packW uStar ⟨0, by omega⟩ = ε • wCos := by simp [packW]
            change (ev θ (packW uStar ⟨0, by omega⟩)).re = _
            rw [hp0, ev_smul_real, ev_wCos, ← Complex.ofReal_mul, Complex.ofReal_re]
          have hv1 : v ⟨1, by omega⟩ = ε * Real.sin θ := by
            have hp1 : packW uStar ⟨1, by omega⟩ = ε • wSin := by simp [packW]
            change (ev θ (packW uStar ⟨1, by omega⟩)).re = _
            rw [hp1, ev_smul_real, ev_wSin, ← Complex.ofReal_mul, Complex.ofReal_re]
          rw [hv0, hv1, show I * (θ : ℂ) = (θ : ℂ) * I by ring, Complex.exp_mul_I]
          push_cast; ring
        · simp [ha]
      · rw [packCRGraph_natAdd]
        simp only [φ, Fin.addCases_right]
        rw [holoExt_exp_I_mul, ← huStar_eq b]
        have hre_u : ev θ (uStar b) = ((v ⟨2 + b.1, by omega⟩ : ℝ) : ℂ) := by
          have hpack_b : packW uStar ⟨2 + b.1, by omega⟩ = uStar b := by
            dsimp only [packW]; split_ifs with h0 h1
            · omega
            · omega
            · congr 1; exact Fin.ext (by dsimp only; omega)
          rw [← hpack_b]
          exact ev_eq_ofReal_re_of_isRealSeq (hpackW_real uStarS.2.1 _)
        have hw_ev : ev θ (wStar b) = ((hSlice v b : ℝ) : ℂ) :=
          hHMap_ev ((hpackW_norm uStarS.2.2).trans h2ε_r₀) (hpackW_real uStarS.2.1) θ b
        have hemb_b : (emb v).2.2 b = v ⟨2 + b.1, by omega⟩ := by
          simp [emb]
        rw [hre_u, hw_ev, hemb_b]; rfl


end

end Complex
