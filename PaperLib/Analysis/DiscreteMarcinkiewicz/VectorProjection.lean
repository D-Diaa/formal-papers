module

public import PaperLib.Analysis.DiscreteMarcinkiewicz.CircularMetric
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# Hilbert-Space-Valued 1D Interval Projections and Vector-Valued Riesz Inequality on `ZMod N`

Derives uniform $L^p$ bounds ($1 < p < \infty$, independent of modulus $N \ge 1$ and Hilbert space
$E$) on $\mathbb{Z}/N\mathbb{Z}$ from the Coifman–Weiss Calderón–Zygmund theorem
(`PaperLib.CoifmanWeiss.eLpNorm_le_of_quasiHormander` and
`PaperLib.CoifmanWeiss.eLpNorm_le_of_adjoint_quasiHormander`) applied to `ZMod.discreteCauchyCLM`,
obtaining:

1. A general uniform Coifman–Weiss $L^p$ wrapper `ZMod.czZModConst` and
   `ZMod.lpSumNorm_le_of_quasiHormander` valid for all $1 < p < \infty$ (interpolating $1 < p < 2$,
   direct $L^2$ at $p = 2$, and adjoint duality for $2 < p < \infty$), plus the discrete Young
   inequality `ZMod.lpSumNorm_cyclicConvVec_le_mul`.
2. Uniform $L^p$ boundedness of the discrete Cauchy operator `ZMod.discreteCauchy_lp_bound` with
   explicit constant `ZMod.cauchyLpConst p` independent of $N$ and $E$.
3. Uniform $L^p$ boundedness of Fourier interval projections `ZMod.intervalProj_lp_bound` with
   explicit constant `ZMod.intervalProjConst p = 1 + 2 * cauchyLpConst p`.
4. The vector-valued Riesz / Carleson inequality `ZMod.intervalProj_vector_lp_bound` for arbitrary
   finite families of intervals `[a j, b j]` and functions `f : ι → ZMod N → E`.

## Main declarations

* `ZMod.eLpNorm_count_eq_rpow_sum`: exact identification of `eLpNorm` on `(ZMod N, Measure.count)`
  with finite $L^p$ sums `(∑ x, ‖f x‖ ^ p) ^ (1 / p)`.
* `ZMod.lpSumNorm_add_le`, `ZMod.lpSumNorm_sub_le`, `ZMod.lpSumNorm_finset_sum_le`,
  `ZMod.lpSumNorm_smul`, `ZMod.lpSumNorm_cyclicTranslate`, `ZMod.lpSumNorm_freqModulate`,
  `ZMod.lpSumNorm_cyclicConvVec_le_mul`: discrete $L^p$ norm inequalities, translation and
  modulation isometries, and Young's convolution inequality.
* `ZMod.czZModConst`, `ZMod.czZModConst_two`, `ZMod.czZModConst_nonneg`, `ZMod.czZModConst_pos`,
  `ZMod.lpSumNorm_le_of_quasiHormander`: unified $1 < p < \infty$ Coifman–Weiss bound on `ZMod N`.
* `ZMod.cauchyLpConst`, `ZMod.cauchyLpConst_two`, `ZMod.discreteCauchy_lp_bound`: uniform
  Hilbert-space-valued $L^p$ bound for `cyclicConvVec (discreteCauchyKernel N)`.
* `ZMod.intervalProjConst`, `ZMod.intervalProjConst_two`, `ZMod.intervalProjConst_pos`,
  `ZMod.intervalProj_lp_bound`, `ZMod.intervalProj_vector_lp_bound`: uniform 1D interval
  projection and vector-valued Riesz/Carleson inequalities on `ZMod N`.
-/

public section

open scoped BigOperators ENNReal InnerProductSpace ZMod
open PaperLib.CoifmanWeiss MeasureTheory

namespace ZMod

/-! ### 1. Finite-Sum `L^p` Bridge and Discrete Young Inequality on `ZMod N` -/

section LpBridge

variable {N : ℕ} [NeZero N] {E : Type*} [NormedAddCommGroup E]

/-- On `ZMod N` with `Measure.count`, `eLpNorm f (ofReal p) Measure.count` equals
`ENNReal.ofReal ((∑ x, ‖f x‖ ^ p) ^ (1 / p))` for every `p > 0`. -/
theorem eLpNorm_count_eq_rpow_sum {p : ℝ} (hp : 0 < p) (f : ZMod N → E) :
    eLpNorm f (ENNReal.ofReal p) (Measure.count : Measure (ZMod N)) =
      ENNReal.ofReal ((∑ x : ZMod N, ‖f x‖ ^ p) ^ (1 / p)) := by
  have hmeas : AEStronglyMeasurable f (Measure.count : Measure (ZMod N)) :=
    (memLp_count f (ENNReal.ofReal p)).aestronglyMeasurable
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 ENNReal.ofReal_ne_top hmeas,
    ENNReal.toReal_ofReal hp.le, lintegral_count, tsum_fintype]
  have hsum : ∑ x : ZMod N, ‖f x‖ₑ ^ p = ENNReal.ofReal (∑ x : ZMod N, ‖f x‖ ^ p) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun x _ ↦ Real.rpow_nonneg (norm_nonneg (f x)) p]
    exact Finset.sum_congr rfl fun x _ ↦ by
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg (f x)) hp.le]
  rw [hsum, ENNReal.ofReal_rpow_of_nonneg
    (Finset.sum_nonneg fun x _ ↦ Real.rpow_nonneg (norm_nonneg (f x)) p) (by positivity)]

/-- Finite-sum Minkowski inequality on `ZMod N` for `1 ≤ p`. -/
theorem lpSumNorm_add_le {p : ℝ} (hp : 1 ≤ p) (f g : ZMod N → E) :
    (∑ x : ZMod N, ‖f x + g x‖ ^ p) ^ (1 / p) ≤
      (∑ x : ZMod N, ‖f x‖ ^ p) ^ (1 / p) + (∑ x : ZMod N, ‖g x‖ ^ p) ^ (1 / p) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have h1p : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp
  have htri := eLpNorm_add_le (f := f) (g := g) (μ := (Measure.count : Measure (ZMod N))) h1p
  have hadd : (f + g) = fun x ↦ f x + g x := rfl
  rw [hadd, eLpNorm_count_eq_rpow_sum hp0, eLpNorm_count_eq_rpow_sum hp0,
    eLpNorm_count_eq_rpow_sum hp0] at htri
  have hnnf : 0 ≤ (∑ x : ZMod N, ‖f x‖ ^ p) ^ (1 / p) :=
    Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) p) _
  have hnng : 0 ≤ (∑ x : ZMod N, ‖g x‖ ^ p) ^ (1 / p) :=
    Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) p) _
  rw [← ENNReal.ofReal_add hnnf hnng] at htri
  exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg hnnf hnng)).mp htri

/-- Finite-sum triangle inequality for differences on `ZMod N` for `1 ≤ p`. -/
theorem lpSumNorm_sub_le {p : ℝ} (hp : 1 ≤ p) (f g : ZMod N → E) :
    (∑ x : ZMod N, ‖f x - g x‖ ^ p) ^ (1 / p) ≤
      (∑ x : ZMod N, ‖f x‖ ^ p) ^ (1 / p) + (∑ x : ZMod N, ‖g x‖ ^ p) ^ (1 / p) := by
  simpa [sub_eq_add_neg, norm_neg] using lpSumNorm_add_le hp f (-g)

/-- Finite-sum Minkowski inequality for finite `Finset` sums on `ZMod N` for `1 ≤ p`. -/
theorem lpSumNorm_finset_sum_le {ι : Type*} (s : Finset ι) {p : ℝ} (hp : 1 ≤ p)
    (g : ι → ZMod N → E) :
    (∑ x : ZMod N, ‖∑ i ∈ s, g i x‖ ^ p) ^ (1 / p) ≤
      ∑ i ∈ s, (∑ x : ZMod N, ‖g i x‖ ^ p) ^ (1 / p) := by
  classical
  induction s using Finset.induction with
  | empty =>
    have hp0 : 0 < p := zero_lt_one.trans_le hp
    simp [Real.zero_rpow hp0.ne', Real.zero_rpow (inv_ne_zero hp0.ne')]
  | insert a t ha ih =>
    simp only [Finset.sum_insert ha]
    exact (lpSumNorm_add_le hp (g a) (fun x ↦ ∑ i ∈ t, g i x)).trans (add_le_add le_rfl ih)

private lemma lpSumNorm_mono {F : Type*} [NormedAddCommGroup F] {p : ℝ} (hp : 0 < p)
    {f : ZMod N → E} {g : ZMod N → F} (h : ∀ x : ZMod N, ‖f x‖ ≤ ‖g x‖) :
    (∑ x : ZMod N, ‖f x‖ ^ p) ^ (1 / p) ≤ (∑ x : ZMod N, ‖g x‖ ^ p) ^ (1 / p) :=
  Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) p)
    (Finset.sum_le_sum fun x _ ↦ Real.rpow_le_rpow (norm_nonneg _) (h x) hp.le) (by positivity)

/-- Scalar homogeneity of finite $L^p$ sums on `ZMod N` (`0 < p`). -/
theorem lpSumNorm_smul [NormedSpace ℂ E] {p : ℝ} (hp : 0 < p) (c : ℂ) (f : ZMod N → E) :
    (∑ x : ZMod N, ‖c • f x‖ ^ p) ^ (1 / p) =
      ‖c‖ * (∑ x : ZMod N, ‖f x‖ ^ p) ^ (1 / p) := by
  have hsum : ∑ x : ZMod N, ‖c • f x‖ ^ p = ‖c‖ ^ p * ∑ x : ZMod N, ‖f x‖ ^ p := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ ↦ by
      rw [norm_smul, Real.mul_rpow (norm_nonneg c) (norm_nonneg (f x))]
  rw [hsum, Real.mul_rpow (Real.rpow_nonneg (norm_nonneg c) p)
    (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) p),
    ← Real.rpow_mul (norm_nonneg c), mul_one_div_cancel hp.ne', Real.rpow_one]

/-- Cyclic translation preserves finite $L^p$ sums on `ZMod N`. -/
theorem lpSumNorm_cyclicTranslate (m : ZMod N) (p : ℝ) (f : ZMod N → E) :
    (∑ x : ZMod N, ‖cyclicTranslate m f x‖ ^ p) ^ (1 / p) =
      (∑ x : ZMod N, ‖f x‖ ^ p) ^ (1 / p) := by
  congr 1
  exact Fintype.sum_equiv (Equiv.subRight m) _ _ fun x ↦ by simp [cyclicTranslate_apply]

/-- Frequency modulation preserves finite $L^p$ sums on `ZMod N`. -/
theorem lpSumNorm_freqModulate [NormedSpace ℂ E] (m : ZMod N) (p : ℝ) (f : ZMod N → E) :
    (∑ x : ZMod N, ‖freqModulate m f x‖ ^ p) ^ (1 / p) =
      (∑ x : ZMod N, ‖f x‖ ^ p) ^ (1 / p) := by
  congr 1
  exact Finset.sum_congr rfl fun x _ ↦ by
    rw [freqModulate_apply, norm_smul, (stdAddChar (N := N)).norm_apply, one_mul]

/-- Discrete Young's inequality on `ZMod N`: for `1 ≤ p` and any kernel `K : ZMod N → ℂ`,
`‖K * f‖_{L^p} ≤ (∑ u, ‖K u‖) * ‖f‖_{L^p}`. -/
theorem lpSumNorm_cyclicConvVec_le_mul [NormedSpace ℂ E] {p : ℝ} (hp : 1 ≤ p)
    (K : ZMod N → ℂ) (f : ZMod N → E) :
    (∑ x : ZMod N, ‖cyclicConvVec K f x‖ ^ p) ^ (1 / p) ≤
      (∑ u : ZMod N, ‖K u‖) * (∑ x : ZMod N, ‖f x‖ ^ p) ^ (1 / p) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have heq : ∀ x : ZMod N, cyclicConvVec K f x = ∑ u : ZMod N, K u • cyclicTranslate u f x :=
    fun x ↦ by
      rw [cyclicConvVec_apply_sub]
      exact Finset.sum_congr rfl fun u _ ↦ by rw [cyclicTranslate_apply]
  simp_rw [heq]
  calc (∑ x : ZMod N, ‖∑ u : ZMod N, K u • cyclicTranslate u f x‖ ^ p) ^ (1 / p)
    _ ≤ ∑ u : ZMod N, (∑ x : ZMod N, ‖K u • cyclicTranslate u f x‖ ^ p) ^ (1 / p) :=
        lpSumNorm_finset_sum_le Finset.univ hp fun u x ↦ K u • cyclicTranslate u f x
    _ = ∑ u : ZMod N, ‖K u‖ * (∑ x : ZMod N, ‖f x‖ ^ p) ^ (1 / p) :=
        Finset.sum_congr rfl fun u _ ↦ by
          rw [lpSumNorm_smul hp0, lpSumNorm_cyclicTranslate]
    _ = (∑ u : ZMod N, ‖K u‖) * (∑ x : ZMod N, ‖f x‖ ^ p) ^ (1 / p) := (Finset.sum_mul ..).symm

end LpBridge

/-! ### 2. Unified Coifman–Weiss `L^p` Constant and Operator Bound on `ZMod N` -/

section CoifmanWeissZMod

/-- Explicit uniform Coifman–Weiss $L^p$ constant on `(ZMod N, circDist N, Measure.count)`
(`K = 1`, `C_d = 3`, `α = 2`) for an operator with $L^2$ norm `≤ A` and Hörmander constant `B`. -/
noncomputable def czZModConst (A B p : ℝ) : ℝ :=
  if p < 2 then
    marcinkiewiczConst p *
      (weakOneOneConst 1 3 2 * (A + B)) ^ (1 - (2 - 2 / p)) * A ^ (2 - 2 / p)
  else if p = 2 then A
  else
    marcinkiewiczConst (p / (p - 1)) *
      (weakOneOneConst 1 3 2 * (A + B)) ^ (1 - 2 / p) * A ^ (2 / p)

/-- Definitional formula for `ZMod.czZModConst`. -/
theorem czZModConst_def (A B p : ℝ) :
    czZModConst A B p =
      if p < 2 then
        marcinkiewiczConst p *
          (weakOneOneConst 1 3 2 * (A + B)) ^ (1 - (2 - 2 / p)) * A ^ (2 - 2 / p)
      else if p = 2 then A
      else
        marcinkiewiczConst (p / (p - 1)) *
          (weakOneOneConst 1 3 2 * (A + B)) ^ (1 - 2 / p) * A ^ (2 / p) := by rfl

/-- At `p = 2`, `czZModConst A B 2` reduces to the $L^2$ operator norm bound `A`. -/
@[simp]
theorem czZModConst_two (A B : ℝ) : czZModConst A B 2 = A := by
  simp [czZModConst_def]

/-- Nonnegativity of `czZModConst A B p` for `0 ≤ A`, `0 ≤ B`, and `1 < p`. -/
theorem czZModConst_nonneg {A B p : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hp : 1 < p) :
    0 ≤ czZModConst A B p := by
  rw [czZModConst_def]
  have hw := (weakOneOneConst_pos (K := 1) (C_d := 3) (α := 2) (by norm_num)).le
  split_ifs with h1 h2
  · exact mul_nonneg (mul_nonneg (marcinkiewiczConst_pos hp h1).le
      (Real.rpow_nonneg (mul_nonneg hw (add_nonneg hA hB)) _)) (Real.rpow_nonneg hA _)
  · exact hA
  · have h2p : 2 < p := lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h2)
    have hq1 : 1 < p / (p - 1) := by rw [one_lt_div (by linarith)]; linarith
    have hq2 : p / (p - 1) < 2 := by rw [div_lt_iff₀ (by linarith)]; linarith
    exact mul_nonneg (mul_nonneg (marcinkiewiczConst_pos hq1 hq2).le
      (Real.rpow_nonneg (mul_nonneg hw (add_nonneg hA hB)) _)) (Real.rpow_nonneg hA _)

/-- Strict positivity of `czZModConst A B p` for `0 < A`, `0 ≤ B`, and `1 < p`. -/
theorem czZModConst_pos {A B p : ℝ} (hA : 0 < A) (hB : 0 ≤ B) (hp : 1 < p) :
    0 < czZModConst A B p := by
  rw [czZModConst_def]
  have hw := weakOneOneConst_pos (K := 1) (C_d := 3) (α := 2) (by norm_num)
  split_ifs with h1 h2
  · exact mul_pos (mul_pos (marcinkiewiczConst_pos hp h1)
      (Real.rpow_pos_of_pos (mul_pos hw (by linarith)) _)) (Real.rpow_pos_of_pos hA _)
  · exact hA
  · have h2p : 2 < p := lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h2)
    have hq1 : 1 < p / (p - 1) := by rw [one_lt_div (by linarith)]; linarith
    have hq2 : p / (p - 1) < 2 := by rw [div_lt_iff₀ (by linarith)]; linarith
    exact mul_pos (mul_pos (marcinkiewiczConst_pos hq1 hq2)
      (Real.rpow_pos_of_pos (mul_pos hw (by linarith)) _)) (Real.rpow_pos_of_pos hA _)

/-- Unified Calderón–Zygmund $L^p$ bound on `ZMod N` for all $1 < p < \infty$: if `T` has
`‖T‖ ≤ A` and both `T` and `adjoint T` satisfy `HasOffSupportKernel` and `SatisfiesQuasiHormander`
at `α = 2` with constant `B`, then `‖T f‖_{L^p} ≤ czZModConst A B p * ‖f‖_{L^p}`. -/
theorem lpSumNorm_le_of_quasiHormander {N : ℕ} [NeZero N] {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {A B p : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hp : 1 < p)
    {T : Lp E 2 (Measure.count : Measure (ZMod N)) →L[ℂ]
      Lp F 2 (Measure.count : Measure (ZMod N))}
    {K_op : ZMod N → ZMod N → E →L[ℂ] F} {K_adj : ZMod N → ZMod N → F →L[ℂ] E}
    (hT : ‖T‖ ≤ A)
    (hK : HasOffSupportKernel (circDist N) Measure.count 2 T K_op)
    (hH : SatisfiesQuasiHormander (circDist N) Measure.count 2 B K_op)
    (hK_adj : HasOffSupportKernel (circDist N) Measure.count 2
      (ContinuousLinearMap.adjoint T) K_adj)
    (hH_adj : SatisfiesQuasiHormander (circDist N) Measure.count 2 B K_adj)
    (f : ZMod N → E) :
    (∑ x : ZMod N, ‖(T ((memLp_count f 2).toLp f)) x‖ ^ p) ^ (1 / p) ≤
      czZModConst A B p * (∑ x : ZMod N, ‖f x‖ ^ p) ^ (1 / p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hd := isDoublingQuasiMetricMeasure_circDist N
  have hw := (weakOneOneConst_pos (K := 1) (C_d := 3) (α := 2) (by norm_num)).le
  set f2 : Lp E 2 (Measure.count : Measure (ZMod N)) := (memLp_count f 2).toLp f
  have hf_eq : ∀ x : ZMod N, f2 x = f x := Measure.ae_count_iff.mp (memLp_count f 2).coeFn_toLp
  have hsum_f : (∑ x : ZMod N, ‖f2 x‖ ^ p) ^ (1 / p) = (∑ x : ZMod N, ‖f x‖ ^ p) ^ (1 / p) := by
    congr 1; exact Finset.sum_congr rfl fun x _ ↦ by rw [hf_eq x]
  have hnn_f : 0 ≤ (∑ x : ZMod N, ‖f x‖ ^ p) ^ (1 / p) :=
    Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) p) _
  have hconst_mul : ∀ {C : ℝ}, 0 ≤ C →
      eLpNorm (T f2) (ENNReal.ofReal p) Measure.count ≤
        ENNReal.ofReal C * eLpNorm f2 (ENNReal.ofReal p) Measure.count →
      (∑ x : ZMod N, ‖(T f2) x‖ ^ p) ^ (1 / p) ≤ C * (∑ x : ZMod N, ‖f x‖ ^ p) ^ (1 / p) := by
    intro C hC hle
    rw [eLpNorm_count_eq_rpow_sum hp0, eLpNorm_count_eq_rpow_sum hp0, hsum_f,
      ← ENNReal.ofReal_mul hC] at hle
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC hnn_f)).mp hle
  rcases lt_trichotomy p 2 with hp_lt | rfl | hp_gt
  · have he := eLpNorm_le_of_quasiHormander hd hK hH hp hp_lt f2
    have hexp1 : 0 ≤ 1 - (2 - 2 / p) := by
      have : 2 / p > 1 := (one_lt_div hp0).mpr hp_lt; linarith
    have hexp2 : 0 ≤ 2 - 2 / p := by
      have : 2 / p < 2 := (div_lt_iff₀ hp0).mpr (by linarith); linarith
    have hc_le :
        marcinkiewiczConst p *
          (weakOneOneConst 1 3 2 * (‖T‖ + B)) ^ (1 - (2 - 2 / p)) * ‖T‖ ^ (2 - 2 / p) ≤
        czZModConst A B p := by
      rw [czZModConst_def]; simp only [hp_lt, ↓reduceIte]
      refine mul_le_mul (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
        (mul_nonneg hw (add_nonneg (norm_nonneg T) hB))
        (mul_le_mul_of_nonneg_left (add_le_add hT le_rfl) hw) hexp1)
        (marcinkiewiczConst_pos hp hp_lt).le)
        (Real.rpow_le_rpow (norm_nonneg T) hT hexp2) (Real.rpow_nonneg (norm_nonneg T) _) ?_
      exact mul_nonneg (marcinkiewiczConst_pos hp hp_lt).le
        (Real.rpow_nonneg (mul_nonneg hw (add_nonneg hA hB)) _)
    exact hconst_mul (czZModConst_nonneg hA hB hp)
      (he.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal hc_le) _))
  · rw [czZModConst_def]; simp only [lt_irrefl, ↓reduceIte]
    have hsq : ‖T f2‖ ^ 2 ≤ (A * ‖f2‖) ^ 2 := by
      have h1 : ‖T f2‖ ≤ A * ‖f2‖ :=
        (T.le_opNorm f2).trans (mul_le_mul_of_nonneg_right hT (norm_nonneg _))
      exact sq_le_sq' (by linarith [norm_nonneg (T f2), mul_nonneg hA (norm_nonneg f2)]) h1
    rw [lpTwo_norm_sq_eq_sum, mul_pow, lpTwo_norm_sq_eq_sum] at hsq
    have hnn1 : 0 ≤ ∑ x : ZMod N, ‖(T f2) x‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hnn2 : 0 ≤ ∑ x : ZMod N, ‖f x‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hf2_eq : ∑ x : ZMod N, ‖f2 x‖ ^ 2 = ∑ x : ZMod N, ‖f x‖ ^ 2 :=
      Finset.sum_congr rfl fun x _ ↦ by rw [hf_eq x]
    rw [hf2_eq] at hsq
    have hrpow : ∀ s : ℝ, 0 ≤ s → s ^ (1 / (2 : ℝ)) = Real.sqrt s := fun s _ ↦ by
      rw [Real.sqrt_eq_rpow]
    have h2 : ∀ x : ZMod N, (‖(T f2) x‖ ^ (2 : ℝ)) = ‖(T f2) x‖ ^ 2 := fun _ ↦ Real.rpow_two _
    have h2' : ∀ x : ZMod N, (‖f x‖ ^ (2 : ℝ)) = ‖f x‖ ^ 2 := fun _ ↦ Real.rpow_two _
    simp_rw [h2, h2']
    rw [hrpow _ hnn1, hrpow _ hnn2]
    exact le_of_sq_le_sq (by rw [Real.sq_sqrt hnn1, mul_pow, Real.sq_sqrt hnn2]; exact hsq)
      (mul_nonneg hA (Real.sqrt_nonneg _))
  · have he := eLpNorm_le_of_adjoint_quasiHormander hd hK_adj hH_adj hp_gt f2
    have hq1 : 1 < p / (p - 1) := by rw [one_lt_div (by linarith)]; linarith
    have hq2 : p / (p - 1) < 2 := by rw [div_lt_iff₀ (by linarith)]; linarith
    have hexp1 : 0 ≤ 1 - 2 / p := by
      have : 2 / p < 1 := (div_lt_one hp0).mpr hp_gt; linarith
    have hexp2 : 0 ≤ 2 / p := by positivity
    have hc_le :
        marcinkiewiczConst (p / (p - 1)) *
          (weakOneOneConst 1 3 2 * (‖T‖ + B)) ^ (1 - 2 / p) * ‖T‖ ^ (2 / p) ≤
        czZModConst A B p := by
      rw [czZModConst_def]; simp only [not_lt.mpr hp_gt.le, hp_gt.ne', ↓reduceIte]
      refine mul_le_mul (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
        (mul_nonneg hw (add_nonneg (norm_nonneg T) hB))
        (mul_le_mul_of_nonneg_left (add_le_add hT le_rfl) hw) hexp1)
        (marcinkiewiczConst_pos hq1 hq2).le)
        (Real.rpow_le_rpow (norm_nonneg T) hT hexp2) (Real.rpow_nonneg (norm_nonneg T) _) ?_
      exact mul_nonneg (marcinkiewiczConst_pos hq1 hq2).le
        (Real.rpow_nonneg (mul_nonneg hw (add_nonneg hA hB)) _)
    exact hconst_mul (czZModConst_nonneg hA hB hp)
      (he.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal hc_le) _))

end CoifmanWeissZMod

/-! ### 3. Uniform `L^p` Bounds for Discrete Cauchy and 1D Interval Projections -/

section IntervalProjectionLp

/-- Explicit uniform $L^p$ constant for `discreteCauchyCLM` (`1 < p < ∞`), independent of `N` and
Hilbert space `E`. -/
noncomputable def cauchyLpConst (p : ℝ) : ℝ := czZModConst (1 / 2) (Real.pi / 4) p

/-- Definitional formula for `ZMod.cauchyLpConst`. -/
theorem cauchyLpConst_def (p : ℝ) :
    cauchyLpConst p = czZModConst (1 / 2) (Real.pi / 4) p := by rfl

/-- At `p = 2`, `cauchyLpConst 2` equals `1 / 2`. -/
@[simp]
theorem cauchyLpConst_two : cauchyLpConst 2 = 1 / 2 := by
  simp [cauchyLpConst_def]

/-- Positivity of `cauchyLpConst p` for `1 < p`. -/
theorem cauchyLpConst_pos {p : ℝ} (hp : 1 < p) : 0 < cauchyLpConst p :=
  czZModConst_pos (by norm_num) (by positivity) hp

/-- Uniform Hilbert-space-valued $L^p$ bound for the discrete Cauchy convolution operator on
`ZMod N` (`1 < p < ∞`, independent of `N ≥ 1` and `E`). -/
theorem discreteCauchy_lp_bound {N : ℕ} [NeZero N] {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {p : ℝ} (hp : 1 < p) (f : ZMod N → E) :
    (∑ x : ZMod N, ‖cyclicConvVec (discreteCauchyKernel N) f x‖ ^ p) ^ (1 / p) ≤
      cauchyLpConst p * (∑ x : ZMod N, ‖f x‖ ^ p) ^ (1 / p) := by
  have hK := hasOffSupportKernel_discreteCauchyCLM (N := N) E
  have hH := satisfiesQuasiHormander_discreteCauchyCLM (N := N) E
  have hadj := adjoint_discreteCauchyCLM (N := N) E
  have hbound := lpSumNorm_le_of_quasiHormander (A := 1 / 2) (B := Real.pi / 4)
    (by norm_num) (by positivity) hp (opNorm_discreteCauchyCLM_le (N := N) E)
    hK hH (hadj.symm ▸ hK) hH f
  have hcoe : ∀ x : ZMod N,
      (discreteCauchyCLM N E ((memLp_count f 2).toLp f)) x =
        cyclicConvVec (discreteCauchyKernel N) f x := fun x ↦ by
    rw [discreteCauchyCLM_apply, cyclicConvVec_apply, cyclicConvVec_apply]
    exact Finset.sum_congr rfl fun y _ ↦ by
      rw [Measure.ae_count_iff.mp (memLp_count f 2).coeFn_toLp y]
  rw [cauchyLpConst_def]
  simpa only [hcoe] using hbound

/-- Explicit uniform $L^p$ constant for 1D interval projections and the vector-valued Riesz
inequality on `ZMod N`: `1 + 2 * cauchyLpConst p`. -/
noncomputable def intervalProjConst (p : ℝ) : ℝ := 1 + 2 * cauchyLpConst p

/-- Definitional formula for `ZMod.intervalProjConst`. -/
theorem intervalProjConst_def (p : ℝ) :
    intervalProjConst p = 1 + 2 * cauchyLpConst p := by rfl

/-- At `p = 2`, `intervalProjConst 2` equals `2`. -/
@[simp]
theorem intervalProjConst_two : intervalProjConst 2 = 2 := by
  rw [intervalProjConst_def, cauchyLpConst_two]; norm_num

/-- Positivity of `intervalProjConst p` for `1 < p`. -/
theorem intervalProjConst_pos {p : ℝ} (hp : 1 < p) : 0 < intervalProjConst p := by
  rw [intervalProjConst_def]; linarith [cauchyLpConst_pos hp]

/-- Uniform Hilbert-space-valued 1D interval projection $L^p$ bound on `ZMod N` (`1 < p < ∞`,
independent of `N`, `a`, `b`, and `E`). -/
theorem intervalProj_lp_bound {N a b : ℕ} [NeZero N] {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {p : ℝ} (hp : 1 < p) (hab : a ≤ b) (hb : b < N) (f : ZMod N → E) :
    (∑ x : ZMod N, ‖intervalProj N a b f x‖ ^ p) ^ (1 / p) ≤
      intervalProjConst p * (∑ x : ZMod N, ‖f x‖ ^ p) ^ (1 / p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 1 ≤ p := hp.le
  rw [intervalProj_eq_smul_add_sub_cauchy hab hb f]
  set c : ℂ := ((b - a + 1 : ℕ) : ℂ) / (N : ℂ)
  set g₁ : ZMod N → E :=
    freqModulate (a : ZMod N)
      (cyclicConvVec (discreteCauchyKernel N) (freqModulate (-(a : ZMod N)) f))
  set g₂ : ZMod N → E :=
    freqModulate ((b + 1 : ℕ) : ZMod N)
      (cyclicConvVec (discreteCauchyKernel N) (freqModulate (-((b + 1 : ℕ) : ZMod N)) f))
  have hc_le : ‖c‖ ≤ 1 := by
    rw [norm_div, Complex.norm_natCast, Complex.norm_natCast,
      div_le_one (Nat.cast_pos.mpr (NeZero.pos N))]
    exact_mod_cast (by omega : b - a + 1 ≤ N)
  have hnorm_f_nn : 0 ≤ (∑ x : ZMod N, ‖f x‖ ^ p) ^ (1 / p) :=
    Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) p) _
  have hmod_bound : ∀ m : ZMod N,
      (∑ x : ZMod N,
        ‖freqModulate m (cyclicConvVec (discreteCauchyKernel N) (freqModulate (-m) f)) x‖ ^ p) ^
        (1 / p) ≤ cauchyLpConst p * (∑ x : ZMod N, ‖f x‖ ^ p) ^ (1 / p) := fun m ↦ by
    rw [lpSumNorm_freqModulate]
    exact (discreteCauchy_lp_bound hp (freqModulate (-m) f)).trans_eq
      (by rw [lpSumNorm_freqModulate])
  calc (∑ x : ZMod N, ‖c • f x + (g₁ x - g₂ x)‖ ^ p) ^ (1 / p)
    _ ≤ (∑ x : ZMod N, ‖c • f x‖ ^ p) ^ (1 / p) +
          (∑ x : ZMod N, ‖g₁ x - g₂ x‖ ^ p) ^ (1 / p) :=
        lpSumNorm_add_le hp1 (fun x ↦ c • f x) (fun x ↦ g₁ x - g₂ x)
    _ ≤ (∑ x : ZMod N, ‖c • f x‖ ^ p) ^ (1 / p) +
          ((∑ x : ZMod N, ‖g₁ x‖ ^ p) ^ (1 / p) + (∑ x : ZMod N, ‖g₂ x‖ ^ p) ^ (1 / p)) :=
        add_le_add le_rfl (lpSumNorm_sub_le hp1 g₁ g₂)
    _ ≤ 1 * (∑ x : ZMod N, ‖f x‖ ^ p) ^ (1 / p) +
          (cauchyLpConst p * (∑ x : ZMod N, ‖f x‖ ^ p) ^ (1 / p) +
            cauchyLpConst p * (∑ x : ZMod N, ‖f x‖ ^ p) ^ (1 / p)) := by
        refine add_le_add ?_ (add_le_add (hmod_bound _) (hmod_bound _))
        rw [lpSumNorm_smul hp0 c f]
        exact mul_le_mul_of_nonneg_right hc_le hnorm_f_nn
    _ = intervalProjConst p * (∑ x : ZMod N, ‖f x‖ ^ p) ^ (1 / p) := by
        rw [intervalProjConst_def]; ring

end IntervalProjectionLp

/-! ### 4. Vector-Valued Riesz / Carleson Inequality on `ZMod N` -/

section VectorRiesz

/-- **Vector-valued Riesz / Carleson inequality on `ZMod N`**: for any finite index type `ι`,
complex Hilbert space `E`, arbitrary intervals `[a j, b j] ⊆ [0, N - 1]`, and `1 < p < ∞`,
`(∑ x, (∑ j, ‖intervalProj N (a j) (b j) (f j) x‖^2)^(p/2))^(1/p) ≤
  intervalProjConst p * (∑ x, (∑ j, ‖f j x‖^2)^(p/2))^(1/p)`. -/
theorem intervalProj_vector_lp_bound {N : ℕ} [NeZero N] {ι : Type*} [Fintype ι] {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {p : ℝ} (hp : 1 < p) (a b : ι → ℕ) (hab : ∀ j : ι, a j ≤ b j ∧ b j < N)
    (f : ι → ZMod N → E) :
    (∑ x : ZMod N, (∑ j : ι, ‖intervalProj N (a j) (b j) (f j) x‖ ^ 2) ^ (p / 2)) ^ (1 / p) ≤
      intervalProjConst p *
        (∑ x : ZMod N, (∑ j : ι, ‖f j x‖ ^ 2) ^ (p / 2)) ^ (1 / p) := by
  let V := PiLp 2 (fun _ : ι ↦ E)
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 1 ≤ p := hp.le
  have hnorm_p : ∀ (v : V), ‖v‖ ^ p = (∑ j : ι, ‖v j‖ ^ 2) ^ (p / 2) := fun v ↦ by
    have hnn : 0 ≤ ∑ j : ι, ‖v j‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hsq : ‖v‖ = (∑ j : ι, ‖v j‖ ^ 2) ^ (1 / (2 : ℝ)) := by
      rw [PiLp.norm_eq_of_L2, Real.sqrt_eq_rpow]
    rw [hsq, ← Real.rpow_mul hnn, one_div_mul_eq_div]
  let g : ZMod N → V := fun x ↦ WithLp.toLp 2 fun j ↦ f j x
  let coordMod (m : ι → ZMod N) (h : ZMod N → V) (x : ZMod N) : V :=
    WithLp.toLp 2 fun j ↦ stdAddChar (m j * x) • h x j
  have hmod_norm : ∀ (m : ι → ZMod N) (h : ZMod N → V) (x : ZMod N),
      ‖coordMod m h x‖ = ‖h x‖ := fun m h x ↦ by
    rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by
      simp only [coordMod, norm_smul, (stdAddChar (N := N)).norm_apply, one_mul]
  let c : ι → ℂ := fun j ↦ ((b j - a j + 1 : ℕ) : ℂ) / (N : ℂ)
  let Dg : ZMod N → V := fun x ↦ WithLp.toLp 2 fun j ↦ c j • g x j
  have hDg_norm : ∀ x : ZMod N, ‖Dg x‖ ≤ ‖g x‖ := fun x ↦ by
    rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun j _ ↦ ?_)
    have hcj : ‖c j‖ ≤ 1 := by
      rw [norm_div, Complex.norm_natCast, Complex.norm_natCast,
        div_le_one (Nat.cast_pos.mpr (NeZero.pos N))]
      have := hab j
      exact_mod_cast (by omega : b j - a j + 1 ≤ N)
    simp only [Dg, norm_smul, mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith [norm_nonneg (c j)])
  let ma : ι → ZMod N := fun j ↦ (a j : ZMod N)
  let mb : ι → ZMod N := fun j ↦ ((b j + 1 : ℕ) : ZMod N)
  let h₁ : ZMod N → V :=
    coordMod ma (cyclicConvVec (discreteCauchyKernel N) (coordMod (-ma) g))
  let h₂ : ZMod N → V :=
    coordMod mb (cyclicConvVec (discreteCauchyKernel N) (coordMod (-mb) g))
  let P : ZMod N → V := fun x ↦ WithLp.toLp 2 fun j ↦ intervalProj N (a j) (b j) (f j) x
  have hP_eq : ∀ x : ZMod N, P x = Dg x + (h₁ x - h₂ x) := fun x ↦ by
    ext j
    have hij := congrFun (intervalProj_eq_smul_add_sub_cauchy (hab j).1 (hab j).2 (f j)) x
    have hconv : ∀ (m : ι → ZMod N),
        (cyclicConvVec (discreteCauchyKernel N) (coordMod (-m) g) x).ofLp j =
          cyclicConvVec (discreteCauchyKernel N) (freqModulate (-m j) (f j)) x := fun m ↦ by
      rw [cyclicConvVec_apply, cyclicConvVec_apply, WithLp.ofLp_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      change discreteCauchyKernel N (x - y) • (stdAddChar ((-m j) * y) • f j y) =
        discreteCauchyKernel N (x - y) • freqModulate (-m j) (f j) y
      rw [freqModulate_apply]
    change intervalProj N (a j) (b j) (f j) x = (Dg x + (h₁ x - h₂ x)).ofLp j
    rw [PiLp.add_apply, PiLp.sub_apply]
    change intervalProj N (a j) (b j) (f j) x =
      c j • f j x + (stdAddChar (ma j * x) •
        (cyclicConvVec (discreteCauchyKernel N) (coordMod (-ma) g) x).ofLp j -
      stdAddChar (mb j * x) •
        (cyclicConvVec (discreteCauchyKernel N) (coordMod (-mb) g) x).ofLp j)
    rw [hconv ma, hconv mb]
    simpa only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, freqModulate_apply, c, ma, mb] using hij
  have hmod_lp : ∀ m : ι → ZMod N,
      (∑ x : ZMod N,
        ‖coordMod m (cyclicConvVec (discreteCauchyKernel N) (coordMod (-m) g)) x‖ ^ p) ^ (1 / p) ≤
      cauchyLpConst p * (∑ x : ZMod N, ‖g x‖ ^ p) ^ (1 / p) := fun m ↦ by
    have h1 : (∑ x : ZMod N,
        ‖coordMod m (cyclicConvVec (discreteCauchyKernel N) (coordMod (-m) g)) x‖ ^ p) ^ (1 / p) =
        (∑ x : ZMod N,
          ‖cyclicConvVec (discreteCauchyKernel N) (coordMod (-m) g) x‖ ^ p) ^ (1 / p) := by
      congr 1; exact Finset.sum_congr rfl fun x _ ↦ by rw [hmod_norm]
    have h2 : (∑ x : ZMod N, ‖coordMod (-m) g x‖ ^ p) ^ (1 / p) =
        (∑ x : ZMod N, ‖g x‖ ^ p) ^ (1 / p) := by
      congr 1; exact Finset.sum_congr rfl fun x _ ↦ by rw [hmod_norm]
    rw [h1, ← h2]
    exact discreteCauchy_lp_bound hp (coordMod (-m) g)
  have hL : (∑ x : ZMod N,
      (∑ j : ι, ‖intervalProj N (a j) (b j) (f j) x‖ ^ 2) ^ (p / 2)) ^ (1 / p) =
      (∑ x : ZMod N, ‖P x‖ ^ p) ^ (1 / p) := by
    congr 1; exact Finset.sum_congr rfl fun x _ ↦ (hnorm_p (P x)).symm
  have hR : (∑ x : ZMod N, (∑ j : ι, ‖f j x‖ ^ 2) ^ (p / 2)) ^ (1 / p) =
      (∑ x : ZMod N, ‖g x‖ ^ p) ^ (1 / p) := by
    congr 1; exact Finset.sum_congr rfl fun x _ ↦ (hnorm_p (g x)).symm
  rw [hL, hR]
  calc (∑ x : ZMod N, ‖P x‖ ^ p) ^ (1 / p)
    _ = (∑ x : ZMod N, ‖Dg x + (h₁ x - h₂ x)‖ ^ p) ^ (1 / p) := by
        congr 1; exact Finset.sum_congr rfl fun x _ ↦ by rw [hP_eq x]
    _ ≤ (∑ x : ZMod N, ‖Dg x‖ ^ p) ^ (1 / p) +
          (∑ x : ZMod N, ‖h₁ x - h₂ x‖ ^ p) ^ (1 / p) :=
        lpSumNorm_add_le hp1 Dg (fun x ↦ h₁ x - h₂ x)
    _ ≤ (∑ x : ZMod N, ‖Dg x‖ ^ p) ^ (1 / p) +
          ((∑ x : ZMod N, ‖h₁ x‖ ^ p) ^ (1 / p) + (∑ x : ZMod N, ‖h₂ x‖ ^ p) ^ (1 / p)) :=
        add_le_add le_rfl (lpSumNorm_sub_le hp1 h₁ h₂)
    _ ≤ (∑ x : ZMod N, ‖g x‖ ^ p) ^ (1 / p) +
          (cauchyLpConst p * (∑ x : ZMod N, ‖g x‖ ^ p) ^ (1 / p) +
            cauchyLpConst p * (∑ x : ZMod N, ‖g x‖ ^ p) ^ (1 / p)) :=
        add_le_add (lpSumNorm_mono hp0 hDg_norm) (add_le_add (hmod_lp ma) (hmod_lp mb))
    _ = intervalProjConst p * (∑ x : ZMod N, ‖g x‖ ^ p) ^ (1 / p) := by
        rw [intervalProjConst_def]; ring

end VectorRiesz

end ZMod
