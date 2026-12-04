module

public import PaperLib.Probability.Distributions.Perpetuity.Basic

import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Probability.Independence.ZeroOne
import TauCeti.MeasureTheory.Measure.ZeroOne
import TauCeti.Probability.Independence.InfinitePi

/-!
# Subsequence Cesàro Limit-Superior Lower Bounds for Contracting Perpetuities

This module establishes the subsequence Cesàro limit-superior lower bound for forward affine
stochastic recursions $X_{n+1} = A_n X_n + B_n$ driven by i.i.d. innovations associated with a
perpetuity fixed-point triple $(A, B, X)$ under almost-sure multiplicative contraction
$\prod_{j < n} A_j \to 0$.

For any bounded uniformly continuous test function $f : \mathbb{R} \to \mathbb{R}$, any strictly
increasing subsequence $(n_k)_{k \in \mathbb{N}}$, and **any** initial function
$X_0 : \Omega \to \mathbb{R}$ (requiring neither measurability nor independence of $X_0$), the
Cesàro averages along $(X_{n_k})_{k \in \mathbb{N}}$ are bounded above and below along `atTop` in
$\mathbb{R}$ and satisfy
\[
  \int_{\mathbb{R}} f(x)\,\mathrm{d}P_X(x)
  \le \limsup_{m \to \infty} \frac{1}{m + 1} \sum_{k = 0}^{m} f\bigl(X_{n_k}(\omega)\bigr)
\]
for $P$-almost every $\omega \in \Omega$, together with 1-indexed variants over `Finset.Icc 1 m`
normalized by either $1 / m$ or $1 / (m + 1)$.

## Main declarations

* `PaperLib.ProbabilityTheory.isBoundedUnder_cesaro_affineRecursion`: pointwise
  `IsBoundedUnder (· ≤ ·)` and `IsBoundedUnder (· ≥ ·)` bounds along `atTop` for 0-indexed
  subsequence Cesàro averages.
* `PaperLib.ProbabilityTheory.ae_integral_le_limsup_cesaro_affineRecursion`: almost-sure lower bound
  `∫ x, f x ∂(P.map X) ≤ limsup_{m → ∞} (1 / (m + 1)) ∑_{k < m + 1} f (X_{subseq k} ω)` for any
  initial function `X₀ : Ω → ℝ`.
* `PaperLib.ProbabilityTheory.isBoundedUnder_cesaro_Icc_affineRecursion`,
  `PaperLib.ProbabilityTheory.ae_integral_le_limsup_cesaro_Icc_affineRecursion`: 1-indexed `(1 / m)`
  subsequence Cesàro boundedness and almost-sure `limsup` lower bound over `Finset.Icc 1 m`.
* `PaperLib.ProbabilityTheory.isBoundedUnder_cesaro_succ_Icc_affineRecursion`,
  `PaperLib.ProbabilityTheory.ae_integral_le_limsup_cesaro_succ_Icc_affineRecursion`: 1-indexed
  `(1 / (m + 1))` subsequence Cesàro boundedness and almost-sure `limsup` lower bound over
  `Finset.Icc 1 m`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology BigOperators

namespace PaperLib.ProbabilityTheory

/-! ### 1. Deterministic Boundedness and Asymptotic Stability of Cesàro Averages -/

section DeterministicCesaro

private def cesaroAvg (g : ℕ → ℝ) (m : ℕ) : ℝ :=
  (1 / ((m : ℝ) + 1)) * ∑ k ∈ Finset.range (m + 1), g k

private lemma abs_cesaroAvg_le {g : ℕ → ℝ} {M : ℝ} (hg : ∀ k, |g k| ≤ M) (m : ℕ) :
    |cesaroAvg g m| ≤ M := by
  have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  rw [cesaroAvg, abs_mul, abs_of_pos (one_div_pos.mpr hm_pos)]
  calc (1 / ((m : ℝ) + 1)) * |∑ k ∈ Finset.range (m + 1), g k|
    _ ≤ (1 / ((m : ℝ) + 1)) * ∑ k ∈ Finset.range (m + 1), |g k| :=
      mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (one_div_nonneg.mpr hm_pos.le)
    _ ≤ (1 / ((m : ℝ) + 1)) * ∑ _k ∈ Finset.range (m + 1), M :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ hg k) (one_div_nonneg.mpr hm_pos.le)
    _ = M := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      field_simp [hm_pos.ne']

private lemma abs_cesaroIcc_le {g : ℕ → ℝ} {M : ℝ} (hg : ∀ k, |g k| ≤ M) (m : ℕ) :
    |(1 / (m : ℝ)) * ∑ k ∈ Finset.Icc 1 m, g k| ≤ M := by
  have hM : 0 ≤ M := (abs_nonneg (g 0)).trans (hg 0)
  rcases eq_or_ne m 0 with rfl | hm0
  · simp [hM]
  · have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)
    rw [abs_mul, abs_of_pos (one_div_pos.mpr hm_pos)]
    calc (1 / (m : ℝ)) * |∑ k ∈ Finset.Icc 1 m, g k|
      _ ≤ (1 / (m : ℝ)) * ∑ k ∈ Finset.Icc 1 m, |g k| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (one_div_nonneg.mpr hm_pos.le)
      _ ≤ (1 / (m : ℝ)) * ∑ _k ∈ Finset.Icc 1 m, M :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ hg k) (one_div_nonneg.mpr hm_pos.le)
      _ = M := by
        rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
        field_simp [hm_pos.ne']

private lemma abs_cesaroSuccIcc_le {g : ℕ → ℝ} {M : ℝ} (hg : ∀ k, |g k| ≤ M) (m : ℕ) :
    |(1 / ((m : ℝ) + 1)) * ∑ k ∈ Finset.Icc 1 m, g k| ≤ M := by
  have hM : 0 ≤ M := (abs_nonneg (g 0)).trans (hg 0)
  have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  rw [abs_mul, abs_of_pos (one_div_pos.mpr hm_pos)]
  calc (1 / ((m : ℝ) + 1)) * |∑ k ∈ Finset.Icc 1 m, g k|
    _ ≤ (1 / ((m : ℝ) + 1)) * ∑ k ∈ Finset.Icc 1 m, |g k| :=
      mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (one_div_nonneg.mpr hm_pos.le)
    _ ≤ (1 / ((m : ℝ) + 1)) * ∑ _k ∈ Finset.Icc 1 m, M :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ hg k) (one_div_nonneg.mpr hm_pos.le)
    _ ≤ (1 / ((m : ℝ) + 1)) * (((m : ℝ) + 1) * M) := by
      rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_left (by nlinarith) (one_div_nonneg.mpr hm_pos.le)
    _ = M := by field_simp [hm_pos.ne']

private lemma isBoundedUnder_of_abs_le {u : ℕ → ℝ} {M : ℝ} (hu : ∀ m, |u m| ≤ M) :
    IsBoundedUnder (· ≤ ·) atTop u ∧ IsBoundedUnder (· ≥ ·) atTop u :=
  ⟨isBoundedUnder_of ⟨M, fun m ↦ (abs_le.mp (hu m)).2⟩,
    isBoundedUnder_of ⟨-M, fun m ↦ (abs_le.mp (hu m)).1⟩⟩

private lemma limsup_mem_Icc_of_abs_le {u : ℕ → ℝ} {M : ℝ} (hu : ∀ m, |u m| ≤ M) :
    -M ≤ limsup u atTop ∧ limsup u atTop ≤ M := by
  obtain ⟨hbdd_le, hbdd_ge⟩ := isBoundedUnder_of_abs_le hu
  exact ⟨le_limsup_of_frequently_le
      (Eventually.of_forall fun m ↦ (abs_le.mp (hu m)).1).frequently hbdd_le,
    limsup_le_of_le hbdd_ge.isCoboundedUnder_le
      (Eventually.of_forall fun m ↦ (abs_le.mp (hu m)).2)⟩

private lemma limsup_add_nat (u : ℕ → ℝ) (N : ℕ) :
    limsup (fun d : ℕ ↦ u (d + N)) atTop = limsup u atTop := by
  change limsSup (Filter.map (u ∘ (· + N)) atTop) = limsSup (Filter.map u atTop)
  rw [← Filter.map_map, map_add_atTop_eq_nat N]

private lemma limsup_le_of_tendsto_sub_zero {u v : ℕ → ℝ}
    (hv : IsBoundedUnder (· ≤ ·) atTop v ∧ IsBoundedUnder (· ≥ ·) atTop v)
    (hdiff : Tendsto (fun m ↦ u m - v m) atTop (𝓝 0)) :
    limsup u atTop ≤ limsup v atTop := by
  have heq : u = v + (fun m ↦ u m - v m) := funext fun m ↦ (add_sub_cancel (v m) (u m)).symm
  rw [heq]
  calc limsup (v + fun m ↦ u m - v m) atTop
    _ ≤ limsup v atTop + limsup (fun m ↦ u m - v m) atTop :=
      limsup_add_le hv.2 hv.1 hdiff.isBoundedUnder_ge.isCoboundedUnder_le hdiff.isBoundedUnder_le
    _ = limsup v atTop := by rw [hdiff.limsup_eq, add_zero]

private lemma limsup_eq_of_tendsto_sub_zero {u v : ℕ → ℝ}
    (hu : IsBoundedUnder (· ≤ ·) atTop u ∧ IsBoundedUnder (· ≥ ·) atTop u)
    (hv : IsBoundedUnder (· ≤ ·) atTop v ∧ IsBoundedUnder (· ≥ ·) atTop v)
    (hdiff : Tendsto (fun m ↦ u m - v m) atTop (𝓝 0)) :
    limsup u atTop = limsup v atTop := by
  refine le_antisymm (limsup_le_of_tendsto_sub_zero hv hdiff)
    (limsup_le_of_tendsto_sub_zero hu ?_)
  simpa only [neg_zero] using (hdiff.neg.congr fun m ↦ neg_sub (u m) (v m))

private lemma limsup_cesaroAvg_eq_of_tendsto_sub_zero {f : ℝ → ℝ}
    (hf_uc : UniformContinuous f) (hf_bdd : ∃ C : ℝ, ∀ x, |f x| ≤ C)
    {x y : ℕ → ℝ} (hxy : Tendsto (fun k ↦ x k - y k) atTop (𝓝 0)) :
    limsup (cesaroAvg (fun k ↦ f (x k))) atTop = limsup (cesaroAvg (fun k ↦ f (y k))) atTop := by
  obtain ⟨M, hM⟩ := hf_bdd
  have hf_diff : Tendsto (fun k ↦ f (x k) - f (y k)) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuous_iff.mp hf_uc ε hε
    filter_upwards [(Metric.tendsto_nhds.mp hxy) δ hδ_pos] with k hk
    have hdist_xy : dist (x k) (y k) < δ := by simpa [Real.dist_eq] using hk
    simpa [Real.dist_eq] using hδ hdist_xy
  have hces_diff :
      Tendsto (fun m ↦ cesaroAvg (fun k ↦ f (x k)) m - cesaroAvg (fun k ↦ f (y k)) m)
        atTop (𝓝 0) := by
    refine ((hf_diff.cesaro).comp (tendsto_add_atTop_nat 1)).congr fun m ↦ ?_
    simp only [Function.comp_apply, cesaroAvg, ← mul_sub, ← Finset.sum_sub_distrib,
      Nat.cast_add, Nat.cast_one, one_div]
  exact limsup_eq_of_tendsto_sub_zero
    (isBoundedUnder_of_abs_le (abs_cesaroAvg_le fun k ↦ hM (x k)))
    (isBoundedUnder_of_abs_le (abs_cesaroAvg_le fun k ↦ hM (y k)))
    hces_diff

variable {Ω : Type*}

/-- Pointwise upper and lower `IsBoundedUnder` bounds along `atTop` in `ℝ` for the 0-indexed
subsequence Cesàro averages of a bounded function `f` evaluated along `affineRecursion`. -/
theorem isBoundedUnder_cesaro_affineRecursion (A B : ℕ → Ω → ℝ) (X₀ : Ω → ℝ) {f : ℝ → ℝ}
    (hf_bdd : ∃ C : ℝ, ∀ x, |f x| ≤ C) (subseq : ℕ → ℕ) (ω : Ω) :
    IsBoundedUnder (· ≤ ·) atTop
      (fun m : ℕ ↦ (1 / ((m : ℝ) + 1)) *
        ∑ k ∈ Finset.range (m + 1), f (affineRecursion A B X₀ (subseq k) ω)) ∧
    IsBoundedUnder (· ≥ ·) atTop
      (fun m : ℕ ↦ (1 / ((m : ℝ) + 1)) *
        ∑ k ∈ Finset.range (m + 1), f (affineRecursion A B X₀ (subseq k) ω)) := by
  obtain ⟨M, hM⟩ := hf_bdd
  exact isBoundedUnder_of_abs_le (abs_cesaroAvg_le fun k ↦ hM _)

/-- Pointwise upper and lower `IsBoundedUnder` bounds along `atTop` in `ℝ` for the 1-indexed
`(1 / m)` subsequence Cesàro averages over `Finset.Icc 1 m` of a bounded function `f` evaluated
along `affineRecursion`. -/
theorem isBoundedUnder_cesaro_Icc_affineRecursion (A B : ℕ → Ω → ℝ) (X₀ : Ω → ℝ) {f : ℝ → ℝ}
    (hf_bdd : ∃ C : ℝ, ∀ x, |f x| ≤ C) (subseq : ℕ → ℕ) (ω : Ω) :
    IsBoundedUnder (· ≤ ·) atTop
      (fun m : ℕ ↦ (1 / (m : ℝ)) *
        ∑ k ∈ Finset.Icc 1 m, f (affineRecursion A B X₀ (subseq k) ω)) ∧
    IsBoundedUnder (· ≥ ·) atTop
      (fun m : ℕ ↦ (1 / (m : ℝ)) *
        ∑ k ∈ Finset.Icc 1 m, f (affineRecursion A B X₀ (subseq k) ω)) := by
  obtain ⟨M, hM⟩ := hf_bdd
  exact isBoundedUnder_of_abs_le (abs_cesaroIcc_le fun k ↦ hM _)

/-- Pointwise upper and lower `IsBoundedUnder` bounds along `atTop` in `ℝ` for the 1-indexed
`(1 / (m + 1))` subsequence Cesàro averages over `Finset.Icc 1 m` of a bounded function `f`
evaluated along `affineRecursion`. -/
theorem isBoundedUnder_cesaro_succ_Icc_affineRecursion (A B : ℕ → Ω → ℝ) (X₀ : Ω → ℝ) {f : ℝ → ℝ}
    (hf_bdd : ∃ C : ℝ, ∀ x, |f x| ≤ C) (subseq : ℕ → ℕ) (ω : Ω) :
    IsBoundedUnder (· ≤ ·) atTop
      (fun m : ℕ ↦ (1 / ((m : ℝ) + 1)) *
        ∑ k ∈ Finset.Icc 1 m, f (affineRecursion A B X₀ (subseq k) ω)) ∧
    IsBoundedUnder (· ≥ ·) atTop
      (fun m : ℕ ↦ (1 / ((m : ℝ) + 1)) *
        ∑ k ∈ Finset.Icc 1 m, f (affineRecursion A B X₀ (subseq k) ω)) := by
  obtain ⟨M, hM⟩ := hf_bdd
  exact isBoundedUnder_of_abs_le (abs_cesaroSuccIcc_le fun k ↦ hM _)

end DeterministicCesaro

/-! ### 2. Canonical Product-Space Zero–One Law and Stationary Coupling -/

section CanonicalProductSpace

private def canShiftRec (r n : ℕ) (z : ℕ → ℝ × ℝ) : ℝ :=
  affineRecursion (fun j z' ↦ (z' (r + j)).1) (fun j z' ↦ (z' (r + j)).2) 0 (n - r) z

private def canShiftedCesaroLimsup (f : ℝ → ℝ) (subseq : ℕ → ℕ) (r : ℕ) (z : ℕ → ℝ × ℝ) : ℝ :=
  limsup (cesaroAvg (fun k ↦ f (canShiftRec r (subseq k) z))) atTop

private def canTailCesaroLimsup (f : ℝ → ℝ) (subseq : ℕ → ℕ) (z : ℕ → ℝ × ℝ) : ℝ :=
  limsup (fun r ↦ canShiftedCesaroLimsup f subseq r z) atTop

private lemma measurable_cesaro_limsup_of_coord {Ω' : Type*} [MeasurableSpace Ω']
    {g : ℕ → Ω' → ℝ × ℝ} (hg : ∀ j, Measurable (g j)) {f : ℝ → ℝ} (hf : Measurable f)
    (subseq : ℕ → ℕ) (r : ℕ) :
    Measurable (fun ω ↦ limsup (cesaroAvg (fun k ↦
      f (affineRecursion (fun j ω' ↦ (g j ω').1) (fun j ω' ↦ (g j ω').2) 0
        (subseq k - r) ω))) atTop) := by
  have hA : ∀ j : ℕ, Measurable (fun ω : Ω' ↦ (g j ω).1) := fun j ↦ measurable_fst.comp (hg j)
  have hB : ∀ j : ℕ, Measurable (fun ω : Ω' ↦ (g j ω).2) := fun j ↦ measurable_snd.comp (hg j)
  have hY : ∀ n : ℕ, Measurable (affineRecursion (fun j ω' ↦ (g j ω').1)
      (fun j ω' ↦ (g j ω').2) 0 n) :=
    fun n ↦ measurable_affineRecursion hA hB (by rw [Pi.zero_def]; exact measurable_const) n
  exact Measurable.limsup fun m ↦ measurable_const.mul
    (Finset.measurable_sum (Finset.range (m + 1)) fun k _ ↦ hf.comp (hY (subseq k - r)))

private lemma measurable_canShiftedCesaroLimsup_of_le {f : ℝ → ℝ} (hf : Measurable f)
    (subseq : ℕ → ℕ) {N r : ℕ} (hr : N ≤ r) :
    @Measurable (ℕ → ℝ × ℝ) ℝ
      (⨆ j ≥ N, MeasurableSpace.comap (fun z : ℕ → ℝ × ℝ ↦ z j) inferInstance)
      inferInstance (canShiftedCesaroLimsup f subseq r) := by
  let mN : MeasurableSpace (ℕ → ℝ × ℝ) :=
    ⨆ j ≥ N, MeasurableSpace.comap (fun z : ℕ → ℝ × ℝ ↦ z j) inferInstance
  have hcoord : ∀ j : ℕ, @Measurable (ℕ → ℝ × ℝ) (ℝ × ℝ) mN inferInstance (fun z ↦ z (r + j)) :=
    fun j ↦ Measurable.of_comap_le (le_iSup₂_of_le (r + j) (by omega) le_rfl)
  exact @measurable_cesaro_limsup_of_coord (ℕ → ℝ × ℝ) mN (fun j z ↦ z (r + j)) hcoord f hf subseq r

private lemma measurable_canShiftedCesaroLimsup {f : ℝ → ℝ} (hf : Measurable f)
    (subseq : ℕ → ℕ) (r : ℕ) :
    Measurable (canShiftedCesaroLimsup f subseq r) :=
  measurable_cesaro_limsup_of_coord (fun j ↦ measurable_pi_apply (r + j)) hf subseq r

private lemma measurable_canTailCesaroLimsup_tail {f : ℝ → ℝ} (hf : Measurable f)
    (subseq : ℕ → ℕ) :
    @Measurable (ℕ → ℝ × ℝ) ℝ
      (limsup (fun j : ℕ ↦ MeasurableSpace.comap (fun z : ℕ → ℝ × ℝ ↦ z j) inferInstance) atTop)
      inferInstance (canTailCesaroLimsup f subseq) := by
  let s : ℕ → MeasurableSpace (ℕ → ℝ × ℝ) :=
    fun j ↦ MeasurableSpace.comap (fun z : ℕ → ℝ × ℝ ↦ z j) inferInstance
  refine Measurable.of_comap_le ?_
  rw [limsup_eq_iInf_iSup_of_nat]
  refine le_iInf fun N ↦ ?_
  let mN : MeasurableSpace (ℕ → ℝ × ℝ) := ⨆ j ≥ N, s j
  have hshift_eq : canTailCesaroLimsup f subseq =
      fun z ↦ limsup (fun d : ℕ ↦ canShiftedCesaroLimsup f subseq (d + N) z) atTop :=
    funext fun z ↦ (limsup_add_nat (fun r ↦ canShiftedCesaroLimsup f subseq r z) N).symm
  have hmN : @Measurable (ℕ → ℝ × ℝ) ℝ mN inferInstance (canTailCesaroLimsup f subseq) := by
    rw [hshift_eq]
    exact Measurable.limsup (mδ := mN) fun d ↦
      measurable_canShiftedCesaroLimsup_of_le hf subseq (Nat.le_add_left N d)
  exact hmN.comap_le

private lemma ae_canTailCesaroLimsup_eq_const (μAB : Measure (ℝ × ℝ)) [IsProbabilityMeasure μAB]
    {f : ℝ → ℝ} (hf : Measurable f) (subseq : ℕ → ℕ) :
    ∃ c_star : ℝ, ∀ᵐ z ∂(Measure.infinitePi fun _ : ℕ ↦ μAB),
      canTailCesaroLimsup f subseq z = c_star := by
  let Q : Measure (ℕ → ℝ × ℝ) := Measure.infinitePi fun _ : ℕ ↦ μAB
  let s : ℕ → MeasurableSpace (ℕ → ℝ × ℝ) :=
    fun j ↦ MeasurableSpace.comap (fun z : ℕ → ℝ × ℝ ↦ z j) inferInstance
  have hs_le : ∀ j, s j ≤ MeasurableSpace.pi := fun j ↦ (measurable_pi_apply j).comap_le
  let m_tail : MeasurableSpace (ℕ → ℝ × ℝ) := limsup s atTop
  have h_tail_le : m_tail ≤ MeasurableSpace.pi := limsup_le_iSup.trans (iSup_le hs_le)
  have hs_indep : iIndep s Q :=
    TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℕ ↦ μAB)
  let π : @Measure (ℕ → ℝ × ℝ) m_tail := Q.trim h_tail_le
  have hπ_prob : @IsProbabilityMeasure (ℕ → ℝ × ℝ) m_tail π :=
    ⟨by rw [trim_measurableSet_eq h_tail_le MeasurableSet.univ, measure_univ]⟩
  have hπ_neZero : @NeZero (@Measure (ℕ → ℝ × ℝ) m_tail) _ π :=
    @IsProbabilityMeasure.neZero (ℕ → ℝ × ℝ) m_tail π hπ_prob
  have hπ_01 : @MeasureTheory.IsZeroOneMeasure (ℕ → ℝ × ℝ) m_tail π :=
    ⟨fun t ht ↦ by
      rw [trim_measurableSet_eq h_tail_le ht]
      exact measure_zero_or_one_of_measurableSet_limsup_atTop hs_le hs_indep ht⟩
  have hL_meas : @Measurable (ℕ → ℝ × ℝ) ℝ m_tail inferInstance (canTailCesaroLimsup f subseq) :=
    measurable_canTailCesaroLimsup_tail hf subseq
  obtain ⟨c_star, hc⟩ :=
    @TauCeti.MeasureTheory.IsZeroOneMeasure.exists_ae_eq_const
      (ℕ → ℝ × ℝ) ℝ m_tail inferInstance inferInstance π hπ_neZero hπ_01
      (canTailCesaroLimsup f subseq) (@Measurable.aemeasurable _ _ m_tail _ _ π hL_meas)
  exact ⟨c_star, ae_of_ae_trim h_tail_le hc⟩

private lemma canShiftRec_zero_sub_canShiftRec (z : ℕ → ℝ × ℝ) {r n : ℕ} (hrn : r ≤ n) :
    canShiftRec 0 n z - canShiftRec r n z =
      (∏ j ∈ Finset.range (n - r), (z (r + j)).1) * canShiftRec 0 r z := by
  have h0n : canShiftRec 0 n z =
      affineRecursion (fun j z' ↦ (z' j).1) (fun j z' ↦ (z' j).2) 0 n z := by
    simp [canShiftRec]
  have h0r : canShiftRec 0 r =
      affineRecursion (fun j z' ↦ (z' j).1) (fun j z' ↦ (z' j).2) 0 r := by
    ext z'; simp [canShiftRec]
  have hadd := congrFun (affineRecursion_add
    (fun j (z' : ℕ → ℝ × ℝ) ↦ (z' j).1) (fun j z' ↦ (z' j).2) 0 r (n - r)) z
  rw [Nat.add_sub_of_le hrn, ← h0r] at hadd
  rw [h0n, hadd, canShiftRec]
  have hsub := affineRecursion_sub_affineRecursion
    (fun j (z' : ℕ → ℝ × ℝ) ↦ (z' (r + j)).1) (fun j z' ↦ (z' (r + j)).2)
    (canShiftRec 0 r) 0 (n - r) z
  simpa only [Pi.zero_apply, sub_zero] using hsub

private lemma tendsto_subseq_sub_atTop {subseq : ℕ → ℕ} (hsub : StrictMono subseq) (r : ℕ) :
    Tendsto (fun k : ℕ ↦ subseq k - r) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b
  refine ⟨b + r, fun k hk ↦ ?_⟩
  have hsk : b + r ≤ subseq k := hk.trans (hsub.id_le k)
  omega

private lemma ae_canShiftedCesaroLimsup_zero_eq_const (μAB : Measure (ℝ × ℝ))
    [IsProbabilityMeasure μAB] {f : ℝ → ℝ} {subseq : ℕ → ℕ}
    (hf_uc : UniformContinuous f) (hf_bdd : ∃ C : ℝ, ∀ x, |f x| ≤ C)
    (hsub : StrictMono subseq)
    (hContr_Q : ∀ᵐ z ∂(Measure.infinitePi fun _ : ℕ ↦ μAB),
      Tendsto (fun n : ℕ ↦ ∏ j ∈ Finset.range n, (z j).1) atTop (𝓝 0)) :
    ∃ c_star : ℝ, ∀ᵐ z ∂(Measure.infinitePi fun _ : ℕ ↦ μAB),
      canShiftedCesaroLimsup f subseq 0 z = c_star := by
  let Q : Measure (ℕ → ℝ × ℝ) := Measure.infinitePi fun _ : ℕ ↦ μAB
  obtain ⟨c_star, htail⟩ := ae_canTailCesaroLimsup_eq_const μAB hf_uc.continuous.measurable subseq
  have hshift_contr : ∀ᵐ z ∂Q, ∀ r : ℕ,
      Tendsto (fun d : ℕ ↦ ∏ j ∈ Finset.range d, (z (r + j)).1) atTop (𝓝 0) := by
    rw [ae_all_iff]
    intro r
    have hmp : MeasurePreserving (fun (z : ℕ → ℝ × ℝ) (j : ℕ) ↦ z (r + j)) Q Q :=
      ⟨measurable_pi_iff.2 fun j ↦ measurable_pi_apply (r + j),
        Measure.map_infinitePi_infinitePi_of_inj (fun _ _ h ↦ Nat.add_left_cancel h)⟩
    exact hmp.quasiMeasurePreserving.ae hContr_Q
  refine ⟨c_star, ?_⟩
  filter_upwards [htail, hshift_contr] with z hztail hzcontr
  have h0_eq_r : ∀ r : ℕ,
      canShiftedCesaroLimsup f subseq 0 z = canShiftedCesaroLimsup f subseq r z := fun r ↦ by
    have hprod_sub :
        Tendsto (fun k : ℕ ↦ (∏ j ∈ Finset.range (subseq k - r), (z (r + j)).1) *
          canShiftRec 0 r z) atTop (𝓝 0) := by
      simpa only [zero_mul, Function.comp_def] using
        ((hzcontr r).comp (tendsto_subseq_sub_atTop hsub r)).mul_const (canShiftRec 0 r z)
    have hdiff_zero :
        Tendsto (fun k : ℕ ↦ canShiftRec 0 (subseq k) z - canShiftRec r (subseq k) z)
          atTop (𝓝 0) := by
      refine hprod_sub.congr' ?_
      filter_upwards [eventually_ge_atTop r] with k hk
      exact (canShiftRec_zero_sub_canShiftRec z (hk.trans (hsub.id_le k))).symm
    exact limsup_cesaroAvg_eq_of_tendsto_sub_zero hf_uc hf_bdd hdiff_zero
  have htail_eq_0 : canTailCesaroLimsup f subseq z = canShiftedCesaroLimsup f subseq 0 z := by
    simp only [canTailCesaroLimsup, ← h0_eq_r, limsup_const]
  exact htail_eq_0.symm.trans hztail

private lemma ofReal_sub_limsup_le_liminf_ofReal_sub {u : ℕ → ℝ} {M : ℝ}
    (hu : ∀ m, |u m| ≤ M) :
    ENNReal.ofReal (M - limsup u atTop) ≤ liminf (fun m : ℕ ↦ ENNReal.ofReal (M - u m)) atTop := by
  let L : ℝ := limsup u atTop
  have hbdd_le : IsBoundedUnder (· ≤ ·) atTop u := (isBoundedUnder_of_abs_le hu).1
  have hstep : ∀ q : ℕ,
      ENNReal.ofReal (M - L - 1 / ((q : ℝ) + 1)) ≤
        liminf (fun m : ℕ ↦ ENNReal.ofReal (M - u m)) atTop := fun q ↦ by
    have hlt : L < L + 1 / ((q : ℝ) + 1) :=
      lt_add_of_pos_right L (by positivity)
    have hev : ∀ᶠ m in atTop,
        ENNReal.ofReal (M - L - 1 / ((q : ℝ) + 1)) ≤ ENNReal.ofReal (M - u m) := by
      filter_upwards [eventually_lt_of_limsup_lt hlt hbdd_le] with m hm
      exact ENNReal.ofReal_le_ofReal (by linarith)
    exact le_liminf_of_le (by isBoundedDefault) hev
  have htend : Tendsto (fun q : ℕ ↦ ENNReal.ofReal (M - L - 1 / ((q : ℝ) + 1))) atTop
      (𝓝 (ENNReal.ofReal (M - L))) := by
    refine ENNReal.tendsto_ofReal ?_
    simpa only [sub_zero] using
      (tendsto_const_nhds (x := M - L)).sub tendsto_one_div_add_atTop_nhds_zero_nat
  exact le_of_tendsto htend (Eventually.of_forall hstep)

private lemma integral_le_of_isPerpetuityLaw_canonical {μAB : Measure (ℝ × ℝ)} {μX : Measure ℝ}
    (hLaw : IsPerpetuityLaw μAB μX) {f : ℝ → ℝ} {subseq : ℕ → ℕ} {c_star : ℝ}
    (hf_uc : UniformContinuous f) (hf_bdd : ∃ C : ℝ, ∀ x, |f x| ≤ C)
    (hsub : StrictMono subseq)
    (hContr_Q : ∀ᵐ z ∂(Measure.infinitePi fun _ : ℕ ↦ μAB),
      Tendsto (fun n : ℕ ↦ ∏ j ∈ Finset.range n, (z j).1) atTop (𝓝 0))
    (hc_star : ∀ᵐ z ∂(Measure.infinitePi fun _ : ℕ ↦ μAB),
      canShiftedCesaroLimsup f subseq 0 z = c_star) :
    ∫ x, f x ∂μX ≤ c_star := by
  let _ : IsProbabilityMeasure μAB := hLaw.isProbabilityMeasure_left
  let _ : IsProbabilityMeasure μX := hLaw.isProbabilityMeasure_right
  obtain ⟨M, hM⟩ := hf_bdd
  have hf_meas : Measurable f := hf_uc.continuous.measurable
  let Q : Measure (ℕ → ℝ × ℝ) := Measure.infinitePi fun _ : ℕ ↦ μAB
  let Pstar : Measure (ℝ × (ℕ → ℝ × ℝ)) := μX.prod Q
  let Astar : ℕ → ℝ × (ℕ → ℝ × ℝ) → ℝ := fun k p ↦ (p.2 k).1
  let Bstar : ℕ → ℝ × (ℕ → ℝ × ℝ) → ℝ := fun k p ↦ (p.2 k).2
  let Xstar : ℕ → ℝ × (ℕ → ℝ × ℝ) → ℝ := affineRecursion Astar Bstar Prod.fst
  let G : ℕ → ℝ × (ℕ → ℝ × ℝ) → ℝ :=
    fun m p ↦ cesaroAvg (fun k ↦ f (Xstar (subseq k) p)) m
  have hsnd_Pstar : Pstar.map Prod.snd = Q := Measure.snd_prod
  have hAB_map : ∀ k, Pstar.map (fun p ↦ (Astar k p, Bstar k p)) = μAB := fun k ↦ by
    change Pstar.map ((fun z : ℕ → ℝ × ℝ ↦ z k) ∘ Prod.snd) = μAB
    rw [← Measure.map_map (measurable_pi_apply k) measurable_snd, hsnd_Pstar,
      Measure.infinitePi_map_eval]
  have hSeq_indep : iIndepFun (fun k (p : ℝ × (ℕ → ℝ × ℝ)) ↦ (Astar k p, Bstar k p)) Pstar := by
    have hm : ∀ k, Measurable (fun p : ℝ × (ℕ → ℝ × ℝ) ↦ (Astar k p, Bstar k p)) :=
      fun k ↦ (measurable_pi_apply k).comp measurable_snd
    rw [iIndepFun_iff_map_fun_eq_infinitePi_map hm]
    simpa only [Astar, Bstar, Prod.mk.eta, hAB_map] using hsnd_Pstar
  have hstat : ∀ n : ℕ, Pstar.map (Xstar n) = μX :=
    map_affineRecursion_eq_of_isPerpetuityLaw hLaw
      (fun k ↦ ((measurable_pi_apply k).comp measurable_snd).aemeasurable) hAB_map hSeq_indep
      measurable_fst.aemeasurable Measure.fst_prod (indepFun_prod measurable_id measurable_id)
  have hXstar_meas : ∀ n : ℕ, Measurable (Xstar n) :=
    measurable_affineRecursion
      (fun k ↦ measurable_fst.comp ((measurable_pi_apply k).comp measurable_snd))
      (fun k ↦ measurable_snd.comp ((measurable_pi_apply k).comp measurable_snd))
      measurable_fst
  have hG_meas : ∀ m : ℕ, Measurable (G m) := fun m ↦
    measurable_const.mul (Finset.measurable_sum (Finset.range (m + 1)) fun k _ ↦
      hf_meas.comp (hXstar_meas (subseq k)))
  have hG_abs : ∀ m p, |G m p| ≤ M := fun m p ↦ abs_cesaroAvg_le (fun k ↦ hM _) m
  have hfX_int : ∀ n : ℕ, Integrable (fun p ↦ f (Xstar n p)) Pstar := fun n ↦
    Integrable.of_bound (hf_meas.comp (hXstar_meas n)).aestronglyMeasurable M
      (ae_of_all _ fun p ↦ by rw [Real.norm_eq_abs]; exact hM _)
  have hG_int : ∀ m : ℕ, Integrable (G m) Pstar := fun m ↦
    Integrable.const_mul (integrable_finsetSum _ fun k _ ↦ hfX_int (subseq k)) _
  have hG_integral : ∀ m : ℕ, ∫ p, G m p ∂Pstar = ∫ x, f x ∂μX := fun m ↦ by
    have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    dsimp only [G, cesaroAvg]
    rw [integral_const_mul, integral_finsetSum _ fun k _ ↦ hfX_int (subseq k)]
    have hterm : ∀ k : ℕ, ∫ p, f (Xstar (subseq k) p) ∂Pstar = ∫ x, f x ∂μX := fun k ↦ by
      rw [← hstat (subseq k),
        integral_map (hXstar_meas (subseq k)).aemeasurable hf_meas.aestronglyMeasurable]
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    field_simp [hm_pos.ne']
  have hzero_eq : ∀ n (p : ℝ × (ℕ → ℝ × ℝ)),
      affineRecursion Astar Bstar 0 n p = canShiftRec 0 n p.2 := fun n p ↦ by
    have hrec : ∀ m : ℕ, affineRecursion Astar Bstar 0 m p =
        affineRecursion (fun j (z : ℕ → ℝ × ℝ) ↦ (z j).1) (fun j z ↦ (z j).2) 0 m p.2 := fun m ↦ by
      induction m with
      | zero => simp [affineRecursion_zero]
      | succ m ih => simp [affineRecursion_succ, Astar, Bstar, ih]
    simpa [canShiftRec] using hrec n
  have hsnd_mp : MeasurePreserving Prod.snd Pstar Q := ⟨measurable_snd, hsnd_Pstar⟩
  have hG_lim_ae : ∀ᵐ p ∂Pstar, limsup (fun m ↦ G m p) atTop = c_star := by
    filter_upwards [hsnd_mp.quasiMeasurePreserving.ae hContr_Q,
      hsnd_mp.quasiMeasurePreserving.ae hc_star] with p hp_contr hp_c
    have hdiff_p : Tendsto (fun k : ℕ ↦ Xstar (subseq k) p - canShiftRec 0 (subseq k) p.2)
        atTop (𝓝 0) := by
      have hmul : Tendsto (fun k : ℕ ↦ (∏ j ∈ Finset.range (subseq k), (p.2 j).1) * p.1)
          atTop (𝓝 0) := by
        simpa only [zero_mul, Function.comp_def] using
          (hp_contr.comp hsub.tendsto_atTop).mul_const p.1
      refine hmul.congr fun k ↦ ?_
      have hsub_rec := affineRecursion_sub_affineRecursion Astar Bstar Prod.fst 0 (subseq k) p
      rw [hzero_eq] at hsub_rec
      simpa only [Pi.zero_apply, sub_zero] using hsub_rec.symm
    exact (limsup_cesaroAvg_eq_of_tendsto_sub_zero hf_uc ⟨M, hM⟩ hdiff_p).trans hp_c
  have hint_f_le : |∫ x, f x ∂μX| ≤ M := by
    calc |∫ x, f x ∂μX|
      _ = ‖∫ x, f x ∂μX‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ x, ‖f x‖ ∂μX := norm_integral_le_integral_norm f
      _ ≤ ∫ _x, M ∂μX := integral_mono
          (Integrable.of_bound hf_meas.aestronglyMeasurable M
            (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hM x)).norm
          (integrable_const M) (fun x ↦ by rw [Real.norm_eq_abs]; exact hM x)
      _ = M := by simp
  have hlint_eq : ∀ m : ℕ,
      ∫⁻ p, ENNReal.ofReal (M - G m p) ∂Pstar = ENNReal.ofReal (M - ∫ x, f x ∂μX) := fun m ↦ by
    have hint_sub : Integrable (fun p ↦ M - G m p) Pstar := (integrable_const M).sub (hG_int m)
    rw [← ofReal_integral_eq_lintegral_ofReal hint_sub
      (ae_of_all _ fun p ↦ sub_nonneg.mpr (abs_le.mp (hG_abs m p)).2),
      integral_sub (integrable_const M) (hG_int m), hG_integral m]
    simp
  have hfatou : ENNReal.ofReal (M - c_star) ≤ ENNReal.ofReal (M - ∫ x, f x ∂μX) := by
    have hae_ofReal : (fun _ : ℝ × (ℕ → ℝ × ℝ) ↦ ENNReal.ofReal (M - c_star)) =ᵐ[Pstar]
        fun p ↦ ENNReal.ofReal (M - limsup (fun m ↦ G m p) atTop) :=
      hG_lim_ae.mono fun _ hp ↦ by dsimp only; rw [hp]
    calc ENNReal.ofReal (M - c_star)
      _ = ∫⁻ _p, ENNReal.ofReal (M - c_star) ∂Pstar := by simp
      _ = ∫⁻ p, ENNReal.ofReal (M - limsup (fun m ↦ G m p) atTop) ∂Pstar :=
        lintegral_congr_ae hae_ofReal
      _ ≤ ∫⁻ p, liminf (fun m ↦ ENNReal.ofReal (M - G m p)) atTop ∂Pstar :=
        lintegral_mono fun p ↦ ofReal_sub_limsup_le_liminf_ofReal_sub (fun m ↦ hG_abs m p)
      _ ≤ liminf (fun m ↦ ∫⁻ p, ENNReal.ofReal (M - G m p) ∂Pstar) atTop :=
        lintegral_liminf_le fun m ↦ ((measurable_const.sub (hG_meas m)).ennreal_ofReal)
      _ = ENNReal.ofReal (M - ∫ x, f x ∂μX) := by simp_rw [hlint_eq, liminf_const]
  have hreal_le : M - c_star ≤ M - ∫ x, f x ∂μX :=
    (ENNReal.ofReal_le_ofReal_iff (sub_nonneg.mpr (abs_le.mp hint_f_le).2)).mp hfatou
  linarith

end CanonicalProductSpace

/-! ### 3. Main Subsequence Cesàro Limit-Superior Lower Bounds -/

section MainTheorems

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Almost-sure subsequence Cesàro limit-superior lower bound for a contracting perpetuity triple
`(A, B, X)` along an i.i.d.-driven forward affine recursion `affineRecursion Aseq Bseq X₀` with an
arbitrary initial function `X₀ : Ω → ℝ`, a bounded uniformly continuous test function `f : ℝ → ℝ`,
and a strictly increasing subsequence `subseq : ℕ → ℕ`. -/
theorem ae_integral_le_limsup_cesaro_affineRecursion {A B X : Ω → ℝ} {Aseq Bseq : ℕ → Ω → ℝ}
    {X₀ : Ω → ℝ} {f : ℝ → ℝ} {subseq : ℕ → ℕ}
    (hPerp : IsPerpetuityFun A B X P)
    (hIndep : iIndepFun (fun k ω ↦ (Aseq k ω, Bseq k ω)) P)
    (hIdent : ∀ k, IdentDistrib (fun ω ↦ (Aseq k ω, Bseq k ω)) (fun ω ↦ (A ω, B ω)) P P)
    (hContr : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ ∏ j ∈ Finset.range n, Aseq j ω) atTop (𝓝 0))
    (hf_uc : UniformContinuous f)
    (hf_bdd : ∃ C : ℝ, ∀ x, |f x| ≤ C)
    (hsub : StrictMono subseq) :
    ∀ᵐ ω ∂P, ∫ x, f x ∂(P.map X) ≤
      limsup (fun m : ℕ ↦ (1 / ((m : ℝ) + 1)) *
        ∑ k ∈ Finset.range (m + 1), f (affineRecursion Aseq Bseq X₀ (subseq k) ω)) atTop := by
  obtain ⟨_, _, _, _, hLaw⟩ := isPerpetuityFun_iff_isPerpetuityLaw.mp hPerp
  let μAB : Measure (ℝ × ℝ) := P.map (fun ω ↦ (A ω, B ω))
  let Q : Measure (ℕ → ℝ × ℝ) := Measure.infinitePi fun _ : ℕ ↦ μAB
  let W : Ω → ℕ → ℝ × ℝ := fun ω k ↦ (Aseq k ω, Bseq k ω)
  have hW_i : ∀ k, AEMeasurable (fun ω ↦ (Aseq k ω, Bseq k ω)) P :=
    fun k ↦ (hIdent k).aemeasurable_fst
  have hW_meas : AEMeasurable W P := aemeasurable_pi_iff.2 hW_i
  have hW_map : P.map W = Q := by
    rw [hIndep.map_fun_eq_infinitePi_map₀' hW_i]
    congr 1; funext k; exact (hIdent k).map_eq
  have hm_contr : MeasurableSet
      {z : ℕ → ℝ × ℝ | Tendsto (fun n : ℕ ↦ ∏ j ∈ Finset.range n, (z j).1) atTop (𝓝 0)} :=
    measurableSet_tendsto (𝓝 (0 : ℝ)) fun n ↦
      Finset.measurable_prod (Finset.range n) fun j _ ↦
        measurable_fst.comp (measurable_pi_apply j)
  have hContr_Q : ∀ᵐ z ∂Q, Tendsto (fun n : ℕ ↦ ∏ j ∈ Finset.range n, (z j).1) atTop (𝓝 0) := by
    rw [← hW_map]
    exact (ae_map_iff hW_meas hm_contr).mpr hContr
  obtain ⟨c_star, hc_Q⟩ := ae_canShiftedCesaroLimsup_zero_eq_const μAB hf_uc hf_bdd hsub hContr_Q
  have hint_le : ∫ x, f x ∂(P.map X) ≤ c_star :=
    integral_le_of_isPerpetuityLaw_canonical hLaw hf_uc hf_bdd hsub hContr_Q hc_Q
  have hm_c : MeasurableSet {z : ℕ → ℝ × ℝ | canShiftedCesaroLimsup f subseq 0 z = c_star} :=
    measurableSet_eq_fun (measurable_canShiftedCesaroLimsup hf_uc.continuous.measurable subseq 0)
      measurable_const
  have hc_P : ∀ᵐ ω ∂P, canShiftedCesaroLimsup f subseq 0 (W ω) = c_star := by
    change ∀ᵐ z ∂Q, canShiftedCesaroLimsup f subseq 0 z = c_star at hc_Q
    rw [← hW_map] at hc_Q
    exact (ae_map_iff hW_meas hm_c).mp hc_Q
  have hY0_W : ∀ n ω, canShiftRec 0 n (W ω) = affineRecursion Aseq Bseq 0 n ω := fun n ω ↦ by
    have hrec : ∀ m : ℕ,
        affineRecursion (fun j (z : ℕ → ℝ × ℝ) ↦ (z j).1) (fun j z ↦ (z j).2) 0 m (W ω) =
          affineRecursion Aseq Bseq 0 m ω := fun m ↦ by
      induction m with
      | zero => simp [affineRecursion_zero]
      | succ m ih => simp [affineRecursion_succ, W, ih]
    simpa [canShiftRec] using hrec n
  filter_upwards [hContr, hc_P] with ω hω_contr hω_c
  have hdiff_ω : Tendsto (fun k : ℕ ↦
      affineRecursion Aseq Bseq X₀ (subseq k) ω - canShiftRec 0 (subseq k) (W ω)) atTop (𝓝 0) := by
    have hmul : Tendsto (fun k : ℕ ↦ (∏ j ∈ Finset.range (subseq k), Aseq j ω) * X₀ ω)
        atTop (𝓝 0) := by
      simpa only [zero_mul, Function.comp_def] using
        (hω_contr.comp hsub.tendsto_atTop).mul_const (X₀ ω)
    refine hmul.congr fun k ↦ ?_
    rw [hY0_W]
    have hsub_rec := affineRecursion_sub_affineRecursion Aseq Bseq X₀ 0 (subseq k) ω
    simpa only [Pi.zero_apply, sub_zero] using hsub_rec.symm
  have hlim_eq :
      limsup (cesaroAvg (fun k ↦ f (affineRecursion Aseq Bseq X₀ (subseq k) ω))) atTop =
        c_star :=
    (limsup_cesaroAvg_eq_of_tendsto_sub_zero hf_uc hf_bdd hdiff_ω).trans hω_c
  exact hint_le.trans_eq hlim_eq.symm

/-- 1-indexed `(1 / m)` subsequence Cesàro limit-superior lower bound over `Finset.Icc 1 m` for a
contracting perpetuity triple `(A, B, X)` along `affineRecursion Aseq Bseq X₀` with an arbitrary
initial function `X₀ : Ω → ℝ`, a bounded uniformly continuous `f : ℝ → ℝ`, and a strictly
increasing subsequence `subseq : ℕ → ℕ`. -/
theorem ae_integral_le_limsup_cesaro_Icc_affineRecursion {A B X : Ω → ℝ} {Aseq Bseq : ℕ → Ω → ℝ}
    {X₀ : Ω → ℝ} {f : ℝ → ℝ} {subseq : ℕ → ℕ}
    (hPerp : IsPerpetuityFun A B X P)
    (hIndep : iIndepFun (fun k ω ↦ (Aseq k ω, Bseq k ω)) P)
    (hIdent : ∀ k, IdentDistrib (fun ω ↦ (Aseq k ω, Bseq k ω)) (fun ω ↦ (A ω, B ω)) P P)
    (hContr : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ ∏ j ∈ Finset.range n, Aseq j ω) atTop (𝓝 0))
    (hf_uc : UniformContinuous f)
    (hf_bdd : ∃ C : ℝ, ∀ x, |f x| ≤ C)
    (hsub : StrictMono subseq) :
    ∀ᵐ ω ∂P, ∫ x, f x ∂(P.map X) ≤
      limsup (fun m : ℕ ↦ (1 / (m : ℝ)) *
        ∑ k ∈ Finset.Icc 1 m, f (affineRecursion Aseq Bseq X₀ (subseq k) ω)) atTop := by
  have hsub' : StrictMono (fun k : ℕ ↦ subseq (k + 1)) :=
    fun i j hij ↦ hsub (Nat.add_lt_add_right hij 1)
  filter_upwards [ae_integral_le_limsup_cesaro_affineRecursion (X₀ := X₀)
    hPerp hIndep hIdent hContr hf_uc hf_bdd hsub'] with ω hω
  let u : ℕ → ℝ := fun m ↦ (1 / (m : ℝ)) *
    ∑ k ∈ Finset.Icc 1 m, f (affineRecursion Aseq Bseq X₀ (subseq k) ω)
  have hu_succ : ∀ m : ℕ, u (m + 1) = (1 / ((m : ℝ) + 1)) *
      ∑ k ∈ Finset.range (m + 1), f (affineRecursion Aseq Bseq X₀ (subseq (k + 1)) ω) := fun m ↦ by
    dsimp only [u]
    rw [Nat.cast_add, Nat.cast_one]
    congr 1
    refine Finset.sum_bij (fun k _ ↦ k - 1)
      (fun k hk ↦ by rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega)
      (fun k₁ hk₁ k₂ hk₂ h ↦ by rw [Finset.mem_Icc] at hk₁ hk₂; omega)
      (fun j hj ↦ ⟨j + 1, by rw [Finset.mem_range] at hj; rw [Finset.mem_Icc]; omega, by omega⟩)
      (fun k hk ↦ by rw [Finset.mem_Icc] at hk; congr 3; omega)
  have hshift := limsup_add_nat u 1
  simp_rw [hu_succ] at hshift
  exact hω.trans_eq hshift

/-- 1-indexed `(1 / (m + 1))` subsequence Cesàro limit-superior lower bound over `Finset.Icc 1 m`
for a contracting perpetuity triple `(A, B, X)` along `affineRecursion Aseq Bseq X₀` with an
arbitrary initial function `X₀ : Ω → ℝ`, a bounded uniformly continuous `f : ℝ → ℝ`, and a strictly
increasing subsequence `subseq : ℕ → ℕ`. -/
theorem ae_integral_le_limsup_cesaro_succ_Icc_affineRecursion {A B X : Ω → ℝ}
    {Aseq Bseq : ℕ → Ω → ℝ} {X₀ : Ω → ℝ} {f : ℝ → ℝ} {subseq : ℕ → ℕ}
    (hPerp : IsPerpetuityFun A B X P)
    (hIndep : iIndepFun (fun k ω ↦ (Aseq k ω, Bseq k ω)) P)
    (hIdent : ∀ k, IdentDistrib (fun ω ↦ (Aseq k ω, Bseq k ω)) (fun ω ↦ (A ω, B ω)) P P)
    (hContr : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ ∏ j ∈ Finset.range n, Aseq j ω) atTop (𝓝 0))
    (hf_uc : UniformContinuous f)
    (hf_bdd : ∃ C : ℝ, ∀ x, |f x| ≤ C)
    (hsub : StrictMono subseq) :
    ∀ᵐ ω ∂P, ∫ x, f x ∂(P.map X) ≤
      limsup (fun m : ℕ ↦ (1 / ((m : ℝ) + 1)) *
        ∑ k ∈ Finset.Icc 1 m, f (affineRecursion Aseq Bseq X₀ (subseq k) ω)) atTop := by
  filter_upwards [ae_integral_le_limsup_cesaro_affineRecursion (X₀ := X₀)
    hPerp hIndep hIdent hContr hf_uc hf_bdd hsub] with ω hω
  let c0 : ℕ → ℝ := fun m ↦ (1 / ((m : ℝ) + 1)) *
    ∑ k ∈ Finset.range (m + 1), f (affineRecursion Aseq Bseq X₀ (subseq k) ω)
  let c1 : ℕ → ℝ := fun m ↦ (1 / ((m : ℝ) + 1)) *
    ∑ k ∈ Finset.Icc 1 m, f (affineRecursion Aseq Bseq X₀ (subseq k) ω)
  have hrange_eq : ∀ m : ℕ, Finset.range (m + 1) = insert 0 (Finset.Icc 1 m) := fun m ↦ by
    ext k
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  have hdiff : Tendsto (fun m : ℕ ↦ c0 m - c1 m) atTop (𝓝 0) := by
    have hmul : Tendsto (fun m : ℕ ↦
        (1 / ((m : ℝ) + 1)) * f (affineRecursion Aseq Bseq X₀ (subseq 0) ω)) atTop (𝓝 0) := by
      simpa only [zero_mul] using
        tendsto_one_div_add_atTop_nhds_zero_nat.mul_const
          (f (affineRecursion Aseq Bseq X₀ (subseq 0) ω))
    refine hmul.congr fun m ↦ ?_
    dsimp only [c0, c1]
    rw [hrange_eq m, Finset.sum_insert (by simp)]
    ring
  have hlim_eq : limsup c0 atTop = limsup c1 atTop :=
    limsup_eq_of_tendsto_sub_zero
      (isBoundedUnder_cesaro_affineRecursion Aseq Bseq X₀ hf_bdd subseq ω)
      (isBoundedUnder_cesaro_succ_Icc_affineRecursion Aseq Bseq X₀ hf_bdd subseq ω)
      hdiff
  exact hω.trans_eq hlim_eq

end MainTheorems

end PaperLib.ProbabilityTheory
