module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

import PaperLib.Analysis.CoronaCauchyBeltrami.DenjoyWhitney
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Covering.Vitali

/-!
# Garnett–Jones Smooth Hysteresis Cutoff on the Upper Half-Plane

This module constructs the Garnett–Jones smooth hysteresis cutoff on the upper half-plane
$\mathbb{C}_+ = \{z \in \mathbb{C} : \mathrm{Im}\, z > 0\}$ associated to an arbitrary
compact subset $E \subseteq \mathbb{R}$, building on the Whitney grid, Poisson kernel
estimates, and smooth partition of unity in
`PaperLib.Analysis.CoronaCauchyBeltrami.DenjoyWhitney`.

Given a threshold $\varepsilon_0 \in (0, 1/2)$, we construct $\varepsilon_1 \in (0, \varepsilon_0)$
and a universal Carleson constant $C > 0$ such that for every compact $E \subseteq \mathbb{R}$
there is a $C^\infty$ function $\eta : \mathbb{C} \to \mathbb{R}$ on $\mathbb{C}_+$ satisfying
$0 \le \eta \le 1$, $\eta = 1$ where harmonic measure $\omega(\cdot, E) \ge \varepsilon_0$,
$\eta = 0$ where $\omega(\cdot, E) \le \varepsilon_1$, bounded support in $\mathbb{C}_+$, globally
integrable gradient on $\mathbb{C}_+$, and the Carleson gradient estimate
$\int_{Q([a,b])} \|D\eta(z)\|\,dz \le C(b - a)$ for every interval $[a, b] \subset \mathbb{R}$.

## Main declarations

- `Complex.Denjoy.exists_hysteresis_cutoff`: existence of the Garnett–Jones smooth hysteresis cutoff
  with Carleson gradient bound.
-/

open Set Metric Filter MeasureTheory Real
open scoped ENNReal NNReal Topology ContDiff

namespace Complex.Denjoy

private lemma zpow_two_pos (n : ℤ) : (0 : ℝ) < (2 : ℝ) ^ n := by positivity

private lemma zpow_two_sub_nat (m : ℤ) (i : ℕ) :
    (2 : ℝ) ^ (m - (i : ℤ)) = (2 : ℝ) ^ m * (1 / 2 : ℝ) ^ i := by
  rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast, one_div, inv_pow, div_eq_mul_inv]

private lemma int_mul_zpow_lt_iff {a b n m : ℤ} (h : n ≤ m) :
    (a : ℝ) * (2 : ℝ) ^ n < (b : ℝ) * (2 : ℝ) ^ m ↔ a < b * (2 : ℤ) ^ (m - n).toNat := by
  rw [zpow_two_eq_mul_of_le h, ← mul_assoc, mul_lt_mul_iff_left₀ (zpow_two_pos n)]; norm_cast

private lemma int_mul_zpow_lt_iff' {a b n m : ℤ} (h : n ≤ m) :
    (b : ℝ) * (2 : ℝ) ^ m < (a : ℝ) * (2 : ℝ) ^ n ↔ b * (2 : ℤ) ^ (m - n).toNat < a := by
  rw [zpow_two_eq_mul_of_le h, ← mul_assoc, mul_lt_mul_iff_left₀ (zpow_two_pos n)]; norm_cast

/-! ### Section 1: Hysteresis Labeling and Switch-Cube Carleson Packing -/

private noncomputable def labelAux (E : Set ℝ) (α₁ α₂ : ℝ) (Nmax : ℤ) : ℕ → ℤ → Bool
  | 0, _ => false
  | d + 1, k =>
      let n : ℤ := Nmax - (d + 1 : ℕ)
      if α₂ ≤ harmonicMeasure E (whitneyPt n k) then true
      else if harmonicMeasure E (whitneyPt n k) ≤ α₁ then false
      else labelAux E α₁ α₂ Nmax d (k / 2)

private noncomputable def label (E : Set ℝ) (α₁ α₂ : ℝ) (Nmax : ℤ) (n k : ℤ) : Bool :=
  if n < Nmax then labelAux E α₁ α₂ Nmax (Nmax - n).toNat k else false

private lemma label_of_ge (E : Set ℝ) (α₁ α₂ : ℝ) (Nmax : ℤ) {n : ℤ} (hn : Nmax ≤ n) (k : ℤ) :
    label E α₁ α₂ Nmax n k = false := by simp [label, not_lt.mpr hn]

private lemma label_eq_of_lt (E : Set ℝ) (α₁ α₂ : ℝ) (Nmax : ℤ) {n : ℤ} (hn : n < Nmax) (k : ℤ) :
    label E α₁ α₂ Nmax n k =
      if α₂ ≤ harmonicMeasure E (whitneyPt n k) then true
      else if harmonicMeasure E (whitneyPt n k) ≤ α₁ then false
      else label E α₁ α₂ Nmax (n + 1) (k / 2) := by
  simp only [label, hn, ↓reduceIte]
  rw [show (Nmax - n).toNat = (Nmax - (n + 1)).toNat + 1 by omega, labelAux]
  simp only [show Nmax - (((Nmax - (n + 1)).toNat + 1 : ℕ) : ℤ) = n by omega]
  by_cases h1 : n + 1 < Nmax
  · simp [h1]
  · simp [h1, show (Nmax - (n + 1)).toNat = 0 by omega, labelAux]

private lemma lt_Nmax_of_label_true {E : Set ℝ} {α₁ α₂ : ℝ} {Nmax n k : ℤ}
    (h : label E α₁ α₂ Nmax n k = true) : n < Nmax := by
  by_contra hge; rw [label_of_ge E α₁ α₂ Nmax (not_lt.mp hge)] at h; exact Bool.false_ne_true h

private lemma alpha1_lt_of_label_true {E : Set ℝ} {α₁ α₂ : ℝ} (hα : α₁ < α₂) {Nmax n k : ℤ}
    (h : label E α₁ α₂ Nmax n k = true) : α₁ < harmonicMeasure E (whitneyPt n k) := by
  rw [label_eq_of_lt E α₁ α₂ Nmax (lt_Nmax_of_label_true h)] at h
  by_contra hle; push Not at hle; simp [not_le.mpr (lt_of_le_of_lt hle hα), hle] at h

private lemma ge_alpha2_of_switchOn {E : Set ℝ} {α₁ α₂ : ℝ} {Nmax n k : ℤ}
    (h1 : label E α₁ α₂ Nmax n k = true) (h2 : label E α₁ α₂ Nmax (n + 1) (k / 2) = false) :
    α₂ ≤ harmonicMeasure E (whitneyPt n k) := by
  rw [label_eq_of_lt E α₁ α₂ Nmax (lt_Nmax_of_label_true h1), h2] at h1
  by_contra hlt; simp [hlt] at h1

private lemma le_alpha1_of_switchOff {E : Set ℝ} {α₁ α₂ : ℝ} {Nmax n k : ℤ}
    (h1 : label E α₁ α₂ Nmax n k = false) (h2 : label E α₁ α₂ Nmax (n + 1) (k / 2) = true) :
    harmonicMeasure E (whitneyPt n k) ≤ α₁ := by
  rw [label_eq_of_lt E α₁ α₂ Nmax (by have := lt_Nmax_of_label_true h2; omega), h2] at h1
  by_contra hgt; split_ifs at h1

private noncomputable def isSwitch (E : Set ℝ) (α₁ α₂ : ℝ) (Nmax n k : ℤ) : Bool :=
  label E α₁ α₂ Nmax n k != label E α₁ α₂ Nmax (n + 1) (k / 2)

private lemma disjoint_descendants_sum_le {n₀ k₀ : ℤ} {F : Finset (ℤ × ℤ)}
    (hsub : ∀ p ∈ F, dyadicI p.1 p.2 ⊆ dyadicI n₀ k₀)
    (hdisj : (F : Set (ℤ × ℤ)).PairwiseDisjoint (fun p ↦ dyadicI p.1 p.2)) :
    ∑ p ∈ F, (2 : ℝ) ^ p.1 ≤ (2 : ℝ) ^ n₀ := by
  have hvol : ∑ p ∈ F, volume (dyadicI p.1 p.2) ≤ volume (dyadicI n₀ k₀) := by
    rw [← measure_biUnion_finset hdisj (fun _ _ ↦ measurableSet_Ico)]
    exact measure_mono (Set.iUnion₂_subset fun p hp ↦ hsub p hp)
  simp only [volume_dyadicI] at hvol
  rw [← ENNReal.ofReal_sum_of_nonneg (fun p _ ↦ (zpow_two_pos p.1).le)] at hvol
  exact (ENNReal.ofReal_le_ofReal_iff (zpow_two_pos n₀).le).mp hvol

private lemma local_density_of_switchOn {E : Set ℝ} (hE : IsCompact E)
    {α₁ α₂ : ℝ} (hα₂_pos : 0 < α₂) (hα₂_lt : α₂ < 1) (hα₁_eq : α₁ = α₂ ^ 2 / 2000)
    {n₀ k₀ n k : ℤ} (hlow : harmonicMeasure E (whitneyPt n₀ k₀) ≤ α₁)
    (hlt : n < n₀) (hsub : dyadicI n k ⊆ dyadicI n₀ k₀)
    (hhigh : α₂ ≤ harmonicMeasure E (whitneyPt n k)) :
    (3 * Real.pi * α₂ / 16) * (2 : ℝ) ^ n ≤
      volume.real (E ∩ tripleI n₀ k₀ ∩
        Metric.closedBall (whitneyPt n k).re ((8 / (Real.pi * α₂)) * (2 : ℝ) ^ n)) := by
  set z₀ := whitneyPt n₀ k₀; set zG := whitneyPt n k; set I₃ := tripleI n₀ k₀
  set K₀ := 8 / (Real.pi * α₂); set B := Metric.closedBall zG.re (K₀ * (2 : ℝ) ^ n)
  have hI₃_meas : MeasurableSet I₃ := measurableSet_Ico
  have hz₀_im : 0 < z₀.im := by simp only [z₀, whitneyPt_im]; positivity
  have hzG_im : 0 < zG.im := by simp only [zG, whitneyPt_im]; positivity
  have hI_E := integrableOn_poissonKernel hE hzG_im
  have hI_E0 := integrableOn_poissonKernel hE hz₀_im
  have h2n_le : (2 : ℝ) ^ n ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ n₀ :=
    (zpow_le_zpow_right₀ (by norm_num) (by omega : n ≤ n₀ - 1)).trans (zpow_two_pred n₀).le
  have hxc : |zG.re - z₀.re| ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ n₀ := by
    have hmid : zG.re ∈ dyadicI n₀ k₀ :=
      hsub ⟨by simp only [zG, whitneyPt_re]; nlinarith [zpow_two_pos n],
        by simp only [zG, whitneyPt_re]; push_cast; nlinarith [zpow_two_pos n]⟩
    have h1 := hmid.1; have h2 := hmid.2.le; push_cast at h2
    simp only [z₀, whitneyPt_re]; rw [abs_le]; exact ⟨by linarith, by linarith⟩
  have hfar : ∀ t ∈ E \ I₃, poissonKernel zG t ≤ (3 / 2 : ℝ) * poissonKernel z₀ t := by
    intro t ht
    have ht_out : (3 / 2 : ℝ) * (2 : ℝ) ^ n₀ ≤ |t - z₀.re| := by
      have hnot : ¬(((k₀ - 1 : ℤ) : ℝ) * (2 : ℝ) ^ n₀ ≤ t ∧
          t < ((k₀ + 2 : ℤ) : ℝ) * (2 : ℝ) ^ n₀) := ht.2
      rw [not_and_or, not_le, not_lt] at hnot; simp only [z₀, whitneyPt_re]
      rcases hnot with hlt' | hge'
      · push_cast at hlt'; rw [abs_of_neg (by linarith [zpow_two_pos n₀])]; linarith
      · push_cast at hge'; rw [abs_of_nonneg (by linarith [zpow_two_pos n₀])]; linarith
    have htri : |t - z₀.re| ≤ |t - zG.re| + |zG.re - z₀.re| := by
      simpa [sub_add_sub_cancel] using abs_add_le (t - zG.re) (zG.re - z₀.re)
    have hsq_dist : (4 / 9 : ℝ) * (z₀.re - t) ^ 2 ≤ (zG.re - t) ^ 2 := by
      have h2 : ((2 / 3 : ℝ) * |t - z₀.re|) ^ 2 ≤ |t - zG.re| ^ 2 := by
        nlinarith [abs_nonneg (t - z₀.re), abs_nonneg (t - zG.re)]
      rw [mul_pow, sq_abs, sq_abs] at h2
      nlinarith [show (t - z₀.re) ^ 2 = (z₀.re - t) ^ 2 by ring,
        show (t - zG.re) ^ 2 = (zG.re - t) ^ 2 by ring]
    have hy0_sq : z₀.im ^ 2 ≤ (1 / 4 : ℝ) * (z₀.re - t) ^ 2 := by
      have hy0_le : z₀.im ≤ (1 / 2 : ℝ) * |t - z₀.re| := by
        have : z₀.im = (3 / 4 : ℝ) * (2 : ℝ) ^ n₀ := rfl; linarith
      have h1 : z₀.im ^ 2 ≤ ((1 / 2 : ℝ) * |t - z₀.re|) ^ 2 := by
        nlinarith [abs_nonneg (t - z₀.re)]
      rw [mul_pow, sq_abs] at h1; nlinarith [show (t - z₀.re) ^ 2 = (z₀.re - t) ^ 2 by ring]
    have hyG_le : zG.im ≤ (1 / 2 : ℝ) * z₀.im := by simp only [zG, z₀, whitneyPt_im]; linarith
    rw [poissonKernel_def, poissonKernel_def]
    rw [show (3 / 2 : ℝ) * ((1 / Real.pi) * (z₀.im / ((z₀.re - t) ^ 2 + z₀.im ^ 2))) =
        (1 / Real.pi) * ((3 / 2 : ℝ) * (z₀.im / ((z₀.re - t) ^ 2 + z₀.im ^ 2))) by ring]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    have hden : (z₀.re - t) ^ 2 + z₀.im ^ 2 ≤ 3 * ((zG.re - t) ^ 2 + zG.im ^ 2) := by
      nlinarith [sq_nonneg zG.im]
    nlinarith [sq_nonneg (zG.re - t), sq_nonneg zG.im]
  have hfar_int : ∫ t in E \ I₃, poissonKernel zG t ≤ (3 / 2 : ℝ) * α₁ :=
    calc ∫ t in E \ I₃, poissonKernel zG t
        ≤ (3 / 2 : ℝ) * ∫ t in E \ I₃, poissonKernel z₀ t := by
          rw [← integral_const_mul]
          exact setIntegral_mono_on (hI_E.mono_set sdiff_subset)
            ((hI_E0.mono_set sdiff_subset).const_mul _) (hE.measurableSet.diff hI₃_meas) hfar
      _ ≤ (3 / 2 : ℝ) * α₁ := mul_le_mul_of_nonneg_left ((setIntegral_mono_set hI_E0
          (ae_of_all _ (poissonKernel_nonneg hz₀_im)) sdiff_subset.eventuallySubset).trans hlow)
          (by norm_num)
  have hsplit1 : (∫ t in E ∩ I₃, poissonKernel zG t) + (∫ t in E \ I₃, poissonKernel zG t) =
      harmonicMeasure E zG := by
    rw [← setIntegral_union (disjoint_sdiff_self_right.mono_left inter_subset_right)
      (hE.measurableSet.diff hI₃_meas) (hI_E.mono_set inter_subset_left)
      (hI_E.mono_set sdiff_subset), Set.inter_union_sdiff]; rfl
  have htail : ∫ t in (E ∩ I₃) \ B, poissonKernel zG t ≤ α₂ / 4 := by
    have h1 := setIntegral_mono_set (hI_E.mono_set sdiff_subset)
      (ae_of_all _ (poissonKernel_nonneg hzG_im))
      (show (E ∩ I₃) \ B ⊆ E \ B from fun _ ht ↦ ⟨ht.1.1, ht.2⟩).eventuallySubset
    have h2 := harmonicMeasure_tail_le hE hzG_im (by positivity : 0 < K₀ * (2 : ℝ) ^ n)
    have h3 : 2 * zG.im / (Real.pi * (K₀ * (2 : ℝ) ^ n)) = 3 * α₂ / 16 := by
      simp only [zG, whitneyPt_im, K₀]
      have h1 : (2 : ℝ) ^ n ≠ 0 := (zpow_two_pos n).ne'
      have h2 : Real.pi ≠ 0 := Real.pi_pos.ne'
      have h3 : α₂ ≠ 0 := hα₂_pos.ne'; field_simp; ring
    linarith
  have hsplit2 : (∫ t in E ∩ I₃ ∩ B, poissonKernel zG t) +
      (∫ t in (E ∩ I₃) \ B, poissonKernel zG t) = ∫ t in E ∩ I₃, poissonKernel zG t := by
    rw [← setIntegral_union (disjoint_sdiff_self_right.mono_left inter_subset_right)
      ((hE.measurableSet.inter hI₃_meas).diff measurableSet_closedBall)
      (hI_E.mono_set (inter_subset_left.trans inter_subset_left))
      (hI_E.mono_set (sdiff_subset.trans inter_subset_left)), Set.inter_union_sdiff]
  have hfin : volume (E ∩ I₃ ∩ B) ≠ ⊤ :=
    ne_top_of_le_ne_top hE.measure_lt_top.ne
      (measure_mono (inter_subset_left.trans inter_subset_left))
  have hup := setIntegral_mono_on (hI_E.mono_set (inter_subset_left.trans inter_subset_left))
    (integrableOn_const hfin) ((hE.measurableSet.inter hI₃_meas).inter measurableSet_closedBall)
    (fun t _ ↦ poissonKernel_le hzG_im t)
  rw [setIntegral_const, smul_eq_mul] at hup
  have hge_prod : α₂ / 4 ≤ volume.real (E ∩ I₃ ∩ B) * (1 / (Real.pi * zG.im)) := by
    have : (3 / 2 : ℝ) * α₁ ≤ α₂ / 2 := by rw [hα₁_eq]; nlinarith
    linarith
  have hmul := mul_le_mul_of_nonneg_right hge_prod (show (0 : ℝ) ≤ Real.pi * zG.im by positivity)
  rw [mul_assoc, one_div_mul_cancel (by positivity : Real.pi * zG.im ≠ 0), mul_one] at hmul
  linarith [show α₂ / 4 * (Real.pi * zG.im) = 3 * Real.pi * α₂ / 16 * (2 : ℝ) ^ n by
    simp only [zG, whitneyPt_im]; ring]

private lemma contraction_sum_le {E : Set ℝ} (hE : IsCompact E)
    {α₁ α₂ : ℝ} (hα₂_pos : 0 < α₂) (hα₂_lt : α₂ < 1) (hα₁_eq : α₁ = α₂ ^ 2 / 2000)
    {n₀ k₀ : ℤ} (hlow : harmonicMeasure E (whitneyPt n₀ k₀) ≤ α₁)
    {F : Finset (ℤ × ℤ)} (hF_lt : ∀ p ∈ F, p.1 < n₀)
    (hF_sub : ∀ p ∈ F, dyadicI p.1 p.2 ⊆ dyadicI n₀ k₀)
    (hF_high : ∀ p ∈ F, α₂ ≤ harmonicMeasure E (whitneyPt p.1 p.2))
    (hF_disj : (F : Set (ℤ × ℤ)).PairwiseDisjoint (fun p ↦ dyadicI p.1 p.2)) :
    ∑ p ∈ F, (2 : ℝ) ^ p.1 ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ n₀ := by
  classical
  set z₀ := whitneyPt n₀ k₀; set I₃ := tripleI n₀ k₀; set K₀ := 8 / (Real.pi * α₂)
  have hI₃_meas : MeasurableSet I₃ := measurableSet_Ico
  have hz₀_im : 0 < z₀.im := by simp only [z₀, whitneyPt_im]; positivity
  have hK₀_pos : 0 < K₀ := by positivity
  have hK₀_ge : (1 / 2 : ℝ) ≤ K₀ := by
    have : Real.pi * α₂ < 4 := by nlinarith [Real.pi_lt_four]
    have : (2 : ℝ) ≤ K₀ := by rw [le_div_iff₀ (by positivity)]; linarith
    linarith
  obtain ⟨u, hu_sub, hu_disj, hu_cov⟩ :=
    Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall
      (F : Set (ℤ × ℤ)) (fun p ↦ (whitneyPt p.1 p.2).re) (fun p ↦ K₀ * (2 : ℝ) ^ p.1)
      (K₀ * (2 : ℝ) ^ n₀)
      (fun p hp ↦ mul_le_mul_of_nonneg_left
        (zpow_le_zpow_right₀ (by norm_num) (hF_lt p hp).le) hK₀_pos.le) 5 (by norm_num)
  set U : Finset (ℤ × ℤ) := F.filter (fun p ↦ p ∈ u)
  have hU_mem : ∀ p, p ∈ U ↔ p ∈ u := fun p ↦ by
    simp only [U, Finset.mem_filter, and_iff_right_iff_imp]; exact fun h ↦ hu_sub h
  have hvol_F_le_U : ∑ p ∈ F, (2 : ℝ) ^ p.1 ≤ 10 * K₀ * ∑ q ∈ U, (2 : ℝ) ^ q.1 := by
    have hcover : (⋃ p ∈ F, dyadicI p.1 p.2) ⊆
        ⋃ q ∈ U, Metric.closedBall (whitneyPt q.1 q.2).re (5 * (K₀ * (2 : ℝ) ^ q.1)) := by
      intro t ht; simp only [Set.mem_iUnion, exists_prop] at ht ⊢
      obtain ⟨p, hpF, htp⟩ := ht; obtain ⟨q, hqu, hBq⟩ := hu_cov p hpF
      refine ⟨q, (hU_mem q).2 hqu, hBq ?_⟩
      rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
      have h1 := htp.1; have h2 := htp.2.le; push_cast at h2; simp only [whitneyPt_re]
      exact ⟨by nlinarith [zpow_two_pos p.1], by nlinarith [zpow_two_pos p.1]⟩
    have hvol : ∑ p ∈ F, volume (dyadicI p.1 p.2) ≤
        ∑ q ∈ U, volume (Metric.closedBall (whitneyPt q.1 q.2).re (5 * (K₀ * (2 : ℝ) ^ q.1))) := by
      rw [← measure_biUnion_finset hF_disj (fun _ _ ↦ measurableSet_Ico)]
      exact (measure_mono hcover).trans (measure_biUnion_finset_le U _)
    simp only [volume_dyadicI, Real.volume_closedBall] at hvol
    rw [← ENNReal.ofReal_sum_of_nonneg (fun p _ ↦ (zpow_two_pos p.1).le),
      ← ENNReal.ofReal_sum_of_nonneg (fun q _ ↦ by positivity)] at hvol
    exact ((ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg fun _ _ ↦ by positivity)).mp hvol)
      |>.trans_eq (by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring)
  have hfin_EI3 : volume (E ∩ I₃) ≠ ⊤ :=
    ne_top_of_le_ne_top hE.measure_lt_top.ne (measure_mono inter_subset_left)
  have hU_bound : ∑ q ∈ U, (2 : ℝ) ^ q.1 ≤ (16 / (3 * Real.pi * α₂)) * volume.real (E ∩ I₃) := by
    have hvol_U : ∑ q ∈ U,
        volume (E ∩ I₃ ∩ Metric.closedBall (whitneyPt q.1 q.2).re (K₀ * (2 : ℝ) ^ q.1)) ≤
        volume (E ∩ I₃) := by
      rw [← measure_biUnion_finset (fun q₁ hq₁ q₂ hq₂ hne ↦
        (hu_disj ((hU_mem q₁).1 hq₁) ((hU_mem q₂).1 hq₂) hne).mono
          inter_subset_right inter_subset_right)
        (fun _ _ ↦ (hE.measurableSet.inter hI₃_meas).inter measurableSet_closedBall)]
      exact measure_mono (Set.iUnion₂_subset fun _ _ ↦ inter_subset_left)
    have hsum_le : (3 * Real.pi * α₂ / 16) * ∑ q ∈ U, (2 : ℝ) ^ q.1 ≤ volume.real (E ∩ I₃) := by
      rw [Finset.mul_sum]
      refine (Finset.sum_le_sum fun q hq ↦ local_density_of_switchOn hE hα₂_pos hα₂_lt hα₁_eq hlow
        (hF_lt q (Finset.filter_subset _ _ hq)) (hF_sub q (Finset.filter_subset _ _ hq))
        (hF_high q (Finset.filter_subset _ _ hq))).trans ?_
      simp only [Measure.real_def]
      rw [← ENNReal.toReal_sum
        (fun _ _ ↦ ne_top_of_le_ne_top hfin_EI3 (measure_mono inter_subset_left))]
      exact ENNReal.toReal_mono hfin_EI3 hvol_U
    have hmul := mul_le_mul_of_nonneg_left hsum_le
      (show (0 : ℝ) ≤ 16 / (3 * Real.pi * α₂) by positivity)
    rwa [← mul_assoc, div_mul_div_comm, mul_comm 16, mul_comm (3 * Real.pi * α₂),
      div_self (by positivity), one_mul] at hmul
  have hEI3_le : volume.real (E ∩ I₃) ≤ (15 * Real.pi / 4) * α₁ * (2 : ℝ) ^ n₀ := by
    have hlow_ker : ∀ t ∈ E ∩ I₃, 4 / (15 * Real.pi * (2 : ℝ) ^ n₀) ≤ poissonKernel z₀ t :=
      fun t ht ↦ by
        have htI3 : ((k₀ - 1 : ℤ) : ℝ) * (2 : ℝ) ^ n₀ ≤ t ∧
            t < ((k₀ + 2 : ℤ) : ℝ) * (2 : ℝ) ^ n₀ := ht.2
        have hdx : |z₀.re - t| ≤ (3 / 2 : ℝ) * (2 : ℝ) ^ n₀ := by
          simp only [z₀, whitneyPt_re]; push_cast at htI3; rw [abs_le]
          exact ⟨by linarith, by linarith⟩
        have hden : (z₀.re - t) ^ 2 + z₀.im ^ 2 ≤ (45 / 16 : ℝ) * ((2 : ℝ) ^ n₀) ^ 2 := by
          have hdx2 : (z₀.re - t) ^ 2 ≤ (9 / 4 : ℝ) * ((2 : ℝ) ^ n₀) ^ 2 := by
            nlinarith [sq_abs (z₀.re - t), abs_nonneg (z₀.re - t), zpow_two_pos n₀]
          have hy2 : z₀.im ^ 2 = (9 / 16 : ℝ) * ((2 : ℝ) ^ n₀) ^ 2 := by
            simp only [z₀, whitneyPt_im]; ring
          linarith
        rw [poissonKernel_def]
        rw [← show (1 / Real.pi) * (z₀.im / ((45 / 16 : ℝ) * ((2 : ℝ) ^ n₀) ^ 2)) =
            4 / (15 * Real.pi * (2 : ℝ) ^ n₀) by
          simp only [z₀, whitneyPt_im]; have : (2 : ℝ) ^ n₀ ≠ 0 := (zpow_two_pos n₀).ne'
          have : Real.pi ≠ 0 := Real.pi_pos.ne'; field_simp; ring]
        exact mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_left hz₀_im.le (by positivity) hden) (by positivity)
    have h1 := setIntegral_mono_on (integrableOn_const hfin_EI3)
      ((integrableOn_poissonKernel hE hz₀_im).mono_set inter_subset_left)
      (hE.measurableSet.inter hI₃_meas) hlow_ker
    rw [setIntegral_const, smul_eq_mul] at h1
    have h2 : ∫ t in E ∩ I₃, poissonKernel z₀ t ≤ harmonicMeasure E z₀ :=
      setIntegral_mono_set (integrableOn_poissonKernel hE hz₀_im)
        (ae_of_all _ (poissonKernel_nonneg hz₀_im)) inter_subset_left.eventuallySubset
    have hmul := mul_le_mul_of_nonneg_right
      (show volume.real (E ∩ I₃) * (4 / (15 * Real.pi * (2 : ℝ) ^ n₀)) ≤ α₁ by linarith)
      (show (0 : ℝ) ≤ 15 * Real.pi * (2 : ℝ) ^ n₀ / 4 by positivity)
    rw [mul_assoc, div_mul_div_comm, mul_comm 4, div_self (by positivity), mul_one] at hmul
    linarith
  have hconst : 10 * K₀ * (16 / (3 * Real.pi * α₂)) * ((15 * Real.pi / 4) * α₁) ≤ 1 / 2 := by
    rw [show 10 * K₀ * (16 / (3 * Real.pi * α₂)) * ((15 * Real.pi / 4) * α₁) =
        4 / (5 * Real.pi) by
      simp only [K₀, hα₁_eq]; have : Real.pi ≠ 0 := Real.pi_pos.ne'
      have : α₂ ≠ 0 := hα₂_pos.ne'; field_simp; ring, div_le_iff₀ (by positivity)]
    linarith [Real.pi_gt_three]
  calc ∑ p ∈ F, (2 : ℝ) ^ p.1
      ≤ 10 * K₀ * ((16 / (3 * Real.pi * α₂)) * ((15 * Real.pi / 4) * α₁ * (2 : ℝ) ^ n₀)) :=
        hvol_F_le_U.trans (mul_le_mul_of_nonneg_left (hU_bound.trans
          (mul_le_mul_of_nonneg_left hEI3_le (by positivity))) (by positivity))
    _ = (10 * K₀ * (16 / (3 * Real.pi * α₂)) * ((15 * Real.pi / 4) * α₁)) * (2 : ℝ) ^ n₀ := by ring
    _ ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ n₀ := mul_le_mul_of_nonneg_right hconst (zpow_two_pos n₀).le

private def strictDesc (n₀ k₀ : ℤ) (d : ℕ) : Finset (ℤ × ℤ) :=
  (descFinset n₀ k₀ d).filter (fun p ↦ p.1 < n₀)

private noncomputable def switchStrictSum (E : Set ℝ) (α₁ α₂ : ℝ) (Nmax n₀ k₀ : ℤ) (d : ℕ) : ℝ :=
  ∑ p ∈ (strictDesc n₀ k₀ d).filter (fun p ↦ isSwitch E α₁ α₂ Nmax p.1 p.2), (2 : ℝ) ^ p.1

private lemma maximal_flip_decomposition (E : Set ℝ) (α₁ α₂ : ℝ) (Nmax n₀ k₀ : ℤ) (d : ℕ)
    (b : Bool) (hroot : label E α₁ α₂ Nmax n₀ k₀ = b) :
    ∃ M : Finset (ℤ × ℤ),
      (∀ p ∈ M, p ∈ strictDesc n₀ k₀ d) ∧
      (∀ p ∈ M, label E α₁ α₂ Nmax p.1 p.2 = !b ∧
        label E α₁ α₂ Nmax (p.1 + 1) (p.2 / 2) = b) ∧
      (M : Set (ℤ × ℤ)).PairwiseDisjoint (fun p ↦ dyadicI p.1 p.2) ∧
      ∀ A : ℝ,
        (∀ p ∈ M, switchStrictSum E α₁ α₂ Nmax p.1 p.2 (p.1 - (n₀ - d)).toNat ≤ A * (2 : ℝ) ^ p.1) →
        switchStrictSum E α₁ α₂ Nmax n₀ k₀ d ≤ (1 + A) * ∑ p ∈ M, (2 : ℝ) ^ p.1 := by
  classical
  let isMaxFlip : ℤ × ℤ → Prop := fun p ↦
    label E α₁ α₂ Nmax p.1 p.2 = !b ∧
      ∀ j : ℕ, 0 < j → j < (n₀ - p.1).toNat → label E α₁ α₂ Nmax (p.1 + j) (anc j p.2) = b
  let M : Finset (ℤ × ℤ) := (strictDesc n₀ k₀ d).filter isMaxFlip
  have hM_mem : ∀ p, p ∈ M ↔ p ∈ strictDesc n₀ k₀ d ∧ isMaxFlip p := fun p ↦ by simp [M]
  refine ⟨M, fun p hp ↦ ((hM_mem p).1 hp).1, ?_, ?_, ?_⟩
  · intro p hp; rcases (hM_mem p).1 hp with ⟨hp_sd, hp_lbl, hp_anc⟩
    have hp_mem := (mem_descFinset_iff n₀ k₀ d p).1 (Finset.mem_filter.1 hp_sd).1
    have hp_lt : p.1 < n₀ := (Finset.mem_filter.1 hp_sd).2
    refine ⟨hp_lbl, ?_⟩
    by_cases h1 : 1 < (n₀ - p.1).toNat
    · simpa [anc_one] using hp_anc 1 (by omega) h1
    · have hanc := (dyadicI_subset_iff_anc hp_mem.2.1).1 hp_mem.2.2
      rw [show (n₀ - p.1).toNat = 1 by omega, anc_one] at hanc
      rw [show p.1 + 1 = n₀ by omega, hanc, hroot]
  · intro p₁ hp₁ p₂ hp₂ hne
    rcases (hM_mem p₁).1 hp₁ with ⟨hp₁_sd, hp₁_lbl, hp₁_anc⟩
    rcases (hM_mem p₂).1 hp₂ with ⟨hp₂_sd, hp₂_lbl, hp₂_anc⟩
    have hcontra : ∀ q₁ q₂ : ℤ × ℤ, q₁ ≠ q₂ → q₁.1 ≤ q₂.1 → q₂.1 < n₀ →
        label E α₁ α₂ Nmax q₂.1 q₂.2 = !b →
        (∀ j : ℕ, 0 < j → j < (n₀ - q₁.1).toNat →
          label E α₁ α₂ Nmax (q₁.1 + j) (anc j q₁.2) = b) →
        Disjoint (dyadicI q₁.1 q₁.2) (dyadicI q₂.1 q₂.2) :=
      fun q₁ q₂ hneq hle hlt₂ hlbl₂ hanc₁ ↦ by
        rcases dyadicI_subset_or_disjoint (k := q₁.2) (j := q₂.2) hle with hsub | hdisj
        · exfalso
          have hq_lt : q₁.1 < q₂.1 := lt_of_le_of_ne hle fun heq ↦
            hneq (Prod.ext heq (by simpa [heq, anc_zero] using (dyadicI_subset_iff_anc hle).1 hsub))
          have hb := hanc₁ (q₂.1 - q₁.1).toNat (by omega) (by omega)
          rw [show q₁.1 + ((q₂.1 - q₁.1).toNat : ℤ) = q₂.1 by omega,
            (dyadicI_subset_iff_anc hle).1 hsub, hlbl₂] at hb
          cases b <;> simp at hb
        · exact hdisj
    rcases le_total p₁.1 p₂.1 with hle | hle
    · exact hcontra p₁ p₂ hne hle (Finset.mem_filter.1 hp₂_sd).2 hp₂_lbl hp₁_anc
    · exact (hcontra p₂ p₁ hne.symm hle (Finset.mem_filter.1 hp₁_sd).2 hp₁_lbl hp₂_anc).symm
  · intro A hA
    have hcov : (strictDesc n₀ k₀ d).filter (fun q ↦ isSwitch E α₁ α₂ Nmax q.1 q.2) ⊆
        M.biUnion (fun p ↦ insert p ((strictDesc p.1 p.2 (p.1 - (n₀ - d)).toNat).filter
          (fun q ↦ isSwitch E α₁ α₂ Nmax q.1 q.2))) := by
      intro q hq; rcases Finset.mem_filter.1 hq with ⟨hq_sd, hq_sw⟩
      have hq_mem := (mem_descFinset_iff n₀ k₀ d q).1 (Finset.mem_filter.1 hq_sd).1
      have hq_lt : q.1 < n₀ := (Finset.mem_filter.1 hq_sd).2
      have hq_ne : label E α₁ α₂ Nmax q.1 q.2 ≠ label E α₁ α₂ Nmax (q.1 + 1) (q.2 / 2) := by
        simpa [isSwitch] using hq_sw
      set D := (n₀ - q.1).toNat
      let S : Finset ℕ :=
        (Finset.range D).filter (fun j ↦ label E α₁ α₂ Nmax (q.1 + j) (anc j q.2) = !b)
      have hS_ne : S.Nonempty := by
        by_cases h0 : label E α₁ α₂ Nmax q.1 q.2 = !b
        · exact ⟨0, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega),
            by simpa [anc_zero] using h0⟩⟩
        · have h1nb : label E α₁ α₂ Nmax (q.1 + 1) (q.2 / 2) = !b := by
            cases b <;> cases hq0 : label E α₁ α₂ Nmax q.1 q.2 <;>
              cases hq1 : label E α₁ α₂ Nmax (q.1 + 1) (q.2 / 2) <;> simp_all
          have h1lt : 1 < D := by
            by_contra hle1; have hanc := (dyadicI_subset_iff_anc hq_mem.2.1).1 hq_mem.2.2
            rw [show (n₀ - q.1).toNat = 1 by omega, anc_one] at hanc
            rw [show q.1 + 1 = n₀ by omega, hanc, hroot] at h1nb; cases b <;> simp at h1nb
          exact ⟨1, Finset.mem_filter.2 ⟨Finset.mem_range.2 h1lt, by simpa [anc_one] using h1nb⟩⟩
      set j₀ := S.max' hS_ne
      have hj₀_lt : j₀ < D := Finset.mem_range.1 (Finset.mem_filter.1 (Finset.max'_mem S hS_ne)).1
      have hj₀_lbl := (Finset.mem_filter.1 (Finset.max'_mem S hS_ne)).2
      have hp_M : (q.1 + j₀, anc j₀ q.2) ∈ M := by
        rw [hM_mem]
        refine ⟨Finset.mem_filter.2 ⟨(mem_descFinset_iff n₀ k₀ d _).2 ⟨by omega, by omega,
          (dyadicI_subset_iff_anc (by omega : q.1 + j₀ ≤ n₀)).2 (by
            rw [← anc_add, show j₀ + (n₀ - (q.1 + j₀)).toNat = D by omega]
            exact (dyadicI_subset_iff_anc hq_mem.2.1).1 hq_mem.2.2)⟩, by omega⟩, hj₀_lbl, ?_⟩
        intro j hj_pos hj_lt; by_contra hne_b
        have hnb : label E α₁ α₂ Nmax (q.1 + ((j₀ + j : ℕ) : ℤ)) (anc (j₀ + j) q.2) = !b := by
          rw [show q.1 + ((j₀ + j : ℕ) : ℤ) = (q.1 + j₀) + j by omega, anc_add]
          cases b <;> cases hlbl : label E α₁ α₂ Nmax (q.1 + j₀ + j) (anc j (anc j₀ q.2)) <;>
            simp_all
        have hle := Finset.le_max' S (j₀ + j)
          (Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hnb⟩)
        omega
      rw [Finset.mem_biUnion]; refine ⟨(q.1 + j₀, anc j₀ q.2), hp_M, ?_⟩; rw [Finset.mem_insert]
      by_cases hj0 : j₀ = 0
      · exact Or.inl (Prod.ext (by simp [hj0]) (by simp [hj0, anc_zero]))
      · exact Or.inr (Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨(mem_descFinset_iff _ _ _ q).2
          ⟨by omega, by omega, dyadicI_subset_anc j₀ q.1 q.2⟩, by omega⟩, hq_sw⟩)
    calc switchStrictSum E α₁ α₂ Nmax n₀ k₀ d
        ≤ ∑ p ∈ M, ∑ q ∈ insert p ((strictDesc p.1 p.2 (p.1 - (n₀ - d)).toNat).filter
            (fun q ↦ isSwitch E α₁ α₂ Nmax q.1 q.2)), (2 : ℝ) ^ q.1 :=
          (Finset.sum_le_sum_of_subset_of_nonneg hcov (fun _ _ _ ↦ (zpow_two_pos _).le)).trans
            (sum_biUnion_le_of_nonneg (fun _ ↦ (zpow_two_pos _).le))
      _ ≤ ∑ p ∈ M, ((2 : ℝ) ^ p.1 + A * (2 : ℝ) ^ p.1) := Finset.sum_le_sum fun p hp ↦
          (sum_insert_le_of_nonneg (f := fun q : ℤ × ℤ ↦ (2 : ℝ) ^ q.1) (a := p)
            (zpow_two_pos p.1).le).trans (add_le_add le_rfl (hA p hp))
      _ = (1 + A) * ∑ p ∈ M, (2 : ℝ) ^ p.1 := by rw [Finset.mul_sum]; congr 1; ext p; ring

private lemma switchStrictSum_le_induction {E : Set ℝ} (hE : IsCompact E)
    {α₁ α₂ : ℝ} (hα₂_pos : 0 < α₂) (hα₂_lt : α₂ < 1) (hα₁_eq : α₁ = α₂ ^ 2 / 2000)
    (Nmax : ℤ) (d : ℕ) :
    (∀ n₀ k₀ : ℤ, label E α₁ α₂ Nmax n₀ k₀ = false → harmonicMeasure E (whitneyPt n₀ k₀) ≤ α₁ →
        switchStrictSum E α₁ α₂ Nmax n₀ k₀ d ≤ 2 * (2 : ℝ) ^ n₀) ∧
    (∀ n₀ k₀ : ℤ, label E α₁ α₂ Nmax n₀ k₀ = true →
        switchStrictSum E α₁ α₂ Nmax n₀ k₀ d ≤ 3 * (2 : ℝ) ^ n₀) := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    refine ⟨fun n₀ k₀ hlbl hlow ↦ ?_, fun n₀ k₀ hlbl ↦ ?_⟩
    · obtain ⟨M, hM_sd, hM_lbl, hM_disj, hM_bound⟩ :=
        maximal_flip_decomposition E α₁ α₂ Nmax n₀ k₀ d false hlbl
      have hM_sub : ∀ p ∈ M, dyadicI p.1 p.2 ⊆ dyadicI n₀ k₀ := fun p hp ↦
        ((mem_descFinset_iff n₀ k₀ d p).1 (Finset.mem_filter.1 (hM_sd p hp)).1).2.2
      have hM_lt : ∀ p ∈ M, p.1 < n₀ := fun p hp ↦ (Finset.mem_filter.1 (hM_sd p hp)).2
      have hcontract := contraction_sum_le hE hα₂_pos hα₂_lt hα₁_eq hlow hM_lt hM_sub
        (fun p hp ↦ ge_alpha2_of_switchOn (hM_lbl p hp).1 (hM_lbl p hp).2) hM_disj
      linarith [hM_bound 3 fun p hp ↦ (ih _ (by
        have := ((mem_descFinset_iff n₀ k₀ d p).1 (Finset.mem_filter.1 (hM_sd p hp)).1).1
        have := hM_lt p hp; omega)).2 p.1 p.2 (hM_lbl p hp).1]
    · obtain ⟨M, hM_sd, hM_lbl, hM_disj, hM_bound⟩ :=
        maximal_flip_decomposition E α₁ α₂ Nmax n₀ k₀ d true hlbl
      have hM_sub : ∀ p ∈ M, dyadicI p.1 p.2 ⊆ dyadicI n₀ k₀ := fun p hp ↦
        ((mem_descFinset_iff n₀ k₀ d p).1 (Finset.mem_filter.1 (hM_sd p hp)).1).2.2
      linarith [hM_bound 2 fun p hp ↦ (ih _ (by
        have := ((mem_descFinset_iff n₀ k₀ d p).1 (Finset.mem_filter.1 (hM_sd p hp)).1).1
        have := (Finset.mem_filter.1 (hM_sd p hp)).2; omega)).1 p.1 p.2 (hM_lbl p hp).1
          (le_alpha1_of_switchOff (hM_lbl p hp).1 (hM_lbl p hp).2),
        disjoint_descendants_sum_le hM_sub hM_disj]

private lemma switchStrictSum_le {E : Set ℝ} (hE : IsCompact E)
    {α₁ α₂ : ℝ} (hα₂_pos : 0 < α₂) (hα₂_lt : α₂ < 1) (hα₁_eq : α₁ = α₂ ^ 2 / 2000)
    (Nmax n₀ k₀ : ℤ) (d : ℕ) : switchStrictSum E α₁ α₂ Nmax n₀ k₀ d ≤ 4 * (2 : ℝ) ^ n₀ := by
  cases hlbl : label E α₁ α₂ Nmax n₀ k₀
  · obtain ⟨M, hM_sd, hM_lbl, hM_disj, hM_bound⟩ :=
      maximal_flip_decomposition E α₁ α₂ Nmax n₀ k₀ d false hlbl
    have hM_sub : ∀ p ∈ M, dyadicI p.1 p.2 ⊆ dyadicI n₀ k₀ := fun p hp ↦
      ((mem_descFinset_iff n₀ k₀ d p).1 (Finset.mem_filter.1 (hM_sd p hp)).1).2.2
    linarith [hM_bound 3 fun p hp ↦
      (switchStrictSum_le_induction hE hα₂_pos hα₂_lt hα₁_eq Nmax _).2 p.1 p.2 (hM_lbl p hp).1,
      disjoint_descendants_sum_le hM_sub hM_disj]
  · linarith [(switchStrictSum_le_induction hE hα₂_pos hα₂_lt hα₁_eq Nmax d).2 n₀ k₀ hlbl,
      zpow_two_pos n₀]

private lemma switchDescSum_le {E : Set ℝ} (hE : IsCompact E)
    {α₁ α₂ : ℝ} (hα₂_pos : 0 < α₂) (hα₂_lt : α₂ < 1) (hα₁_eq : α₁ = α₂ ^ 2 / 2000)
    (Nmax n₀ k₀ : ℤ) (d : ℕ) :
    ∑ p ∈ (descFinset n₀ k₀ d).filter (fun p ↦ isSwitch E α₁ α₂ Nmax p.1 p.2), (2 : ℝ) ^ p.1 ≤
      5 * (2 : ℝ) ^ n₀ := by
  have hsub : (descFinset n₀ k₀ d).filter (fun p ↦ isSwitch E α₁ α₂ Nmax p.1 p.2) ⊆
      insert (n₀, k₀) ((strictDesc n₀ k₀ d).filter (fun p ↦ isSwitch E α₁ α₂ Nmax p.1 p.2)) := by
    intro p hp; rcases Finset.mem_filter.1 hp with ⟨hp_d, hp_sw⟩
    have hmem := (mem_descFinset_iff n₀ k₀ d p).1 hp_d; rw [Finset.mem_insert]
    rcases eq_or_lt_of_le hmem.2.1 with hp1 | hlt
    · exact Or.inl (Prod.ext hp1
        (by simpa [hp1, anc_zero] using (dyadicI_subset_iff_anc hmem.2.1).1 hmem.2.2))
    · exact Or.inr (Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨hp_d, hlt⟩, hp_sw⟩)
  have h1 := (Finset.sum_le_sum_of_subset_of_nonneg (f := fun p : ℤ × ℤ ↦ (2 : ℝ) ^ p.1)
    hsub (fun _ _ _ ↦ (zpow_two_pos _).le)).trans (sum_insert_le_of_nonneg (zpow_two_pos n₀).le)
  change _ ≤ (2 : ℝ) ^ n₀ + switchStrictSum E α₁ α₂ Nmax n₀ k₀ d at h1
  linarith [switchStrictSum_le hE hα₂_pos hα₂_lt hα₁_eq Nmax n₀ k₀ d]

/-! ### Section 2: Endpoint-Boundary Lemma and Boundary-Cube Packing -/

private noncomputable def isBoundary (E : Set ℝ) (α₁ α₂ : ℝ) (Nmax n k : ℤ) : Bool :=
  (label E α₁ α₂ Nmax n k != label E α₁ α₂ Nmax n (k + 1)) ||
  (label E α₁ α₂ Nmax n k != label E α₁ α₂ Nmax (n + 1) (k / 2)) ||
  (label E α₁ α₂ Nmax (n + 1) (k / 2) != label E α₁ α₂ Nmax (n + 1) (k / 2 + 1))

private lemma exists_switch_endpoint_of_right_jump (E : Set ℝ) (α₁ α₂ : ℝ) (Nmax n k : ℤ)
    (hne : label E α₁ α₂ Nmax n k ≠ label E α₁ α₂ Nmax n (k + 1)) :
    ∃ m j : ℤ, n ≤ m ∧ isSwitch E α₁ α₂ Nmax m j = true ∧
      (((k + 1 : ℤ) : ℝ) * (2 : ℝ) ^ n = (j : ℝ) * (2 : ℝ) ^ m ∨
        ((k + 1 : ℤ) : ℝ) * (2 : ℝ) ^ n = ((j + 1 : ℤ) : ℝ) * (2 : ℝ) ^ m) := by
  classical
  have hn : n < Nmax := by
    by_contra hge
    rw [label_of_ge E α₁ α₂ Nmax (not_lt.mp hge),
      label_of_ge E α₁ α₂ Nmax (not_lt.mp hge)] at hne
    exact hne rfl
  have hex : ∃ d : ℕ, label E α₁ α₂ Nmax (n + d) (anc d k) =
      label E α₁ α₂ Nmax (n + d) (anc d (k + 1)) :=
    ⟨(Nmax - n).toNat, by
      have hge : Nmax ≤ n + ((Nmax - n).toNat : ℤ) := by omega
      rw [label_of_ge E α₁ α₂ Nmax hge, label_of_ge E α₁ α₂ Nmax hge]⟩
  set d := Nat.find hex
  have hd_eq : label E α₁ α₂ Nmax (n + d) (anc d k) =
      label E α₁ α₂ Nmax (n + d) (anc d (k + 1)) := Nat.find_spec hex
  have hd_pos : 0 < d := by
    by_contra h0; have hd0 : d = 0 := by omega
    rw [hd0] at hd_eq; simp only [Nat.cast_zero, add_zero, anc_zero] at hd_eq; exact hne hd_eq
  set d' := d - 1
  have hd'_ne : label E α₁ α₂ Nmax (n + d') (anc d' k) ≠
      label E α₁ α₂ Nmax (n + d') (anc d' (k + 1)) := Nat.find_min hex (by omega : d' < d)
  have hgeom := (anc_succ_eq_or_add_one d' n k).resolve_left (fun heq ↦ hd'_ne (by rw [heq]))
  have hpar_eq : label E α₁ α₂ Nmax (n + d' + 1) (anc d' k / 2) =
      label E α₁ α₂ Nmax (n + d' + 1) (anc d' (k + 1) / 2) := by
    rw [show n + (d : ℤ) = n + d' + 1 by omega, show d = d' + 1 by omega,
      anc_succ, anc_succ] at hd_eq
    exact hd_eq
  by_cases hsw1 : label E α₁ α₂ Nmax (n + d') (anc d' k) ≠
      label E α₁ α₂ Nmax (n + d' + 1) (anc d' k / 2)
  · exact ⟨n + d', anc d' k, by omega, by simp [isSwitch, hsw1], Or.inr hgeom.2.symm⟩
  · push Not at hsw1
    have hsw2 : label E α₁ α₂ Nmax (n + d') (anc d' (k + 1)) ≠
        label E α₁ α₂ Nmax (n + d' + 1) (anc d' (k + 1) / 2) := by
      rw [← hpar_eq, ← hsw1]; exact hd'_ne.symm
    exact ⟨n + d', anc d' (k + 1), by omega, by simp [isSwitch, hsw2],
      Or.inl (by rw [hgeom.1]; exact hgeom.2.symm)⟩

private lemma geom_half_sum_le (d : ℕ) : ∑ i ∈ Finset.range (d + 1), (1 / 2 : ℝ) ^ i ≤ 2 := by
  induction d with
  | zero => norm_num
  | succ d ih =>
    have : ∑ i ∈ Finset.range (d + 2), (1 / 2 : ℝ) ^ i =
        1 + (1 / 2 : ℝ) * ∑ i ∈ Finset.range (d + 1), (1 / 2 : ℝ) ^ i := by
      rw [Finset.sum_range_succ', Finset.mul_sum]; simp [pow_succ', add_comm]
    linarith

private lemma rightJump_sum_descFinset_le {E : Set ℝ} (hE : IsCompact E)
    {α₁ α₂ : ℝ} (hα₂_pos : 0 < α₂) (hα₂_lt : α₂ < 1) (hα₁_eq : α₁ = α₂ ^ 2 / 2000)
    (Nmax n₀ j₀ : ℤ) (d : ℕ) :
    ∑ p ∈ (descFinset n₀ j₀ d).filter
      (fun p ↦ label E α₁ α₂ Nmax p.1 p.2 != label E α₁ α₂ Nmax p.1 (p.2 + 1)),
      (2 : ℝ) ^ p.1 ≤ 18 * (2 : ℝ) ^ n₀ := by
  classical
  set RJ := (descFinset n₀ j₀ d).filter
    (fun p ↦ label E α₁ α₂ Nmax p.1 p.2 != label E α₁ α₂ Nmax p.1 (p.2 + 1))
  let edgeSet : Finset (ℤ × ℤ) :=
    (Finset.range (d + 1)).image (fun i : ℕ ↦ (n₀ - (i : ℤ), (j₀ + 1) * (2 : ℤ) ^ i - 1))
  let swSet : Finset (ℤ × ℤ) :=
    (strictDesc n₀ j₀ d).filter (fun p ↦ isSwitch E α₁ α₂ Nmax p.1 p.2)
  let dropOf (s : ℤ × ℤ) : Finset (ℤ × ℤ) :=
    (Finset.range ((s.1 - (n₀ - d)).toNat + 1)).biUnion fun i : ℕ ↦
      {(s.1 - (i : ℤ), s.2 * (2 : ℤ) ^ i - 1), (s.1 - (i : ℤ), (s.2 + 1) * (2 : ℤ) ^ i - 1)}
  have hcov : RJ ⊆ edgeSet ∪ swSet.biUnion dropOf := by
    intro p hp; rcases Finset.mem_filter.1 hp with ⟨hp_d, hp_jump⟩
    have hmem := (mem_descFinset_iff n₀ j₀ d p).1 hp_d
    have hne : label E α₁ α₂ Nmax p.1 p.2 ≠ label E α₁ α₂ Nmax p.1 (p.2 + 1) := by
      simpa using hp_jump
    have hsub_pt : (p.2 : ℝ) * (2 : ℝ) ^ p.1 ∈ dyadicI n₀ j₀ :=
      hmem.2.2 ⟨le_rfl, by push_cast; nlinarith [zpow_two_pos p.1]⟩
    have hmid_pt : ((p.2 : ℝ) + 1 / 2) * (2 : ℝ) ^ p.1 ∈ dyadicI n₀ j₀ :=
      hmem.2.2 ⟨by nlinarith [zpow_two_pos p.1], by push_cast; nlinarith [zpow_two_pos p.1]⟩
    have h_gt_left : (j₀ : ℝ) * (2 : ℝ) ^ n₀ < ((p.2 + 1 : ℤ) : ℝ) * (2 : ℝ) ^ p.1 := by
      push_cast; linarith [hsub_pt.1, zpow_two_pos p.1]
    have h_le_right : ((p.2 + 1 : ℤ) : ℝ) * (2 : ℝ) ^ p.1 ≤ ((j₀ + 1 : ℤ) : ℝ) * (2 : ℝ) ^ n₀ := by
      by_contra hgt; push Not at hgt
      exact (hmem.2.2 ⟨by linarith [hmid_pt.2, zpow_two_pos p.1], hgt⟩).2.not_ge le_rfl
    rw [Finset.mem_union]
    rcases eq_or_lt_of_le h_le_right with h_eq_edge | h_lt_right
    · left; rw [Finset.mem_image]; have hint := (int_mul_zpow_eq_iff hmem.2.1).1 h_eq_edge
      exact ⟨(n₀ - p.1).toNat, Finset.mem_range.2 (by have := hmem.1; have := hmem.2.1; omega),
        Prod.ext (by omega) (by omega)⟩
    · right
      obtain ⟨m, j, hpm, hsw_mj, hpt_eq⟩ :=
        exists_switch_endpoint_of_right_jump E α₁ α₂ Nmax p.1 p.2 hne
      have hm_lt : m < n₀ := by
        by_contra hge; push Not at hge
        have hcontra :
            ∀ r : ℤ, ((p.2 + 1 : ℤ) : ℝ) * (2 : ℝ) ^ p.1 = (r : ℝ) * (2 : ℝ) ^ m → False :=
          fun r hr ↦ by
            rw [hr] at h_gt_left h_lt_right
            have := (int_mul_zpow_lt_iff hge).1 h_gt_left
            have := (int_mul_zpow_lt_iff' hge).1 h_lt_right; omega
        rcases hpt_eq with hL | hR <;> [exact hcontra j hL; exact hcontra (j + 1) hR]
      have hmj_sub : dyadicI m j ⊆ dyadicI n₀ j₀ := by
        have hbetween : ∀ r : ℤ, ((p.2 + 1 : ℤ) : ℝ) * (2 : ℝ) ^ p.1 = (r : ℝ) * (2 : ℝ) ^ m →
            j₀ * (2 : ℤ) ^ (n₀ - m).toNat < r ∧ r < (j₀ + 1) * (2 : ℤ) ^ (n₀ - m).toNat :=
          fun r hr ↦ by
            rw [hr] at h_gt_left h_lt_right
            exact ⟨(int_mul_zpow_lt_iff' hm_lt.le).1 h_gt_left,
              (int_mul_zpow_lt_iff hm_lt.le).1 h_lt_right⟩
        have hbounds : j₀ * (2 : ℤ) ^ (n₀ - m).toNat ≤ j ∧
            j + 1 ≤ (j₀ + 1) * (2 : ℤ) ^ (n₀ - m).toNat := by
          rcases hpt_eq with hL | hR
          · obtain ⟨h1, h2⟩ := hbetween j hL; omega
          · obtain ⟨h1, h2⟩ := hbetween (j + 1) hR; omega
        intro x hx
        have h1 : (j₀ : ℝ) * (2 : ℝ) ^ n₀ ≤ (j : ℝ) * (2 : ℝ) ^ m := by
          rw [zpow_two_eq_mul_of_le hm_lt.le, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hbounds.1) (zpow_two_pos m).le
        have h2 : ((j + 1 : ℤ) : ℝ) * (2 : ℝ) ^ m ≤ ((j₀ + 1 : ℤ) : ℝ) * (2 : ℝ) ^ n₀ := by
          rw [zpow_two_eq_mul_of_le hm_lt.le, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hbounds.2) (zpow_two_pos m).le
        exact ⟨h1.trans hx.1, hx.2.trans_le h2⟩
      rw [Finset.mem_biUnion]
      refine ⟨(m, j), Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨(mem_descFinset_iff n₀ j₀ d _).2
        ⟨by have := hmem.1; omega, hm_lt.le, hmj_sub⟩, hm_lt⟩, hsw_mj⟩, ?_⟩
      rw [Finset.mem_biUnion]
      refine ⟨(m - p.1).toNat, Finset.mem_range.2 (by have := hmem.1; omega), ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases hpt_eq with hL | hR
      · have := (int_mul_zpow_eq_iff hpm).1 hL; exact Or.inl (Prod.ext (by omega) (by omega))
      · have := (int_mul_zpow_eq_iff hpm).1 hR; exact Or.inr (Prod.ext (by omega) (by omega))
  have hedge_le : ∑ p ∈ edgeSet, (2 : ℝ) ^ p.1 ≤ 2 * (2 : ℝ) ^ n₀ :=
    calc ∑ p ∈ edgeSet, (2 : ℝ) ^ p.1
        ≤ ∑ i ∈ Finset.range (d + 1), (2 : ℝ) ^ (n₀ - (i : ℤ)) :=
          Finset.sum_image_le_of_nonneg (f := fun p : ℤ × ℤ ↦ (2 : ℝ) ^ p.1)
            (fun _ _ ↦ (zpow_two_pos _).le)
      _ = (2 : ℝ) ^ n₀ * ∑ i ∈ Finset.range (d + 1), (1 / 2 : ℝ) ^ i := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ zpow_two_sub_nat n₀ i
      _ ≤ 2 * (2 : ℝ) ^ n₀ := by nlinarith [geom_half_sum_le d, zpow_two_pos n₀]
  have hdrop_le : ∀ s ∈ swSet, ∑ p ∈ dropOf s, (2 : ℝ) ^ p.1 ≤ 4 * (2 : ℝ) ^ s.1 := fun s _ ↦ by
    set k := (s.1 - (n₀ - d)).toNat
    calc ∑ p ∈ dropOf s, (2 : ℝ) ^ p.1
        ≤ ∑ i ∈ Finset.range (k + 1), ∑ p ∈ ({(s.1 - (i : ℤ), s.2 * (2 : ℤ) ^ i - 1),
            (s.1 - (i : ℤ), (s.2 + 1) * (2 : ℤ) ^ i - 1)} : Finset (ℤ × ℤ)), (2 : ℝ) ^ p.1 :=
          sum_biUnion_le_of_nonneg (fun _ ↦ (zpow_two_pos _).le)
      _ ≤ ∑ i ∈ Finset.range (k + 1), 2 * (2 : ℝ) ^ (s.1 - (i : ℤ)) :=
          Finset.sum_le_sum fun i _ ↦ by
            by_cases heq : (s.1 - (i : ℤ), s.2 * (2 : ℤ) ^ i - 1) =
                (s.1 - (i : ℤ), (s.2 + 1) * (2 : ℤ) ^ i - 1)
            · rw [heq, Finset.pair_eq_singleton, Finset.sum_singleton]
              linarith [zpow_two_pos (s.1 - i)]
            · rw [Finset.sum_pair heq]; linarith
      _ = 2 * (2 : ℝ) ^ s.1 * ∑ i ∈ Finset.range (k + 1), (1 / 2 : ℝ) ^ i := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [zpow_two_sub_nat]; ring
      _ ≤ 4 * (2 : ℝ) ^ s.1 := by nlinarith [geom_half_sum_le k, zpow_two_pos s.1]
  have hsw_le : ∑ p ∈ swSet.biUnion dropOf, (2 : ℝ) ^ p.1 ≤ 16 * (2 : ℝ) ^ n₀ := by
    have h1 := (sum_biUnion_le_of_nonneg (fun _ ↦ (zpow_two_pos _).le)).trans
      (Finset.sum_le_sum hdrop_le)
    rw [← Finset.mul_sum] at h1
    change ∑ p ∈ swSet.biUnion dropOf, (2 : ℝ) ^ p.1 ≤ 4 * switchStrictSum E α₁ α₂ Nmax n₀ j₀ d
      at h1
    linarith [switchStrictSum_le hE hα₂_pos hα₂_lt hα₁_eq Nmax n₀ j₀ d]
  have htot := (Finset.sum_le_sum_of_subset_of_nonneg (f := fun p : ℤ × ℤ ↦ (2 : ℝ) ^ p.1)
    hcov (fun _ _ _ ↦ (zpow_two_pos _).le)).trans
    (sum_union_le_of_nonneg (fun _ ↦ (zpow_two_pos _).le))
  linarith

private lemma boundary_sum_descFinset_le {E : Set ℝ} (hE : IsCompact E)
    {α₁ α₂ : ℝ} (hα₂_pos : 0 < α₂) (hα₂_lt : α₂ < 1) (hα₁_eq : α₁ = α₂ ^ 2 / 2000)
    (Nmax n₀ j₀ : ℤ) (d : ℕ) :
    ∑ p ∈ (descFinset n₀ j₀ d).filter (fun p ↦ isBoundary E α₁ α₂ Nmax p.1 p.2),
      (2 : ℝ) ^ p.1 ≤ 42 * (2 : ℝ) ^ n₀ := by
  classical
  set S_sw := (descFinset n₀ j₀ d).filter (fun p ↦ isSwitch E α₁ α₂ Nmax p.1 p.2)
  set S_rj := (descFinset n₀ j₀ d).filter
    (fun p ↦ label E α₁ α₂ Nmax p.1 p.2 != label E α₁ α₂ Nmax p.1 (p.2 + 1))
  let children (q : ℤ × ℤ) : Finset (ℤ × ℤ) := {(q.1 - 1, 2 * q.2), (q.1 - 1, 2 * q.2 + 1)}
  set S_par := insert (n₀, j₀) (S_rj.biUnion children)
  have hcov : (descFinset n₀ j₀ d).filter (fun p ↦ isBoundary E α₁ α₂ Nmax p.1 p.2) ⊆
      S_sw ∪ (S_rj ∪ S_par) := by
    intro p hp; rcases Finset.mem_filter.1 hp with ⟨hp_d, hp_b⟩
    simp only [isBoundary, Bool.or_eq_true] at hp_b
    rcases hp_b with (hrj | hsw) | hpar
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hp_d, hrj⟩))
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hp_d, hsw⟩)
    · refine Finset.mem_union_right _ (Finset.mem_union_right _ ?_); rw [Finset.mem_insert]
      have hmem := (mem_descFinset_iff n₀ j₀ d p).1 hp_d
      rcases eq_or_lt_of_le hmem.2.1 with hp1 | hlt
      · exact Or.inl (Prod.ext hp1
          (by simpa [hp1, anc_zero] using (dyadicI_subset_iff_anc hmem.2.1).1 hmem.2.2))
      · refine Or.inr (Finset.mem_biUnion.2 ⟨(p.1 + 1, p.2 / 2),
          Finset.mem_filter.2 ⟨(mem_descFinset_iff n₀ j₀ d _).2 ⟨by omega, by omega, ?_⟩, hpar⟩,
          ?_⟩)
        · have hanc := (dyadicI_subset_iff_anc hmem.2.1).1 hmem.2.2
          rw [show (n₀ - p.1).toNat = 1 + (n₀ - (p.1 + 1)).toNat by omega,
            anc_add, anc_one] at hanc
          exact (dyadicI_subset_iff_anc (by omega : p.1 + 1 ≤ n₀)).2 hanc
        · simp only [children, Finset.mem_insert, Finset.mem_singleton]
          rcases (by omega : p.2 = 2 * (p.2 / 2) ∨ p.2 = 2 * (p.2 / 2) + 1) with h0 | h1
          · exact Or.inl (Prod.ext (by omega) h0)
          · exact Or.inr (Prod.ext (by omega) h1)
  have hpar_le : ∑ p ∈ S_par, (2 : ℝ) ^ p.1 ≤ (2 : ℝ) ^ n₀ + 18 * (2 : ℝ) ^ n₀ := by
    have h1 : ∑ p ∈ S_par, (2 : ℝ) ^ p.1 ≤ (2 : ℝ) ^ n₀ + ∑ q ∈ S_rj, (2 : ℝ) ^ q.1 :=
      (sum_insert_le_of_nonneg (f := fun p : ℤ × ℤ ↦ (2 : ℝ) ^ p.1) (a := (n₀, j₀))
        (s := S_rj.biUnion children) (zpow_two_pos n₀).le).trans (add_le_add le_rfl
          ((sum_biUnion_le_of_nonneg (fun _ ↦ (zpow_two_pos _).le)).trans_eq <|
            Finset.sum_congr rfl fun q _ ↦ by
              rw [Finset.sum_pair (fun h ↦ by have := congrArg Prod.snd h; omega), zpow_two_pred]
              ring))
    linarith [rightJump_sum_descFinset_le hE hα₂_pos hα₂_lt hα₁_eq Nmax n₀ j₀ d]
  have htot := (Finset.sum_le_sum_of_subset_of_nonneg (f := fun p : ℤ × ℤ ↦ (2 : ℝ) ^ p.1)
    hcov (fun _ _ _ ↦ (zpow_two_pos _).le)).trans
    ((sum_union_le_of_nonneg (fun _ ↦ (zpow_two_pos _).le)).trans
      (add_le_add le_rfl (sum_union_le_of_nonneg (fun _ ↦ (zpow_two_pos _).le))))
  linarith [switchDescSum_le hE hα₂_pos hα₂_lt hα₁_eq Nmax n₀ j₀ d,
    rightJump_sum_descFinset_le hE hα₂_pos hα₂_lt hα₁_eq Nmax n₀ j₀ d]

/-! ### Section 3: Hysteresis Smooth Cutoff and Carleson Gradient Estimate -/

private noncomputable def eta (E : Set ℝ) (α₁ α₂ : ℝ) (Nmax : ℤ) (z : ℂ) : ℝ :=
  if 0 < z.im then
    ∑ p ∈ activeFinset z, if label E α₁ α₂ Nmax p.1 p.2 then phi p.1 p.2 z else 0
  else 0

private lemma eta_eq_finset_sum {E : Set ℝ} {α₁ α₂ : ℝ} {Nmax : ℤ} {z : ℂ} (hz : 0 < z.im)
    {S : Finset (ℤ × ℤ)} (hS : activeFinset z ⊆ S) :
    eta E α₁ α₂ Nmax z = ∑ p ∈ S, if label E α₁ α₂ Nmax p.1 p.2 then phi p.1 p.2 z else 0 := by
  simp only [eta, hz, ↓reduceIte]
  exact Finset.sum_subset hS fun p _ hp ↦ by simp [phi_eq_zero_of_not_mem_active hp]

private lemma contDiffOn_eta (E : Set ℝ) (α₁ α₂ : ℝ) (Nmax : ℤ) :
    ContDiffOn ℝ ∞ (eta E α₁ α₂ Nmax) {z : ℂ | 0 < z.im} := by
  intro z₀ hz₀; set r := z₀.im / 2; have hr_eq : r = z₀.im / 2 := rfl
  set m_lo := ⌊Real.log (z₀.im / 2) / Real.log 2⌋
  set m_hi := ⌊Real.log (3 * z₀.im / 2) / Real.log 2⌋
  set S : Finset (ℤ × ℤ) :=
    (Finset.Icc (m_lo + 1) (m_hi + 2)).biUnion fun n ↦
      (Finset.Icc ⌊(z₀.re - r) / (2 : ℝ) ^ n⌋ (⌊(z₀.re + r) / (2 : ℝ) ^ n⌋ + 1)).image
        (fun k ↦ (n, k))
  have heq : eta E α₁ α₂ Nmax =ᶠ[𝓝 z₀]
      fun z ↦ ∑ p ∈ S, if label E α₁ α₂ Nmax p.1 p.2 then phi p.1 p.2 z else 0 := by
    refine Filter.mem_of_superset (Metric.ball_mem_nhds z₀ (half_pos hz₀)) fun z hz ↦ ?_
    have hdist : ‖z - z₀‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hz
    have him := abs_lt.mp ((Complex.abs_im_le_norm (z - z₀)).trans_lt hdist)
    have hre := abs_lt.mp ((Complex.abs_re_le_norm (z - z₀)).trans_lt hdist)
    simp only [Complex.sub_im] at him; simp only [Complex.sub_re] at hre
    have hzim_pos : 0 < z.im := by linarith
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hm1 : m_lo ≤ ⌊Real.log z.im / Real.log 2⌋ := Int.floor_mono
      (div_le_div_of_nonneg_right (Real.log_le_log (by linarith) (by linarith)) hlog2.le)
    have hm2 : ⌊Real.log z.im / Real.log 2⌋ ≤ m_hi := Int.floor_mono
      (div_le_div_of_nonneg_right (Real.log_le_log hzim_pos (by linarith)) hlog2.le)
    refine eta_eq_finset_sum hzim_pos fun p hp ↦ ?_
    simp only [activeFinset_def, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with ⟨n, hn, hp_eq⟩
    have hk_lo : ⌊(z₀.re - r) / (2 : ℝ) ^ n⌋ ≤ ⌊z.re / (2 : ℝ) ^ n⌋ :=
      Int.floor_mono (div_le_div_of_nonneg_right (by linarith) (zpow_two_pos n).le)
    have hk_hi : ⌊z.re / (2 : ℝ) ^ n⌋ ≤ ⌊(z₀.re + r) / (2 : ℝ) ^ n⌋ :=
      Int.floor_mono (div_le_div_of_nonneg_right (by linarith) (zpow_two_pos n).le)
    rw [Finset.mem_biUnion]
    refine ⟨n, Finset.mem_Icc.2 ⟨by omega, by omega⟩, Finset.mem_image.2 ?_⟩
    rcases hp_eq with rfl | rfl
    · exact ⟨_, Finset.mem_Icc.2 ⟨hk_lo, by omega⟩, rfl⟩
    · exact ⟨_, Finset.mem_Icc.2 ⟨by omega, by omega⟩, rfl⟩
  exact ((ContDiffAt.sum fun p _ ↦ by
    split_ifs; exacts [contDiffAt_phi p.1 p.2 hz₀, contDiffAt_const]).congr_of_eventuallyEq
    heq).contDiffWithinAt

private lemma lintegral_fderiv_eta_whitneyT_le {M : ℝ} (hM : ∀ t, |deriv bump t| ≤ M)
    (hM_pos : 0 < M) (E : Set ℝ) (α₁ α₂ : ℝ) (Nmax n₀ k₀ : ℤ) :
    ∫⁻ z in whitneyT n₀ k₀, ENNReal.ofReal ‖fderiv ℝ (eta E α₁ α₂ Nmax) z‖ ≤
      if isBoundary E α₁ α₂ Nmax n₀ k₀ then
        ENNReal.ofReal (2 * M * (1 + 2 / Real.log 2) * (2 : ℝ) ^ n₀)
      else 0 := by
  have hae : whitneyT n₀ k₀ =ᵐ[volume] intWhitneyT n₀ k₀ :=
    ae_eq_set.2 ⟨volume_whitneyT_diff_int n₀ k₀, measure_mono_null (Set.sdiff_eq_empty.2
      (show intWhitneyT n₀ k₀ ⊆ whitneyT n₀ k₀ from
        fun _ hz ↦ ⟨⟨hz.1.le, hz.2.1⟩, hz.2.2.1.le, hz.2.2.2⟩)).subset measure_empty⟩
  rw [setLIntegral_congr hae]
  set S₄ : Finset (ℤ × ℤ) := {(n₀, k₀), (n₀, k₀ + 1), (n₀ + 1, k₀ / 2), (n₀ + 1, k₀ / 2 + 1)}
  have heq_on : ∀ z ∈ intWhitneyT n₀ k₀, eta E α₁ α₂ Nmax z =
      ∑ p ∈ S₄, if label E α₁ α₂ Nmax p.1 p.2 then phi p.1 p.2 z else 0 := fun z hz ↦
    eta_eq_finset_sum (lt_trans (zpow_two_pos _) hz.2.2.1)
      (by rw [activeFinset_eq_on_intWhitneyT hz])
  cases hb : isBoundary E α₁ α₂ Nmax n₀ k₀
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hall : ∀ p ∈ S₄, label E α₁ α₂ Nmax p.1 p.2 = label E α₁ α₂ Nmax n₀ k₀ := by
      have hnb : isBoundary E α₁ α₂ Nmax n₀ k₀ ≠ true := by simp [hb]
      simp only [isBoundary, Bool.or_eq_true, not_or, bne_iff_ne, ne_eq, not_not] at hnb
      intro p hp; simp only [S₄, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl
      exacts [rfl, hnb.1.1.symm, hnb.1.2.symm, hnb.2.symm.trans hnb.1.2.symm]
    have hconst : ∀ z ∈ intWhitneyT n₀ k₀,
        eta E α₁ α₂ Nmax z = if label E α₁ α₂ Nmax n₀ k₀ then (1 : ℝ) else 0 := fun z hz ↦ by
      rw [heq_on z hz]; have hsum := sum_phi_active z
      rw [activeFinset_eq_on_intWhitneyT hz] at hsum
      cases hlbl : label E α₁ α₂ Nmax n₀ k₀
      · exact Finset.sum_eq_zero fun p hp ↦ by rw [hall p hp, hlbl]; simp
      · exact (Finset.sum_congr rfl fun p hp ↦ by rw [hall p hp, hlbl]; simp).trans hsum
    rw [setLIntegral_congr_fun (isOpen_intWhitneyT n₀ k₀).measurableSet (g := fun _ ↦ 0)
      fun z hz ↦ by
        have hev :
            eta E α₁ α₂ Nmax =ᶠ[𝓝 z] fun _ ↦ if label E α₁ α₂ Nmax n₀ k₀ then (1 : ℝ) else 0 :=
          Filter.mem_of_superset ((isOpen_intWhitneyT n₀ k₀).mem_nhds hz) hconst
        simp [hev.fderiv_eq, fderiv_const_apply],
      lintegral_zero]
  · simp only [↓reduceIte]
    have hpt : ∀ z ∈ intWhitneyT n₀ k₀,
        ‖fderiv ℝ (eta E α₁ α₂ Nmax) z‖ ≤ 4 * M * (1 + 2 / Real.log 2) * (2 : ℝ) ^ (-n₀) :=
      fun z hz ↦ by
        have hev : eta E α₁ α₂ Nmax =ᶠ[𝓝 z]
            fun w ↦ ∑ p ∈ S₄, if label E α₁ α₂ Nmax p.1 p.2 then phi p.1 p.2 w else 0 :=
          Filter.mem_of_superset ((isOpen_intWhitneyT n₀ k₀).mem_nhds hz) heq_on
        rw [hev.fderiv_eq, fderiv_fun_sum fun p _ ↦ by
          split_ifs
          · exact (contDiffAt_phi p.1 p.2
              (lt_trans (zpow_two_pos _) hz.2.2.1)).differentiableAt (by simp)
          · exact differentiableAt_const 0]
        have hterm : ∀ p ∈ S₄,
            ‖fderiv ℝ (fun w ↦ if label E α₁ α₂ Nmax p.1 p.2 then phi p.1 p.2 w else 0) z‖ ≤
              M * (1 + 2 / Real.log 2) * (2 : ℝ) ^ (-n₀) := fun p hp ↦ by
          split_ifs
          · have hp1 : n₀ ≤ p.1 := by
              simp only [S₄, Finset.mem_insert, Finset.mem_singleton] at hp
              rcases hp with rfl | rfl | rfl | rfl <;> omega
            exact norm_fderiv_phi_le hM hM_pos.le hp1 hz.2.2.1
          · rw [fderiv_const_apply, norm_zero]; positivity
        have hcard : (S₄.card : ℝ) ≤ 4 := by
          exact_mod_cast le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ <|
            le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ <|
              le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ <| by simp)))
        have hsum_le :
            ‖∑ p ∈ S₄, _‖ ≤ (S₄.card : ℝ) * (M * (1 + 2 / Real.log 2) * (2 : ℝ) ^ (-n₀)) :=
          (norm_sum_le _ _).trans (by simpa using Finset.sum_le_sum hterm)
        have hnn : 0 ≤ M * (1 + 2 / Real.log 2) * (2 : ℝ) ^ (-n₀) := by positivity
        nlinarith
    calc ∫⁻ z in intWhitneyT n₀ k₀, ENNReal.ofReal ‖fderiv ℝ (eta E α₁ α₂ Nmax) z‖
        ≤ ENNReal.ofReal (4 * M * (1 + 2 / Real.log 2) * (2 : ℝ) ^ (-n₀)) *
            volume (intWhitneyT n₀ k₀) :=
          (setLIntegral_mono' (isOpen_intWhitneyT n₀ k₀).measurableSet
            fun z hz ↦ ENNReal.ofReal_le_ofReal (hpt z hz)).trans_eq (setLIntegral_const _ _)
      _ = ENNReal.ofReal (2 * M * (1 + 2 / Real.log 2) * (2 : ℝ) ^ n₀) := by
          rw [← measure_congr hae, volume_whitneyT, ← ENNReal.ofReal_mul (by positivity)]; congr 1
          have hcancel : (2 : ℝ) ^ (-n₀) * (2 : ℝ) ^ n₀ = 1 := by
            rw [zpow_neg]; exact inv_mul_cancel₀ (zpow_two_pos n₀).ne'
          linear_combination (2 * M * (1 + 2 / Real.log 2) * (2 : ℝ) ^ n₀) * hcancel

private lemma lintegral_fderiv_eta_tent_le {E : Set ℝ} (hE : IsCompact E)
    {α₁ α₂ : ℝ} (hα₂_pos : 0 < α₂) (hα₂_lt : α₂ < 1) (hα₁_eq : α₁ = α₂ ^ 2 / 2000)
    (Nmax : ℤ) {M : ℝ} (hM : ∀ t, |deriv bump t| ≤ M) (hM_pos : 0 < M) {a b : ℝ} (hab : a < b) :
    ∫⁻ z in {z : ℂ | a ≤ z.re ∧ z.re ≤ b ∧ 0 < z.im ∧ z.im ≤ b - a},
      ENNReal.ofReal ‖fderiv ℝ (eta E α₁ α₂ Nmax) z‖ ≤
      ENNReal.ofReal (336 * M * (1 + 2 / Real.log 2) * (b - a)) := by
  set n₀ : ℤ := ⌊Real.log (b - a) / Real.log 2⌋ + 1; set j₀ : ℤ := ⌊a / (2 : ℝ) ^ n₀⌋
  obtain ⟨hlo, hba_lt⟩ := zpow_two_floor_log_bounds (sub_pos.mpr hab)
  have h2n0_le : (2 : ℝ) ^ n₀ ≤ 2 * (b - a) := by
    have : (2 : ℝ) ^ (n₀ - 1) ≤ b - a := by simpa [n₀] using hlo
    rw [zpow_two_pred] at this; linarith
  have hdyadic_block : ∀ j : ℤ,
      ∫⁻ z in ⋃ p : {p : ℤ × ℤ // p.1 ≤ n₀ ∧ dyadicI p.1 p.2 ⊆ dyadicI n₀ j},
          whitneyT p.1.1 p.1.2,
        ENNReal.ofReal ‖fderiv ℝ (eta E α₁ α₂ Nmax) z‖ ≤
        ENNReal.ofReal (84 * M * (1 + 2 / Real.log 2) * (2 : ℝ) ^ n₀) := fun j ↦ by
    set T := {p : ℤ × ℤ // p.1 ≤ n₀ ∧ dyadicI p.1 p.2 ⊆ dyadicI n₀ j}
    refine (lintegral_iUnion_le _ _).trans ?_; rw [tsum_eq_iSup_sum]; refine iSup_le fun s ↦ ?_
    set d := s.sup (fun p : T ↦ (n₀ - p.1.1).toNat)
    have himg_sub : s.image Subtype.val ⊆ descFinset n₀ j d := fun q hq ↦ by
      rcases Finset.mem_image.1 hq with ⟨p, hps, rfl⟩
      have hle : (n₀ - p.1.1).toNat ≤ d :=
        Finset.le_sup (f := fun p : T ↦ (n₀ - p.1.1).toNat) hps
      exact (mem_descFinset_iff n₀ j d p.1).2 ⟨by have := p.2.1; omega, p.2.1, p.2.2⟩
    let w : ℤ × ℤ → ℝ≥0∞ := fun q ↦ if isBoundary E α₁ α₂ Nmax q.1 q.2 then
      ENNReal.ofReal (2 * M * (1 + 2 / Real.log 2) * (2 : ℝ) ^ q.1) else 0
    have hsum_le : ∑ p ∈ s, ∫⁻ z in whitneyT p.1.1 p.1.2,
          ENNReal.ofReal ‖fderiv ℝ (eta E α₁ α₂ Nmax) z‖ ≤ ∑ q ∈ descFinset n₀ j d, w q :=
      ((Finset.sum_le_sum fun p _ ↦
          lintegral_fderiv_eta_whitneyT_le hM hM_pos E α₁ α₂ Nmax _ _).trans_eq
        (Finset.sum_image (f := w) (fun _ _ _ _ h ↦ Subtype.ext h)).symm).trans
        (Finset.sum_le_sum_of_subset himg_sub)
    refine hsum_le.trans ?_; dsimp only [w]
    rw [← Finset.sum_filter, ← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity),
      ← Finset.mul_sum]
    refine ENNReal.ofReal_le_ofReal ?_
    have hbd := boundary_sum_descFinset_le hE hα₂_pos hα₂_lt hα₁_eq Nmax n₀ j d
    have hpos_c : 0 ≤ 2 * M * (1 + 2 / Real.log 2) := by positivity
    nlinarith
  have hcov_tent : {z : ℂ | a ≤ z.re ∧ z.re ≤ b ∧ 0 < z.im ∧ z.im ≤ b - a} ⊆
      (⋃ p : {p : ℤ × ℤ // p.1 ≤ n₀ ∧ dyadicI p.1 p.2 ⊆ dyadicI n₀ j₀}, whitneyT p.1.1 p.1.2) ∪
      (⋃ p : {p : ℤ × ℤ // p.1 ≤ n₀ ∧ dyadicI p.1 p.2 ⊆ dyadicI n₀ (j₀ + 1)},
        whitneyT p.1.1 p.1.2) := by
    intro z ⟨hza, hzb, hzim, hzim_le⟩
    set n := ⌊Real.log z.im / Real.log 2⌋ + 1; set k := ⌊z.re / (2 : ℝ) ^ n⌋
    have hzW : z ∈ whitneyT n k := mem_whitneyT_of_im_pos hzim
    have hn_le : n ≤ n₀ := by
      have h1 : (2 : ℝ) ^ (n - 1) < (2 : ℝ) ^ n₀ :=
        lt_of_le_of_lt hzW.2.1 (lt_of_le_of_lt hzim_le hba_lt)
      have hlt : n - 1 < n₀ := by
        by_contra hge; exact h1.not_ge (zpow_le_zpow_right₀ (by norm_num) (not_lt.mp hge))
      omega
    have ha_ge : (j₀ : ℝ) * (2 : ℝ) ^ n₀ ≤ a := (le_div_iff₀ (zpow_two_pos n₀)).mp (Int.floor_le _)
    have ha_lt : a < ((j₀ + 1 : ℤ) : ℝ) * (2 : ℝ) ^ n₀ := by
      push_cast; exact (div_lt_iff₀ (zpow_two_pos n₀)).mp (Int.lt_floor_add_one _)
    have hzb_lt : z.re < ((j₀ + 1 + 1 : ℤ) : ℝ) * (2 : ℝ) ^ n₀ := by
      push_cast at ha_lt ⊢; linarith
    rcases lt_or_ge z.re (((j₀ + 1 : ℤ) : ℝ) * (2 : ℝ) ^ n₀) with hleft | hright
    · left; exact Set.mem_iUnion.2 ⟨⟨(n, k), hn_le, (dyadicI_subset_or_disjoint hn_le).resolve_right
        fun hd ↦ Set.disjoint_left.mp hd hzW.1 ⟨by linarith, hleft⟩⟩, hzW⟩
    · right; exact Set.mem_iUnion.2 ⟨⟨(n, k), hn_le,
        (dyadicI_subset_or_disjoint hn_le).resolve_right
          fun hd ↦ Set.disjoint_left.mp hd hzW.1 ⟨hright, hzb_lt⟩⟩, hzW⟩
  calc ∫⁻ z in {z : ℂ | a ≤ z.re ∧ z.re ≤ b ∧ 0 < z.im ∧ z.im ≤ b - a},
        ENNReal.ofReal ‖fderiv ℝ (eta E α₁ α₂ Nmax) z‖
      ≤ ENNReal.ofReal (84 * M * (1 + 2 / Real.log 2) * (2 : ℝ) ^ n₀) +
        ENNReal.ofReal (84 * M * (1 + 2 / Real.log 2) * (2 : ℝ) ^ n₀) :=
        ((lintegral_mono_set hcov_tent).trans (lintegral_union_le _ _ _)).trans
          (add_le_add (hdyadic_block j₀) (hdyadic_block (j₀ + 1)))
    _ = ENNReal.ofReal (168 * M * (1 + 2 / Real.log 2) * (2 : ℝ) ^ n₀) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
    _ ≤ ENNReal.ofReal (336 * M * (1 + 2 / Real.log 2) * (b - a)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hpos_c : 0 ≤ 168 * M * (1 + 2 / Real.log 2) := by positivity
        nlinarith

/-! ### Section 4: Main Public Theorem -/

public section

/-- Garnett–Jones smooth hysteresis cutoff on the upper half-plane: for any threshold
`ε₀ ∈ (0, 1/2)`, there exist `ε₁ ∈ (0, ε₀)` and a Carleson constant `C > 0` (both depending
only on `ε₀`) such that for every compact set `E ⊆ ℝ`, there exists a `C^∞` cutoff `η : ℂ → ℝ`
on `ℂ₊ = {z : ℂ | 0 < z.im}` with `0 ≤ η ≤ 1`, `η = 1` where `ω(·, E) ≥ ε₀`, `η = 0` where
`ω(·, E) ≤ ε₁`, bounded support in `ℂ₊`, globally integrable gradient on `ℂ₊`, and Carleson
gradient bound `∫_{Q([a,b])} ‖fderiv ℝ η z‖ ≤ C * (b - a)` for all `a < b`. -/
theorem exists_hysteresis_cutoff {ε₀ : ℝ} (hε₀_pos : 0 < ε₀) (hε₀_lt : ε₀ < 1 / 2) :
    ∃ ε₁ : ℝ, 0 < ε₁ ∧ ε₁ < ε₀ ∧
      ∃ C : ℝ, 0 < C ∧
        ∀ E : Set ℝ, IsCompact E →
          ∃ η : ℂ → ℝ,
            ContDiffOn ℝ ∞ η {z : ℂ | 0 < z.im} ∧
            (∀ z : ℂ, 0 < z.im → 0 ≤ η z ∧ η z ≤ 1) ∧
            (∀ z : ℂ, 0 < z.im →
              ε₀ ≤ (∫ t in E, (1 / Real.pi) * (z.im / ((z.re - t) ^ 2 + z.im ^ 2))) → η z = 1) ∧
            (∀ z : ℂ, 0 < z.im →
              (∫ t in E, (1 / Real.pi) * (z.im / ((z.re - t) ^ 2 + z.im ^ 2))) ≤ ε₁ → η z = 0) ∧
            (∃ R : ℝ, 0 < R ∧ ∀ z : ℂ, 0 < z.im → R ≤ ‖z‖ → η z = 0) ∧
            IntegrableOn (fun z : ℂ ↦ ‖fderiv ℝ η z‖) {z : ℂ | 0 < z.im} volume ∧
            ∀ a b : ℝ, a < b →
              ∫ z in {z : ℂ | a ≤ z.re ∧ z.re ≤ b ∧ 0 < z.im ∧ z.im ≤ b - a},
                ‖fderiv ℝ η z‖ ≤ C * (b - a) := by
  obtain ⟨M, hM_pos, hM⟩ := exists_deriv_bump_bound
  set α₂ := ε₀ / 3000; set α₁ := α₂ ^ 2 / 2000; set ε₁ := α₁ / 3000
  set C := 336 * M * (1 + 2 / Real.log 2)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hα₂_pos : 0 < α₂ := by positivity
  have hα₂_lt : α₂ < 1 := by simp only [α₂]; linarith
  have hα₁_pos : 0 < α₁ := by positivity
  have hα₁_lt : α₁ < α₂ := by simp only [α₁]; nlinarith
  have hε₁_lt : ε₁ < ε₀ := by
    have : α₂ < ε₀ := by simp only [α₂]; linarith
    have : ε₁ < α₁ := by simp only [ε₁]; linarith
    linarith
  refine ⟨ε₁, by positivity, hε₁_lt, C, by positivity, fun E hE ↦ ?_⟩
  obtain ⟨Nmax, hNmax⟩ := exists_top_scale hE hα₁_pos
  set R := 3 * (2 : ℝ) ^ Nmax; have hR_pos : 0 < R := by positivity
  have hUHP_open : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have hcont_uhp : ContinuousOn (fun z : ℂ ↦ ‖fderiv ℝ (eta E α₁ α₂ Nmax) z‖) {z : ℂ | 0 < z.im} :=
    continuous_norm.comp_continuousOn
      ((contDiffOn_eta E α₁ α₂ Nmax).continuousOn_fderiv_of_isOpen hUHP_open (by simp))
  have hsupp : ∀ z : ℂ, 0 < z.im → R ≤ ‖z‖ → eta E α₁ α₂ Nmax z = 0 := fun z hz hR ↦ by
    simp only [eta, hz, ↓reduceIte]; refine Finset.sum_eq_zero fun p _ ↦ ?_
    by_cases hphi : phi p.1 p.2 z = 0
    · simp [hphi]
    · have hlbl : label E α₁ α₂ Nmax p.1 p.2 = false := by
        by_contra htrue; have ht := Bool.eq_true_of_not_eq_false htrue
        have hp_lt := lt_Nmax_of_label_true ht
        have hα1_lt' := alpha1_lt_of_label_true hα₁_lt ht
        have hk_lt : |(p.2 : ℝ) * (2 : ℝ) ^ p.1| < (2 : ℝ) ^ Nmax := by
          by_contra hge; exact hα1_lt'.not_ge (hNmax p.1 p.2 (Or.inr (not_lt.mp hge))).le
        obtain ⟨_, hy2, hx1, hx2⟩ := phi_support_bounds hz hphi
        have hpow_le := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hp_lt.le
        have hre_lt : |z.re| < 2 * (2 : ℝ) ^ Nmax := by
          rw [abs_lt] at hk_lt ⊢
          exact ⟨by linarith [zpow_two_pos p.1], by linarith [zpow_two_pos p.1]⟩
        have hnorm_le := Complex.norm_le_abs_re_add_abs_im z
        rw [abs_of_pos hz] at hnorm_le; simp only [R] at hR; linarith
      simp [hlbl]
  refine ⟨eta E α₁ α₂ Nmax, contDiffOn_eta E α₁ α₂ Nmax, ?_, ?_, ?_, ⟨R, hR_pos, hsupp⟩, ?_, ?_⟩
  · intro z hz; simp only [eta, hz, ↓reduceIte]
    exact ⟨Finset.sum_nonneg fun p _ ↦ by split_ifs; exacts [phi_nonneg _ _ _, le_rfl],
      (Finset.sum_le_sum fun p _ ↦ by split_ifs; exacts [le_rfl, phi_nonneg _ _ _]).trans_eq
        (sum_phi_active z)⟩
  · intro z hz hge; change ε₀ ≤ harmonicMeasure E z at hge
    simp only [eta, hz, ↓reduceIte]; rw [← sum_phi_active z]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases hphi : phi p.1 p.2 z = 0
    · simp [hphi]
    · have hhar := (phi_support_harnack hE hz hphi).1
      have hge_α₂ : α₂ ≤ harmonicMeasure E (whitneyPt p.1 p.2) := by simp only [α₂]; linarith
      have hp_lt : p.1 < Nmax := by
        by_contra hN; linarith [hNmax p.1 p.2 (Or.inl (not_lt.mp hN))]
      simp [label_eq_of_lt E α₁ α₂ Nmax hp_lt, hge_α₂]
  · intro z hz hle; change harmonicMeasure E z ≤ ε₁ at hle
    simp only [eta, hz, ↓reduceIte]; refine Finset.sum_eq_zero fun p _ ↦ ?_
    by_cases hphi : phi p.1 p.2 z = 0
    · simp [hphi]
    · have hhar := (phi_support_harnack hE hz hphi).2
      have hle_α₁ : harmonicMeasure E (whitneyPt p.1 p.2) ≤ α₁ := by
        simp only [ε₁] at hle; linarith
      have hlbl : label E α₁ α₂ Nmax p.1 p.2 = false := by
        by_contra htrue
        linarith [alpha1_lt_of_label_true hα₁_lt (Bool.eq_true_of_not_eq_false htrue)]
      simp [hlbl]
  · set Q₀ := {z : ℂ | -2 * R ≤ z.re ∧ z.re ≤ 2 * R ∧ 0 < z.im ∧ z.im ≤ 4 * R}
    have hdiff_zero : ∫⁻ z in {z : ℂ | 0 < z.im} \ Q₀,
        ENNReal.ofReal ‖fderiv ℝ (eta E α₁ α₂ Nmax) z‖ = 0 := by
      rw [setLIntegral_congr_fun
        (hUHP_open.measurableSet.diff (measurableSet_tent (-2 * R) (2 * R) (4 * R)))
        (g := fun _ ↦ 0), lintegral_zero]
      intro z ⟨hz, hnot⟩
      have hzim : 0 < z.im := hz
      have hnot' : ¬(-2 * R ≤ z.re ∧ z.re ≤ 2 * R ∧ 0 < z.im ∧ z.im ≤ 4 * R) := hnot
      rw [not_and_or, not_and_or, not_and_or, not_le, not_le, not_lt, not_le] at hnot'
      have hgtR : R < ‖z‖ := by
        rcases hnot' with h1 | h2 | h3 | h4
        · have := Complex.abs_re_le_norm z; rw [abs_of_neg (by linarith)] at this; linarith
        · have := Complex.abs_re_le_norm z; rw [abs_of_pos (by linarith)] at this; linarith
        · linarith
        · have := Complex.abs_im_le_norm z; rw [abs_of_pos hzim] at this; linarith
      have hev : eta E α₁ α₂ Nmax =ᶠ[𝓝 z] fun _ ↦ (0 : ℝ) :=
        Filter.mem_of_superset ((hUHP_open.inter (isOpen_lt continuous_const continuous_norm))
          |>.mem_nhds ⟨hzim, hgtR⟩) fun w hw ↦ hsupp w hw.1 hw.2.le
      simp [hev.fderiv_eq, fderiv_const_apply]
    have hlint_uhp : ∫⁻ z in {z : ℂ | 0 < z.im},
        ENNReal.ofReal ‖fderiv ℝ (eta E α₁ α₂ Nmax) z‖ ≤ ENNReal.ofReal (C * (4 * R)) := by
      have hle_Q₀ : ∫⁻ z in {z : ℂ | 0 < z.im}, ENNReal.ofReal ‖fderiv ℝ (eta E α₁ α₂ Nmax) z‖ ≤
          ∫⁻ z in Q₀, ENNReal.ofReal ‖fderiv ℝ (eta E α₁ α₂ Nmax) z‖ :=
        ((lintegral_mono_set (show {z : ℂ | 0 < z.im} ⊆ Q₀ ∪ ({z : ℂ | 0 < z.im} \ Q₀) from
          fun z hz ↦ by by_cases h : z ∈ Q₀ <;> [exact Or.inl h; exact Or.inr ⟨hz, h⟩])).trans
          (lintegral_union_le _ _ _)).trans_eq (by rw [hdiff_zero, add_zero])
      rw [show Q₀ = {z : ℂ | -2 * R ≤ z.re ∧ z.re ≤ 2 * R ∧ 0 < z.im ∧ z.im ≤ 2 * R - (-2 * R)} by
        ext z; simp only [Q₀, show 2 * R - (-2 * R) = 4 * R by ring]] at hle_Q₀
      exact hle_Q₀.trans ((lintegral_fderiv_eta_tent_le hE hα₂_pos hα₂_lt rfl Nmax hM hM_pos
        (by linarith : -2 * R < 2 * R)).trans_eq (by congr 1; simp only [C]; ring))
    refine ⟨hcont_uhp.aestronglyMeasurable hUHP_open.measurableSet, ?_⟩
    rw [HasFiniteIntegral, show (fun z : ℂ ↦ ‖‖fderiv ℝ (eta E α₁ α₂ Nmax) z‖‖ₑ) =
      fun z : ℂ ↦ ENNReal.ofReal ‖fderiv ℝ (eta E α₁ α₂ Nmax) z‖ by ext z; simp]
    exact lt_of_le_of_lt hlint_uhp ENNReal.ofReal_lt_top
  · intro a b hab
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ norm_nonneg _)
      ((hcont_uhp.mono (t := {z : ℂ | a ≤ z.re ∧ z.re ≤ b ∧ 0 < z.im ∧ z.im ≤ b - a})
        fun _ hz ↦ hz.2.2.1).aestronglyMeasurable (measurableSet_tent a b (b - a)))]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (lintegral_fderiv_eta_tent_le hE hα₂_pos hα₂_lt rfl Nmax hM hM_pos hab)).trans_eq
      (ENNReal.toReal_ofReal (by positivity))

end

end Complex.Denjoy
