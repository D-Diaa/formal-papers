module

public import PaperLib.Analysis.PDE.WeightedNashDissipation.Rearrangement
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Piecewise-Affine 1D Weighted Pólya–Szegő and Weighted Nash Inequality

This module proves the one-dimensional weighted Pólya–Szegő inequality and the resulting weighted
Nash inequality for every compactly supported nonnegative continuous piecewise-affine function on
a finite grid (`TauCeti.PDE.weighted_nash_piecewiseAffine`).

## Main declarations

* `TauCeti.PDE.interval_affine_dirichlet_eq_level`: level-set identity for the weighted Dirichlet
  energy of a single affine segment.
* `TauCeti.PDE.finset_sq_sum_le_sum_mul_sum_div`: finite weighted Cauchy–Schwarz inequality.
* `TauCeti.PDE.weighted_nash_piecewiseAffine`: unconditional weighted Nash inequality for
  compactly supported nonnegative piecewise-affine functions via weighted decreasing rearrangement.
-/

@[expose] public section

noncomputable section

namespace TauCeti.PDE

open Filter MeasureTheory Set Topology
open scoped Real BigOperators

/-- On a compact interval $[a, b]$ ($a < b$), the affine interpolant between $(a, y_0)$ and
$(b, y_1)$ has slope $s = (y_1 - y_0) / (b - a)$. When $y_0 \ne y_1$ and $r \ge 0$ is
continuous, the weighted Dirichlet energy over $[a, b]$ equals the level-set integral of
$|s|\,r(x(t))$ over $[\min(y_0, y_1), \max(y_0, y_1)]$. -/
theorem interval_affine_dirichlet_eq_level {r : ℝ → ℝ} {a b y₀ y₁ : ℝ}
    (hab : a < b) (hrc : Continuous r) :
    let s : ℝ := (y₁ - y₀) / (b - a)
    ∫ x in a..b, s ^ 2 * r x =
      ∫ t in min y₀ y₁..max y₀ y₁, |s| * r (a + (t - y₀) / s) := by
  intro s
  rcases eq_or_ne y₀ y₁ with rfl | hne
  · simp [s]
  · have hba : 0 < b - a := sub_pos.mpr hab
    have hs_ne : s ≠ 0 := div_ne_zero (sub_ne_zero.mpr hne.symm) hba.ne'
    have hderiv : ∀ t ∈ uIcc (min y₀ y₁) (max y₀ y₁),
        HasDerivAt (fun z ↦ a + (z - y₀) / s) s⁻¹ t := fun t _ ↦ by
      have h1 : HasDerivAt (fun z ↦ (z - y₀) / s) (1 / s) t :=
        ((hasDerivAt_id t).sub_const y₀).div_const s
      simpa [one_div] using h1.const_add a
    have hsub := intervalIntegral.integral_comp_mul_deriv
      (f := fun z ↦ a + (z - y₀) / s) (f' := fun _ ↦ s⁻¹)
      (g := fun u ↦ |s| * r u) hderiv continuous_const.continuousOn
      (continuous_const.mul hrc)
    have hpull : (∫ t in min y₀ y₁..max y₀ y₁,
          ((fun u ↦ |s| * r u) ∘ fun z ↦ a + (z - y₀) / s) t * s⁻¹) =
        s⁻¹ * ∫ t in min y₀ y₁..max y₀ y₁, |s| * r (a + (t - y₀) / s) := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun _ _ ↦ by dsimp [Function.comp]; ring
    rw [hpull] at hsub
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hs_pos : 0 < s := div_pos (sub_pos.mpr hlt) hba
      have hl : a + (min y₀ y₁ - y₀) / s = a := by
        rw [min_eq_left hlt.le, sub_self, zero_div, add_zero]
      have hr_pt : a + (max y₀ y₁ - y₀) / s = b := by
        rw [max_eq_right hlt.le]; dsimp only [s]; field_simp [hne.symm, hba.ne']; ring
      rw [hl, hr_pt] at hsub
      have h1 : ∫ t in min y₀ y₁..max y₀ y₁, |s| * r (a + (t - y₀) / s) =
          s * ∫ u in a..b, |s| * r u := by
        calc ∫ t in min y₀ y₁..max y₀ y₁, |s| * r (a + (t - y₀) / s)
            = s * (s⁻¹ * ∫ t in min y₀ y₁..max y₀ y₁, |s| * r (a + (t - y₀) / s)) := by
              field_simp [hs_ne]
          _ = s * ∫ u in a..b, |s| * r u := by rw [hsub]
      rw [h1, ← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun x _ ↦ by rw [abs_of_pos hs_pos]; ring
    · have hs_neg : s < 0 := div_neg_of_neg_of_pos (sub_neg.mpr hgt) hba
      have hl : a + (min y₀ y₁ - y₀) / s = b := by
        rw [min_eq_right hgt.le]; dsimp only [s]; field_simp [hne.symm, hba.ne']; ring
      have hr_pt : a + (max y₀ y₁ - y₀) / s = a := by
        rw [max_eq_left hgt.le, sub_self, zero_div, add_zero]
      rw [hl, hr_pt, intervalIntegral.integral_symm a b] at hsub
      have h1 : ∫ t in min y₀ y₁..max y₀ y₁, |s| * r (a + (t - y₀) / s) =
          (-s) * ∫ u in a..b, |s| * r u := by
        calc ∫ t in min y₀ y₁..max y₀ y₁, |s| * r (a + (t - y₀) / s)
            = s * (s⁻¹ * ∫ t in min y₀ y₁..max y₀ y₁, |s| * r (a + (t - y₀) / s)) := by
              field_simp [hs_ne]
          _ = (-s) * ∫ u in a..b, |s| * r u := by rw [hsub]; ring
      rw [h1, ← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun x _ ↦ by rw [abs_of_neg hs_neg]; ring

/-- Cauchy–Schwarz on a finite sum with nonnegative weights $w_i$ and positive multipliers $a_i$:
$$\Bigl(\sum_{i \in S} w_i\Bigr)^2
  \le \Bigl(\sum_{i \in S} w_i a_i\Bigr)\Bigl(\sum_{i \in S} \frac{w_i}{a_i}\Bigr).$$ -/
theorem finset_sq_sum_le_sum_mul_sum_div {ι : Type*} (S : Finset ι)
    {w a : ι → ℝ} (hw : ∀ i ∈ S, 0 ≤ w i) (ha : ∀ i ∈ S, 0 < a i) :
    (∑ i ∈ S, w i) ^ 2 ≤ (∑ i ∈ S, w i * a i) * (∑ i ∈ S, w i / a i) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S
    (fun i ↦ Real.sqrt (w i * a i)) (fun i ↦ Real.sqrt (w i / a i))
  have hlhs : ∑ i ∈ S, Real.sqrt (w i * a i) * Real.sqrt (w i / a i) = ∑ i ∈ S, w i := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hwi := hw i hi; have hai := ha i hi
    rw [← Real.sqrt_mul (mul_nonneg hwi hai.le),
      show w i * a i * (w i / a i) = (w i) ^ 2 by field_simp [hai.ne'], Real.sqrt_sq hwi]
  have hrhs1 : ∑ i ∈ S, Real.sqrt (w i * a i) ^ 2 = ∑ i ∈ S, w i * a i :=
    Finset.sum_congr rfl fun i hi ↦ Real.sq_sqrt (mul_nonneg (hw i hi) (ha i hi).le)
  have hrhs2 : ∑ i ∈ S, Real.sqrt (w i / a i) ^ 2 = ∑ i ∈ S, w i / a i :=
    Finset.sum_congr rfl fun i hi ↦ Real.sq_sqrt (div_nonneg (hw i hi) (ha i hi).le)
  rwa [hlhs, hrhs1, hrhs2] at hcs

private abbrev segSlope {N : ℕ} (x : Fin (N + 1) → ℝ) (f : ℝ → ℝ) (i : Fin N) : ℝ :=
  (f (x i.succ) - f (x i.castSucc)) / (x i.succ - x i.castSucc)

private abbrev segInv {N : ℕ} (x : Fin (N + 1) → ℝ) (f : ℝ → ℝ) (i : Fin N) (t : ℝ) : ℝ :=
  x i.castSucc + (t - f (x i.castSucc)) / segSlope x f i

private lemma affine_bounds {a b y₀ y₁ z : ℝ} (hab : a < b) (hz : z ∈ Icc a b) :
    min y₀ y₁ ≤ y₀ + ((y₁ - y₀) / (b - a)) * (z - a) ∧
      y₀ + ((y₁ - y₀) / (b - a)) * (z - a) ≤ max y₀ y₁ := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hθ0 : 0 ≤ (z - a) / (b - a) := div_nonneg (sub_nonneg.mpr hz.1) hba.le
  have hθ1 : (z - a) / (b - a) ≤ 1 := (div_le_one hba).mpr (sub_le_sub_right hz.2 a)
  have heq : y₀ + ((y₁ - y₀) / (b - a)) * (z - a) =
      (1 - (z - a) / (b - a)) * y₀ + ((z - a) / (b - a)) * y₁ := by
    field_simp [hba.ne']; ring
  rw [heq]
  exact ⟨by nlinarith [min_le_left y₀ y₁, min_le_right y₀ y₁],
    by nlinarith [le_max_left y₀ y₁, le_max_right y₀ y₁]⟩

private lemma exists_grid_interval {N : ℕ} {x : Fin (N + 1) → ℝ} {z : ℝ}
    (hz0 : x 0 ≤ z) (hzN : z < x (Fin.last N)) :
    ∃ i : Fin N, x i.castSucc ≤ z ∧ z ≤ x i.succ := by
  classical
  have hne : (Finset.univ.filter (fun j : Fin (N + 1) ↦ x j ≤ z)).Nonempty :=
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, hz0⟩⟩
  set j := (Finset.univ.filter (fun j : Fin (N + 1) ↦ x j ≤ z)).max' hne
  have hj_le : x j ≤ z := (Finset.mem_filter.mp (Finset.max'_mem _ hne)).2
  have hj_lt : j < Fin.last N := by
    by_contra hge
    have heq : j = Fin.last N := le_antisymm (Fin.le_last j) (not_lt.mp hge)
    rw [heq] at hj_le; linarith
  refine ⟨⟨j.val, hj_lt⟩, hj_le, ?_⟩
  by_contra hgt
  have hle_j : (⟨j.val, hj_lt⟩ : Fin N).succ ≤ j :=
    Finset.le_max' (Finset.univ.filter (fun k : Fin (N + 1) ↦ x k ≤ z))
      (⟨j.val, hj_lt⟩ : Fin N).succ
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (not_le.mp hgt).le⟩)
  exact absurd (Fin.le_def.mp hle_j) (by simp)

private lemma piecewiseAffine_le_of_vertices {N : ℕ} {x : Fin (N + 1) → ℝ} {f : ℝ → ℝ} {M : ℝ}
    (hx : StrictMono x) (hM : 0 ≤ M)
    (hf_supp : ∀ z, z ≤ x 0 ∨ x (Fin.last N) ≤ z → f z = 0)
    (hf_affine : ∀ i : Fin N, ∀ z ∈ Icc (x i.castSucc) (x i.succ),
      f z = f (x i.castSucc) + segSlope x f i * (z - x i.castSucc))
    (hvert : ∀ j : Fin (N + 1), f (x j) ≤ M) (z : ℝ) : f z ≤ M := by
  by_cases hz : z ∈ Icc (x 0) (x (Fin.last N))
  · rcases eq_or_lt_of_le hz.2 with rfl | hz_lt
    · exact hvert (Fin.last N)
    · obtain ⟨i, h1, h2⟩ := exists_grid_interval hz.1 hz_lt
      rw [hf_affine i z ⟨h1, h2⟩]
      exact (affine_bounds (hx i.castSucc_lt_succ) ⟨h1, h2⟩).2.trans
        (max_le (hvert i.castSucc) (hvert i.succ))
  · rw [mem_Icc, not_and_or] at hz
    rw [hf_supp z (by rcases hz with h | h <;> [left; right] <;> linarith)]
    exact hM

/-- Contribution of a single affine segment $[a, b]$ with endpoint values $y_0, y_1$ to the
weighted superlevel mass on a value slab $[v_0, v_1]$ containing neither $y_0$ nor $y_1$ in its
interior. -/
private def segMass (r : ℝ → ℝ) (a b y₀ y₁ v₀ v₁ t : ℝ) : ℝ :=
  if v₁ ≤ min y₀ y₁ then ∫ z in a..b, r z
  else if y₀ ≤ v₀ ∧ v₁ ≤ y₁ then ∫ z in (a + (t - y₀) / ((y₁ - y₀) / (b - a)))..b, r z
  else if y₁ ≤ v₀ ∧ v₁ ≤ y₀ then ∫ z in a..(a + (t - y₀) / ((y₁ - y₀) / (b - a))), r z
  else 0

private lemma setIntegral_Ioo_gt_affine {r f : ℝ → ℝ} {a b y₀ y₁ v₀ v₁ t : ℝ}
    (hab : a < b) (hv : v₀ < v₁) (hy₀ : y₀ ∉ Ioo v₀ v₁) (hy₁ : y₁ ∉ Ioo v₀ v₁)
    (ht : t ∈ Ico v₀ v₁)
    (hf : ∀ z ∈ Icc a b, f z = y₀ + ((y₁ - y₀) / (b - a)) * (z - a)) :
    ∫ z in Ioo a b ∩ {z : ℝ | t < f z}, r z = segMass r a b y₀ y₁ v₀ v₁ t := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hy₀c : y₀ ≤ v₀ ∨ v₁ ≤ y₀ := by by_contra h; push Not at h; exact hy₀ ⟨h.1, h.2⟩
  have hy₁c : y₁ ≤ v₀ ∨ v₁ ≤ y₁ := by by_contra h; push Not at h; exact hy₁ ⟨h.1, h.2⟩
  set s : ℝ := (y₁ - y₀) / (b - a)
  unfold segMass
  rcases hy₀c with h₀l | h₀r <;> rcases hy₁c with h₁l | h₁r
  · have h1 : ¬ v₁ ≤ min y₀ y₁ := by linarith [min_le_left y₀ y₁]
    have h2 : ¬ (y₀ ≤ v₀ ∧ v₁ ≤ y₁) := fun h ↦ by linarith [h.2]
    have h3 : ¬ (y₁ ≤ v₀ ∧ v₁ ≤ y₀) := fun h ↦ by linarith [h.2]
    simp only [h1, h2, h3, ↓reduceIte]
    have hemp : Ioo a b ∩ {z : ℝ | t < f z} = ∅ := by
      ext z; simp only [mem_inter_iff, mem_Ioo, mem_ofPred_eq, mem_empty_iff_false, iff_false]
      rintro ⟨hz, htf⟩
      have hle := (affine_bounds hab ⟨hz.1.le, hz.2.le⟩).2.trans (max_le h₀l h₁l)
      rw [hf z ⟨hz.1.le, hz.2.le⟩] at htf; linarith [ht.1]
    rw [hemp, setIntegral_empty]
  · have h1 : ¬ v₁ ≤ min y₀ y₁ := by linarith [min_le_left y₀ y₁]
    have h2 : y₀ ≤ v₀ ∧ v₁ ≤ y₁ := ⟨h₀l, h₁r⟩
    simp only [h1, h2, and_self, ↓reduceIte]
    have hs : 0 < s := div_pos (by linarith) hba
    set x_t : ℝ := a + (t - y₀) / s
    have hxt_ge : a ≤ x_t := by
      dsimp only [x_t]; linarith [div_nonneg (show 0 ≤ t - y₀ by linarith [ht.1]) hs.le]
    have hxt_lt : x_t < b := by
      have hdiv : (t - y₀) / s < (y₁ - y₀) / s := div_lt_div_of_pos_right (by linarith [ht.2]) hs
      have heq : (y₁ - y₀) / s = b - a := by
        dsimp only [s]; field_simp [hba.ne', (by linarith : y₁ - y₀ ≠ 0)]
      dsimp only [x_t]; linarith
    have hset : Ioo a b ∩ {z : ℝ | t < f z} = Ioo x_t b := by
      ext z; simp only [mem_inter_iff, mem_Ioo, mem_ofPred_eq]
      constructor
      · rintro ⟨hz, htf⟩; rw [hf z ⟨hz.1.le, hz.2.le⟩] at htf
        have hlt : (t - y₀) / s < z - a := (div_lt_iff₀ hs).mpr (by linarith)
        exact ⟨by dsimp only [x_t]; linarith, hz.2⟩
      · rintro ⟨h1, h2⟩; have hza : a < z := hxt_ge.trans_lt h1
        refine ⟨⟨hza, h2⟩, ?_⟩; rw [hf z ⟨hza.le, h2.le⟩]
        have hlt : t - y₀ < (z - a) * s :=
          (div_lt_iff₀ hs).mp (show (t - y₀) / s < z - a by dsimp only [x_t] at h1; linarith)
        linarith
    rw [hset, setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hxt_lt.le]
  · have h1 : ¬ v₁ ≤ min y₀ y₁ := by linarith [min_le_right y₀ y₁]
    have h2 : ¬ (y₀ ≤ v₀ ∧ v₁ ≤ y₁) := fun h ↦ by linarith [h.1]
    have h3 : y₁ ≤ v₀ ∧ v₁ ≤ y₀ := ⟨h₁l, h₀r⟩
    simp only [h1, h2, h3, and_self, ↓reduceIte]
    have hs : s < 0 := div_neg_of_neg_of_pos (by linarith) hba
    set x_t : ℝ := a + (t - y₀) / s
    have hxt_gt : a < x_t := by
      dsimp only [x_t]; linarith [div_pos_of_neg_of_neg (show t - y₀ < 0 by linarith [ht.2]) hs]
    have hxt_le : x_t ≤ b := by
      have hdiv : (y₀ - t) / (-s) ≤ (y₀ - y₁) / (-s) :=
        div_le_div_of_nonneg_right (by linarith [ht.1]) (neg_pos.mpr hs).le
      have h2' : (t - y₀) / s = (y₀ - t) / (-s) := by rw [← neg_div_neg_eq, neg_sub]
      have h3' : (y₀ - y₁) / (-s) = b - a := by
        dsimp only [s]; field_simp [hba.ne', (by linarith : y₁ - y₀ ≠ 0)]; ring
      dsimp only [x_t]; linarith
    have hset : Ioo a b ∩ {z : ℝ | t < f z} = Ioo a x_t := by
      ext z; simp only [mem_inter_iff, mem_Ioo, mem_ofPred_eq]
      constructor
      · rintro ⟨hz, htf⟩; rw [hf z ⟨hz.1.le, hz.2.le⟩] at htf
        have hlt : z - a < (t - y₀) / s := (lt_div_iff_of_neg hs).mpr (by linarith)
        exact ⟨hz.1, by dsimp only [x_t]; linarith⟩
      · rintro ⟨h1, h2⟩; have hzb : z < b := h2.trans_le hxt_le
        refine ⟨⟨h1, hzb⟩, ?_⟩; rw [hf z ⟨h1.le, hzb.le⟩]
        have hlt : t - y₀ < (z - a) * s :=
          (lt_div_iff_of_neg hs).mp (show z - a < (t - y₀) / s by dsimp only [x_t] at h2; linarith)
        linarith
    rw [hset, setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hxt_gt.le]
  · simp only [le_min h₀r h₁r, ↓reduceIte]
    have hset : Ioo a b ∩ {z : ℝ | t < f z} = Ioo a b := by
      ext z; simp only [mem_inter_iff, mem_Ioo, mem_ofPred_eq, and_iff_left_iff_imp]
      intro hz; rw [hf z ⟨hz.1.le, hz.2.le⟩]
      have hge := (le_min h₀r h₁r).trans (affine_bounds hab ⟨hz.1.le, hz.2.le⟩).1
      linarith [ht.2]
    rw [hset, setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hab.le]

private lemma hasDerivAt_segMass {r : ℝ → ℝ} {a b y₀ y₁ v₀ v₁ t : ℝ}
    (hab : a < b) (hrc : Continuous r) (hv : v₀ < v₁) :
    let s : ℝ := (y₁ - y₀) / (b - a)
    HasDerivAt (segMass r a b y₀ y₁ v₀ v₁)
      (if (y₀ ≤ v₀ ∧ v₁ ≤ y₁) ∨ (y₁ ≤ v₀ ∧ v₁ ≤ y₀) then
        -(r (a + (t - y₀) / s) / |s|) else 0) t := by
  intro s
  have hba : 0 < b - a := sub_pos.mpr hab
  have hx : HasDerivAt (fun u ↦ a + (u - y₀) / s) (1 / s) t := by
    simpa using ((hasDerivAt_id t).sub_const y₀).div_const s |>.const_add a
  unfold segMass
  by_cases h1 : v₁ ≤ min y₀ y₁
  · have hnot : ¬ ((y₀ ≤ v₀ ∧ v₁ ≤ y₁) ∨ (y₁ ≤ v₀ ∧ v₁ ≤ y₀)) := by
      rintro (⟨h, _⟩ | ⟨h, _⟩) <;> linarith [min_le_left y₀ y₁, min_le_right y₀ y₁]
    simp only [h1, hnot, ↓reduceIte]; exact hasDerivAt_const t _
  · by_cases h2 : y₀ ≤ v₀ ∧ v₁ ≤ y₁
    · simp only [h1, h2, and_self, true_or, ↓reduceIte]
      have hs : 0 < s := div_pos (by linarith [h2.1, h2.2]) hba
      have hint : HasDerivAt (fun x ↦ ∫ z in x..b, r z) (-r (a + (t - y₀) / s))
          (a + (t - y₀) / s) :=
        intervalIntegral.integral_hasDerivAt_left (hrc.intervalIntegrable _ b)
          (hrc.stronglyMeasurableAtFilter _ _) hrc.continuousAt
      refine (hint.comp t hx).congr_deriv ?_; rw [abs_of_pos hs]; ring
    · by_cases h3 : y₁ ≤ v₀ ∧ v₁ ≤ y₀
      · simp only [h1, h2, h3, and_self, or_true, ↓reduceIte]
        have hs : s < 0 := div_neg_of_neg_of_pos (by linarith [h3.1, h3.2]) hba
        have hint : HasDerivAt (fun x ↦ ∫ z in a..x, r z) (r (a + (t - y₀) / s))
            (a + (t - y₀) / s) :=
          intervalIntegral.integral_hasDerivAt_right (hrc.intervalIntegrable a _)
            (hrc.stronglyMeasurableAtFilter _ _) hrc.continuousAt
        refine (hint.comp t hx).congr_deriv ?_; rw [abs_of_neg hs]; field_simp [hs.ne]
      · simp only [h1, h2, h3, or_self, ↓reduceIte]; exact hasDerivAt_const t _

private lemma setIntegral_grid_eq_sum_Ioo {N : ℕ} {x : Fin (N + 1) → ℝ} (hx : StrictMono x)
    {g : ℝ → ℝ} (hg : IntegrableOn g (Ioo (x 0) (x (Fin.last N)))) :
    ∫ z in Ioo (x 0) (x (Fin.last N)), g z =
      ∑ i : Fin N, ∫ z in Ioo (x i.castSucc) (x i.succ), g z := by
  induction N with
  | zero => simp
  | succ n ih =>
    have hx' : StrictMono (fun i : Fin (n + 1) ↦ x i.castSucc) :=
      fun a b hab ↦ hx (Fin.castSucc_lt_castSucc_iff.mpr hab)
    have h0n : x 0 ≤ x (Fin.last n).castSucc := hx.monotone (Fin.zero_le _)
    have hnn : x (Fin.last n).castSucc < x (Fin.last (n + 1)) :=
      hx (Fin.castSucc_lt_last (Fin.last n))
    have hsub1 : Ioo (x 0) (x (Fin.last n).castSucc) ⊆ Ioo (x 0) (x (Fin.last (n + 1))) :=
      Ioo_subset_Ioo_right hnn.le
    have hsub2 : Ioo (x (Fin.last n).castSucc) (x (Fin.last (n + 1))) ⊆
        Ioo (x 0) (x (Fin.last (n + 1))) := Ioo_subset_Ioo_left h0n
    have hae : (Ioo (x 0) (x (Fin.last n).castSucc) ∪
        Ioo (x (Fin.last n).castSucc) (x (Fin.last (n + 1))) : Set ℝ) =ᵐ[volume]
        Ioo (x 0) (x (Fin.last (n + 1))) := by
      rw [MeasureTheory.ae_eq_set]
      refine ⟨by rw [sdiff_eq_empty.mpr (union_subset hsub1 hsub2), measure_empty],
        measure_mono_null (fun z ⟨hz, hnot⟩ ↦ ?_) (measure_singleton (x (Fin.last n).castSucc))⟩
      rw [mem_singleton_iff]; by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hnot (Or.inl ⟨hz.1, hlt⟩)
      · exact hnot (Or.inr ⟨hgt, hz.2⟩)
    have hdisj : Disjoint (Ioo (x 0) (x (Fin.last n).castSucc))
        (Ioo (x (Fin.last n).castSucc) (x (Fin.last (n + 1)))) :=
      Set.disjoint_left.mpr fun z h1 h2 ↦ h1.2.not_gt h2.1
    have hih := ih hx' (by simpa only [Fin.castSucc_zero] using hg.mono_set hsub1)
    simp only [Fin.castSucc_zero] at hih
    rw [← setIntegral_congr_set hae,
      setIntegral_union hdisj measurableSet_Ioo (hg.mono_set hsub1) (hg.mono_set hsub2),
      hih, Fin.sum_univ_castSucc]; rfl

private def levelMass {N : ℕ} (r : ℝ → ℝ) (x : Fin (N + 1) → ℝ) (f : ℝ → ℝ)
    (v₀ v₁ t : ℝ) : ℝ :=
  ∑ i : Fin N, segMass r (x i.castSucc) (x i.succ) (f (x i.castSucc)) (f (x i.succ)) v₀ v₁ t

private def crossingSet {N : ℕ} (x : Fin (N + 1) → ℝ) (f : ℝ → ℝ)
    (v₀ v₁ : ℝ) : Finset (Fin N) :=
  Finset.univ.filter fun i : Fin N ↦
    (f (x i.castSucc) ≤ v₀ ∧ v₁ ≤ f (x i.succ)) ∨
      (f (x i.succ) ≤ v₀ ∧ v₁ ≤ f (x i.castSucc))

private lemma weightSuperlevelMass_eq_levelMass {N : ℕ} {r f : ℝ → ℝ} {x : Fin (N + 1) → ℝ}
    {v₀ v₁ t : ℝ} (hx : StrictMono x) (hrc : Continuous r) (hf_cont : Continuous f)
    (hf_supp : ∀ z, z ≤ x 0 ∨ x (Fin.last N) ≤ z → f z = 0)
    (hf_affine : ∀ i : Fin N, ∀ z ∈ Icc (x i.castSucc) (x i.succ),
      f z = f (x i.castSucc) + segSlope x f i * (z - x i.castSucc))
    (hv0 : 0 ≤ v₀) (hv : v₀ < v₁)
    (hno : ∀ j : Fin (N + 1), f (x j) ∉ Ioo v₀ v₁) (ht : t ∈ Ico v₀ v₁) :
    weightSuperlevelMass r f t = levelMass r x f v₀ v₁ t := by
  have hsub : {z : ℝ | t < f z} ⊆ Ioo (x 0) (x (Fin.last N)) := fun z (hz : t < f z) ↦
    ⟨by by_contra h; linarith [hf_supp z (Or.inl (not_lt.mp h)), hv0.trans ht.1],
     by by_contra h; linarith [hf_supp z (Or.inr (not_lt.mp h)), hv0.trans ht.1]⟩
  have hind : {z : ℝ | t < f z}.indicator r =
      (Ioo (x 0) (x (Fin.last N))).indicator ({z : ℝ | t < f z}.indicator r) := by
    ext z; by_cases hz : z ∈ {z : ℝ | t < f z}
    · rw [indicator_of_mem (hsub hz)]
    · by_cases hI : z ∈ Ioo (x 0) (x (Fin.last N))
      · rw [indicator_of_mem hI]
      · rw [indicator_of_notMem hz, indicator_of_notMem hI]
  have hmeas : MeasurableSet {z : ℝ | t < f z} :=
    measurableSet_lt measurable_const hf_cont.measurable
  have hint : IntegrableOn ({z : ℝ | t < f z}.indicator r) (Ioo (x 0) (x (Fin.last N))) :=
    (hrc.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self).indicator hmeas
  rw [weightSuperlevelMass_apply, ← integral_indicator hmeas, hind,
    integral_indicator measurableSet_Ioo, setIntegral_grid_eq_sum_Ioo hx hint]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [setIntegral_indicator hmeas]
  exact setIntegral_Ioo_gt_affine (hx i.castSucc_lt_succ) hv (hno i.castSucc) (hno i.succ) ht
    (hf_affine i)

private lemma hasDerivAt_levelMass {N : ℕ} {r f : ℝ → ℝ} {x : Fin (N + 1) → ℝ}
    {v₀ v₁ t : ℝ} (hx : StrictMono x) (hrc : Continuous r) (hv : v₀ < v₁) :
    HasDerivAt (levelMass r x f v₀ v₁)
      (- ∑ i ∈ crossingSet x f v₀ v₁, r (segInv x f i t) / |segSlope x f i|) t := by
  classical
  have hsum : HasDerivAt (levelMass r x f v₀ v₁)
      (∑ i : Fin N,
        if (f (x i.castSucc) ≤ v₀ ∧ v₁ ≤ f (x i.succ)) ∨
            (f (x i.succ) ≤ v₀ ∧ v₁ ≤ f (x i.castSucc)) then
          -(r (segInv x f i t) / |segSlope x f i|) else 0) t := by
    unfold levelMass
    simpa using HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦
      hasDerivAt_segMass (hx i.castSucc_lt_succ) hrc hv
  refine hsum.congr_deriv ?_
  rw [crossingSet, Finset.sum_filter, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> ring

private lemma exists_rightmost_crossing {N : ℕ} {r f : ℝ → ℝ} {x : Fin (N + 1) → ℝ}
    {v₀ v₁ t : ℝ} (hx : StrictMono x) (hr_mono : Monotone r) (hrc : Continuous r)
    (hr_nonneg : ∀ z, 0 ≤ r z) (hr_int : ∀ z, IntegrableOn r (Iic z))
    (hf_cont : Continuous f)
    (hf_supp : ∀ z, z ≤ x 0 ∨ x (Fin.last N) ≤ z → f z = 0)
    (hf_affine : ∀ i : Fin N, ∀ z ∈ Icc (x i.castSucc) (x i.succ),
      f z = f (x i.castSucc) + segSlope x f i * (z - x i.castSucc))
    (hv0 : 0 ≤ v₀) (hv : v₀ < v₁)
    (hno : ∀ j : Fin (N + 1), f (x j) ∉ Ioo v₀ v₁)
    (ht : t ∈ Ioo v₀ v₁) (hm_pos : 0 < levelMass r x f v₀ v₁ t) :
    ∃ i₀ ∈ crossingSet x f v₀ v₁,
      levelMass r x f v₀ v₁ t ≤ weightCumul r (segInv x f i₀ t) ∧
        0 < r (segInv x f i₀ t) ∧
        0 < ∑ i ∈ crossingSet x f v₀ v₁, r (segInv x f i t) / |segSlope x f i| := by
  classical
  let P : Finset (Fin (N + 1)) := Finset.univ.filter fun j ↦ v₁ ≤ f (x j)
  have hP_ne : P.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hall : ∀ j : Fin (N + 1), f (x j) ≤ v₀ := fun j ↦ by
      have hnot : ¬ v₁ ≤ f (x j) := fun h ↦ by
        have hmem : j ∈ P := by simpa [P] using h
        rw [hemp] at hmem; exact Finset.notMem_empty j hmem
      by_contra hgt; exact hno j ⟨not_le.mp hgt, not_le.mp hnot⟩
    have hzero : levelMass r x f v₀ v₁ t = 0 := Finset.sum_eq_zero fun i _ ↦ by
      unfold segMass
      have h1 : ¬ v₁ ≤ min (f (x i.castSucc)) (f (x i.succ)) := by
        linarith [min_le_left (f (x i.castSucc)) (f (x i.succ)), hall i.castSucc]
      have h2 : ¬ (f (x i.castSucc) ≤ v₀ ∧ v₁ ≤ f (x i.succ)) := fun h ↦ by
        linarith [h.2, hall i.succ]
      have h3 : ¬ (f (x i.succ) ≤ v₀ ∧ v₁ ≤ f (x i.castSucc)) := fun h ↦ by
        linarith [h.2, hall i.castSucc]
      simp only [h1, h2, h3, ↓reduceIte]
    linarith
  set j₀ : Fin (N + 1) := P.max' hP_ne
  have hj₀_ge : v₁ ≤ f (x j₀) := (Finset.mem_filter.mp (Finset.max'_mem P hP_ne)).2
  have hj₀_lt : j₀ < Fin.last N := by
    by_contra hge
    have heq : j₀ = Fin.last N := le_antisymm (Fin.le_last j₀) (not_lt.mp hge)
    rw [heq, hf_supp (x (Fin.last N)) (Or.inr le_rfl)] at hj₀_ge; linarith
  let i₀ : Fin N := ⟨j₀.val, hj₀_lt⟩
  have hi₀_cast : i₀.castSucc = j₀ := Fin.ext rfl
  have hi₀_gt_all : ∀ j : Fin (N + 1), j₀ < j → f (x j) ≤ v₀ := fun j hj ↦ by
    have hnot : ¬ v₁ ≤ f (x j) := fun h ↦
      hj.not_ge (Finset.le_max' P j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩))
    by_contra hgt; exact hno j ⟨not_le.mp hgt, not_le.mp hnot⟩
  have hi₀_mem : i₀ ∈ crossingSet x f v₀ v₁ := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, Or.inr ⟨hi₀_gt_all i₀.succ (by simp [Fin.lt_def, i₀]), hi₀_cast ▸ hj₀_ge⟩⟩
  have hs₀ : segSlope x f i₀ < 0 := div_neg_of_neg_of_pos
    (by linarith [hi₀_gt_all i₀.succ (by simp [Fin.lt_def, i₀]), hi₀_cast ▸ hj₀_ge])
    (sub_pos.mpr (hx i₀.castSucc_lt_succ))
  have hsub_Iic : {z : ℝ | t < f z} ⊆ Iic (segInv x f i₀ t) := by
    intro z (htz : t < f z); by_contra hgt; have hz_gt : segInv x f i₀ t < z := not_le.mp hgt
    have hz_ltN : z < x (Fin.last N) := by
      by_contra hge; linarith [hf_supp z (Or.inr (not_lt.mp hge)), ht.1]
    have hx₀_gt : x i₀.castSucc < segInv x f i₀ t := by
      unfold segInv
      have hdiv : 0 < (t - f (x i₀.castSucc)) / segSlope x f i₀ :=
        div_pos_of_neg_of_neg (show t - f (x i₀.castSucc) < 0 by linarith [hi₀_cast ▸ hj₀_ge, ht.2])
          hs₀
      linarith
    rcases le_or_gt z (x i₀.succ) with hz_seg | hz_after
    · have hfz := hf_affine i₀ z ⟨(hx₀_gt.trans hz_gt).le, hz_seg⟩
      have h2 := (div_lt_iff_of_neg hs₀).mp (show (t - f (x i₀.castSucc)) / segSlope x f i₀ <
        z - x i₀.castSucc by unfold segInv at hz_gt; linarith)
      linarith
    · obtain ⟨m, hm1, hm2⟩ := exists_grid_interval
        ((hx.monotone (Fin.zero_le _)).trans hz_after.le) hz_ltN
      have hm_lt : i₀.succ < m.succ := hx.lt_iff_lt.mp (hz_after.trans_le hm2)
      have hm_cast_gt : j₀ < m.castSucc := by
        have := Fin.lt_def.mp hm_lt; simp only [Fin.val_succ, i₀] at this
        exact Fin.lt_def.mpr (by simp; omega)
      rw [hf_affine m z ⟨hm1, hm2⟩] at htz
      have hle := (affine_bounds (hx m.castSucc_lt_succ) ⟨hm1, hm2⟩).2.trans
        (max_le (hi₀_gt_all m.castSucc hm_cast_gt)
          (hi₀_gt_all m.succ (hm_cast_gt.trans m.castSucc_lt_succ)))
      linarith [ht.1]
  have hm_eq := weightSuperlevelMass_eq_levelMass hx hrc hf_cont hf_supp hf_affine hv0 hv hno
    ⟨ht.1.le, ht.2⟩
  have hle_R : levelMass r x f v₀ v₁ t ≤ weightCumul r (segInv x f i₀ t) := by
    rw [← hm_eq, weightSuperlevelMass_apply, weightCumul_apply]
    exact setIntegral_mono_set (hr_int _) (ae_of_all _ hr_nonneg) (Eventually.of_forall hsub_Iic)
  have hr_pos : 0 < r (segInv x f i₀ t) :=
    pos_of_weightCumul_pos hr_mono hr_nonneg (hm_pos.trans_le hle_R)
  refine ⟨i₀, hi₀_mem, hle_R, hr_pos, (div_pos hr_pos (abs_pos.mpr hs₀.ne)).trans_le ?_⟩
  exact Finset.single_le_sum (f := fun i : Fin N ↦ r (segInv x f i t) / |segSlope x f i|)
    (fun _ _ ↦ div_nonneg (hr_nonneg _) (abs_nonneg _)) hi₀_mem

private lemma strictAntiOn_mass_piecewiseAffine {N : ℕ} {r f : ℝ → ℝ} {x : Fin (N + 1) → ℝ}
    (hx : StrictMono x) (hr_mono : Monotone r) (hrc : Continuous r) (hr_nonneg : ∀ z, 0 ≤ r z)
    (hr_int : ∀ z, IntegrableOn r (Iic z)) (hf_cont : Continuous f)
    (hf_supp : ∀ z, z ≤ x 0 ∨ x (Fin.last N) ≤ z → f z = 0)
    (hf_affine : ∀ i : Fin N, ∀ z ∈ Icc (x i.castSucc) (x i.succ),
      f z = f (x i.castSucc) + segSlope x f i * (z - x i.castSucc))
    (hdom : ∀ t > 0, IntegrableOn r {z : ℝ | t < f z})
    {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (ht₁₂ : t₁ < t₂)
    (hm₁ : 0 < weightSuperlevelMass r f t₁) :
    weightSuperlevelMass r f t₂ < weightSuperlevelMass r f t₁ := by
  classical
  have hm₂_nn : 0 ≤ weightSuperlevelMass r f t₂ :=
    setIntegral_nonneg (measurableSet_lt measurable_const hf_cont.measurable) fun _ _ ↦ hr_nonneg _
  rcases eq_or_lt_of_le hm₂_nn with hm₂0 | hm₂_pos
  · linarith
  · let S : Finset ℝ := (Finset.univ.image fun j : Fin (N + 1) ↦ f (x j)).filter
      fun y ↦ t₁ < y ∧ y < t₂
    let b : ℝ := if h : S.Nonempty then S.min' h else t₂
    have ht₁b : t₁ < b := by
      dsimp only [b]; split_ifs with h
      · exact (Finset.mem_filter.mp (Finset.min'_mem S h)).2.1
      · exact ht₁₂
    have hbt₂ : b ≤ t₂ := by
      dsimp only [b]; split_ifs with h
      · exact (Finset.mem_filter.mp (Finset.min'_mem S h)).2.2.le
      · exact le_rfl
    have hno : ∀ j : Fin (N + 1), f (x j) ∉ Ioo t₁ b := fun j hj ↦ by
      have hmem : f (x j) ∈ S := Finset.mem_filter.mpr
        ⟨Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩, hj.1, hj.2.trans_le hbt₂⟩
      have hle : b ≤ f (x j) := by
        have hne : S.Nonempty := ⟨f (x j), hmem⟩
        dsimp only [b]; simp only [hne, ↓reduceDIte]; exact Finset.min'_le S _ hmem
      linarith [hj.2]
    have hanti := antitoneOn_weightSuperlevelMass hr_nonneg hdom
    let c : ℝ := (2 * t₁ + b) / 3
    let d : ℝ := (t₁ + 2 * b) / 3
    have hcd : c < d := by dsimp only [c, d]; linarith
    have hc_mem : c ∈ Ioo t₁ b := ⟨by dsimp only [c]; linarith, by dsimp only [c]; linarith⟩
    have hd_mem : d ∈ Ioo t₁ b := ⟨by dsimp only [d]; linarith, by dsimp only [d]; linarith⟩
    have hcont : ContinuousOn (levelMass r x f t₁ b) (Icc c d) := fun _ _ ↦
      (hasDerivAt_levelMass hx hrc ht₁b).continuousAt.continuousWithinAt
    have hlt : levelMass r x f t₁ b d < levelMass r x f t₁ b c :=
      strictAntiOn_of_deriv_neg (convex_Icc c d) hcont (fun t ht ↦ by
        rw [interior_Icc] at ht
        have ht_oo : t ∈ Ioo t₁ b := ⟨hc_mem.1.trans ht.1, ht.2.trans hd_mem.2⟩
        have hmt_pos : 0 < levelMass r x f t₁ b t := by
          rw [← weightSuperlevelMass_eq_levelMass hx hrc hf_cont hf_supp hf_affine ht₁.le ht₁b hno
            ⟨ht_oo.1.le, ht_oo.2⟩]
          exact hm₂_pos.trans_le (hanti (ht₁.trans ht_oo.1) (ht₁.trans ht₁₂)
            (ht_oo.2.le.trans hbt₂))
        obtain ⟨_, _, _, _, hsum_pos⟩ := exists_rightmost_crossing hx hr_mono hrc hr_nonneg hr_int
          hf_cont hf_supp hf_affine ht₁.le ht₁b hno ht_oo hmt_pos
        rw [(hasDerivAt_levelMass (r := r) (f := f) (x := x) (v₀ := t₁) (v₁ := b)
          hx hrc ht₁b).deriv]; linarith)
        (left_mem_Icc.mpr hcd.le) (right_mem_Icc.mpr hcd.le) hcd
    calc weightSuperlevelMass r f t₂
        ≤ weightSuperlevelMass r f d :=
          hanti (ht₁.trans hd_mem.1) (ht₁.trans ht₁₂) (hd_mem.2.le.trans hbt₂)
      _ = levelMass r x f t₁ b d :=
          weightSuperlevelMass_eq_levelMass hx hrc hf_cont hf_supp hf_affine ht₁.le ht₁b hno
            ⟨hd_mem.1.le, hd_mem.2⟩
      _ < levelMass r x f t₁ b c := hlt
      _ = weightSuperlevelMass r f c :=
          (weightSuperlevelMass_eq_levelMass hx hrc hf_cont hf_supp hf_affine ht₁.le ht₁b hno
            ⟨hc_mem.1.le, hc_mem.2⟩).symm
      _ ≤ weightSuperlevelMass r f t₁ := hanti ht₁ (ht₁.trans hc_mem.1) hc_mem.1.le

private lemma slab_psi_mem {N : ℕ} {r f : ℝ → ℝ} {x : Fin (N + 1) → ℝ}
    {v₀ v₁ : ℝ} (hx : StrictMono x) (hrc : Continuous r) (hr_nonneg : ∀ z, 0 ≤ r z)
    (hf_cont : Continuous f) (hf_supp : ∀ z, z ≤ x 0 ∨ x (Fin.last N) ≤ z → f z = 0)
    (hf_affine : ∀ i : Fin N, ∀ z ∈ Icc (x i.castSucc) (x i.succ),
      f z = f (x i.castSucc) + segSlope x f i * (z - x i.castSucc))
    (hf_bdd : BddAbove (range f)) (hdom : ∀ t > 0, IntegrableOn r {z : ℝ | t < f z})
    (hv0 : 0 ≤ v₀) (hv : v₀ < v₁) (hno : ∀ j : Fin (N + 1), f (x j) ∉ Ioo v₀ v₁)
    {z : ℝ} (hz : levelMass r x f v₀ v₁ v₁ < weightCumul r z ∧
      weightCumul r z < levelMass r x f v₀ v₁ v₀) :
    weightedDecreasingRearr r f z ∈ Ioo v₀ v₁ ∧
      levelMass r x f v₀ v₁ (weightedDecreasingRearr r f z) = weightCumul r z := by
  let ψ := weightedDecreasingRearr r f
  let M := levelMass r x f v₀ v₁
  have hM_cont : Continuous M := continuous_iff_continuousAt.mpr fun t ↦
    (hasDerivAt_levelMass hx hrc hv).continuousAt
  have hv₀_lt : v₀ < ψ z := by
    have hlim : Tendsto M (𝓝[>] v₀) (𝓝 (M v₀)) :=
      hM_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hev := hlim.eventually (Ioi_mem_nhds hz.2)
    have hmem1 : ∀ᶠ t in 𝓝[>] v₀, v₀ < t := self_mem_nhdsWithin
    have hmem2 : ∀ᶠ t in 𝓝[>] v₀, t < v₁ := nhdsWithin_le_nhds (Iio_mem_nhds hv)
    obtain ⟨t, htM, ht_gt, ht_lt⟩ := (hev.and (hmem1.and hmem2)).exists
    have hmt : weightCumul r z < weightSuperlevelMass r f t := by
      rwa [weightSuperlevelMass_eq_levelMass hx hrc hf_cont hf_supp hf_affine hv0 hv hno
        ⟨ht_gt.le, ht_lt⟩]
    exact ht_gt.trans ((lt_weightedDecreasingRearr_iff_of_pos hr_nonneg hrc.measurable
      hf_cont.measurable hf_bdd hdom (hv0.trans_lt ht_gt)).mpr hmt)
  have hv₁_gt : ψ z < v₁ := by
    have hlim : Tendsto M (𝓝[<] v₁) (𝓝 (M v₁)) :=
      hM_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hev := hlim.eventually (Iio_mem_nhds hz.1)
    have hmem1 : ∀ᶠ t in 𝓝[<] v₁, t < v₁ := self_mem_nhdsWithin
    have hmem2 : ∀ᶠ t in 𝓝[<] v₁, v₀ < t := nhdsWithin_le_nhds (Ioi_mem_nhds hv)
    obtain ⟨t, htM, ht_lt, ht_gt⟩ := (hev.and (hmem1.and hmem2)).exists
    have hnot : ¬ t < ψ z := by
      rw [lt_weightedDecreasingRearr_iff_of_pos hr_nonneg hrc.measurable hf_cont.measurable
        hf_bdd hdom (hv0.trans_lt ht_gt), weightSuperlevelMass_eq_levelMass hx hrc hf_cont
        hf_supp hf_affine hv0 hv hno ⟨ht_gt.le, ht_lt⟩]
      exact not_lt.mpr htM.le
    exact (not_lt.mp hnot).trans_lt ht_lt
  refine ⟨⟨hv₀_lt, hv₁_gt⟩, le_antisymm ?_ ?_⟩
  · have hlim : Tendsto M (𝓝[>] ψ z) (𝓝 (M (ψ z))) :=
      hM_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    refine le_of_tendsto hlim ?_
    filter_upwards [(self_mem_nhdsWithin : ∀ᶠ t in 𝓝[>] (ψ z), ψ z < t),
      nhdsWithin_le_nhds (Iio_mem_nhds hv₁_gt)] with t ht1 ht2
    have hnot : ¬ t < ψ z := not_lt.mpr ht1.le
    rw [lt_weightedDecreasingRearr_iff_of_pos hr_nonneg hrc.measurable hf_cont.measurable
      hf_bdd hdom ((hv0.trans_lt hv₀_lt).trans ht1), weightSuperlevelMass_eq_levelMass hx hrc
      hf_cont hf_supp hf_affine hv0 hv hno ⟨(hv₀_lt.trans ht1).le, ht2⟩] at hnot
    exact not_lt.mp hnot
  · have hlim : Tendsto M (𝓝[<] ψ z) (𝓝 (M (ψ z))) :=
      hM_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    refine ge_of_tendsto hlim ?_
    filter_upwards [(self_mem_nhdsWithin : ∀ᶠ t in 𝓝[<] (ψ z), t < ψ z),
      nhdsWithin_le_nhds (Ioi_mem_nhds hv₀_lt)] with t ht1 ht2
    have hlt := (lt_weightedDecreasingRearr_iff_of_pos hr_nonneg hrc.measurable
      hf_cont.measurable hf_bdd hdom (hv0.trans_lt ht2)).mp ht1
    rw [weightSuperlevelMass_eq_levelMass hx hrc hf_cont hf_supp hf_affine hv0 hv hno
      ⟨ht2.le, ht1.trans hv₁_gt⟩] at hlt
    exact hlt.le

private lemma polyaSzego_on_slab {N : ℕ} {r f : ℝ → ℝ} {r_pos : ℝ} {x : Fin (N + 1) → ℝ}
    {v₀ v₁ : ℝ} (hx : StrictMono x) (hr_mono : Monotone r) (hrc : Continuous r)
    (hr_nonneg : ∀ z, 0 ≤ r z) (hr_top : Tendsto r atTop (𝓝 r_pos)) (hr_pos_gt : 0 < r_pos)
    (hr_int : ∀ z, IntegrableOn r (Iic z)) (hf_cont : Continuous f)
    (hf_supp : ∀ z, z ≤ x 0 ∨ x (Fin.last N) ≤ z → f z = 0)
    (hf_affine : ∀ i : Fin N, ∀ z ∈ Icc (x i.castSucc) (x i.succ),
      f z = f (x i.castSucc) + segSlope x f i * (z - x i.castSucc))
    (hf_bdd : BddAbove (range f)) (hdom : ∀ t > 0, IntegrableOn r {z : ℝ | t < f z})
    (hψ_cont : Continuous (weightedDecreasingRearr r f))
    (hv0 : 0 ≤ v₀) (hv : v₀ < v₁) (hno : ∀ j : Fin (N + 1), f (x j) ∉ Ioo v₀ v₁)
    (hm_lt : levelMass r x f v₀ v₁ v₁ < levelMass r x f v₀ v₁ v₀) :
    let ψ := weightedDecreasingRearr r f
    let U := {z : ℝ | levelMass r x f v₀ v₁ v₁ < weightCumul r z ∧
      weightCumul r z < levelMass r x f v₀ v₁ v₀}
    (∀ z ∈ U, DifferentiableAt ℝ ψ z) ∧
      IntegrableOn (fun z ↦ deriv ψ z ^ 2 * r z) U ∧
      ∫ z in U, deriv ψ z ^ 2 * r z ≤
        ∑ i ∈ crossingSet x f v₀ v₁,
          ∫ t in v₀..v₁, |segSlope x f i| * r (segInv x f i t) := by
  classical
  intro ψ U
  let M := levelMass r x f v₀ v₁
  let S := crossingSet x f v₀ v₁
  let D : ℝ → ℝ := fun t ↦ ∑ i ∈ S, r (segInv x f i t) / |segSlope x f i|
  let G : ℝ → ℝ := fun t ↦ ∑ i ∈ S, |segSlope x f i| * r (segInv x f i t)
  have hM_deriv : ∀ t, HasDerivAt M (-D t) t := fun _ ↦ hasDerivAt_levelMass hx hrc hv
  have hM_cont : Continuous M := continuous_iff_continuousAt.mpr fun t ↦ (hM_deriv t).continuousAt
  have hR_cont : Continuous (weightCumul r) :=
    continuous_iff_continuousAt.mpr fun z ↦ (hasDerivAt_weightCumul hrc hr_int z).continuousAt
  have hU_open : IsOpen U := (isOpen_Ioi.preimage hR_cont).inter (isOpen_Iio.preimage hR_cont)
  have hM_nn : 0 ≤ M v₁ := by
    have hlim : Tendsto M (𝓝[<] v₁) (𝓝 (M v₁)) :=
      hM_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    refine ge_of_tendsto hlim ?_
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hv),
      (self_mem_nhdsWithin : ∀ᶠ t in 𝓝[<] v₁, t < v₁)] with t ht1 ht2
    dsimp only [M]
    rw [← weightSuperlevelMass_eq_levelMass hx hrc hf_cont hf_supp hf_affine hv0 hv hno
      ⟨ht1.le, ht2⟩]
    exact setIntegral_nonneg (measurableSet_lt measurable_const hf_cont.measurable)
      fun _ _ ↦ hr_nonneg _
  have hψ_mem : ∀ z ∈ U, ψ z ∈ Ioo v₀ v₁ ∧ M (ψ z) = weightCumul r z := fun z hz ↦
    slab_psi_mem hx hrc hr_nonneg hf_cont hf_supp hf_affine hf_bdd hdom hv0 hv hno hz
  have hψ_deriv : ∀ z ∈ U, HasDerivAt ψ (r z / (-D (ψ z))) z ∧ 0 < D (ψ z) ∧
      ∃ i₀ ∈ S, r z ≤ r (segInv x f i₀ (ψ z)) := fun z hz ↦ by
    obtain ⟨hmem, heq⟩ := hψ_mem z hz
    have hRz_pos : 0 < weightCumul r z := hM_nn.trans_lt hz.1
    have hrz_pos : 0 < r z := pos_of_weightCumul_pos hr_mono hr_nonneg hRz_pos
    have hm_pos : 0 < levelMass r x f v₀ v₁ (ψ z) := by
      change 0 < M (ψ z); rw [heq]; exact hRz_pos
    obtain ⟨i₀, hi₀, hle_R, _, hD_pos⟩ := exists_rightmost_crossing hx hr_mono hrc hr_nonneg hr_int
      hf_cont hf_supp hf_affine hv0 hv hno hmem hm_pos
    have hcomp : ∀ᶠ y in 𝓝 z, M (ψ y) = weightCumul r y := by
      filter_upwards [hU_open.mem_nhds hz] with y hy using (hψ_mem y hy).2
    refine ⟨hasDerivAt_of_comp_eq (hasDerivAt_weightCumul hrc hr_int z) hrz_pos.ne'
      (hM_deriv (ψ z)) (neg_ne_zero.mpr hD_pos.ne') hψ_cont.continuousAt hcomp, hD_pos,
      i₀, hi₀, le_of_weightCumul_le hr_mono hrc hr_nonneg hr_int (by rwa [← heq])⟩
  have hG_cont : Continuous G := continuous_finsetSum S fun i _ ↦ continuous_const.mul
    (hrc.comp (continuous_const.add ((continuous_id.sub continuous_const).div_const _)))
  have hD_cont : Continuous D := continuous_finsetSum S fun i _ ↦
    (hrc.comp (continuous_const.add ((continuous_id.sub continuous_const).div_const _))).div_const _
  have hpt_le : ∀ z ∈ U, deriv ψ z ^ 2 * r z ≤ G (ψ z) * (-deriv ψ z) := fun z hz ↦ by
    obtain ⟨hd, hD_pos, i₀, hi₀, hr_le⟩ := hψ_deriv z hz
    have hsum_ge : r z ≤ ∑ i ∈ S, r (segInv x f i (ψ z)) :=
      hr_le.trans (Finset.single_le_sum (f := fun i ↦ r (segInv x f i (ψ z)))
        (fun _ _ ↦ hr_nonneg _) hi₀)
    have hcs := finset_sq_sum_le_sum_mul_sum_div S (w := fun i ↦ r (segInv x f i (ψ z)))
      (a := fun i ↦ |segSlope x f i|) (fun _ _ ↦ hr_nonneg _) fun i hi ↦
        abs_pos.mpr (div_ne_zero (by rcases (Finset.mem_filter.mp hi).2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          linarith) (sub_pos.mpr (hx i.castSucc_lt_succ)).ne')
    have hnum_eq : (∑ i ∈ S, r (segInv x f i (ψ z)) * |segSlope x f i|) = G (ψ z) :=
      Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    have hsq : r z ^ 2 ≤ G (ψ z) * D (ψ z) := by
      have hnn : 0 ≤ ∑ i ∈ S, r (segInv x f i (ψ z)) := Finset.sum_nonneg fun _ _ ↦ hr_nonneg _
      exact (by nlinarith [hr_nonneg z] : r z ^ 2 ≤ (∑ i ∈ S, r (segInv x f i (ψ z))) ^ 2).trans
        (hnum_eq ▸ hcs)
    have hderiv_eq : deriv ψ z = -(r z / D (ψ z)) := by rw [hd.deriv, div_neg]
    have hneg_nn : 0 ≤ -deriv ψ z := by
      rw [hderiv_eq, neg_neg]; exact div_nonneg (hr_nonneg z) hD_pos.le
    calc deriv ψ z ^ 2 * r z = (r z ^ 2 / D (ψ z)) * (-deriv ψ z) := by
          rw [hderiv_eq]; field_simp [hD_pos.ne']
      _ ≤ G (ψ z) * (-deriv ψ z) :=
          mul_le_mul_of_nonneg_right ((div_le_iff₀ hD_pos).mpr hsq) hneg_nn
  have hU_int := integrableOn_and_integral_le_of_weightCumul_Ioo (C := ∫ t in v₀..v₁, G t)
    hr_mono hrc hr_nonneg hr_top hr_pos_gt hr_int hM_nn hm_lt
    (intervalIntegral.integral_nonneg hv.le fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ mul_nonneg (abs_nonneg _) (hr_nonneg _))
    (fun z ↦ mul_nonneg (sq_nonneg _) (hr_nonneg z))
    (((measurable_deriv ψ).pow_const 2).mul hrc.measurable) fun c d hcd hsub ↦ by
    have hcont_d : ContinuousOn (deriv ψ) (Icc c d) :=
      (hrc.continuousOn.div (hD_cont.comp hψ_cont).neg.continuousOn fun z hz ↦
        neg_ne_zero.mpr (hψ_deriv z (hsub hz)).2.1.ne').congr fun z hz ↦
          (hψ_deriv z (hsub hz)).1.deriv
    refine ⟨((hcont_d.pow 2).mul hrc.continuousOn).integrableOn_Icc, ?_⟩
    rw [setIntegral_congr_set Ioc_ae_eq_Icc.symm, ← intervalIntegral.integral_of_le hcd]
    have hsub_int := intervalIntegral.integral_comp_mul_deriv (f := ψ) (f' := deriv ψ) (g := G)
      (fun z hz ↦ (hψ_deriv z (hsub (by rwa [uIcc_of_le hcd] at hz))).1.deriv ▸
        (hψ_deriv z (hsub (by rwa [uIcc_of_le hcd] at hz))).1)
      (by rwa [uIcc_of_le hcd]) hG_cont
    have hmono : ∫ z in c..d, deriv ψ z ^ 2 * r z ≤ ∫ z in c..d, G (ψ z) * (-deriv ψ z) :=
      intervalIntegral.integral_mono_on hcd
        (((hcont_d.pow 2).mul hrc.continuousOn).intervalIntegrable_of_Icc hcd)
        (((hG_cont.comp hψ_cont).continuousOn.mul hcont_d.neg).intervalIntegrable_of_Icc hcd)
        fun z hz ↦ hpt_le z (hsub hz)
    have hneg_eq : ∫ z in c..d, G (ψ z) * (-deriv ψ z) = ∫ t in ψ d..ψ c, G t := by
      have h1 : (fun z ↦ G (ψ z) * (-deriv ψ z)) = fun z ↦ -((G ∘ ψ) z * deriv ψ z) := by
        ext z; simp [Function.comp_apply]
      rw [h1, intervalIntegral.integral_neg, hsub_int, intervalIntegral.integral_symm, neg_neg]
    have hψd := (hψ_mem d (hsub (right_mem_Icc.mpr hcd))).1
    have hψc := (hψ_mem c (hsub (left_mem_Icc.mpr hcd))).1
    have h1 : 0 ≤ ∫ t in v₀..ψ d, G t := intervalIntegral.integral_nonneg hψd.1.le fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ mul_nonneg (abs_nonneg _) (hr_nonneg _)
    have h2 : 0 ≤ ∫ t in ψ c..v₁, G t := intervalIntegral.integral_nonneg hψc.2.le fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ mul_nonneg (abs_nonneg _) (hr_nonneg _)
    have hle_G : ∫ t in ψ d..ψ c, G t ≤ ∫ t in v₀..v₁, G t := by
      have hadd1 := intervalIntegral.integral_add_adjacent_intervals
        (hG_cont.intervalIntegrable (μ := volume) v₀ (ψ d))
        (hG_cont.intervalIntegrable (μ := volume) (ψ d) (ψ c))
      have hadd2 := intervalIntegral.integral_add_adjacent_intervals
        (hG_cont.intervalIntegrable (μ := volume) v₀ (ψ c))
        (hG_cont.intervalIntegrable (μ := volume) (ψ c) v₁)
      linarith
    exact (hmono.trans_eq hneg_eq).trans hle_G
  have hsum_int : ∫ t in v₀..v₁, G t = ∑ i ∈ S,
      ∫ t in v₀..v₁, |segSlope x f i| * r (segInv x f i t) :=
    intervalIntegral.integral_finsetSum fun i _ ↦ (continuous_const.mul (hrc.comp
      (continuous_const.add ((continuous_id.sub continuous_const).div_const _)))).intervalIntegrable
      v₀ v₁
  exact ⟨fun z hz ↦ (hψ_deriv z hz).1.differentiableAt, hU_int.1, hsum_int ▸ hU_int.2⟩

private lemma sum_intervalIntegral_slab_eq {K : ℕ} {v : Fin (K + 1) → ℝ}
    {g : ℝ → ℝ} (hg : Continuous g) {k₁ k₂ : Fin (K + 1)} (h12 : k₁ ≤ k₂) :
    ∑ k ∈ Finset.univ.filter (fun k : Fin K ↦ k₁ ≤ k.castSucc ∧ k.succ ≤ k₂),
      ∫ t in v k.castSucc..v k.succ, g t = ∫ t in v k₁..v k₂, g t := by
  classical
  have haux : ∀ d : ℕ, ∀ a b : Fin (K + 1), a.val + d = b.val →
      ∑ k ∈ Finset.univ.filter (fun k : Fin K ↦ a ≤ k.castSucc ∧ k.succ ≤ b),
        ∫ t in v k.castSucc..v k.succ, g t = ∫ t in v a..v b, g t := by
    intro d; induction d with
    | zero =>
      intro a b hab; obtain rfl : a = b := Fin.ext (by omega)
      have hemp : Finset.univ.filter (fun k : Fin K ↦ a ≤ k.castSucc ∧ k.succ ≤ a) = ∅ := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false, not_and]
        intro h1 h2; exact (h1.trans_lt k.castSucc_lt_succ).not_ge h2
      rw [hemp, Finset.sum_empty, intervalIntegral.integral_same]
    | succ d ih =>
      intro a b hab
      let m : Fin (K + 1) := ⟨a.val + d, by omega⟩
      let km : Fin K := ⟨a.val + d, by omega⟩
      have hkm_cast : km.castSucc = m := Fin.ext rfl
      have hkm_succ : km.succ = b := Fin.ext (by simp [km]; omega)
      have hfilt : Finset.univ.filter (fun k : Fin K ↦ a ≤ k.castSucc ∧ k.succ ≤ b) =
          insert km (Finset.univ.filter (fun k : Fin K ↦ a ≤ k.castSucc ∧ k.succ ≤ m)) := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · rintro ⟨h1, h2⟩; by_cases hk : k = km
          · exact Or.inl hk
          · right; refine ⟨h1, Fin.le_def.mpr ?_⟩
            have h2' := Fin.le_def.mp h2; simp only [Fin.val_succ] at h2'; rw [← hab] at h2'
            have hne : k.val ≠ a.val + d := fun heq ↦ hk (Fin.ext heq)
            simp only [Fin.val_succ, m]; omega
        · rintro (rfl | ⟨h1, h2⟩)
          · exact ⟨Fin.le_def.mpr (by simp [km]), hkm_succ.le⟩
          · exact ⟨h1, h2.trans (Fin.le_def.mpr (by simp [m]; omega))⟩
      have hnotmem : km ∉ Finset.univ.filter (fun k : Fin K ↦ a ≤ k.castSucc ∧ k.succ ≤ m) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and]
        intro _; exact (hkm_cast ▸ km.castSucc_lt_succ).not_ge
      rw [hfilt, Finset.sum_insert hnotmem, ih a m rfl, hkm_cast, hkm_succ, add_comm,
        intervalIntegral.integral_add_adjacent_intervals
          (hg.intervalIntegrable (v a) (v m)) (hg.intervalIntegrable (v m) (v b))]
  exact haux (k₂.val - k₁.val) k₁ k₂ (by have := Fin.le_def.mp h12; omega)

private lemma piecewiseAffine_outside_hasDerivAt_zero {N K : ℕ} {r f : ℝ → ℝ}
    {x : Fin (N + 1) → ℝ} {v : Fin (K + 1) → ℝ} (hK_pos : 0 < K)
    (hx : StrictMono x) (hv_strict : StrictMono v) (hv0_eq : v 0 = 0)
    (hrc : Continuous r) (hr_nonneg : ∀ z, 0 ≤ r z) (hr_int : ∀ z, IntegrableOn r (Iic z))
    (hf_cont : Continuous f) (hf_supp : ∀ z, z ≤ x 0 ∨ x (Fin.last N) ≤ z → f z = 0)
    (hf_affine : ∀ i : Fin N, ∀ z ∈ Icc (x i.castSucc) (x i.succ),
      f z = f (x i.castSucc) + segSlope x f i * (z - x i.castSucc))
    (hf_bdd : BddAbove (range f)) (hdom : ∀ t > 0, IntegrableOn r {z : ℝ | t < f z})
    (hno_slab : ∀ k : Fin K, ∀ j : Fin (N + 1), f (x j) ∉ Ioo (v k.castSucc) (v k.succ))
    (hf_le_top : ∀ z, f z ≤ v (Fin.last K)) {z : ℝ}
    (hnotU : ∀ k : Fin K,
      ¬ (levelMass r x f (v k.castSucc) (v k.succ) (v k.succ) < weightCumul r z ∧
        weightCumul r z < levelMass r x f (v k.castSucc) (v k.succ) (v k.castSucc)))
    (hcase : (0 < weightCumul r z ∧ ∀ k : Fin K,
        weightCumul r z ≠ levelMass r x f (v k.castSucc) (v k.succ) (v k.castSucc) ∧
        weightCumul r z ≠ levelMass r x f (v k.castSucc) (v k.succ) (v k.succ)) ∨
      (∀ᶠ y in 𝓝 z, weightCumul r y = 0)) :
    HasDerivAt (weightedDecreasingRearr r f) 0 z := by
  classical
  let ψ := weightedDecreasingRearr r f
  have hv_nn : ∀ k, 0 ≤ v k := fun k ↦ hv0_eq ▸ hv_strict.monotone (Fin.zero_le k)
  have hR_cont : Continuous (weightCumul r) :=
    continuous_iff_continuousAt.mpr fun w ↦ (hasDerivAt_weightCumul hrc hr_int w).continuousAt
  rcases hcase with ⟨hRz_pos, hnot_mem⟩ | hR0_ev
  · let k0 : Fin K := ⟨0, hK_pos⟩
    have hm0_eq : levelMass r x f (v k0.castSucc) (v k0.succ) (v k0.castSucc) =
        weightSuperlevelMass r f 0 := by
      have hk0 : k0.castSucc = 0 := Fin.ext rfl
      have hno0 : ∀ j : Fin (N + 1), f (x j) ∉ Ioo 0 (v k0.succ) := fun j hj ↦
        hno_slab k0 j (by rwa [hk0, hv0_eq])
      rw [hk0, hv0_eq, ← weightSuperlevelMass_eq_levelMass hx hrc hf_cont hf_supp hf_affine
        le_rfl (hv0_eq ▸ hv_strict k0.castSucc_lt_succ) hno0
        ⟨le_rfl, hv0_eq ▸ hv_strict k0.castSucc_lt_succ⟩]
    by_cases htop : levelMass r x f (v k0.castSucc) (v k0.succ) (v k0.castSucc) < weightCumul r z
    · have hev : ∀ᶠ y in 𝓝 z, ψ y = 0 := by
        filter_upwards [hR_cont.continuousAt.eventually (Ioi_mem_nhds htop)] with y hy
        refine le_antisymm ?_ (weightedDecreasingRearr_nonneg r f y)
        by_contra hgt
        have hlt := (lt_weightedDecreasingRearr_iff_of_pos (x := y) hr_nonneg hrc.measurable
          hf_cont.measurable hf_bdd hdom (by linarith [not_le.mp hgt] : 0 < ψ y / 2)).mp
          (show ψ y / 2 < ψ y by linarith [not_le.mp hgt])
        have hsub0 : {w : ℝ | 0 < f w} ⊆ Icc (x 0) (x (Fin.last N)) := fun w (hw : 0 < f w) ↦
          ⟨by by_contra h; linarith [hf_supp w (Or.inl (not_le.mp h).le)],
           by by_contra h; linarith [hf_supp w (Or.inr (not_le.mp h).le)]⟩
        have hle_m0 : weightSuperlevelMass r f (ψ y / 2) ≤ weightSuperlevelMass r f 0 :=
          setIntegral_mono_set (hrc.continuousOn.integrableOn_Icc.mono_set hsub0)
            (ae_of_all _ hr_nonneg) (Eventually.of_forall fun w (hw : ψ y / 2 < f w) ↦
              lt_trans (by linarith [not_le.mp hgt]) hw)
        linarith
      exact (hasDerivAt_const z (0 : ℝ)).congr_of_eventuallyEq hev
    · let S_gt : Finset (Fin K) := Finset.univ.filter fun k ↦
        weightCumul r z < levelMass r x f (v k.castSucc) (v k.succ) (v k.castSucc)
      have hS_ne : S_gt.Nonempty := ⟨k0, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        lt_of_le_of_ne (not_lt.mp htop) (hnot_mem k0).1⟩⟩
      set k := S_gt.max' hS_ne
      have hk_lt := (Finset.mem_filter.mp (Finset.max'_mem S_gt hS_ne)).2
      have hk_low : weightCumul r z < levelMass r x f (v k.castSucc) (v k.succ) (v k.succ) :=
        lt_of_le_of_ne (not_lt.mp fun h ↦ hnotU k ⟨h, hk_lt⟩) (hnot_mem k).2
      have hhi_le : weightSuperlevelMass r f (v k.succ) < weightCumul r z := by
        by_cases hlast : k.val + 1 < K
        · let k' : Fin K := ⟨k.val + 1, hlast⟩
          have hk'_eq : k'.castSucc = k.succ := Fin.ext rfl
          have hnot_in : k' ∉ S_gt := fun hm ↦
            absurd (Fin.le_def.mp (show k' ≤ k from Finset.le_max' S_gt k' hm)) (by simp [k'])
          rw [Finset.mem_filter] at hnot_in
          have hlt' := lt_of_le_of_ne (not_lt.mp fun h ↦ hnot_in ⟨Finset.mem_univ _, h⟩)
            (hnot_mem k').1.symm
          rwa [← weightSuperlevelMass_eq_levelMass hx hrc hf_cont hf_supp hf_affine
            (hv_nn k'.castSucc) (hv_strict k'.castSucc_lt_succ) (hno_slab k')
            ⟨le_rfl, hv_strict k'.castSucc_lt_succ⟩, hk'_eq] at hlt'
        · have hk_last : k.succ = Fin.last K := Fin.ext (by simp; omega)
          rw [hk_last, weightSuperlevelMass_apply, show {w : ℝ | v (Fin.last K) < f w} = ∅ from by
            ext w; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
            exact hf_le_top w, setIntegral_empty]
          exact hRz_pos
      have hev : ∀ᶠ y in 𝓝 z, ψ y = v k.succ := by
        have hopen : IsOpen {y : ℝ | weightSuperlevelMass r f (v k.succ) < weightCumul r y ∧
            weightCumul r y < levelMass r x f (v k.castSucc) (v k.succ) (v k.succ)} :=
          (isOpen_Ioi.preimage hR_cont).inter (isOpen_Iio.preimage hR_cont)
        filter_upwards [hopen.mem_nhds ⟨hhi_le, hk_low⟩] with y hy
        refine le_antisymm ?_ (le_of_forall_lt_imp_le_of_dense fun t ht ↦ ?_)
        · by_contra hgt
          have hlt := (lt_weightedDecreasingRearr_iff_of_pos hr_nonneg hrc.measurable
            hf_cont.measurable hf_bdd hdom ((hv_nn k.castSucc).trans_lt
              (hv_strict k.castSucc_lt_succ))).mp (not_le.mp hgt)
          linarith [hy.1]
        · have hM_anti : Antitone (levelMass r x f (v k.castSucc) (v k.succ)) :=
            antitone_of_deriv_nonpos (fun _ ↦
              (hasDerivAt_levelMass hx hrc (hv_strict k.castSucc_lt_succ)).differentiableAt)
              fun _ ↦ by
                rw [(hasDerivAt_levelMass hx hrc (hv_strict k.castSucc_lt_succ)).deriv]
                exact neg_nonpos.mpr (Finset.sum_nonneg fun _ _ ↦
                  div_nonneg (hr_nonneg _) (abs_nonneg _))
          let s : ℝ := max t ((v k.castSucc + v k.succ) / 2)
          have hs_gt : v k.castSucc < s := lt_of_lt_of_le (by
            linarith [hv_strict k.castSucc_lt_succ]) (le_max_right _ _)
          have hs_lt : s < v k.succ := max_lt ht (by linarith [hv_strict k.castSucc_lt_succ])
          have hmt : weightCumul r y < weightSuperlevelMass r f s := by
            rw [weightSuperlevelMass_eq_levelMass hx hrc hf_cont hf_supp hf_affine
              (hv_nn k.castSucc) (hv_strict k.castSucc_lt_succ) (hno_slab k) ⟨hs_gt.le, hs_lt⟩]
            exact hy.2.trans_le (hM_anti hs_lt.le)
          exact (le_max_left t _).trans ((lt_weightedDecreasingRearr_iff_of_pos hr_nonneg
            hrc.measurable hf_cont.measurable hf_bdd hdom ((hv_nn k.castSucc).trans_lt hs_gt)).mpr
            hmt).le
      exact (hasDerivAt_const z (v k.succ)).congr_of_eventuallyEq hev
  · refine (hasDerivAt_const z (ψ z)).congr_of_eventuallyEq ?_
    filter_upwards [hR0_ev] with y hy
    simp only [ψ, weightedDecreasingRearr_apply, hy, hR0_ev.self_of_nhds]

/-- For a compactly supported continuous piecewise-affine function $f$ on a finite grid
$x_0 < \dots < x_N$, its derivative equals the segment slope on each open subinterval
$(x_i, x_{i+1})$, $z \mapsto f'(z)^2 r(z)$ is integrable on $\mathbb{R}$, and its weighted
Dirichlet integral equals the sum of the segment integrals. -/
theorem piecewiseAffine_dirichlet_eq_sum {N : ℕ} {r f : ℝ → ℝ} {x : Fin (N + 1) → ℝ}
    (hx : StrictMono x) (hrc : Continuous r) (hr_nonneg : ∀ z, 0 ≤ r z)
    (hf_supp : ∀ z, z ≤ x 0 ∨ x (Fin.last N) ≤ z → f z = 0)
    (hf_affine : ∀ i : Fin N, ∀ z ∈ Icc (x i.castSucc) (x i.succ),
      f z = f (x i.castSucc) +
        ((f (x i.succ) - f (x i.castSucc)) / (x i.succ - x i.castSucc)) * (z - x i.castSucc)) :
    (∀ i : Fin N, ∀ z ∈ Ioo (x i.castSucc) (x i.succ),
      deriv f z = (f (x i.succ) - f (x i.castSucc)) / (x i.succ - x i.castSucc)) ∧
      Integrable (fun z ↦ deriv f z ^ 2 * r z) ∧
      ∫ z, deriv f z ^ 2 * r z =
        ∑ i : Fin N, ∫ z in x i.castSucc..x i.succ,
          ((f (x i.succ) - f (x i.castSucc)) / (x i.succ - x i.castSucc)) ^ 2 * r z := by
  classical
  have hderiv_seg : ∀ i : Fin N, ∀ z ∈ Ioo (x i.castSucc) (x i.succ),
      deriv f z = segSlope x f i := fun i z hz ↦ by
    have hev : ∀ᶠ y in 𝓝 z, f y = f (x i.castSucc) + segSlope x f i * (y - x i.castSucc) := by
      filter_upwards [Ioo_mem_nhds hz.1 hz.2] with y hy using hf_affine i y ⟨hy.1.le, hy.2.le⟩
    have hd : HasDerivAt (fun y ↦ f (x i.castSucc) + segSlope x f i * (y - x i.castSucc))
        (segSlope x f i) z :=
      ((((hasDerivAt_id z).sub_const _).const_mul (segSlope x f i)).const_add _).congr_deriv
        (by ring)
    exact (hd.congr_of_eventuallyEq hev).deriv
  have hae_f : (fun z ↦ deriv f z ^ 2 * r z) =ᵐ[volume]
      (Ioo (x 0) (x (Fin.last N))).indicator (fun z ↦ deriv f z ^ 2 * r z) := by
    filter_upwards
      [compl_mem_ae_iff.mpr ((Set.toFinite ({x 0, x (Fin.last N)} : Set ℝ)).measure_zero volume)]
      with z hz
    by_cases hI : z ∈ Ioo (x 0) (x (Fin.last N))
    · rw [indicator_of_mem hI]
    · rw [indicator_of_notMem hI]
      have h0_ev : ∀ᶠ y in 𝓝 z, f y = 0 := by
        rw [mem_Ioo, not_and_or] at hI; rcases hI with hle | hge
        · filter_upwards [Iio_mem_nhds (lt_of_le_of_ne (not_lt.mp hle) fun h ↦ hz (Or.inl h))]
            with y hy using hf_supp y (Or.inl hy.le)
        · filter_upwards [Ioi_mem_nhds (lt_of_le_of_ne (not_lt.mp hge) fun h ↦ hz (Or.inr h.symm))]
            with y hy using hf_supp y (Or.inr hy.le)
      rw [((hasDerivAt_const z (0 : ℝ)).congr_of_eventuallyEq h0_ev).deriv]; ring
  have hint_f' : IntegrableOn (fun z ↦ deriv f z ^ 2 * r z) (Ioo (x 0) (x (Fin.last N))) := by
    refine ((hrc.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self).const_mul
      (∑ i : Fin N, segSlope x f i ^ 2)).mono'
      (((measurable_deriv f).pow_const 2).mul hrc.measurable).aestronglyMeasurable ?_
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [compl_mem_ae_iff.mpr ((Set.finite_range x).measure_zero volume)] with z hzx hzI
    obtain ⟨i, h1, h2⟩ := exists_grid_interval hzI.1.le hzI.2
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hr_nonneg z)),
      hderiv_seg i z ⟨lt_of_le_of_ne h1 fun h ↦ hzx ⟨i.castSucc, h⟩,
        lt_of_le_of_ne h2 fun h ↦ hzx ⟨i.succ, h.symm⟩⟩]
    exact mul_le_mul_of_nonneg_right (Finset.single_le_sum (f := fun i : Fin N ↦ segSlope x f i ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)) (hr_nonneg z)
  refine ⟨hderiv_seg, ((integrable_indicator_iff measurableSet_Ioo).mpr hint_f').congr hae_f.symm,
    ?_⟩
  rw [integral_congr_ae hae_f, integral_indicator measurableSet_Ioo,
    setIntegral_grid_eq_sum_Ioo hx hint_f']
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [intervalIntegral.integral_of_le (hx i.castSucc_lt_succ).le,
    ← setIntegral_congr_set Ioo_ae_eq_Ioc]
  exact setIntegral_congr_fun measurableSet_Ioo fun z hz ↦ by rw [hderiv_seg i z hz]

private lemma piecewiseAffine_dirichlet_eq_slab_sum {N K : ℕ} {r f : ℝ → ℝ}
    {x : Fin (N + 1) → ℝ} {v : Fin (K + 1) → ℝ} (hx : StrictMono x) (hv_strict : StrictMono v)
    (hrc : Continuous r) (hr_nonneg : ∀ z, 0 ≤ r z)
    (hf_supp : ∀ z, z ≤ x 0 ∨ x (Fin.last N) ≤ z → f z = 0)
    (hf_affine : ∀ i : Fin N, ∀ z ∈ Icc (x i.castSucc) (x i.succ),
      f z = f (x i.castSucc) + segSlope x f i * (z - x i.castSucc))
    (hvert_mem : ∀ j : Fin (N + 1), f (x j) ∈ range v) :
    (∑ k : Fin K, ∑ i ∈ crossingSet x f (v k.castSucc) (v k.succ),
      ∫ t in v k.castSucc..v k.succ, |segSlope x f i| * r (segInv x f i t)) =
    ∫ z, deriv f z ^ 2 * r z := by
  classical
  have hswap :
      (∑ k : Fin K, ∑ i ∈ crossingSet x f (v k.castSucc) (v k.succ),
        ∫ t in v k.castSucc..v k.succ, |segSlope x f i| * r (segInv x f i t)) =
      ∑ i : Fin N, ∑ k ∈ Finset.univ.filter (fun k : Fin K ↦
          i ∈ crossingSet x f (v k.castSucc) (v k.succ)),
        ∫ t in v k.castSucc..v k.succ, |segSlope x f i| * r (segInv x f i t) := by
    calc (∑ k : Fin K, ∑ i ∈ crossingSet x f (v k.castSucc) (v k.succ),
            ∫ t in v k.castSucc..v k.succ, |segSlope x f i| * r (segInv x f i t))
        = ∑ k : Fin K, ∑ i : Fin N, if i ∈ crossingSet x f (v k.castSucc) (v k.succ) then
            ∫ t in v k.castSucc..v k.succ, |segSlope x f i| * r (segInv x f i t) else 0 :=
          Finset.sum_congr rfl fun k _ ↦ by rw [Finset.sum_ite_mem, Finset.univ_inter]
      _ = ∑ i : Fin N, ∑ k : Fin K, if i ∈ crossingSet x f (v k.castSucc) (v k.succ) then
            ∫ t in v k.castSucc..v k.succ, |segSlope x f i| * r (segInv x f i t) else 0 :=
          Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun i _ ↦ (Finset.sum_filter _ _).symm
  rw [hswap]
  have hseg_sum : ∀ i : Fin N,
      (∑ k ∈ Finset.univ.filter (fun k : Fin K ↦ i ∈ crossingSet x f (v k.castSucc) (v k.succ)),
        ∫ t in v k.castSucc..v k.succ, |segSlope x f i| * r (segInv x f i t)) =
      ∫ z in x i.castSucc..x i.succ, segSlope x f i ^ 2 * r z := fun i ↦ by
    obtain ⟨a, ha⟩ := hvert_mem i.castSucc
    obtain ⟨b, hb⟩ := hvert_mem i.succ
    have hfilt :
        Finset.univ.filter (fun k : Fin K ↦ i ∈ crossingSet x f (v k.castSucc) (v k.succ)) =
          Finset.univ.filter (fun k : Fin K ↦ min a b ≤ k.castSucc ∧ k.succ ≤ max a b) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, crossingSet, ← ha, ← hb]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨(min_le_left a b).trans (hv_strict.le_iff_le.mp h1),
            (hv_strict.le_iff_le.mp h2).trans (le_max_right a b)⟩
        · exact ⟨(min_le_right a b).trans (hv_strict.le_iff_le.mp h1),
            (hv_strict.le_iff_le.mp h2).trans (le_max_left a b)⟩
      · rintro ⟨h1, h2⟩; rcases le_total a b with hab | hba
        · left; rw [min_eq_left hab] at h1; rw [max_eq_right hab] at h2
          exact ⟨hv_strict.monotone h1, hv_strict.monotone h2⟩
        · right; rw [min_eq_right hba] at h1; rw [max_eq_left hba] at h2
          exact ⟨hv_strict.monotone h1, hv_strict.monotone h2⟩
    have hg_cont : Continuous (fun t ↦ |segSlope x f i| * r (segInv x f i t)) :=
      continuous_const.mul (hrc.comp (continuous_const.add
        ((continuous_id.sub continuous_const).div_const _)))
    rw [hfilt, sum_intervalIntegral_slab_eq (g := fun t ↦ |segSlope x f i| * r (segInv x f i t))
      hg_cont min_le_max, hv_strict.monotone.map_min, hv_strict.monotone.map_max, ha, hb,
      ← interval_affine_dirichlet_eq_level (hx i.castSucc_lt_succ) hrc]
  rw [Finset.sum_congr rfl fun i _ ↦ hseg_sum i,
    (piecewiseAffine_dirichlet_eq_sum hx hrc hr_nonneg hf_supp hf_affine).2.2]

private lemma slab_set_pairwise_disjoint {N K : ℕ} {r f : ℝ → ℝ}
    {x : Fin (N + 1) → ℝ} {v : Fin (K + 1) → ℝ} (hx : StrictMono x) (hv_strict : StrictMono v)
    (hv_nn : ∀ k, 0 ≤ v k) (hrc : Continuous r) (hr_nonneg : ∀ z, 0 ≤ r z)
    (hf_cont : Continuous f) (hf_supp : ∀ z, z ≤ x 0 ∨ x (Fin.last N) ≤ z → f z = 0)
    (hf_affine : ∀ i : Fin N, ∀ z ∈ Icc (x i.castSucc) (x i.succ),
      f z = f (x i.castSucc) + segSlope x f i * (z - x i.castSucc))
    (hno_slab : ∀ k : Fin K, ∀ j : Fin (N + 1), f (x j) ∉ Ioo (v k.castSucc) (v k.succ))
    (hdom : ∀ t > 0, IntegrableOn r {z : ℝ | t < f z}) :
    Pairwise fun k₁ k₂ : Fin K ↦ Disjoint
      {z : ℝ | levelMass r x f (v k₁.castSucc) (v k₁.succ) (v k₁.succ) < weightCumul r z ∧
        weightCumul r z < levelMass r x f (v k₁.castSucc) (v k₁.succ) (v k₁.castSucc)}
      {z : ℝ | levelMass r x f (v k₂.castSucc) (v k₂.succ) (v k₂.succ) < weightCumul r z ∧
        weightCumul r z < levelMass r x f (v k₂.castSucc) (v k₂.succ) (v k₂.castSucc)} := by
  have hdisj_lt : ∀ {k₁ k₂ : Fin K}, k₁ < k₂ → Disjoint
      {z : ℝ | levelMass r x f (v k₁.castSucc) (v k₁.succ) (v k₁.succ) < weightCumul r z ∧
        weightCumul r z < levelMass r x f (v k₁.castSucc) (v k₁.succ) (v k₁.castSucc)}
      {z : ℝ | levelMass r x f (v k₂.castSucc) (v k₂.succ) (v k₂.succ) < weightCumul r z ∧
        weightCumul r z < levelMass r x f (v k₂.castSucc) (v k₂.succ) (v k₂.castSucc)} := by
    intro k₁ k₂ hlt
    have hM_le : levelMass r x f (v k₂.castSucc) (v k₂.succ) (v k₂.castSucc) ≤
        levelMass r x f (v k₁.castSucc) (v k₁.succ) (v k₁.succ) := by
      have hM₁_cont : Continuous (levelMass r x f (v k₁.castSucc) (v k₁.succ)) :=
        continuous_iff_continuousAt.mpr fun _ ↦
          (hasDerivAt_levelMass hx hrc (hv_strict k₁.castSucc_lt_succ)).continuousAt
      have hlim : Tendsto (levelMass r x f (v k₁.castSucc) (v k₁.succ))
          (𝓝[<] v k₁.succ) (𝓝 (levelMass r x f (v k₁.castSucc) (v k₁.succ) (v k₁.succ))) :=
        hM₁_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      refine ge_of_tendsto hlim ?_
      filter_upwards [(self_mem_nhdsWithin : ∀ᶠ t in 𝓝[<] (v k₁.succ), t < v k₁.succ),
        nhdsWithin_le_nhds (Ioi_mem_nhds (hv_strict k₁.castSucc_lt_succ))] with t ht1 ht2
      rw [← weightSuperlevelMass_eq_levelMass hx hrc hf_cont hf_supp hf_affine (hv_nn k₁.castSucc)
        (hv_strict k₁.castSucc_lt_succ) (hno_slab k₁) ⟨ht2.le, ht1⟩,
        ← weightSuperlevelMass_eq_levelMass hx hrc hf_cont hf_supp hf_affine (hv_nn k₂.castSucc)
          (hv_strict k₂.castSucc_lt_succ) (hno_slab k₂) ⟨le_rfl, hv_strict k₂.castSucc_lt_succ⟩]
      have ht_pos : 0 < t := (hv_nn k₁.castSucc).trans_lt ht2
      have hle := ht1.le.trans (hv_strict.monotone (Fin.succ_le_castSucc_iff.mpr hlt))
      exact antitoneOn_weightSuperlevelMass hr_nonneg hdom ht_pos (ht_pos.trans_le hle) hle
    exact Set.disjoint_left.mpr fun z h1 h2 ↦ by linarith [h1.1, h2.2]
  intro k₁ k₂ hne
  rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
  · exact hdisj_lt hlt
  · exact absurd rfl hne
  · exact (hdisj_lt hgt).symm

private lemma piecewiseAffine_rearr_integrable {N K : ℕ} {r f : ℝ → ℝ} {r_pos : ℝ}
    {x : Fin (N + 1) → ℝ} {v : Fin (K + 1) → ℝ} (hK_pos : 0 < K)
    (hx : StrictMono x) (hv_strict : StrictMono v) (hv0_eq : v 0 = 0)
    (hr_mono : Monotone r) (hrc : Continuous r) (hr_nonneg : ∀ z, 0 ≤ r z)
    (hr_top : Tendsto r atTop (𝓝 r_pos)) (hr_pos_gt : 0 < r_pos)
    (hr_int : ∀ z, IntegrableOn r (Iic z)) (hf_cont : Continuous f)
    (hf_supp : ∀ z, z ≤ x 0 ∨ x (Fin.last N) ≤ z → f z = 0)
    (hf_affine : ∀ i : Fin N, ∀ z ∈ Icc (x i.castSucc) (x i.succ),
      f z = f (x i.castSucc) + segSlope x f i * (z - x i.castSucc))
    (hf_le_top : ∀ z, f z ≤ v (Fin.last K))
    (hdom : ∀ t > 0, IntegrableOn r {z : ℝ | t < f z})
    (hm0_pos : 0 < weightSuperlevelMass r f 0) :
    BddAbove (range f) ∧ Continuous (weightedDecreasingRearr r f) ∧
      Integrable (fun z ↦ f z * r z) ∧ Integrable (fun z ↦ f z ^ 2 * r z) ∧
      Integrable (fun z ↦ weightedDecreasingRearr r f z * r z) ∧
      Integrable (fun z ↦ weightedDecreasingRearr r f z ^ 2 * r z) := by
  have hf_bdd : BddAbove (range f) := ⟨v (Fin.last K), by rintro _ ⟨z, rfl⟩; exact hf_le_top z⟩
  have hsub0 : {z : ℝ | 0 < f z} ⊆ Icc (x 0) (x (Fin.last N)) := fun z (hz : 0 < f z) ↦
    ⟨by by_contra h; linarith [hf_supp z (Or.inl (not_le.mp h).le)],
     by by_contra h; linarith [hf_supp z (Or.inr (not_le.mp h).le)]⟩
  have hf_r_int : Integrable (fun z ↦ f z * r z) :=
    ((hf_cont.mul hrc).continuousOn.integrableOn_Icc :
      IntegrableOn (fun z ↦ f z * r z) (Icc (x 0) (x (Fin.last N)))).integrable_of_ae_notMem_eq_zero
      (Eventually.of_forall fun z hz ↦ by
        rw [mem_Icc, not_and_or] at hz; change f z * r z = 0
        rw [hf_supp z (by rcases hz with h | h <;> [left; right] <;> linarith), zero_mul])
  have hf2_r_int : Integrable (fun z ↦ f z ^ 2 * r z) :=
    (((hf_cont.pow 2).mul hrc).continuousOn.integrableOn_Icc :
      IntegrableOn (fun z ↦ f z ^ 2 * r z)
        (Icc (x 0) (x (Fin.last N)))).integrable_of_ae_notMem_eq_zero
      (Eventually.of_forall fun z hz ↦ by
        rw [mem_Icc, not_and_or] at hz; change f z ^ 2 * r z = 0
        rw [hf_supp z (by rcases hz with h | h <;> [left; right] <;> linarith),
          zero_pow two_ne_zero, zero_mul])
  let ψ := weightedDecreasingRearr r f
  have hψ_cont : Continuous ψ := continuous_weightedDecreasingRearr_of_strictAntiOn hr_nonneg hrc
    hr_int hf_cont.measurable hf_bdd hdom fun _ _ ht₁ ht₁₂ hm₁ ↦
      strictAntiOn_mass_piecewiseAffine hx hr_mono hrc hr_nonneg hr_int hf_cont hf_supp hf_affine
        hdom ht₁ ht₁₂ hm₁
  have hψ_le_top : ∀ z, ψ z ≤ v (Fin.last K) := fun z ↦ by
    by_contra hgt
    have hpos : 0 < v (Fin.last K) := hv0_eq ▸ hv_strict (Fin.pos_iff_ne_zero.mpr fun h ↦ by
      have := congrArg Fin.val h; simp at this; omega)
    have hlt := (lt_weightedDecreasingRearr_iff_of_pos hr_nonneg hrc.measurable hf_cont.measurable
      hf_bdd hdom hpos).mp (not_le.mp hgt)
    rw [weightSuperlevelMass_apply, show {y : ℝ | v (Fin.last K) < f y} = ∅ from by
      ext y; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]; exact hf_le_top y,
      setIntegral_empty] at hlt
    linarith [weightCumul_nonneg hr_nonneg z]
  obtain ⟨b₀, hb₀⟩ := exists_weightCumul_eq hrc hr_nonneg hr_top hr_pos_gt hr_int hm0_pos
  have hψ_zero : ∀ z, b₀ ≤ z → ψ z = 0 := fun z hz ↦ le_antisymm (by
    by_contra hgt
    have hlt := (lt_weightedDecreasingRearr_iff_of_pos (x := z) hr_nonneg hrc.measurable
      hf_cont.measurable hf_bdd hdom (by linarith [not_le.mp hgt] : 0 < ψ z / 2)).mp
      (show ψ z / 2 < ψ z by linarith [not_le.mp hgt])
    have hle_m0 : weightSuperlevelMass r f (ψ z / 2) ≤ weightSuperlevelMass r f 0 :=
      setIntegral_mono_set (hrc.continuousOn.integrableOn_Icc.mono_set hsub0)
        (ae_of_all _ hr_nonneg) (Eventually.of_forall fun y (hy : ψ z / 2 < f y) ↦
          lt_trans (by linarith [not_le.mp hgt]) hy)
    linarith [hb₀, monotone_weightCumul hr_nonneg hr_int hz]) (weightedDecreasingRearr_nonneg r f z)
  have hψ_r_int_Iic : IntegrableOn (fun z ↦ ψ z * r z) (Iic b₀) :=
    ((hr_int b₀).const_mul (v (Fin.last K))).mono'
      (hψ_cont.mul hrc).measurable.aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Iic).mpr (Eventually.of_forall fun z _ ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (weightedDecreasingRearr_nonneg r f z) (hr_nonneg z))]
        exact mul_le_mul_of_nonneg_right (hψ_le_top z) (hr_nonneg z)))
  have hψ_r_int : Integrable (fun z ↦ ψ z * r z) :=
    hψ_r_int_Iic.integrable_of_ae_notMem_eq_zero
      (Eventually.of_forall fun z hz ↦ by simp [hψ_zero z (le_of_lt (not_le.mp hz))])
  have hψ2_r_int_Iic : IntegrableOn (fun z ↦ ψ z ^ 2 * r z) (Iic b₀) :=
    ((hr_int b₀).const_mul (v (Fin.last K) ^ 2)).mono'
      ((hψ_cont.pow 2).mul hrc).measurable.aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Iic).mpr (Eventually.of_forall fun z _ ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hr_nonneg z))]
        exact mul_le_mul_of_nonneg_right
          (by nlinarith [weightedDecreasingRearr_nonneg r f z, hψ_le_top z]) (hr_nonneg z)))
  have hψ2_r_int : Integrable (fun z ↦ ψ z ^ 2 * r z) :=
    hψ2_r_int_Iic.integrable_of_ae_notMem_eq_zero
      (Eventually.of_forall fun z hz ↦ by simp [hψ_zero z (le_of_lt (not_le.mp hz))])
  exact ⟨hf_bdd, hψ_cont, hf_r_int, hf2_r_int, hψ_r_int, hψ2_r_int⟩

private lemma piecewiseAffine_rearr_nash_pos {N K : ℕ} {r f : ℝ → ℝ} {r_pos C₁ θ : ℝ}
    {x : Fin (N + 1) → ℝ} {v : Fin (K + 1) → ℝ} (hK_pos : 0 < K)
    (hx : StrictMono x) (hv_strict : StrictMono v) (hv0_eq : v 0 = 0)
    (hr_mono : Monotone r) (hrc : Continuous r) (hr_nonneg : ∀ z, 0 ≤ r z)
    (hr_top : Tendsto r atTop (𝓝 r_pos)) (hr_pos_gt : 0 < r_pos)
    (hr_int₀ : IntegrableOn r (Iic 0)) (hR_int : ∀ z, IntegrableOn (weightCumul r) (Iic z))
    (hC₁ : 0 ≤ C₁)
    (hr_growth : ∀ z, weightDoubleCumul r z ≤ C₁ * max 1 (weightCumul r z ^ 2) * r z)
    (hθ : 0 < θ) (hf_cont : Continuous f) (hf_nonneg : ∀ z, 0 ≤ f z)
    (hf_supp : ∀ z, z ≤ x 0 ∨ x (Fin.last N) ≤ z → f z = 0)
    (hf_affine : ∀ i : Fin N, ∀ z ∈ Icc (x i.castSucc) (x i.succ),
      f z = f (x i.castSucc) + segSlope x f i * (z - x i.castSucc))
    (hvert_mem : ∀ j : Fin (N + 1), f (x j) ∈ range v)
    (hno_slab : ∀ k : Fin K, ∀ j : Fin (N + 1), f (x j) ∉ Ioo (v k.castSucc) (v k.succ))
    (hf_le_top : ∀ z, f z ≤ v (Fin.last K))
    (hdom : ∀ t > 0, IntegrableOn r {z : ℝ | t < f z})
    (hm0_pos : 0 < weightSuperlevelMass r f 0) :
    ∫ z, f z ^ 2 * r z ≤
      (2 / θ) * (∫ z, f z * r z) ^ 2 +
        8 * C₁ * max 1 (θ ^ 2) * ∫ z, deriv f z ^ 2 * r z := by
  classical
  have hr_int : ∀ z, IntegrableOn r (Iic z) := integrableOn_Iic_of_continuous hrc hr_int₀
  have hcm_nn : 0 ≤ 8 * C₁ * max 1 (θ ^ 2) :=
    mul_nonneg (mul_nonneg (by norm_num) hC₁) (le_trans zero_le_one (le_max_left _ _))
  have hv_nn : ∀ k, 0 ≤ v k := fun k ↦ hv0_eq ▸ hv_strict.monotone (Fin.zero_le k)
  obtain ⟨hf_bdd, hψ_cont, hf_r_int, hf2_r_int, hψ_r_int, hψ2_r_int⟩ :=
    piecewiseAffine_rearr_integrable hK_pos hx hv_strict hv0_eq hr_mono hrc hr_nonneg hr_top
      hr_pos_gt hr_int hf_cont hf_supp hf_affine hf_le_top hdom hm0_pos
  let ψ := weightedDecreasingRearr r f
  let U : Fin K → Set ℝ := fun k ↦
    {z : ℝ | levelMass r x f (v k.castSucc) (v k.succ) (v k.succ) < weightCumul r z ∧
      weightCumul r z < levelMass r x f (v k.castSucc) (v k.succ) (v k.castSucc)}
  have hU_disj : Pairwise fun k₁ k₂ ↦ Disjoint (U k₁) (U k₂) :=
    slab_set_pairwise_disjoint hx hv_strict hv_nn hrc hr_nonneg hf_cont hf_supp hf_affine hno_slab
      hdom
  obtain ⟨F, hF⟩ := exists_finset_weightCumul_frontier hr_mono hrc hr_nonneg hr_top hr_pos_gt hr_int
    (Finset.univ.biUnion fun k : Fin K ↦
      {levelMass r x f (v k.castSucc) (v k.succ) (v k.castSucc),
        levelMass r x f (v k.castSucc) (v k.succ) (v k.succ)})
  have houtside : ∀ z ∉ (F : Set ℝ), (∀ k : Fin K, z ∉ U k) → HasDerivAt ψ 0 z := fun z hzF hnu ↦
    piecewiseAffine_outside_hasDerivAt_zero hK_pos hx hv_strict hv0_eq hrc hr_nonneg hr_int
      hf_cont hf_supp hf_affine hf_bdd hdom hno_slab hf_le_top hnu (by
        rcases hF z hzF with ⟨hp, hnb⟩ | h0
        · exact Or.inl ⟨hp, fun k ↦
            ⟨fun h ↦ hnb (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k,
              h ▸ Finset.mem_insert_self _ _⟩),
             fun h ↦ hnb (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k,
              h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩)⟩⟩
        · exact Or.inr h0)
  have hslab : ∀ k : Fin K, (∀ z ∈ U k, DifferentiableAt ℝ ψ z) ∧
      IntegrableOn (fun z ↦ deriv ψ z ^ 2 * r z) (U k) ∧
      ∫ z in U k, deriv ψ z ^ 2 * r z ≤ ∑ i ∈ crossingSet x f (v k.castSucc) (v k.succ),
        ∫ t in v k.castSucc..v k.succ, |segSlope x f i| * r (segInv x f i t) := fun k ↦ by
    by_cases hlt : levelMass r x f (v k.castSucc) (v k.succ) (v k.succ) <
        levelMass r x f (v k.castSucc) (v k.succ) (v k.castSucc)
    · exact polyaSzego_on_slab hx hr_mono hrc hr_nonneg hr_top hr_pos_gt hr_int hf_cont hf_supp
        hf_affine hf_bdd hdom hψ_cont (hv_nn k.castSucc) (hv_strict k.castSucc_lt_succ)
        (hno_slab k) hlt
    · have hemp : U k = ∅ := by
        ext z; simp only [U, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_lt]
        intro h1; linarith
      rw [hemp]; refine ⟨fun _ h ↦ False.elim h, integrableOn_empty, by
        rw [setIntegral_empty]
        exact Finset.sum_nonneg fun _ _ ↦ intervalIntegral.integral_nonneg
          (hv_strict k.castSucc_lt_succ).le fun _ _ ↦ mul_nonneg (abs_nonneg _) (hr_nonneg _)⟩
  have hU_meas : ∀ k : Fin K, MeasurableSet (U k) := fun k ↦
    have hR_m := (continuous_iff_continuousAt.mpr fun w ↦
      (hasDerivAt_weightCumul hrc hr_int w).continuousAt).measurable
    (measurableSet_lt measurable_const hR_m).inter (measurableSet_lt hR_m measurable_const)
  have hae_eq : (fun z ↦ deriv ψ z ^ 2 * r z) =ᵐ[volume]
      fun z ↦ ∑ k : Fin K, (U k).indicator (fun w ↦ deriv ψ w ^ 2 * r w) z := by
    filter_upwards [compl_mem_ae_iff.mpr (F.finite_toSet.measure_zero volume)] with z hzF
    by_cases hex : ∃ k : Fin K, z ∈ U k
    · obtain ⟨k₀, hk₀⟩ := hex
      rw [Finset.sum_eq_single k₀ (fun k _ hne ↦ indicator_of_notMem (fun hk ↦
        Set.disjoint_left.mp (hU_disj hne) hk hk₀) _) (fun h ↦ absurd (Finset.mem_univ k₀) h),
        indicator_of_mem hk₀]
    · push Not at hex
      rw [(houtside z hzF hex).deriv, zero_pow two_ne_zero, zero_mul]
      exact (Finset.sum_eq_zero fun k _ ↦ indicator_of_notMem (hex k) _).symm
  have hψ'2_r_int : Integrable (fun z ↦ deriv ψ z ^ 2 * r z) :=
    (integrable_finsetSum Finset.univ fun k _ ↦
      (integrable_indicator_iff (hU_meas k)).mpr (hslab k).2.1).congr hae_eq.symm
  have hpolya : ∫ z, deriv ψ z ^ 2 * r z ≤ ∫ z, deriv f z ^ 2 * r z := by
    rw [integral_congr_ae hae_eq, integral_finsetSum Finset.univ fun k _ ↦
      (integrable_indicator_iff (hU_meas k)).mpr (hslab k).2.1,
      ← piecewiseAffine_dirichlet_eq_slab_sum hx hv_strict hrc hr_nonneg hf_supp hf_affine
        hvert_mem]
    exact Finset.sum_le_sum fun k _ ↦ by rw [integral_indicator (hU_meas k)]; exact (hslab k).2.2
  have hmass_eq : ∫ z, ψ z * r z = ∫ z, f z * r z := by
    simpa only [Real.rpow_one] using integral_rpow_weightedDecreasingRearr_eq (p := 1) zero_lt_one
      hr_nonneg hrc hr_top hr_pos_gt hr_int₀ hf_nonneg hf_cont.measurable hf_bdd
      (by simpa only [Real.rpow_one] using hf_r_int) (by simpa only [Real.rpow_one] using hψ_r_int)
  have hl2_eq : ∫ z, ψ z ^ 2 * r z = ∫ z, f z ^ 2 * r z := by
    simpa only [Real.rpow_two] using integral_rpow_weightedDecreasingRearr_eq (p := 2) zero_lt_two
      hr_nonneg hrc hr_top hr_pos_gt hr_int₀ hf_nonneg hf_cont.measurable hf_bdd
      (by simpa only [Real.rpow_two] using hf2_r_int)
      (by simpa only [Real.rpow_two] using hψ2_r_int)
  have hanti_nash := weighted_nash_antitone_piecewise hr_mono hrc hr_nonneg hr_top hr_pos_gt
    hr_int₀ hR_int hC₁ hr_growth hθ (antitone_weightedDecreasingRearr hr_nonneg hr_int hf_bdd)
    (weightedDecreasingRearr_nonneg r f) hψ_cont F (fun z hzF ↦ by
      by_cases hex : ∃ k : Fin K, z ∈ U k
      · obtain ⟨k, hk⟩ := hex; exact (hslab k).1 z hk
      · push Not at hex; exact (houtside z hzF hex).differentiableAt)
    hψ_r_int hψ2_r_int hψ'2_r_int
  rw [hl2_eq, hmass_eq] at hanti_nash
  linarith [mul_le_mul_of_nonneg_left hpolya hcm_nn]

/-- **1D weighted Nash inequality for compactly supported piecewise-affine functions**:
if $r \ge 0$ satisfies the structural monotonicity, asymptotic, and quadratic cumulative-growth
hypotheses $\overline{\overline{r}}(x) \le C_1 \max(1, \overline{r}(x)^2) r(x)$, and $f \ge 0$
is continuous, vanishes outside $(x_0, x_N)$, and is affine on each grid subinterval
$[x_i, x_{i+1}]$, then
$$\int_{\mathbb{R}} f(z)^2 r(z)\,dz
  \le \frac{2}{\theta}\Bigl(\int_{\mathbb{R}} f(z) r(z)\,dz\Bigr)^2
    + 8 C_1 \max(1, \theta^2) \int_{\mathbb{R}} f'(z)^2 r(z)\,dz.$$ -/
theorem weighted_nash_piecewiseAffine {N : ℕ} {r f : ℝ → ℝ} {r_pos C₁ θ : ℝ}
    {x : Fin (N + 1) → ℝ} (hx : StrictMono x)
    (hr_mono : Monotone r) (hrc : Continuous r) (hr_nonneg : ∀ z, 0 ≤ r z)
    (hr_top : Tendsto r atTop (𝓝 r_pos)) (hr_pos_gt : 0 < r_pos)
    (hr_int₀ : IntegrableOn r (Iic 0))
    (hR_int : ∀ z, IntegrableOn (weightCumul r) (Iic z))
    (hC₁ : 0 ≤ C₁)
    (hr_growth : ∀ z, weightDoubleCumul r z ≤ C₁ * max 1 (weightCumul r z ^ 2) * r z)
    (hθ : 0 < θ) (hf_cont : Continuous f) (hf_nonneg : ∀ z, 0 ≤ f z)
    (hf_supp : ∀ z, z ≤ x 0 ∨ x (Fin.last N) ≤ z → f z = 0)
    (hf_affine : ∀ i : Fin N, ∀ z ∈ Icc (x i.castSucc) (x i.succ),
      f z = f (x i.castSucc) +
        ((f (x i.succ) - f (x i.castSucc)) / (x i.succ - x i.castSucc)) * (z - x i.castSucc)) :
    ∫ z, f z ^ 2 * r z ≤
      (2 / θ) * (∫ z, f z * r z) ^ 2 +
        8 * C₁ * max 1 (θ ^ 2) * ∫ z, deriv f z ^ 2 * r z := by
  classical
  have hcm_nn : 0 ≤ 8 * C₁ * max 1 (θ ^ 2) :=
    mul_nonneg (mul_nonneg (by norm_num) hC₁) (le_trans zero_le_one (le_max_left _ _))
  have hsub0 : {z : ℝ | 0 < f z} ⊆ Icc (x 0) (x (Fin.last N)) := fun z (hz : 0 < f z) ↦
    ⟨by by_contra h; linarith [hf_supp z (Or.inl (not_le.mp h).le)],
     by by_contra h; linarith [hf_supp z (Or.inr (not_le.mp h).le)]⟩
  have hdom : ∀ t > 0, IntegrableOn r {z : ℝ | t < f z} := fun t ht ↦
    hrc.continuousOn.integrableOn_Icc.mono_set fun z (hz : t < f z) ↦ hsub0 (ht.trans hz)
  have hm0_nn : 0 ≤ weightSuperlevelMass r f 0 :=
    setIntegral_nonneg (measurableSet_lt measurable_const hf_cont.measurable) fun _ _ ↦ hr_nonneg _
  rcases eq_or_lt_of_le hm0_nn with hm0_zero | hm0_pos
  · have hzero : ∫ z, f z ^ 2 * r z = 0 := by
      have hr0 : ∀ᵐ z ∂volume.restrict {z : ℝ | 0 < f z}, r z = 0 :=
        (setIntegral_eq_zero_iff_of_nonneg_ae (ae_of_all _ hr_nonneg)
          (hrc.continuousOn.integrableOn_Icc.mono_set hsub0)).mp hm0_zero.symm
      have hr0' : ∀ᵐ z, 0 < f z → r z = 0 :=
        (ae_restrict_iff' (measurableSet_lt measurable_const hf_cont.measurable)).mp hr0
      have hae : (fun z ↦ f z ^ 2 * r z) =ᵐ[volume] fun _ ↦ (0 : ℝ) := by
        filter_upwards [hr0'] with z hz
        rcases eq_or_lt_of_le (hf_nonneg z) with h | h
        · simp [← h]
        · simp [hz h]
      rw [integral_congr_ae hae, integral_zero]
    rw [hzero]
    exact add_nonneg (mul_nonneg (div_nonneg zero_le_two hθ.le) (sq_nonneg _))
      (mul_nonneg hcm_nn (integral_nonneg fun z ↦ mul_nonneg (sq_nonneg _) (hr_nonneg z)))
  · let V : Finset ℝ := Finset.univ.image fun j : Fin (N + 1) ↦ f (x j)
    have h0V : (0 : ℝ) ∈ V :=
      Finset.mem_image.mpr ⟨0, Finset.mem_univ 0, hf_supp (x 0) (Or.inl le_rfl)⟩
    have hV_gt1 : 1 < V.card := by
      by_contra hle
      obtain ⟨c, hc⟩ := Finset.card_eq_one.mp
        (le_antisymm (not_lt.mp hle) (Finset.card_pos.mpr ⟨0, h0V⟩))
      have hc0 : c = 0 := by rw [hc] at h0V; exact (Finset.mem_singleton.mp h0V).symm
      have hf0 : ∀ z, f z = 0 := fun z ↦ le_antisymm (piecewiseAffine_le_of_vertices hx le_rfl
        hf_supp hf_affine (fun j ↦ by
          have hj : f (x j) ∈ V := Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩
          rw [hc, hc0, Finset.mem_singleton] at hj; exact hj.le) z) (hf_nonneg z)
      rw [weightSuperlevelMass_apply, show {z : ℝ | 0 < f z} = ∅ from by ext z; simp [hf0 z],
        setIntegral_empty] at hm0_pos; linarith
    set K : ℕ := V.card - 1
    have hK_pos : 0 < K := by omega
    have hK_eq : V.card = K + 1 := by omega
    let v : Fin (K + 1) → ℝ := fun k ↦ V.orderEmbOfFin hK_eq k
    have hv_strict : StrictMono v := (V.orderEmbOfFin hK_eq).strictMono
    have hrange_v : range v = (V : Set ℝ) := Finset.range_orderEmbOfFin V hK_eq
    have hvert_mem : ∀ j : Fin (N + 1), f (x j) ∈ range v := fun j ↦ by
      rw [hrange_v]; exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩
    have hv0_eq : v 0 = 0 := by
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (Finset.orderEmbOfFin_mem V hK_eq 0)
      have h0_range : (0 : ℝ) ∈ range v := hrange_v.symm ▸ Finset.mem_coe.mpr h0V
      obtain ⟨k, hk⟩ := h0_range
      have hv0_ge : 0 ≤ v 0 := by
        change 0 ≤ V.orderEmbOfFin hK_eq 0; rw [← hj]; exact hf_nonneg (x j)
      exact le_antisymm (hk ▸ hv_strict.monotone (Fin.zero_le k)) hv0_ge
    have hno_slab : ∀ k : Fin K, ∀ j : Fin (N + 1), f (x j) ∉ Ioo (v k.castSucc) (v k.succ) := by
      intro k j hj; obtain ⟨m, hm⟩ := hvert_mem j; rw [← hm] at hj
      have h1 := Fin.lt_def.mp (hv_strict.lt_iff_lt.mp hj.1)
      have h2 := Fin.lt_def.mp (hv_strict.lt_iff_lt.mp hj.2)
      simp only [Fin.val_castSucc, Fin.val_succ] at h1 h2; omega
    have hf_le_top : ∀ z, f z ≤ v (Fin.last K) := piecewiseAffine_le_of_vertices hx
      (hv0_eq ▸ hv_strict.monotone (Fin.zero_le _)) hf_supp hf_affine fun j ↦ by
        obtain ⟨m, hm⟩ := hvert_mem j; exact hm ▸ hv_strict.monotone (Fin.le_last m)
    exact piecewiseAffine_rearr_nash_pos hK_pos hx hv_strict hv0_eq hr_mono hrc hr_nonneg hr_top
      hr_pos_gt hr_int₀ hR_int hC₁ hr_growth hθ hf_cont hf_nonneg hf_supp hf_affine hvert_mem
      hno_slab hf_le_top hdom hm0_pos

end TauCeti.PDE
