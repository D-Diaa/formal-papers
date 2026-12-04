module

public import PaperLib.Analysis.FractionalSobolev.DiscreteHolder
public import PaperLib.Analysis.FractionalSobolev.HypersurfaceLemma
public import PaperLib.Analysis.FractionalSobolev.NonlocalMeanCurvature

import PaperLib.Analysis.FractionalSobolev.HypersurfaceCutoff
import PaperLib.Geometry.ConvexBoundary.ConvexPerimeter

/-!
# Fractional Sobolev Inequality on Lower Hausdorff-Regular Hypersurfaces

This module proves the Brezis / Cabré--Cozzi fractional Sobolev embedding on any measurable subset
`M ⊆ EuclideanSpace ℝ (Fin (n + 1))` satisfying a uniform `n`-dimensional lower Hausdorff density
estimate `∀ x ∈ M, ∀ r > 0, ENNReal.ofReal (c * r ^ n) ≤ μHE[n] (M ∩ ball x r)` (`c > 0`) and local
ball finiteness `∀ R > 0, μHE[n] (M ∩ ball 0 R) < ⊤`.

Without any mean-curvature error term, every `μHE[n].restrict M`-almost everywhere measurable
function `u` with bounded support on `M` (in particular, every compactly supported function)
satisfies
`‖u‖_{L^{p^*}(M)} ≤ C * [u]_{W^{s,p}(M)}`
for `0 < s`, `0 < p`, `s * p < n`, with critical exponent
`p^* = PaperLib.Real.fractionalSobolevExp n s p = n * p / (n - s * p)` and `C > 0` depending only on
`n`, `s`, `p`, and the lower density constant `c > 0`.

## Main declarations

* `MeasureTheory.tsum_dyadicSuperlevelMeasure_le_gagliardoEnergy_of_lowerDensity`: dyadic
  superlevel-measure energy bound from lower `n`-dimensional Hausdorff density.
* `MeasureTheory.lintegral_rpow_fractionalSobolevExp_le_gagliardoEnergy_of_lowerDensity`:
  critical-exponent `L^{p^*}(M)` integral bound via monotone truncation and discrete
  superadditivity.
* `MeasureTheory.eLpNorm_le_gagliardoSeminorm_of_lowerDensity`,
  `MeasureTheory.eLpNorm_le_gagliardoSeminorm_of_hasCompactSupport`: fractional Sobolev inequality
  for `eLpNorm u (ENNReal.ofReal p^*) (μHE[n].restrict M)`.
* `MeasureTheory.not_eLpNorm_le_gagliardoSeminorm_const_one_sphere`: sharpness witness showing
  that global lower density / bounded support cannot be omitted on compact hypersurfaces (`u = 1`
  on `sphere 0 1` has `gagliardoSeminorm = 0` and positive `L^{p^*}` norm).
-/

public section

noncomputable section

namespace MeasureTheory

open Filter MeasureTheory Measure Metric Set
open scoped ENNReal NNReal Topology
open PaperLib PaperLib.MeasureTheory

/-! ### 1. Dyadic superlevel estimates and fractional Sobolev embedding -/

section FractionalSobolev

private lemma ae_eq_measurable_of_restrict {n : ℕ}
    {M : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hM : MeasurableSet M)
    {u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hu : AEMeasurable u (μHE[n].restrict M)) :
    ∃ u' : EuclideanSpace ℝ (Fin (n + 1)) → ℝ, Measurable u' ∧
      μHE[n] {x ∈ M | u x ≠ u' x} = 0 := by
  obtain ⟨u', hu'_meas, hu_ae⟩ := hu
  refine ⟨u', hu'_meas, ?_⟩
  rw [EventuallyEq, ae_iff] at hu_ae
  have heq : {x ∈ M | u x ≠ u' x} = {x | ¬ u x = u' x} ∩ M := by ext x; simp [and_comm]
  rwa [heq, ← Measure.restrict_apply' hM]

private lemma nullMeasurableSet_dyadicSuperlevel_of_measurableSet {n : ℕ}
    {M : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hM : MeasurableSet M)
    {u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hu : AEMeasurable u (μHE[n].restrict M)) (i : ℤ) :
    NullMeasurableSet (dyadicSuperlevel M u i) μHE[n] := by
  obtain ⟨u', hu'_meas, hnull⟩ := ae_eq_measurable_of_restrict hM hu
  have hS' : MeasurableSet (dyadicSuperlevel M u' i) := by
    rw [dyadicSuperlevel_def]
    exact hM.inter (hu'_meas measurableSet_Ioi)
  refine hS'.nullMeasurableSet.congr ?_
  rw [ae_eq_set]
  constructor
  · refine measure_mono_null (fun x ⟨hx1, hx2⟩ ↦ ?_) hnull
    rw [mem_dyadicSuperlevel] at hx1 hx2
    exact ⟨hx1.1, fun heq ↦ hx2 ⟨hx1.1, heq ▸ hx1.2⟩⟩
  · refine measure_mono_null (fun x ⟨hx1, hx2⟩ ↦ ?_) hnull
    rw [mem_dyadicSuperlevel] at hx1 hx2
    exact ⟨hx1.1, fun heq ↦ hx2 ⟨hx1.1, heq.symm ▸ hx1.2⟩⟩

private lemma nullMeasurableSet_dyadicLayer_of_measurableSet {n : ℕ}
    {M : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hM : MeasurableSet M)
    {u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hu : AEMeasurable u (μHE[n].restrict M)) (i : ℤ) :
    NullMeasurableSet (dyadicLayer M u i) μHE[n] := by
  rw [dyadicLayer_eq_sdiff]
  exact (nullMeasurableSet_dyadicSuperlevel_of_measurableSet hM hu i).diff
    (nullMeasurableSet_dyadicSuperlevel_of_measurableSet hM hu (i + 1))

private lemma ofReal_two_rpow_mul (p : ℝ) (j : ℤ) :
    ENNReal.ofReal ((2 : ℝ) ^ (p * (j : ℝ))) = (2 : ℝ≥0∞) ^ (p * (j : ℝ)) := by
  rw [← ENNReal.ofReal_rpow_of_pos two_pos, ENNReal.ofReal_ofNat]

private lemma tsum_two_rpow_neg_le (p : ℝ) (k : ℤ) :
    (∑' i : ℤ, if i ≤ k then (2 : ℝ≥0∞) ^ (-p * ((k - i : ℤ) : ℝ)) else 0) =
      ∑' m : ℕ, ((2 : ℝ≥0∞) ^ (-p)) ^ m := by
  refine tsum_eq_tsum_of_ne_zero_bij (fun m ↦ k - (m.1 : ℤ)) ?_ ?_ ?_
  · intro m₁ m₂ h; exact Subtype.ext (by dsimp only at h; omega)
  · intro i hi
    simp only [Function.mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp] at hi
    refine ⟨⟨(k - i).toNat, ?_⟩, by dsimp only; omega⟩
    simp only [Function.mem_support, ne_eq]
    exact pow_ne_zero _ (ENNReal.rpow_pos (by positivity) ENNReal.ofNat_ne_top).ne'
  · intro m
    have hle : k - (m.1 : ℤ) ≤ k := by omega
    simp only [hle, ↓reduceIte, sub_sub_cancel, Int.cast_natCast]
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]

private lemma tsum_two_rpow_neg_ne_top {p : ℝ} (hp : 0 < p) :
    (∑' m : ℕ, ((2 : ℝ≥0∞) ^ (-p)) ^ m) ≠ ⊤ := by
  rw [ENNReal.tsum_geometric, ENNReal.inv_ne_top]
  have hlt1 : (2 : ℝ≥0∞) ^ (-p) < 1 :=
    (ENNReal.rpow_lt_rpow_of_exponent_lt (by norm_num) ENNReal.ofNat_ne_top
      (neg_lt_zero.mpr hp)).trans_eq ENNReal.rpow_zero
  exact (tsub_pos_of_lt hlt1).ne'

private lemma pointwise_dyadic_ahlfors_bound {n : ℕ} (hn : 0 < n) {c s p : ℝ}
    (hc : 0 < c) (hs : 0 < s) (hp : 0 < p)
    {M : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hM : MeasurableSet M)
    (hreg : ∀ x ∈ M, ∀ r > 0, ENNReal.ofReal (c * r ^ n) ≤ μHE[n] (M ∩ Metric.ball x r))
    (hfin : ∀ R > 0, μHE[n] (M ∩ Metric.ball 0 R) < ⊤)
    {u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hu : AEMeasurable u (μHE[n].restrict M))
    (hsupp : Bornology.IsBounded (M ∩ {x | 0 < u x}))
    {i k : ℤ} (hik : i ≤ k) {x : EuclideanSpace ℝ (Fin (n + 1))}
    (hx : x ∈ dyadicLayer M u k)
    (ha_ne : dyadicSuperlevelMeasure n M u (i - 1) ≠ 0) :
    let a := dyadicSuperlevelMeasure n M u
    let C₀ : ℝ≥0∞ :=
      ((2 : ℝ≥0∞) ^ (-p) *
        (ENNReal.ofReal (2 / c)) ^ (-(((n : ℝ) + s * p) / (n : ℝ))))⁻¹
    ENNReal.ofReal ((2 : ℝ) ^ (p * (i : ℝ))) * (a (i - 1)) ^ (-(s * p) / (n : ℝ)) ≤
      C₀ * (2 : ℝ≥0∞) ^ (-p * ((k - i : ℤ) : ℝ)) *
        ∫⁻ y in M,
          (ENNReal.ofReal |u x - u y|) ^ p / (ENNReal.ofReal ‖x - y‖) ^ ((n : ℝ) + s * p)
          ∂μHE[n] := by
  intro a C₀
  obtain ⟨R₀, hR₀⟩ := hsupp.subset_ball (0 : EuclideanSpace ℝ (Fin (n + 1)))
  let R₁ : ℝ := max R₀ 1
  have hR₁_pos : 0 < R₁ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have ha_lt : a (i - 1) < ⊤ := by
    dsimp only [a]; rw [dyadicSuperlevelMeasure_def]
    refine (measure_mono (fun y hy ↦ ?_)).trans_lt (hfin R₁ hR₁_pos)
    rw [mem_dyadicSuperlevel] at hy
    exact ⟨hy.1, ball_subset_ball (le_max_left R₀ 1)
      (hR₀ ⟨hy.1, (zpow_pos two_pos _).trans hy.2⟩)⟩
  have ha_pos : 0 < (a (i - 1)).toReal := ENNReal.toReal_pos ha_ne ha_lt.ne
  have ha_eq : ENNReal.ofReal (a (i - 1)).toReal = a (i - 1) := ENNReal.ofReal_toReal ha_lt.ne
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  set r : ℝ := (2 * (a (i - 1)).toReal / c) ^ (1 / (n : ℝ))
  have hr_pos : 0 < r := Real.rpow_pos_of_pos (by positivity) _
  have hr_rpow (t : ℝ) : (ENNReal.ofReal r) ^ t =
      (ENNReal.ofReal (2 / c)) ^ (t / (n : ℝ)) * (a (i - 1)) ^ (t / (n : ℝ)) := by
    rw [ENNReal.ofReal_rpow_of_pos hr_pos]
    dsimp only [r]
    rw [← Real.rpow_mul (by positivity), one_div_mul_eq_div,
      show 2 * (a (i - 1)).toReal / c = (2 / c) * (a (i - 1)).toReal by ring,
      Real.mul_rpow (by positivity) ha_pos.le,
      ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _),
      ← ENNReal.ofReal_rpow_of_pos (by positivity), ← ENNReal.ofReal_rpow_of_pos ha_pos, ha_eq]
  have hrn : c * r ^ n = 2 * (a (i - 1)).toReal := by
    dsimp only [r]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      one_div_mul_cancel hn_pos.ne', Real.rpow_one, mul_div_cancel₀ _ hc.ne']
  rw [mem_dyadicLayer] at hx
  have hM_ge : 2 * a (i - 1) ≤ μHE[n] (M ∩ Metric.ball x r) := by
    have hlow := hreg x hx.1 r hr_pos
    rwa [hrn, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, ha_eq] at hlow
  set T : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
    (M \ dyadicSuperlevel M u (i - 1)) ∩ Metric.ball x r
  have hcov : M ∩ Metric.ball x r ⊆ T ∪ dyadicSuperlevel M u (i - 1) := by
    intro y hy
    by_cases hyA : y ∈ dyadicSuperlevel M u (i - 1)
    · exact Or.inr hyA
    · exact Or.inl ⟨⟨hy.1, hyA⟩, hy.2⟩
  have hsum : a (i - 1) + a (i - 1) ≤ μHE[n] T + a (i - 1) := by
    calc a (i - 1) + a (i - 1) = 2 * a (i - 1) := (two_mul _).symm
      _ ≤ μHE[n] (M ∩ Metric.ball x r) := hM_ge
      _ ≤ μHE[n] (T ∪ dyadicSuperlevel M u (i - 1)) := measure_mono hcov
      _ ≤ μHE[n] T + μHE[n] (dyadicSuperlevel M u (i - 1)) := measure_union_le _ _
      _ = μHE[n] T + a (i - 1) := by dsimp only [a]; rw [dyadicSuperlevelMeasure_def]
  have hT_ge : a (i - 1) ≤ μHE[n] T := (ENNReal.add_le_add_iff_right ha_lt.ne).mp hsum
  have hT_null : NullMeasurableSet T μHE[n] :=
    (hM.nullMeasurableSet.diff
      (nullMeasurableSet_dyadicSuperlevel_of_measurableSet hM hu (i - 1))).inter
      measurableSet_ball.nullMeasurableSet
  set B : ℝ≥0∞ := (2 : ℝ≥0∞) ^ (-p) * ENNReal.ofReal ((2 : ℝ) ^ (p * (k : ℝ))) *
    (ENNReal.ofReal r) ^ (-((n : ℝ) + s * p))
  let F_x := ∫⁻ y in M,
    (ENNReal.ofReal |u x - u y|) ^ p / (ENNReal.ofReal ‖x - y‖) ^ ((n : ℝ) + s * p) ∂μHE[n]
  have hpt_T : ∀ y ∈ T, B ≤ (ENNReal.ofReal |u x - u y|) ^ p /
      (ENNReal.ofReal ‖x - y‖) ^ ((n : ℝ) + s * p) := by
    intro y hy
    have hy_le : u y ≤ (2 : ℝ) ^ (i - 1) := by
      have hyA := hy.1.2
      rw [mem_dyadicSuperlevel] at hyA; push Not at hyA; exact hyA hy.1.1
    have hi1_le : (2 : ℝ) ^ (i - 1) ≤ (2 : ℝ) ^ (k - 1) :=
      zpow_le_zpow_right₀ one_le_two (by omega)
    have h2k1 : (2 : ℝ) ^ (k - 1) + (2 : ℝ) ^ (k - 1) = (2 : ℝ) ^ k := by
      rw [← two_mul]
      conv_lhs => arg 1; rw [← zpow_one (2 : ℝ)]
      rw [← zpow_add₀ two_ne_zero]; congr 1; ring
    have hdiff : (2 : ℝ) ^ (k - 1) ≤ |u x - u y| :=
      (show (2 : ℝ) ^ (k - 1) ≤ u x - u y by linarith [hx.2.1, hy_le, hi1_le]).trans
        (le_abs_self _)
    have hnum : (2 : ℝ≥0∞) ^ (-p) * ENNReal.ofReal ((2 : ℝ) ^ (p * (k : ℝ))) ≤
        (ENNReal.ofReal |u x - u y|) ^ p := by
      have hpow_eq : (2 : ℝ≥0∞) ^ (-p) * ENNReal.ofReal ((2 : ℝ) ^ (p * (k : ℝ))) =
          (ENNReal.ofReal ((2 : ℝ) ^ (k - 1))) ^ p := by
        rw [ofReal_two_rpow_mul, ← ENNReal.rpow_add _ _ two_ne_zero ENNReal.ofNat_ne_top,
          ENNReal.ofReal_rpow_of_pos (zpow_pos two_pos _), ← Real.rpow_intCast (2 : ℝ) (k - 1),
          ← Real.rpow_mul zero_le_two, ← ENNReal.ofReal_rpow_of_pos two_pos,
          ENNReal.ofReal_ofNat]
        congr 1; push_cast; ring
      rw [hpow_eq]
      exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hdiff) hp.le
    have hdist : ‖x - y‖ ≤ r := by
      have hball := hy.2; rw [mem_ball, dist_comm, dist_eq_norm] at hball; exact hball.le
    have hden : (ENNReal.ofReal r) ^ (-((n : ℝ) + s * p)) ≤
        ((ENNReal.ofReal ‖x - y‖) ^ ((n : ℝ) + s * p))⁻¹ := by
      rw [ENNReal.rpow_neg]
      exact ENNReal.inv_le_inv.mpr
        (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hdist) (by positivity))
    rw [div_eq_mul_inv]
    exact mul_le_mul' hnum hden
  have hint_ge : B * a (i - 1) ≤ F_x := by
    calc B * a (i - 1) ≤ B * μHE[n] T := by gcongr
      _ = ∫⁻ _ in T, B ∂μHE[n] := (setLIntegral_const T B).symm
      _ ≤ ∫⁻ y in T, (ENNReal.ofReal |u x - u y|) ^ p /
            (ENNReal.ofReal ‖x - y‖) ^ ((n : ℝ) + s * p) ∂μHE[n] := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_restrict_mem₀ hT_null] with y hy
          exact hpt_T y hy
      _ ≤ F_x := lintegral_mono_set (fun _ hy ↦ hy.1.1)
  set c₂ : ℝ≥0∞ := (2 : ℝ≥0∞) ^ (-p) *
    (ENNReal.ofReal (2 / c)) ^ (-(((n : ℝ) + s * p) / (n : ℝ)))
  have hc2_pos : 0 < c₂ := ENNReal.mul_pos
    (ENNReal.rpow_pos two_pos ENNReal.ofNat_ne_top).ne'
    (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr (by positivity)) ENNReal.ofReal_ne_top).ne'
  have hc2_top : c₂ ≠ ⊤ := ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_ne_zero two_ne_zero ENNReal.ofNat_ne_top)
    (ENNReal.rpow_ne_top_of_ne_zero (ENNReal.ofReal_pos.mpr (by positivity)).ne'
      ENNReal.ofReal_ne_top)
  have ha_comb : (a (i - 1)) ^ (-(((n : ℝ) + s * p) / (n : ℝ))) * a (i - 1) =
      (a (i - 1)) ^ (-(s * p) / (n : ℝ)) := by
    conv_lhs => rhs; rw [← ENNReal.rpow_one (a (i - 1))]
    rw [← ENNReal.rpow_add _ _ ha_ne ha_lt.ne]
    congr 1; field_simp [hn_pos.ne']; ring
  have hBa : B * a (i - 1) = c₂ * (ENNReal.ofReal ((2 : ℝ) ^ (p * (k : ℝ))) *
      (a (i - 1)) ^ (-(s * p) / (n : ℝ))) := by
    dsimp only [B, c₂]
    rw [hr_rpow (-((n : ℝ) + s * p))]
    have hneg : -((n : ℝ) + s * p) / (n : ℝ) = -(((n : ℝ) + s * p) / (n : ℝ)) := by ring
    rw [hneg]
    calc _ = (2 : ℝ≥0∞) ^ (-p) *
          (ENNReal.ofReal (2 / c)) ^ (-(((n : ℝ) + s * p) / (n : ℝ))) *
          (ENNReal.ofReal ((2 : ℝ) ^ (p * (k : ℝ))) *
            ((a (i - 1)) ^ (-(((n : ℝ) + s * p) / (n : ℝ))) * a (i - 1))) := by ring
      _ = _ := by rw [ha_comb]
  rw [hBa] at hint_ge
  have hk_bound : ENNReal.ofReal ((2 : ℝ) ^ (p * (k : ℝ))) *
      (a (i - 1)) ^ (-(s * p) / (n : ℝ)) ≤ C₀ * F_x := by
    calc ENNReal.ofReal ((2 : ℝ) ^ (p * (k : ℝ))) * (a (i - 1)) ^ (-(s * p) / (n : ℝ))
        = C₀ * (c₂ * (ENNReal.ofReal ((2 : ℝ) ^ (p * (k : ℝ))) *
            (a (i - 1)) ^ (-(s * p) / (n : ℝ)))) := by
          dsimp only [C₀]
          rw [← mul_assoc, ENNReal.inv_mul_cancel hc2_pos.ne' hc2_top, one_mul]
      _ ≤ C₀ * F_x := mul_le_mul' le_rfl hint_ge
  have hsplit : (2 : ℝ≥0∞) ^ (p * (i : ℝ)) =
      (2 : ℝ≥0∞) ^ (-p * ((k - i : ℤ) : ℝ)) * (2 : ℝ≥0∞) ^ (p * (k : ℝ)) := by
    rw [← ENNReal.rpow_add _ _ two_ne_zero ENNReal.ofNat_ne_top]
    congr 1; push_cast; ring
  calc ENNReal.ofReal ((2 : ℝ) ^ (p * (i : ℝ))) * (a (i - 1)) ^ (-(s * p) / (n : ℝ))
      = (2 : ℝ≥0∞) ^ (-p * ((k - i : ℤ) : ℝ)) *
          (ENNReal.ofReal ((2 : ℝ) ^ (p * (k : ℝ))) * (a (i - 1)) ^ (-(s * p) / (n : ℝ))) := by
        rw [ofReal_two_rpow_mul, hsplit, mul_assoc, ofReal_two_rpow_mul]
    _ ≤ (2 : ℝ≥0∞) ^ (-p * ((k - i : ℤ) : ℝ)) * (C₀ * F_x) := by gcongr
    _ = C₀ * (2 : ℝ≥0∞) ^ (-p * ((k - i : ℤ) : ℝ)) * F_x := by ring

/-- **Dyadic superlevel-measure energy bound from lower `n`-dimensional density**: for `s > 0`,
`p > 0`, `s * p < n`, and `c > 0`, there exists `C ∈ (0, ∞)` depending only on `n, s, p, c` such
that for every measurable `M ⊆ EuclideanSpace ℝ (Fin (n + 1))` satisfying
`∀ x ∈ M, ∀ r > 0, ENNReal.ofReal (c * r ^ n) ≤ μHE[n] (M ∩ ball x r)` and local ball finiteness,
and every bounded a.e.-measurable `u` on `M` with bounded positive locus,
`∑' i : ℤ, 2^(p i) * (dyadicSuperlevelMeasure n M u i)^((n - s p)/n)` is bounded above by
`C * gagliardoEnergy n M s p u`. -/
theorem tsum_dyadicSuperlevelMeasure_le_gagliardoEnergy_of_lowerDensity {n : ℕ} {c s p : ℝ}
    (hc : 0 < c) (hs : 0 < s) (hp : 0 < p) (hsp : s * p < (n : ℝ)) :
    ∃ C : ℝ≥0∞, 0 < C ∧ C ≠ ⊤ ∧
      ∀ {M : Set (EuclideanSpace ℝ (Fin (n + 1)))},
        MeasurableSet M →
        (∀ x ∈ M, ∀ r > 0, ENNReal.ofReal (c * r ^ n) ≤ μHE[n] (M ∩ Metric.ball x r)) →
        (∀ R > 0, μHE[n] (M ∩ Metric.ball 0 R) < ⊤) →
        ∀ {u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ},
          AEMeasurable u (μHE[n].restrict M) →
          (∃ K : ℝ, ∀ᵐ x ∂(μHE[n].restrict M), u x ≤ K) →
          Bornology.IsBounded (M ∩ {x | 0 < u x}) →
          (∑' i : ℤ, ENNReal.ofReal ((2 : ℝ) ^ (p * (i : ℝ))) *
              (dyadicSuperlevelMeasure n M u i) ^ (((n : ℝ) - s * p) / (n : ℝ))) ≤
            C * gagliardoEnergy n M s p u := by
  have hn : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := Nat.eq_zero_of_not_pos h0
    subst hn0; norm_num at hsp
    linarith [mul_pos hs hp]
  let c₂ : ℝ≥0∞ := (2 : ℝ≥0∞) ^ (-p) *
    (ENNReal.ofReal (2 / c)) ^ (-(((n : ℝ) + s * p) / (n : ℝ)))
  have hc2_pos : 0 < c₂ := ENNReal.mul_pos
    (ENNReal.rpow_pos two_pos ENNReal.ofNat_ne_top).ne'
    (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr (by positivity)) ENNReal.ofReal_ne_top).ne'
  have hc2_top : c₂ ≠ ⊤ := ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_ne_zero two_ne_zero ENNReal.ofNat_ne_top)
    (ENNReal.rpow_ne_top_of_ne_zero (ENNReal.ofReal_pos.mpr (by positivity)).ne'
      ENNReal.ofReal_ne_top)
  let C₀ : ℝ≥0∞ := c₂⁻¹
  have hC₀_pos : 0 < C₀ := ENNReal.inv_pos.mpr hc2_top
  have hC₀_top : C₀ ≠ ⊤ := ENNReal.inv_ne_top.mpr hc2_pos.ne'
  let S : ℝ≥0∞ := ∑' m : ℕ, ((2 : ℝ≥0∞) ^ (-p)) ^ m
  have hS_pos : 0 < S :=
    lt_of_lt_of_le zero_lt_one ((pow_zero _).symm.trans_le
      (le_tsum (fun m : ℕ ↦ ((2 : ℝ≥0∞) ^ (-p)) ^ m) 0))
  have hS_top : S ≠ ⊤ := tsum_two_rpow_neg_ne_top hp
  let B : ℝ≥0∞ := ENNReal.ofReal ((2 : ℝ) ^ (Real.fractionalSobolevExp n s p - p))
  have hB_pos : 0 < B := ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos two_pos _)
  have hB_top : B ≠ ⊤ := ENNReal.ofReal_ne_top
  refine ⟨B * (C₀ * S), ENNReal.mul_pos hB_pos.ne' (ENNReal.mul_pos hC₀_pos.ne' hS_pos.ne').ne',
    ENNReal.mul_ne_top hB_top (ENNReal.mul_ne_top hC₀_top hS_top), ?_⟩
  intro M hM hreg hfin u hu ⟨K, hK⟩ hsupp
  set a : ℤ → ℝ≥0∞ := dyadicSuperlevelMeasure n M u
  set d : ℤ → ℝ≥0∞ := dyadicLayerMeasure n M u
  let F : EuclideanSpace ℝ (Fin (n + 1)) → ℝ≥0∞ := fun x ↦
    ∫⁻ y in M,
      (ENNReal.ofReal |u x - u y|) ^ p / (ENNReal.ofReal ‖x - y‖) ^ ((n : ℝ) + s * p) ∂μHE[n]
  have hlayer_bound : ∀ k : ℤ,
      d k * (∑' i : ℤ, if i ≤ k ∧ a (i - 1) ≠ 0 then
          ENNReal.ofReal ((2 : ℝ) ^ (p * (i : ℝ))) * (a (i - 1)) ^ (-(s * p) / (n : ℝ))
        else 0) ≤
        C₀ * S * ∫⁻ x in dyadicLayer M u k, F x ∂μHE[n] := by
    intro k
    have hpt_sum : ∀ x ∈ dyadicLayer M u k,
        (∑' i : ℤ, if i ≤ k ∧ a (i - 1) ≠ 0 then
            ENNReal.ofReal ((2 : ℝ) ^ (p * (i : ℝ))) * (a (i - 1)) ^ (-(s * p) / (n : ℝ))
          else 0) ≤ C₀ * S * F x := by
      intro x hx
      have hterm : ∀ i : ℤ,
          (if i ≤ k ∧ a (i - 1) ≠ 0 then
            ENNReal.ofReal ((2 : ℝ) ^ (p * (i : ℝ))) * (a (i - 1)) ^ (-(s * p) / (n : ℝ))
          else 0) ≤
          (if i ≤ k then (2 : ℝ≥0∞) ^ (-p * ((k - i : ℤ) : ℝ)) else 0) * (C₀ * F x) := by
        intro i
        by_cases hik : i ≤ k
        · by_cases ha_ne : a (i - 1) ≠ 0
          · simp only [hik, eq_true ha_ne, and_self, ite_true]
            have hpt := pointwise_dyadic_ahlfors_bound hn hc hs hp hM hreg hfin hu hsupp
              hik hx ha_ne
            change _ ≤ C₀ * (2 : ℝ≥0∞) ^ (-p * ((k - i : ℤ) : ℝ)) * F x at hpt
            exact hpt.trans_eq (by rw [mul_comm C₀, mul_assoc])
          · simp [hik, ha_ne]
        · simp [hik]
      calc _ ≤ ∑' i : ℤ, (if i ≤ k then (2 : ℝ≥0∞) ^ (-p * ((k - i : ℤ) : ℝ)) else 0) *
              (C₀ * F x) := tsum_le_tsum hterm
        _ = (∑' i : ℤ, if i ≤ k then (2 : ℝ≥0∞) ^ (-p * ((k - i : ℤ) : ℝ)) else 0) *
              (C₀ * F x) := ENNReal.tsum_mul_right
        _ = C₀ * S * F x := by
            rw [tsum_two_rpow_neg_le p k]
            change S * (C₀ * F x) = C₀ * S * F x; ring
    have hDk_null : NullMeasurableSet (dyadicLayer M u k) μHE[n] :=
      nullMeasurableSet_dyadicLayer_of_measurableSet hM hu k
    have hint : ∫⁻ x in dyadicLayer M u k,
        (∑' i : ℤ, if i ≤ k ∧ a (i - 1) ≠ 0 then
            ENNReal.ofReal ((2 : ℝ) ^ (p * (i : ℝ))) * (a (i - 1)) ^ (-(s * p) / (n : ℝ))
          else 0) ∂μHE[n] ≤
        ∫⁻ x in dyadicLayer M u k, C₀ * S * F x ∂μHE[n] := by
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_mem₀ hDk_null] with x hx
      exact hpt_sum x hx
    rwa [setLIntegral_const, ← dyadicLayerMeasure_def, mul_comm _ (d k),
      lintegral_const_mul' _ _ (ENNReal.mul_ne_top hC₀_top hS_top)] at hint
  have hlhs_eq :
      (∑' i : ℤ, if a (i - 1) ≠ 0 then
          ENNReal.ofReal ((2 : ℝ) ^ (p * (i : ℝ))) * (a (i - 1)) ^ (-(s * p) / (n : ℝ)) * a i
        else 0) =
      ∑' k : ℤ, d k * (∑' i : ℤ, if i ≤ k ∧ a (i - 1) ≠ 0 then
          ENNReal.ofReal ((2 : ℝ) ^ (p * (i : ℝ))) * (a (i - 1)) ^ (-(s * p) / (n : ℝ))
        else 0) := by
    calc (∑' i : ℤ, if a (i - 1) ≠ 0 then
            ENNReal.ofReal ((2 : ℝ) ^ (p * (i : ℝ))) * (a (i - 1)) ^ (-(s * p) / (n : ℝ)) * a i
          else 0)
        = ∑' i : ℤ, ∑' k : ℤ, if i ≤ k ∧ a (i - 1) ≠ 0 then
            d k * (ENNReal.ofReal ((2 : ℝ) ^ (p * (i : ℝ))) * (a (i - 1)) ^ (-(s * p) / (n : ℝ)))
          else 0 := by
          refine tsum_congr fun i ↦ ?_
          by_cases ha_ne : a (i - 1) ≠ 0
          · simp only [eq_true ha_ne, ite_true, and_true]
            have ha_tsum := dyadicSuperlevelMeasure_eq_tsum_dyadicLayerMeasure hM hu i
            change a i = ∑' k : ℤ, if i ≤ k then d k else 0 at ha_tsum
            rw [ha_tsum, ← ENNReal.tsum_mul_left]
            refine tsum_congr fun k ↦ ?_
            by_cases hik : i ≤ k <;> simp [hik, mul_comm]
          · simp [ha_ne]
      _ = ∑' k : ℤ, ∑' i : ℤ, if i ≤ k ∧ a (i - 1) ≠ 0 then
            d k * (ENNReal.ofReal ((2 : ℝ) ^ (p * (i : ℝ))) * (a (i - 1)) ^ (-(s * p) / (n : ℝ)))
          else 0 := tsum_comm
      _ = ∑' k : ℤ, d k * (∑' i : ℤ, if i ≤ k ∧ a (i - 1) ≠ 0 then
            ENNReal.ofReal ((2 : ℝ) ^ (p * (i : ℝ))) * (a (i - 1)) ^ (-(s * p) / (n : ℝ))
          else 0) := by
          refine tsum_congr fun k ↦ ?_
          rw [← ENNReal.tsum_mul_left]
          refine tsum_congr fun i ↦ ?_
          split_ifs <;> [rfl; exact (mul_zero _).symm]
  obtain ⟨u', hu'_meas, hnull⟩ := ae_eq_measurable_of_restrict hM hu
  have hD_ae : ∀ k : ℤ, dyadicLayer M u k =ᵐ[μHE[n]] dyadicLayer M u' k := by
    intro k; rw [ae_eq_set]
    constructor
    · refine measure_mono_null (fun x ⟨hx1, hx2⟩ ↦ ?_) hnull
      rw [mem_dyadicLayer] at hx1 hx2
      exact ⟨hx1.1, fun heq ↦ hx2 ⟨hx1.1, heq ▸ hx1.2⟩⟩
    · refine measure_mono_null (fun x ⟨hx1, hx2⟩ ↦ ?_) hnull
      rw [mem_dyadicLayer] at hx1 hx2
      exact ⟨hx1.1, fun heq ↦ hx2 ⟨hx1.1, heq.symm ▸ hx1.2⟩⟩
  have hD'_meas : ∀ k : ℤ, MeasurableSet (dyadicLayer M u' k) := fun k ↦ by
    rw [dyadicLayer_def]
    exact hM.inter ((hu'_meas measurableSet_Ioi).inter (hu'_meas measurableSet_Iic))
  have hsum_F : (∑' k : ℤ, ∫⁻ x in dyadicLayer M u k, F x ∂μHE[n]) ≤
      gagliardoEnergy n M s p u := by
    calc (∑' k : ℤ, ∫⁻ x in dyadicLayer M u k, F x ∂μHE[n])
        = ∑' k : ℤ, ∫⁻ x in dyadicLayer M u' k, F x ∂μHE[n] :=
          tsum_congr fun k ↦ setLIntegral_congr (hD_ae k)
      _ = ∫⁻ x in ⋃ k : ℤ, dyadicLayer M u' k, F x ∂μHE[n] :=
          (lintegral_iUnion hD'_meas (dyadicLayer_pairwiseDisjoint _ _) F).symm
      _ ≤ ∫⁻ x in M, F x ∂μHE[n] :=
          lintegral_mono_set (iUnion_subset fun k ↦ dyadicLayer_subset _ _ k)
      _ = gagliardoEnergy n M s p u := (gagliardoEnergy_def _ _ _ _ _).symm
  have hshifted_le :
      (∑' i : ℤ, if a (i - 1) ≠ 0 then
          ENNReal.ofReal ((2 : ℝ) ^ (p * (i : ℝ))) * (a (i - 1)) ^ (-(s * p) / (n : ℝ)) * a i
        else 0) ≤ (C₀ * S) * gagliardoEnergy n M s p u := by
    calc _ = ∑' k : ℤ, d k * (∑' i : ℤ, if i ≤ k ∧ a (i - 1) ≠ 0 then
              ENNReal.ofReal ((2 : ℝ) ^ (p * (i : ℝ))) * (a (i - 1)) ^ (-(s * p) / (n : ℝ))
            else 0) := hlhs_eq
      _ ≤ ∑' k : ℤ, (C₀ * S) * ∫⁻ x in dyadicLayer M u k, F x ∂μHE[n] :=
          tsum_le_tsum hlayer_bound
      _ = (C₀ * S) * ∑' k : ℤ, ∫⁻ x in dyadicLayer M u k, F x ∂μHE[n] := ENNReal.tsum_mul_left
      _ ≤ (C₀ * S) * gagliardoEnergy n M s p u := mul_le_mul' le_rfl hsum_F
  obtain ⟨N₀, hN₀⟩ := pow_unbounded_of_one_lt (max K 1) one_lt_two
  have hK_le : ∀ᵐ x ∂(μHE[n].restrict M), u x ≤ (2 : ℝ) ^ (N₀ : ℤ) := by
    filter_upwards [hK] with x hx
    exact hx.trans ((le_max_left K 1).trans (hN₀.le.trans_eq (zpow_natCast (2 : ℝ) N₀).symm))
  have hzero : ∀ i ≥ (N₀ : ℤ), a i = 0 := fun i hi ↦
    dyadicSuperlevelMeasure_eq_zero_of_le hM hK_le hi
  obtain ⟨R₀, hR₀⟩ := hsupp.subset_ball (0 : EuclideanSpace ℝ (Fin (n + 1)))
  let R₁ : ℝ := max R₀ 1
  have hM_top : ∃ M_top < ⊤, ∀ i : ℤ, a i ≤ M_top := by
    refine ⟨μHE[n] (M ∩ Metric.ball 0 R₁), hfin R₁ (lt_of_lt_of_le zero_lt_one (le_max_right _ _)),
      fun i ↦ ?_⟩
    dsimp only [a]; rw [dyadicSuperlevelMeasure_def]
    refine measure_mono fun x hx ↦ ?_
    rw [mem_dyadicSuperlevel] at hx
    exact ⟨hx.1, ball_subset_ball (le_max_left R₀ 1)
      (hR₀ ⟨hx.1, (zpow_pos two_pos i).trans hx.2⟩)⟩
  have hprev := ENNReal.tsum_two_pow_mul_rpow_le_prev hs hp hsp hM_top
    (dyadicSuperlevelMeasure_antitone n M u) hzero
  exact hprev.trans ((mul_le_mul' le_rfl hshifted_le).trans_eq (mul_assoc _ _ _).symm)

/-- **Critical-exponent `L^{p^*}(M)` integral bound from lower `n`-dimensional density**: for
`s > 0`, `p > 0`, `s * p < n`, and `c > 0`, there exists `C₁ ∈ (0, ∞)` depending only on
`n, s, p, c` such that for every measurable `M ⊆ EuclideanSpace ℝ (Fin (n + 1))` satisfying
`∀ x ∈ M, ∀ r > 0, ENNReal.ofReal (c * r ^ n) ≤ μHE[n] (M ∩ ball x r)` and local ball finiteness,
and every a.e.-measurable `u` on `M` with bounded support `M ∩ {u ≠ 0}`,
`∫⁻ x in M, ‖u x‖ₑ ^ p^* ∂μHE[n] ≤ C₁ * (gagliardoEnergy n M s p u) ^ (p^* / p)`. -/
theorem lintegral_rpow_fractionalSobolevExp_le_gagliardoEnergy_of_lowerDensity {n : ℕ} {c s p : ℝ}
    (hc : 0 < c) (hs : 0 < s) (hp : 0 < p) (hsp : s * p < (n : ℝ)) :
    ∃ C₁ : ℝ≥0∞, 0 < C₁ ∧ C₁ ≠ ⊤ ∧
      ∀ {M : Set (EuclideanSpace ℝ (Fin (n + 1)))},
        MeasurableSet M →
        (∀ x ∈ M, ∀ r > 0, ENNReal.ofReal (c * r ^ n) ≤ μHE[n] (M ∩ Metric.ball x r)) →
        (∀ R > 0, μHE[n] (M ∩ Metric.ball 0 R) < ⊤) →
        ∀ {u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ},
          AEMeasurable u (μHE[n].restrict M) →
          Bornology.IsBounded (M ∩ {x | u x ≠ 0}) →
          (∫⁻ x in M, ‖u x‖ₑ ^ Real.fractionalSobolevExp n s p ∂μHE[n]) ≤
            C₁ * (gagliardoEnergy n M s p u) ^ (Real.fractionalSobolevExp n s p / p) := by
  obtain ⟨C, hC_pos, hC_top, hC⟩ :=
    tsum_dyadicSuperlevelMeasure_le_gagliardoEnergy_of_lowerDensity (n := n) hc hs hp hsp
  set q : ℝ := Real.fractionalSobolevExp n s p
  have hsp_pos : 0 < s * p := mul_pos hs hp
  have hn_sub_pos : 0 < (n : ℝ) - s * p := sub_pos.mpr hsp
  have hn_pos : (0 : ℝ) < n := by linarith
  have hq_pos : 0 < q := by
    dsimp only [q]; rw [Real.fractionalSobolevExp_def]; exact div_pos (mul_pos hn_pos hp) hn_sub_pos
  have hqp_eq : q / p = (n : ℝ) / ((n : ℝ) - s * p) := by
    dsimp only [q]; rw [Real.fractionalSobolevExp_def]; field_simp [hp.ne', hn_sub_pos.ne']
  have hqp_ge1 : 1 ≤ q / p := by
    rw [hqp_eq, one_le_div hn_sub_pos]; linarith
  have hqp_pos : 0 < q / p := zero_lt_one.trans_le hqp_ge1
  let C₁ : ℝ≥0∞ := (2 : ℝ≥0∞) ^ q * C ^ (q / p)
  have hC₁_pos : 0 < C₁ := ENNReal.mul_pos
    (ENNReal.rpow_pos two_pos ENNReal.ofNat_ne_top).ne'
    (ENNReal.rpow_pos hC_pos hC_top).ne'
  have hC₁_top : C₁ ≠ ⊤ := ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_ne_zero two_ne_zero ENNReal.ofNat_ne_top)
    (ENNReal.rpow_ne_top_of_ne_zero hC_pos.ne' hC_top)
  refine ⟨C₁, hC₁_pos, hC₁_top, fun {M} hM hreg hfin {u} hu hsupp ↦ ?_⟩
  let v : ℕ → EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun m x ↦ min |u x| (m : ℝ)
  have hv_bound (m : ℕ) :
      (∫⁻ x in M, (ENNReal.ofReal (v m x)) ^ q ∂μHE[n]) ≤
        C₁ * (gagliardoEnergy n M s p u) ^ (q / p) := by
    have hvm_meas : AEMeasurable (v m) (μHE[n].restrict M) :=
      (continuous_abs.measurable.comp_aemeasurable hu).min aemeasurable_const
    have hvm_le : ∃ K : ℝ, ∀ᵐ x ∂(μHE[n].restrict M), v m x ≤ K :=
      ⟨(m : ℝ), Eventually.of_forall fun x ↦ min_le_right _ _⟩
    have hvm_supp : Bornology.IsBounded (M ∩ {x | 0 < v m x}) :=
      hsupp.subset fun x ⟨hxM, hpos⟩ ↦ ⟨hxM, fun hu0 ↦ by simp [v, hu0] at hpos⟩
    obtain ⟨w, hw_meas, hnull⟩ := ae_eq_measurable_of_restrict hM hvm_meas
    let wPos : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun x ↦ max 0 (w x)
    have hwPos_meas : Measurable wPos := measurable_const.max hw_meas
    have hvm_ae_w : v m =ᵐ[μHE[n].restrict M] wPos := by
      rw [EventuallyEq, ae_iff, Measure.restrict_apply' hM]
      refine measure_mono_null (t := {x ∈ M | v m x ≠ w x}) (fun x ⟨hx_ne, hxM⟩ ↦ ?_) hnull
      refine ⟨hxM, fun h ↦ hx_ne ?_⟩
      have hnn : 0 ≤ v m x := le_min (abs_nonneg _) (Nat.cast_nonneg m)
      simp [wPos, ← h, max_eq_right hnn]
    have hlhs_w : (∫⁻ x in M, (ENNReal.ofReal (v m x)) ^ q ∂μHE[n]) =
        ∫⁻ x in {x ∈ M | 0 < wPos x}, (ENNReal.ofReal (wPos x)) ^ q ∂μHE[n] := by
      rw [lintegral_congr_ae (hvm_ae_w.mono fun x hx ↦ by rw [hx])]
      have hsplit : M = {x ∈ M | 0 < wPos x} ∪ {x ∈ M | wPos x ≤ 0} := by
        ext x; simp only [mem_union, mem_sep_iff]; exact ⟨fun hx ↦ (lt_or_ge 0 (wPos x)).imp
          (fun h ↦ ⟨hx, h⟩) (fun h ↦ ⟨hx, h⟩), fun h ↦ h.elim And.left And.left⟩
      have hdisj : Disjoint {x ∈ M | 0 < wPos x} {x ∈ M | wPos x ≤ 0} :=
        Set.disjoint_left.mpr fun x hx1 hx2 ↦ not_lt_of_ge hx2.2 hx1.2
      have hm1 : MeasurableSet {x ∈ M | 0 < wPos x} := hM.inter (hwPos_meas measurableSet_Ioi)
      have hm2 : MeasurableSet {x ∈ M | wPos x ≤ 0} := hM.inter (hwPos_meas measurableSet_Iic)
      conv_lhs => rw [hsplit]
      rw [lintegral_union hm2 hdisj]
      have hz : ∫⁻ x in {x ∈ M | wPos x ≤ 0}, (ENNReal.ofReal (wPos x)) ^ q ∂μHE[n] = 0 := by
        refine (setLIntegral_congr_fun hm2 fun x hx ↦ ?_).trans lintegral_zero
        rw [ENNReal.ofReal_of_nonpos hx.2, ENNReal.zero_rpow_of_pos hq_pos]
      rw [hz, add_zero]
    have hD_meas (i : ℤ) : MeasurableSet (dyadicLayer M wPos i) := by
      rw [dyadicLayer_def]
      exact hM.inter ((hwPos_meas measurableSet_Ioi).inter (hwPos_meas measurableSet_Iic))
    have hD_ae (i : ℤ) : dyadicLayer M wPos i =ᵐ[μHE[n]] dyadicLayer M (v m) i := by
      have hnull' : μHE[n] {x ∈ M | wPos x ≠ v m x} = 0 := by
        rw [EventuallyEq, ae_iff, Measure.restrict_apply' hM] at hvm_ae_w
        exact measure_mono_null (t := {x | ¬ v m x = wPos x} ∩ M)
          (fun x ⟨hxM, hne⟩ ↦ ⟨hne.symm, hxM⟩) hvm_ae_w
      rw [ae_eq_set]
      constructor
      · refine measure_mono_null (fun x ⟨hx1, hx2⟩ ↦ ?_) hnull'
        rw [mem_dyadicLayer] at hx1 hx2
        exact ⟨hx1.1, fun heq ↦ hx2 ⟨hx1.1, heq ▸ hx1.2⟩⟩
      · refine measure_mono_null (fun x ⟨hx1, hx2⟩ ↦ ?_) hnull'
        rw [mem_dyadicLayer] at hx1 hx2
        exact ⟨hx1.1, fun heq ↦ hx2 ⟨hx1.1, heq.symm ▸ hx1.2⟩⟩
    have hlayer_q (i : ℤ) :
        (∫⁻ x in dyadicLayer M wPos i, (ENNReal.ofReal (wPos x)) ^ q ∂μHE[n]) ≤
          (2 : ℝ≥0∞) ^ q *
            ((ENNReal.ofReal ((2 : ℝ) ^ (p * (i : ℝ))) *
              (dyadicSuperlevelMeasure n M (v m) i) ^ (((n : ℝ) - s * p) / (n : ℝ))) ^
                (q / p)) := by
      have hpt : ∀ x ∈ dyadicLayer M wPos i,
          (ENNReal.ofReal (wPos x)) ^ q ≤ (2 : ℝ≥0∞) ^ q * (2 : ℝ≥0∞) ^ (q * (i : ℝ)) := by
        intro x hx
        rw [mem_dyadicLayer] at hx
        have hle2 : wPos x ≤ 2 * (2 : ℝ) ^ i := by
          calc wPos x ≤ (2 : ℝ) ^ (i + 1) := hx.2.2
            _ = (2 : ℝ) ^ i * 2 := zpow_add_one₀ two_ne_zero i
            _ = 2 * (2 : ℝ) ^ i := mul_comm _ _
        calc (ENNReal.ofReal (wPos x)) ^ q
            ≤ (ENNReal.ofReal (2 * (2 : ℝ) ^ i)) ^ q :=
              ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hle2) hq_pos.le
          _ = (2 : ℝ≥0∞) ^ q * (2 : ℝ≥0∞) ^ (q * (i : ℝ)) := by
              rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat,
                ENNReal.mul_rpow_of_nonneg _ _ hq_pos.le, ← Real.rpow_intCast (2 : ℝ) i,
                ← ENNReal.ofReal_rpow_of_pos two_pos, ENNReal.ofReal_ofNat, ← ENNReal.rpow_mul,
                mul_comm (i : ℝ) q]
      have h1 : (∫⁻ x in dyadicLayer M wPos i, (ENNReal.ofReal (wPos x)) ^ q ∂μHE[n]) ≤
          ((2 : ℝ≥0∞) ^ q * (2 : ℝ≥0∞) ^ (q * (i : ℝ))) * dyadicSuperlevelMeasure n M (v m) i := by
        calc (∫⁻ x in dyadicLayer M wPos i, (ENNReal.ofReal (wPos x)) ^ q ∂μHE[n])
            ≤ ∫⁻ _ in dyadicLayer M wPos i,
                (2 : ℝ≥0∞) ^ q * (2 : ℝ≥0∞) ^ (q * (i : ℝ)) ∂μHE[n] :=
              setLIntegral_mono' (hD_meas i) hpt
          _ = ((2 : ℝ≥0∞) ^ q * (2 : ℝ≥0∞) ^ (q * (i : ℝ))) * μHE[n] (dyadicLayer M wPos i) :=
              setLIntegral_const _ _
          _ = ((2 : ℝ≥0∞) ^ q * (2 : ℝ≥0∞) ^ (q * (i : ℝ))) *
                dyadicLayerMeasure n M (v m) i := by
              rw [measure_congr (hD_ae i), dyadicLayerMeasure_def]
          _ ≤ ((2 : ℝ≥0∞) ^ q * (2 : ℝ≥0∞) ^ (q * (i : ℝ))) *
                dyadicSuperlevelMeasure n M (v m) i :=
              mul_le_mul' le_rfl (dyadicLayerMeasure_le_dyadicSuperlevelMeasure n M (v m) i)
      refine h1.trans_eq ?_
      rw [mul_assoc]
      congr 1
      rw [ofReal_two_rpow_mul, ENNReal.mul_rpow_of_nonneg _ _ hqp_pos.le,
        ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
      have hexp1 : p * (i : ℝ) * (q / p) = q * (i : ℝ) := by field_simp [hp.ne']
      have hexp2 : ((n : ℝ) - s * p) / (n : ℝ) * (q / p) = 1 := by
        rw [hqp_eq]; field_simp [hn_pos.ne', hn_sub_pos.ne']
      rw [hexp1, hexp2, ENNReal.rpow_one]
    calc (∫⁻ x in M, (ENNReal.ofReal (v m x)) ^ q ∂μHE[n])
        = ∫⁻ x in ⋃ i : ℤ, dyadicLayer M wPos i, (ENNReal.ofReal (wPos x)) ^ q ∂μHE[n] := by
          rw [hlhs_w, iUnion_dyadicLayer_eq_pos]
      _ = ∑' i : ℤ, ∫⁻ x in dyadicLayer M wPos i, (ENNReal.ofReal (wPos x)) ^ q ∂μHE[n] :=
          lintegral_iUnion hD_meas (dyadicLayer_pairwiseDisjoint _ _) _
      _ ≤ ∑' i : ℤ, (2 : ℝ≥0∞) ^ q *
            ((ENNReal.ofReal ((2 : ℝ) ^ (p * (i : ℝ))) *
              (dyadicSuperlevelMeasure n M (v m) i) ^ (((n : ℝ) - s * p) / (n : ℝ))) ^
                (q / p)) :=
          tsum_le_tsum hlayer_q
      _ = (2 : ℝ≥0∞) ^ q * ∑' i : ℤ,
            ((ENNReal.ofReal ((2 : ℝ) ^ (p * (i : ℝ))) *
              (dyadicSuperlevelMeasure n M (v m) i) ^ (((n : ℝ) - s * p) / (n : ℝ))) ^
                (q / p)) :=
          ENNReal.tsum_mul_left
      _ ≤ (2 : ℝ≥0∞) ^ q *
            (∑' i : ℤ, ENNReal.ofReal ((2 : ℝ) ^ (p * (i : ℝ))) *
              (dyadicSuperlevelMeasure n M (v m) i) ^ (((n : ℝ) - s * p) / (n : ℝ))) ^
                (q / p) :=
          mul_le_mul' le_rfl (ENNReal.tsum_rpow_le_rpow_tsum _ hqp_ge1)
      _ ≤ (2 : ℝ≥0∞) ^ q * (C * gagliardoEnergy n M s p (v m)) ^ (q / p) :=
          mul_le_mul' le_rfl (ENNReal.rpow_le_rpow
            (hC hM hreg hfin hvm_meas hvm_le hvm_supp) hqp_pos.le)
      _ ≤ (2 : ℝ≥0∞) ^ q * (C * gagliardoEnergy n M s p u) ^ (q / p) :=
          mul_le_mul' le_rfl (ENNReal.rpow_le_rpow
            (mul_le_mul' le_rfl (gagliardoEnergy_min_abs_le hp.le u m)) hqp_pos.le)
      _ = C₁ * (gagliardoEnergy n M s p u) ^ (q / p) := by
          dsimp only [C₁]
          rw [ENNReal.mul_rpow_of_nonneg _ _ hqp_pos.le, mul_assoc]
  have hmono : Monotone fun m : ℕ ↦ fun x ↦ (ENNReal.ofReal (v m x)) ^ q := by
    intro m₁ m₂ hm x
    exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal
      (min_le_min_left |u x| (Nat.cast_le.mpr hm))) hq_pos.le
  have hsup : ∀ x, (⨆ m : ℕ, (ENNReal.ofReal (v m x)) ^ q) = ‖u x‖ₑ ^ q := by
    intro x
    obtain ⟨m₀, hm₀⟩ := exists_nat_ge |u x|
    refine le_antisymm (iSup_le fun m ↦ ?_) ?_
    · rw [Real.eNorm_eq_ofReal_abs]
      exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (min_le_left _ _)) hq_pos.le
    · refine le_iSup_of_le m₀ ?_
      rw [Real.eNorm_eq_ofReal_abs]
      simp [v, min_eq_left hm₀]
  calc (∫⁻ x in M, ‖u x‖ₑ ^ q ∂μHE[n])
      = ∫⁻ x in M, (⨆ m : ℕ, (ENNReal.ofReal (v m x)) ^ q) ∂μHE[n] :=
        lintegral_congr fun x ↦ (hsup x).symm
    _ = ⨆ m : ℕ, ∫⁻ x in M, (ENNReal.ofReal (v m x)) ^ q ∂μHE[n] :=
        lintegral_iSup' (fun m ↦ (((continuous_abs.measurable.comp_aemeasurable hu).min
          aemeasurable_const).ennreal_ofReal).pow_const q)
          (ae_of_all _ fun x m₁ m₂ hm ↦ hmono hm x)
    _ ≤ C₁ * (gagliardoEnergy n M s p u) ^ (q / p) := iSup_le hv_bound

/-- **Fractional Sobolev inequality on lower Hausdorff-regular hypersurfaces**
(Brezis; Cabré--Cozzi 2019, *Duke Math. J.* 168(11), Proposition 5.2):
for `s > 0`, `p > 0`, `s * p < n`, and `c > 0`, there exists `C > 0` depending only on `n, s, p, c`
such that for every measurable `M ⊆ EuclideanSpace ℝ (Fin (n + 1))` satisfying
`∀ x ∈ M, ∀ r > 0, ENNReal.ofReal (c * r ^ n) ≤ μHE[n] (M ∩ ball x r)` and
`∀ R > 0, μHE[n] (M ∩ ball 0 R) < ⊤`, and every `μHE[n].restrict M`-a.e. measurable `u` with
bounded support `M ∩ {u ≠ 0}`,
`eLpNorm u (ENNReal.ofReal (Real.fractionalSobolevExp n s p)) (μHE[n].restrict M)`
is bounded above by `ENNReal.ofReal C * gagliardoSeminorm n M s p u`. -/
theorem eLpNorm_le_gagliardoSeminorm_of_lowerDensity {n : ℕ} {c s p : ℝ}
    (hc : 0 < c) (hs : 0 < s) (hp : 0 < p) (hsp : s * p < (n : ℝ)) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {M : Set (EuclideanSpace ℝ (Fin (n + 1)))},
        MeasurableSet M →
        (∀ x ∈ M, ∀ r > 0, ENNReal.ofReal (c * r ^ n) ≤ μHE[n] (M ∩ Metric.ball x r)) →
        (∀ R > 0, μHE[n] (M ∩ Metric.ball 0 R) < ⊤) →
        ∀ {u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ},
          AEMeasurable u (μHE[n].restrict M) →
          Bornology.IsBounded (M ∩ {x | u x ≠ 0}) →
          eLpNorm u (ENNReal.ofReal (Real.fractionalSobolevExp n s p)) (μHE[n].restrict M) ≤
            ENNReal.ofReal C * gagliardoSeminorm n M s p u := by
  obtain ⟨C₁, hC₁_pos, hC₁_top, hC₁⟩ :=
    lintegral_rpow_fractionalSobolevExp_le_gagliardoEnergy_of_lowerDensity (n := n) hc hs hp hsp
  set q : ℝ := Real.fractionalSobolevExp n s p
  have hn_sub_pos : 0 < (n : ℝ) - s * p := sub_pos.mpr hsp
  have hn_pos : (0 : ℝ) < n := by linarith [mul_pos hs hp]
  have hq_pos : 0 < q := by
    dsimp only [q]; rw [Real.fractionalSobolevExp_def]; exact div_pos (mul_pos hn_pos hp) hn_sub_pos
  let C_enn : ℝ≥0∞ := C₁ ^ (1 / q)
  have hC_pos : 0 < C_enn := ENNReal.rpow_pos hC₁_pos hC₁_top
  have hC_top : C_enn ≠ ⊤ := ENNReal.rpow_ne_top_of_ne_zero hC₁_pos.ne' hC₁_top
  refine ⟨C_enn.toReal, ENNReal.toReal_pos hC_pos.ne' hC_top,
    fun {M} hM hreg hfin {u} hu hsupp ↦ ?_⟩
  rw [ENNReal.ofReal_toReal hC_top,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hq_pos).ne'
      ENNReal.ofReal_ne_top hu.aestronglyMeasurable,
    ENNReal.toReal_ofReal hq_pos.le, gagliardoSeminorm_def]
  have h1 := ENNReal.rpow_le_rpow (hC₁ hM hreg hfin hu hsupp) (one_div_nonneg.mpr hq_pos.le)
  refine h1.trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hq_pos.le), ← ENNReal.rpow_mul]
  congr 2
  field_simp [hp.ne', hq_pos.ne']

/-- Compact-support specialization of `eLpNorm_le_gagliardoSeminorm_of_lowerDensity` (covering in
particular `u ∈ C_c^∞(ℝ^{n+1})`). -/
theorem eLpNorm_le_gagliardoSeminorm_of_hasCompactSupport {n : ℕ} {c s p : ℝ}
    (hc : 0 < c) (hs : 0 < s) (hp : 0 < p) (hsp : s * p < (n : ℝ)) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {M : Set (EuclideanSpace ℝ (Fin (n + 1)))},
        MeasurableSet M →
        (∀ x ∈ M, ∀ r > 0, ENNReal.ofReal (c * r ^ n) ≤ μHE[n] (M ∩ Metric.ball x r)) →
        (∀ R > 0, μHE[n] (M ∩ Metric.ball 0 R) < ⊤) →
        ∀ {u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ},
          AEMeasurable u (μHE[n].restrict M) →
          HasCompactSupport u →
          eLpNorm u (ENNReal.ofReal (Real.fractionalSobolevExp n s p)) (μHE[n].restrict M) ≤
            ENNReal.ofReal C * gagliardoSeminorm n M s p u := by
  obtain ⟨C, hC_pos, hC⟩ := eLpNorm_le_gagliardoSeminorm_of_lowerDensity (n := n) hc hs hp hsp
  refine ⟨C, hC_pos, fun {M} hM hreg hfin {u} hu huc ↦ hC hM hreg hfin hu ?_⟩
  exact huc.isCompact.isBounded.subset fun x hx ↦ subset_tsupport u hx.2

end FractionalSobolev

/-! ### 2. Sharpness on compact hypersurfaces -/

section Sharpness

/-- **Sharpness on compact hypersurfaces**: on the unit circle
`M = frontier (ball (0 : EuclideanSpace ℝ (Fin 2)) 1)`, the constant function `u = 1` is smooth and
compactly supported on `M` with `gagliardoSeminorm 1 M (1 / 2) 1 u = 0`, whereas its critical
`L^{p^*}(M)` norm (`p^* = 2`) is `(2 * π) ^ (1 / 2) > 0`; thus global lower density for *all*
radii `r > 0` cannot hold on bounded hypersurfaces, and no pure seminorm Sobolev inequality holds
for constant functions on compact hypersurfaces. -/
theorem not_eLpNorm_le_gagliardoSeminorm_const_one_sphere :
    let M : Set (EuclideanSpace ℝ (Fin 2)) := frontier (Metric.ball 0 1)
    let u : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 1
    gagliardoSeminorm 1 M (1 / 2) 1 u = 0 ∧
      0 < eLpNorm u (ENNReal.ofReal (Real.fractionalSobolevExp 1 (1 / 2) 1))
        (μHE[1].restrict M) ∧
      ∀ C : ℝ, ¬ (eLpNorm u (ENNReal.ofReal (Real.fractionalSobolevExp 1 (1 / 2) 1))
        (μHE[1].restrict M) ≤ ENNReal.ofReal C * gagliardoSeminorm 1 M (1 / 2) 1 u) := by
  intro M u
  have hsem : gagliardoSeminorm 1 M (1 / 2) 1 u = 0 := by
    rw [gagliardoSeminorm_def, gagliardoEnergy_const one_pos 1,
      ENNReal.zero_rpow_of_pos (by norm_num)]
  have hexp : Real.fractionalSobolevExp 1 (1 / 2) 1 = 2 := by
    rw [Real.fractionalSobolevExp_def]; norm_num
  have hmeas_M : μHE[1] M = ENNReal.ofReal (2 * Real.pi) :=
    Convex.perimeter_eq_euclideanHausdorffMeasure_frontier_ball_euclideanFinTwo.2.1
  have hpos : 0 < eLpNorm u (ENNReal.ofReal (Real.fractionalSobolevExp 1 (1 / 2) 1))
      (μHE[1].restrict M) := by
    rw [hexp, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simp) ENNReal.ofReal_ne_top
      aestronglyMeasurable_const]
    simp only [ENNReal.toReal_ofReal zero_le_two, eNorm_one, ENNReal.one_rpow,
      setLIntegral_const, one_mul, hmeas_M]
    exact ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr (by positivity)) ENNReal.ofReal_ne_top
  refine ⟨hsem, hpos, fun C hle ↦ ?_⟩
  rw [hsem, mul_zero] at hle
  exact not_lt_of_ge hle hpos

end Sharpness

end MeasureTheory

end
