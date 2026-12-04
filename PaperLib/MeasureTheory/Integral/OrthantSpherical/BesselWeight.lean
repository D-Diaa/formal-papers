module

public import PaperLib.MeasureTheory.Integral.OrthantSpherical.CornerSetup
public import Mathlib.MeasureTheory.Integral.Bochner.Set

import PaperLib.MeasureTheory.Integral.OrthantSpherical.RadialCorner
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Weighted Bessel-Decay Radial Integral Inequalities

This module proves the normalized and `R`-scaled weighted Bessel-decay radial integral
inequalities on open positive-orthant annuli `{x ∈ (0, ∞)^N | R / 2 < |x|² < 2 R}` for every
dimension `N = n + 1 ≥ 1` and every multi-index `α : Fin (n + 1) → ℝ` with `∀ j, -1 < α j`.

The proof decomposes the annulus into the pairwise-disjoint measurable pieces indexed by proper
subsets `s ⊊ Fin (n + 1)` specifying which coordinates satisfy
`x_j < (max (2^(n+1)) (a_j))⁻¹`, applies
`PaperLib.MeasureTheory.lintegral_finsetCornerSet_le` on each piece, and transports to arbitrary
`R > 0` by Euclidean dilation `x ↦ √R • x`.

## Main results

* `PaperLib.MeasureTheory.lintegral_radialAnnulus_besselWeight_le`: normalized `ENNReal`
  (`lintegral`) estimate on `radialAnnulus (n + 1) (1 / 2) 2`.
* `PaperLib.MeasureTheory.lintegral_radialAnnulus_besselWeight_scaled_le`: `R`-scaled `ENNReal`
  estimate on `radialAnnulus (n + 1) (R / 2) (2 * R)`.
* `PaperLib.MeasureTheory.integral_radialAnnulus_besselWeight_le`: normalized Bochner `integral`
  estimate with automatic `IntegrableOn`.
* `PaperLib.MeasureTheory.integral_radialAnnulus_besselWeight_scaled_le`: `R`-scaled Bochner
  `integral` estimate with automatic `IntegrableOn`.

## References

* L. E. Blumenson, *A Derivation of n-Dimensional Spherical Coordinates*,
  Amer. Math. Monthly 67 (1960), 63–66, `doi:10.2307/2308932`.
* E. M. Stein and G. Weiss, *Introduction to Fourier Analysis on Euclidean Spaces*,
  Princeton University Press, 1971, `doi:10.1515/9781400883899`.
* P. Mattila, *Geometry of Sets and Measures in Euclidean Spaces*,
  Cambridge University Press, 1995, `doi:10.1017/cbo9780511623813`.
* H. Federer, *Geometric Measure Theory*, Springer-Verlag, 1996,
  `doi:10.1007/978-3-642-62010-2`.
-/

public section

open scoped ENNReal Real Topology
open Set Real MeasureTheory

namespace PaperLib.MeasureTheory

private lemma prod_le_prod_real' {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s' ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      have hf' : ∀ i ∈ s', 0 ≤ f i := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      exact mul_le_mul (hfg a (Finset.mem_insert_self a s'))
        (ih hf' fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi))
        (Finset.prod_nonneg hf') (le_trans (hf a (Finset.mem_insert_self a s'))
          (hfg a (Finset.mem_insert_self a s')))

private lemma besselWeight_small_bound {n : ℕ} {a x α : ℝ} (ha : 0 ≤ a) (hx : 0 < x)
    (hxc : x < (max ((2 : ℝ) ^ (n + 1)) a)⁻¹) :
    (1 + a * x) ^ (-α) * x ^ α ≤ (2 : ℝ) ^ |α| * x ^ α := by
  have hmax : 0 < max ((2 : ℝ) ^ (n + 1)) a := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hax : a * x ≤ 1 := by
    calc
      a * x ≤ max ((2 : ℝ) ^ (n + 1)) a * (max ((2 : ℝ) ^ (n + 1)) a)⁻¹ :=
        mul_le_mul (le_max_right _ _) hxc.le hx.le hmax.le
      _ = 1 := mul_inv_cancel₀ hmax.ne'
  have h12 : (1 : ℝ) ≤ 1 + a * x ∧ 1 + a * x ≤ 2 := ⟨by linarith [mul_nonneg ha hx.le], by linarith⟩
  have hpow : (1 + a * x) ^ (-α) ≤ (2 : ℝ) ^ |α| := by
    by_cases hα : 0 ≤ α
    · rw [abs_of_nonneg hα]
      calc (1 + a * x) ^ (-α) ≤ (1 : ℝ) ^ (-α) :=
            Real.rpow_le_rpow_of_nonpos zero_lt_one h12.1 (by linarith)
        _ = 1 := Real.one_rpow _
        _ ≤ (2 : ℝ) ^ α := Real.one_le_rpow (by norm_num) hα
    · push Not at hα
      rw [abs_of_neg hα]
      exact Real.rpow_le_rpow (by linarith) h12.2 (by linarith)
  exact mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hx.le α)

private lemma besselWeight_thresh_bound {n : ℕ} {a α : ℝ} (ha : 0 ≤ a) :
    ((max ((2 : ℝ) ^ (n + 1)) a)⁻¹) ^ (α + 1) ≤
      ((2 : ℝ) ^ (n + 1)) ^ |α| * (1 + a) ^ (-α) := by
  set M := max ((2 : ℝ) ^ (n + 1)) a
  have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ (n + 1) := by
    calc (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ (n + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hM1 : (1 : ℝ) ≤ M := le_trans (by linarith) (le_max_left _ _)
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM1
  have h1 : (M⁻¹) ^ (α + 1) ≤ M ^ (-α) := by
    rw [Real.inv_rpow hM_pos.le, ← Real.rpow_neg hM_pos.le]
    exact Real.rpow_le_rpow_of_exponent_le hM1 (by linarith)
  refine le_trans h1 ?_
  by_cases hα0 : 0 ≤ α
  · rw [abs_of_nonneg hα0]
    have hlo : (1 + a) / 2 ≤ M := by linarith [hM1, le_max_right ((2 : ℝ) ^ (n + 1)) a]
    have h := Real.rpow_le_rpow_of_nonpos (by positivity) hlo (by linarith : -α ≤ 0)
    rw [Real.div_rpow (by linarith) two_pos.le, div_eq_mul_inv,
      ← Real.rpow_neg two_pos.le, neg_neg] at h
    calc
      M ^ (-α) ≤ (1 + a) ^ (-α) * (2 : ℝ) ^ α := h
      _ ≤ (1 + a) ^ (-α) * ((2 : ℝ) ^ (n + 1)) ^ α :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow two_pos.le h2 hα0)
            (Real.rpow_nonneg (by linarith) _)
      _ = ((2 : ℝ) ^ (n + 1)) ^ α * (1 + a) ^ (-α) := by ring
  · push Not at hα0
    rw [abs_of_neg hα0]
    have hhi : M ≤ (2 : ℝ) ^ (n + 1) * (1 + a) :=
      max_le (le_mul_of_one_le_right (by positivity) (by linarith))
        (le_trans (by linarith) (le_mul_of_one_le_left (by linarith) (by linarith)))
    calc
      M ^ (-α) ≤ ((2 : ℝ) ^ (n + 1) * (1 + a)) ^ (-α) :=
        Real.rpow_le_rpow hM_pos.le hhi (by linarith)
      _ = ((2 : ℝ) ^ (n + 1)) ^ (-α) * (1 + a) ^ (-α) :=
          Real.mul_rpow (by positivity) (by linarith)

private lemma besselWeight_large_bound {n : ℕ} {a x α : ℝ} (ha : 0 ≤ a) (hx : 0 < x)
    (hx_lt : x < Real.sqrt 2) (hxc : (max ((2 : ℝ) ^ (n + 1)) a)⁻¹ ≤ x) :
    (1 + a * x) ^ (-α) * x ^ α ≤ ((2 : ℝ) ^ (n + 1) + 1) ^ |α| * (1 + a) ^ (-α) := by
  have heq : (1 + a * x) ^ (-α) * x ^ α = (x⁻¹ + a) ^ (-α) := by
    have h1 : x⁻¹ + a = (1 + a * x) * x⁻¹ := by field_simp [hx.ne']
    rw [h1, Real.mul_rpow (by positivity) (inv_pos.mpr hx).le, Real.inv_rpow hx.le,
      ← Real.rpow_neg hx.le, neg_neg]
  rw [heq]
  have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ (n + 1) := by
    calc (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ (n + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hlo : (1 / Real.sqrt 2) * (1 + a) ≤ x⁻¹ + a := by
    have hinv : 1 / Real.sqrt 2 < x⁻¹ := by rw [one_div]; exact inv_strictAnti₀ hx hx_lt
    have hinv1 : (1 / Real.sqrt 2) ≤ 1 := by
      rw [div_le_one (Real.sqrt_pos.mpr (by norm_num)), Real.one_le_sqrt]; norm_num
    nlinarith
  have hhi : x⁻¹ + a ≤ ((2 : ℝ) ^ (n + 1) + 1) * (1 + a) := by
    have hM_pos : 0 < max ((2 : ℝ) ^ (n + 1)) a := lt_of_lt_of_le (by positivity) (le_max_left _ _)
    have hxinv : x⁻¹ ≤ max ((2 : ℝ) ^ (n + 1)) a := by
      rw [← inv_inv (max ((2 : ℝ) ^ (n + 1)) a)]
      exact inv_anti₀ (inv_pos.mpr hM_pos) hxc
    have hM_le : max ((2 : ℝ) ^ (n + 1)) a ≤ (2 : ℝ) ^ (n + 1) * (1 + a) :=
      max_le (le_mul_of_one_le_right (by positivity) (by linarith))
        (le_trans (by linarith) (le_mul_of_one_le_left (by linarith) (by linarith)))
    nlinarith
  by_cases hα0 : 0 ≤ α
  · rw [abs_of_nonneg hα0]
    have h := Real.rpow_le_rpow_of_nonpos (by positivity) hlo (by linarith : -α ≤ 0)
    rw [Real.mul_rpow (by positivity) (by linarith), one_div, Real.inv_rpow (by positivity),
      ← Real.rpow_neg (by positivity), neg_neg] at h
    have hsq : Real.sqrt 2 ≤ (2 : ℝ) ^ (n + 1) + 1 := by
      have : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
      linarith
    exact h.trans (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (by positivity) hsq hα0) (Real.rpow_nonneg (by linarith) _))
  · push Not at hα0
    rw [abs_of_neg hα0]
    calc
      (x⁻¹ + a) ^ (-α) ≤ (((2 : ℝ) ^ (n + 1) + 1) * (1 + a)) ^ (-α) :=
        Real.rpow_le_rpow (by positivity) hhi (by linarith)
      _ = ((2 : ℝ) ^ (n + 1) + 1) ^ (-α) * (1 + a) ^ (-α) :=
          Real.mul_rpow (by positivity) (by linarith)

private lemma besselWeight_piece_le {n : ℕ} {α a : Fin (n + 1) → ℝ} (ha : ∀ j, 0 ≤ a j)
    (s : Finset (Fin (n + 1))) {c : Fin (n + 1) → ℝ}
    (hc_def : ∀ j, c j = (max ((2 : ℝ) ^ (n + 1)) (a j))⁻¹)
    {C : ℝ} (hC_pos : 0 < C)
    (g : ℝ → ℝ≥0∞)
    (hcorner :
      ∫⁻ x in finsetCornerSet (n + 1) s (1 / 2) 2 c,
          g (∑ j, (x j) ^ 2) * ∏ j ∈ s, ENNReal.ofReal ((x j) ^ (α j)) ≤
        ENNReal.ofReal C * (∏ j ∈ s, ENNReal.ofReal ((c j) ^ (α j + 1))) *
          ∫⁻ u in Set.Ioo (1 / 2 : ℝ) 2, g u) :
    let piece := {x ∈ radialAnnulus (n + 1) (1 / 2) 2 |
      (∀ j ∈ s, x j < c j) ∧ (∀ j ∉ s, c j ≤ x j)}
    let M_fac := ∏ j : Fin (n + 1), (((2 : ℝ) ^ (n + 1) + 1) ^ |α j| * (2 : ℝ) ^ |α j|)
    ∫⁻ x in piece, g (∑ j, (x j) ^ 2) *
        ∏ j, ENNReal.ofReal ((1 + a j * x j) ^ (-α j) * (x j) ^ (α j)) ≤
      ENNReal.ofReal (C * M_fac) * (∏ j, ENNReal.ofReal ((1 + a j) ^ (-α j))) *
        ∫⁻ u in Set.Ioo (1 / 2 : ℝ) 2, g u := by
  classical
  intro piece M_fac
  have hsub : piece ⊆ finsetCornerSet (n + 1) s (1 / 2) 2 c := fun _ hx ↦ ⟨hx.1, hx.2.1⟩
  have hpm : MeasurableSet piece := by
    have h1 : MeasurableSet {x : Fin (n + 1) → ℝ | ∀ j ∈ s, x j < c j} := by
      rw [show {x : Fin (n + 1) → ℝ | ∀ j ∈ s, x j < c j} =
          ⋂ j ∈ s, {x | x j < c j} by ext; simp]
      exact MeasurableSet.biInter s.countable_toSet fun j _ ↦
        (isOpen_lt (continuous_apply j) continuous_const).measurableSet
    have h2 : MeasurableSet {x : Fin (n + 1) → ℝ | ∀ j ∉ s, c j ≤ x j} := by
      rw [show {x : Fin (n + 1) → ℝ | ∀ j ∉ s, c j ≤ x j} =
          ⋂ j ∈ (Finset.univ \ s), {x | c j ≤ x j} by ext; simp]
      exact MeasurableSet.biInter (Finset.univ \ s).countable_toSet fun j _ ↦
        (isClosed_le continuous_const (continuous_apply j)).measurableSet
    exact (measurableSet_radialAnnulus _ _ _).inter (h1.inter h2)
  set K1 : ℝ := ∏ j ∈ s, (2 : ℝ) ^ |α j|
  set K2 : ℝ := ∏ j ∈ Finset.univ \ s, ((2 : ℝ) ^ (n + 1) + 1) ^ |α j|
  set K3 : ℝ := ∏ j ∈ s, ((2 : ℝ) ^ (n + 1)) ^ |α j|
  have hsplit : (Finset.univ : Finset (Fin (n + 1))) = s ∪ (Finset.univ \ s) := by ext j; simp
  have hdisj : Disjoint s (Finset.univ \ s) := disjoint_sdiff_self_right
  have hpt : ∀ x ∈ piece,
      g (∑ j, (x j) ^ 2) *
        ∏ j, ENNReal.ofReal ((1 + a j * x j) ^ (-α j) * (x j) ^ (α j)) ≤
      ENNReal.ofReal (K1 * K2) *
        (∏ j ∈ Finset.univ \ s, ENNReal.ofReal ((1 + a j) ^ (-α j))) *
        (g (∑ j, (x j) ^ 2) * ∏ j ∈ s, ENNReal.ofReal ((x j) ^ (α j))) := by
    intro x hx
    have hx_sq : ∀ j, x j < Real.sqrt 2 := fun j ↦ by
      have hle : (x j) ^ 2 ≤ ∑ k, (x k) ^ 2 :=
        Finset.single_le_sum (fun k _ ↦ sq_nonneg (x k)) (Finset.mem_univ j)
      rw [← Real.sqrt_sq (hx.1.1 j).le]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) (lt_of_le_of_lt hle hx.1.2.2)
    have h1 : ∏ j ∈ s, ENNReal.ofReal ((1 + a j * x j) ^ (-α j) * (x j) ^ (α j)) ≤
        ENNReal.ofReal K1 * ∏ j ∈ s, ENNReal.ofReal ((x j) ^ (α j)) := by
      rw [ENNReal.ofReal_prod_of_nonneg (fun j _ ↦ by positivity), ← Finset.prod_mul_distrib]
      refine Finset.prod_le_prod fun j hj ↦ ?_
      rw [← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal
        (besselWeight_small_bound (ha j) (hx.1.1 j) (hc_def j ▸ hx.2.1 j hj))
    have h2 : ∏ j ∈ Finset.univ \ s,
          ENNReal.ofReal ((1 + a j * x j) ^ (-α j) * (x j) ^ (α j)) ≤
        ENNReal.ofReal K2 * ∏ j ∈ Finset.univ \ s, ENNReal.ofReal ((1 + a j) ^ (-α j)) := by
      rw [ENNReal.ofReal_prod_of_nonneg (fun j _ ↦ by positivity), ← Finset.prod_mul_distrib]
      refine Finset.prod_le_prod fun j hj ↦ ?_
      rw [← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal
        (besselWeight_large_bound (ha j) (hx.1.1 j) (hx_sq j)
          (hc_def j ▸ hx.2.2 j (Finset.mem_sdiff.mp hj).2))
    have hprod_split :
        ∏ j : Fin (n + 1), ENNReal.ofReal ((1 + a j * x j) ^ (-α j) * (x j) ^ (α j)) =
        (∏ j ∈ s, ENNReal.ofReal ((1 + a j * x j) ^ (-α j) * (x j) ^ (α j))) *
          ∏ j ∈ Finset.univ \ s, ENNReal.ofReal ((1 + a j * x j) ^ (-α j) * (x j) ^ (α j)) := by
      conv_lhs => rw [hsplit, Finset.prod_union hdisj]
    rw [hprod_split, ENNReal.ofReal_mul (Finset.prod_nonneg fun _ _ ↦ by positivity)]
    calc
      g (∑ j, (x j) ^ 2) *
          ((∏ j ∈ s, ENNReal.ofReal ((1 + a j * x j) ^ (-α j) * (x j) ^ (α j))) *
            ∏ j ∈ Finset.univ \ s, ENNReal.ofReal ((1 + a j * x j) ^ (-α j) * (x j) ^ (α j)))
        ≤ g (∑ j, (x j) ^ 2) *
            ((ENNReal.ofReal K1 * ∏ j ∈ s, ENNReal.ofReal ((x j) ^ (α j))) *
              (ENNReal.ofReal K2 *
                ∏ j ∈ Finset.univ \ s, ENNReal.ofReal ((1 + a j) ^ (-α j)))) := by gcongr
      _ = ENNReal.ofReal K1 * ENNReal.ofReal K2 *
            (∏ j ∈ Finset.univ \ s, ENNReal.ofReal ((1 + a j) ^ (-α j))) *
            (g (∑ j, (x j) ^ 2) * ∏ j ∈ s, ENNReal.ofReal ((x j) ^ (α j))) := by ring
  have hpiece_le :
      ∫⁻ x in piece, g (∑ j, (x j) ^ 2) *
          ∏ j, ENNReal.ofReal ((1 + a j * x j) ^ (-α j) * (x j) ^ (α j)) ≤
        ENNReal.ofReal (K1 * K2) *
          (∏ j ∈ Finset.univ \ s, ENNReal.ofReal ((1 + a j) ^ (-α j))) *
          ∫⁻ x in finsetCornerSet (n + 1) s (1 / 2) 2 c,
            g (∑ j, (x j) ^ 2) * ∏ j ∈ s, ENNReal.ofReal ((x j) ^ (α j)) := by
    have hne : ENNReal.ofReal (K1 * K2) *
        (∏ j ∈ Finset.univ \ s, ENNReal.ofReal ((1 + a j) ^ (-α j))) ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.prod_ne_top fun _ _ ↦ ENNReal.ofReal_ne_top)
    rw [← lintegral_const_mul' _ _ hne]
    exact (setLIntegral_mono' hpm hpt).trans (lintegral_mono_set hsub)
  have hc_bound : ∏ j ∈ s, ENNReal.ofReal ((c j) ^ (α j + 1)) ≤
      ENNReal.ofReal K3 * ∏ j ∈ s, ENNReal.ofReal ((1 + a j) ^ (-α j)) := by
    rw [ENNReal.ofReal_prod_of_nonneg (fun j _ ↦ by positivity), ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod fun j _ ↦ ?_
    rw [← ENNReal.ofReal_mul (by positivity), hc_def j]
    exact ENNReal.ofReal_le_ofReal (besselWeight_thresh_bound (ha j))
  have hK_le : K1 * K2 * K3 ≤ M_fac := by
    have hM_split : M_fac =
        (∏ j ∈ s, (((2 : ℝ) ^ (n + 1) + 1) ^ |α j| * (2 : ℝ) ^ |α j|)) *
          ∏ j ∈ Finset.univ \ s, (((2 : ℝ) ^ (n + 1) + 1) ^ |α j| * (2 : ℝ) ^ |α j|) := by
      dsimp only [M_fac]; conv_lhs => rw [hsplit, Finset.prod_union hdisj]
    have hA : K1 * K3 ≤ ∏ j ∈ s, (((2 : ℝ) ^ (n + 1) + 1) ^ |α j| * (2 : ℝ) ^ |α j|) := by
      dsimp only [K1, K3]; rw [← Finset.prod_mul_distrib]
      refine prod_le_prod_real' s (fun _ _ ↦ by positivity) fun j _ ↦ ?_
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (by positivity) (by linarith) (abs_nonneg _)) (by positivity)
    have hB : K2 ≤ ∏ j ∈ Finset.univ \ s, (((2 : ℝ) ^ (n + 1) + 1) ^ |α j| * (2 : ℝ) ^ |α j|) := by
      dsimp only [K2]
      refine prod_le_prod_real' _ (fun _ _ ↦ by positivity) fun j _ ↦
        le_mul_of_one_le_right (by positivity) (Real.one_le_rpow (by norm_num) (abs_nonneg _))
    rw [hM_split]
    calc K1 * K2 * K3 = (K1 * K3) * K2 := by ring
      _ ≤ _ := mul_le_mul hA hB (Finset.prod_nonneg fun _ _ ↦ by positivity)
          (Finset.prod_nonneg fun _ _ ↦ by positivity)
  have hrejoin :
      (∏ j ∈ Finset.univ \ s, ENNReal.ofReal ((1 + a j) ^ (-α j))) *
        (∏ j ∈ s, ENNReal.ofReal ((1 + a j) ^ (-α j))) =
      ∏ j : Fin (n + 1), ENNReal.ofReal ((1 + a j) ^ (-α j)) := by
    rw [mul_comm, ← Finset.prod_union hdisj]; conv_rhs => rw [hsplit]
  calc
    ∫⁻ x in piece, g (∑ j, (x j) ^ 2) *
        ∏ j, ENNReal.ofReal ((1 + a j * x j) ^ (-α j) * (x j) ^ (α j))
      ≤ ENNReal.ofReal (K1 * K2) *
          (∏ j ∈ Finset.univ \ s, ENNReal.ofReal ((1 + a j) ^ (-α j))) *
          (ENNReal.ofReal C * (∏ j ∈ s, ENNReal.ofReal ((c j) ^ (α j + 1))) *
            ∫⁻ u in Set.Ioo (1 / 2 : ℝ) 2, g u) := by
        refine hpiece_le.trans ?_; gcongr
    _ ≤ ENNReal.ofReal (K1 * K2) *
          (∏ j ∈ Finset.univ \ s, ENNReal.ofReal ((1 + a j) ^ (-α j))) *
          (ENNReal.ofReal C *
            (ENNReal.ofReal K3 * ∏ j ∈ s, ENNReal.ofReal ((1 + a j) ^ (-α j))) *
            ∫⁻ u in Set.Ioo (1 / 2 : ℝ) 2, g u) := by gcongr
    _ = ENNReal.ofReal (C * (K1 * K2 * K3)) *
          (∏ j, ENNReal.ofReal ((1 + a j) ^ (-α j))) *
          ∫⁻ u in Set.Ioo (1 / 2 : ℝ) 2, g u := by
        rw [ENNReal.ofReal_mul hC_pos.le,
          ENNReal.ofReal_mul (mul_nonneg (Finset.prod_nonneg fun _ _ ↦ by positivity)
            (Finset.prod_nonneg fun _ _ ↦ by positivity)), ← hrejoin]
        ring
    _ ≤ ENNReal.ofReal (C * M_fac) * (∏ j, ENNReal.ofReal ((1 + a j) ^ (-α j))) *
          ∫⁻ u in Set.Ioo (1 / 2 : ℝ) 2, g u := by
        gcongr

/-- Normalized weighted Bessel-decay radial integral bound (`R = 1`, all `N = n + 1 ≥ 1`,
all `α_j > -1`, `0 ≤ a_j`). -/
theorem lintegral_radialAnnulus_besselWeight_le (n : ℕ) {α : Fin (n + 1) → ℝ}
    (hα : ∀ j, -1 < α j) :
    ∃ C > 0, ∀ {a : Fin (n + 1) → ℝ}, (∀ j, 0 ≤ a j) →
      ∀ (g : ℝ → ℝ≥0∞), AEMeasurable g (volume.restrict (Set.Ioo (1 / 2 : ℝ) 2)) →
        ∫⁻ x in radialAnnulus (n + 1) (1 / 2) 2,
            g (∑ j, (x j) ^ 2) *
              ∏ j, ENNReal.ofReal ((1 + a j * x j) ^ (-α j) * (x j) ^ (α j)) ≤
          ENNReal.ofReal C * (∏ j, ENNReal.ofReal ((1 + a j) ^ (-α j))) *
            ∫⁻ u in Set.Ioo (1 / 2 : ℝ) 2, g u := by
  classical
  let properSets : Finset (Finset (Fin (n + 1))) :=
    Finset.univ.filter fun s : Finset (Fin (n + 1)) ↦ s ≠ Finset.univ
  have hchoose : ∀ s ∈ properSets,
      ∃ Cs > 0, ∀ {c : Fin (n + 1) → ℝ},
        (∀ j ∈ s, 0 < c j) → (∀ j ∈ s, c j ≤ (1 / 2 : ℝ) ^ (n + 1)) →
        ∀ (g : ℝ → ℝ≥0∞), AEMeasurable g (volume.restrict (Set.Ioo (1 / 2 : ℝ) 2)) →
          ∫⁻ x in finsetCornerSet (n + 1) s (1 / 2) 2 c,
              g (∑ j, (x j) ^ 2) * ∏ j ∈ s, ENNReal.ofReal ((x j) ^ (α j)) ≤
            ENNReal.ofReal Cs * (∏ j ∈ s, ENNReal.ofReal ((c j) ^ (α j + 1))) *
              ∫⁻ u in Set.Ioo (1 / 2 : ℝ) 2, g u := fun s hs ↦
    lintegral_finsetCornerSet_le s (Finset.mem_filter.mp hs).2 hα
  choose C_s hCs_pos hCs using hchoose
  set M_fac : ℝ := ∏ j : Fin (n + 1), (((2 : ℝ) ^ (n + 1) + 1) ^ |α j| * (2 : ℝ) ^ |α j|)
  have hM_pos : 0 < M_fac := Finset.prod_pos fun j _ ↦ by positivity
  set Ctot : ℝ := ∑ s ∈ properSets.attach, C_s s.1 s.2 * M_fac
  have hCtot_pos : 0 < Ctot := by
    refine Finset.sum_pos (fun s _ ↦ mul_pos (hCs_pos s.1 s.2) hM_pos) ?_
    have hne : (∅ : Finset (Fin (n + 1))) ≠ Finset.univ := fun h ↦ by
      have : (0 : Fin (n + 1)) ∈ (∅ : Finset (Fin (n + 1))) := h ▸ Finset.mem_univ 0
      exact Finset.notMem_empty _ this
    exact ⟨⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩⟩, Finset.mem_attach _ _⟩
  refine ⟨Ctot, hCtot_pos, fun {a} ha g hg ↦ ?_⟩
  let c : Fin (n + 1) → ℝ := fun j ↦ (max ((2 : ℝ) ^ (n + 1)) (a j))⁻¹
  have hc_pos : ∀ j, 0 < c j := fun j ↦
    inv_pos.mpr (lt_of_lt_of_le (by positivity) (le_max_left _ _))
  have hc_le : ∀ j, c j ≤ (1 / 2 : ℝ) ^ (n + 1) := fun j ↦ by
    rw [show (1 / 2 : ℝ) ^ (n + 1) = ((2 : ℝ) ^ (n + 1))⁻¹ by rw [one_div, inv_pow]]
    exact inv_anti₀ (by positivity) (le_max_left _ _)
  let piece : Finset (Fin (n + 1)) → Set (Fin (n + 1) → ℝ) := fun s ↦
    {x ∈ radialAnnulus (n + 1) (1 / 2) 2 | (∀ j ∈ s, x j < c j) ∧ (∀ j ∉ s, c j ≤ x j)}
  have hdisj_piece : Set.PairwiseDisjoint (properSets : Set (Finset (Fin (n + 1)))) piece := by
    intro s₁ _ s₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro x hx₁ hx₂
    apply hne
    ext j
    constructor
    · intro hj; by_contra hnj; linarith [hx₁.2.1 j hj, hx₂.2.2 j hnj]
    · intro hj; by_contra hnj; linarith [hx₂.2.1 j hj, hx₁.2.2 j hnj]
  have hpm : ∀ s ∈ properSets, MeasurableSet (piece s) := fun s _ ↦ by
    have h1 : MeasurableSet {x : Fin (n + 1) → ℝ | ∀ j ∈ s, x j < c j} := by
      rw [show {x : Fin (n + 1) → ℝ | ∀ j ∈ s, x j < c j} =
          ⋂ j ∈ s, {x | x j < c j} by ext; simp]
      exact MeasurableSet.biInter s.countable_toSet fun j _ ↦
        (isOpen_lt (continuous_apply j) continuous_const).measurableSet
    have h2 : MeasurableSet {x : Fin (n + 1) → ℝ | ∀ j ∉ s, c j ≤ x j} := by
      rw [show {x : Fin (n + 1) → ℝ | ∀ j ∉ s, c j ≤ x j} =
          ⋂ j ∈ (Finset.univ \ s), {x | c j ≤ x j} by ext; simp]
      exact MeasurableSet.biInter (Finset.univ \ s).countable_toSet fun j _ ↦
        (isClosed_le continuous_const (continuous_apply j)).measurableSet
    exact (measurableSet_radialAnnulus _ _ _).inter (h1.inter h2)
  have hcov : radialAnnulus (n + 1) (1 / 2) 2 ⊆ ⋃ s ∈ properSets, piece s := by
    intro x hx
    set s0 : Finset (Fin (n + 1)) := Finset.univ.filter fun j ↦ x j < c j
    have hs0_ne : s0 ≠ Finset.univ := fun hEq ↦ by
      have hmem : x ∈ radialCornerSet (n + 1) (n + 1) le_rfl (1 / 2) 2 c :=
        ⟨hx, fun j ↦ by
          have hj : j ∈ s0 := by rw [hEq]; exact Finset.mem_univ j
          exact (Finset.mem_filter.mp hj).2⟩
      rw [radialCornerSet_eq_empty_of_small n hc_le] at hmem; exact hmem
    refine Set.mem_iUnion₂.mpr ⟨s0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs0_ne⟩, hx,
      fun j hj ↦ (Finset.mem_filter.mp hj).2, fun j hj ↦ le_of_not_gt fun hlt ↦
        hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)⟩
  set F : (Fin (n + 1) → ℝ) → ℝ≥0∞ := fun x ↦
    g (∑ j, (x j) ^ 2) * ∏ j, ENNReal.ofReal ((1 + a j * x j) ^ (-α j) * (x j) ^ (α j))
  calc
    ∫⁻ x in radialAnnulus (n + 1) (1 / 2) 2, F x
      ≤ ∫⁻ x in ⋃ s ∈ properSets, piece s, F x := lintegral_mono_set hcov
    _ = ∑ s ∈ properSets, ∫⁻ x in piece s, F x :=
        lintegral_biUnion_finset hdisj_piece hpm F
    _ = ∑ s ∈ properSets.attach, ∫⁻ x in piece s.1, F x := (Finset.sum_attach _ _).symm
    _ ≤ ∑ s ∈ properSets.attach,
          ENNReal.ofReal (C_s s.1 s.2 * M_fac) *
            (∏ j, ENNReal.ofReal ((1 + a j) ^ (-α j))) *
            ∫⁻ u in Set.Ioo (1 / 2 : ℝ) 2, g u :=
        Finset.sum_le_sum fun s _ ↦ besselWeight_piece_le ha s.1 (fun _ ↦ rfl) (hCs_pos s.1 s.2) g
          (hCs s.1 s.2 (fun j _ ↦ hc_pos j) (fun j _ ↦ hc_le j) g hg)
    _ = ENNReal.ofReal Ctot * (∏ j, ENNReal.ofReal ((1 + a j) ^ (-α j))) *
          ∫⁻ u in Set.Ioo (1 / 2 : ℝ) 2, g u := by
        rw [← Finset.sum_mul, ← Finset.sum_mul,
          ← ENNReal.ofReal_sum_of_nonneg (fun s _ ↦ mul_nonneg (hCs_pos s.1 s.2).le hM_pos.le)]

private lemma lintegral_radialAnnulus_scale (n : ℕ) {R : ℝ} (hR : 0 < R)
    (F : (Fin (n + 1) → ℝ) → ℝ≥0∞) :
    ∫⁻ x in radialAnnulus (n + 1) (R / 2) (2 * R), F x =
      ENNReal.ofReal ((Real.sqrt R) ^ (n + 1)) *
        ∫⁻ x' in radialAnnulus (n + 1) (1 / 2) 2, F (Real.sqrt R • x') := by
  set s := Real.sqrt R
  have hs : 0 < s := Real.sqrt_pos.mpr hR
  have hs_sq : s ^ 2 = R := Real.sq_sqrt hR.le
  have hmap : Measure.map (fun x : Fin (n + 1) → ℝ ↦ s • x) volume =
      ENNReal.ofReal (s ^ (n + 1))⁻¹ • volume := by
    have h := Measure.map_addHaar_smul (volume : Measure (Fin (n + 1) → ℝ)) hs.ne'
    rw [Module.finrank_fin_fun ℝ, abs_of_pos (inv_pos.mpr (pow_pos hs _))] at h
    exact h
  have hemb : MeasurableEmbedding (fun x : Fin (n + 1) → ℝ ↦ s • x) :=
    (Homeomorph.smulOfNeZero (α := Fin (n + 1) → ℝ) s hs.ne').toMeasurableEquiv.measurableEmbedding
  have himg : (fun x : Fin (n + 1) → ℝ ↦ s • x) '' radialAnnulus (n + 1) (1 / 2) 2 =
      radialAnnulus (n + 1) (R / 2) (2 * R) := by
    ext x; constructor
    · rintro ⟨x', hx', rfl⟩
      have hsum : ∑ j, (s * x' j) ^ 2 = R * ∑ j, (x' j) ^ 2 := by
        simp_rw [mul_pow, ← Finset.mul_sum, hs_sq]
      exact ⟨fun j ↦ mul_pos hs (hx'.1 j),
        by
          simp only [Pi.smul_apply, smul_eq_mul, hsum]
          linarith [mul_lt_mul_of_pos_left hx'.2.1 hR],
        by
          simp only [Pi.smul_apply, smul_eq_mul, hsum]
          linarith [mul_lt_mul_of_pos_left hx'.2.2 hR]⟩
    · intro hx
      have hsum : ∑ j, (s⁻¹ * x j) ^ 2 = R⁻¹ * ∑ j, (x j) ^ 2 := by
        simp_rw [mul_pow, ← Finset.mul_sum, inv_pow, hs_sq]
      refine ⟨s⁻¹ • x, ⟨fun j ↦ mul_pos (inv_pos.mpr hs) (hx.1 j), ?_, ?_⟩, smul_inv_smul₀ hs.ne' x⟩
      · simp only [Pi.smul_apply, smul_eq_mul, hsum]
        rw [inv_mul_eq_div, lt_div_iff₀ hR]; linarith [hx.2.1]
      · simp only [Pi.smul_apply, smul_eq_mul, hsum]
        rw [inv_mul_eq_div, div_lt_iff₀ hR]; linarith [hx.2.2]
  have hvol : (volume : Measure (Fin (n + 1) → ℝ)) =
      ENNReal.ofReal (s ^ (n + 1)) • Measure.map (fun x : Fin (n + 1) → ℝ ↦ s • x) volume := by
    rw [hmap, smul_smul, ← ENNReal.ofReal_mul (pow_pos hs _).le,
      mul_inv_cancel₀ (pow_pos hs _).ne', ENNReal.ofReal_one, one_smul]
  conv_lhs => rw [hvol, Measure.restrict_smul, lintegral_smul_measure]
  rw [smul_eq_mul, ← lintegral_indicator (measurableSet_radialAnnulus _ _ _), hemb.lintegral_map]
  congr 1
  rw [← lintegral_indicator (measurableSet_radialAnnulus _ _ _)]
  refine lintegral_congr fun x' ↦ ?_
  by_cases hx' : x' ∈ radialAnnulus (n + 1) (1 / 2) 2
  · have hm : s • x' ∈ radialAnnulus (n + 1) (R / 2) (2 * R) := himg ▸ ⟨x', hx', rfl⟩
    rw [Set.indicator_of_mem hm, Set.indicator_of_mem hx']
  · have hnm : s • x' ∉ radialAnnulus (n + 1) (R / 2) (2 * R) := fun hm ↦ by
      rw [← himg] at hm; rcases hm with ⟨z, hz, heq⟩
      exact hx' ((smul_right_injective _ hs.ne' heq) ▸ hz)
    rw [Set.indicator_of_notMem hnm, Set.indicator_of_notMem hx']

/-- `R`-scaled `lintegral` weighted Bessel-decay radial integral bound
(`R / 2 < |x|² < 2 R`). -/
theorem lintegral_radialAnnulus_besselWeight_scaled_le (n : ℕ) {α : Fin (n + 1) → ℝ}
    (hα : ∀ j, -1 < α j) :
    ∃ C > 0, ∀ {R : ℝ}, 0 < R → ∀ {y : Fin (n + 1) → ℝ}, (∀ j, 0 ≤ y j) →
      ∀ (g : ℝ → ℝ≥0∞), AEMeasurable (fun u ↦ g (R * u)) (volume.restrict (Set.Ioo (1 / 2 : ℝ) 2)) →
        ∫⁻ x in radialAnnulus (n + 1) (R / 2) (2 * R),
            g (∑ j, (x j) ^ 2) *
              ∏ j, ENNReal.ofReal ((1 + y j * x j) ^ (-α j) * (x j) ^ (α j)) ≤
          ENNReal.ofReal C *
            (∏ j, ENNReal.ofReal (R ^ ((α j + 1) / 2) * (1 + Real.sqrt R * y j) ^ (-α j))) *
            ∫⁻ u in Set.Ioo (1 / 2 : ℝ) 2, g (R * u) := by
  obtain ⟨C, hC_pos, hC⟩ := lintegral_radialAnnulus_besselWeight_le n hα
  refine ⟨C, hC_pos, fun {R} hR {y} hy g hg ↦ ?_⟩
  set s := Real.sqrt R
  have hs : 0 < s := Real.sqrt_pos.mpr hR
  have hs_sq : s ^ 2 = R := Real.sq_sqrt hR.le
  rw [lintegral_radialAnnulus_scale n hR]
  have hrewrite :
      (∫⁻ x' in radialAnnulus (n + 1) (1 / 2) 2,
        g (∑ j, ((s • x') j) ^ 2) *
          ∏ j, ENNReal.ofReal ((1 + y j * (s • x') j) ^ (-α j) * ((s • x') j) ^ (α j))) =
      ENNReal.ofReal (∏ j : Fin (n + 1), s ^ (α j)) *
        ∫⁻ x' in radialAnnulus (n + 1) (1 / 2) 2,
          g (R * ∑ j, (x' j) ^ 2) *
            ∏ j, ENNReal.ofReal ((1 + (s * y j) * x' j) ^ (-α j) * (x' j) ^ (α j)) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun (measurableSet_radialAnnulus _ _ _) fun x' hx' ↦ ?_
    have hsum : ∑ j, (s * x' j) ^ 2 = R * ∑ j, (x' j) ^ 2 := by
      simp_rw [mul_pow, ← Finset.mul_sum, hs_sq]
    simp only [Pi.smul_apply, smul_eq_mul, hsum]
    have hprod :
        ∏ j : Fin (n + 1), ENNReal.ofReal ((1 + y j * (s * x' j)) ^ (-α j) * (s * x' j) ^ (α j)) =
        ENNReal.ofReal (∏ j : Fin (n + 1), s ^ (α j)) *
          ∏ j : Fin (n + 1),
            ENNReal.ofReal ((1 + (s * y j) * x' j) ^ (-α j) * (x' j) ^ (α j)) := by
      rw [ENNReal.ofReal_prod_of_nonneg (fun j _ ↦ Real.rpow_nonneg hs.le _),
        ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hs.le _), Real.mul_rpow hs.le (hx'.1 j).le,
        show y j * (s * x' j) = s * y j * x' j by ring]
      congr 1; ring
    rw [hprod]; ring
  rw [hrewrite]
  have ha_step := hC (a := fun j ↦ s * y j) (fun j ↦ mul_nonneg hs.le (hy j))
    (fun u ↦ g (R * u)) hg
  have hfac_eq :
      ENNReal.ofReal (s ^ (n + 1)) * ENNReal.ofReal (∏ j : Fin (n + 1), s ^ (α j)) *
        (∏ j, ENNReal.ofReal ((1 + s * y j) ^ (-α j))) =
      ∏ j, ENNReal.ofReal (R ^ ((α j + 1) / 2) * (1 + s * y j) ^ (-α j)) := by
    have hsp : s ^ (n + 1) = ∏ _j : Fin (n + 1), s := by simp
    rw [hsp, ← ENNReal.ofReal_mul (Finset.prod_nonneg fun _ _ ↦ hs.le),
      ← Finset.prod_mul_distrib,
      ENNReal.ofReal_prod_of_nonneg (fun j _ ↦ mul_nonneg hs.le (Real.rpow_nonneg hs.le _)),
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [← ENNReal.ofReal_mul (mul_nonneg hs.le (Real.rpow_nonneg hs.le _))]
    congr 1
    have hrpow : s * s ^ (α j) = R ^ ((α j + 1) / 2) := by
      rw [show s = R ^ ((1 : ℝ) / 2) from Real.sqrt_eq_rpow R,
        ← Real.rpow_mul hR.le, ← Real.rpow_add hR]
      congr 1; ring
    rw [hrpow]
  calc
    ENNReal.ofReal (s ^ (n + 1)) * (ENNReal.ofReal (∏ j, s ^ (α j)) * _)
      ≤ ENNReal.ofReal (s ^ (n + 1)) * (ENNReal.ofReal (∏ j, s ^ (α j)) *
          (ENNReal.ofReal C * (∏ j, ENNReal.ofReal ((1 + s * y j) ^ (-α j))) *
            ∫⁻ u in Set.Ioo (1 / 2 : ℝ) 2, g (R * u))) := by gcongr
    _ = ENNReal.ofReal C *
          (ENNReal.ofReal (s ^ (n + 1)) * ENNReal.ofReal (∏ j, s ^ (α j)) *
            ∏ j, ENNReal.ofReal ((1 + s * y j) ^ (-α j))) *
          ∫⁻ u in Set.Ioo (1 / 2 : ℝ) 2, g (R * u) := by ring
    _ = ENNReal.ofReal C *
          (∏ j, ENNReal.ofReal (R ^ ((α j + 1) / 2) * (1 + s * y j) ^ (-α j))) *
          ∫⁻ u in Set.Ioo (1 / 2 : ℝ) 2, g (R * u) := by rw [hfac_eq]

private lemma bochner_from_lintegral_bessel {n : ℕ} {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ < r₂)
    {α y : Fin (n + 1) → ℝ} (hy : ∀ j, 0 ≤ y j) {K : ℝ} (hK : 0 ≤ K)
    {g : ℝ → ℝ} (hg_nn : ∀ u ∈ Set.Ioo (r₁ ^ 2) (r₂ ^ 2), 0 ≤ g u)
    (hg_aes : AEStronglyMeasurable g (volume.restrict (Set.Ioo (r₁ ^ 2) (r₂ ^ 2))))
    {rhs : ℝ} (hrhs : 0 ≤ rhs)
    (hbound :
      ∫⁻ x in radialAnnulus (n + 1) (r₁ ^ 2) (r₂ ^ 2),
          ENNReal.ofReal (g (∑ j, (x j) ^ 2)) *
            ∏ j, ENNReal.ofReal ((1 + y j * x j) ^ (-α j) * (x j) ^ (α j)) ≤
        ENNReal.ofReal K * ENNReal.ofReal rhs) :
    IntegrableOn
      (fun x : Fin (n + 1) → ℝ ↦
        g (∑ j, (x j) ^ 2) * ∏ j, (1 + y j * x j) ^ (-α j) * (x j) ^ (α j))
      (radialAnnulus (n + 1) (r₁ ^ 2) (r₂ ^ 2)) volume ∧
    ∫ x in radialAnnulus (n + 1) (r₁ ^ 2) (r₂ ^ 2),
        g (∑ j, (x j) ^ 2) * ∏ j, (1 + y j * x j) ^ (-α j) * (x j) ^ (α j) ≤ K * rhs := by
  set A := radialAnnulus (n + 1) (r₁ ^ 2) (r₂ ^ 2)
  have hA_meas : MeasurableSet A := measurableSet_radialAnnulus _ _ _
  have hsq_ac := map_sum_sq_ac_of_subset_radialAnnulus (n := n) hr₁ hr hA_meas subset_rfl
  have hpow_m : Measurable (fun x : Fin (n + 1) → ℝ ↦
      ∏ j : Fin (n + 1), (1 + y j * x j) ^ (-α j) * (x j) ^ (α j)) :=
    Finset.measurable_prod _ fun j _ ↦
      (((measurable_const.add (measurable_const.mul (measurable_pi_apply j))).pow_const _).mul
        ((measurable_pi_apply j).pow_const _))
  have haes : AEStronglyMeasurable
      (fun x : Fin (n + 1) → ℝ ↦
        g (∑ j, (x j) ^ 2) * ∏ j, (1 + y j * x j) ^ (-α j) * (x j) ^ (α j))
      (volume.restrict A) :=
    ((hg_aes.mono_ac hsq_ac).comp_measurable (by fun_prop)).mul hpow_m.aestronglyMeasurable
  have hterm_nn : ∀ x ∈ A, ∀ j, 0 ≤ (1 + y j * x j) ^ (-α j) * (x j) ^ (α j) := fun x hx j ↦
    mul_nonneg (Real.rpow_nonneg (by linarith [mul_nonneg (hy j) (hx.1 j).le]) _)
      (Real.rpow_nonneg (hx.1 j).le _)
  have hsplit_ofReal :
      ∫⁻ x in A, ENNReal.ofReal
          (g (∑ j, (x j) ^ 2) * ∏ j, (1 + y j * x j) ^ (-α j) * (x j) ^ (α j)) =
      ∫⁻ x in A, ENNReal.ofReal (g (∑ j, (x j) ^ 2)) *
        ∏ j, ENNReal.ofReal ((1 + y j * x j) ^ (-α j) * (x j) ^ (α j)) :=
    setLIntegral_congr_fun hA_meas fun x hx ↦ by
      rw [ENNReal.ofReal_mul (hg_nn _ hx.2),
        ENNReal.ofReal_prod_of_nonneg (fun j _ ↦ hterm_nn x hx j)]
  have hfin : HasFiniteIntegral
      (fun x : Fin (n + 1) → ℝ ↦
        g (∑ j, (x j) ^ 2) * ∏ j, (1 + y j * x j) ^ (-α j) * (x j) ^ (α j))
      (volume.restrict A) := by
    rw [HasFiniteIntegral]
    have heq : ∫⁻ x in A, ‖g (∑ j, (x j) ^ 2) *
        ∏ j, (1 + y j * x j) ^ (-α j) * (x j) ^ (α j)‖ₑ =
        ∫⁻ x in A, ENNReal.ofReal
          (g (∑ j, (x j) ^ 2) * ∏ j, (1 + y j * x j) ^ (-α j) * (x j) ^ (α j)) :=
      setLIntegral_congr_fun hA_meas fun x hx ↦
        Real.eNorm_eq_ofReal
          (mul_nonneg (hg_nn _ hx.2) (Finset.prod_nonneg fun j _ ↦ hterm_nn x hx j))
    rw [heq, hsplit_ofReal]
    exact lt_of_le_of_lt hbound (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
  have hint : IntegrableOn
      (fun x : Fin (n + 1) → ℝ ↦
        g (∑ j, (x j) ^ 2) * ∏ j, (1 + y j * x j) ^ (-α j) * (x j) ^ (α j)) A volume :=
    ⟨haes, hfin⟩
  refine ⟨hint, (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hK hrhs)).mp ?_⟩
  have hnn : ∀ᵐ x ∂volume.restrict A,
      0 ≤ g (∑ j, (x j) ^ 2) * ∏ j, (1 + y j * x j) ^ (-α j) * (x j) ^ (α j) := by
    filter_upwards [ae_restrict_mem hA_meas] with x hx
    exact mul_nonneg (hg_nn _ hx.2) (Finset.prod_nonneg fun j _ ↦ hterm_nn x hx j)
  rw [ofReal_integral_eq_lintegral_ofReal hint hnn, hsplit_ofReal, ENNReal.ofReal_mul hK]
  exact hbound

/-- Bochner `integral` version of the normalized weighted Bessel-decay radial integral bound. -/
theorem integral_radialAnnulus_besselWeight_le (n : ℕ) {α : Fin (n + 1) → ℝ}
    (hα : ∀ j, -1 < α j) :
    ∃ C > 0, ∀ {a : Fin (n + 1) → ℝ}, (∀ j, 0 ≤ a j) →
      ∀ {g : ℝ → ℝ}, (∀ u ∈ Set.Ioo (1 / 2 : ℝ) 2, 0 ≤ g u) →
        IntegrableOn g (Set.Ioo (1 / 2 : ℝ) 2) volume →
          IntegrableOn
            (fun x : Fin (n + 1) → ℝ ↦
              g (∑ j, (x j) ^ 2) * ∏ j, (1 + a j * x j) ^ (-α j) * (x j) ^ (α j))
            (radialAnnulus (n + 1) (1 / 2) 2) volume ∧
          ∫ x in radialAnnulus (n + 1) (1 / 2) 2,
              g (∑ j, (x j) ^ 2) * ∏ j, (1 + a j * x j) ^ (-α j) * (x j) ^ (α j) ≤
            C * (∏ j, (1 + a j) ^ (-α j)) * ∫ u in Set.Ioo (1 / 2 : ℝ) 2, g u := by
  obtain ⟨C, hC_pos, hC⟩ := lintegral_radialAnnulus_besselWeight_le n hα
  refine ⟨C, hC_pos, fun {a} ha {g} hg_nn hg_int ↦ ?_⟩
  have h1sq : (1 / Real.sqrt 2) ^ 2 = (1 / 2 : ℝ) := by
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  have h2sq : (Real.sqrt 2) ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  have hlt : 1 / Real.sqrt 2 < Real.sqrt 2 := by
    rw [div_lt_iff₀ (Real.sqrt_pos.mpr (by norm_num)), Real.mul_self_sqrt (by norm_num)]; norm_num
  have hbound := hC ha (fun u ↦ ENNReal.ofReal (g u)) hg_int.aemeasurable.ennreal_ofReal
  have hg_lint : ∫⁻ u in Set.Ioo (1 / 2 : ℝ) 2, ENNReal.ofReal (g u) =
      ENNReal.ofReal (∫ u in Set.Ioo (1 / 2 : ℝ) 2, g u) :=
    (ofReal_integral_eq_lintegral_ofReal hg_int <| by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu using hg_nn u hu).symm
  rw [hg_lint, ← ENNReal.ofReal_prod_of_nonneg
      (fun j _ ↦ Real.rpow_nonneg (by linarith [ha j]) _),
    ← ENNReal.ofReal_mul hC_pos.le] at hbound
  have hK_nn : 0 ≤ C * ∏ j, (1 + a j) ^ (-α j) :=
    mul_nonneg hC_pos.le (Finset.prod_nonneg fun j _ ↦ Real.rpow_nonneg (by linarith [ha j]) _)
  have hres := bochner_from_lintegral_bessel (r₁ := 1 / Real.sqrt 2) (r₂ := Real.sqrt 2)
    (by positivity) hlt ha hK_nn
    (by rwa [h1sq, h2sq]) (by rw [h1sq, h2sq]; exact hg_int.aestronglyMeasurable)
    (setIntegral_nonneg measurableSet_Ioo hg_nn) (by rwa [h1sq, h2sq])
  rwa [h1sq, h2sq] at hres

/-- Bochner `integral` version of the `R`-scaled weighted Bessel-decay radial integral bound
(`R / 2 < |x|² < 2 R`). -/
theorem integral_radialAnnulus_besselWeight_scaled_le (n : ℕ) {α : Fin (n + 1) → ℝ}
    (hα : ∀ j, -1 < α j) :
    ∃ C > 0, ∀ {R : ℝ}, 0 < R → ∀ {y : Fin (n + 1) → ℝ}, (∀ j, 0 ≤ y j) →
      ∀ {g : ℝ → ℝ}, (∀ u ∈ Set.Ioo (R / 2) (2 * R), 0 ≤ g u) →
        IntegrableOn (fun u ↦ g (R * u)) (Set.Ioo (1 / 2 : ℝ) 2) volume →
          IntegrableOn
            (fun x : Fin (n + 1) → ℝ ↦
              g (∑ j, (x j) ^ 2) * ∏ j, (1 + y j * x j) ^ (-α j) * (x j) ^ (α j))
            (radialAnnulus (n + 1) (R / 2) (2 * R)) volume ∧
          ∫ x in radialAnnulus (n + 1) (R / 2) (2 * R),
              g (∑ j, (x j) ^ 2) * ∏ j, (1 + y j * x j) ^ (-α j) * (x j) ^ (α j) ≤
            C * (∏ j, R ^ ((α j + 1) / 2) * (1 + Real.sqrt R * y j) ^ (-α j)) *
              ∫ u in Set.Ioo (1 / 2 : ℝ) 2, g (R * u) := by
  obtain ⟨C, hC_pos, hC⟩ := lintegral_radialAnnulus_besselWeight_scaled_le n hα
  refine ⟨C, hC_pos, fun {R} hR {y} hy {g} hg_nn hg_int ↦ ?_⟩
  have h1sq : (Real.sqrt (R / 2)) ^ 2 = R / 2 := Real.sq_sqrt (by positivity)
  have h2sq : (Real.sqrt (2 * R)) ^ 2 = 2 * R := Real.sq_sqrt (by positivity)
  have hlt : Real.sqrt (R / 2) < Real.sqrt (2 * R) :=
    Real.sqrt_lt_sqrt (by positivity) (by linarith)
  have hbound := hC hR hy (fun u ↦ ENNReal.ofReal (g u)) hg_int.aemeasurable.ennreal_ofReal
  have hg_nn' : ∀ u ∈ Set.Ioo (1 / 2 : ℝ) 2, 0 ≤ g (R * u) := fun u hu ↦
    hg_nn (R * u) ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩
  have hg_lint : ∫⁻ u in Set.Ioo (1 / 2 : ℝ) 2, ENNReal.ofReal (g (R * u)) =
      ENNReal.ofReal (∫ u in Set.Ioo (1 / 2 : ℝ) 2, g (R * u)) :=
    (ofReal_integral_eq_lintegral_ofReal hg_int <| by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu using hg_nn' u hu).symm
  have hprod_nn : ∀ j ∈ (Finset.univ : Finset (Fin (n + 1))),
      0 ≤ R ^ ((α j + 1) / 2) * (1 + Real.sqrt R * y j) ^ (-α j) := fun j _ ↦
    mul_nonneg (Real.rpow_nonneg hR.le _)
      (Real.rpow_nonneg (by linarith [mul_nonneg (Real.sqrt_nonneg R) (hy j)]) _)
  rw [hg_lint, ← ENNReal.ofReal_prod_of_nonneg hprod_nn, ← ENNReal.ofReal_mul hC_pos.le] at hbound
  have hg_aes : AEStronglyMeasurable g (volume.restrict (Set.Ioo (R / 2) (2 * R))) := by
    have hmap : Measure.map (fun u : ℝ ↦ R * u) (volume.restrict (Set.Ioo (1 / 2 : ℝ) 2)) =
        ENNReal.ofReal R⁻¹ • volume.restrict (Set.Ioo (R / 2) (2 * R)) := by
      have hm := Measure.map_addHaar_smul (volume : Measure ℝ) hR.ne'
      simp only [Module.finrank_self, pow_one, smul_eq_mul, abs_of_pos (inv_pos.mpr hR)] at hm
      have himg : (fun u : ℝ ↦ R * u) '' Set.Ioo (1 / 2 : ℝ) 2 = Set.Ioo (R / 2) (2 * R) := by
        ext v; constructor
        · rintro ⟨u, ⟨h1, h2⟩, rfl⟩; exact ⟨by nlinarith, by nlinarith⟩
        · intro ⟨h1, h2⟩; exact ⟨v / R, ⟨by rw [lt_div_iff₀ hR]; linarith,
            by rw [div_lt_iff₀ hR]; linarith⟩, mul_div_cancel₀ _ hR.ne'⟩
      have hemb : MeasurableEmbedding (fun u : ℝ ↦ R * u) :=
        (Homeomorph.mulLeft₀ R hR.ne').toMeasurableEquiv.measurableEmbedding
      ext s hs
      rw [Measure.map_apply hemb.measurable hs, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
        Measure.restrict_apply hs, Measure.restrict_apply (hemb.measurable hs)]
      have h1 := congrArg (fun μ : Measure ℝ ↦ μ (s ∩ Set.Ioo (R / 2) (2 * R))) hm
      rw [Measure.map_apply hemb.measurable (hs.inter measurableSet_Ioo),
        Set.preimage_inter] at h1
      have hpre : (fun u : ℝ ↦ R * u) ⁻¹' Set.Ioo (R / 2) (2 * R) = Set.Ioo (1 / 2 : ℝ) 2 := by
        rw [← himg, Set.preimage_image_eq _ hemb.injective]
      rw [hpre] at h1; exact h1
    have hac : volume.restrict (Set.Ioo (R / 2) (2 * R)) ≪
        Measure.map (fun u : ℝ ↦ R * u) (volume.restrict (Set.Ioo (1 / 2 : ℝ) 2)) := by
      rw [hmap]
      refine Measure.AbsolutelyContinuous.mk fun s _ h0 ↦ ?_
      rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, mul_eq_zero] at h0
      exact h0.resolve_left (ENNReal.ofReal_pos.mpr (inv_pos.mpr hR)).ne'
    have hinv_meas : AEStronglyMeasurable (fun v : ℝ ↦ g (R * (R⁻¹ * v)))
        (Measure.map (fun u : ℝ ↦ R * u) (volume.restrict (Set.Ioo (1 / 2 : ℝ) 2))) := by
      have hemb : MeasurableEmbedding (fun u : ℝ ↦ R * u) :=
        (Homeomorph.mulLeft₀ R hR.ne').toMeasurableEquiv.measurableEmbedding
      rw [hemb.aestronglyMeasurable_map_iff]
      convert hg_int.aestronglyMeasurable using 1
      ext u; simp [inv_mul_cancel_left₀ hR.ne']
    have hfin : AEStronglyMeasurable (fun v : ℝ ↦ g (R * (R⁻¹ * v)))
        (volume.restrict (Set.Ioo (R / 2) (2 * R))) := hinv_meas.mono_ac hac
    convert hfin using 1; ext v; simp [mul_inv_cancel_left₀ hR.ne']
  have hK_nn : 0 ≤ C * ∏ j, R ^ ((α j + 1) / 2) * (1 + Real.sqrt R * y j) ^ (-α j) :=
    mul_nonneg hC_pos.le (Finset.prod_nonneg hprod_nn)
  have hres := bochner_from_lintegral_bessel (r₁ := Real.sqrt (R / 2)) (r₂ := Real.sqrt (2 * R))
    (Real.sqrt_pos.mpr (by positivity)) hlt hy hK_nn
    (by rwa [h1sq, h2sq]) (by rwa [h1sq, h2sq])
    (setIntegral_nonneg measurableSet_Ioo hg_nn') (by rwa [h1sq, h2sq])
  rwa [h1sq, h2sq] at hres

end PaperLib.MeasureTheory
