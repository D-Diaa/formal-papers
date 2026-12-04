module

public import PaperLib.NumberTheory.Discrepancy.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Roth's Haar-Wavelet Lower Bounds for $L_2$ Discrepancies

Haar-wavelet proof of Roth's lower bounds for extreme, periodic, and standard (star) unnormalized
$L_2$ geometric discrepancy in every dimension $d \ge 1$, together with Bessel's inequality for
orthogonal multidimensional dyadic Haar wavelets and the explicit 2D extreme $L_2$ bound
$(L_{2, N}^{\mathrm{extr}}(\mathcal{P}))^2 \ge 2^{-21} (2 + \log_2 N)$.

## Main declarations

* `NumberTheory.Discrepancy.haar_bessel_inequality`,
  `NumberTheory.Discrepancy.haar_bessel_inequality_of_suppSet_subset`:
  Bessel's inequality for finite orthogonal families of valid $d$-dimensional dyadic Haar wavelets
  on $[0, 1)^d$ and on measurable subsets $S \subseteq [0, 1)^d$ containing their supports.
* `NumberTheory.Discrepancy.haarInner_localDiscrepancy_axisBox_eq`,
  `NumberTheory.Discrepancy.haarInner_localDiscrepancy_axisBox_sq_div_haarNormSq`:
  exact Haar coefficient and normalized squared energy of $y \mapsto \Delta(\mathcal{P}, [x, y))$
  on a dyadic box avoiding every point of $\mathcal{P}$.
* `NumberTheory.Discrepancy.roth_lower_bound_l2ExtremeDiscrepancySq_two`:
  explicit two-dimensional lower bound
  $(L_{2, N}^{\mathrm{extr}}(\mathcal{P}))^2 \ge 2^{-21} (2 + \log_2 N)$ for all $N \ge 1$.
* `NumberTheory.Discrepancy.roth_lower_bound_l2ExtremeDiscrepancySq`,
  `NumberTheory.Discrepancy.roth_lower_bound_l2StarDiscrepancySq`:
  explicit $d$-dimensional squared lower bounds of order $(1 + \log N)^{d - 1}$ for all $d \ge 1$
  and $N \ge 1$.
* `NumberTheory.Discrepancy.roth_lower_bound_l2ExtremeDiscrepancy`,
  `NumberTheory.Discrepancy.roth_lower_bound_l2PeriodicDiscrepancy`,
  `NumberTheory.Discrepancy.roth_lower_bound_l2StarDiscrepancy`:
  Roth's lower bounds $L_{2, N}^{\bullet}(\mathcal{P}) \ge c_d (1 + \log N)^{(d - 1) / 2}$ for
  extreme, periodic, and standard $L_2$ discrepancy in every dimension $d \ge 1$.
-/

@[expose] public section

open MeasureTheory Set
open PaperLib.MeasureTheory
open scoped BigOperators ENNReal

namespace NumberTheory.Discrepancy

/-! ### 1. Bessel's Inequality for Orthogonal Haar Wavelets -/

private lemma integrableOn_mul_haarFun {d : ℕ} {f : (Fin d → ℝ) → ℝ}
    (hf2 : IntegrableOn (fun y ↦ (f y) ^ 2) (unitCube d) volume)
    (hfm : AEStronglyMeasurable f (volume.restrict (unitCube d))) (H : HaarIndex d) :
    IntegrableOn (fun y ↦ f y * H.haarFun y) (unitCube d) volume := by
  have hdom : IntegrableOn (fun y ↦ (f y) ^ 2 + 1) (unitCube d) volume :=
    hf2.add (integrableOn_const (by rw [volume_unitCube]; exact ENNReal.one_ne_top))
  refine hdom.mono' (hfm.mul H.measurable_haarFun.aestronglyMeasurable) ?_
  filter_upwards with y
  rw [Real.norm_eq_abs, abs_mul]
  have h1 : |f y| * |H.haarFun y| ≤ |f y| := by
    simpa using mul_le_mul_of_nonneg_left (H.abs_haarFun_le_one y) (abs_nonneg (f y))
  have h2 : |f y| ≤ (f y) ^ 2 + 1 := by
    have hsq : 0 ≤ (|f y| - 1) ^ 2 := sq_nonneg _
    rw [sub_sq, sq_abs] at hsq
    linarith [abs_nonneg (f y)]
  exact h1.trans h2

private lemma integrableOn_haarFun_mul_haarFun {d : ℕ} (H₁ H₂ : HaarIndex d) :
    IntegrableOn (fun y ↦ H₁.haarFun y * H₂.haarFun y) (unitCube d) volume := by
  refine IntegrableOn.of_bound (by rw [volume_unitCube]; exact ENNReal.one_lt_top)
    (H₁.measurable_haarFun.mul H₂.measurable_haarFun).aestronglyMeasurable 1 ?_
  filter_upwards with y
  rw [Real.norm_eq_abs, abs_mul]
  exact (mul_le_mul (H₁.abs_haarFun_le_one y) (H₂.abs_haarFun_le_one y) (abs_nonneg _)
    zero_le_one).trans_eq (one_mul 1)

/-- Bessel's inequality on $[0, 1)^d$ for any finite family of valid $d$-dimensional dyadic Haar
wavelets. -/
theorem haar_bessel_inequality {d : ℕ} {F : Finset (HaarIndex d)}
    (hF : ∀ H ∈ F, H.InUnitCube) {f : (Fin d → ℝ) → ℝ}
    (hf2 : IntegrableOn (fun y ↦ (f y) ^ 2) (unitCube d) volume)
    (hfm : AEStronglyMeasurable f (volume.restrict (unitCube d))) :
    ∑ H ∈ F, (haarInner f H) ^ 2 / haarNormSq H ≤ ∫ y in unitCube d, (f y) ^ 2 := by
  let c (H : HaarIndex d) : ℝ := haarCoeff f H
  let g (y : Fin d → ℝ) : ℝ := ∑ H ∈ F, c H * H.haarFun y
  have hfg_eq : (fun y ↦ 2 * (f y * g y)) =
      fun y ↦ 2 * ∑ H ∈ F, c H * (f y * H.haarFun y) := by
    ext y; dsimp only [g]; rw [Finset.mul_sum]; congr 1
    exact Finset.sum_congr rfl fun H _ ↦ by ring
  have hg2_eq : (fun y ↦ (g y) ^ 2) =
      fun y ↦ ∑ H₁ ∈ F, ∑ H₂ ∈ F, (c H₁ * c H₂) * (H₁.haarFun y * H₂.haarFun y) := by
    ext y; dsimp only [g]; rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun H₁ _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun H₂ _ ↦ by ring
  have hfg : IntegrableOn (fun y ↦ 2 * (f y * g y)) (unitCube d) volume := by
    rw [hfg_eq]
    exact (integrable_finsetSum F fun H _ ↦
      (integrableOn_mul_haarFun hf2 hfm H).const_mul (c H)).const_mul 2
  have hg2 : IntegrableOn (fun y ↦ (g y) ^ 2) (unitCube d) volume := by
    rw [hg2_eq]
    exact integrable_finsetSum F fun H₁ _ ↦ integrable_finsetSum F fun H₂ _ ↦
      (integrableOn_haarFun_mul_haarFun H₁ H₂).const_mul (c H₁ * c H₂)
  have h1 : IntegrableOn (fun y ↦ (f y) ^ 2 - 2 * (f y * g y)) (unitCube d) volume := hf2.sub hfg
  have hnonneg : 0 ≤ ∫ y in unitCube d, (f y - g y) ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
  have hsub : (fun y ↦ (f y - g y) ^ 2) =
      fun y ↦ ((f y) ^ 2 - 2 * (f y * g y)) + (g y) ^ 2 := by ext y; ring
  rw [hsub, integral_add h1 hg2, integral_sub hf2 hfg] at hnonneg
  have hcross : ∫ y in unitCube d, 2 * (f y * g y) =
      2 * ∑ H ∈ F, (haarInner f H) ^ 2 / haarNormSq H := by
    rw [hfg_eq, integral_const_mul,
      integral_finsetSum F fun H _ ↦ (integrableOn_mul_haarFun hf2 hfm H).const_mul (c H)]
    congr 1
    refine Finset.sum_congr rfl fun H _ ↦ ?_
    rw [integral_const_mul, ← haarInner_def]; dsimp only [c]; rw [haarCoeff_def]; ring
  have hdiag : ∫ y in unitCube d, (g y) ^ 2 =
      ∑ H ∈ F, (haarInner f H) ^ 2 / haarNormSq H := by
    rw [hg2_eq, integral_finsetSum F fun H₁ _ ↦
      integrable_finsetSum F fun H₂ _ ↦
        (integrableOn_haarFun_mul_haarFun H₁ H₂).const_mul (c H₁ * c H₂)]
    refine Finset.sum_congr rfl fun H₁ hH₁ ↦ ?_
    rw [integral_finsetSum F fun H₂ _ ↦
      (integrableOn_haarFun_mul_haarFun H₁ H₂).const_mul (c H₁ * c H₂), Finset.sum_eq_single H₁]
    · rw [integral_const_mul, ← haarInner_def, ← haarNormSq_def]
      dsimp only [c]; rw [haarCoeff_def]
      have hpos : haarNormSq H₁ ≠ 0 := (haarNormSq_pos (hF H₁ hH₁)).ne'
      field_simp [hpos]
    · intro H₂ hH₂ hne
      rw [integral_const_mul,
        setIntegral_haarFun_mul_haarFun_of_ne (hF H₁ hH₁) (hF H₂ hH₂) hne.symm, mul_zero]
    · intro hnot; exact (hnot hH₁).elim
  linarith

/-- Bessel's inequality restricted to any measurable subset $S \subseteq [0, 1)^d$ containing the
supports of all Haar wavelets in `F`. -/
theorem haar_bessel_inequality_of_suppSet_subset {d : ℕ} {S : Set (Fin d → ℝ)}
    (hS_meas : MeasurableSet S) (hS_sub : S ⊆ unitCube d) {F : Finset (HaarIndex d)}
    (hF : ∀ H ∈ F, H.InUnitCube ∧ H.suppSet ⊆ S) {f : (Fin d → ℝ) → ℝ}
    (hf2 : IntegrableOn (fun y ↦ (f y) ^ 2) S volume)
    (hfm : AEStronglyMeasurable f (volume.restrict S)) :
    ∑ H ∈ F, (haarInner f H) ^ 2 / haarNormSq H ≤ ∫ y in S, (f y) ^ 2 := by
  let fS : (Fin d → ℝ) → ℝ := S.indicator f
  have hfS2_eq : (fun y ↦ (fS y) ^ 2) = S.indicator (fun y ↦ (f y) ^ 2) := by
    ext y; by_cases hy : y ∈ S <;> simp [fS, hy]
  have hfS2 : IntegrableOn (fun y ↦ (fS y) ^ 2) (unitCube d) volume := by
    rw [hfS2_eq]; exact (hf2.integrable_indicator hS_meas).integrableOn
  have hfSm : AEStronglyMeasurable fS (volume.restrict (unitCube d)) := by
    rw [aestronglyMeasurable_indicator_iff hS_meas, Measure.restrict_restrict_of_subset hS_sub]
    exact hfm
  have hbes := haar_bessel_inequality (fun H hH ↦ (hF H hH).1) hfS2 hfSm
  have hRHS : ∫ y in unitCube d, (fS y) ^ 2 = ∫ y in S, (f y) ^ 2 := by
    rw [hfS2_eq, setIntegral_indicator hS_meas, Set.inter_eq_right.mpr hS_sub]
  have hLHS : ∑ H ∈ F, (haarInner fS H) ^ 2 / haarNormSq H =
      ∑ H ∈ F, (haarInner f H) ^ 2 / haarNormSq H := by
    refine Finset.sum_congr rfl fun H hH ↦ ?_
    congr 2; rw [haarInner_def, haarInner_def]
    refine setIntegral_congr_fun (measurableSet_unitCube d) fun y hy ↦ ?_
    by_cases hyS : y ∈ S
    · simp [fS, hyS]
    · have hzero : H.haarFun y = 0 :=
        by_contra fun hne ↦ hyS ((hF H hH).2 (HaarIndex.mem_suppSet.mpr ⟨hy, hne⟩))
      simp [fS, hyS, hzero]
  rw [hLHS, hRHS] at hbes; exact hbes

/-! ### 2. Haar Coefficients of Empty Dyadic Boxes -/

private lemma setIntegral_unitCube_prod {d : ℕ} (g : Fin d → ℝ → ℝ) :
    ∫ x in unitCube d, ∏ i, g i (x i) = ∏ i, ∫ t in Set.Ico (0 : ℝ) 1, g i t := by
  have hmeas : (volume : Measure (Fin d → ℝ)).restrict (unitCube d) =
      Measure.pi (fun _ : Fin d ↦ (volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1)) := by
    rw [unitCube_def, volume_pi, Measure.restrict_pi_pi]
  rw [hmeas, integral_fintype_prod_eq_prod]

private lemma indicator_pi_eq_prod {d : ℕ} (s : Fin d → Set ℝ) (p : Fin d → ℝ) :
    (Set.pi Set.univ s).indicator (1 : (Fin d → ℝ) → ℝ) p =
      ∏ i : Fin d, (s i).indicator (1 : ℝ → ℝ) (p i) := by
  by_cases h : p ∈ Set.pi Set.univ s
  · rw [Set.indicator_of_mem h, Pi.one_apply]
    exact (Finset.prod_eq_one fun i _ ↦ by
      rw [Set.indicator_of_mem (h i (Set.mem_univ i)), Pi.one_apply]).symm
  · rw [Set.indicator_of_notMem h]
    obtain ⟨i, hi⟩ : ∃ i, p i ∉ s i := by simpa [Set.mem_pi] using h
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi (1 : ℝ → ℝ))).symm

private lemma measurable_indicator_Ico_right (a p : ℝ) :
    Measurable (fun b : ℝ ↦ (Set.Ico a b).indicator (1 : ℝ → ℝ) p) := by
  by_cases hap : a ≤ p
  · rw [show (fun b : ℝ ↦ (Set.Ico a b).indicator (1 : ℝ → ℝ) p) =
      (Set.Ioi p).indicator (fun _ ↦ (1 : ℝ)) from by
        ext b; by_cases hpb : p < b <;> simp [Set.mem_Ico, Set.mem_Ioi, hap, hpb]]
    exact measurable_const.indicator measurableSet_Ioi
  · rw [show (fun b : ℝ ↦ (Set.Ico a b).indicator (1 : ℝ → ℝ) p) = fun _ ↦ 0 from by
      ext b; simp [Set.mem_Ico, hap]]
    exact measurable_const

private lemma setIntegral_Ico_indicator_Ico_mul_haar1D_eq_zero {s p : ℕ} (hp : p < 2 ^ s)
    {x q : ℝ} (hq : q ∉ dyadicInterval1D (s : ℤ) (p : ℤ)) :
    ∫ t in Set.Ico (0 : ℝ) 1,
      (Set.Ico x t).indicator (1 : ℝ → ℝ) q * haar1D (s + 1) p t = 0 := by
  by_cases hleft : x ≤ q ∧ q < (p : ℝ) * (2 : ℝ) ^ (-(s : ℤ))
  · have hcongr : Set.EqOn
        (fun t ↦ (Set.Ico x t).indicator (1 : ℝ → ℝ) q * haar1D (s + 1) p t)
        (haar1D (s + 1) p) (Set.Ico (0 : ℝ) 1) := fun t _ ↦ by
      dsimp only
      by_cases ht : t ∈ dyadicInterval1D (s : ℤ) (p : ℤ)
      · have hqt : q < t := hleft.2.trans_le (mem_dyadicInterval1D.mp ht).1
        rw [Set.indicator_of_mem (show q ∈ Set.Ico x t from ⟨hleft.1, hqt⟩), Pi.one_apply, one_mul]
      · rw [haar1D_succ_eq_zero_of_notMem ht, mul_zero]
    rw [setIntegral_congr_fun measurableSet_Ico hcongr]
    exact setIntegral_Ico_haar1D_eq_zero (Nat.succ_pos s) (by simpa using hp)
  · refine setIntegral_eq_zero_of_forall_eq_zero fun t _ ↦ ?_
    by_cases ht : t ∈ dyadicInterval1D (s : ℤ) (p : ℤ)
    · have hnot : q ∉ Set.Ico x t := fun hmem ↦ by
        have hlt_top : q < ((p : ℝ) + 1) * (2 : ℝ) ^ (-(s : ℤ)) :=
          hmem.2.trans (mem_dyadicInterval1D.mp ht).2
        have hge_bot : (p : ℝ) * (2 : ℝ) ^ (-(s : ℤ)) ≤ q := by
          by_contra hlt; push Not at hlt; exact hleft ⟨hmem.1, hlt⟩
        exact hq (mem_dyadicInterval1D.mpr ⟨hge_bot, hlt_top⟩)
      rw [Set.indicator_of_notMem hnot, zero_mul]
    · rw [haar1D_succ_eq_zero_of_notMem ht, mul_zero]

private lemma setIntegral_dyadicInterval1D_sub (ℓ a : ℤ) (x : ℝ) :
    ∫ t in dyadicInterval1D ℓ a, (t - x) =
      ((a : ℝ) + 1 / 2) * ((2 : ℝ) ^ (-ℓ)) ^ 2 - x * (2 : ℝ) ^ (-ℓ) := by
  set h : ℝ := (2 : ℝ) ^ (-ℓ)
  have hh_pos : 0 < h := zpow_pos two_pos _
  have hab : (a : ℝ) * h ≤ ((a : ℝ) + 1) * h := by nlinarith
  rw [dyadicInterval1D_def, setIntegral_congr_set Ico_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    integral_id, intervalIntegral.integral_const, smul_eq_mul]
  ring

private lemma setIntegral_Ico_sub_mul_haar1D_succ {s p : ℕ} (hp : p < 2 ^ s) (x : ℝ) :
    ∫ t in Set.Ico (0 : ℝ) 1, (t - x) * haar1D (s + 1) p t =
      -((2 : ℝ) ^ (-2 * (s : ℤ) - 2)) := by
  let I (r : ℤ) : Set ℝ := dyadicInterval1D ((s : ℤ) + 1) r
  have hsub (r : ℤ) (hr0 : 0 ≤ r) (hr : r < (2 : ℤ) ^ (s + 1)) : I r ⊆ Set.Ico (0 : ℝ) 1 := by
    simpa [I] using dyadicInterval1D_subset_Ico (ℓ := s + 1) (a := r) hr0 hr
  have hEq : (fun t : ℝ ↦ (t - x) * haar1D (s + 1) p t) =
      fun t ↦ (I (2 * p)).indicator (fun u ↦ u - x) t -
        (I (2 * p + 1)).indicator (fun u ↦ u - x) t := by
    ext t; rw [haar1D_succ, mul_sub]
    have hmul (J : Set ℝ) :
        (t - x) * J.indicator (1 : ℝ → ℝ) t = J.indicator (fun u ↦ u - x) t := by
      by_cases ht : t ∈ J <;> simp [ht]
    rw [hmul, hmul]
  have hint (r : ℤ) : IntegrableOn ((I r).indicator fun u ↦ u - x) (Set.Ico (0 : ℝ) 1) volume := by
    refine IntegrableOn.of_bound (by rw [Real.volume_Ico]; simp)
      ((measurable_id.sub measurable_const).indicator
        (measurableSet_dyadicInterval1D _ _)).aestronglyMeasurable (1 + |x|) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ico] with t ht
    rw [Real.norm_eq_abs]; by_cases htI : t ∈ I r
    · rw [Set.indicator_of_mem htI]
      linarith [abs_sub t x, abs_of_nonneg ht.1, ht.2]
    · rw [Set.indicator_of_notMem htI, abs_zero]; positivity
  have hlt0 : 2 * (p : ℤ) < (2 : ℤ) ^ (s + 1) := by
    have : 2 * p < 2 ^ (s + 1) := by rw [pow_succ]; omega
    exact_mod_cast this
  have hlt1 : 2 * (p : ℤ) + 1 < (2 : ℤ) ^ (s + 1) := by
    have : 2 * p + 1 < 2 ^ (s + 1) := by rw [pow_succ]; omega
    exact_mod_cast this
  rw [hEq, integral_sub (hint _) (hint _),
    setIntegral_indicator (measurableSet_dyadicInterval1D _ _),
    setIntegral_indicator (measurableSet_dyadicInterval1D _ _),
    Set.inter_eq_right.mpr (hsub _ (by omega) hlt0),
    Set.inter_eq_right.mpr (hsub _ (by omega) hlt1)]
  dsimp only [I]
  rw [setIntegral_dyadicInterval1D_sub, setIntegral_dyadicInterval1D_sub]
  have hpow : ((2 : ℝ) ^ (-((s : ℤ) + 1))) ^ 2 = (2 : ℝ) ^ (-2 * (s : ℤ) - 2) := by
    rw [sq, ← zpow_add₀ two_ne_zero]; congr 1; ring
  push_cast; rw [← hpow]; ring

/-- If the dyadic box `R = ⟨s, p⟩` lies in $[0, 1)^d$ with `x i ≤ p i * 2^(-s i)` for every
coordinate `i` and contains no point of `P`, then the Haar inner product of
$y \mapsto \Delta(\mathcal{P}, [x, y))$ against `H = ⟨fun i ↦ s i + 1, p⟩` is
$(-1)^{d + 1} N \prod_i 2^{-2 s_i - 2}$. -/
theorem haarInner_localDiscrepancy_axisBox_eq {d N : ℕ} (P : Fin N → Fin d → ℝ)
    (x : Fin d → ℝ) {s p : Fin d → ℕ} (hp : ∀ i, p i < 2 ^ (s i))
    (hx : ∀ i, x i ≤ (p i : ℝ) * (2 : ℝ) ^ (-(s i : ℤ)))
    (hempty : ∀ k : Fin N, P k ∉ (⟨s, fun i ↦ (p i : ℤ)⟩ : DyadicBox d).toSet) :
    haarInner (fun y ↦ localDiscrepancy P (axisBox x y)) ⟨fun i ↦ s i + 1, p⟩ =
      (-1 : ℝ) ^ (d + 1) * (N : ℝ) * ∏ i : Fin d, (2 : ℝ) ^ (-2 * (s i : ℤ) - 2) := by
  let H : HaarIndex d := ⟨fun i ↦ s i + 1, p⟩
  let B : DyadicBox d := ⟨s, fun i ↦ (p i : ℤ)⟩
  have hvol_eq : Set.EqOn (fun y ↦ volume.real (axisBox x y) * H.haarFun y)
      (fun y ↦ (∏ i : Fin d, (y i - x i)) * H.haarFun y) (unitCube d) := by
    intro y _; dsimp only
    by_cases hy : y ∈ B.toSet
    · rw [volume_real_axisBox fun i ↦
        (hx i).trans (mem_dyadicInterval1D.mp (DyadicBox.mem_toSet.mp hy i)).1]
    · rw [DyadicBox.mem_toSet, not_forall] at hy; obtain ⟨i, hi⟩ := hy
      have hH0 : H.haarFun y = 0 := by
        rw [HaarIndex.haarFun_def]
        exact Finset.prod_eq_zero (Finset.mem_univ i) (haar1D_succ_eq_zero_of_notMem hi)
      simp [hH0]
  have hpt_eq (k : Fin N) :
      (fun y ↦ (axisBox x y).indicator (1 : (Fin d → ℝ) → ℝ) (P k) * H.haarFun y) =
        fun y ↦ ∏ i : Fin d,
          (Set.Ico (x i) (y i)).indicator (1 : ℝ → ℝ) (P k i) * haar1D (s i + 1) (p i) (y i) := by
    ext y; rw [axisBox_def, indicator_pi_eq_prod, HaarIndex.haarFun_def, ← Finset.prod_mul_distrib]
  have hint_pt (k : Fin N) :
      IntegrableOn (fun y ↦ (axisBox x y).indicator (1 : (Fin d → ℝ) → ℝ) (P k) * H.haarFun y)
        (unitCube d) volume := by
    rw [hpt_eq k]
    refine IntegrableOn.of_bound (by rw [volume_unitCube]; exact ENNReal.one_lt_top)
      (Finset.measurable_prod _ fun i _ ↦
        ((measurable_indicator_Ico_right (x i) (P k i)).comp (measurable_pi_apply i)).mul
          ((measurable_haar1D (s i + 1) (p i)).comp (measurable_pi_apply i))).aestronglyMeasurable
      1 ?_
    filter_upwards with y; rw [Real.norm_eq_abs, Finset.abs_prod]
    refine Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ ?_
    rw [abs_mul]
    have h1 : |(Set.Ico (x i) (y i)).indicator (1 : ℝ → ℝ) (P k i)| ≤ 1 := by
      by_cases hmem : P k i ∈ Set.Ico (x i) (y i) <;> simp [hmem]
    exact (mul_le_mul h1 (abs_haar1D_le_one _ _ _) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have hint_vol :
      IntegrableOn (fun y ↦ (N : ℝ) * (volume.real (axisBox x y) * H.haarFun y))
        (unitCube d) volume := by
    have hint_poly :
        IntegrableOn (fun y ↦ (∏ i : Fin d, (y i - x i)) * H.haarFun y) (unitCube d) volume := by
      refine IntegrableOn.of_bound (by rw [volume_unitCube]; exact ENNReal.one_lt_top)
        ((Finset.measurable_prod _ fun i _ ↦
          (measurable_pi_apply i).sub measurable_const).mul
          H.measurable_haarFun).aestronglyMeasurable (∏ i : Fin d, (1 + |x i|)) ?_
      filter_upwards [ae_restrict_mem (measurableSet_unitCube d)] with y hy
      rw [Real.norm_eq_abs, abs_mul, Finset.abs_prod]
      have hpos (i : Fin d) : 0 < 1 + |x i| := by positivity
      have h1 : (∏ i : Fin d, |y i - x i|) ≤ ∏ i : Fin d, (1 + |x i|) := by
        rw [← div_le_one (Finset.prod_pos fun i _ ↦ hpos i), ← Finset.prod_div_distrib]
        refine Finset.prod_le_one₀ (fun i _ ↦ by positivity) fun i _ ↦ ?_
        rw [div_le_one (hpos i)]; have hyi := mem_unitCube.mp hy i
        linarith [abs_sub (y i) (x i), abs_of_nonneg hyi.1, hyi.2]
      exact (mul_le_mul h1 (H.abs_haarFun_le_one y) (abs_nonneg _)
        (Finset.prod_nonneg fun _ _ ↦ by positivity)).trans_eq (mul_one _)
    exact (hint_poly.congr_fun (fun y hy ↦ (hvol_eq hy).symm)
      (measurableSet_unitCube d)).const_mul _
  have hsplit : (fun y ↦ localDiscrepancy P (axisBox x y) * H.haarFun y) =
      fun y ↦ (∑ k : Fin N, (axisBox x y).indicator (1 : (Fin d → ℝ) → ℝ) (P k) * H.haarFun y) -
        (N : ℝ) * (volume.real (axisBox x y) * H.haarFun y) := by
    ext y; rw [localDiscrepancy_def, cast_pointCount_eq_sum_indicator, sub_mul, Finset.sum_mul]
    ring
  rw [haarInner_def, hsplit,
    integral_sub (integrable_finsetSum Finset.univ fun k _ ↦ hint_pt k) hint_vol,
    integral_finsetSum Finset.univ fun k _ ↦ hint_pt k, integral_const_mul]
  have hpt_zero (k : Fin N) :
      ∫ y in unitCube d, (axisBox x y).indicator (1 : (Fin d → ℝ) → ℝ) (P k) * H.haarFun y = 0 := by
    rw [hpt_eq k, setIntegral_unitCube_prod (fun i t ↦
      (Set.Ico (x i) t).indicator (1 : ℝ → ℝ) (P k i) * haar1D (s i + 1) (p i) t)]
    have hnot : P k ∉ B.toSet := hempty k
    rw [DyadicBox.mem_toSet, not_forall] at hnot; obtain ⟨i₀, hi₀⟩ := hnot
    exact Finset.prod_eq_zero (Finset.mem_univ i₀)
      (setIntegral_Ico_indicator_Ico_mul_haar1D_eq_zero (hp i₀) hi₀)
  have hvol_val : ∫ y in unitCube d, volume.real (axisBox x y) * H.haarFun y =
      (-1 : ℝ) ^ d * ∏ i : Fin d, (2 : ℝ) ^ (-2 * (s i : ℤ) - 2) := by
    rw [setIntegral_congr_fun (measurableSet_unitCube d) hvol_eq]
    have hEq : (fun y ↦ (∏ i : Fin d, (y i - x i)) * H.haarFun y) =
        fun y ↦ ∏ i : Fin d, (y i - x i) * haar1D (s i + 1) (p i) (y i) := by
      ext y; rw [HaarIndex.haarFun_def, ← Finset.prod_mul_distrib]
    rw [hEq, setIntegral_unitCube_prod (fun i t ↦ (t - x i) * haar1D (s i + 1) (p i) t)]
    calc ∏ i : Fin d, ∫ t in Set.Ico (0 : ℝ) 1, (t - x i) * haar1D (s i + 1) (p i) t
        = ∏ i : Fin d, -((2 : ℝ) ^ (-2 * (s i : ℤ) - 2)) :=
          Finset.prod_congr rfl fun i _ ↦ setIntegral_Ico_sub_mul_haar1D_succ (hp i) (x i)
      _ = ∏ i : Fin d, (-1 : ℝ) * (2 : ℝ) ^ (-2 * (s i : ℤ) - 2) :=
          Finset.prod_congr rfl fun i _ ↦ neg_eq_neg_one_mul _
      _ = (-1 : ℝ) ^ d * ∏ i : Fin d, (2 : ℝ) ^ (-2 * (s i : ℤ) - 2) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [Finset.sum_eq_zero fun k _ ↦ hpt_zero k, hvol_val, zero_sub, pow_succ]; ring

/-- Normalized squared Haar contribution of an empty dyadic box `⟨s, p⟩` with
`x i ≤ p i * 2^(-s i)`. -/
theorem haarInner_localDiscrepancy_axisBox_sq_div_haarNormSq {d N : ℕ} (P : Fin N → Fin d → ℝ)
    (x : Fin d → ℝ) {s p : Fin d → ℕ} (hp : ∀ i, p i < 2 ^ (s i))
    (hx : ∀ i, x i ≤ (p i : ℝ) * (2 : ℝ) ^ (-(s i : ℤ)))
    (hempty : ∀ k : Fin N, P k ∉ (⟨s, fun i ↦ (p i : ℤ)⟩ : DyadicBox d).toSet) :
    (haarInner (fun y ↦ localDiscrepancy P (axisBox x y)) ⟨fun i ↦ s i + 1, p⟩) ^ 2 /
        haarNormSq ⟨fun i ↦ s i + 1, p⟩ =
      (N : ℝ) ^ 2 / (16 : ℝ) ^ d * (2 : ℝ) ^ (-3 * ((∑ i : Fin d, s i : ℕ) : ℤ)) := by
  let H : HaarIndex d := ⟨fun i ↦ s i + 1, p⟩
  have hnorm : haarNormSq H = (2 : ℝ) ^ (-((∑ i : Fin d, s i : ℕ) : ℤ)) := by
    rw [haarNormSq_eq_prod]
    calc ∏ i : Fin d, ∫ t in Set.Ico (0 : ℝ) 1,
            haar1D (s i + 1) (p i) t * haar1D (s i + 1) (p i) t
        = ∏ i : Fin d, (2 : ℝ) ^ (-(s i : ℤ)) :=
          Finset.prod_congr rfl fun i _ ↦ by
            rw [setIntegral_Ico_haar1D_mul_haar1D_self (by simpa using hp i)]; simp
      _ = (2 : ℝ) ^ (-((∑ i : Fin d, s i : ℕ) : ℤ)) := by
          simp_rw [zpow_neg, zpow_natCast]
          rw [Finset.prod_inv_distrib, Finset.prod_pow_eq_pow_sum]
  have hprod : ∏ i : Fin d, (2 : ℝ) ^ (-2 * (s i : ℤ) - 2) =
      (1 / (4 : ℝ) ^ d) * (2 : ℝ) ^ (-2 * ((∑ i : Fin d, s i : ℕ) : ℤ)) := by
    have hterm (i : Fin d) :
        (2 : ℝ) ^ (-2 * (s i : ℤ) - 2) = (1 / 4 : ℝ) * (((2 : ℝ) ^ (s i)) ^ 2)⁻¹ := by
      rw [zpow_sub₀ two_ne_zero, show (-2 : ℤ) * (s i : ℤ) = -((2 * s i : ℕ) : ℤ) by
        push_cast; ring, zpow_neg, zpow_natCast, show (2 : ℝ) ^ (2 : ℤ) = 4 by norm_num,
        pow_mul', div_eq_mul_inv]; ring
    simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Finset.prod_inv_distrib, Finset.prod_pow, Finset.prod_pow_eq_pow_sum, one_div, inv_pow]
    congr 1; rw [← pow_mul, ← zpow_natCast, ← zpow_neg]; congr 2; push_cast; ring
  rw [haarInner_localDiscrepancy_axisBox_eq P x hp hx hempty, hprod, hnorm]
  have h16 : (16 : ℝ) ^ d = ((4 : ℝ) ^ d) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hsign : ((-1 : ℝ) ^ (d + 1)) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hzpow : ((2 : ℝ) ^ (-2 * ((∑ i : Fin d, s i : ℕ) : ℤ))) ^ 2 /
      (2 : ℝ) ^ (-((∑ i : Fin d, s i : ℕ) : ℤ)) =
      (2 : ℝ) ^ (-3 * ((∑ i : Fin d, s i : ℕ) : ℤ)) := by
    rw [sq, ← zpow_add₀ two_ne_zero, ← zpow_sub₀ two_ne_zero]; congr 1; ring
  calc ((-1 : ℝ) ^ (d + 1) * (N : ℝ) *
          (1 / (4 : ℝ) ^ d * (2 : ℝ) ^ (-2 * ((∑ i : Fin d, s i : ℕ) : ℤ)))) ^ 2 /
        (2 : ℝ) ^ (-((∑ i : Fin d, s i : ℕ) : ℤ))
      = ((-1 : ℝ) ^ (d + 1)) ^ 2 * ((N : ℝ) ^ 2 / ((4 : ℝ) ^ d) ^ 2) *
          (((2 : ℝ) ^ (-2 * ((∑ i : Fin d, s i : ℕ) : ℤ))) ^ 2 /
            (2 : ℝ) ^ (-((∑ i : Fin d, s i : ℕ) : ℤ))) := by ring
    _ = (N : ℝ) ^ 2 / (16 : ℝ) ^ d * (2 : ℝ) ^ (-3 * ((∑ i : Fin d, s i : ℕ) : ℤ)) := by
          rw [hsign, one_mul, h16, hzpow]

/-! ### 3. Counting Positive-Order Shapes and Empty Upper-Half Dyadic Boxes -/

private noncomputable def lowerHalfCube (d : ℕ) : Set (Fin d → ℝ) :=
  Set.pi Set.univ fun _ ↦ Set.Ico (0 : ℝ) (1 / 2)

private noncomputable def upperHalfCube (d : ℕ) : Set (Fin d → ℝ) :=
  Set.pi Set.univ fun _ ↦ Set.Ico (1 / 2 : ℝ) 1

private lemma lowerHalfCube_subset_unitCube (d : ℕ) : lowerHalfCube d ⊆ unitCube d :=
  fun _ hx ↦ mem_unitCube.mpr fun i ↦
    ⟨(hx i (Set.mem_univ i)).1, (hx i (Set.mem_univ i)).2.trans (by norm_num)⟩

private lemma upperHalfCube_subset_unitCube (d : ℕ) : upperHalfCube d ⊆ unitCube d :=
  fun _ hy ↦ mem_unitCube.mpr fun i ↦
    ⟨(by norm_num : (0 : ℝ) ≤ 1 / 2).trans (hy i (Set.mem_univ i)).1, (hy i (Set.mem_univ i)).2⟩

private def positiveShapes (d m : ℕ) : Finset (Fin d → ℕ) :=
  (haarShapeFinset d m m).filter fun s ↦ ∀ i, 1 ≤ s i

private lemma card_positiveShapes {d m : ℕ} (hd : 1 ≤ d) (hm : d + 1 ≤ m) :
    (positiveShapes d m).card = (m - 1).choose (d - 1) := by
  let shift : (Fin d → ℕ) ↪ (Fin d → ℕ) :=
    ⟨fun t i ↦ t i + 1, fun _ _ h ↦ funext fun i ↦ Nat.succ.inj (congrFun h i)⟩
  have hmap : positiveShapes d m = (haarShapeFinset d (m - d) (m - d)).map shift := by
    ext s; simp only [positiveShapes, Finset.mem_filter, mem_haarShapeFinset, Finset.mem_map]
    refine ⟨fun ⟨⟨hle1, hle2⟩, hpos⟩ ↦ ?_, fun ⟨t, ⟨ht1, ht2⟩, hEq⟩ ↦ ?_⟩
    · refine ⟨fun i ↦ s i - 1, ?_, funext fun i ↦ Nat.sub_add_cancel (hpos i)⟩
      have hsum : (∑ i : Fin d, (s i - 1)) + d = ∑ i : Fin d, s i := by
        calc (∑ i : Fin d, (s i - 1)) + d
            = ∑ i : Fin d, ((s i - 1) + 1) := by
              rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                smul_eq_mul, mul_one]
          _ = ∑ i : Fin d, s i := Finset.sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (hpos i)
      dsimp only; omega
    · subst hEq
      have hsum : ∑ i : Fin d, (t i + 1) = (∑ i : Fin d, t i) + d := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          smul_eq_mul, mul_one]
      refine ⟨⟨?_, ?_⟩, fun i ↦ Nat.succ_le_succ (Nat.zero_le _)⟩
      · change m ≤ ∑ i : Fin d, (t i + 1); omega
      · change ∑ i : Fin d, (t i + 1) ≤ m; omega
  rw [hmap, Finset.card_map]
  set k : ℕ := m - d with hk_def
  have hunion : haarShapeFinset d 1 k =
      haarShapeFinset d 1 (k - 1) ∪ haarShapeFinset d k k := by
    ext s; simp only [Finset.mem_union, mem_haarShapeFinset]; omega
  have hdisj : Disjoint (haarShapeFinset d 1 (k - 1)) (haarShapeFinset d k k) := by
    rw [Finset.disjoint_left]; intro s hs1 hs2; rw [mem_haarShapeFinset] at hs1 hs2; omega
  have hcard := congrArg Finset.card hunion
  rw [Finset.card_union_of_disjoint hdisj, ← haarShapeCount_def, ← haarShapeCount_def,
    haarShapeCount_eq_choose_sub_one, haarShapeCount_eq_choose_sub_one] at hcard
  obtain ⟨k', hk'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  obtain ⟨d', hd'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  have hpascal : (k + d).choose d = (k - 1 + d).choose (d - 1) + (k - 1 + d).choose d := by
    simp only [hk', hd', Nat.succ_sub_one]
    rw [show k'.succ + d'.succ = (k' + d'.succ) + 1 by omega, Nat.choose_succ_succ]
  have hpos_ch : 1 ≤ (k - 1 + d).choose d := Nat.choose_pos (by omega)
  have htarget : k - 1 + d = m - 1 := by omega
  rw [htarget] at hpascal hcard hpos_ch; omega

private def upperPositions {d : ℕ} (s : Fin d → ℕ) : Finset (Fin d → ℕ) :=
  Fintype.piFinset fun i : Fin d ↦ Finset.Ico (2 ^ (s i - 1)) (2 ^ (s i))

private lemma card_upperPositions {d m : ℕ} {s : Fin d → ℕ} (hs : s ∈ positiveShapes d m) :
    (upperPositions s).card = 2 ^ (m - d) := by
  simp only [positiveShapes, Finset.mem_filter, mem_haarShapeFinset] at hs
  have hcard_i (i : Fin d) : (Finset.Ico (2 ^ (s i - 1)) (2 ^ (s i))).card = 2 ^ (s i - 1) := by
    rw [Nat.card_Ico]
    have hpow : 2 ^ (s i) = 2 * 2 ^ (s i - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel (hs.2 i), pow_succ, mul_comm]
    omega
  rw [upperPositions, Fintype.card_piFinset]; simp_rw [hcard_i, Finset.prod_pow_eq_pow_sum]
  congr 1
  have hsum : (∑ i : Fin d, (s i - 1)) + d = ∑ i : Fin d, s i := by
    calc (∑ i : Fin d, (s i - 1)) + d
        = ∑ i : Fin d, ((s i - 1) + 1) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            smul_eq_mul, mul_one]
      _ = ∑ i : Fin d, s i := Finset.sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (hs.2 i)
  omega

private lemma half_le_dyadic_left {s p : ℕ} (hs : 1 ≤ s) (hp1 : 2 ^ (s - 1) ≤ p) :
    (1 / 2 : ℝ) ≤ (p : ℝ) * (2 : ℝ) ^ (-(s : ℤ)) := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (-(s : ℤ)) := zpow_pos two_pos _
  have hcast : ((2 ^ (s - 1) : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp1
  have hhalf : ((2 ^ (s - 1) : ℕ) : ℝ) * (2 : ℝ) ^ (-(s : ℤ)) = 1 / 2 := by
    rw [Nat.cast_pow, Nat.cast_ofNat, zpow_neg, zpow_natCast]
    have hpow : (2 : ℝ) ^ s = 2 * (2 : ℝ) ^ (s - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hs, pow_succ, mul_comm]
    rw [hpow]; field_simp
  exact hhalf ▸ mul_le_mul_of_nonneg_right hcast hpos.le

private noncomputable def emptyUpperPositions {d N : ℕ} (P : Fin N → Fin d → ℝ)
    (s : Fin d → ℕ) : Finset (Fin d → ℕ) := by
  classical
  exact (upperPositions s).filter fun p ↦
    ∀ k : Fin N, P k ∉ (⟨s, fun i ↦ (p i : ℤ)⟩ : DyadicBox d).toSet

private lemma mem_emptyUpperPositions {d N : ℕ} {P : Fin N → Fin d → ℝ} {s p : Fin d → ℕ} :
    p ∈ emptyUpperPositions P s ↔
      p ∈ upperPositions s ∧ ∀ k : Fin N, P k ∉ (⟨s, fun i ↦ (p i : ℤ)⟩ : DyadicBox d).toSet := by
  classical simp [emptyUpperPositions]

private lemma emptyUpperPositions_card_ge {d N m : ℕ} (P : Fin N → Fin d → ℝ)
    {s : Fin d → ℕ} (hs : s ∈ positiveShapes d m) (hN_le : 2 * N ≤ 2 ^ (m - d))
    (hmd : 1 ≤ m - d) :
    2 ^ (m - d - 1) ≤ (emptyUpperPositions P s).card := by
  classical
  let pred (p : Fin d → ℕ) : Prop :=
    ∀ k : Fin N, P k ∉ (⟨s, fun i ↦ (p i : ℤ)⟩ : DyadicBox d).toSet
  have hempty_eq : emptyUpperPositions P s = (upperPositions s).filter pred := by
    ext p; simp [mem_emptyUpperPositions, pred]
  let hitPos := (upperPositions s).filter fun p ↦ ¬ pred p
  have hpart : (emptyUpperPositions P s).card + hitPos.card = (upperPositions s).card := by
    rw [hempty_eq]; exact Finset.card_filter_add_card_filter_not pred
  have hhit_le : hitPos.card ≤ N := by
    rcases Nat.eq_zero_or_pos N with rfl | hNpos
    · have hempty_hit : hitPos = ∅ :=
        Finset.eq_empty_iff_forall_notMem.mpr fun p hp ↦ by simp [hitPos, pred] at hp
      simp [hempty_hit]
    · let pick (p : Fin d → ℕ) : Fin N :=
        if h : ∃ k : Fin N, P k ∈ (⟨s, fun i ↦ (p i : ℤ)⟩ : DyadicBox d).toSet then
          Classical.choose h
        else ⟨0, hNpos⟩
      have hinj : Set.InjOn pick (hitPos : Set (Fin d → ℕ)) := by
        intro p₁ hp₁ p₂ hp₂ hEq
        have h1 : ∃ k : Fin N, P k ∈ (⟨s, fun i ↦ (p₁ i : ℤ)⟩ : DyadicBox d).toSet := by
          have := (Finset.mem_filter.mp hp₁).2; dsimp only [pred] at this; push Not at this
          exact this
        have h2 : ∃ k : Fin N, P k ∈ (⟨s, fun i ↦ (p₂ i : ℤ)⟩ : DyadicBox d).toSet := by
          have := (Finset.mem_filter.mp hp₂).2; dsimp only [pred] at this; push Not at this
          exact this
        have hk1 : P (pick p₁) ∈ (⟨s, fun i ↦ (p₁ i : ℤ)⟩ : DyadicBox d).toSet := by
          simpa only [pick, h1, ↓reduceDIte] using Classical.choose_spec h1
        have hk2 : P (pick p₂) ∈ (⟨s, fun i ↦ (p₂ i : ℤ)⟩ : DyadicBox d).toSet := by
          simpa only [pick, h2, ↓reduceDIte] using Classical.choose_spec h2
        rw [← hEq] at hk2
        ext i; by_contra hne
        exact Set.disjoint_left.mp
          (disjoint_dyadicInterval1D_of_ne (ℓ := (s i : ℤ))
            (show (p₁ i : ℤ) ≠ (p₂ i : ℤ) from by exact_mod_cast hne))
          (DyadicBox.mem_toSet.mp hk1 i) (DyadicBox.mem_toSet.mp hk2 i)
      simpa using Finset.card_le_card_of_injOn pick (fun _ _ ↦ Finset.mem_univ _) hinj
  have hpow : 2 ^ (m - d) = 2 * 2 ^ (m - d - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hmd, pow_succ, mul_comm]
  rw [card_upperPositions hs] at hpart; omega

/-! ### 4. Core Slice and Integrated Roth Lower Bounds -/

private lemma integrableOn_localDiscrepancy_sq_on_sub {d N : ℕ} (P : Fin N → Fin d → ℝ)
    {x : Fin d → ℝ} (hx : x ∈ unitCube d) {S : Set (Fin d → ℝ)}
    (hS_meas : MeasurableSet S) (hS_sub : S ⊆ unitCube d)
    (hS_ge : ∀ y ∈ S, ∀ i : Fin d, x i ≤ y i) :
    IntegrableOn (fun y ↦ (localDiscrepancy P (axisBox x y)) ^ 2) S volume ∧
      AEStronglyMeasurable (fun y ↦ localDiscrepancy P (axisBox x y)) (volume.restrict S) := by
  let g (y : Fin d → ℝ) : ℝ :=
    (∑ k : Fin N, ∏ i : Fin d, (Set.Ico (x i) (y i)).indicator (1 : ℝ → ℝ) (P k i)) -
      (N : ℝ) * ∏ i : Fin d, (y i - x i)
  have hg_meas : Measurable g :=
    (Finset.measurable_sum _ fun k _ ↦ Finset.measurable_prod _ fun i _ ↦
      (measurable_indicator_Ico_right (x i) (P k i)).comp (measurable_pi_apply i)).sub
      (measurable_const.mul
        (Finset.measurable_prod _ fun i _ ↦ (measurable_pi_apply i).sub measurable_const))
  have hfm : AEStronglyMeasurable (fun y ↦ localDiscrepancy P (axisBox x y)) (volume.restrict S) :=
    hg_meas.aestronglyMeasurable.congr ((ae_restrict_mem hS_meas).mono fun y hy ↦ by
      dsimp only [g]
      rw [localDiscrepancy_def, volume_real_axisBox (hS_ge y hy), cast_pointCount_eq_sum_indicator,
        axisBox_def]; simp_rw [indicator_pi_eq_prod])
  have hS_fin : volume S < ⊤ :=
    (measure_mono hS_sub).trans_lt (by rw [volume_unitCube]; exact ENNReal.one_lt_top)
  refine ⟨IntegrableOn.of_bound hS_fin (hfm.pow 2) ((N : ℝ) ^ 2) ?_, hfm⟩
  filter_upwards [ae_restrict_mem hS_meas] with y hy
  have hvol : volume.real (axisBox x y) ≤ 1 := by
    rw [volume_real_axisBox (hS_ge y hy)]
    refine Finset.prod_le_one₀ (fun i _ ↦ sub_nonneg.mpr (hS_ge y hy i)) fun i _ ↦ ?_
    linarith [(mem_unitCube.mp hx i).1, (mem_unitCube.mp (hS_sub hy) i).2]
  rw [Real.norm_eq_abs, abs_sq]
  exact sq_le_sq.mpr ((abs_localDiscrepancy_le P hvol).trans (le_abs_self _))

private lemma upperHalfCube_integral_ge_choose {d N : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N)
    (P : Fin N → Fin d → ℝ) {x : Fin d → ℝ} (hx : x ∈ lowerHalfCube d) :
    (((Nat.log 2 (2 * N) + d).choose (d - 1) : ℕ) : ℝ) / (2 : ℝ) ^ (7 * d + 5) ≤
      ∫ y in upperHalfCube d, (localDiscrepancy P (axisBox x y)) ^ 2 := by
  classical
  set r : ℕ := Nat.log 2 (2 * N) with hr_def
  set m : ℕ := r + d + 1 with hm_def
  have hr_ge : 1 ≤ r := Nat.le_log_of_pow_le (by norm_num) (by omega)
  have hr_le : 2 ^ r ≤ 2 * N := Nat.pow_log_le_self 2 (by omega)
  have hr_lt : 2 * N < 2 ^ (r + 1) := Nat.lt_pow_succ_log_self (by norm_num) (2 * N)
  let mkHaar (s : Fin d → ℕ) : (Fin d → ℕ) ↪ HaarIndex d :=
    ⟨fun p ↦ ⟨fun i ↦ s i + 1, p⟩, fun _ _ h ↦ by cases h; rfl⟩
  let F : Finset (HaarIndex d) :=
    (positiveShapes d m).biUnion fun s ↦ (emptyUpperPositions P s).map (mkHaar s)
  have hdisj : Set.PairwiseDisjoint (positiveShapes d m : Set (Fin d → ℕ))
      fun s ↦ (emptyUpperPositions P s).map (mkHaar s) := by
    intro s₁ _ s₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]
    intro H h1 h2; rw [Finset.mem_map] at h1 h2
    rcases h1 with ⟨_, _, rfl⟩; rcases h2 with ⟨_, _, hEq⟩
    apply hne; ext i; exact Nat.succ.inj (congrFun (congrArg HaarIndex.shape hEq) i).symm
  have hF_valid : ∀ H ∈ F, H.InUnitCube ∧ H.suppSet ⊆ upperHalfCube d := by
    intro H hH; rw [Finset.mem_biUnion] at hH; rcases hH with ⟨s, hs, hH'⟩
    rw [Finset.mem_map] at hH'; rcases hH' with ⟨p, hp, rfl⟩
    simp only [positiveShapes, Finset.mem_filter, mem_haarShapeFinset] at hs
    rw [mem_emptyUpperPositions] at hp
    simp only [upperPositions, Fintype.mem_piFinset, Finset.mem_Ico] at hp
    refine ⟨fun i ↦ ?_, fun y hy i _ ↦ ?_⟩
    · change p i < haarPosBound (s i + 1); rw [haarPosBound_succ]; exact (hp.1 i).2
    have hne : haar1D (s i + 1) (p i) (y i) ≠ 0 := fun h0 ↦
      (HaarIndex.mem_suppSet.mp hy).2
        (by rw [HaarIndex.haarFun_def]; exact Finset.prod_eq_zero (Finset.mem_univ i) h0)
    have hmem : y i ∈ dyadicInterval1D (s i : ℤ) (p i : ℤ) :=
      by_contra fun hnot ↦ hne (haar1D_succ_eq_zero_of_notMem hnot)
    exact ⟨(half_le_dyadic_left (hs.2 i) (hp.1 i).1).trans (mem_dyadicInterval1D.mp hmem).1,
      (dyadicInterval1D_subset_Ico (ℓ := s i) (a := (p i : ℤ)) (Int.natCast_nonneg _)
        (by exact_mod_cast (hp.1 i).2) hmem).2⟩
  have hU_meas : MeasurableSet (upperHalfCube d) := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico
  have hint := integrableOn_localDiscrepancy_sq_on_sub P (lowerHalfCube_subset_unitCube d hx)
    hU_meas (upperHalfCube_subset_unitCube d) fun y hy i ↦
      (hx i (Set.mem_univ i)).2.le.trans (hy i (Set.mem_univ i)).1
  have hbes := haar_bessel_inequality_of_suppSet_subset hU_meas
    (upperHalfCube_subset_unitCube d) hF_valid hint.1 hint.2
  have hsum_eq : ∑ H ∈ F,
      (haarInner (fun y ↦ localDiscrepancy P (axisBox x y)) H) ^ 2 / haarNormSq H =
      ∑ s ∈ positiveShapes d m, ((emptyUpperPositions P s).card : ℝ) *
        ((N : ℝ) ^ 2 / (16 : ℝ) ^ d * (2 : ℝ) ^ (-3 * (m : ℤ))) := by
    rw [Finset.sum_biUnion hdisj]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [Finset.sum_map]
    have hterm : ∀ p ∈ emptyUpperPositions P s,
        (haarInner (fun y ↦ localDiscrepancy P (axisBox x y)) (mkHaar s p)) ^ 2 /
            haarNormSq (mkHaar s p) =
          (N : ℝ) ^ 2 / (16 : ℝ) ^ d * (2 : ℝ) ^ (-3 * (m : ℤ)) := by
      intro p hp
      have hs_mem := hs
      simp only [positiveShapes, Finset.mem_filter, mem_haarShapeFinset] at hs_mem
      rw [mem_emptyUpperPositions] at hp
      simp only [upperPositions, Fintype.mem_piFinset, Finset.mem_Ico] at hp
      have hval := haarInner_localDiscrepancy_axisBox_sq_div_haarNormSq P x (fun i ↦ (hp.1 i).2)
        (fun i ↦ (hx i (Set.mem_univ i)).2.le.trans (half_le_dyadic_left (hs_mem.2 i) (hp.1 i).1))
        hp.2
      rwa [le_antisymm hs_mem.1.2 hs_mem.1.1] at hval
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  have hsum_ge :
      (((r + d).choose (d - 1) : ℕ) : ℝ) * (2 : ℝ) ^ r *
          ((N : ℝ) ^ 2 / (16 : ℝ) ^ d * (2 : ℝ) ^ (-3 * (m : ℤ))) ≤
        ∑ s ∈ positiveShapes d m, ((emptyUpperPositions P s).card : ℝ) *
          ((N : ℝ) ^ 2 / (16 : ℝ) ^ d * (2 : ℝ) ^ (-3 * (m : ℤ))) := by
    have hcard_pos : (positiveShapes d m).card = (r + d).choose (d - 1) := by
      rw [card_positiveShapes hd (by omega), show m - 1 = r + d by omega]
    calc (((r + d).choose (d - 1) : ℕ) : ℝ) * (2 : ℝ) ^ r *
            ((N : ℝ) ^ 2 / (16 : ℝ) ^ d * (2 : ℝ) ^ (-3 * (m : ℤ)))
        = ∑ _s ∈ positiveShapes d m, (2 : ℝ) ^ r *
            ((N : ℝ) ^ 2 / (16 : ℝ) ^ d * (2 : ℝ) ^ (-3 * (m : ℤ))) := by
          rw [Finset.sum_const, nsmul_eq_mul, hcard_pos, mul_assoc]
      _ ≤ _ := Finset.sum_le_sum fun s hs ↦ by
          have hge : 2 ^ r ≤ (emptyUpperPositions P s).card := by
            simpa [show m - d - 1 = r by omega] using emptyUpperPositions_card_ge P hs
              (by rw [show m - d = r + 1 by omega]; exact hr_lt.le) (by omega)
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hge) (by positivity)
  have hN_ge : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ (d + 2) * (N : ℝ) := by
    have hnat : 2 ^ m ≤ 2 ^ (d + 2) * N := by
      calc 2 ^ m = 2 ^ (d + 1) * 2 ^ r := by rw [← pow_add]; congr 1; omega
        _ ≤ 2 ^ (d + 1) * (2 * N) := Nat.mul_le_mul_left _ hr_le
        _ = 2 ^ (d + 2) * N := by rw [pow_succ]; ring
    exact_mod_cast hnat
  have hcoeff_ge : 1 / (2 : ℝ) ^ (7 * d + 5) ≤
      (2 : ℝ) ^ r * ((N : ℝ) ^ 2 / (16 : ℝ) ^ d * (2 : ℝ) ^ (-3 * (m : ℤ))) := by
    have h16 : (16 : ℝ) ^ d = (2 : ℝ) ^ (4 * d) := by
      rw [show (16 : ℝ) = (2 : ℝ) ^ 4 by norm_num, ← pow_mul]
    have hzm : (2 : ℝ) ^ (-3 * (m : ℤ)) = ((2 : ℝ) ^ (3 * m))⁻¹ := by
      rw [show (-3 : ℤ) * (m : ℤ) = -((3 * m : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast]
    rw [h16, hzm, div_eq_mul_inv, div_eq_mul_inv, one_mul,
      inv_le_iff_one_le_mul₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (7 * d + 5))]
    have hmul_eq : (2 : ℝ) ^ r * ((N : ℝ) ^ 2 * ((2 : ℝ) ^ (4 * d))⁻¹ * ((2 : ℝ) ^ (3 * m))⁻¹) *
        (2 : ℝ) ^ (7 * d + 5) =
        ((2 : ℝ) ^ (7 * d + 5) * (2 : ℝ) ^ r * (N : ℝ) ^ 2) /
          ((2 : ℝ) ^ (4 * d) * (2 : ℝ) ^ (3 * m)) := by ring
    rw [hmul_eq, one_le_div (by positivity : (0 : ℝ) < (2 : ℝ) ^ (4 * d) * (2 : ℝ) ^ (3 * m))]
    have hN2 : (2 : ℝ) ^ (2 * m) ≤ (2 : ℝ) ^ (2 * d + 4) * (N : ℝ) ^ 2 := by
      have hsq := pow_le_pow_left₀ (by positivity) hN_ge 2
      rwa [← pow_mul, mul_pow, ← pow_mul, show m * 2 = 2 * m by omega,
        show (d + 2) * 2 = 2 * d + 4 by omega] at hsq
    calc (2 : ℝ) ^ (4 * d) * (2 : ℝ) ^ (3 * m)
        = (2 : ℝ) ^ (4 * d + m) * (2 : ℝ) ^ (2 * m) := by
          rw [← pow_add, ← pow_add]; congr 1; omega
      _ ≤ (2 : ℝ) ^ (4 * d + m) * ((2 : ℝ) ^ (2 * d + 4) * (N : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hN2 (by positivity)
      _ = (2 : ℝ) ^ (7 * d + 5) * (2 : ℝ) ^ r * (N : ℝ) ^ 2 := by
          rw [← mul_assoc, ← pow_add, ← pow_add]; congr 2; omega
  have hfinal : (((r + d).choose (d - 1) : ℕ) : ℝ) / (2 : ℝ) ^ (7 * d + 5) ≤
      (((r + d).choose (d - 1) : ℕ) : ℝ) * (2 : ℝ) ^ r *
        ((N : ℝ) ^ 2 / (16 : ℝ) ^ d * (2 : ℝ) ^ (-3 * (m : ℤ))) := by
    rw [div_eq_mul_inv, mul_assoc, ← one_div]
    exact mul_le_mul_of_nonneg_left hcoeff_ge (Nat.cast_nonneg _)
  exact hfinal.trans (hsum_ge.trans (hsum_eq ▸ hbes))

private lemma integrableOn_extreme_inner {d N : ℕ} (P : Fin N → Fin d → ℝ) :
    IntegrableOn (fun x : Fin d → ℝ ↦
      ∫ y in Set.pi Set.univ (fun i ↦ Set.Ioo (x i) 1),
        (localDiscrepancy P (axisBox x y)) ^ 2) (unitCube d) volume := by
  let μ : Measure (Fin d → ℝ) := volume.restrict (unitCube d)
  have hfin : IsFiniteMeasure μ := ⟨by rw [Measure.restrict_apply_univ, volume_unitCube]; simp⟩
  let ltSet : Set ((Fin d → ℝ) × (Fin d → ℝ)) := {q | ∀ i : Fin d, q.1 i < q.2 i}
  have hlt_meas : MeasurableSet ltSet := by
    rw [show ltSet = ⋂ i : Fin d, {q : (Fin d → ℝ) × (Fin d → ℝ) | q.1 i < q.2 i} by
      ext; simp [ltSet]]
    exact MeasurableSet.iInter fun i ↦ measurableSet_lt
      ((measurable_pi_apply i).comp measurable_fst) ((measurable_pi_apply i).comp measurable_snd)
  have hind_meas (p : ℝ) :
      Measurable fun q : ℝ × ℝ ↦ (Set.Ico q.1 q.2).indicator (1 : ℝ → ℝ) p := by
    have hfun : (fun q : ℝ × ℝ ↦ (Set.Ico q.1 q.2).indicator (1 : ℝ → ℝ) p) =
        Set.indicator {q : ℝ × ℝ | p ∈ Set.Ico q.1 q.2} (fun _ ↦ (1 : ℝ)) := by
      ext q; by_cases h : p ∈ Set.Ico q.1 q.2
      · rw [Set.indicator_of_mem h,
          Set.indicator_of_mem (s := {q : ℝ × ℝ | p ∈ Set.Ico q.1 q.2}) h]; rfl
      · rw [Set.indicator_of_notMem h,
          Set.indicator_of_notMem (s := {q : ℝ × ℝ | p ∈ Set.Ico q.1 q.2}) h]
    rw [hfun]
    exact measurable_const.indicator ((measurableSet_le measurable_fst measurable_const).inter
      (measurableSet_lt measurable_const measurable_snd))
  let F : (Fin d → ℝ) × (Fin d → ℝ) → ℝ := ltSet.indicator fun q ↦
    ((∑ k : Fin N, ∏ i : Fin d, (Set.Ico (q.1 i) (q.2 i)).indicator (1 : ℝ → ℝ) (P k i)) -
      (N : ℝ) * ∏ i : Fin d, (q.2 i - q.1 i)) ^ 2
  have hF_meas : Measurable F :=
    (((Finset.measurable_sum _ fun k _ ↦ Finset.measurable_prod _ fun i _ ↦
      (hind_meas (P k i)).comp (((measurable_pi_apply i).comp measurable_fst).prodMk
        ((measurable_pi_apply i).comp measurable_snd))).sub
      (measurable_const.mul (Finset.measurable_prod _ fun i _ ↦
        ((measurable_pi_apply i).comp measurable_snd).sub
          ((measurable_pi_apply i).comp measurable_fst)))).pow_const 2).indicator hlt_meas
  have hmem : ∀ᵐ q ∂(μ.prod μ), q.1 ∈ unitCube d ∧ q.2 ∈ unitCube d :=
    (Measure.ae_prod_iff_ae_ae
      (((measurableSet_unitCube d).preimage measurable_fst).inter
        ((measurableSet_unitCube d).preimage measurable_snd))).mpr
      ((ae_restrict_mem (measurableSet_unitCube d)).mono fun _ hx ↦
        (ae_restrict_mem (measurableSet_unitCube d)).mono fun _ hy ↦ ⟨hx, hy⟩)
  have hF_int : Integrable F (μ.prod μ) := by
    refine Integrable.of_bound hF_meas.aestronglyMeasurable ((N : ℝ) ^ 2)
      (hmem.mono fun q ⟨hx, hy⟩ ↦ ?_)
    rw [Real.norm_eq_abs]; by_cases hq : q ∈ ltSet
    · have hle : ∀ i, q.1 i ≤ q.2 i := fun i ↦ (hq i).le
      have hF_eq : F q = (localDiscrepancy P (axisBox q.1 q.2)) ^ 2 := by
        dsimp only [F]; rw [Set.indicator_of_mem hq, localDiscrepancy_def, volume_real_axisBox hle,
          cast_pointCount_eq_sum_indicator, axisBox_def]; simp_rw [indicator_pi_eq_prod]
      have hvol : volume.real (axisBox q.1 q.2) ≤ 1 := by
        rw [volume_real_axisBox hle]
        refine Finset.prod_le_one₀ (fun i _ ↦ sub_nonneg.mpr (hle i)) fun i _ ↦ ?_
        linarith [(mem_unitCube.mp hx i).1, (mem_unitCube.mp hy i).2]
      rw [hF_eq, abs_sq]
      exact sq_le_sq.mpr ((abs_localDiscrepancy_le P hvol).trans (le_abs_self _))
    · simp only [F, Set.indicator_of_notMem hq, abs_zero]; positivity
  refine hF_int.integral_prod_left.congr
    ((ae_restrict_mem (measurableSet_unitCube d)).mono fun x hx ↦ ?_)
  have hsub : Set.pi Set.univ (fun i ↦ Set.Ioo (x i) 1) ⊆ unitCube d := fun y hy ↦
    mem_unitCube.mpr fun i ↦
      ⟨(mem_unitCube.mp hx i).1.trans (hy i (Set.mem_univ i)).1.le, (hy i (Set.mem_univ i)).2⟩
  dsimp only; change ∫ y in unitCube d, F (x, y) = _
  rw [← Set.inter_eq_right.mpr hsub,
    ← setIntegral_indicator (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo)]
  refine setIntegral_congr_fun (measurableSet_unitCube d) fun y hy ↦ ?_
  by_cases hxy : ∀ i, x i < y i
  · have hyS : y ∈ Set.pi Set.univ (fun i ↦ Set.Ioo (x i) 1) :=
      fun i _ ↦ ⟨hxy i, (mem_unitCube.mp hy i).2⟩
    dsimp only [F]
    rw [Set.indicator_of_mem hyS, Set.indicator_of_mem (show (x, y) ∈ ltSet from hxy),
      localDiscrepancy_def, volume_real_axisBox (fun i ↦ (hxy i).le),
      cast_pointCount_eq_sum_indicator, axisBox_def]; simp_rw [indicator_pi_eq_prod]
  · have hyS : y ∉ Set.pi Set.univ (fun i ↦ Set.Ioo (x i) 1) :=
      fun h ↦ hxy fun i ↦ (h i (Set.mem_univ i)).1
    simp only [F, Set.indicator_of_notMem hyS,
      Set.indicator_of_notMem (show (x, y) ∉ ltSet from hxy)]

private lemma l2ExtremeDiscrepancySq_ge_choose {d N : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N)
    (P : Fin N → Fin d → ℝ) :
    (((Nat.log 2 (2 * N) + d).choose (d - 1) : ℕ) : ℝ) / (2 : ℝ) ^ (8 * d + 5) ≤
      l2ExtremeDiscrepancySq P := by
  set c : ℝ := (((Nat.log 2 (2 * N) + d).choose (d - 1) : ℕ) : ℝ) / (2 : ℝ) ^ (7 * d + 5)
  have houter := integrableOn_extreme_inner P
  have hstep1 : ∫ x in lowerHalfCube d, c ≤
      ∫ x in lowerHalfCube d, ∫ y in Set.pi Set.univ (fun i ↦ Set.Ioo (x i) 1),
        (localDiscrepancy P (axisBox x y)) ^ 2 := by
    refine setIntegral_mono_on
      (integrableOn_const ((measure_mono (lowerHalfCube_subset_unitCube d)).trans_lt
        (by rw [volume_unitCube]; exact ENNReal.one_lt_top)).ne)
      (houter.mono_set (lowerHalfCube_subset_unitCube d))
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico) fun x hx ↦ ?_
    have hsub_y : upperHalfCube d ⊆ Set.pi Set.univ (fun i ↦ Set.Ioo (x i) 1) := fun y hy i _ ↦
      ⟨(hx i (Set.mem_univ i)).2.trans_le (hy i (Set.mem_univ i)).1, (hy i (Set.mem_univ i)).2⟩
    have hsub_u : Set.pi Set.univ (fun i ↦ Set.Ioo (x i) 1) ⊆ unitCube d := fun y hy ↦
      mem_unitCube.mpr fun i ↦
        ⟨(hx i (Set.mem_univ i)).1.trans (hy i (Set.mem_univ i)).1.le, (hy i (Set.mem_univ i)).2⟩
    have hint_y := (integrableOn_localDiscrepancy_sq_on_sub P (lowerHalfCube_subset_unitCube d hx)
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo) hsub_u
      fun y hy i ↦ (hy i (Set.mem_univ i)).1.le).1
    exact (upperHalfCube_integral_ge_choose hd hN P hx).trans
      (setIntegral_mono_set hint_y (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
        (Filter.Eventually.of_forall hsub_y))
  have hstep2 : ∫ x in lowerHalfCube d, ∫ y in Set.pi Set.univ (fun i ↦ Set.Ioo (x i) 1),
        (localDiscrepancy P (axisBox x y)) ^ 2 ≤ l2ExtremeDiscrepancySq P := by
    rw [l2ExtremeDiscrepancySq_def]
    exact setIntegral_mono_set houter
      (Filter.Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
      (Filter.Eventually.of_forall (lowerHalfCube_subset_unitCube d))
  have hconst : ∫ _x in lowerHalfCube d, c =
      (((Nat.log 2 (2 * N) + d).choose (d - 1) : ℕ) : ℝ) / (2 : ℝ) ^ (8 * d + 5) := by
    have hvol : volume.real (lowerHalfCube d) = 1 / (2 : ℝ) ^ d := by
      rw [measureReal_def, lowerHalfCube, Real.volume_pi_Ico, ENNReal.toReal_prod]
      simp [sub_zero, one_div]
    rw [setIntegral_const, smul_eq_mul, hvol]; dsimp only [c]
    rw [one_div, inv_mul_eq_div, div_div, ← pow_add]; congr 2; omega
  exact hconst ▸ hstep1.trans hstep2

private lemma pow_le_factorial_mul_choose (a k : ℕ) :
    (a + 2) ^ k ≤ k.factorial * (a + k + 1).choose k := by
  rw [← Nat.descFactorial_eq_factorial_mul_choose]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show a + (k + 1) + 1 = (a + k + 1) + 1 by omega, Nat.succ_descFactorial_succ, pow_succ']
    exact Nat.mul_le_mul (by omega) ih

private lemma lt_two_pow_log_two_mul (N : ℕ) : N < 2 ^ Nat.log 2 (2 * N) := by
  have h := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (2 * N)
  rw [pow_succ] at h; omega

private lemma one_add_log_pow_le_factorial_mul_choose {d N : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N) :
    (1 + Real.log (N : ℝ)) ^ (d - 1) ≤
      ((d - 1).factorial : ℝ) * (((Nat.log 2 (2 * N) + d).choose (d - 1) : ℕ) : ℝ) := by
  set r : ℕ := Nat.log 2 (2 * N)
  have hlt_nat : N < 2 ^ r := lt_two_pow_log_two_mul N
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos zero_lt_two]
  have hlogN_le : Real.log (N : ℝ) ≤ (r : ℝ) := by
    calc Real.log (N : ℝ)
        ≤ Real.log ((2 : ℝ) ^ r) := Real.log_le_log hN_pos (by exact_mod_cast hlt_nat.le)
      _ = (r : ℝ) * Real.log 2 := Real.log_pow 2 r
      _ ≤ (r : ℝ) * 1 := mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg r)
      _ = (r : ℝ) := mul_one _
  have h1_le : 0 ≤ 1 + Real.log (N : ℝ) := by
    have : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
    linarith
  have hbase : 1 + Real.log (N : ℝ) ≤ ((r + 2 : ℕ) : ℝ) := by push_cast; linarith
  have hpow := pow_le_pow_left₀ h1_le hbase (d - 1)
  have hnat : (r + 2) ^ (d - 1) ≤ (d - 1).factorial * (r + d).choose (d - 1) := by
    simpa [show r + (d - 1) + 1 = r + d by omega] using pow_le_factorial_mul_choose r (d - 1)
  exact hpow.trans (by exact_mod_cast hnat)

private lemma sqrt_rpow_sub_one_div_two {d : ℕ} (hd : 1 ≤ d) {u : ℝ} (hu : 0 ≤ u) :
    Real.sqrt (u ^ (d - 1)) = u ^ (((d : ℝ) - 1) / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast u (d - 1), ← Real.rpow_mul hu,
    Nat.cast_sub hd, Nat.cast_one, mul_one_div]

/-! ### 5. Explicit and Asymptotic Roth Lower Bounds -/

/-- Explicit two-dimensional Haar lower bound for squared extreme $L_2$ discrepancy: for every
$N \ge 1$ and every $N$-point configuration $\mathcal{P}$ in $\mathbb{R}^2$,
$(L_{2, N}^{\mathrm{extr}}(\mathcal{P}))^2 \ge 2^{-21} (2 + \log_2 N)$. -/
theorem roth_lower_bound_l2ExtremeDiscrepancySq_two {N : ℕ} (hN : 1 ≤ N)
    (P : Fin N → Fin 2 → ℝ) :
    (1 / (2 : ℝ) ^ 21) * (2 + Real.logb 2 N) ≤ l2ExtremeDiscrepancySq P := by
  set r : ℕ := Nat.log 2 (2 * N)
  have hlt_nat : N < 2 ^ r := lt_two_pow_log_two_mul N
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hlogb_le : Real.logb 2 (N : ℝ) ≤ (r : ℝ) := by
    calc Real.logb 2 (N : ℝ)
        ≤ Real.logb 2 ((2 : ℝ) ^ r) :=
          Real.logb_le_logb_of_le one_lt_two hN_pos (by exact_mod_cast hlt_nat.le)
      _ = (r : ℝ) := by rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]
  have hbase : 2 + Real.logb 2 (N : ℝ) ≤ ((r + 2 : ℕ) : ℝ) := by push_cast; linarith
  have hch := l2ExtremeDiscrepancySq_ge_choose (d := 2) (by omega) hN P
  rw [show 2 - 1 = 1 by rfl, Nat.choose_one_right, show 8 * 2 + 5 = 21 by rfl] at hch
  calc (1 / (2 : ℝ) ^ 21) * (2 + Real.logb 2 (N : ℝ))
      ≤ (1 / (2 : ℝ) ^ 21) * ((r + 2 : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left hbase (by positivity)
    _ = ((r + 2 : ℕ) : ℝ) / (2 : ℝ) ^ 21 := by ring
    _ ≤ l2ExtremeDiscrepancySq P := hch

/-- Explicit $d$-dimensional Roth lower bound for squared extreme $L_2$ discrepancy: for every
$d \ge 1$, $N \ge 1$, and every $N$-point configuration $\mathcal{P}$ in $\mathbb{R}^d$,
$(L_{2, N}^{\mathrm{extr}}(\mathcal{P}))^2 \ge
\frac{(1 + \log N)^{d - 1}}{2^{8 d + 5} (d - 1)!}$. -/
theorem roth_lower_bound_l2ExtremeDiscrepancySq {d N : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N)
    (P : Fin N → Fin d → ℝ) :
    (1 / ((2 : ℝ) ^ (8 * d + 5) * ((d - 1).factorial : ℝ))) *
        (1 + Real.log (N : ℝ)) ^ (d - 1) ≤
      l2ExtremeDiscrepancySq P := by
  have hfac : (0 : ℝ) < ((d - 1).factorial : ℝ) := by positivity
  calc (1 / ((2 : ℝ) ^ (8 * d + 5) * ((d - 1).factorial : ℝ))) *
          (1 + Real.log (N : ℝ)) ^ (d - 1)
      ≤ (1 / ((2 : ℝ) ^ (8 * d + 5) * ((d - 1).factorial : ℝ))) *
          (((d - 1).factorial : ℝ) * (((Nat.log 2 (2 * N) + d).choose (d - 1) : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left (one_add_log_pow_le_factorial_mul_choose hd hN) (by positivity)
    _ = (((Nat.log 2 (2 * N) + d).choose (d - 1) : ℕ) : ℝ) / (2 : ℝ) ^ (8 * d + 5) := by
        field_simp [hfac.ne']
    _ ≤ l2ExtremeDiscrepancySq P := l2ExtremeDiscrepancySq_ge_choose hd hN P

/-- Explicit $d$-dimensional Roth lower bound for squared standard ($L_2$ star) discrepancy: for
every $d \ge 1$, $N \ge 1$, and every $N$-point configuration $\mathcal{P}$ in $\mathbb{R}^d$,
$(L_{2, N}(\mathcal{P}))^2 \ge \frac{(1 + \log N)^{d - 1}}{2^{7 d + 5} (d - 1)!}$. -/
theorem roth_lower_bound_l2StarDiscrepancySq {d N : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N)
    (P : Fin N → Fin d → ℝ) :
    (1 / ((2 : ℝ) ^ (7 * d + 5) * ((d - 1).factorial : ℝ))) *
        (1 + Real.log (N : ℝ)) ^ (d - 1) ≤
      l2StarDiscrepancySq P := by
  have h0 : (0 : Fin d → ℝ) ∈ lowerHalfCube d := fun _ _ ↦ ⟨le_rfl, by norm_num⟩
  have hslice := upperHalfCube_integral_ge_choose hd hN P h0
  have hint := (integrableOn_localDiscrepancy_sq_on_sub P (zero_mem_unitCube d)
    (measurableSet_unitCube d) Subset.rfl fun y hy i ↦ (mem_unitCube.mp hy i).1).1
  have hmono : ∫ y in upperHalfCube d, (localDiscrepancy P (axisBox 0 y)) ^ 2 ≤
      l2StarDiscrepancySq P := by
    rw [l2StarDiscrepancySq_def]
    exact setIntegral_mono_set hint (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
      (Filter.Eventually.of_forall (upperHalfCube_subset_unitCube d))
  have hfac : (0 : ℝ) < ((d - 1).factorial : ℝ) := by positivity
  calc (1 / ((2 : ℝ) ^ (7 * d + 5) * ((d - 1).factorial : ℝ))) *
          (1 + Real.log (N : ℝ)) ^ (d - 1)
      ≤ (1 / ((2 : ℝ) ^ (7 * d + 5) * ((d - 1).factorial : ℝ))) *
          (((d - 1).factorial : ℝ) * (((Nat.log 2 (2 * N) + d).choose (d - 1) : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left (one_add_log_pow_le_factorial_mul_choose hd hN) (by positivity)
    _ = (((Nat.log 2 (2 * N) + d).choose (d - 1) : ℕ) : ℝ) / (2 : ℝ) ^ (7 * d + 5) := by
        field_simp [hfac.ne']
    _ ≤ l2StarDiscrepancySq P := hslice.trans hmono

/-- Roth's lower bound for extreme $L_2$ discrepancy: for every dimension $d \ge 1$, there exists
$c_d > 0$ such that every $N$-point configuration $\mathcal{P}$ ($N \ge 1$) satisfies
$L_{2, N}^{\mathrm{extr}}(\mathcal{P}) \ge c_d (1 + \log N)^{(d - 1) / 2}$. -/
theorem roth_lower_bound_l2ExtremeDiscrepancy (d : ℕ) (hd : 1 ≤ d) :
    ∃ c : ℝ, 0 < c ∧ ∀ (N : ℕ), 1 ≤ N → ∀ (P : Fin N → Fin d → ℝ),
      c * (1 + Real.log (N : ℝ)) ^ (((d : ℝ) - 1) / 2) ≤ l2ExtremeDiscrepancy P := by
  let a : ℝ := 1 / ((2 : ℝ) ^ (8 * d + 5) * ((d - 1).factorial : ℝ))
  have ha : 0 < a := by positivity
  refine ⟨Real.sqrt a, Real.sqrt_pos.mpr ha, fun N hN P ↦ ?_⟩
  have hu : 0 ≤ 1 + Real.log (N : ℝ) := by
    have : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
    linarith
  rw [l2ExtremeDiscrepancy_def, ← sqrt_rpow_sub_one_div_two hd hu, ← Real.sqrt_mul ha.le]
  exact Real.sqrt_le_sqrt (roth_lower_bound_l2ExtremeDiscrepancySq hd hN P)

/-- Roth's lower bound for periodic $L_2$ discrepancy: for every dimension $d \ge 1$, there exists
$c_d > 0$ such that every $N$-point configuration $\mathcal{P}$ ($N \ge 1$) satisfies
$L_{2, N}^{\mathrm{per}}(\mathcal{P}) \ge c_d (1 + \log N)^{(d - 1) / 2}$. -/
theorem roth_lower_bound_l2PeriodicDiscrepancy (d : ℕ) (hd : 1 ≤ d) :
    ∃ c : ℝ, 0 < c ∧ ∀ (N : ℕ), 1 ≤ N → ∀ (P : Fin N → Fin d → ℝ),
      c * (1 + Real.log (N : ℝ)) ^ (((d : ℝ) - 1) / 2) ≤ l2PeriodicDiscrepancy P := by
  obtain ⟨c, hc, hbound⟩ := roth_lower_bound_l2ExtremeDiscrepancy d hd
  exact ⟨c, hc, fun N hN P ↦ (hbound N hN P).trans (l2ExtremeDiscrepancy_le_periodic P)⟩

/-- Roth's lower bound for standard ($L_2$ star) discrepancy: for every dimension $d \ge 1$, there
exists $c_d > 0$ such that every $N$-point configuration $\mathcal{P}$ ($N \ge 1$) satisfies
$L_{2, N}(\mathcal{P}) \ge c_d (1 + \log N)^{(d - 1) / 2}$. -/
theorem roth_lower_bound_l2StarDiscrepancy (d : ℕ) (hd : 1 ≤ d) :
    ∃ c : ℝ, 0 < c ∧ ∀ (N : ℕ), 1 ≤ N → ∀ (P : Fin N → Fin d → ℝ),
      c * (1 + Real.log (N : ℝ)) ^ (((d : ℝ) - 1) / 2) ≤ l2StarDiscrepancy P := by
  let a : ℝ := 1 / ((2 : ℝ) ^ (7 * d + 5) * ((d - 1).factorial : ℝ))
  have ha : 0 < a := by positivity
  refine ⟨Real.sqrt a, Real.sqrt_pos.mpr ha, fun N hN P ↦ ?_⟩
  have hu : 0 ≤ 1 + Real.log (N : ℝ) := by
    have : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
    linarith
  rw [l2StarDiscrepancy_def, ← sqrt_rpow_sub_one_div_two hd hu, ← Real.sqrt_mul ha.le]
  exact Real.sqrt_le_sqrt (roth_lower_bound_l2StarDiscrepancySq hd hN P)

end NumberTheory.Discrepancy
