module

public import PaperLib.Analysis.CoronaCauchyBeltrami.CauchyCurvature
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Uniform Local $L^2$ Testing Bound for the Lipschitz Cauchy Operator

This module proves the uniform scale-independent local $L^2$ testing estimate on compact
intervals for `Complex.lipschitzCauchyOp`, combining Melnikov curvature symmetry with
`Complex.lintegral_mengerCurvatureSq_lipschitzGraph_le`.
-/

@[expose] public section

open Set Metric MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace Complex

/-! ### 5. Uniform local $L^2$ testing bound on compact intervals -/

private noncomputable def sharpCauchyKernel (φ : ℝ → ℝ) (ε x y : ℝ) : ℂ :=
  if ε < ‖lipschitzGraphPt φ y - lipschitzGraphPt φ x‖ then
    (lipschitzGraphPt φ y - lipschitzGraphPt φ x)⁻¹
  else 0

private noncomputable def sharpCauchyOp (φ : ℝ → ℝ) (ε a b x : ℝ) : ℂ :=
  ∫ y in Set.Icc a b, sharpCauchyKernel φ ε x y

private noncomputable def sharpCauchyPair (φ : ℝ → ℝ) (ε x y z : ℝ) : ℂ :=
  sharpCauchyKernel φ ε x y * star (sharpCauchyKernel φ ε x z)

private noncomputable def sharpCauchyMain (φ : ℝ → ℝ) (ε x y z : ℝ) : ℝ :=
  if ε < ‖lipschitzGraphPt φ y - lipschitzGraphPt φ z‖ then
    (sharpCauchyPair φ ε x y z).re
  else 0

private noncomputable def sharpCauchyRem (φ : ℝ → ℝ) (ε x y z : ℝ) : ℝ :=
  if ‖lipschitzGraphPt φ y - lipschitzGraphPt φ z‖ ≤ ε then
    (sharpCauchyPair φ ε x y z).re
  else 0

private lemma continuous_lipschitzGraphPt {L₀ : ℝ≥0} {φ : ℝ → ℝ} (hφ : LipschitzWith L₀ φ) :
    Continuous (lipschitzGraphPt φ) :=
  Complex.continuous_ofReal.add
    (continuous_const.mul (Complex.continuous_ofReal.comp hφ.continuous))

private lemma measurable_sharpCauchyKernel {L₀ : ℝ≥0} {φ : ℝ → ℝ}
    (hφ : LipschitzWith L₀ φ) (ε : ℝ) :
    Measurable (Function.uncurry (sharpCauchyKernel φ ε)) := by
  have hγ := continuous_lipschitzGraphPt hφ
  have hdiff : Continuous (fun p : ℝ × ℝ ↦ lipschitzGraphPt φ p.2 - lipschitzGraphPt φ p.1) :=
    (hγ.comp continuous_snd).sub (hγ.comp continuous_fst)
  have hset : MeasurableSet {p : ℝ × ℝ | ε < ‖lipschitzGraphPt φ p.2 - lipschitzGraphPt φ p.1‖} :=
    measurableSet_lt measurable_const hdiff.norm.measurable
  exact Measurable.ite hset hdiff.measurable.inv measurable_const

private lemma norm_sharpCauchyKernel_le {φ : ℝ → ℝ} {ε : ℝ} (hε : 0 < ε) (x y : ℝ) :
    ‖sharpCauchyKernel φ ε x y‖ ≤ ε⁻¹ := by
  dsimp [sharpCauchyKernel]
  split_ifs with h
  · rw [norm_inv]
    exact (inv_le_inv₀ (hε.trans h) hε).mpr h.le
  · rw [norm_zero]; positivity

private lemma measurable_sharpCauchyPair {L₀ : ℝ≥0} {φ : ℝ → ℝ}
    (hφ : LipschitzWith L₀ φ) (ε : ℝ) :
    Measurable (fun q : (ℝ × ℝ) × ℝ ↦ sharpCauchyPair φ ε q.1.1 q.1.2 q.2) := by
  have hk := measurable_sharpCauchyKernel hφ ε
  have hm1 : Measurable (fun q : (ℝ × ℝ) × ℝ ↦ (q.1.1, q.1.2)) :=
    (measurable_fst.comp measurable_fst).prodMk (measurable_snd.comp measurable_fst)
  have hm2 : Measurable (fun q : (ℝ × ℝ) × ℝ ↦ (q.1.1, q.2)) :=
    (measurable_fst.comp measurable_fst).prodMk measurable_snd
  exact (hk.comp hm1).mul (continuous_star.measurable.comp (hk.comp hm2))

private lemma norm_sharpCauchyPair_le {φ : ℝ → ℝ} {ε : ℝ} (hε : 0 < ε) (x y z : ℝ) :
    ‖sharpCauchyPair φ ε x y z‖ ≤ ε⁻¹ ^ 2 := by
  dsimp [sharpCauchyPair]
  rw [norm_mul, RCLike.norm_conj, sq]
  exact mul_le_mul (norm_sharpCauchyKernel_le hε x y)
    (norm_sharpCauchyKernel_le hε x z) (norm_nonneg _) (by positivity)

private lemma measurable_sharpCauchyMain {L₀ : ℝ≥0} {φ : ℝ → ℝ}
    (hφ : LipschitzWith L₀ φ) (ε : ℝ) :
    Measurable (fun q : (ℝ × ℝ) × ℝ ↦ sharpCauchyMain φ ε q.1.1 q.1.2 q.2) := by
  have hγ := continuous_lipschitzGraphPt hφ
  have hset : MeasurableSet {q : (ℝ × ℝ) × ℝ |
      ε < ‖lipschitzGraphPt φ q.1.2 - lipschitzGraphPt φ q.2‖} :=
    measurableSet_lt measurable_const
      ((hγ.comp (continuous_snd.comp continuous_fst)).sub
        (hγ.comp continuous_snd)).norm.measurable
  exact Measurable.ite hset
    (Complex.continuous_re.measurable.comp (measurable_sharpCauchyPair hφ ε)) measurable_const

private lemma measurable_sharpCauchyRem {L₀ : ℝ≥0} {φ : ℝ → ℝ}
    (hφ : LipschitzWith L₀ φ) (ε : ℝ) :
    Measurable (fun q : (ℝ × ℝ) × ℝ ↦ sharpCauchyRem φ ε q.1.1 q.1.2 q.2) := by
  have hγ := continuous_lipschitzGraphPt hφ
  have hset : MeasurableSet {q : (ℝ × ℝ) × ℝ |
      ‖lipschitzGraphPt φ q.1.2 - lipschitzGraphPt φ q.2‖ ≤ ε} :=
    measurableSet_le
      ((hγ.comp (continuous_snd.comp continuous_fst)).sub
        (hγ.comp continuous_snd)).norm.measurable measurable_const
  exact Measurable.ite hset
    (Complex.continuous_re.measurable.comp (measurable_sharpCauchyPair hφ ε)) measurable_const

private lemma norm_sharpCauchyMain_le {φ : ℝ → ℝ} {ε : ℝ} (hε : 0 < ε) (x y z : ℝ) :
    ‖sharpCauchyMain φ ε x y z‖ ≤ ε⁻¹ ^ 2 := by
  dsimp [sharpCauchyMain]
  split_ifs
  · exact (Complex.abs_re_le_norm _).trans (norm_sharpCauchyPair_le hε x y z)
  · simp only [abs_zero]; positivity

private lemma norm_sharpCauchyRem_le {φ : ℝ → ℝ} {ε : ℝ} (hε : 0 < ε) (x y z : ℝ) :
    ‖sharpCauchyRem φ ε x y z‖ ≤ ε⁻¹ ^ 2 := by
  dsimp [sharpCauchyRem]
  split_ifs
  · exact (Complex.abs_re_le_norm _).trans (norm_sharpCauchyPair_le hε x y z)
  · simp only [abs_zero]; positivity

private lemma integrable_of_bound_Icc {E : Type} [NormedAddCommGroup E] {a b C : ℝ}
    {f : ℝ → E} (hm : AEStronglyMeasurable f (volume.restrict (Set.Icc a b)))
    (hb : ∀ z, ‖f z‖ ≤ C) : Integrable f (volume.restrict (Set.Icc a b)) :=
  Integrable.mono' (integrableOn_const (s := Set.Icc a b) (hs := measure_Icc_lt_top.ne) (C := C))
    hm (Filter.Eventually.of_forall hb)

private lemma integrable_of_bound_Icc_prod {E : Type} [NormedAddCommGroup E] {a b C : ℝ}
    {f : ℝ × ℝ → E}
    (hm : AEStronglyMeasurable f
      ((volume.restrict (Set.Icc a b)).prod (volume.restrict (Set.Icc a b))))
    (hb : ∀ p, ‖f p‖ ≤ C) :
    Integrable f ((volume.restrict (Set.Icc a b)).prod (volume.restrict (Set.Icc a b))) := by
  have hfin : ((volume.restrict (Set.Icc a b)).prod (volume.restrict (Set.Icc a b))) Set.univ <
      ⊤ := by
    rw [← Set.univ_prod_univ, Measure.prod_prod, Measure.restrict_apply_univ]
    exact ENNReal.mul_lt_top measure_Icc_lt_top measure_Icc_lt_top
  exact Integrable.mono' (integrable_const_iff.mpr (Or.inr ⟨hfin⟩))
    hm (Filter.Eventually.of_forall hb)

private lemma integrable_of_bound_Icc_prod3 {E : Type} [NormedAddCommGroup E] {a b C : ℝ}
    {f : (ℝ × ℝ) × ℝ → E}
    (hm : AEStronglyMeasurable f
      (((volume.restrict (Set.Icc a b)).prod (volume.restrict (Set.Icc a b))).prod
        (volume.restrict (Set.Icc a b))))
    (hb : ∀ q, ‖f q‖ ≤ C) :
    Integrable f
      (((volume.restrict (Set.Icc a b)).prod (volume.restrict (Set.Icc a b))).prod
        (volume.restrict (Set.Icc a b))) := by
  have hfin2 : ((volume.restrict (Set.Icc a b)).prod (volume.restrict (Set.Icc a b))) Set.univ <
      ⊤ := by
    rw [← Set.univ_prod_univ, Measure.prod_prod, Measure.restrict_apply_univ]
    exact ENNReal.mul_lt_top measure_Icc_lt_top measure_Icc_lt_top
  have hfin3 : (((volume.restrict (Set.Icc a b)).prod (volume.restrict (Set.Icc a b))).prod
      (volume.restrict (Set.Icc a b))) Set.univ < ⊤ := by
    rw [← Set.univ_prod_univ, Measure.prod_prod, Measure.restrict_apply_univ]
    exact ENNReal.mul_lt_top hfin2 measure_Icc_lt_top
  exact Integrable.mono' (integrable_const_iff.mpr (Or.inr ⟨hfin3⟩))
    hm (Filter.Eventually.of_forall hb)

private lemma norm_lipschitzCauchyOp_indicator_sub_sharp_le {L₀ : ℝ≥0} {φ : ℝ → ℝ}
    (hφ : LipschitzWith L₀ φ) {ε : ℝ} (hε : 0 < ε) (a b x : ℝ) :
    ‖lipschitzCauchyOp φ ε (Set.indicator (Set.Icc a b) (fun _ ↦ (1 : ℂ))) x -
      sharpCauchyOp φ ε a b x‖ ≤ 4 := by
  let I : Set ℝ := Set.Icc a b
  have hγ := continuous_lipschitzGraphPt hφ
  have hsmooth_int : IntegrableOn (fun y : ℝ ↦ smoothCauchyKernel ε
      (lipschitzGraphPt φ y - lipschitzGraphPt φ x)) I :=
    integrable_of_bound_Icc
      ((continuous_smoothCauchyKernel hε).comp (hγ.sub continuous_const)).aestronglyMeasurable
      (fun y ↦ norm_smoothCauchyKernel_le_inv_eps hε _)
  have hmap : Measurable (fun y : ℝ ↦ (x, y)) := (measurable_const (a := x)).prodMk measurable_id
  have hsharp_int : IntegrableOn (fun y : ℝ ↦ sharpCauchyKernel φ ε x y) I :=
    integrable_of_bound_Icc
      ((measurable_sharpCauchyKernel hφ ε).comp hmap).aestronglyMeasurable
      (fun y ↦ norm_sharpCauchyKernel_le hε x y)
  have hOp_eq : lipschitzCauchyOp φ ε (Set.indicator I (fun _ ↦ (1 : ℂ))) x =
      ∫ y in I, smoothCauchyKernel ε (lipschitzGraphPt φ y - lipschitzGraphPt φ x) := by
    rw [lipschitzCauchyOp_def, ← integral_indicator measurableSet_Icc]
    congr 1; ext y; by_cases hy : y ∈ I <;> simp [hy, I]
  rw [hOp_eq, sharpCauchyOp, ← integral_sub hsmooth_int hsharp_int]
  have hpt_bd : ∀ y : ℝ,
      ‖smoothCauchyKernel ε (lipschitzGraphPt φ y - lipschitzGraphPt φ x) -
          sharpCauchyKernel φ ε x y‖ ≤
        Set.indicator (Set.Icc (x - 2 * ε) (x + 2 * ε)) (fun _ ↦ ε⁻¹) y := by
    intro y
    by_cases h1 : ‖lipschitzGraphPt φ y - lipschitzGraphPt φ x‖ ≤ ε
    · have hnot : ¬ ε < ‖lipschitzGraphPt φ y - lipschitzGraphPt φ x‖ := not_lt.mpr h1
      rw [smoothCauchyKernel_of_norm_le hε h1,
        show sharpCauchyKernel φ ε x y = 0 by simp [sharpCauchyKernel, hnot],
        sub_self, norm_zero]
      exact Set.indicator_nonneg (fun _ _ ↦ by positivity) y
    · by_cases h2 : 2 * ε ≤ ‖lipschitzGraphPt φ y - lipschitzGraphPt φ x‖
      · have hgt : ε < ‖lipschitzGraphPt φ y - lipschitzGraphPt φ x‖ := by linarith
        rw [smoothCauchyKernel_of_two_mul_le hε h2,
          show sharpCauchyKernel φ ε x y = (lipschitzGraphPt φ y - lipschitzGraphPt φ x)⁻¹ by
            simp [sharpCauchyKernel, hgt],
          sub_self, norm_zero]
        exact Set.indicator_nonneg (fun _ _ ↦ by positivity) y
      · have hlt2 : ‖lipschitzGraphPt φ y - lipschitzGraphPt φ x‖ < 2 * ε := lt_of_not_ge h2
        have hgt : ε < ‖lipschitzGraphPt φ y - lipschitzGraphPt φ x‖ := lt_of_not_ge h1
        have hy_mem : y ∈ Set.Icc (x - 2 * ε) (x + 2 * ε) := by
          have habs : |y - x| ≤ 2 * ε :=
            (abs_sub_le_norm_lipschitzGraphPt_sub φ y x).trans hlt2.le
          exact ⟨by linarith [(abs_le.mp habs).1], by linarith [(abs_le.mp habs).2]⟩
        rw [Set.indicator_of_mem hy_mem, smoothCauchyKernel_def,
          show sharpCauchyKernel φ ε x y = (lipschitzGraphPt φ y - lipschitzGraphPt φ x)⁻¹ by
            simp [sharpCauchyKernel, hgt],
          div_eq_mul_inv, ← sub_one_mul, norm_mul, norm_inv]
        have hcut :
            ‖(cauchyCutoff (‖lipschitzGraphPt φ y - lipschitzGraphPt φ x‖ / ε) : ℂ) - 1‖ ≤ 1 := by
          rw [show ((cauchyCutoff (‖lipschitzGraphPt φ y - lipschitzGraphPt φ x‖ / ε) : ℂ) - 1) =
              ((cauchyCutoff (‖lipschitzGraphPt φ y - lipschitzGraphPt φ x‖ / ε) - 1 : ℝ) : ℂ) by
              push_cast; ring,
            Complex.norm_real, Real.norm_eq_abs, abs_le]
          have hc0 := cauchyCutoff_nonneg (‖lipschitzGraphPt φ y - lipschitzGraphPt φ x‖ / ε)
          have hc1 := cauchyCutoff_le_one (‖lipschitzGraphPt φ y - lipschitzGraphPt φ x‖ / ε)
          exact ⟨by linarith, by linarith⟩
        have hinv_le : ‖lipschitzGraphPt φ y - lipschitzGraphPt φ x‖⁻¹ ≤ ε⁻¹ :=
          (inv_le_inv₀ (hε.trans hgt) hε).mpr hgt.le
        calc ‖(cauchyCutoff (‖lipschitzGraphPt φ y - lipschitzGraphPt φ x‖ / ε) : ℂ) - 1‖ *
              ‖lipschitzGraphPt φ y - lipschitzGraphPt φ x‖⁻¹
            ≤ 1 * ε⁻¹ := mul_le_mul hcut hinv_le (inv_nonneg.mpr (norm_nonneg _)) zero_le_one
          _ = ε⁻¹ := one_mul _
  calc ‖∫ y in I, (smoothCauchyKernel ε (lipschitzGraphPt φ y - lipschitzGraphPt φ x) -
          sharpCauchyKernel φ ε x y)‖
      ≤ ∫ y in I, ‖smoothCauchyKernel ε (lipschitzGraphPt φ y - lipschitzGraphPt φ x) -
          sharpCauchyKernel φ ε x y‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ y in I, Set.indicator (Set.Icc (x - 2 * ε) (x + 2 * ε)) (fun _ ↦ ε⁻¹) y :=
        integral_mono (hsmooth_int.sub hsharp_int).norm
          (((integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator
            measurableSet_Icc).integrableOn) hpt_bd
    _ ≤ ∫ y : ℝ, Set.indicator (Set.Icc (x - 2 * ε) (x + 2 * ε)) (fun _ ↦ ε⁻¹) y :=
        setIntegral_le_integral
          ((integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator
            measurableSet_Icc)
          (Filter.Eventually.of_forall fun y ↦ Set.indicator_nonneg (fun _ _ ↦ by positivity) y)
    _ = 4 := by
        rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
          Measure.real_def, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
        field_simp [hε.ne']
        ring

private lemma sharpCauchyMain_cyclic_bounds {φ : ℝ → ℝ} {ε : ℝ} (hε : 0 < ε) (x y z : ℝ) :
    0 ≤ sharpCauchyMain φ ε x y z + sharpCauchyMain φ ε y z x + sharpCauchyMain φ ε z x y ∧
    sharpCauchyMain φ ε x y z + sharpCauchyMain φ ε y z x + sharpCauchyMain φ ε z x y ≤
      (1 / 2 : ℝ) *
        mengerCurvatureSq (lipschitzGraphPt φ x) (lipschitzGraphPt φ y) (lipschitzGraphPt φ z) := by
  set γ := lipschitzGraphPt φ
  have hmc := mengerCurvatureSq_nonneg (γ x) (γ y) (γ z)
  by_cases h12 : ε < ‖γ x - γ y‖
  · by_cases h23 : ε < ‖γ y - γ z‖
    · by_cases h31 : ε < ‖γ z - γ x‖
      · have h21 : ε < ‖γ y - γ x‖ := by rwa [norm_sub_rev]
        have h32 : ε < ‖γ z - γ y‖ := by rwa [norm_sub_rev]
        have h13 : ε < ‖γ x - γ z‖ := by rwa [norm_sub_rev]
        have n12 : γ x ≠ γ y := fun h ↦ by simp [h] at h12; linarith
        have n23 : γ y ≠ γ z := fun h ↦ by simp [h] at h23; linarith
        have n31 : γ z ≠ γ x := fun h ↦ by simp [h] at h31; linarith
        have hpair : ∀ u v w : ℂ, (v - u)⁻¹ * star (w - u)⁻¹ = ((u - v) * star (u - w))⁻¹ := by
          intro u v w
          have e1 : v - u = -(u - v) := by ring
          have e2 : w - u = -(u - w) := by ring
          rw [e1, e2, inv_neg, inv_neg, star_neg, neg_mul_neg, star_inv₀, mul_inv, mul_comm]
        have h1 : sharpCauchyMain φ ε x y z = (((γ x - γ y) * star (γ x - γ z))⁻¹).re := by
          simp only [sharpCauchyMain, sharpCauchyPair, sharpCauchyKernel, γ, h23, h21, h31,
            ↓reduceIte, hpair]
        have h2 : sharpCauchyMain φ ε y z x = (((γ y - γ z) * star (γ y - γ x))⁻¹).re := by
          simp only [sharpCauchyMain, sharpCauchyPair, sharpCauchyKernel, γ, h31, h32, h12,
            ↓reduceIte, hpair]
        have h3 : sharpCauchyMain φ ε z x y = (((γ z - γ x) * star (γ z - γ y))⁻¹).re := by
          simp only [sharpCauchyMain, sharpCauchyPair, sharpCauchyKernel, γ, h12, h13, h23,
            ↓reduceIte, hpair]
        rw [h1, h2, h3, ← Complex.add_re, ← Complex.add_re]
        have hid := melnikov_curvature_identity n12 n23 n31
        exact ⟨by linarith, by linarith⟩
      · have h13 : ¬ ε < ‖γ x - γ z‖ := by rwa [norm_sub_rev]
        have hzero : sharpCauchyMain φ ε x y z + sharpCauchyMain φ ε y z x +
            sharpCauchyMain φ ε z x y = 0 := by
          simp [sharpCauchyMain, sharpCauchyPair, sharpCauchyKernel, γ, h31, h13]
        rw [hzero]
        exact ⟨le_rfl, mul_nonneg (by norm_num) hmc⟩
    · have h32 : ¬ ε < ‖γ z - γ y‖ := by rwa [norm_sub_rev]
      have hzero : sharpCauchyMain φ ε x y z + sharpCauchyMain φ ε y z x +
          sharpCauchyMain φ ε z x y = 0 := by
        simp [sharpCauchyMain, sharpCauchyPair, sharpCauchyKernel, γ, h23, h32]
      rw [hzero]
      exact ⟨le_rfl, mul_nonneg (by norm_num) hmc⟩
  · have h21 : ¬ ε < ‖γ y - γ x‖ := by rwa [norm_sub_rev]
    have hzero : sharpCauchyMain φ ε x y z + sharpCauchyMain φ ε y z x +
        sharpCauchyMain φ ε z x y = 0 := by
      simp [sharpCauchyMain, sharpCauchyPair, sharpCauchyKernel, γ, h12, h21]
    rw [hzero]
    exact ⟨le_rfl, mul_nonneg (by norm_num) hmc⟩

private lemma integral_add_triple_Icc {a b C : ℝ} {f g : ℝ → ℝ → ℝ → ℝ}
    (mf : Measurable (fun q : (ℝ × ℝ) × ℝ ↦ f q.1.1 q.1.2 q.2))
    (mg : Measurable (fun q : (ℝ × ℝ) × ℝ ↦ g q.1.1 q.1.2 q.2))
    (bf : ∀ x y z, ‖f x y z‖ ≤ C) (bg : ∀ x y z, ‖g x y z‖ ≤ C) :
    ∫ x in Set.Icc a b, ∫ y in Set.Icc a b, ∫ z in Set.Icc a b, (f x y z + g x y z) =
      (∫ x in Set.Icc a b, ∫ y in Set.Icc a b, ∫ z in Set.Icc a b, f x y z) +
      (∫ x in Set.Icc a b, ∫ y in Set.Icc a b, ∫ z in Set.Icc a b, g x y z) := by
  have hs3 : ∀ x y : ℝ, ∫ z in Set.Icc a b, (f x y z + g x y z) =
      (∫ z in Set.Icc a b, f x y z) + (∫ z in Set.Icc a b, g x y z) := fun x y ↦ by
    have hm : Measurable (fun z : ℝ ↦ ((x, y), z)) :=
      ((measurable_const (a := x)).prodMk (measurable_const (a := y))).prodMk measurable_id
    exact integral_add
      (integrable_of_bound_Icc (mf.comp hm).aestronglyMeasurable (fun z ↦ bf x y z))
      (integrable_of_bound_Icc (mg.comp hm).aestronglyMeasurable (fun z ↦ bg x y z))
  have hs2 : ∀ x : ℝ,
      ∫ y in Set.Icc a b, ((∫ z in Set.Icc a b, f x y z) + (∫ z in Set.Icc a b, g x y z)) =
        (∫ y in Set.Icc a b, ∫ z in Set.Icc a b, f x y z) +
        (∫ y in Set.Icc a b, ∫ z in Set.Icc a b, g x y z) := fun x ↦ by
    have hm : Measurable (fun p : ℝ × ℝ ↦ ((x, p.1), p.2)) :=
      ((measurable_const (a := x)).prodMk measurable_fst).prodMk measurable_snd
    exact integral_add
      (integrable_of_bound_Icc_prod (mf.comp hm).aestronglyMeasurable
        (fun p ↦ bf x p.1 p.2)).integral_prod_left
      (integrable_of_bound_Icc_prod (mg.comp hm).aestronglyMeasurable
        (fun p ↦ bg x p.1 p.2)).integral_prod_left
  simp_rw [hs3, hs2]
  exact integral_add
    (integrable_of_bound_Icc_prod3 mf.aestronglyMeasurable
      (fun q ↦ bf q.1.1 q.1.2 q.2)).integral_prod_left.integral_prod_left
    (integrable_of_bound_Icc_prod3 mg.aestronglyMeasurable
      (fun q ↦ bg q.1.1 q.1.2 q.2)).integral_prod_left.integral_prod_left

private lemma integral_sharpCauchyMain_le {L₀ : ℝ≥0} {φ : ℝ → ℝ}
    (hφ : LipschitzWith L₀ φ) {ε : ℝ} (hε : 0 < ε) {a b : ℝ} (hab : a ≤ b) :
    ∫ x in Set.Icc a b, ∫ y in Set.Icc a b, ∫ z in Set.Icc a b, sharpCauchyMain φ ε x y z ≤
      52 * (L₀ : ℝ) ^ 2 * (b - a) := by
  let I : Set ℝ := Set.Icc a b
  have hPE_meas := measurable_sharpCauchyMain hφ ε
  have hPE_bd := norm_sharpCauchyMain_le (φ := φ) hε
  have hmap_yzx : Measurable (fun q : (ℝ × ℝ) × ℝ ↦ ((q.1.2, q.2), q.1.1)) :=
    ((measurable_snd.comp measurable_fst).prodMk measurable_snd).prodMk
      (measurable_fst.comp measurable_fst)
  have hmap_zxy : Measurable (fun q : (ℝ × ℝ) × ℝ ↦ ((q.2, q.1.1), q.1.2)) :=
    (measurable_snd.prodMk (measurable_fst.comp measurable_fst)).prodMk
      (measurable_snd.comp measurable_fst)
  have hm2 : Measurable (fun q : (ℝ × ℝ) × ℝ ↦ sharpCauchyMain φ ε q.1.2 q.2 q.1.1) :=
    hPE_meas.comp hmap_yzx
  have hm3 : Measurable (fun q : (ℝ × ℝ) × ℝ ↦ sharpCauchyMain φ ε q.2 q.1.1 q.1.2) :=
    hPE_meas.comp hmap_zxy
  have hcyc1 : ∫ x in I, ∫ y in I, ∫ z in I, sharpCauchyMain φ ε x y z =
      ∫ x in I, ∫ y in I, ∫ z in I, sharpCauchyMain φ ε y z x := by
    have h_yzx : Integrable (Function.uncurry fun x y : ℝ ↦ ∫ z in I, sharpCauchyMain φ ε y z x)
        ((volume.restrict I).prod (volume.restrict I)) :=
      (integrable_of_bound_Icc_prod3 hm2.aestronglyMeasurable
        (fun q ↦ hPE_bd q.1.2 q.2 q.1.1)).integral_prod_left
    have hswap_xy : ∫ x in I, ∫ y in I, ∫ z in I, sharpCauchyMain φ ε y z x =
        ∫ y in I, ∫ x in I, ∫ z in I, sharpCauchyMain φ ε y z x := integral_integral_swap h_yzx
    rw [hswap_xy]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    have hmy : Measurable (fun p : ℝ × ℝ ↦ ((y, p.1), p.2)) :=
      ((measurable_const (a := y)).prodMk measurable_fst).prodMk measurable_snd
    exact integral_integral_swap (integrable_of_bound_Icc_prod
      (hPE_meas.comp hmy).aestronglyMeasurable (fun p ↦ hPE_bd y p.1 p.2))
  have hcyc2 : ∫ x in I, ∫ y in I, ∫ z in I, sharpCauchyMain φ ε x y z =
      ∫ x in I, ∫ y in I, ∫ z in I, sharpCauchyMain φ ε z x y := by
    have hswap_yz : ∀ x : ℝ, ∫ y in I, ∫ z in I, sharpCauchyMain φ ε z x y =
        ∫ z in I, ∫ y in I, sharpCauchyMain φ ε z x y := fun x ↦ by
      have hmx : Measurable (fun p : ℝ × ℝ ↦ ((p.2, x), p.1)) :=
        (measurable_snd.prodMk (measurable_const (a := x))).prodMk measurable_fst
      exact integral_integral_swap (integrable_of_bound_Icc_prod
        (hPE_meas.comp hmx).aestronglyMeasurable (fun p ↦ hPE_bd p.2 x p.1))
    simp_rw [hswap_yz]
    have hmap_xzy : Measurable (fun q : (ℝ × ℝ) × ℝ ↦ ((q.1.2, q.1.1), q.2)) :=
      ((measurable_snd.comp measurable_fst).prodMk (measurable_fst.comp measurable_fst)).prodMk
        measurable_snd
    exact (integral_integral_swap (integrable_of_bound_Icc_prod3
      (hPE_meas.comp hmap_xzy).aestronglyMeasurable
      (fun q ↦ hPE_bd q.1.2 q.1.1 q.2)).integral_prod_left).symm
  have hsum_eq : 3 * (∫ x in I, ∫ y in I, ∫ z in I, sharpCauchyMain φ ε x y z) =
      ∫ x in I, ∫ y in I, ∫ z in I,
        (sharpCauchyMain φ ε x y z + sharpCauchyMain φ ε y z x + sharpCauchyMain φ ε z x y) := by
    rw [integral_add_triple_Icc (C := 2 * ε⁻¹ ^ 2) (hPE_meas.add hm2) hm3
        (fun x y z ↦ (norm_add_le _ _).trans (by linarith [hPE_bd x y z, hPE_bd y z x]))
        (fun x y z ↦ (hPE_bd z x y).trans (by linarith [sq_nonneg ε⁻¹])),
      integral_add_triple_Icc (C := 2 * ε⁻¹ ^ 2) hPE_meas hm2
        (fun x y z ↦ (hPE_bd x y z).trans (by linarith [sq_nonneg ε⁻¹]))
        (fun x y z ↦ (hPE_bd y z x).trans (by linarith [sq_nonneg ε⁻¹])),
      ← hcyc1, ← hcyc2]
    ring
  have hm_sum : Measurable (fun q : (ℝ × ℝ) × ℝ ↦
      sharpCauchyMain φ ε q.1.1 q.1.2 q.2 + sharpCauchyMain φ ε q.1.2 q.2 q.1.1 +
        sharpCauchyMain φ ε q.2 q.1.1 q.1.2) := (hPE_meas.add hm2).add hm3
  have hb_sum : ∀ x y z : ℝ,
      ‖sharpCauchyMain φ ε x y z + sharpCauchyMain φ ε y z x + sharpCauchyMain φ ε z x y‖ ≤
        3 * ε⁻¹ ^ 2 := fun x y z ↦ by
    calc ‖sharpCauchyMain φ ε x y z + sharpCauchyMain φ ε y z x + sharpCauchyMain φ ε z x y‖
        ≤ ‖sharpCauchyMain φ ε x y z + sharpCauchyMain φ ε y z x‖ +
            ‖sharpCauchyMain φ ε z x y‖ := norm_add_le _ _
      _ ≤ (‖sharpCauchyMain φ ε x y z‖ + ‖sharpCauchyMain φ ε y z x‖) +
            ‖sharpCauchyMain φ ε z x y‖ := add_le_add (norm_add_le _ _) le_rfl
      _ ≤ 3 * ε⁻¹ ^ 2 := by linarith [hPE_bd x y z, hPE_bd y z x, hPE_bd z x y]
  have htoENN :
      ENNReal.ofReal (∫ x in I, ∫ y in I, ∫ z in I,
        (sharpCauchyMain φ ε x y z + sharpCauchyMain φ ε y z x + sharpCauchyMain φ ε z x y)) ≤
        ENNReal.ofReal ((1 / 2 : ℝ) * (312 * (L₀ : ℝ) ^ 2 * (b - a))) := by
    have hint_all : Integrable (fun q : (ℝ × ℝ) × ℝ ↦
        sharpCauchyMain φ ε q.1.1 q.1.2 q.2 + sharpCauchyMain φ ε q.1.2 q.2 q.1.1 +
          sharpCauchyMain φ ε q.2 q.1.1 q.1.2)
        (((volume.restrict I).prod (volume.restrict I)).prod (volume.restrict I)) :=
      integrable_of_bound_Icc_prod3 hm_sum.aestronglyMeasurable
        (fun q ↦ hb_sum q.1.1 q.1.2 q.2)
    rw [ofReal_integral_eq_lintegral_ofReal hint_all.integral_prod_left.integral_prod_left
      (Filter.Eventually.of_forall fun x ↦ integral_nonneg fun y ↦
        integral_nonneg fun z ↦ (sharpCauchyMain_cyclic_bounds hε x y z).1)]
    have hstep2 : ∀ x : ℝ,
        ENNReal.ofReal (∫ y in I, ∫ z in I,
          (sharpCauchyMain φ ε x y z + sharpCauchyMain φ ε y z x + sharpCauchyMain φ ε z x y)) =
          ∫⁻ y in I, ∫⁻ z in I, ENNReal.ofReal
            (sharpCauchyMain φ ε x y z + sharpCauchyMain φ ε y z x +
              sharpCauchyMain φ ε z x y) := by
      intro x
      have hmx : Measurable (fun p : ℝ × ℝ ↦ ((x, p.1), p.2)) :=
        ((measurable_const (a := x)).prodMk measurable_fst).prodMk measurable_snd
      have hint_xy : Integrable (fun p : ℝ × ℝ ↦
          sharpCauchyMain φ ε x p.1 p.2 + sharpCauchyMain φ ε p.1 p.2 x +
            sharpCauchyMain φ ε p.2 x p.1)
          ((volume.restrict I).prod (volume.restrict I)) :=
        integrable_of_bound_Icc_prod (hm_sum.comp hmx).aestronglyMeasurable
          (fun p ↦ hb_sum x p.1 p.2)
      rw [ofReal_integral_eq_lintegral_ofReal hint_xy.integral_prod_left
        (Filter.Eventually.of_forall fun y ↦ integral_nonneg fun z ↦
          (sharpCauchyMain_cyclic_bounds hε x y z).1)]
      refine setLIntegral_congr_fun measurableSet_Icc fun y _ ↦ ?_
      have hmxy : Measurable (fun z : ℝ ↦ ((x, y), z)) :=
        ((measurable_const (a := x)).prodMk (measurable_const (a := y))).prodMk measurable_id
      have hint_z : Integrable (fun z : ℝ ↦
          sharpCauchyMain φ ε x y z + sharpCauchyMain φ ε y z x +
            sharpCauchyMain φ ε z x y) (volume.restrict I) :=
        integrable_of_bound_Icc (hm_sum.comp hmxy).aestronglyMeasurable (fun z ↦ hb_sum x y z)
      exact ofReal_integral_eq_lintegral_ofReal hint_z
        (Filter.Eventually.of_forall fun z ↦ (sharpCauchyMain_cyclic_bounds hε x y z).1)
    simp_rw [hstep2]
    calc ∫⁻ x in I, ∫⁻ y in I, ∫⁻ z in I, ENNReal.ofReal
            (sharpCauchyMain φ ε x y z + sharpCauchyMain φ ε y z x + sharpCauchyMain φ ε z x y)
        ≤ ∫⁻ x in I, ∫⁻ y in I, ∫⁻ z in I,
            ENNReal.ofReal (1 / 2) * ENNReal.ofReal (mengerCurvatureSq
              (lipschitzGraphPt φ x) (lipschitzGraphPt φ y) (lipschitzGraphPt φ z)) :=
          setLIntegral_mono' measurableSet_Icc fun x _ ↦
            setLIntegral_mono' measurableSet_Icc fun y _ ↦
              setLIntegral_mono' measurableSet_Icc fun z _ ↦ by
                rw [← ENNReal.ofReal_mul (by norm_num)]
                exact ENNReal.ofReal_le_ofReal (sharpCauchyMain_cyclic_bounds hε x y z).2
      _ = ENNReal.ofReal (1 / 2) * ∫⁻ x in I, ∫⁻ y in I, ∫⁻ z in I,
            ENNReal.ofReal (mengerCurvatureSq
              (lipschitzGraphPt φ x) (lipschitzGraphPt φ y) (lipschitzGraphPt φ z)) := by
          simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ ENNReal.ofReal (1 / 2) * ENNReal.ofReal (312 * (L₀ : ℝ) ^ 2 * (b - a)) :=
          mul_le_mul_right (lintegral_mengerCurvatureSq_lipschitzGraph_le hφ hab) _
      _ = ENNReal.ofReal ((1 / 2 : ℝ) * (312 * (L₀ : ℝ) ^ 2 * (b - a))) :=
          (ENNReal.ofReal_mul (by norm_num)).symm
  have h3E_le := (ENNReal.ofReal_le_ofReal_iff (by positivity [sub_nonneg.mpr hab])).mp htoENN
  linarith

private lemma integral_inv_max_sq_le {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    Integrable (fun y : ℝ ↦ 4 * ε / (max ε |y - x|) ^ 2) ∧
    ∫ y : ℝ, 4 * ε / (max ε |y - x|) ^ 2 ≤ 16 := by
  have hmeas_y : Continuous (fun y : ℝ ↦ 4 * ε / (max ε |y - x|) ^ 2) :=
    continuous_const.div
      ((continuous_const.max (continuous_id.sub continuous_const).abs).pow 2)
      fun y ↦ (sq_pos_of_pos (lt_of_lt_of_le hε (le_max_left _ _))).ne'
  let g1 : ℝ → ℝ≥0∞ := Set.indicator (Set.Icc (x - ε) (x + ε)) (fun _ ↦ ENNReal.ofReal (4 / ε))
  let g2 : ℝ → ℝ≥0∞ := Set.indicator (Set.Ioi (x + ε))
    (fun y ↦ ENNReal.ofReal (4 * ε) * ENNReal.ofReal ((y - x) ^ 2)⁻¹)
  let g3 : ℝ → ℝ≥0∞ := Set.indicator (Set.Iio (x - ε))
    (fun y ↦ ENNReal.ofReal (4 * ε) * ENNReal.ofReal ((x - y) ^ 2)⁻¹)
  have hle_sum : ∀ y : ℝ,
      ENNReal.ofReal (4 * ε / (max ε |y - x|) ^ 2) ≤ g1 y + g2 y + g3 y := by
    intro y
    by_cases h1c : |y - x| ≤ ε
    · have hmem : y ∈ Set.Icc (x - ε) (x + ε) :=
        ⟨by linarith [(abs_le.mp h1c).1], by linarith [(abs_le.mp h1c).2]⟩
      rw [max_eq_left h1c, show 4 * ε / ε ^ 2 = 4 / ε by field_simp [hε.ne']]
      dsimp [g1]
      rw [Set.indicator_of_mem hmem]
      exact le_add_right (le_add_right le_rfl)
    · have hgt : ε < |y - x| := lt_of_not_ge h1c
      rw [max_eq_right hgt.le, sq_abs, div_eq_mul_inv, ENNReal.ofReal_mul (by positivity)]
      rcases le_or_gt x y with hxy | hyx
      · have hgt' : ε < y - x := by rwa [abs_of_nonneg (sub_nonneg.mpr hxy)] at hgt
        have hmem : y ∈ Set.Ioi (x + ε) := Set.mem_Ioi.mpr (by linarith)
        dsimp [g2]
        rw [Set.indicator_of_mem hmem]
        exact le_add_right le_add_self
      · have hgt' : ε < -(y - x) := by rwa [abs_of_neg (sub_neg.mpr hyx)] at hgt
        have hmem : y ∈ Set.Iio (x - ε) := Set.mem_Iio.mpr (by linarith)
        dsimp [g3]
        rw [Set.indicator_of_mem hmem, show (y - x) ^ 2 = (x - y) ^ 2 by ring]
        exact le_add_self
  have hL1 : ∫⁻ y : ℝ, g1 y = ENNReal.ofReal 8 := by
    rw [lintegral_indicator measurableSet_Icc, setLIntegral_const, Real.volume_Icc,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1; field_simp [hε.ne']; ring
  have hL2 : ∫⁻ y : ℝ, g2 y = ENNReal.ofReal 4 := by
    rw [lintegral_indicator measurableSet_Ioi, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hsh : ∫⁻ y in Set.Ioi (x + ε), ENNReal.ofReal ((y - x) ^ 2)⁻¹ =
        ∫⁻ t in Set.Ioi ε, ENNReal.ofReal (t ^ 2)⁻¹ := by
      rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi]
      have heq : (fun y : ℝ ↦ Set.indicator (Set.Ioi (x + ε))
          (fun y ↦ ENNReal.ofReal ((y - x) ^ 2)⁻¹) y) =
          fun y ↦ Set.indicator (Set.Ioi ε) (fun t ↦ ENNReal.ofReal (t ^ 2)⁻¹) (y - x) := by
        ext y; by_cases hy : x + ε < y
        · simp [Set.mem_Ioi, hy, show ε < y - x by linarith]
        · simp [Set.mem_Ioi, hy, show ¬ ε < y - x by linarith]
      rw [heq, lintegral_sub_right_eq_self _ x]
    rw [hsh, lintegral_inv_sq_Ioi hε, ← ENNReal.ofReal_mul (by positivity)]
    congr 1; field_simp [hε.ne']
  have hL3 : ∫⁻ y : ℝ, g3 y = ENNReal.ofReal 4 := by
    rw [lintegral_indicator measurableSet_Iio, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hsh : ∫⁻ y in Set.Iio (x - ε), ENNReal.ofReal ((x - y) ^ 2)⁻¹ =
        ∫⁻ t in Set.Ioi ε, ENNReal.ofReal (t ^ 2)⁻¹ := by
      rw [← lintegral_indicator measurableSet_Iio, ← lintegral_indicator measurableSet_Ioi]
      have heq : (fun y : ℝ ↦ Set.indicator (Set.Iio (x - ε))
          (fun y ↦ ENNReal.ofReal ((x - y) ^ 2)⁻¹) y) =
          fun y ↦ Set.indicator (Set.Ioi ε) (fun t ↦ ENNReal.ofReal (t ^ 2)⁻¹) (x - y) := by
        ext y; by_cases hy : y < x - ε
        · simp [Set.mem_Iio, Set.mem_Ioi, hy, show ε < x - y by linarith]
        · simp [Set.mem_Iio, Set.mem_Ioi, hy, show ¬ ε < x - y by linarith]
      rw [heq, lintegral_sub_left_eq_self _ x]
    rw [hsh, lintegral_inv_sq_Ioi hε, ← ENNReal.ofReal_mul (by positivity)]
    congr 1; field_simp [hε.ne']
  have hlint : ∫⁻ y : ℝ, ENNReal.ofReal (4 * ε / (max ε |y - x|) ^ 2) ≤ ENNReal.ofReal 16 := by
    have hm1 : Measurable g1 := measurable_const.indicator measurableSet_Icc
    have hm2 : Measurable g2 :=
      (measurable_const.mul (ENNReal.measurable_ofReal.comp
        (((measurable_id.sub measurable_const).pow_const 2).inv))).indicator measurableSet_Ioi
    calc ∫⁻ y : ℝ, ENNReal.ofReal (4 * ε / (max ε |y - x|) ^ 2)
        ≤ ∫⁻ y : ℝ, ((fun y ↦ g1 y + g2 y) y + g3 y) := lintegral_mono hle_sum
      _ = (∫⁻ y : ℝ, (g1 y + g2 y)) + ∫⁻ y : ℝ, g3 y := lintegral_add_left (hm1.add hm2) _
      _ = (∫⁻ y : ℝ, g1 y) + (∫⁻ y : ℝ, g2 y) + ∫⁻ y : ℝ, g3 y := by
          rw [lintegral_add_left hm1 _]
      _ = ENNReal.ofReal 8 + ENNReal.ofReal 4 + ENNReal.ofReal 4 := by rw [hL1, hL2, hL3]
      _ = ENNReal.ofReal 16 := by
          rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
            ← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
  have hdom_y : Integrable (fun y : ℝ ↦ 4 * ε / (max ε |y - x|) ^ 2) := by
    refine ⟨hmeas_y.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    have heq : (fun y : ℝ ↦ ‖4 * ε / (max ε |y - x|) ^ 2‖ₑ) =
        fun y : ℝ ↦ ENNReal.ofReal (4 * ε / (max ε |y - x|) ^ 2) := by
      ext y; rw [← ofReal_norm, Real.norm_of_nonneg (by positivity)]
    rw [heq]
    exact lt_of_le_of_lt hlint ENNReal.ofReal_lt_top
  refine ⟨hdom_y, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hdom_y
    (Filter.Eventually.of_forall fun _ ↦ by positivity)] at hlint
  exact (ENNReal.ofReal_le_ofReal_iff (by norm_num)).mp hlint

private lemma integral_sharpCauchyRem_le {L₀ : ℝ≥0} {φ : ℝ → ℝ}
    (hφ : LipschitzWith L₀ φ) {ε : ℝ} (hε : 0 < ε) {a b : ℝ} (hab : a ≤ b) :
    ∫ x in Set.Icc a b, ∫ y in Set.Icc a b, ∫ z in Set.Icc a b, sharpCauchyRem φ ε x y z ≤
      16 * (b - a) := by
  let I : Set ℝ := Set.Icc a b
  have hPR_meas := measurable_sharpCauchyRem hφ ε
  have hPR_bd := norm_sharpCauchyRem_le (φ := φ) hε
  have hinner_x : ∀ x : ℝ, ∫ y in I, ∫ z in I, sharpCauchyRem φ ε x y z ≤ 16 := by
    intro x
    have hinner_y : ∀ y : ℝ,
        ∫ z in I, sharpCauchyRem φ ε x y z ≤ 4 * ε / (max ε |y - x|) ^ 2 := by
      intro y
      have hpt_z : ∀ z : ℝ, sharpCauchyRem φ ε x y z ≤
          Set.indicator (Set.Icc (y - ε) (y + ε)) (fun _ ↦ 2 / (max ε |y - x|) ^ 2) z := by
        intro z
        dsimp [sharpCauchyRem, sharpCauchyPair, sharpCauchyKernel]
        by_cases hyz : ‖lipschitzGraphPt φ y - lipschitzGraphPt φ z‖ ≤ ε
        · simp only [hyz, ↓reduceIte]
          by_cases hyx : ε < ‖lipschitzGraphPt φ y - lipschitzGraphPt φ x‖
          · by_cases hzx : ε < ‖lipschitzGraphPt φ z - lipschitzGraphPt φ x‖
            · simp only [hyx, hzx, ↓reduceIte]
              have hz_mem : z ∈ Set.Icc (y - ε) (y + ε) := by
                have habs : |y - z| ≤ ε :=
                  (abs_sub_le_norm_lipschitzGraphPt_sub φ y z).trans hyz
                exact ⟨by linarith [(abs_le.mp habs).2], by linarith [(abs_le.mp habs).1]⟩
              rw [Set.indicator_of_mem hz_mem]
              have hmax_le : max ε |y - x| ≤ ‖lipschitzGraphPt φ y - lipschitzGraphPt φ x‖ :=
                max_le hyx.le (abs_sub_le_norm_lipschitzGraphPt_sub φ y x)
              have hzx_half : ‖lipschitzGraphPt φ y - lipschitzGraphPt φ x‖ / 2 ≤
                  ‖lipschitzGraphPt φ z - lipschitzGraphPt φ x‖ := by
                by_cases h2 : ‖lipschitzGraphPt φ y - lipschitzGraphPt φ x‖ ≤ 2 * ε
                · linarith
                · have htri : ‖lipschitzGraphPt φ y - lipschitzGraphPt φ x‖ ≤
                      ‖lipschitzGraphPt φ y - lipschitzGraphPt φ z‖ +
                        ‖lipschitzGraphPt φ z - lipschitzGraphPt φ x‖ := by
                    simpa [sub_add_sub_cancel] using norm_add_le
                      (lipschitzGraphPt φ y - lipschitzGraphPt φ z)
                      (lipschitzGraphPt φ z - lipschitzGraphPt φ x)
                  linarith
              refine (Complex.re_le_norm _).trans ?_
              rw [norm_mul, RCLike.norm_conj, norm_inv, norm_inv,
                ← mul_inv, inv_eq_one_div]
              have hm_pos : 0 < max ε |y - x| := lt_of_lt_of_le hε (le_max_left _ _)
              have hden : (max ε |y - x|) ^ 2 / 2 ≤
                  ‖lipschitzGraphPt φ y - lipschitzGraphPt φ x‖ *
                    ‖lipschitzGraphPt φ z - lipschitzGraphPt φ x‖ := by nlinarith
              calc 1 / (‖lipschitzGraphPt φ y - lipschitzGraphPt φ x‖ *
                      ‖lipschitzGraphPt φ z - lipschitzGraphPt φ x‖)
                  ≤ 1 / ((max ε |y - x|) ^ 2 / 2) :=
                    div_le_div_of_nonneg_left zero_le_one (by positivity) hden
                _ = 2 / (max ε |y - x|) ^ 2 := by ring
            · simp only [hyx, hzx, ↓reduceIte, map_zero, mul_zero, Complex.zero_re]
              exact Set.indicator_nonneg (fun _ _ ↦ by positivity) z
          · simp only [hyx, ↓reduceIte, zero_mul, Complex.zero_re]
            exact Set.indicator_nonneg (fun _ _ ↦ by positivity) z
        · simp only [hyz, ↓reduceIte]
          exact Set.indicator_nonneg (fun _ _ ↦ by positivity) z
      have hmxy : Measurable (fun z : ℝ ↦ ((x, y), z)) :=
        ((measurable_const (a := x)).prodMk (measurable_const (a := y))).prodMk measurable_id
      have hint_z : Integrable (fun z : ℝ ↦ sharpCauchyRem φ ε x y z) (volume.restrict I) :=
        integrable_of_bound_Icc (hPR_meas.comp hmxy).aestronglyMeasurable (fun z ↦ hPR_bd x y z)
      have hint_ind : Integrable (Set.indicator (Set.Icc (y - ε) (y + ε))
          (fun _ : ℝ ↦ 2 / (max ε |y - x|) ^ 2)) :=
        (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc
      calc ∫ z in I, sharpCauchyRem φ ε x y z
          ≤ ∫ z in I, Set.indicator (Set.Icc (y - ε) (y + ε))
              (fun _ ↦ 2 / (max ε |y - x|) ^ 2) z :=
            integral_mono hint_z hint_ind.integrableOn hpt_z
        _ ≤ ∫ z : ℝ, Set.indicator (Set.Icc (y - ε) (y + ε))
              (fun _ ↦ 2 / (max ε |y - x|) ^ 2) z :=
            setIntegral_le_integral hint_ind
              (Filter.Eventually.of_forall fun z ↦ Set.indicator_nonneg (fun _ _ ↦ by positivity) z)
        _ = 4 * ε / (max ε |y - x|) ^ 2 := by
            rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
              Measure.real_def, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
            ring
    have hmx : Measurable (fun p : ℝ × ℝ ↦ ((x, p.1), p.2)) :=
      ((measurable_const (a := x)).prodMk measurable_fst).prodMk measurable_snd
    have hint_y : Integrable (fun y : ℝ ↦ ∫ z in I, sharpCauchyRem φ ε x y z) (volume.restrict I) :=
      (integrable_of_bound_Icc_prod (hPR_meas.comp hmx).aestronglyMeasurable
        (fun p ↦ hPR_bd x p.1 p.2)).integral_prod_left
    obtain ⟨hdom_y, hdom_eval⟩ := integral_inv_max_sq_le hε x
    calc ∫ y in I, ∫ z in I, sharpCauchyRem φ ε x y z
        ≤ ∫ y in I, 4 * ε / (max ε |y - x|) ^ 2 :=
          integral_mono hint_y hdom_y.integrableOn hinner_y
      _ ≤ ∫ y : ℝ, 4 * ε / (max ε |y - x|) ^ 2 :=
          setIntegral_le_integral hdom_y (Filter.Eventually.of_forall fun _ ↦ by positivity)
      _ ≤ 16 := hdom_eval
  have hint_x : Integrable (fun x : ℝ ↦ ∫ y in I, ∫ z in I, sharpCauchyRem φ ε x y z)
      (volume.restrict I) :=
    (integrable_of_bound_Icc_prod3 hPR_meas.aestronglyMeasurable
      (fun q ↦ hPR_bd q.1.1 q.1.2 q.2)).integral_prod_left.integral_prod_left
  calc ∫ x in I, ∫ y in I, ∫ z in I, sharpCauchyRem φ ε x y z
      ≤ ∫ _ in I, (16 : ℝ) :=
        integral_mono hint_x (integrableOn_const (hs := measure_Icc_lt_top.ne)) hinner_x
    _ = 16 * (b - a) := by
        rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc,
          ENNReal.toReal_ofReal (sub_nonneg.mpr hab), mul_comm]

private lemma integral_sq_sharpCauchyOp_le {L₀ : ℝ≥0} {φ : ℝ → ℝ}
    (hφ : LipschitzWith L₀ φ) {ε : ℝ} (hε : 0 < ε) {a b : ℝ} (hab : a ≤ b) :
    ∫ x in Set.Icc a b, ‖sharpCauchyOp φ ε a b x‖ ^ 2 ≤
      (52 * (L₀ : ℝ) ^ 2 + 16) * (b - a) := by
  let I : Set ℝ := Set.Icc a b
  have hP_meas := measurable_sharpCauchyPair hφ ε
  have hP_bd := norm_sharpCauchyPair_le (φ := φ) hε
  have hT_sq : ∀ x : ℝ,
      ‖sharpCauchyOp φ ε a b x‖ ^ 2 = ∫ y in I, ∫ z in I, (sharpCauchyPair φ ε x y z).re := by
    intro x
    have heq : (∫ y in I, ∫ z in I, sharpCauchyPair φ ε x y z) =
        sharpCauchyOp φ ε a b x * star (sharpCauchyOp φ ε a b x) := by
      simp_rw [sharpCauchyPair, integral_const_mul, integral_mul_const]
      congr 1
      exact Complex.conjCLE.integral_comp_comm (fun y : ℝ ↦ sharpCauchyKernel φ ε x y)
    have hnorm : ‖sharpCauchyOp φ ε a b x‖ ^ 2 =
        (∫ y in I, ∫ z in I, sharpCauchyPair φ ε x y z).re := by
      rw [heq, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    rw [hnorm]
    have hmx : Measurable (fun p : ℝ × ℝ ↦ ((x, p.1), p.2)) :=
      ((measurable_const (a := x)).prodMk measurable_fst).prodMk measurable_snd
    have hint_y : Integrable (fun y : ℝ ↦ ∫ z in I, sharpCauchyPair φ ε x y z)
        (volume.restrict I) :=
      (integrable_of_bound_Icc_prod (hP_meas.comp hmx).aestronglyMeasurable
        (fun p ↦ hP_bd x p.1 p.2)).integral_prod_left
    rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.reCLM hint_y]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    have hmxy : Measurable (fun z : ℝ ↦ ((x, y), z)) :=
      ((measurable_const (a := x)).prodMk (measurable_const (a := y))).prodMk measurable_id
    have hint_z : Integrable (fun z : ℝ ↦ sharpCauchyPair φ ε x y z) (volume.restrict I) :=
      integrable_of_bound_Icc (hP_meas.comp hmxy).aestronglyMeasurable (fun z ↦ hP_bd x y z)
    exact (ContinuousLinearMap.integral_comp_comm Complex.reCLM hint_z).symm
  simp_rw [hT_sq]
  have hsplit : ∀ x y z : ℝ, (sharpCauchyPair φ ε x y z).re =
      sharpCauchyMain φ ε x y z + sharpCauchyRem φ ε x y z := by
    intro x y z; dsimp [sharpCauchyMain, sharpCauchyRem]; split_ifs <;> linarith
  simp_rw [hsplit]
  rw [integral_add_triple_Icc (measurable_sharpCauchyMain hφ ε) (measurable_sharpCauchyRem hφ ε)
    (norm_sharpCauchyMain_le hε) (norm_sharpCauchyRem_le hε)]
  linarith [integral_sharpCauchyMain_le hφ hε hab, integral_sharpCauchyRem_le hφ hε hab]

/-- Uniform scale-independent local $L^2$ testing estimate for `Complex.lipschitzCauchyOp` on
indicators of compact intervals: for every $L_0$-Lipschitz graph $\varphi$, every $\varepsilon > 0$,
and every interval $[a, b]$,
$\int_a^b \|\mathcal{C}_{\varphi, \varepsilon}(\mathbf{1}_{[a, b]})(x)\|^2 \, dx
\le (104 L_0^2 + 64)(b - a)$. -/
theorem lintegral_enorm_sq_lipschitzCauchyOp_indicator_le {L₀ : ℝ≥0} {φ : ℝ → ℝ}
    (hφ : LipschitzWith L₀ φ) {ε : ℝ} (hε : 0 < ε) {a b : ℝ} (hab : a ≤ b) :
    ∫⁻ x in Set.Icc a b,
        ‖lipschitzCauchyOp φ ε (Set.indicator (Set.Icc a b) (fun _ ↦ (1 : ℂ))) x‖ₑ ^ 2 ≤
      ENNReal.ofReal ((104 * (L₀ : ℝ) ^ 2 + 64) * (b - a)) := by
  let I : Set ℝ := Set.Icc a b
  have hKsharp_meas := measurable_sharpCauchyKernel hφ ε
  have hTsharp_meas : Measurable (sharpCauchyOp φ ε a b) :=
    hKsharp_meas.stronglyMeasurable.integral_prod_right.measurable
  have hTsharp_bd : ∀ x : ℝ, ‖sharpCauchyOp φ ε a b x‖ ≤ ε⁻¹ * (b - a) := fun x ↦ by
    have hmap : Measurable (fun y : ℝ ↦ (x, y)) := (measurable_const (a := x)).prodMk measurable_id
    calc ‖sharpCauchyOp φ ε a b x‖
        ≤ ∫ y in I, ‖sharpCauchyKernel φ ε x y‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ _ in I, ε⁻¹ :=
          integral_mono
            (integrable_of_bound_Icc (hKsharp_meas.comp hmap).aestronglyMeasurable
              (fun y ↦ norm_sharpCauchyKernel_le hε x y)).norm
            (integrableOn_const (hs := measure_Icc_lt_top.ne))
            (fun y ↦ norm_sharpCauchyKernel_le hε x y)
      _ = ε⁻¹ * (b - a) := by
          rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc,
            ENNReal.toReal_ofReal (sub_nonneg.mpr hab), mul_comm]
  have hTsharp_sq_int : IntegrableOn (fun x : ℝ ↦ ‖sharpCauchyOp φ ε a b x‖ ^ 2) I :=
    integrable_of_bound_Icc (hTsharp_meas.norm.pow_const 2).aestronglyMeasurable fun x ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact sq_le_sq'
        (by linarith [norm_nonneg (sharpCauchyOp φ ε a b x), hTsharp_bd x]) (hTsharp_bd x)
  have hpt_sq : ∀ x : ℝ,
      ‖lipschitzCauchyOp φ ε (Set.indicator I (fun _ ↦ (1 : ℂ))) x‖ₑ ^ 2 ≤
        ENNReal.ofReal (2 * ‖sharpCauchyOp φ ε a b x‖ ^ 2) + ENNReal.ofReal 32 := by
    intro x
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
      ← ENNReal.ofReal_add (by positivity) (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    have htri : ‖lipschitzCauchyOp φ ε (Set.indicator I (fun _ ↦ (1 : ℂ))) x‖ ≤
        ‖sharpCauchyOp φ ε a b x‖ + 4 := by
      have h1 : ‖lipschitzCauchyOp φ ε (Set.indicator I (fun _ ↦ (1 : ℂ))) x‖ ≤
          ‖lipschitzCauchyOp φ ε (Set.indicator I (fun _ ↦ (1 : ℂ))) x -
            sharpCauchyOp φ ε a b x‖ + ‖sharpCauchyOp φ ε a b x‖ := by
        simpa [sub_add_cancel] using norm_add_le
          (lipschitzCauchyOp φ ε (Set.indicator I (fun _ ↦ (1 : ℂ))) x - sharpCauchyOp φ ε a b x)
          (sharpCauchyOp φ ε a b x)
      linarith [norm_lipschitzCauchyOp_indicator_sub_sharp_le hφ hε a b x]
    nlinarith [sq_nonneg (‖sharpCauchyOp φ ε a b x‖ - 4),
      norm_nonneg (sharpCauchyOp φ ε a b x),
      norm_nonneg (lipschitzCauchyOp φ ε (Set.indicator I (fun _ ↦ (1 : ℂ))) x)]
  have hTsharp_L2 := integral_sq_sharpCauchyOp_le hφ hε hab
  calc ∫⁻ x in I, ‖lipschitzCauchyOp φ ε (Set.indicator I (fun _ ↦ (1 : ℂ))) x‖ₑ ^ 2
      ≤ ∫⁻ x in I, (ENNReal.ofReal (2 * ‖sharpCauchyOp φ ε a b x‖ ^ 2) + ENNReal.ofReal 32) :=
        setLIntegral_mono' measurableSet_Icc fun x _ ↦ hpt_sq x
    _ = (∫⁻ x in I, ENNReal.ofReal (2 * ‖sharpCauchyOp φ ε a b x‖ ^ 2)) +
          ∫⁻ _ in I, ENNReal.ofReal 32 :=
        lintegral_add_left
          (ENNReal.measurable_ofReal.comp
            (measurable_const.mul (hTsharp_meas.norm.pow_const 2))) _
    _ = ENNReal.ofReal (2 * ∫ x in I, ‖sharpCauchyOp φ ε a b x‖ ^ 2) +
          ENNReal.ofReal (32 * (b - a)) := by
        congr 1
        · rw [← ofReal_integral_eq_lintegral_ofReal (hTsharp_sq_int.const_mul 2)
            (Filter.Eventually.of_forall fun _ ↦ by positivity), integral_const_mul]
        · rw [setLIntegral_const, Real.volume_Icc, ← ENNReal.ofReal_mul (by norm_num)]
    _ ≤ ENNReal.ofReal (2 * ((52 * (L₀ : ℝ) ^ 2 + 16) * (b - a))) +
          ENNReal.ofReal (32 * (b - a)) :=
        add_le_add (ENNReal.ofReal_le_ofReal (by linarith [hTsharp_L2])) le_rfl
    _ = ENNReal.ofReal ((104 * (L₀ : ℝ) ^ 2 + 64) * (b - a)) := by
        rw [← ENNReal.ofReal_add (by positivity [sub_nonneg.mpr hab])
          (by positivity [sub_nonneg.mpr hab])]
        ring_nf

end Complex
