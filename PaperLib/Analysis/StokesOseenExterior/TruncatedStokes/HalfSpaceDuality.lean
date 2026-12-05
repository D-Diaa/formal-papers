/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.StokesOseenExterior.TruncatedStokes.HalfSpaceReflection
import all PaperLib.Analysis.StokesOseenExterior.TruncatedStokes.WholeSpaceStokes
import PaperLib.Analysis.StokesOseenExterior.TruncatedStokes.HalfSpaceCalculus
import TauCeti.Analysis.SpecialFunctions.SmoothTransition

/-!
# Half-Space Curl-Free Reflection and Helmholtz Orthogonality

Provides the duality results needed for half-space Stokes resolvent uniqueness on
`halfSpace3`:

1. `isCurlFreeOn_reflectVecEvenOdd`: even/odd reflection preserves distributional curl-freeness
   from $\mathbb{R}^3_+$ to $\mathbb{R}^3$.
2. `integral_curlFree_dot_divFree_eq_zero_halfSpace3`: $L^q$–$L^{q'}$ orthogonality between
   curl-free fields and divergence-free $W^{1,q'}_0$ fields on $\mathbb{R}^3_+$, proved via
   even/odd reflection, zero extension, and whole-space Riesz–Hessian projection.
-/

public section

open Filter MeasureTheory Metric Set Topology ContinuousLinearMap
open scoped ENNReal NNReal

namespace TauCeti.PDE

noncomputable section

private abbrev pQ3hd (q : ℝ) : ℝ≥0∞ := ENNReal.ofReal q

private abbrev μHs3hd : Measure Euclid3 := volume.restrict halfSpace3

private lemma ofReal_q_gt_one_hd {q : ℝ} (hq : 1 < q) : (1 : ℝ≥0∞) < pQ3hd q := by
  rw [pQ3hd, ← ENNReal.ofReal_one]
  exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hq

private lemma fact_one_le_hd {q : ℝ} (hq : 1 < q) : Fact ((1 : ℝ≥0∞) ≤ pQ3hd q) :=
  ⟨(ofReal_q_gt_one_hd hq).le⟩

/-! ### Section 1: Even/Odd Reflection of Curl-Free Vector Fields -/

section CurlFreeReflection

private lemma partialDerivReal_normalCutoff_mul {ψ : Euclid3 → ℝ}
    (hψ : IsSmoothCompactSupportedOn Set.univ ψ) (ε : ℝ) (j : Fin 3) (x : Euclid3) :
    partialDerivReal j (fun y ↦ normalCutoff ε y * ψ y) x =
      normalCutoff ε x * partialDerivReal j ψ x +
        (if j = 2 then normalCutoffDeriv1D ε (x 2) * ψ x else 0) := by
  have hfd : HasFDerivAt (fun y ↦ normalCutoff ε y * ψ y)
      (normalCutoff ε x • fderiv ℝ ψ x + ψ x • fderiv ℝ (normalCutoff ε) x) x :=
    ((normalCutoff_contDiff ε).differentiable (by simp) x).hasFDerivAt.mul
      (hψ.2.1.differentiable (by simp) x).hasFDerivAt
  rw [partialDerivReal_apply, hfd.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, ← partialDerivReal_apply,
    partialDerivReal_normalCutoff]
  split_ifs <;> ring

private lemma curl_halfSpace_of_vanish {q : ℝ} (hq : 1 < q) {p : Euclid3 → Vec3C}
    (hp : MemLp p (pQ3hd q) μHs3hd) (hcurl : IsCurlFreeOn halfSpace3 p)
    {k l : Fin 3} {ψ : Euclid3 → ℝ} (hψ : IsSmoothCompactSupportedOn Set.univ ψ)
    (hvan : (k ≠ 2 ∧ l ≠ 2) ∨ ∀ x : Euclid3, x 2 = 0 → ψ x = 0) :
    ∫ x in halfSpace3, p x k * (partialDerivReal l ψ x : ℂ) =
      ∫ x in halfSpace3, p x l * (partialDerivReal k ψ x : ℂ) := by
  have hlim_main (a b : Fin 3) : Tendsto (fun ε : ℝ ↦
      ∫ x in halfSpace3, p x a * ((normalCutoff ε x * partialDerivReal b ψ x : ℝ) : ℂ))
      (𝓝[>] 0) (𝓝 (∫ x in halfSpace3, p x a * (partialDerivReal b ψ x : ℂ))) := by
    have hpa : MemLp (fun x ↦ p x a) (pQ3hd q) μHs3hd :=
      (EuclideanSpace.proj (𝕜 := ℂ) a).comp_memLp' hp
    have hdom : Integrable (fun x ↦ ‖p x a * (partialDerivReal b ψ x : ℂ)‖) μHs3hd :=
      (integrableOn_mul_cc_hs_ht hq hpa (hψ.partialDerivReal b)).norm
    refine tendsto_integral_filter_of_dominated_convergence
      (fun x ↦ ‖p x a * (partialDerivReal b ψ x : ℂ)‖) ?_ ?_ hdom ?_
    · filter_upwards [self_mem_nhdsWithin] with ε (_ : 0 < ε)
      exact hpa.aestronglyMeasurable.mul
        (Complex.continuous_ofReal.comp
          ((normalCutoff_contDiff ε).continuous.mul
            (hψ.partialDerivReal b).2.1.continuous)).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with ε (_ : 0 < ε)
      refine (ae_restrict_mem measurableSet_halfSpace3).mono fun x _ ↦ ?_
      rw [Complex.ofReal_mul, ← mul_assoc, mul_comm (p x a), mul_assoc, norm_mul,
        Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) (abs_normalCutoff_le_one ε x)
    · refine (ae_restrict_mem measurableSet_halfSpace3).mono fun x hx ↦ ?_
      have hx2 : 0 < x 2 := (mem_halfSpace3_iff x).mp hx
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hx2] with ε ⟨hε0, hε1⟩
      rw [normalCutoff_eq_one_of_ge hε0 hε1.le, one_mul]
  have hlim_bdry (a : Fin 3) (hψ0 : ∀ x : Euclid3, x 2 = 0 → ψ x = 0) :
      Tendsto (fun ε : ℝ ↦
        ∫ x in halfSpace3, p x a * ((normalCutoffDeriv1D ε (x 2) * ψ x : ℝ) : ℂ))
        (𝓝[>] 0) (𝓝 0) := by
    have hpa : MemLp (fun x ↦ p x a) (pQ3hd q) μHs3hd :=
      (EuclideanSpace.proj (𝕜 := ℂ) a).comp_memLp' hp
    obtain ⟨Mψ, hMψ⟩ := (hψ.partialDerivReal 2).1.exists_bound_of_continuous
      (hψ.partialDerivReal 2).2.1.continuous
    have hMψ0 : 0 ≤ Mψ := (norm_nonneg _).trans (hMψ 0)
    obtain ⟨Ltr, hLtr⟩ := Real.smoothTransition.exists_forall_norm_deriv_le
    have hLtr0 : 0 ≤ Ltr := (norm_nonneg _).trans (hLtr 0)
    have hψ_mvt (x : Euclid3) (hx2 : 0 < x 2) : |ψ x| ≤ Mψ * x 2 := by
      let x₀ : Euclid3 := x - x 2 • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)
      have hx₀2 : x₀ 2 = 0 := by simp [x₀]
      let γ : ℝ → ℝ := fun t ↦ ψ (x₀ + t • EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
      have hγ_d (t : ℝ) : HasDerivAt γ
          (partialDerivReal 2 ψ (x₀ + t • EuclideanSpace.single (2 : Fin 3) (1 : ℝ))) t := by
        have hlin : HasDerivAt (fun s : ℝ ↦ x₀ + s • EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
            (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) t := by
          simpa only [zero_add, one_smul] using (hasDerivAt_const t x₀).fun_add
            ((hasDerivAt_id' t).smul_const (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)))
        have hcomp := (hψ.2.1.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t hlin
        rw [partialDerivReal_apply]
        exact hcomp
      have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := γ) (f' := fun t ↦ partialDerivReal 2 ψ
          (x₀ + t • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)))
        (s := Icc 0 (x 2)) (C := Mψ) (fun t _ ↦ (hγ_d t).hasDerivWithinAt)
        (fun t _ ↦ hMψ _) (convex_Icc _ _) (left_mem_Icc.mpr hx2.le) (right_mem_Icc.mpr hx2.le)
      have hγ0 : γ 0 = 0 := by simpa [γ] using hψ0 x₀ hx₀2
      have hγx : γ (x 2) = ψ x := by
        dsimp only [γ, x₀]; congr 1; abel
      rw [hγx, hγ0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_of_nonneg hx2.le] at hmv
      exact hmv
    obtain ⟨R, _, hsupp⟩ : ∃ R : ℝ, 0 < R ∧ tsupport ψ ⊆ closedBall 0 R := by
      obtain ⟨M, hM⟩ := hψ.1.isBounded.subset_closedBall 0
      exact ⟨max M 1, by positivity, hM.trans (closedBall_subset_closedBall (le_max_left _ _))⟩
    let Kset : Set Euclid3 := closedBall (0 : Euclid3) R
    have hK_fin : μHs3hd Kset < ⊤ :=
      (Measure.restrict_apply_le _ _).trans_lt measure_closedBall_lt_top
    have hdom_mem : MemLp (Kset.indicator (fun _ : Euclid3 ↦ (2 * Ltr * Mψ : ℝ)))
        (pQ3hd (q / (q - 1))) volume :=
      memLp_indicator_const _ isClosed_closedBall.measurableSet.nullMeasurableSet _
        (Or.inr measure_closedBall_lt_top.ne)
    have hdom : Integrable (fun x ↦
        ‖p x a‖ * Kset.indicator (fun _ : Euclid3 ↦ (2 * Ltr * Mψ : ℝ)) x) μHs3hd := by
      have hpa_ext : MemLp (halfSpace3.indicator fun x ↦ p x a) (pQ3hd q) volume :=
        (memLp_indicator_iff_restrict measurableSet_halfSpace3.nullMeasurableSet).mpr hpa
      have h1 := (norm_integral_mul_le_lpNorm_mul hq hpa_ext
        (Complex.ofRealCLM.comp_memLp' hdom_mem)).1.norm.integrableOn (s := halfSpace3)
      refine h1.congr ((ae_restrict_mem measurableSet_halfSpace3).mono fun x hx ↦ ?_)
      dsimp only
      rw [indicator_of_mem hx, norm_mul, Function.comp_apply, Complex.ofRealCLM_apply,
        Complex.norm_real, Real.norm_of_nonneg]
      by_cases hxK : x ∈ Kset
      · rw [indicator_of_mem hxK]; positivity
      · rw [indicator_of_notMem hxK]
    have hzero_int : (∫ _x in halfSpace3, (0 : ℂ)) = 0 := integral_zero _ _
    rw [← hzero_int]
    refine tendsto_integral_filter_of_dominated_convergence
      (fun x ↦ ‖p x a‖ * Kset.indicator (fun _ : Euclid3 ↦ (2 * Ltr * Mψ : ℝ)) x) ?_ ?_ hdom ?_
    · filter_upwards [self_mem_nhdsWithin] with ε (_ : 0 < ε)
      have hcd : Continuous (fun x : Euclid3 ↦ normalCutoffDeriv1D ε (x 2)) :=
        (normalCutoffDeriv1D_contDiff ε).continuous.comp
          (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous
      exact hpa.aestronglyMeasurable.mul
        (Complex.continuous_ofReal.comp (hcd.mul hψ.2.1.continuous)).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      refine (ae_restrict_mem measurableSet_halfSpace3).mono fun x hx ↦ ?_
      have hx2 : 0 < x 2 := (mem_halfSpace3_iff x).mp hx
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      by_cases hxK : x ∈ Kset
      · rw [indicator_of_mem hxK, abs_mul]
        by_cases hgt : ε < x 2
        · rw [normalCutoffDeriv1D_eq_zero_of_gt hε hgt, abs_zero, zero_mul]; positivity
        · push Not at hgt
          have h1 : |normalCutoffDeriv1D ε (x 2)| ≤ (2 / ε) * Ltr := by
            rw [abs_of_nonneg (normalCutoffDeriv1D_nonneg hε _)]
            exact norm_normalCutoffDeriv1D_le hε hLtr (x 2)
          have h2 : |ψ x| ≤ Mψ * ε := (hψ_mvt x hx2).trans
            (mul_le_mul_of_nonneg_left hgt hMψ0)
          calc |normalCutoffDeriv1D ε (x 2)| * |ψ x|
              ≤ ((2 / ε) * Ltr) * (Mψ * ε) := mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
            _ = 2 * Ltr * Mψ := by field_simp [hε.ne']
      · rw [indicator_of_notMem hxK]
        have hψx : ψ x = 0 := by
          by_contra hne
          exact hxK (hsupp (subset_tsupport ψ hne))
        simp [hψx]
    · refine (ae_restrict_mem measurableSet_halfSpace3).mono fun x hx ↦ ?_
      have hx2 : 0 < x 2 := (mem_halfSpace3_iff x).mp hx
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hx2] with ε ⟨hε0, hε1⟩
      rw [normalCutoffDeriv1D_eq_zero_of_gt hε0 hε1, zero_mul, Complex.ofReal_zero, mul_zero]
  have hcur_eq (ε : ℝ) (hε : 0 < ε) :
      ∫ x in halfSpace3, p x k * (partialDerivReal l (fun y ↦ normalCutoff ε y * ψ y) x : ℂ) =
      ∫ x in halfSpace3, p x l * (partialDerivReal k (fun y ↦ normalCutoff ε y * ψ y) x : ℂ) :=
    ((isCurlFreeOn_iff _ _).mp hcurl) k l (fun y ↦ normalCutoff ε y * ψ y)
      (normalCutoff_mul_isSmoothCompactSupportedOn hε hψ)
  have hterm_lim (a b : Fin 3) (hb_ok : b ≠ 2 ∨ ∀ x : Euclid3, x 2 = 0 → ψ x = 0) :
      Tendsto (fun ε : ℝ ↦
        ∫ x in halfSpace3, p x a *
          (partialDerivReal b (fun y ↦ normalCutoff ε y * ψ y) x : ℂ))
        (𝓝[>] 0) (𝓝 (∫ x in halfSpace3, p x a * (partialDerivReal b ψ x : ℂ))) := by
    by_cases hb : b = 2
    · have hψ0 : ∀ x : Euclid3, x 2 = 0 → ψ x = 0 := hb_ok.resolve_left (not_not.mpr hb)
      have hsum := (hlim_main a b).add (hlim_bdry a hψ0)
      rw [add_zero] at hsum
      refine hsum.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      have hpa : MemLp (fun x ↦ p x a) (pQ3hd q) μHs3hd :=
        (EuclideanSpace.proj (𝕜 := ℂ) a).comp_memLp' hp
      have hi1 : Integrable (fun x ↦ p x a *
          ((normalCutoff ε x * partialDerivReal b ψ x : ℝ) : ℂ)) μHs3hd := by
        have hcc := normalCutoff_mul_isSmoothCompactSupportedOn hε (hψ.partialDerivReal b)
        exact integrableOn_mul_cc_hs_ht hq hpa ⟨hcc.1, hcc.2.1, subset_univ _⟩
      have hi2 : Integrable (fun x ↦ p x a *
          ((normalCutoffDeriv1D ε (x 2) * ψ x : ℝ) : ℂ)) μHs3hd := by
        have hcc := normalCutoffDeriv1D_mul_isSmoothCompactSupportedOn hε hψ
        exact integrableOn_mul_cc_hs_ht hq hpa ⟨hcc.1, hcc.2.1, subset_univ _⟩
      rw [← integral_add hi1 hi2]
      refine setIntegral_congr_fun measurableSet_halfSpace3 fun x _ ↦ ?_
      rw [partialDerivReal_normalCutoff_mul hψ ε b x, ite_eq_left_iff.mpr fun h ↦ absurd hb h,
        Complex.ofReal_add, mul_add]
    · refine (hlim_main a b).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε (_ : 0 < ε)
      refine setIntegral_congr_fun measurableSet_halfSpace3 fun x _ ↦ ?_
      rw [partialDerivReal_normalCutoff_mul hψ ε b x, ite_eq_right_iff.mpr fun h ↦ absurd h hb,
        add_zero]
  have hlimL := hterm_lim k l (hvan.imp And.right id)
  have hlimR := hterm_lim l k (hvan.imp And.left id)
  have hlimL' : Tendsto (fun ε : ℝ ↦
      ∫ x in halfSpace3, p x l *
        (partialDerivReal k (fun y ↦ normalCutoff ε y * ψ y) x : ℂ))
      (𝓝[>] 0) (𝓝 (∫ x in halfSpace3, p x k * (partialDerivReal l ψ x : ℂ))) :=
    hlimL.congr' (by
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      exact hcur_eq ε hε)
  exact tendsto_nhds_unique hlimL' hlimR

private lemma integral_univ_eq_halfSpace_add_reflect_hd {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {g : Euclid3 → E} (hg : Integrable g (volume : Measure Euclid3)) :
    ∫ x : Euclid3, g x = (∫ x in halfSpace3, g x) + ∫ x in halfSpace3, g (reflectHs3 x) := by
  let hsNeg : Set Euclid3 := {x : Euclid3 | x 2 < 0}
  have hmeas_neg : MeasurableSet hsNeg :=
    (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous continuous_const).measurableSet
  have hzero : (volume : Measure Euclid3) {x : Euclid3 | x 2 = 0} = 0 := by
    have hker : {x : Euclid3 | x 2 = 0} =
        (LinearMap.ker (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).toLinearMap : Set Euclid3) := by
      ext x; simp
    rw [hker]
    refine Measure.addHaar_submodule volume _ fun htop ↦ ?_
    have hmem : EuclideanSpace.single (2 : Fin 3) (1 : ℝ) ∈
        LinearMap.ker (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).toLinearMap := by
      rw [htop]; trivial
    simp at hmem
  have hunion : (halfSpace3 ∪ hsNeg : Set Euclid3) =ᵐ[volume] Set.univ := by
    rw [ae_eq_set]
    exact ⟨by simp, measure_mono_null (fun x hx ↦ by
      simp only [Set.mem_sdiff, mem_univ, true_and, mem_union, mem_halfSpace3_iff, hsNeg,
        Set.mem_ofPred_eq, not_or, not_lt] at hx
      exact le_antisymm hx.1 hx.2) hzero⟩
  have hdisj : Disjoint halfSpace3 hsNeg :=
    Set.disjoint_left.mpr fun x h1 h2 ↦ not_lt.mpr ((mem_halfSpace3_iff x).mp h1).le h2
  rw [← setIntegral_univ, ← setIntegral_congr_set hunion,
    setIntegral_union hdisj hmeas_neg hg.integrableOn hg.integrableOn]
  congr 1
  have hmp : MeasurePreserving reflectHs3 μHs3 (volume.restrict hsNeg) := by
    simpa [show reflectHs3 ⁻¹' hsNeg = halfSpace3 by
      ext x; simp [hsNeg, mem_halfSpace3_iff, reflectHs3_apply]] using
      reflectHs3.measurePreserving.restrict_preimage hmeas_neg
  exact (hmp.integral_comp' (f := reflectHs3.toHomeomorph.toMeasurableEquiv) (g := g)).symm

private lemma partialDerivReal_comp_reflectHs3_hd {φ : Euclid3 → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (k : Fin 3) (x : Euclid3) :
    partialDerivReal k (fun y ↦ φ (reflectHs3 y)) x =
      (if k = 2 then (-1 : ℝ) else 1) * partialDerivReal k φ (reflectHs3 x) := by
  have hfd : HasFDerivAt (fun y ↦ φ (reflectHs3 y))
      ((fderiv ℝ φ (reflectHs3 x)).comp reflectHs3.toContinuousLinearMap) x :=
    (hφ.differentiable (by simp) (reflectHs3 x)).hasFDerivAt.comp x
      reflectHs3.toContinuousLinearMap.hasFDerivAt
  rw [partialDerivReal_apply, hfd.fderiv, ContinuousLinearMap.comp_apply]
  have hsingle : reflectHs3.toContinuousLinearMap (EuclideanSpace.single k (1 : ℝ)) =
      (if k = 2 then (-1 : ℝ) else 1) • EuclideanSpace.single k (1 : ℝ) := by
    ext j; fin_cases k <;> fin_cases j <;> simp [reflectHs3_apply]
  rw [hsingle, map_smul, smul_eq_mul, ← partialDerivReal_apply]

private lemma reflectVecEvenOdd_reflect_of_pos_hd (p : Euclid3 → Vec3C) {x : Euclid3}
    (hx : 0 < x 2) (a : Fin 3) :
    reflectVecEvenOdd p (reflectHs3 x) a =
      ((if a = 2 then (-1 : ℝ) else 1 : ℝ) : ℂ) * p x a := by
  rw [reflectVecEvenOdd_apply]
  have hneg : ¬ 0 < (reflectHs3 x) 2 := by simp [reflectHs3_apply]; linarith
  by_cases ha : a = 2
  · subst ha
    have hodd : oddExtHs (fun y ↦ p y 2) (reflectHs3 x) = -p (reflectHs3 (reflectHs3 x)) 2 := by
      change (if 0 < (reflectHs3 x) 2 then p (reflectHs3 x) 2 else -p (reflectHs3 (reflectHs3 x)) 2)
        = _
      exact ite_eq_right_iff.mpr fun h ↦ absurd h hneg
    simp [hodd, reflectHs3_invol]
  · have heven : evenExtHs (fun y ↦ p y a) (reflectHs3 x) = p (reflectHs3 (reflectHs3 x)) a := by
      change (if 0 < (reflectHs3 x) 2 then p (reflectHs3 x) a else p (reflectHs3 (reflectHs3 x)) a)
        = _
      exact ite_eq_right_iff.mpr fun h ↦ absurd h hneg
    simp [ha, heven, reflectHs3_invol]

/-- Even/odd reflection of a curl-free field $p \in L^q(\mathbb{R}^3_+; \mathbb{C}^3)$
($1 < q < \infty$) is curl-free on the whole space $\mathbb{R}^3$. -/
theorem isCurlFreeOn_reflectVecEvenOdd {q : ℝ} (hq : 1 < q) {p : Euclid3 → Vec3C}
    (hp : MemLp p (ENNReal.ofReal q) (volume.restrict halfSpace3))
    (hcurl : IsCurlFreeOn halfSpace3 p) :
    IsCurlFreeOn Set.univ (reflectVecEvenOdd p) := by
  have hpe := (memLp_reflectVecEvenOdd hq hp).1
  rw [isCurlFreeOn_iff]
  intro k l φ hφ
  rw [setIntegral_univ, setIntegral_univ]
  by_cases hkl : k = l
  · subst hkl; rfl
  have hφR : IsSmoothCompactSupportedOn Set.univ (fun x ↦ φ (reflectHs3 x)) :=
    ⟨hφ.1.comp_homeomorph reflectHs3.toHomeomorph,
      hφ.2.1.comp reflectHs3.toContinuousLinearEquiv.contDiff, subset_univ _⟩
  have hcc (ψ : Euclid3 → ℝ) (hψ : IsSmoothCompactSupportedOn Set.univ ψ) :
      MemLp (fun x ↦ (ψ x : ℂ)) (pQ3hd (q / (q - 1))) volume :=
    (Complex.continuous_ofReal.comp hψ.2.1.continuous).memLp_of_hasCompactSupport
      (hψ.1.comp_left Complex.ofReal_zero)
  have hintL : Integrable (fun x ↦ reflectVecEvenOdd p x k * (partialDerivReal l φ x : ℂ)) volume :=
    (norm_integral_mul_le_lpNorm_mul hq ((EuclideanSpace.proj (𝕜 := ℂ) k).comp_memLp' hpe)
      (hcc _ (hφ.partialDerivReal l))).1
  have hintR : Integrable (fun x ↦ reflectVecEvenOdd p x l * (partialDerivReal k φ x : ℂ)) volume :=
    (norm_integral_mul_le_lpNorm_mul hq ((EuclideanSpace.proj (𝕜 := ℂ) l).comp_memLp' hpe)
      (hcc _ (hφ.partialDerivReal k))).1
  rw [integral_univ_eq_halfSpace_add_reflect_hd hintL,
    integral_univ_eq_halfSpace_add_reflect_hd hintR]
  let sk : ℝ := if k = 2 then -1 else 1
  let sl : ℝ := if l = 2 then -1 else 1
  let σ : ℝ := sk * sl
  let ψ : Euclid3 → ℝ := fun x ↦ φ x + σ * φ (reflectHs3 x)
  have hψ : IsSmoothCompactSupportedOn Set.univ ψ :=
    ⟨hφ.1.add hφR.1.mul_left, hφ.2.1.add (contDiff_const.mul hφR.2.1), subset_univ _⟩
  have hψ_deriv (a : Fin 3) (x : Euclid3) :
      partialDerivReal a ψ x = partialDerivReal a φ x +
        σ * (if a = 2 then (-1 : ℝ) else 1) * partialDerivReal a φ (reflectHs3 x) := by
    have hfd : HasFDerivAt ψ (fderiv ℝ φ x + σ • fderiv ℝ (fun y ↦ φ (reflectHs3 y)) x) x :=
      (hφ.2.1.differentiable (by simp) x).hasFDerivAt.add
        ((hφR.2.1.differentiable (by simp) x).hasFDerivAt.const_mul σ)
    rw [partialDerivReal_apply, hfd.fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul, ← partialDerivReal_apply,
      partialDerivReal_comp_reflectHs3_hd hφ.2.1 a x]
    ring
  have hfold (a b : Fin 3)
      (hsg : σ * (if b = 2 then (-1 : ℝ) else 1) = (if a = 2 then (-1 : ℝ) else 1))
      (hint : Integrable (fun x ↦ reflectVecEvenOdd p x a * (partialDerivReal b φ x : ℂ)) volume) :
      (∫ x in halfSpace3, reflectVecEvenOdd p x a * (partialDerivReal b φ x : ℂ)) +
      (∫ x in halfSpace3, reflectVecEvenOdd p (reflectHs3 x) a *
        (partialDerivReal b φ (reflectHs3 x) : ℂ)) =
      ∫ x in halfSpace3, p x a * (partialDerivReal b ψ x : ℂ) := by
    have h1 : Integrable (fun x ↦ reflectVecEvenOdd p x a * (partialDerivReal b φ x : ℂ)) μHs3hd :=
      hint.integrableOn
    have h2 : Integrable (fun x ↦ reflectVecEvenOdd p (reflectHs3 x) a *
        (partialDerivReal b φ (reflectHs3 x) : ℂ)) μHs3hd :=
      (reflectHs3.measurePreserving.integrable_comp_of_integrable hint).integrableOn
    rw [← integral_add h1 h2]
    refine setIntegral_congr_fun measurableSet_halfSpace3 fun x hx ↦ ?_
    have hx0 : 0 < x 2 := (mem_halfSpace3_iff x).mp hx
    rw [hψ_deriv b x, hsg, reflectVecEvenOdd_of_pos p hx0,
      reflectVecEvenOdd_reflect_of_pos_hd p hx0 a]
    push_cast; ring
  have hsgL : σ * (if l = 2 then (-1 : ℝ) else 1) = (if k = 2 then (-1 : ℝ) else 1) := by
    dsimp only [σ, sk, sl]; split_ifs <;> ring
  have hsgR : σ * (if k = 2 then (-1 : ℝ) else 1) = (if l = 2 then (-1 : ℝ) else 1) := by
    dsimp only [σ, sk, sl]; split_ifs <;> ring
  rw [hfold k l hsgL hintL, hfold l k hsgR hintR]
  have hvan : (k ≠ 2 ∧ l ≠ 2) ∨ ∀ x : Euclid3, x 2 = 0 → ψ x = 0 := by
    by_cases hk2 : k = 2
    · right; intro x hx
      have hl2 : l ≠ 2 := fun h ↦ hkl (hk2.trans h.symm)
      have hRx : reflectHs3 x = x := by ext j; fin_cases j <;> simp [reflectHs3_apply, hx]
      simp [ψ, σ, sk, sl, hk2, hl2, hRx]
    · by_cases hl2 : l = 2
      · right; intro x hx
        have hRx : reflectHs3 x = x := by ext j; fin_cases j <;> simp [reflectHs3_apply, hx]
        simp [ψ, σ, sk, sl, hk2, hl2, hRx]
      · exact Or.inl ⟨hk2, hl2⟩
  exact curl_halfSpace_of_vanish hq hp hcurl hψ hvan

end CurlFreeReflection

/-! ### Section 4: $L^q$–$L^{q'}$ Helmholtz Orthogonality on $\mathbb{R}^3_+$ -/

section HelmholtzOrthogonality

private lemma wholeSpaceRieszHess_symm {q : ℝ} (hq : 1 < q) [Fact (1 ≤ pQ3hd q)] (k m : Fin 3) :
    wholeSpaceRieszHess (ofReal_q_gt_one_hd hq) ENNReal.ofReal_ne_top k m =
      wholeSpaceRieszHess (ofReal_q_gt_one_hd hq) ENNReal.ofReal_ne_top m k := by
  have hd : DenseRange (SchwartzMap.toLpCLM ℂ ℂ (pQ3hd q) (volume : Measure Euclid3)) :=
    SchwartzMap.denseRange_toLpCLM ENNReal.ofReal_ne_top
  ext1 f
  have heq : (wholeSpaceRieszHess (ofReal_q_gt_one_hd hq) ENNReal.ofReal_ne_top k m :
        Lp ℂ (pQ3hd q) volume → Lp ℂ (pQ3hd q) volume) =
      wholeSpaceRieszHess (ofReal_q_gt_one_hd hq) ENNReal.ofReal_ne_top m k :=
    hd.equalizer (wholeSpaceRieszHess _ _ k m).continuous (wholeSpaceRieszHess _ _ m k).continuous
      (funext fun φ ↦ by
        dsimp only [Function.comp_apply, SchwartzMap.toLpCLM_apply]
        have hsym : (memLp_top_rieszHessSym k m).toLp (rieszHessSym k m) =
            (memLp_top_rieszHessSym m k).toLp (rieszHessSym m k) := by
          apply Lp.ext
          filter_upwards [(memLp_top_rieszHessSym k m).coeFn_toLp,
            (memLp_top_rieszHessSym m k).coeFn_toLp] with ξ h1 h2
          rw [h1, h2, rieszHessSym_apply, rieszHessSym_apply]; ring
        apply Lp.ext
        have h1 := wholeSpaceRieszHess_schwartz (ofReal_q_gt_one_hd hq) ENNReal.ofReal_ne_top k m φ
        have h2 := wholeSpaceRieszHess_schwartz (ofReal_q_gt_one_hd hq) ENNReal.ofReal_ne_top m k φ
        rw [hsym] at h1
        exact h1.trans h2.symm)
  exact congrFun heq f

private lemma integral_wholeSpaceRieszHess_sesq {q r : ℝ} (hq : 1 < q) (hr : 1 < r)
    (hqr : q.HolderConjugate r) [Fact (1 ≤ pQ3hd q)] [Fact (1 ≤ pQ3hd r)] (k m : Fin 3)
    (f : Lp ℂ (pQ3hd q) (volume : Measure Euclid3))
    (g : Lp ℂ (pQ3hd r) (volume : Measure Euclid3)) :
    ∫ x : Euclid3,
        wholeSpaceRieszHess (ofReal_q_gt_one_hd hq) ENNReal.ofReal_ne_top k m f x * star (g x) =
      ∫ x : Euclid3,
        f x * star (wholeSpaceRieszHess (ofReal_q_gt_one_hd hr) ENNReal.ofReal_ne_top k m g x) := by
  have hr_eq : r = q / (q - 1) := by
    have h1 := hqr.inv_add_inv_eq_one
    have hq0 : q ≠ 0 := by linarith
    have hr0 : r ≠ 0 := by linarith
    have hqm : q - 1 ≠ 0 := by linarith
    field_simp [hq0, hr0, hqm] at h1 ⊢
    linarith
  have hq_eq : q = r / (r - 1) := by
    have h1 := hqr.inv_add_inv_eq_one
    have hq0 : q ≠ 0 := by linarith
    have hr0 : r ≠ 0 := by linarith
    have hrm : r - 1 ≠ 0 := by linarith
    field_simp [hq0, hr0, hrm] at h1 ⊢
    linarith
  let Tq := wholeSpaceRieszHess (ofReal_q_gt_one_hd hq) ENNReal.ofReal_ne_top k m
  let Tr := wholeSpaceRieszHess (ofReal_q_gt_one_hd hr) ENNReal.ofReal_ne_top k m
  have hcont_star : Continuous (fun h : Lp ℂ (pQ3hd r) (volume : Measure Euclid3) ↦
      ∫ x : Euclid3, (Tq f) x * star (h x)) := by
    have h1 : Continuous (fun h : Lp ℂ (pQ3hd r) (volume : Measure Euclid3) ↦
        ∫ x : Euclid3, h x * star ((Tq f) x)) :=
      continuous_integral_mul_lp hr (by rw [← hq_eq]; exact (Lp.memLp (Tq f)).star)
    have h2 : Continuous (fun h : Lp ℂ (pQ3hd r) (volume : Measure Euclid3) ↦
        (starRingEnd ℂ) (∫ x : Euclid3, h x * star ((Tq f) x))) :=
      Complex.conjCLE.continuous.comp h1
    refine h2.congr fun h ↦ ?_
    rw [← Complex.conjCLE_apply, ← Complex.conjCLE.integral_comp_comm]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp [mul_comm]
  have hcontR : Continuous (fun h : Lp ℂ (pQ3hd r) (volume : Measure Euclid3) ↦
      ∫ x : Euclid3, f x * star (Tr h x)) := by
    have h1 : Continuous (fun h : Lp ℂ (pQ3hd r) (volume : Measure Euclid3) ↦
        ∫ x : Euclid3, (Tr h) x * star (f x)) :=
      (continuous_integral_mul_lp hr (by rw [← hq_eq]; exact (Lp.memLp f).star)).comp Tr.continuous
    have h2 : Continuous (fun h : Lp ℂ (pQ3hd r) (volume : Measure Euclid3) ↦
        (starRingEnd ℂ) (∫ x : Euclid3, (Tr h) x * star (f x))) :=
      Complex.conjCLE.continuous.comp h1
    refine h2.congr fun h ↦ ?_
    rw [← Complex.conjCLE_apply, ← Complex.conjCLE.integral_comp_comm]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp [mul_comm]
  have hd : DenseRange (SchwartzMap.toLpCLM ℂ ℂ (pQ3hd r) (volume : Measure Euclid3)) :=
    SchwartzMap.denseRange_toLpCLM ENNReal.ofReal_ne_top
  have heq : (fun h : Lp ℂ (pQ3hd r) (volume : Measure Euclid3) ↦
      ∫ x : Euclid3, Tq f x * star (h x)) =
      fun h : Lp ℂ (pQ3hd r) (volume : Measure Euclid3) ↦
        ∫ x : Euclid3, f x * star (Tr h x) :=
    hd.equalizer hcont_star hcontR (funext fun ψ ↦ by
      dsimp only [Function.comp_apply, SchwartzMap.toLpCLM_apply]
      have hsch := integral_wholeSpaceRieszHess_mul_schwartz hq k m f ψ
      have hTr_ae := wholeSpaceRieszHess_schwartz (ofReal_q_gt_one_hd hr)
        ENNReal.ofReal_ne_top k m ψ
      calc ∫ x, Tq f x * star ((ψ.toLp (pQ3hd r) volume) x)
          = ∫ x, Tq f x * star (ψ x) := integral_congr_ae <| by
              filter_upwards [ψ.coeFn_toLp (pQ3hd r) volume] with x hx; rw [hx]
        _ = ∫ x, f x * star (Lp.fourierMultiplierCLM ℂ
              ((memLp_top_rieszHessSym k m).toLp (rieszHessSym k m)) (ψ.toLp 2 volume) x) := hsch
        _ = ∫ x, f x * star (Tr (ψ.toLp (pQ3hd r) volume) x) := integral_congr_ae <| by
              filter_upwards [hTr_ae] with x hx; rw [hx])
  exact congrFun heq g

private lemma rieszHess_sum_eq_self_of_curlFree {q : ℝ} (hq : 1 < q) [Fact (1 ≤ pQ3hd q)]
    {p : Euclid3 → Vec3C} (hp : MemLp p (pQ3hd q) (volume : Measure Euclid3))
    (hcurl : IsCurlFreeOn Set.univ p) (k : Fin 3) :
    (fun x : Euclid3 ↦ ∑ m : Fin 3,
      wholeSpaceRieszHess (ofReal_q_gt_one_hd hq) ENNReal.ofReal_ne_top k m
        (((EuclideanSpace.proj (𝕜 := ℂ) m).comp_memLp' hp).toLp (fun y ↦ p y m)) x) =ᵐ[volume]
      fun x ↦ p x k := by
  let hpq := ofReal_q_gt_one_hd hq
  let pm (m : Fin 3) : Lp ℂ (pQ3hd q) volume :=
    ((EuclideanSpace.proj (𝕜 := ℂ) m).comp_memLp' hp).toLp (fun y ↦ p y m)
  let P (a : Fin 3) (x : Euclid3) : ℂ :=
    ∑ m : Fin 3, wholeSpaceRieszHess hpq ENNReal.ofReal_ne_top a m (pm m) x
  have hP_m (a : Fin 3) : MemLp (P a) (pQ3hd q) volume :=
    memLp_finsetSum Finset.univ fun _ _ ↦ Lp.memLp _
  have hzero : (fun x ↦ P k x - p x k) =ᵐ[volume] 0 := by
    refine ae_eq_zero_of_harmonic_memLp hq ((hP_m k).sub
      ((EuclideanSpace.proj (𝕜 := ℂ) k).comp_memLp' hp)) fun φ hφ ↦ ?_
    have hcc (ψ : Euclid3 → ℝ) (hψ : IsSmoothCompactSupportedOn Set.univ ψ) :
        MemLp (fun x ↦ (ψ x : ℂ)) (pQ3hd (q / (q - 1))) volume :=
      (Complex.continuous_ofReal.comp hψ.2.1.continuous).memLp_of_hasCompactSupport
        (hψ.1.comp_left Complex.ofReal_zero)
    have hint_diff (l : Fin 3) :
        Integrable (fun x ↦ (P k x - p x k) * (partialDerivReal l (partialDerivReal l φ) x : ℂ))
          volume :=
      (norm_integral_mul_le_lpNorm_mul hq
        ((hP_m k).sub ((EuclideanSpace.proj (𝕜 := ℂ) k).comp_memLp' hp))
        (hcc _ ((hφ.partialDerivReal l).partialDerivReal l))).1
    have hsplit : (fun x : Euclid3 ↦ (P k x - p x k) *
          ∑ l : Fin 3, (multiIndexPartialDeriv (unitMultiIndex l + unitMultiIndex l) φ x : ℂ)) =
        fun x ↦ ∑ l : Fin 3,
          (P k x - p x k) * (partialDerivReal l (partialDerivReal l φ) x : ℂ) := by
      ext x; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ ↦ ?_
      congr 2
      rw [multiIndexPartialDeriv_add _ _ hφ.2.1, multiIndexPartialDeriv_unitMultiIndex,
        multiIndexPartialDeriv_unitMultiIndex]
    rw [hsplit, integral_finsetSum Finset.univ fun l _ ↦ hint_diff l]
    have hP_int (a : Fin 3) (ψ : Euclid3 → ℝ) (hψ : IsSmoothCompactSupportedOn Set.univ ψ) :
        Integrable (fun x ↦ P a x * (ψ x : ℂ)) volume :=
      (norm_integral_mul_le_lpNorm_mul hq (hP_m a) (hcc _ hψ)).1
    have hp_int (a : Fin 3) (ψ : Euclid3 → ℝ) (hψ : IsSmoothCompactSupportedOn Set.univ ψ) :
        Integrable (fun x ↦ p x a * (ψ x : ℂ)) volume :=
      (norm_integral_mul_le_lpNorm_mul hq ((EuclideanSpace.proj (𝕜 := ℂ) a).comp_memLp' hp)
        (hcc _ hψ)).1
    have hR_int (a m : Fin 3) (ψ : Euclid3 → ℝ) (hψ : IsSmoothCompactSupportedOn Set.univ ψ) :
        Integrable (fun x ↦ wholeSpaceRieszHess hpq ENNReal.ofReal_ne_top a m (pm m) x * (ψ x : ℂ))
          volume :=
      (norm_integral_mul_le_lpNorm_mul hq (Lp.memLp _) (hcc _ hψ)).1
    have hcomm (l : Fin 3) (x : Euclid3) :
        partialDerivReal k (partialDerivReal l φ) x =
          partialDerivReal l (partialDerivReal k φ) x := by
      rw [← multiIndexPartialDeriv_unitMultiIndex k, ← multiIndexPartialDeriv_unitMultiIndex l φ,
        ← multiIndexPartialDeriv_add _ _ hφ.2.1, add_comm (unitMultiIndex k) (unitMultiIndex l),
        multiIndexPartialDeriv_add _ _ hφ.2.1, multiIndexPartialDeriv_unitMultiIndex,
        multiIndexPartialDeriv_unitMultiIndex]
    have hterm (l : Fin 3) :
        ∫ x, (P k x - p x k) * (partialDerivReal l (partialDerivReal l φ) x : ℂ) =
          (∫ x, P l x * (partialDerivReal l (partialDerivReal k φ) x : ℂ)) -
          ∫ x, p x l * (partialDerivReal l (partialDerivReal k φ) x : ℂ) := by
      have hsub : (fun x ↦ (P k x - p x k) * (partialDerivReal l (partialDerivReal l φ) x : ℂ)) =
          fun x ↦ P k x * (partialDerivReal l (partialDerivReal l φ) x : ℂ) -
            p x k * (partialDerivReal l (partialDerivReal l φ) x : ℂ) := funext fun _ ↦ by ring
      rw [hsub, integral_sub (hP_int k _ ((hφ.partialDerivReal l).partialDerivReal l))
        (hp_int k _ ((hφ.partialDerivReal l).partialDerivReal l))]
      congr 1
      · have hL : ∫ x, P k x * (partialDerivReal l (partialDerivReal l φ) x : ℂ) =
            ∑ m : Fin 3, ∫ x, wholeSpaceRieszHess hpq ENNReal.ofReal_ne_top k m (pm m) x *
              (partialDerivReal l (partialDerivReal l φ) x : ℂ) := by
          simp_rw [P, Finset.sum_mul]
          exact integral_finsetSum Finset.univ fun m _ ↦
            hR_int k m _ ((hφ.partialDerivReal l).partialDerivReal l)
        have hR : ∫ x, P l x * (partialDerivReal l (partialDerivReal k φ) x : ℂ) =
            ∑ m : Fin 3, ∫ x, wholeSpaceRieszHess hpq ENNReal.ofReal_ne_top l m (pm m) x *
              (partialDerivReal l (partialDerivReal k φ) x : ℂ) := by
          simp_rw [P, Finset.sum_mul]
          exact integral_finsetSum Finset.univ fun m _ ↦
            hR_int l m _ ((hφ.partialDerivReal k).partialDerivReal l)
        rw [hL, hR]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [integral_wholeSpaceRieszHess_curl_eq hq k l m (pm m) (hφ.partialDerivReal l)]
        exact integral_congr_ae (Eventually.of_forall fun x ↦ by dsimp only; rw [hcomm l x])
      · have hc := ((isCurlFreeOn_iff _ _).mp hcurl) k l (partialDerivReal l φ)
          (hφ.partialDerivReal l)
        rw [setIntegral_univ, setIntegral_univ] at hc
        rw [hc]
        exact integral_congr_ae (Eventually.of_forall fun x ↦ by dsimp only; rw [hcomm l x])
    simp_rw [hterm, Finset.sum_sub_distrib]
    have hP_sum : (∑ l : Fin 3, ∫ x, P l x * (partialDerivReal l (partialDerivReal k φ) x : ℂ)) =
        ∑ m : Fin 3, ∫ x, p x m * (partialDerivReal m (partialDerivReal k φ) x : ℂ) := by
      have h1 : (∑ l : Fin 3, ∫ x, P l x * (partialDerivReal l (partialDerivReal k φ) x : ℂ)) =
          ∑ l : Fin 3, ∑ m : Fin 3, ∫ x,
            wholeSpaceRieszHess hpq ENNReal.ofReal_ne_top l m (pm m) x *
              (partialDerivReal l (partialDerivReal k φ) x : ℂ) :=
        Finset.sum_congr rfl fun l _ ↦ by
          simp_rw [P, Finset.sum_mul]
          exact integral_finsetSum Finset.univ fun m _ ↦
            hR_int l m _ ((hφ.partialDerivReal k).partialDerivReal l)
      rw [h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [integral_sum_wholeSpaceRieszHess_mul_partialDeriv hq m (pm m) (hφ.partialDerivReal k)]
      refine integral_congr_ae ?_
      have hpm_ae : (pm m : Euclid3 → ℂ) =ᵐ[volume] fun y ↦ p y m :=
        MemLp.coeFn_toLp (f := fun y ↦ p y m) ((EuclideanSpace.proj (𝕜 := ℂ) m).comp_memLp' hp)
      filter_upwards [hpm_ae] with x hx
      rw [hx]
    rw [hP_sum, sub_self]
  exact hzero.mono fun x hx ↦ sub_eq_zero.mp hx

private lemma rieszHess_sum_eq_zero_of_divFree {r : ℝ} (hr : 1 < r) [Fact (1 ≤ pQ3hd r)]
    {v : Euclid3 → Vec3C} (hv : MemLp v (pQ3hd r) (volume : Measure Euclid3))
    (hdiv : HasDistributionalDiv Set.univ v 0) (m : Fin 3) :
    (fun x : Euclid3 ↦ ∑ k : Fin 3,
      wholeSpaceRieszHess (ofReal_q_gt_one_hd hr) ENNReal.ofReal_ne_top m k
        (((EuclideanSpace.proj (𝕜 := ℂ) k).comp_memLp' hv).toLp (fun y ↦ v y k)) x)
      =ᵐ[volume] 0 := by
  let hpr := ofReal_q_gt_one_hd hr
  let vk (k : Fin 3) : Lp ℂ (pQ3hd r) volume :=
    ((EuclideanSpace.proj (𝕜 := ℂ) k).comp_memLp' hv).toLp (fun y ↦ v y k)
  let V (x : Euclid3) : ℂ :=
    ∑ k : Fin 3, wholeSpaceRieszHess hpr ENNReal.ofReal_ne_top m k (vk k) x
  have hV_m : MemLp V (pQ3hd r) volume := memLp_finsetSum Finset.univ fun _ _ ↦ Lp.memLp _
  refine ae_eq_zero_of_harmonic_memLp hr hV_m fun φ hφ ↦ ?_
  have hcc (ψ : Euclid3 → ℝ) (hψ : IsSmoothCompactSupportedOn Set.univ ψ) :
      MemLp (fun x ↦ (ψ x : ℂ)) (pQ3hd (r / (r - 1))) volume :=
    (Complex.continuous_ofReal.comp hψ.2.1.continuous).memLp_of_hasCompactSupport
      (hψ.1.comp_left Complex.ofReal_zero)
  have hR_int (a k : Fin 3) (ψ : Euclid3 → ℝ) (hψ : IsSmoothCompactSupportedOn Set.univ ψ) :
      Integrable (fun x ↦ wholeSpaceRieszHess hpr ENNReal.ofReal_ne_top a k (vk k) x * (ψ x : ℂ))
        volume :=
    (norm_integral_mul_le_lpNorm_mul hr (Lp.memLp _) (hcc _ hψ)).1
  have hV_int (ψ : Euclid3 → ℝ) (hψ : IsSmoothCompactSupportedOn Set.univ ψ) :
      Integrable (fun x ↦ V x * (ψ x : ℂ)) volume :=
    (norm_integral_mul_le_lpNorm_mul hr hV_m (hcc _ hψ)).1
  have hsplit : (fun x : Euclid3 ↦ V x *
        ∑ l : Fin 3, (multiIndexPartialDeriv (unitMultiIndex l + unitMultiIndex l) φ x : ℂ)) =
      fun x ↦ ∑ l : Fin 3, V x * (partialDerivReal l (partialDerivReal l φ) x : ℂ) := by
    ext x; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ ↦ ?_
    congr 2
    rw [multiIndexPartialDeriv_add _ _ hφ.2.1, multiIndexPartialDeriv_unitMultiIndex,
      multiIndexPartialDeriv_unitMultiIndex]
  rw [hsplit, integral_finsetSum Finset.univ fun l _ ↦
    hV_int _ ((hφ.partialDerivReal l).partialDerivReal l)]
  have hcomm (l : Fin 3) (x : Euclid3) :
      partialDerivReal m (partialDerivReal l φ) x =
        partialDerivReal l (partialDerivReal m φ) x := by
    rw [← multiIndexPartialDeriv_unitMultiIndex m, ← multiIndexPartialDeriv_unitMultiIndex l φ,
      ← multiIndexPartialDeriv_add _ _ hφ.2.1, add_comm (unitMultiIndex m) (unitMultiIndex l),
      multiIndexPartialDeriv_add _ _ hφ.2.1, multiIndexPartialDeriv_unitMultiIndex,
      multiIndexPartialDeriv_unitMultiIndex]
  have h1 : (∑ l : Fin 3, ∫ x, V x * (partialDerivReal l (partialDerivReal l φ) x : ℂ)) =
      ∑ k : Fin 3, ∑ l : Fin 3, ∫ x,
        wholeSpaceRieszHess hpr ENNReal.ofReal_ne_top l k (vk k) x *
          (partialDerivReal l (partialDerivReal m φ) x : ℂ) := by
    have ha : (∑ l : Fin 3, ∫ x, V x * (partialDerivReal l (partialDerivReal l φ) x : ℂ)) =
        ∑ l : Fin 3, ∑ k : Fin 3, ∫ x,
          wholeSpaceRieszHess hpr ENNReal.ofReal_ne_top m k (vk k) x *
            (partialDerivReal l (partialDerivReal l φ) x : ℂ) :=
      Finset.sum_congr rfl fun l _ ↦ by
        simp_rw [V, Finset.sum_mul]
        exact integral_finsetSum Finset.univ fun k _ ↦
          hR_int m k _ ((hφ.partialDerivReal l).partialDerivReal l)
    rw [ha, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    rw [integral_wholeSpaceRieszHess_curl_eq hr m l k (vk k) (hφ.partialDerivReal l)]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by dsimp only; rw [hcomm l x])
  rw [h1]
  have h2 (k : Fin 3) : (∑ l : Fin 3, ∫ x,
        wholeSpaceRieszHess hpr ENNReal.ofReal_ne_top l k (vk k) x *
          (partialDerivReal l (partialDerivReal m φ) x : ℂ)) =
      ∫ x, v x k * (partialDerivReal k (partialDerivReal m φ) x : ℂ) := by
    rw [integral_sum_wholeSpaceRieszHess_mul_partialDeriv hr k (vk k) (hφ.partialDerivReal m)]
    refine integral_congr_ae ?_
    have hvk_ae : (vk k : Euclid3 → ℂ) =ᵐ[volume] fun y ↦ v y k :=
      MemLp.coeFn_toLp (f := fun y ↦ v y k) ((EuclideanSpace.proj (𝕜 := ℂ) k).comp_memLp' hv)
    filter_upwards [hvk_ae] with x hx
    rw [hx]
  simp_rw [h2]
  have hint_v (k : Fin 3) :
      Integrable (fun x ↦ v x k * (partialDerivReal k (partialDerivReal m φ) x : ℂ)) volume :=
    (norm_integral_mul_le_lpNorm_mul hr ((EuclideanSpace.proj (𝕜 := ℂ) k).comp_memLp' hv)
      (hcc _ ((hφ.partialDerivReal m).partialDerivReal k))).1
  rw [← integral_finsetSum Finset.univ fun k _ ↦ hint_v k]
  have hd := hdiv (partialDerivReal m φ) (hφ.partialDerivReal m)
  rw [setIntegral_univ, setIntegral_univ] at hd
  simpa using hd

/-- $L^q$–$L^r$ Helmholtz orthogonality on $\mathbb{R}^3_+$ ($1/q + 1/r = 1$): any curl-free
vector field $p \in L^q(\mathbb{R}^3_+; \mathbb{C}^3)$ is orthogonal to every divergence-free
vector field $w \in W^{1,r}_0(\mathbb{R}^3_+; \mathbb{C}^3)$. -/
theorem integral_curlFree_dot_divFree_eq_zero_halfSpace3 {q r : ℝ} (hq : 1 < q) (hr : 1 < r)
    (hqr : q.HolderConjugate r)
    {p : Euclid3 → Vec3C} (hp : MemLp p (ENNReal.ofReal q) (volume.restrict halfSpace3))
    (hcurl : IsCurlFreeOn halfSpace3 p)
    {w : Euclid3 → Vec3C} {Dw : Euclid3 → Mat3C}
    (hw : MemLp w (ENNReal.ofReal r) (volume.restrict halfSpace3))
    (hDw : MemLp Dw (ENNReal.ofReal r) (volume.restrict halfSpace3))
    (htrace : HasZeroDirichletTraceOn halfSpace3 r w Dw)
    (hdiv : (fun x ↦ divOfGrad (Dw x)) =ᵐ[volume.restrict halfSpace3] 0) :
    ∫ x in halfSpace3, ∑ j : Fin 3, p x j * w x j = 0 := by
  have : Fact ((1 : ℝ≥0∞) ≤ pQ3hd q) := fact_one_le_hd hq
  have : Fact ((1 : ℝ≥0∞) ≤ pQ3hd r) := fact_one_le_hd hr
  have hr_eq : r = q / (q - 1) := by
    have h1 := hqr.inv_add_inv_eq_one
    have hq0 : q ≠ 0 := by linarith
    have hr0 : r ≠ 0 := by linarith
    have hqm : q - 1 ≠ 0 := by linarith
    field_simp [hq0, hr0, hqm] at h1 ⊢
    linarith
  let pe : Euclid3 → Vec3C := reflectVecEvenOdd p
  have hpe_m : MemLp pe (pQ3hd q) volume := (memLp_reflectVecEvenOdd hq hp).1
  have hpe_curl : IsCurlFreeOn Set.univ pe := isCurlFreeOn_reflectVecEvenOdd hq hp hcurl
  let we : Euclid3 → Vec3C := halfSpace3.indicator w
  have hwe_m : MemLp we (pQ3hd r) volume :=
    (memLp_indicator_iff_restrict measurableSet_halfSpace3.nullMeasurableSet).mpr hw
  let ve : Euclid3 → Vec3C := fun x ↦ WithLp.toLp 2 fun j ↦ star (we x j)
  have hve_m : MemLp ve (pQ3hd r) volume := by
    have hsum : ve = fun x ↦ ∑ j : Fin 3, star (we x j) • EuclideanSpace.single j (1 : ℂ) := by
      ext x j; fin_cases j <;> simp [ve, Fin.sum_univ_three]
    rw [hsum]
    exact memLp_finsetSum Finset.univ fun j _ ↦
      ((ContinuousLinearMap.id ℂ ℂ).smulRight (EuclideanSpace.single j (1 : ℂ))).comp_memLp'
        ((EuclideanSpace.proj (𝕜 := ℂ) j).comp_memLp' hwe_m).star
  have hve_div : HasDistributionalDiv Set.univ ve 0 := by
    intro φ hφ
    rw [setIntegral_univ, setIntegral_univ]
    have hcc (j : Fin 3) : MemLp (fun x ↦ (partialDerivReal j φ x : ℂ))
        (pQ3hd (r / (r - 1))) volume :=
      (Complex.continuous_ofReal.comp
        (hφ.partialDerivReal j).2.1.continuous).memLp_of_hasCompactSupport
        ((hφ.partialDerivReal j).1.comp_left Complex.ofReal_zero)
    have hint_w (j : Fin 3) : Integrable (fun x ↦ we x j * (partialDerivReal j φ x : ℂ)) volume :=
      (norm_integral_mul_le_lpNorm_mul hr ((EuclideanSpace.proj (𝕜 := ℂ) j).comp_memLp' hwe_m)
        (hcc j)).1
    have hint_v (j : Fin 3) : Integrable (fun x ↦ ve x j * (partialDerivReal j φ x : ℂ)) volume :=
      (norm_integral_mul_le_lpNorm_mul hr ((EuclideanSpace.proj (𝕜 := ℂ) j).comp_memLp' hve_m)
        (hcc j)).1
    have hw_zero : ∫ x, ∑ j : Fin 3, we x j * (partialDerivReal j φ x : ℂ) = 0 := by
      rw [integral_finsetSum Finset.univ fun j _ ↦ hint_w j]
      have hterm (j : Fin 3) : ∫ x, we x j * (partialDerivReal j φ x : ℂ) =
          -∫ x in halfSpace3, Dw x (j, j) * (φ x : ℂ) := by
        have hind : (fun x ↦ we x j * (partialDerivReal j φ x : ℂ)) =
            halfSpace3.indicator (fun x ↦ w x j * (partialDerivReal j φ x : ℂ)) := by
          ext x; by_cases hx : x ∈ halfSpace3 <;> simp [we, hx]
        rw [hind, integral_indicator measurableSet_halfSpace3]
        exact zeroExtension_ibp_of_hasZeroDirichletTraceOn_halfSpace3 hr hw hDw htrace j j hφ
      simp_rw [hterm, Finset.sum_neg_distrib]
      have hiDw (j : Fin 3) : Integrable (fun x ↦ Dw x (j, j) * (φ x : ℂ)) μHs3hd :=
        integrableOn_mul_cc_hs_ht hr
          ((EuclideanSpace.proj (𝕜 := ℂ) ((j, j) : Fin 3 × Fin 3)).comp_memLp' hDw) hφ
      rw [← integral_finsetSum Finset.univ fun j _ ↦ hiDw j]
      have hae : (fun x ↦ ∑ j : Fin 3, Dw x (j, j) * (φ x : ℂ)) =ᵐ[μHs3hd] fun _ ↦ 0 := by
        filter_upwards [hdiv] with x hx
        have hx0 : ∑ j : Fin 3, Dw x (j, j) = 0 := by simpa [divOfGrad_def] using hx
        rw [← Finset.sum_mul, hx0, zero_mul]
      rw [integral_congr_ae hae, integral_zero, neg_zero]
    have hconj := congrArg (starRingEnd ℂ) hw_zero
    rw [map_zero, ← Complex.conjCLE_apply, ← Complex.conjCLE.integral_comp_comm] at hconj
    have heq : ∫ x, ∑ j : Fin 3, ve x j * (partialDerivReal j φ x : ℂ) =
        ∫ x, Complex.conjCLE (∑ j : Fin 3, we x j * (partialDerivReal j φ x : ℂ)) :=
      integral_congr_ae (Eventually.of_forall fun x ↦ by
        simp only [Complex.conjCLE_apply, map_sum, map_mul, Complex.conj_ofReal, ve,
          Complex.star_def])
    rw [heq, hconj]; simp
  -- Lift half-space inner product to whole-space sesquilinear pairing
  have hlift : ∫ x in halfSpace3, ∑ j : Fin 3, p x j * w x j =
      ∑ k : Fin 3, ∫ x : Euclid3, pe x k * star (ve x k) := by
    have hint_k (k : Fin 3) : Integrable (fun x : Euclid3 ↦ pe x k * star (ve x k)) volume := by
      have h1 := ((EuclideanSpace.proj (𝕜 := ℂ) k).comp_memLp' hpe_m)
      have h2 : MemLp (fun x ↦ star (ve x k)) (pQ3hd (q / (q - 1))) volume := by
        rw [← hr_eq]; exact ((EuclideanSpace.proj (𝕜 := ℂ) k).comp_memLp' hve_m).star
      exact (norm_integral_mul_le_lpNorm_mul hq h1 h2).1
    rw [← integral_finsetSum Finset.univ fun k _ ↦ hint_k k]
    have hind : (fun x ↦ ∑ k : Fin 3, pe x k * star (ve x k)) =
        halfSpace3.indicator (fun x ↦ ∑ k : Fin 3, p x k * w x k) := by
      ext x
      by_cases hx : x ∈ halfSpace3
      · simp only [indicator_of_mem hx, ve, star_star, we, pe,
          reflectVecEvenOdd_of_pos p ((mem_halfSpace3_iff x).mp hx)]
      · simp [indicator_of_notMem hx, ve, we]
    rw [hind, integral_indicator measurableSet_halfSpace3]
  rw [hlift]
  let hpq := ofReal_q_gt_one_hd hq
  let hpr := ofReal_q_gt_one_hd hr
  let pe_lp (m : Fin 3) : Lp ℂ (pQ3hd q) volume :=
    ((EuclideanSpace.proj (𝕜 := ℂ) m).comp_memLp' hpe_m).toLp (fun y ↦ pe y m)
  let ve_lp (k : Fin 3) : Lp ℂ (pQ3hd r) volume :=
    ((EuclideanSpace.proj (𝕜 := ℂ) k).comp_memLp' hve_m).toLp (fun y ↦ ve y k)
  have hstep1 (k : Fin 3) :
      ∫ x : Euclid3, pe x k * star (ve x k) =
        ∑ m : Fin 3, ∫ x : Euclid3,
          wholeSpaceRieszHess hpq ENNReal.ofReal_ne_top k m (pe_lp m) x * star (ve_lp k x) := by
    have hP_eq := rieszHess_sum_eq_self_of_curlFree hq hpe_m hpe_curl k
    have hi_m (m : Fin 3) : Integrable (fun x : Euclid3 ↦
        wholeSpaceRieszHess hpq ENNReal.ofReal_ne_top k m (pe_lp m) x * star (ve_lp k x))
        volume := by
      have h2 : MemLp (fun x ↦ star (ve_lp k x)) (pQ3hd (q / (q - 1))) volume := by
        rw [← hr_eq]; exact (Lp.memLp (ve_lp k)).star
      exact (norm_integral_mul_le_lpNorm_mul hq (Lp.memLp _) h2).1
    rw [← integral_finsetSum Finset.univ fun m _ ↦ hi_m m]
    refine integral_congr_ae ?_
    have hvk_ae : (ve_lp k : Euclid3 → ℂ) =ᵐ[volume] fun y ↦ ve y k :=
      MemLp.coeFn_toLp (f := fun y ↦ ve y k) ((EuclideanSpace.proj (𝕜 := ℂ) k).comp_memLp' hve_m)
    filter_upwards [hP_eq, hvk_ae] with x hP hvk
    rw [hvk, ← Finset.sum_mul, hP]
  simp_rw [hstep1]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun m _ ↦ ?_
  have hdual (k : Fin 3) :
      ∫ x : Euclid3,
          wholeSpaceRieszHess hpq ENNReal.ofReal_ne_top k m (pe_lp m) x * star (ve_lp k x) =
        ∫ x : Euclid3,
          pe_lp m x * star (wholeSpaceRieszHess hpr ENNReal.ofReal_ne_top m k (ve_lp k) x) := by
    rw [integral_wholeSpaceRieszHess_sesq hq hr hqr k m (pe_lp m) (ve_lp k),
      wholeSpaceRieszHess_symm hr k m]
  simp_rw [hdual]
  have hi_k (k : Fin 3) : Integrable (fun x : Euclid3 ↦
      pe_lp m x * star (wholeSpaceRieszHess hpr ENNReal.ofReal_ne_top m k (ve_lp k) x)) volume := by
    have h2 : MemLp (fun x ↦ star (wholeSpaceRieszHess hpr ENNReal.ofReal_ne_top m k (ve_lp k) x))
        (pQ3hd (q / (q - 1))) volume := by
      rw [← hr_eq]; exact (Lp.memLp _).star
    exact (norm_integral_mul_le_lpNorm_mul hq (Lp.memLp _) h2).1
  rw [← integral_finsetSum Finset.univ fun k _ ↦ hi_k k]
  have hV0 := rieszHess_sum_eq_zero_of_divFree hr hve_m hve_div m
  have hae : (fun x : Euclid3 ↦ ∑ k : Fin 3,
      pe_lp m x * star (wholeSpaceRieszHess hpr ENNReal.ofReal_ne_top m k (ve_lp k) x)) =ᵐ[volume]
      fun _ ↦ 0 := by
    filter_upwards [hV0] with x hx
    rw [← Finset.mul_sum, ← star_sum]
    have hx' : (∑ k : Fin 3, wholeSpaceRieszHess hpr ENNReal.ofReal_ne_top m k (ve_lp k) x) = 0 :=
      hx
    rw [hx']; simp
  rw [integral_congr_ae hae, integral_zero]

end HelmholtzOrthogonality

end

end TauCeti.PDE
