/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.CalculusOfVariations.WeakContinuity3D
public import Mathlib.Analysis.Convex.Function

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpOrder
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import TauCeti.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.LocallyConvex.Mazur
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.MeasureTheory.Function.Lp.Exponent
import TauCeti.MeasureTheory.Function.Lp.Restriction
import TauCeti.MeasureTheory.Function.Lp.UniformConvex
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Weak Continuity of 3D Minors, Positivity Preservation, and Bulk Polyconvex WLSC

This module establishes weak continuity of minors ($p > 3$) on bounded Lipschitz domains
$\Omega \subset E_3$ (gradient entries in $L^p$, cofactors in $L^{p/2}$, determinant in
$L^{p/3}$), preservation of $\det \nabla y \ge 0$ and $\det \nabla y > 0$ under determinant
blow-up, and bulk polyconvex weak sequential lower semicontinuity (open convex domains,
$\{\det > 0\}$, global convexity, blow-up barrier, and Bochner-integrable form).
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Module Set TauCeti TopologicalSpace
open scoped BoundedContinuousFunction ContDiff Distributions ENNReal Gradient InnerProductSpace
  Matrix NNReal Topology

namespace CalculusOfVariations

namespace W1pVec3

variable {Ω : Opens E3} {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))]

/-! ### Section 1: Weak Continuity of Minors ($p > 3$) -/

private lemma one_lt_div_two_of_three_lt {q : ℝ≥0} (hq : 3 < q) : (1 : ℝ≥0∞) < (q : ℝ≥0∞) / 2 :=
  (ENNReal.lt_div_iff_mul_lt (Or.inl (by norm_num)) (Or.inl ENNReal.ofNat_ne_top)).mpr
    (by simpa using (by exact_mod_cast lt_trans (by norm_num : (2 : ℝ≥0) < 3) hq : (2 : ℝ≥0∞) < q))

private lemma one_lt_div_three_of_three_lt {q : ℝ≥0} (hq : 3 < q) :
    (1 : ℝ≥0∞) < (q : ℝ≥0∞) / 3 :=
  (ENNReal.lt_div_iff_mul_lt (Or.inl (by norm_num)) (Or.inl ENNReal.ofNat_ne_top)).mpr
    (by simpa using (by exact_mod_cast hq : (3 : ℝ≥0∞) < q))

/-- **Weak continuity of deformation gradient entries**: if `y n ⇀ y₀` weakly in `W1pVec3 Ω p`,
then every matrix entry `(∇y_n)_{i j}` converges weakly in `L^p(Ω)` to `(∇y₀)_{i j}`. -/
theorem tendsto_toWeakSpace_deformationGradMat_apply {α : Type*} {l : Filter α}
    {y : α → W1pVec3 Ω p} {y₀ : W1pVec3 Ω p}
    (hweak : Tendsto (fun n ↦ toWeakSpace ℝ (W1pVec3 Ω p) (y n)) l
      (𝓝 (toWeakSpace ℝ (W1pVec3 Ω p) y₀)))
    (i j : Fin 3) :
    Tendsto (fun n ↦ toWeakSpace ℝ (Lp ℝ (p : ℝ≥0∞) (volume.restrict (Ω : Set E3)))
        ((memLp_deformationGradMat_apply (y n) i j).toLp _)) l
      (𝓝 (toWeakSpace ℝ (Lp ℝ (p : ℝ≥0∞) (volume.restrict (Ω : Set E3)))
        ((memLp_deformationGradMat_apply y₀ i j).toLp _))) := by
  let μ := volume.restrict (Ω : Set E3)
  let T : W1pVec3 Ω p →L[ℝ] Lp ℝ (p : ℝ≥0∞) μ :=
    ((innerSL ℝ (e3Basis j)).compLpL (p : ℝ≥0∞) μ).comp
      (W1p.gradientL.comp (ContinuousLinearMap.proj (R := ℝ) i))
  have hT' : ∀ z : W1pVec3 Ω p, T z = (memLp_deformationGradMat_apply z i j).toLp _ := fun z ↦ by
    apply Lp.ext
    filter_upwards [(innerSL ℝ (e3Basis j)).coeFn_compLpL (W1p.gradient (z i)),
      (memLp_deformationGradMat_apply z i j).coeFn_toLp] with x hx₁ hx₂
    dsimp only [T]
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, W1p.gradientL_apply, hx₁, hx₂,
      innerSL_apply_apply, real_inner_comm, deformationGradMat_apply]
  rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
  exact fun ℓ ↦ by
    simpa only [ContinuousLinearMap.comp_apply, hT'] using
      TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hweak (ℓ.comp T)

private lemma measure_rpow_one_sub_inv_ne_top (hb : IsBounded (Ω : Set E3))
    {q : ℝ≥0∞} (hq : 1 ≤ q) : volume (Ω : Set E3) ^ (1 - 1 / q.toReal) ≠ ⊤ := by
  have h1 : 0 ≤ 1 - 1 / q.toReal := by
    rcases eq_or_ne q ⊤ with rfl | hqtop
    · simp
    · have hq1 : 1 ≤ q.toReal := by simpa using ENNReal.toReal_mono hqtop hq
      linarith [(div_le_one (zero_lt_one.trans_le hq1)).mpr hq1]
  exact (ENNReal.rpow_lt_top_of_nonneg h1 hb.measure_lt_top.ne).ne

private lemma setIntegral_norm_lp_le (hb : IsBounded (Ω : Set E3)) {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (f : Lp ℝ q (volume.restrict (Ω : Set E3))) :
    ∫ x in (Ω : Set E3), ‖f x‖ ≤
      ((volume (Ω : Set E3)) ^ (1 - 1 / q.toReal)).toReal * ‖f‖ := by
  let μ := volume.restrict (Ω : Set E3)
  have hle : ∫⁻ x, ‖f x‖ₑ ∂μ ≤ volume (Ω : Set E3) ^ (1 - 1 / q.toReal) * ‖f‖ₑ := calc
    ∫⁻ x, ‖f x‖ₑ ∂μ ≤ eLpNorm f 1 μ := lintegral_eNorm_le_eLpNorm_one
    _ ≤ eLpNorm f q μ * μ Set.univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / q.toReal) :=
        eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos Fact.out zero_lt_one
    _ = volume (Ω : Set E3) ^ (1 - 1 / q.toReal) * ‖f‖ₑ := by
        rw [Measure.restrict_apply_univ, ENNReal.toReal_one, div_one, Lp.eNorm_def, mul_comm]
  rw [integral_norm_eq_lintegral_eNorm (Lp.aestronglyMeasurable f)]
  have htop : volume (Ω : Set E3) ^ (1 - 1 / q.toReal) * ‖f‖ₑ ≠ ⊤ :=
    ENNReal.mul_ne_top (measure_rpow_one_sub_inv_ne_top hb Fact.out) eNorm_ne_top
  exact (ENNReal.toReal_mono htop hle).trans_eq (by rw [ENNReal.toReal_mul, toReal_eNorm])

private def mulBoundedDual (hb : IsBounded (Ω : Set E3)) {q : ℝ≥0∞} [Fact (1 ≤ q)]
    {m : E3 → ℝ} (hm_meas : AEStronglyMeasurable m (volume.restrict (Ω : Set E3)))
    {C : ℝ} (hC0 : 0 ≤ C) (hm_bdd : ∀ x, |m x| ≤ C) :
    StrongDual ℝ (Lp ℝ q (volume.restrict (Ω : Set E3))) :=
  let μ := volume.restrict (Ω : Set E3)
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  have hint : ∀ f : Lp ℝ q μ, Integrable (fun x ↦ f x * m x) μ := fun f ↦ by
    simpa only [mul_comm (m _)] using
      ((Lp.memLp f).integrable Fact.out).bdd_mul hm_meas (Filter.Eventually.of_forall hm_bdd)
  LinearMap.mkContinuous
    { toFun := fun f ↦ ∫ x, f x * m x ∂μ
      map_add' := fun f g ↦ by
        rw [integral_congr_ae (by
          filter_upwards [Lp.coeFn_add f g] with x hx; rw [hx, Pi.add_apply, add_mul]),
          integral_add (hint f) (hint g)]
      map_smul' := fun c f ↦ by
        rw [integral_congr_ae (by
          filter_upwards [Lp.coeFn_smul c f] with x hx
          rw [hx, Pi.smul_apply, smul_eq_mul, mul_assoc]),
          integral_const_mul, RingHom.id_apply, smul_eq_mul] }
    (C * ((volume (Ω : Set E3)) ^ (1 - 1 / q.toReal)).toReal) fun f ↦ by
      have h2 : ∫ x, ‖f x * m x‖ ∂μ ≤ C * ∫ x, ‖f x‖ ∂μ := by
        rw [← integral_const_mul]
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
          (((Lp.memLp f).integrable Fact.out).norm.const_mul C)
          (Filter.Eventually.of_forall fun x ↦ by
            dsimp only; rw [norm_mul, Real.norm_eq_abs, mul_comm C]
            exact mul_le_mul_of_nonneg_left (hm_bdd x) (abs_nonneg _))
      have h4 := mul_le_mul_of_nonneg_left (setIntegral_norm_lp_le hb f) hC0
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      linarith [norm_integral_le_integral_norm (fun x ↦ f x * m x) (μ := μ)]

private lemma tendsto_toWeakSpace_of_bdd_of_setIntegral_contDiff
    (hb : IsBounded (Ω : Set E3)) {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq1 : 1 < q) (hq_top : q ≠ ⊤)
    {f : ℕ → Lp ℝ q (volume.restrict (Ω : Set E3))}
    {f₀ : Lp ℝ q (volume.restrict (Ω : Set E3))} (hf_bdd : IsBounded (range f))
    (hlim : ∀ φ : E3 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ (Ω : Set E3) →
      Tendsto (fun n ↦ ∫ x in (Ω : Set E3), f n x * φ x) atTop
        (𝓝 (∫ x in (Ω : Set E3), f₀ x * φ x))) :
    Tendsto (fun n ↦ toWeakSpace ℝ (Lp ℝ q (volume.restrict (Ω : Set E3))) (f n)) atTop
      (𝓝 (toWeakSpace ℝ (Lp ℝ q (volume.restrict (Ω : Set E3))) f₀)) := by
  let μ := volume.restrict (Ω : Set E3)
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
  by_contra hnot; push Not at hnot; obtain ⟨ℓ, hℓ⟩ := hnot
  rw [Metric.tendsto_atTop] at hℓ; push Not at hℓ; obtain ⟨ε, hε, hbad⟩ := hℓ
  choose g hg using fun n : ℕ ↦ hbad n
  let σ : ℕ → ℕ := Nat.rec (g 0) fun _ prev ↦ g (prev + 1)
  have hσ : StrictMono σ := strictMono_nat_of_lt_succ fun k ↦ Nat.lt_of_succ_le (hg _).1
  have hdist : ∀ k, ε ≤ dist (ℓ (f (σ k))) (ℓ f₀) := fun k ↦ by
    cases k with | zero => exact (hg 0).2 | succ k => exact (hg _).2
  have hcpt := TauCeti.isCompact_closure_toWeakSpace_of_isBounded (𝕜 := ℝ)
    (MeasureTheory.Lp.surjective_inclusionInDoubleDual (E := ℝ) (𝕜 := ℝ) hq1 hq_top)
    (hf_bdd.subset (range_comp_subset_range σ f))
  obtain ⟨w, ψ, hψ, hw⟩ :=
    TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure hcpt (fun k ↦ mem_range_self k)
  have hw_eq : w = f₀ := by
    have hvanish : ∀ φ : E3 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        tsupport φ ⊆ (Ω : Set E3) → ∫ x, φ x • (w x - f₀ x) = 0 := by
      intro φ hφ hsupp hφΩ
      obtain ⟨C, hC⟩ := hφ.continuous.bounded_above_of_compact_support hsupp
      let ℓφ := mulBoundedDual (Ω := Ω) (q := q) hb hφ.continuous.aestronglyMeasurable
        ((abs_nonneg _).trans (hC 0)) hC
      have heq : ∫ x in (Ω : Set E3), w x * φ x = ∫ x in (Ω : Set E3), f₀ x * φ x :=
        tendsto_nhds_unique (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hw ℓφ)
          ((hlim φ hφ hsupp hφΩ).comp (hσ.tendsto_atTop.comp hψ.tendsto_atTop))
      have hint : ∀ u : Lp ℝ q μ, Integrable (fun x ↦ u x * φ x) μ := fun u ↦ by
        simpa only [mul_comm (φ _)] using ((Lp.memLp u).integrable Fact.out).bdd_mul
          hφ.continuous.aestronglyMeasurable (Filter.Eventually.of_forall hC)
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        simp [image_eq_zero_of_notMem_tsupport fun h ↦ hx (hφΩ h)]]
      rw [show (fun x ↦ φ x • (w x - f₀ x)) = fun x ↦ w x * φ x - f₀ x * φ x from by
        ext x; simp only [smul_eq_mul]; ring, integral_sub (hint w) (hint f₀), heq, sub_self]
    have hae := Ω.isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (IntegrableOn.locallyIntegrableOn
        (((Lp.memLp w).integrable Fact.out).sub ((Lp.memLp f₀).integrable Fact.out))) hvanish
    apply Lp.ext
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet, ae_restrict_of_ae hae] with x hxΩ hx
    exact sub_eq_zero.mp (hx hxΩ)
  rw [hw_eq] at hw
  obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp
    (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hw ℓ)) ε hε
  exact (hK K le_rfl).not_ge (hdist (ψ K))

private lemma inner_equivFun_symm_e3Basis (v : Fin 3 → ℝ) (j : Fin 3) :
    ⟪e3Basis.toBasis.equivFun.symm v, e3Basis j⟫_ℝ = v j := by
  have heq : e3Basis.toBasis.equivFun.symm v = ∑ i : Fin 3, v i • e3Basis i := by
    simpa only [e3Basis.coe_toBasis] using e3Basis.toBasis.equivFun_symm_apply v
  rw [heq, sum_inner]
  simp_rw [real_inner_smul_left, orthonormal_iff_ite.mp e3Basis.orthonormal]
  simp

private def morreyCoordFun {L : ℝ≥0}
    (hΩ : (Ω : Set E3).IsLipschitzDomainWith L) (hb : IsBounded (Ω : Set E3)) (hp : 3 < p)
    (y : W1pVec3 Ω p) (j : Fin 3) (x : E3) : ℝ := by
  classical
  exact if hx : x ∈ (Ω : Set E3) then
    ⟪morreyContRep hΩ hb hp y ⟨x, subset_closure hx⟩, e3Basis j⟫_ℝ else 0

private lemma morreyCoordFun_of_mem {L : ℝ≥0}
    (hΩ : (Ω : Set E3).IsLipschitzDomainWith L) (hb : IsBounded (Ω : Set E3)) (hp : 3 < p)
    (y : W1pVec3 Ω p) (j : Fin 3) {x : E3} (hx : x ∈ (Ω : Set E3)) :
    morreyCoordFun hΩ hb hp y j x =
      ⟪morreyContRep hΩ hb hp y ⟨x, subset_closure hx⟩, e3Basis j⟫_ℝ := by
  classical rw [morreyCoordFun]; split_ifs; rfl

private lemma morreyCoordFun_bdd {L : ℝ≥0}
    (hΩ : (Ω : Set E3).IsLipschitzDomainWith L) (hb : IsBounded (Ω : Set E3)) (hp : 3 < p)
    (y : W1pVec3 Ω p) (j : Fin 3) :
    ∃ C, 0 ≤ C ∧ ∀ x, |morreyCoordFun hΩ hb hp y j x| ≤ C := by
  classical
  have : CompactSpace (closure (Ω : Set E3)) := isCompact_iff_compactSpace.mp hb.isCompact_closure
  obtain ⟨C, hC⟩ := isCompact_univ.bddAbove_image
    (continuous_morreyContRep hΩ hb hp y).norm.continuousOn
  refine ⟨max C 0, le_max_right C 0, fun x ↦ ?_⟩
  rw [morreyCoordFun]; split_ifs
  · exact ((abs_real_inner_le_norm _ _).trans_eq (by rw [e3Basis.norm_eq_one j, mul_one])).trans
      ((hC (mem_image_of_mem _ (mem_univ _))).trans (le_max_left C 0))
  · simpa only [abs_zero] using le_max_right C 0

private lemma morreyCoordFun_ae {L : ℝ≥0}
    (hΩ : (Ω : Set E3).IsLipschitzDomainWith L) (hb : IsBounded (Ω : Set E3)) (hp : 3 < p)
    (y : W1pVec3 Ω p) (j : Fin 3) :
    morreyCoordFun hΩ hb hp y j =ᵐ[volume.restrict (Ω : Set E3)] (W1p.value (y j) : E3 → ℝ) := by
  filter_upwards [value_ae_eq_morreyContRep hΩ hb hp y] with x ⟨hxΩ, hx⟩
  rw [morreyCoordFun_of_mem hΩ hb hp y j hxΩ, ← hx, inner_equivFun_symm_e3Basis]

private lemma tendsto_setIntegral_morrey_mul_weak {L : ℝ≥0}
    (hΩ : (Ω : Set E3).IsLipschitzDomainWith L) (hb : IsBounded (Ω : Set E3)) (hp : 3 < p)
    {q : ℝ≥0∞} [Fact (1 ≤ q)] {y : ℕ → W1pVec3 Ω p} {y₀ : W1pVec3 Ω p}
    (hweak : Tendsto (fun n ↦ toWeakSpace ℝ (W1pVec3 Ω p) (y n))
      atTop (𝓝 (toWeakSpace ℝ (W1pVec3 Ω p) y₀)))
    {g : ℕ → Lp ℝ q (volume.restrict (Ω : Set E3))}
    {g₀ : Lp ℝ q (volume.restrict (Ω : Set E3))}
    (hg_weak : Tendsto (fun n ↦ toWeakSpace ℝ (Lp ℝ q (volume.restrict (Ω : Set E3))) (g n))
      atTop (𝓝 (toWeakSpace ℝ (Lp ℝ q (volume.restrict (Ω : Set E3))) g₀)))
    (j : Fin 3) {ψ : E3 → ℝ} (hψ_meas : AEStronglyMeasurable ψ (volume.restrict (Ω : Set E3)))
    {Cψ : ℝ} (hψ_bdd : ∀ x, |ψ x| ≤ Cψ) :
    Tendsto (fun n ↦ ∫ x in (Ω : Set E3), W1p.value (y n j) x * g n x * ψ x) atTop
      (𝓝 (∫ x in (Ω : Set E3), W1p.value (y₀ j) x * g₀ x * ψ x)) := by
  let μ := volume.restrict (Ω : Set E3)
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  have hCψ0 : 0 ≤ Cψ := (abs_nonneg _).trans (hψ_bdd 0)
  have hm_meas : ∀ z : W1pVec3 Ω p,
      AEStronglyMeasurable (fun x ↦ morreyCoordFun hΩ hb hp z j x * ψ x) μ := fun z ↦
    ((Lp.aestronglyMeasurable (W1p.value (z j))).congr
      (morreyCoordFun_ae hΩ hb hp z j).symm).mul hψ_meas
  obtain ⟨M₀, hM₀, hm₀_bdd⟩ := morreyCoordFun_bdd hΩ hb hp y₀ j
  let ℓ := mulBoundedDual (Ω := Ω) (q := q) hb (hm_meas y₀) (mul_nonneg hM₀ hCψ0) fun x ↦ by
    rw [abs_mul]; exact mul_le_mul (hm₀_bdd x) (hψ_bdd x) (abs_nonneg _) hM₀
  obtain ⟨Bg, hBg⟩ := isBounded_iff_forall_norm_le.mp hg_weak.isBounded_range_of_toWeakSpace
  let Kg : ℝ := ((volume (Ω : Set E3)) ^ (1 - 1 / q.toReal)).toReal * max Bg 0 + 1
  have hKg0 : 0 < Kg := by positivity
  have hgn_int : ∀ n, ∫ x in (Ω : Set E3), ‖g n x‖ ≤ Kg := fun n ↦ by
    have h3 := mul_le_mul_of_nonneg_left
      ((hBg (g n) (mem_range_self n)).trans (le_max_left Bg 0))
      (ENNReal.toReal_nonneg : 0 ≤ ((volume (Ω : Set E3)) ^ (1 - 1 / q.toReal)).toReal)
    linarith [setIntegral_norm_lp_le hb (g n)]
  have hint_prod : ∀ (z : W1pVec3 Ω p) (u : Lp ℝ q μ),
      Integrable (fun x ↦ W1p.value (z j) x * u x * ψ x) μ := fun z u ↦ by
    obtain ⟨Mz, hMz, hmz_bdd⟩ := morreyCoordFun_bdd hΩ hb hp z j
    refine (((Lp.memLp u).integrable Fact.out).bdd_mul (hm_meas z) (Filter.Eventually.of_forall
      fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hmz_bdd x) (hψ_bdd x) (abs_nonneg _) hMz)).congr ?_
    filter_upwards [morreyCoordFun_ae hΩ hb hp z j] with x hx; rw [hx]; ring
  have hℓ_eq : ∀ u : Lp ℝ q μ, ℓ u = ∫ x in (Ω : Set E3), W1p.value (y₀ j) x * u x * ψ x :=
    fun u ↦ integral_congr_ae <| by
      filter_upwards [morreyCoordFun_ae hΩ hb hp y₀ j] with x hx; rw [hx]; ring
  rw [Metric.tendsto_atTop]; intro η hη
  let ε : ℝ := η / (2 * ((Cψ + 1) * Kg))
  have hε : 0 < ε := by positivity
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp <| Metric.tendstoUniformly_iff.mp
    (tendstoUniformly_morreyContRep_of_tendsto_toWeakSpace hΩ hb hp hweak) ε hε
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp
    (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hg_weak ℓ) (η / 2) (half_pos hη)
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  let diff : E3 → ℝ := fun x ↦ (W1p.value (y n j) x - W1p.value (y₀ j) x) * g n x * ψ x
  have hsub : diff = fun x ↦ W1p.value (y n j) x * g n x * ψ x -
      W1p.value (y₀ j) x * g n x * ψ x := by ext x; dsimp only [diff]; ring
  have hle_pt : ∀ᵐ x ∂μ, ‖diff x‖ ≤ (ε * Cψ) * ‖g n x‖ := by
    filter_upwards [morreyCoordFun_ae hΩ hb hp (y n) j, morreyCoordFun_ae hΩ hb hp y₀ j,
      ae_restrict_mem Ω.isOpen.measurableSet] with x hx₁ hx₂ hxΩ
    dsimp only [diff]
    rw [← hx₁, ← hx₂, morreyCoordFun_of_mem hΩ hb hp (y n) j hxΩ,
      morreyCoordFun_of_mem hΩ hb hp y₀ j hxΩ, ← inner_sub_left]
    have hd := (hN₁ n ((le_max_left N₁ N₂).trans hn) ⟨x, subset_closure hxΩ⟩).le
    rw [dist_comm, dist_eq_norm] at hd
    have hdist : |⟪morreyContRep hΩ hb hp (y n) ⟨x, subset_closure hxΩ⟩ -
        morreyContRep hΩ hb hp y₀ ⟨x, subset_closure hxΩ⟩, e3Basis j⟫_ℝ| ≤ ε :=
      ((abs_real_inner_le_norm _ _).trans_eq (by rw [e3Basis.norm_eq_one j, mul_one])).trans hd
    rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    calc _ ≤ ε * ‖g n x‖ * Cψ := mul_le_mul (mul_le_mul_of_nonneg_right hdist (norm_nonneg _))
          (hψ_bdd x) (abs_nonneg _) (by positivity)
      _ = (ε * Cψ) * ‖g n x‖ := by ring
  have hnorm1 : |∫ x in (Ω : Set E3), diff x| ≤ (ε * Cψ) * ∫ x in (Ω : Set E3), ‖g n x‖ := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans <| (integral_mono_ae ?_
      (((Lp.memLp (g n)).integrable Fact.out).norm.const_mul (ε * Cψ)) hle_pt).trans_eq
      (integral_const_mul _ _)
    rw [hsub]; exact ((hint_prod (y n) (g n)).sub (hint_prod y₀ (g n))).norm
  have hlt : (ε * Cψ) * Kg < η / 2 :=
    (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left (lt_add_one Cψ) hε) hKg0).trans_eq
      (by dsimp only [ε]; field_simp)
  have hterm1 : |∫ x in (Ω : Set E3), diff x| < η / 2 := by
    linarith [mul_le_mul_of_nonneg_left (hgn_int n) (mul_nonneg hε.le hCψ0)]
  have hterm2 : |ℓ (g n) - ℓ g₀| < η / 2 := by
    simpa only [Real.dist_eq] using hN₂ n ((le_max_right N₁ N₂).trans hn)
  rw [Real.dist_eq, show (∫ x in (Ω : Set E3), W1p.value (y n j) x * g n x * ψ x) -
      ∫ x in (Ω : Set E3), W1p.value (y₀ j) x * g₀ x * ψ x =
      (∫ x in (Ω : Set E3), diff x) + (ℓ (g n) - ℓ g₀) by
    rw [hℓ_eq (g n), hℓ_eq g₀, hsub, integral_sub (hint_prod (y n) (g n)) (hint_prod y₀ (g n))]
    ring]
  exact (abs_add_le _ _).trans_lt ((add_lt_add hterm1 hterm2).trans_eq (add_halves η))

private lemma isBounded_range_toLp_of_eLpNorm_le {q : ℝ≥0∞} [Fact (1 ≤ q)] {y : ℕ → W1pVec3 Ω p}
    {y₀ : W1pVec3 Ω p}
    (hweak : Tendsto (fun n ↦ toWeakSpace ℝ (W1pVec3 Ω p) (y n))
      atTop (𝓝 (toWeakSpace ℝ (W1pVec3 Ω p) y₀)))
    {f : ℕ → E3 → ℝ} (hf : ∀ n, MemLp (f n) q (volume.restrict (Ω : Set E3)))
    (c : ℝ≥0) (k : ℕ)
    (hle : ∀ n, eLpNorm (f n) q (volume.restrict (Ω : Set E3)) ≤
      (c : ℝ≥0∞) * (⨆ r : Fin 3, ‖W1p.gradient (y n r)‖ₑ) ^ k) :
    IsBounded (range fun n ↦ (hf n).toLp (f n)) := by
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hweak.isBounded_range_of_toWeakSpace
  refine isBounded_iff_forall_norm_le.mpr ⟨(c : ℝ) * (max M 0) ^ k, ?_⟩
  rintro _ ⟨n, rfl⟩
  have hsup : (⨆ r : Fin 3, ‖W1p.gradient (y n r)‖ₑ) ≤ ENNReal.ofReal (max M 0) :=
    iSup_le fun r ↦ by
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (((W1p.norm_gradient_le (y n r)).trans
        (norm_le_pi_norm (y n) r)).trans ((hM (y n) (mem_range_self n)).trans (le_max_left M 0)))
  have he : eLpNorm (f n) q (volume.restrict (Ω : Set E3)) ≤
      ENNReal.ofReal ((c : ℝ) * (max M 0) ^ k) := (hle n).trans <| by
    rw [ENNReal.ofReal_mul c.coe_nonneg, ENNReal.ofReal_pow (le_max_right M 0),
      ENNReal.ofReal_coe_nnreal]; gcongr
  rw [Lp.norm_def, congrArg ENNReal.toReal (eLpNorm_congr_ae (hf n).coeFn_toLp)]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top he).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

private lemma setIntegral_toLp_mul {μ : Measure E3} {q : ℝ≥0∞} {f : E3 → ℝ} (hf : MemLp f q μ)
    (φ : E3 → ℝ) : ∫ x, (hf.toLp f) x * φ x ∂μ = ∫ x, f x * φ x ∂μ :=
  integral_congr_ae (hf.coeFn_toLp.mono fun x hx ↦ by dsimp only; rw [hx])

private lemma tendsto_setIntegral_morrey_toLp_mul_grad {L : ℝ≥0}
    (hΩ : (Ω : Set E3).IsLipschitzDomainWith L) (hb : IsBounded (Ω : Set E3)) (hp : 3 < p)
    {q : ℝ≥0∞} [Fact (1 ≤ q)] {y : ℕ → W1pVec3 Ω p} {y₀ : W1pVec3 Ω p}
    (hweak : Tendsto (fun n ↦ toWeakSpace ℝ (W1pVec3 Ω p) (y n))
      atTop (𝓝 (toWeakSpace ℝ (W1pVec3 Ω p) y₀)))
    {f : ℕ → E3 → ℝ} {f₀ : E3 → ℝ}
    (hf_mem : ∀ n, MemLp (f n) q (volume.restrict (Ω : Set E3)))
    (hf₀_mem : MemLp f₀ q (volume.restrict (Ω : Set E3)))
    (hf_weak : Tendsto (fun n ↦ toWeakSpace ℝ (Lp ℝ q (volume.restrict (Ω : Set E3)))
        ((hf_mem n).toLp (f n)))
      atTop (𝓝 (toWeakSpace ℝ (Lp ℝ q (volume.restrict (Ω : Set E3))) (hf₀_mem.toLp f₀))))
    (j β : Fin 3) {φ : E3 → ℝ} (hφ : ContDiff ℝ ∞ φ) (hsupp : HasCompactSupport φ) :
    Tendsto (fun n ↦ ∫ x in (Ω : Set E3), W1p.value (y n j) x * f n x * ⟪∇ φ x, e3Basis β⟫_ℝ)
      atTop
      (𝓝 (∫ x in (Ω : Set E3), W1p.value (y₀ j) x * f₀ x * ⟪∇ φ x, e3Basis β⟫_ℝ)) := by
  have hc : Continuous fun x ↦ ⟪∇ φ x, e3Basis β⟫_ℝ := by
    simp_rw [inner_gradient_left]; exact (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  obtain ⟨C, hC⟩ := hc.bounded_above_of_compact_support <| by
    simpa only [inner_gradient_left] using hsupp.fderiv_apply ℝ (e3Basis β)
  have hlim :=
    tendsto_setIntegral_morrey_mul_weak hΩ hb hp hweak hf_weak j hc.aestronglyMeasurable hC
  have h0 : ∫ x in (Ω : Set E3),
      W1p.value (y₀ j) x * (hf₀_mem.toLp f₀) x * ⟪∇ φ x, e3Basis β⟫_ℝ =
      ∫ x in (Ω : Set E3), W1p.value (y₀ j) x * f₀ x * ⟪∇ φ x, e3Basis β⟫_ℝ :=
    integral_congr_ae (hf₀_mem.coeFn_toLp.mono fun x hx ↦ by dsimp only; rw [hx])
  rw [← h0]
  exact hlim.congr fun n ↦
    integral_congr_ae ((hf_mem n).coeFn_toLp.mono fun x hx ↦ by dsimp only; rw [hx])

/-- **Weak continuity of cofactor entries (`3 < p`)**: if `y n ⇀ y₀` weakly in `W1pVec3 Ω p` on
a bounded Lipschitz domain `Ω ⊆ E3` with `3 < p`, then every cofactor entry `(cof ∇y_n)_{i α}`
converges weakly in `L^{p/2}(Ω)` to `(cof ∇y₀)_{i α}`. -/
theorem tendsto_toWeakSpace_cofactor3_deformationGradMat_apply {L : ℝ≥0}
    (hΩ : (Ω : Set E3).IsLipschitzDomainWith L) (hb : IsBounded (Ω : Set E3)) (hp : 3 < p)
    [Fact (1 ≤ (p : ℝ≥0∞) / 2)]
    {y : ℕ → W1pVec3 Ω p} {y₀ : W1pVec3 Ω p}
    (hweak : Tendsto (fun n ↦ toWeakSpace ℝ (W1pVec3 Ω p) (y n))
      atTop (𝓝 (toWeakSpace ℝ (W1pVec3 Ω p) y₀)))
    (i α : Fin 3) :
    Tendsto (fun n ↦ toWeakSpace ℝ
        (Lp ℝ ((p : ℝ≥0∞) / 2) (volume.restrict (Ω : Set E3)))
        ((memLp_cofactor3_deformationGradMat_apply (y n) i α).toLp _))
      atTop (𝓝 (toWeakSpace ℝ
        (Lp ℝ ((p : ℝ≥0∞) / 2) (volume.restrict (Ω : Set E3)))
        ((memLp_cofactor3_deformationGradMat_apply y₀ i α).toLp _))) := by
  have hbdd := isBounded_range_toLp_of_eLpNorm_le hweak
    (fun n ↦ memLp_cofactor3_deformationGradMat_apply (y n) i α) 81 2 fun n ↦ by
    simpa using eLpNorm_cofactor3_deformationGradMat_apply_le hp (y n) i α
  refine tendsto_toWeakSpace_of_bdd_of_setIntegral_contDiff hb (one_lt_div_two_of_three_lt hp)
    (ENNReal.div_ne_top ENNReal.coe_ne_top (by norm_num)) hbdd fun φ hφ hsupp hφΩ ↦ ?_
  have heq : ∀ z : W1pVec3 Ω p, ∫ x in (Ω : Set E3),
      ((memLp_cofactor3_deformationGradMat_apply z i α).toLp _) x * φ x =
      -(1 / 2 : ℝ) * ∑ j : Fin 3, ∑ k : Fin 3, ∑ β : Fin 3, ∑ γ : Fin 3,
        (Matrix.leviCivita3 i j k : ℝ) * (Matrix.leviCivita3 α β γ : ℝ) *
          ∫ x in (Ω : Set E3),
            W1p.value (z j) x * deformationGradMat z x k γ * ⟪∇ φ x, e3Basis β⟫_ℝ := fun z ↦ by
    rw [setIntegral_toLp_mul (memLp_cofactor3_deformationGradMat_apply z i α) φ,
      cofactor3_divergence_identity hΩ hb hp z hφ hsupp hφΩ i α]
  simp_rw [heq]
  exact tendsto_const_nhds.mul (tendsto_finsetSum Finset.univ fun j _ ↦
    tendsto_finsetSum Finset.univ fun k _ ↦ tendsto_finsetSum Finset.univ fun β _ ↦
      tendsto_finsetSum Finset.univ fun γ _ ↦ tendsto_const_nhds.mul <|
        tendsto_setIntegral_morrey_toLp_mul_grad hΩ hb hp hweak
          (fun n ↦ memLp_deformationGradMat_apply (y n) k γ)
          (memLp_deformationGradMat_apply y₀ k γ)
          (tendsto_toWeakSpace_deformationGradMat_apply hweak k γ) j β hφ hsupp)

/-- **Weak continuity of the Jacobian determinant (`3 < p`)**: if `y n ⇀ y₀` weakly in
`W1pVec3 Ω p` on a bounded Lipschitz domain `Ω ⊆ E3` with `3 < p`, then `det ∇y_n` converges
weakly in `L^{p/3}(Ω)` to `det ∇y₀`. -/
theorem tendsto_toWeakSpace_det_deformationGradMat {L : ℝ≥0}
    (hΩ : (Ω : Set E3).IsLipschitzDomainWith L) (hb : IsBounded (Ω : Set E3)) (hp : 3 < p)
    [Fact (1 ≤ (p : ℝ≥0∞) / 3)]
    {y : ℕ → W1pVec3 Ω p} {y₀ : W1pVec3 Ω p}
    (hweak : Tendsto (fun n ↦ toWeakSpace ℝ (W1pVec3 Ω p) (y n))
      atTop (𝓝 (toWeakSpace ℝ (W1pVec3 Ω p) y₀))) :
    Tendsto (fun n ↦ toWeakSpace ℝ
        (Lp ℝ ((p : ℝ≥0∞) / 3) (volume.restrict (Ω : Set E3)))
        ((memLp_det_deformationGradMat (y n)).toLp _))
      atTop (𝓝 (toWeakSpace ℝ
        (Lp ℝ ((p : ℝ≥0∞) / 3) (volume.restrict (Ω : Set E3)))
        ((memLp_det_deformationGradMat y₀).toLp _))) := by
  have : Fact (1 ≤ (p : ℝ≥0∞) / 2) := ⟨(one_lt_div_two_of_three_lt hp).le⟩
  have hbdd := isBounded_range_toLp_of_eLpNorm_le hweak
    (fun n ↦ memLp_det_deformationGradMat (y n)) 243 3 fun n ↦ by
    simpa using eLpNorm_det_deformationGradMat_le hp (y n)
  refine tendsto_toWeakSpace_of_bdd_of_setIntegral_contDiff hb (one_lt_div_three_of_three_lt hp)
    (ENNReal.div_ne_top ENNReal.coe_ne_top (by norm_num)) hbdd fun φ hφ hsupp hφΩ ↦ ?_
  have heq : ∀ z : W1pVec3 Ω p, ∫ x in (Ω : Set E3),
      ((memLp_det_deformationGradMat z).toLp _) x * φ x =
      -∑ α : Fin 3, ∫ x in (Ω : Set E3),
        W1p.value (z 0) x * Matrix.cofactor3 (deformationGradMat z x) 0 α *
          ⟪∇ φ x, e3Basis α⟫_ℝ := fun z ↦ by
    rw [setIntegral_toLp_mul (memLp_det_deformationGradMat z) φ,
      det_divergence_identity hΩ hb hp z hφ hsupp hφΩ]
  simp_rw [heq]
  exact (tendsto_finsetSum Finset.univ fun α _ ↦
    tendsto_setIntegral_morrey_toLp_mul_grad hΩ hb hp hweak
      (fun n ↦ memLp_cofactor3_deformationGradMat_apply (y n) 0 α)
      (memLp_cofactor3_deformationGradMat_apply y₀ 0 α)
      (tendsto_toWeakSpace_cofactor3_deformationGradMat_apply hΩ hb hp hweak 0 α)
      0 α hφ hsupp).neg

/-! ### Section 2: Determinant Nonnegativity and Positivity Preservation -/

/-- **Weak preservation of determinant nonnegativity (`3 < p`)**: if `y n ⇀ y₀` weakly in
`W1pVec3 Ω p` on a bounded Lipschitz domain `Ω ⊆ E3` with `3 < p` and `0 ≤ det ∇y_n` a.e. on `Ω`
for every `n`, then `0 ≤ det ∇y₀` a.e. on `Ω`. -/
theorem ae_det_nonneg_of_tendsto_toWeakSpace {L : ℝ≥0}
    (hΩ : (Ω : Set E3).IsLipschitzDomainWith L) (hb : IsBounded (Ω : Set E3)) (hp : 3 < p)
    {y : ℕ → W1pVec3 Ω p} {y₀ : W1pVec3 Ω p}
    (hweak : Tendsto (fun n ↦ toWeakSpace ℝ (W1pVec3 Ω p) (y n))
      atTop (𝓝 (toWeakSpace ℝ (W1pVec3 Ω p) y₀)))
    (hnonneg : ∀ n, ∀ᵐ x ∂volume.restrict (Ω : Set E3), 0 ≤ (deformationGradMat (y n) x).det) :
    ∀ᵐ x ∂volume.restrict (Ω : Set E3), 0 ≤ (deformationGradMat y₀ x).det := by
  let μ := volume.restrict (Ω : Set E3)
  have : Fact (1 ≤ (p : ℝ≥0∞) / 3) := ⟨(one_lt_div_three_of_three_lt hp).le⟩
  have hd_mem : ∀ n, (memLp_det_deformationGradMat (y n)).toLp _ ∈
      Set.Ici (0 : Lp ℝ ((p : ℝ≥0∞) / 3) μ) := fun n ↦ by
    rw [Set.mem_Ici, ← Lp.coeFn_nonneg]
    filter_upwards [(memLp_det_deformationGradMat (y n)).coeFn_toLp, hnonneg n] with x h1 h2
    rwa [h1]
  have hconv_Ici : Convex ℝ (Set.Ici (0 : Lp ℝ ((p : ℝ≥0∞) / 3) μ)) := by
    intro u hu v hv a b ha hb _
    rw [Set.mem_Ici, ← Lp.coeFn_nonneg] at hu hv ⊢
    filter_upwards [Lp.coeFn_add (a • u) (b • v), Lp.coeFn_smul a u, Lp.coeFn_smul b v,
      hu, hv] with x hadd hsa hsb hu_x hv_x
    rw [hadd, Pi.add_apply, hsa, hsb, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha hu_x) (mul_nonneg hb hv_x)
  have hd₀_mem := hconv_Ici.mem_of_tendsto_weak isClosed_Ici hd_mem
    (tendsto_toWeakSpace_det_deformationGradMat hΩ hb hp hweak)
  rw [Set.mem_Ici, ← Lp.coeFn_nonneg] at hd₀_mem
  filter_upwards [hd₀_mem, (memLp_det_deformationGradMat y₀).coeFn_toLp] with x h1 h2
  rwa [← h2]

/-- **Preservation of strict positivity `det ∇y₀ > 0` a.e. under determinant blow-up (`3 < p`)**:
if `y n ⇀ y₀` weakly in `W1pVec3 Ω p` on a bounded Lipschitz domain `Ω ⊆ E3` (`3 < p`),
`0 < det ∇y_n` a.e., and a shifted extended-real bulk integrand `(Ψb (∇y_n) + C₀)⁺` with
`Ψb F → +∞` as `det F → 0⁺` has finite `liminf` over `Ω`, then `0 < det ∇y₀` a.e. on `Ω`. -/
theorem ae_det_pos_of_tendsto_toWeakSpace {L : ℝ≥0}
    (hΩ : (Ω : Set E3).IsLipschitzDomainWith L) (hb : IsBounded (Ω : Set E3)) (hp : 3 < p)
    {y : ℕ → W1pVec3 Ω p} {y₀ : W1pVec3 Ω p}
    (hweak : Tendsto (fun n ↦ toWeakSpace ℝ (W1pVec3 Ω p) (y n))
      atTop (𝓝 (toWeakSpace ℝ (W1pVec3 Ω p) y₀)))
    (hpos : ∀ n, ∀ᵐ x ∂volume.restrict (Ω : Set E3), 0 < (deformationGradMat (y n) x).det)
    (Ψb : Matrix (Fin 3) (Fin 3) ℝ → EReal) (C₀ : ℝ)
    (hblow : ∀ B : ℝ, ∃ δ > 0, ∀ F : Matrix (Fin 3) (Fin 3) ℝ,
      0 < F.det → F.det < δ → (B : EReal) ≤ Ψb F)
    (hliminf : liminf (fun n ↦ ∫⁻ x in (Ω : Set E3),
      (Ψb (deformationGradMat (y n) x) + (C₀ : EReal)).toENNReal) atTop < ⊤) :
    ∀ᵐ x ∂volume.restrict (Ω : Set E3), 0 < (deformationGradMat y₀ x).det := by
  let μ := volume.restrict (Ω : Set E3)
  have : Fact (1 ≤ (p : ℝ≥0∞) / 3) := ⟨(one_lt_div_three_of_three_lt hp).le⟩
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let d : ℕ → Lp ℝ ((p : ℝ≥0∞) / 3) μ := fun n ↦ (memLp_det_deformationGradMat (y n)).toLp _
  let d₀ : Lp ℝ ((p : ℝ≥0∞) / 3) μ := (memLp_det_deformationGradMat y₀).toLp _
  have hd₀_nonneg : 0 ≤ᵐ[μ] d₀ := by
    have hnn := ae_det_nonneg_of_tendsto_toWeakSpace hΩ hb hp hweak
      fun n ↦ (hpos n).mono fun _ hx ↦ hx.le
    filter_upwards [hnn, (memLp_det_deformationGradMat y₀).coeFn_toLp] with x h1 h2; rwa [h2]
  let S₀ : Set E3 := (Ω : Set E3) ∩ {x : E3 | d₀ x ≤ 0}
  have hS₀_meas : MeasurableSet S₀ :=
    Ω.isOpen.measurableSet.inter ((Lp.stronglyMeasurable d₀).measurable measurableSet_Iic)
  by_contra hnot
  have hμS₀_ne : μ S₀ ≠ 0 := fun hzero ↦ hnot <| by
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet,
      (ae_iff.mpr (by simpa using hzero) : ∀ᵐ x ∂μ, x ∉ S₀),
      (memLp_det_deformationGradMat y₀).coeFn_toLp] with x hxΩ hxS hxdet
    rw [← hxdet]; exact lt_of_not_ge fun hle ↦ hxS ⟨hxΩ, hle⟩
  let v₀ : ℝ := (μ S₀).toReal
  have hv₀ : 0 < v₀ := ENNReal.toReal_pos hμS₀_ne (measure_lt_top μ S₀).ne
  let I : ℕ → ℝ≥0∞ := fun n ↦
    ∫⁻ x in (Ω : Set E3), (Ψb (deformationGradMat (y n) x) + (C₀ : EReal)).toENNReal
  let M : ℝ := (liminf I atTop).toReal + 1
  have hM : 0 < M := by positivity
  have hL₀_lt : liminf I atTop < ENNReal.ofReal M :=
    (ENNReal.ofReal_toReal hliminf.ne).symm.trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff hM).mpr (lt_add_one _))
  obtain ⟨τ, hτ_tend, hτ_top⟩ := exists_seq_tendsto_liminf (f := atTop) (u := I)
  obtain ⟨K, hK⟩ := eventually_atTop.mp (hτ_tend (Iio_mem_nhds hL₀_lt))
  let σ : ℕ → ℕ := fun k ↦ τ (k + K)
  let B : ℝ := max (2 * M / v₀ - C₀ + 1) (-C₀ + 1)
  have hBC₀_pos : 0 < B + C₀ := by linarith [le_max_right (2 * M / v₀ - C₀ + 1) (-C₀ + 1)]
  have hM_div_lt : M / (B + C₀) < v₀ / 2 := by
    have hmul : 2 * M < (B + C₀) * v₀ :=
      (div_lt_iff₀ hv₀).mp (by linarith [le_max_left (2 * M / v₀ - C₀ + 1) (-C₀ + 1)])
    rw [div_lt_div_iff₀ hBC₀_pos two_pos]; linarith
  obtain ⟨δ, hδ, hδ_spec⟩ := hblow B
  have h_lower : ∀ k : ℕ, δ * (v₀ / 2) ≤ ∫ x in S₀, d (σ k) x ∂μ := fun k ↦ by
    let A : Set E3 := S₀ ∩ {x : E3 | d (σ k) x < δ}
    have hA_meas : MeasurableSet A :=
      hS₀_meas.inter ((Lp.stronglyMeasurable (d (σ k))).measurable measurableSet_Iio)
    have hA_sub_Ω : A ⊆ (Ω : Set E3) := inter_subset_left.trans inter_subset_left
    have hA_int : ENNReal.ofReal (B + C₀) * μ A ≤ ENNReal.ofReal M := by
      have hae_A : ∀ᵐ x ∂volume.restrict A, ENNReal.ofReal (B + C₀) ≤
          (Ψb (deformationGradMat (y (σ k)) x) + (C₀ : EReal)).toENNReal := by
        filter_upwards [ae_mono (Measure.restrict_mono hA_sub_Ω le_rfl) (hpos (σ k)),
          ae_mono (Measure.restrict_mono hA_sub_Ω le_rfl)
            (memLp_det_deformationGradMat (y (σ k))).coeFn_toLp,
          ae_restrict_mem hA_meas] with x hxpos hxdet hxA
        simpa only [← EReal.coe_add, EReal.real_coe_toENNReal] using EReal.toENNReal_le_toENNReal
          (add_le_add (hδ_spec _ hxpos (by rw [← hxdet]; exact hxA.2)) (le_rfl : (C₀ : EReal) ≤ C₀))
      calc ENNReal.ofReal (B + C₀) * μ A
          = ∫⁻ _ in A, ENNReal.ofReal (B + C₀) := by
            rw [← (by rw [Measure.restrict_apply hA_meas, inter_eq_left.mpr hA_sub_Ω] :
              volume A = μ A), setLIntegral_const]
        _ ≤ I (σ k) := (lintegral_mono_ae hae_A).trans (lintegral_mono_set hA_sub_Ω)
        _ ≤ ENNReal.ofReal M := (hK (k + K) (Nat.le_add_left K k)).le
    have hμA_le : (μ A).toReal ≤ M / (B + C₀) := (le_div_iff₀' hBC₀_pos).mpr <| by
      simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hBC₀_pos.le,
        ENNReal.toReal_ofReal hM.le] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hA_int
    let Bset : Set E3 := S₀ \ A
    have hB_meas : MeasurableSet Bset := hS₀_meas.diff hA_meas
    have hμB_gt : v₀ / 2 ≤ (μ Bset).toReal := by
      have hpart := measure_inter_add_sdiff (μ := μ) S₀ hA_meas
      rw [inter_eq_right.mpr inter_subset_left] at hpart
      have hreal_part : (μ A).toReal + (μ Bset).toReal = v₀ := by
        dsimp only [v₀]
        rw [← hpart, ENNReal.toReal_add (measure_lt_top μ A).ne (measure_lt_top μ Bset).ne]
      linarith
    have hint_S₀ : IntegrableOn (d (σ k)) S₀ μ :=
      ((Lp.memLp (d (σ k))).integrable Fact.out).integrableOn
    have hsplit : ∫ x in S₀, d (σ k) x ∂μ =
        (∫ x in A, d (σ k) x ∂μ) + ∫ x in Bset, d (σ k) x ∂μ := by
      rw [← union_sdiff_cancel (inter_subset_left : A ⊆ S₀)]
      exact setIntegral_union disjoint_sdiff_self_right hB_meas
        (hint_S₀.mono_set inter_subset_left) (hint_S₀.mono_set sdiff_subset)
    have hA_nonneg : 0 ≤ ∫ x in A, d (σ k) x ∂μ := setIntegral_nonneg_ae hA_meas <| by
      filter_upwards [hpos (σ k), (memLp_det_deformationGradMat (y (σ k))).coeFn_toLp]
        with x h1 h2 _; rw [h2]; exact h1.le
    have hmono := setIntegral_mono_on (integrableOn_const (measure_lt_top μ Bset).ne)
      (hint_S₀.mono_set sdiff_subset) hB_meas fun x hx ↦ not_lt.mp fun hlt ↦ hx.2 ⟨hx.1, hlt⟩
    rw [setIntegral_const, smul_eq_mul, Measure.real_def, mul_comm] at hmono
    linarith [mul_le_mul_of_nonneg_left hμB_gt hδ.le]
  have hd_sub_weak : Tendsto (fun k ↦ toWeakSpace ℝ (Lp ℝ ((p : ℝ≥0∞) / 3) μ) (d (σ k)))
      atTop (𝓝 (toWeakSpace ℝ (Lp ℝ ((p : ℝ≥0∞) / 3) μ) d₀)) :=
    (tendsto_toWeakSpace_det_deformationGradMat hΩ hb hp hweak).comp
      (hτ_top.comp (tendsto_add_atTop_nat K))
  have hℓ_lim : Tendsto (fun k ↦ ∫ x in S₀, d (σ k) x ∂μ) atTop (𝓝 (∫ x in S₀, d₀ x ∂μ)) := by
    simpa only [Set.setIntegralLp_apply] using
      TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hd_sub_weak
        (Set.setIntegralLp (𝕜 := ℝ) S₀ (measure_lt_top μ S₀))
  have hd₀_zero : ∫ x in S₀, d₀ x ∂μ = 0 := setIntegral_eq_zero_of_ae_eq_zero <| by
    filter_upwards [hd₀_nonneg] with x h1 h2; exact le_antisymm h2.2 h1
  rw [hd₀_zero] at hℓ_lim
  linarith [ge_of_tendsto' hℓ_lim h_lower, mul_pos hδ (half_pos hv₀)]

/-! ### Section 3: Polyconvex Bulk Weak Sequential Lower Semicontinuity -/

/-- The $19$-component tuple `(∇y(x), cof ∇y(x), det ∇y(x))` of weak minors of
`y : W1pVec3 Ω p` at `x : E3`. -/
def minorTuple (y : W1pVec3 Ω p) (x : E3) :
    Matrix (Fin 3) (Fin 3) ℝ × Matrix (Fin 3) (Fin 3) ℝ × ℝ :=
  (deformationGradMat y x, Matrix.cofactor3 (deformationGradMat y x), (deformationGradMat y x).det)

/-- Definitional formula for `W1pVec3.minorTuple`. -/
theorem minorTuple_def (y : W1pVec3 Ω p) (x : E3) :
    minorTuple y x = (deformationGradMat y x, Matrix.cofactor3 (deformationGradMat y x),
      (deformationGradMat y x).det) := by rfl

/-- The first projection of `W1pVec3.minorTuple y x` is `deformationGradMat y x`. -/
@[simp, grind =]
theorem minorTuple_fst (y : W1pVec3 Ω p) (x : E3) :
    (minorTuple y x).1 = deformationGradMat y x := by rfl

/-- The cofactor projection of `W1pVec3.minorTuple y x` is `Matrix.cofactor3 (∇y x)`. -/
@[simp, grind =]
theorem minorTuple_snd_fst (y : W1pVec3 Ω p) (x : E3) :
    (minorTuple y x).2.1 = Matrix.cofactor3 (deformationGradMat y x) := by rfl

/-- The determinant projection of `W1pVec3.minorTuple y x` is `(∇y x).det`. -/
@[simp, grind =]
theorem minorTuple_snd_snd (y : W1pVec3 Ω p) (x : E3) :
    (minorTuple y x).2.2 = (deformationGradMat y x).det := by rfl

private abbrev MinorSpace : Type := Matrix (Fin 3) (Fin 3) ℝ × Matrix (Fin 3) (Fin 3) ℝ × ℝ

private abbrev MinorIdx : Type := (Fin 3 × Fin 3) ⊕ (Fin 3 × Fin 3) ⊕ Unit

private abbrev MinorEuc : Type := EuclideanSpace ℝ MinorIdx

private def minorToEuc (m : MinorSpace) : MinorEuc :=
  WithLp.toLp 2 fun
    | Sum.inl (i, j) => m.1 i j
    | Sum.inr (Sum.inl (i, j)) => m.2.1 i j
    | Sum.inr (Sum.inr ()) => m.2.2

private def minorOfEuc : MinorEuc →ₗ[ℝ] MinorSpace where
  toFun v := (Matrix.of fun i j ↦ v (Sum.inl (i, j)),
    Matrix.of fun i j ↦ v (Sum.inr (Sum.inl (i, j))), v (Sum.inr (Sum.inr ())))
  map_add' _ _ := Prod.ext (Matrix.ext fun _ _ ↦ rfl) (Prod.ext (Matrix.ext fun _ _ ↦ rfl) rfl)
  map_smul' _ _ := Prod.ext (Matrix.ext fun _ _ ↦ rfl) (Prod.ext (Matrix.ext fun _ _ ↦ rfl) rfl)

private lemma minorOfEuc_minorToEuc (m : MinorSpace) : minorOfEuc (minorToEuc m) = m :=
  Prod.ext (Matrix.ext fun _ _ ↦ rfl) (Prod.ext (Matrix.ext fun _ _ ↦ rfl) rfl)

private lemma continuous_minorOfEuc : Continuous minorOfEuc :=
  ((continuous_pi fun i ↦ continuous_pi fun j ↦
      PiLp.continuous_apply 2 (fun _ : MinorIdx ↦ ℝ) (Sum.inl (i, j))).prodMk
    ((continuous_pi fun i ↦ continuous_pi fun j ↦
        PiLp.continuous_apply 2 (fun _ : MinorIdx ↦ ℝ) (Sum.inr (Sum.inl (i, j)))).prodMk
      (PiLp.continuous_apply 2 (fun _ : MinorIdx ↦ ℝ) (Sum.inr (Sum.inr ())))))

private lemma minorEuc_decomp (v : MinorEuc) :
    v = ∑ k : MinorIdx, v k • EuclideanSpace.single k (1 : ℝ) := by
  classical ext j; rcases j with ⟨i, r⟩ | ⟨⟨i, r⟩ | ⟨⟩⟩ <;> simp [Pi.single_apply]

private def minorCoordLp {hp : 3 < p} (hb : IsBounded (Ω : Set E3))
    (z : W1pVec3 Ω p) (k : MinorIdx) : Lp ℝ 1 (volume.restrict (Ω : Set E3)) :=
  let μ := volume.restrict (Ω : Set E3)
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : Fact (1 ≤ (p : ℝ≥0∞) / 2) := ⟨(one_lt_div_two_of_three_lt hp).le⟩
  let : Fact (1 ≤ (p : ℝ≥0∞) / 3) := ⟨(one_lt_div_three_of_three_lt hp).le⟩
  match k with
  | Sum.inl (i, j) =>
      Lp.ofExponentLEL (ν := μ) ℝ ℝ (Fact.out : 1 ≤ (p : ℝ≥0∞))
        ((memLp_deformationGradMat_apply z i j).toLp _)
  | Sum.inr (Sum.inl (i, j)) =>
      Lp.ofExponentLEL (ν := μ) ℝ ℝ (one_lt_div_two_of_three_lt hp).le
        ((memLp_cofactor3_deformationGradMat_apply z i j).toLp _)
  | Sum.inr (Sum.inr ()) =>
      Lp.ofExponentLEL (ν := μ) ℝ ℝ (one_lt_div_three_of_three_lt hp).le
        ((memLp_det_deformationGradMat z).toLp _)

private lemma minorCoordLp_ae {hp : 3 < p} (hb : IsBounded (Ω : Set E3))
    (z : W1pVec3 Ω p) (k : MinorIdx) :
    minorCoordLp (hp := hp) hb z k =ᵐ[volume.restrict (Ω : Set E3)]
      fun x ↦ minorToEuc (minorTuple z x) k := by
  let μ := volume.restrict (Ω : Set E3)
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  have : Fact (1 ≤ (p : ℝ≥0∞) / 2) := ⟨(one_lt_div_two_of_three_lt hp).le⟩
  have : Fact (1 ≤ (p : ℝ≥0∞) / 3) := ⟨(one_lt_div_three_of_three_lt hp).le⟩
  rcases k with ⟨i, j⟩ | ⟨⟨i, j⟩ | ⟨⟩⟩
  · filter_upwards [(memLp_deformationGradMat_apply z i j).coeFn_toLp] with x h2
    rw [minorCoordLp, Lp.coeFn_ofExponentLEL, h2]; rfl
  · filter_upwards [(memLp_cofactor3_deformationGradMat_apply z i j).coeFn_toLp] with x h2
    rw [minorCoordLp, Lp.coeFn_ofExponentLEL, h2]; rfl
  · filter_upwards [(memLp_det_deformationGradMat z).coeFn_toLp] with x h2
    change minorCoordLp (hp := hp) hb z (Sum.inr (Sum.inr ())) x = _
    rw [minorCoordLp, Lp.coeFn_ofExponentLEL, h2]; rfl

private def toMinorLp {hp : 3 < p} (hb : IsBounded (Ω : Set E3))
    (z : W1pVec3 Ω p) : Lp MinorEuc 1 (volume.restrict (Ω : Set E3)) :=
  ∑ k : MinorIdx,
    (ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single k (1 : ℝ))).compLpL 1
      (volume.restrict (Ω : Set E3)) (minorCoordLp (hp := hp) hb z k)

private lemma toMinorLp_ae {hp : 3 < p} (hb : IsBounded (Ω : Set E3)) (z : W1pVec3 Ω p) :
    toMinorLp (hp := hp) hb z =ᵐ[volume.restrict (Ω : Set E3)]
      fun x ↦ minorToEuc (minorTuple z x) := by
  let μ := volume.restrict (Ω : Set E3)
  let lift (k : MinorIdx) : Lp ℝ 1 μ →L[ℝ] Lp MinorEuc 1 μ :=
    (ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single k (1 : ℝ))).compLpL 1 μ
  have hae_k : ∀ k : MinorIdx, lift k (minorCoordLp (hp := hp) hb z k) =ᵐ[μ]
      fun x ↦ minorToEuc (minorTuple z x) k • EuclideanSpace.single k (1 : ℝ) := fun k ↦ by
    filter_upwards [(ContinuousLinearMap.toSpanSingleton ℝ
        (EuclideanSpace.single k (1 : ℝ))).coeFn_compLpL (minorCoordLp (hp := hp) hb z k),
      minorCoordLp_ae (hp := hp) hb z k] with x h1 h2
    change lift k (minorCoordLp (hp := hp) hb z k) x = _ at h1
    rw [h1, ContinuousLinearMap.toSpanSingleton_apply, h2]
  filter_upwards [Lp.coeFn_fun_finsetSum (Finset.univ : Finset MinorIdx)
      fun k ↦ lift k (minorCoordLp (hp := hp) hb z k), ae_all_iff.mpr hae_k] with x hx₁ hx₂
  change (∑ k : MinorIdx, lift k (minorCoordLp (hp := hp) hb z k)) x = _
  rw [hx₁, Finset.sum_congr rfl fun k _ ↦ hx₂ k, ← minorEuc_decomp]

private lemma tendsto_toWeakSpace_clm {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (T : X →L[ℝ] Y) {α : Type*} {l : Filter α} {u : α → X} {x : X}
    (hu : Tendsto (fun n ↦ toWeakSpace ℝ X (u n)) l (𝓝 (toWeakSpace ℝ X x))) :
    Tendsto (fun n ↦ toWeakSpace ℝ Y (T (u n))) l (𝓝 (toWeakSpace ℝ Y (T x))) := by
  rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto] at hu ⊢; exact fun ℓ ↦ hu (ℓ.comp T)

private lemma tendsto_toWeakSpace_toMinorLp {L : ℝ≥0}
    (hΩ : (Ω : Set E3).IsLipschitzDomainWith L) (hb : IsBounded (Ω : Set E3)) (hp : 3 < p)
    {y : ℕ → W1pVec3 Ω p} {y₀ : W1pVec3 Ω p}
    (hweak : Tendsto (fun n ↦ toWeakSpace ℝ (W1pVec3 Ω p) (y n))
      atTop (𝓝 (toWeakSpace ℝ (W1pVec3 Ω p) y₀))) :
    Tendsto (fun n ↦ toWeakSpace ℝ (Lp MinorEuc 1 (volume.restrict (Ω : Set E3)))
        (toMinorLp (hp := hp) hb (y n)))
      atTop (𝓝 (toWeakSpace ℝ (Lp MinorEuc 1 (volume.restrict (Ω : Set E3)))
        (toMinorLp (hp := hp) hb y₀))) := by
  let μ := volume.restrict (Ω : Set E3)
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  have : Fact (1 ≤ (p : ℝ≥0∞) / 2) := ⟨(one_lt_div_two_of_three_lt hp).le⟩
  have : Fact (1 ≤ (p : ℝ≥0∞) / 3) := ⟨(one_lt_div_three_of_three_lt hp).le⟩
  have hk_weak : ∀ k : MinorIdx,
      Tendsto (fun n ↦ toWeakSpace ℝ (Lp ℝ 1 μ) (minorCoordLp (hp := hp) hb (y n) k))
        atTop (𝓝 (toWeakSpace ℝ (Lp ℝ 1 μ) (minorCoordLp (hp := hp) hb y₀ k))) := fun k ↦ by
    rcases k with ⟨i, j⟩ | ⟨⟨i, j⟩ | ⟨⟩⟩
    · exact tendsto_toWeakSpace_clm (Lp.ofExponentLEL (ν := μ) ℝ ℝ (Fact.out : 1 ≤ (p : ℝ≥0∞)))
        (tendsto_toWeakSpace_deformationGradMat_apply hweak i j)
    · exact tendsto_toWeakSpace_clm
        (Lp.ofExponentLEL (ν := μ) ℝ ℝ (one_lt_div_two_of_three_lt hp).le)
        (tendsto_toWeakSpace_cofactor3_deformationGradMat_apply hΩ hb hp hweak i j)
    · exact tendsto_toWeakSpace_clm
        (Lp.ofExponentLEL (ν := μ) ℝ ℝ (one_lt_div_three_of_three_lt hp).le)
        (tendsto_toWeakSpace_det_deformationGradMat hΩ hb hp hweak)
  rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]; intro ℓ
  simpa only [toMinorLp, map_sum] using tendsto_finsetSum Finset.univ fun k _ ↦
    TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp (tendsto_toWeakSpace_clm
      ((ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single k (1 : ℝ))).compLpL 1 μ)
      (hk_weak k)) ℓ

private lemma aemeasurable_ofReal_comp_minorOfEuc {S : Set MinorSpace} (hS : IsOpen S)
    {h : MinorSpace → ℝ} (hconv : ConvexOn ℝ S h) {C₀ : ℝ}
    {μ : Measure E3} {u : Lp MinorEuc 1 μ} (hu_mem : ∀ᵐ x ∂μ, minorOfEuc (u x) ∈ S) :
    AEMeasurable (fun x ↦ ENNReal.ofReal (h (minorOfEuc (u x)) + C₀)) μ := by
  classical
  let S_euc : Set MinorEuc := minorOfEuc ⁻¹' S
  have hS_euc : IsOpen S_euc := hS.preimage continuous_minorOfEuc
  let f_ext : MinorEuc → ℝ := S_euc.piecewise (fun v ↦ (h ∘ minorOfEuc) v + C₀) (fun _ ↦ 0)
  have hf_meas : Measurable f_ext := (((hconv.comp_linearMap minorOfEuc).continuousOn hS_euc).add
    continuousOn_const).measurable_piecewise continuousOn_const hS_euc.measurableSet
  have hae : (fun x ↦ ENNReal.ofReal (h (minorOfEuc (u x)) + C₀)) =ᵐ[μ]
      fun x ↦ ENNReal.ofReal (f_ext (u x)) := hu_mem.mono fun x hx ↦ by
    dsimp only [f_ext]; rw [Set.piecewise_eq_of_mem _ _ _ (show u x ∈ S_euc from hx)]; rfl
  exact ((ENNReal.measurable_ofReal.comp hf_meas).comp_aemeasurable
    (Lp.aestronglyMeasurable u).aemeasurable).congr hae.symm

private lemma aemeasurable_ofReal_minorTuple {hp : 3 < p} (hb : IsBounded (Ω : Set E3))
    {S : Set MinorSpace} (hS : IsOpen S) {h : MinorSpace → ℝ} (hconv : ConvexOn ℝ S h)
    {C₀ : ℝ} {z : W1pVec3 Ω p} (hz_mem : ∀ᵐ x ∂volume.restrict (Ω : Set E3), minorTuple z x ∈ S) :
    AEMeasurable (fun x ↦ ENNReal.ofReal (h (minorTuple z x) + C₀))
      (volume.restrict (Ω : Set E3)) := by
  have hu_mem : ∀ᵐ x ∂volume.restrict (Ω : Set E3),
      minorOfEuc (toMinorLp (hp := hp) hb z x) ∈ S := by
    filter_upwards [hz_mem, toMinorLp_ae (hp := hp) hb z] with x h1 h2
    rwa [h2, minorOfEuc_minorToEuc]
  exact (aemeasurable_ofReal_comp_minorOfEuc hS hconv hu_mem).congr <|
    (toMinorLp_ae (hp := hp) hb z).mono fun _ hx ↦ by dsimp only; rw [hx, minorOfEuc_minorToEuc]

/-- **Bulk polyconvex WLSC on open convex sets (`3 < p`)**: if `y n ⇀ y₀` in `W1pVec3 Ω p`
(`hb : IsBounded Ω`, `hΩ` Lipschitz, `3 < p`), `h` is convex and bounded below by `-C₀` on an
open set `S`, and `minorTuple` of `y n` and `y₀` lie in `S` a.e., then
`∫⁻_Ω (h(∇y₀, cof ∇y₀, det ∇y₀) + C₀)⁺ ≤ liminf ∫⁻_Ω (h(∇y_n, cof ∇y_n, det ∇y_n) + C₀)⁺`. -/
theorem lintegral_polyconvex_le_liminf_of_open_convex {L : ℝ≥0}
    (hΩ : (Ω : Set E3).IsLipschitzDomainWith L) (hb : IsBounded (Ω : Set E3)) (hp : 3 < p)
    {y : ℕ → W1pVec3 Ω p} {y₀ : W1pVec3 Ω p}
    (hweak : Tendsto (fun n ↦ toWeakSpace ℝ (W1pVec3 Ω p) (y n))
      atTop (𝓝 (toWeakSpace ℝ (W1pVec3 Ω p) y₀)))
    {S : Set (Matrix (Fin 3) (Fin 3) ℝ × Matrix (Fin 3) (Fin 3) ℝ × ℝ)} (hS_open : IsOpen S)
    {h : (Matrix (Fin 3) (Fin 3) ℝ × Matrix (Fin 3) (Fin 3) ℝ × ℝ) → ℝ}
    (hconv : ConvexOn ℝ S h)
    (hmem_n : ∀ n, ∀ᵐ x ∂volume.restrict (Ω : Set E3), minorTuple (y n) x ∈ S)
    (hmem_0 : ∀ᵐ x ∂volume.restrict (Ω : Set E3), minorTuple y₀ x ∈ S)
    {C₀ : ℝ} (hbdd : ∀ m ∈ S, -C₀ ≤ h m) :
    ∫⁻ x in (Ω : Set E3), ENNReal.ofReal (h (minorTuple y₀ x) + C₀) ≤
      liminf (fun n ↦ ∫⁻ x in (Ω : Set E3), ENNReal.ofReal (h (minorTuple (y n) x) + C₀))
        atTop := by
  classical
  let μ := volume.restrict (Ω : Set E3)
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let I : ℕ → ℝ≥0∞ := fun n ↦ ∫⁻ x in (Ω : Set E3), ENNReal.ofReal (h (minorTuple (y n) x) + C₀)
  change ∫⁻ x in (Ω : Set E3), ENNReal.ofReal (h (minorTuple y₀ x) + C₀) ≤ liminf I atTop
  rcases eq_or_ne (liminf I atTop) ⊤ with htop | _
  · rw [htop]; exact le_top
  obtain ⟨σ, hσ_lim, hσ_top⟩ := exists_seq_tendsto_liminf (f := atTop) (u := I)
  obtain ⟨s, w, hw_nonneg, hw_sum, hZ_tendsto⟩ := TauCeti.exists_tendsto_sum_smul_of_tendsto_weak
    ((tendsto_toWeakSpace_toMinorLp hΩ hb hp hweak).comp hσ_top)
  let Z : ℕ → Lp MinorEuc 1 μ :=
    fun k ↦ ∑ i ∈ s k, w k i • toMinorLp (hp := hp) hb (y (σ (k + i)))
  obtain ⟨τ, hτ_mono, hτ_ae⟩ := (tendstoInMeasure_of_tendsto_Lp hZ_tendsto).exists_seq_tendsto_ae
  let S_euc : Set MinorEuc := minorOfEuc ⁻¹' S
  let h_euc : MinorEuc → ℝ := h ∘ minorOfEuc
  have hS_euc : IsOpen S_euc := hS_open.preimage continuous_minorOfEuc
  have hconv_euc : ConvexOn ℝ S_euc h_euc := hconv.comp_linearMap minorOfEuc
  have hZ_sum_ae : ∀ k : ℕ, Z k =ᵐ[μ]
      fun x ↦ ∑ i ∈ s k, w k i • minorToEuc (minorTuple (y (σ (k + i))) x) := fun k ↦ by
    have h2 : ∀ i : ℕ, w k i • toMinorLp (hp := hp) hb (y (σ (k + i))) =ᵐ[μ]
        fun x ↦ w k i • minorToEuc (minorTuple (y (σ (k + i))) x) := fun i ↦ by
      filter_upwards [Lp.coeFn_smul (w k i) (toMinorLp (hp := hp) hb (y (σ (k + i)))),
        toMinorLp_ae (hp := hp) hb (y (σ (k + i)))] with x hs hm
      rw [hs, Pi.smul_apply, hm]
    filter_upwards [Lp.coeFn_fun_finsetSum (s k)
        (fun i ↦ w k i • toMinorLp (hp := hp) hb (y (σ (k + i)))),
      ae_all_iff.mpr h2] with x hx₁ hx₂
    rw [hx₁, Finset.sum_congr rfl fun i _ ↦ hx₂ i]
  have hall : ∀ᵐ x ∂μ, (∀ n, minorTuple (y n) x ∈ S) ∧
      (∀ k, Z k x = ∑ i ∈ s k, w k i • minorToEuc (minorTuple (y (σ (k + i))) x)) ∧
      minorTuple y₀ x ∈ S ∧ toMinorLp (hp := hp) hb y₀ x = minorToEuc (minorTuple y₀ x) ∧
      Tendsto (fun k ↦ Z (τ k) x) atTop (𝓝 (toMinorLp (hp := hp) hb y₀ x)) :=
    (ae_all_iff.mpr hmem_n).and <| (ae_all_iff.mpr hZ_sum_ae).and <|
      hmem_0.and <| (toMinorLp_ae (hp := hp) hb y₀).and hτ_ae
  let f : ℕ → E3 → ℝ≥0∞ := fun k x ↦ ENNReal.ofReal (h_euc (Z (τ k) x) + C₀)
  have hf_meas : ∀ k : ℕ, AEMeasurable (f k) μ := fun k ↦
    aemeasurable_ofReal_comp_minorOfEuc hS_open hconv <| hall.mono fun x hx ↦ by
      change Z (τ k) x ∈ S_euc; rw [hx.2.1 (τ k)]
      refine hconv_euc.1.sum_mem (hw_nonneg (τ k)) (hw_sum (τ k)) fun i _ ↦ ?_
      change minorOfEuc (minorToEuc (minorTuple (y (σ (τ k + i))) x)) ∈ S
      rw [minorOfEuc_minorToEuc]; exact hx.1 (σ (τ k + i))
  have hlim_pt : ∀ᵐ x ∂μ,
      liminf (fun k ↦ f k x) atTop = ENNReal.ofReal (h (minorTuple y₀ x) + C₀) := by
    filter_upwards [hall] with x hx
    have hx₀ : toMinorLp (hp := hp) hb y₀ x ∈ S_euc := by
      change minorOfEuc (toMinorLp (hp := hp) hb y₀ x) ∈ S
      rw [hx.2.2.2.1, minorOfEuc_minorToEuc]; exact hx.2.2.1
    have h1 := (((hconv_euc.continuousOn hS_euc).continuousAt
      (hS_euc.mem_nhds hx₀)).tendsto.comp hx.2.2.2.2).add (tendsto_const_nhds (x := C₀))
    have heq : h_euc (toMinorLp (hp := hp) hb y₀ x) = h (minorTuple y₀ x) := by
      simp only [h_euc, Function.comp_apply, hx.2.2.2.1, minorOfEuc_minorToEuc]
    have ht : Tendsto (fun k ↦ f k x) atTop (𝓝 (ENNReal.ofReal (h (minorTuple y₀ x) + C₀))) := by
      simpa only [Function.comp_def, heq] using
        (ENNReal.continuous_ofReal.tendsto (h_euc (toMinorLp (hp := hp) hb y₀ x) + C₀)).comp h1
    exact ht.liminf_eq
  have hfatou : ∫⁻ x in (Ω : Set E3), ENNReal.ofReal (h (minorTuple y₀ x) + C₀) ≤
      liminf (fun k ↦ ∫⁻ x, f k x ∂μ) atTop :=
    (lintegral_congr_ae (hlim_pt.mono fun _ hx ↦ hx.symm)).trans_le (lintegral_liminf_le' hf_meas)
  have hbound_k : ∀ k : ℕ, ∫⁻ x, f k x ∂μ ≤
      ∑ i ∈ s (τ k), ENNReal.ofReal (w (τ k) i) * I (σ (τ k + i)) := fun k ↦ by
    have hpt : ∀ᵐ x ∂μ, f k x ≤ ∑ i ∈ s (τ k),
        ENNReal.ofReal (w (τ k) i) * ENNReal.ofReal (h (minorTuple (y (σ (τ k + i))) x) + C₀) := by
      filter_upwards [hall] with x hx
      have hjens : h_euc (Z (τ k) x) ≤
          ∑ i ∈ s (τ k), w (τ k) i * h (minorTuple (y (σ (τ k + i))) x) := by
        rw [hx.2.1 (τ k)]
        refine (hconv_euc.map_sum_le (hw_nonneg (τ k)) (hw_sum (τ k)) fun i _ ↦ ?_).trans_eq ?_
        · change minorOfEuc (minorToEuc (minorTuple (y (σ (τ k + i))) x)) ∈ S
          rw [minorOfEuc_minorToEuc]; exact hx.1 (σ (τ k + i))
        · simp only [smul_eq_mul, h_euc, Function.comp_apply]
          exact Finset.sum_congr rfl fun i _ ↦ by rw [minorOfEuc_minorToEuc]
      have hshift : h_euc (Z (τ k) x) + C₀ ≤
          ∑ i ∈ s (τ k), w (τ k) i * (h (minorTuple (y (σ (τ k + i))) x) + C₀) := by
        simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hw_sum (τ k), one_mul]
        linarith [hjens]
      have hterm_nn : ∀ i ∈ s (τ k), 0 ≤ w (τ k) i * (h (minorTuple (y (σ (τ k + i))) x) + C₀) :=
        fun i hi ↦ mul_nonneg (hw_nonneg (τ k) i hi)
          (by linarith [hbdd (minorTuple (y (σ (τ k + i))) x) (hx.1 (σ (τ k + i)))])
      exact (ENNReal.ofReal_le_ofReal hshift).trans_eq <|
        (ENNReal.ofReal_sum_of_nonneg hterm_nn).trans <|
          Finset.sum_congr rfl fun i hi ↦ ENNReal.ofReal_mul (hw_nonneg (τ k) i hi)
    refine (lintegral_mono_ae hpt).trans_eq ?_
    rw [lintegral_finsetSum' (s (τ k)) fun i _ ↦
      (aemeasurable_ofReal_minorTuple (hp := hp) hb hS_open hconv
        (hmem_n (σ (τ k + i)))).const_mul _]
    exact Finset.sum_congr rfl fun i _ ↦
      lintegral_const_mul' (ENNReal.ofReal (w (τ k) i)) _ ENNReal.ofReal_ne_top
  by_contra hlt; push Not at hlt
  obtain ⟨B, hL₀B, hB_lt⟩ := exists_between hlt
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hσ_lim (Iio_mem_nhds hL₀B))
  have hfreq : ∃ᶠ k in atTop, ∫⁻ x, f k x ∂μ ≤ B :=
    (eventually_atTop.mpr ⟨M, fun k hk ↦ (hbound_k k).trans <| by
      calc ∑ i ∈ s (τ k), ENNReal.ofReal (w (τ k) i) * I (σ (τ k + i))
          ≤ ∑ i ∈ s (τ k), ENNReal.ofReal (w (τ k) i) * B := Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_left
              (hM (τ k + i) ((hk.trans (hτ_mono.id_le k)).trans (Nat.le_add_right _ _))).le zero_le
        _ = B := by rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg (hw_nonneg (τ k)),
            hw_sum (τ k), ENNReal.ofReal_one, one_mul]⟩).frequently
  exact hB_lt.not_ge (hfatou.trans (liminf_le_of_frequently_le' hfreq))

/-- **Global convex polyconvex WLSC (`3 < p`)**: specialization of
`lintegral_polyconvex_le_liminf_of_open_convex` to globally convex lower-bounded integrands. -/
theorem lintegral_polyconvex_le_liminf_of_convexOn_univ {L : ℝ≥0}
    (hΩ : (Ω : Set E3).IsLipschitzDomainWith L) (hb : IsBounded (Ω : Set E3)) (hp : 3 < p)
    {y : ℕ → W1pVec3 Ω p} {y₀ : W1pVec3 Ω p}
    (hweak : Tendsto (fun n ↦ toWeakSpace ℝ (W1pVec3 Ω p) (y n))
      atTop (𝓝 (toWeakSpace ℝ (W1pVec3 Ω p) y₀)))
    {h : (Matrix (Fin 3) (Fin 3) ℝ × Matrix (Fin 3) (Fin 3) ℝ × ℝ) → ℝ}
    (hconv : ConvexOn ℝ Set.univ h) {C₀ : ℝ} (hbdd : ∀ m, -C₀ ≤ h m) :
    ∫⁻ x in (Ω : Set E3), ENNReal.ofReal (h (minorTuple y₀ x) + C₀) ≤
      liminf (fun n ↦ ∫⁻ x in (Ω : Set E3), ENNReal.ofReal (h (minorTuple (y n) x) + C₀))
        atTop :=
  lintegral_polyconvex_le_liminf_of_open_convex hΩ hb hp hweak isOpen_univ hconv
    (fun _ ↦ Filter.Eventually.of_forall fun _ ↦ Set.mem_univ _)
    (Filter.Eventually.of_forall fun _ ↦ Set.mem_univ _) (fun m _ ↦ hbdd m)

/-- **Polyconvex WLSC on `{det > 0}` (`3 < p`)**: specialization of
`lintegral_polyconvex_le_liminf_of_open_convex` to `{m | 0 < m.2.2}` under `det > 0` a.e. -/
theorem lintegral_polyconvex_le_liminf_of_tendsto_toWeakSpace {L : ℝ≥0}
    (hΩ : (Ω : Set E3).IsLipschitzDomainWith L) (hb : IsBounded (Ω : Set E3)) (hp : 3 < p)
    {y : ℕ → W1pVec3 Ω p} {y₀ : W1pVec3 Ω p}
    (hweak : Tendsto (fun n ↦ toWeakSpace ℝ (W1pVec3 Ω p) (y n))
      atTop (𝓝 (toWeakSpace ℝ (W1pVec3 Ω p) y₀)))
    {h : (Matrix (Fin 3) (Fin 3) ℝ × Matrix (Fin 3) (Fin 3) ℝ × ℝ) → ℝ}
    (hconv : ConvexOn ℝ {m | 0 < m.2.2} h)
    (hpos_n : ∀ n, ∀ᵐ x ∂volume.restrict (Ω : Set E3), 0 < (deformationGradMat (y n) x).det)
    (hpos_0 : ∀ᵐ x ∂volume.restrict (Ω : Set E3), 0 < (deformationGradMat y₀ x).det)
    {C₀ : ℝ} (hbdd : ∀ m, 0 < m.2.2 → -C₀ ≤ h m) :
    ∫⁻ x in (Ω : Set E3), ENNReal.ofReal (h (minorTuple y₀ x) + C₀) ≤
      liminf (fun n ↦ ∫⁻ x in (Ω : Set E3), ENNReal.ofReal (h (minorTuple (y n) x) + C₀))
        atTop :=
  lintegral_polyconvex_le_liminf_of_open_convex hΩ hb hp hweak
    (isOpen_lt continuous_const (continuous_snd.comp continuous_snd))
    hconv hpos_n hpos_0 hbdd

/-- **Polyconvex WLSC with determinant blow-up (`3 < p`)**: if `Ψb` agrees on `{det > 0}` with
a convex lower-bounded function `h` of `(F, cof F, det F)` and blows up as `det F → 0⁺`, then
`det ∇y_n > 0` a.e. gives `∫⁻_Ω (Ψb(∇y₀) + C₀)⁺ ≤ liminf ∫⁻_Ω (Ψb(∇y_n) + C₀)⁺`. -/
theorem lintegral_polyconvex_le_liminf_of_blowup {L : ℝ≥0}
    (hΩ : (Ω : Set E3).IsLipschitzDomainWith L) (hb : IsBounded (Ω : Set E3)) (hp : 3 < p)
    {y : ℕ → W1pVec3 Ω p} {y₀ : W1pVec3 Ω p}
    (hweak : Tendsto (fun n ↦ toWeakSpace ℝ (W1pVec3 Ω p) (y n))
      atTop (𝓝 (toWeakSpace ℝ (W1pVec3 Ω p) y₀)))
    (hpos : ∀ n, ∀ᵐ x ∂volume.restrict (Ω : Set E3), 0 < (deformationGradMat (y n) x).det)
    (Ψb : Matrix (Fin 3) (Fin 3) ℝ → EReal)
    {h : (Matrix (Fin 3) (Fin 3) ℝ × Matrix (Fin 3) (Fin 3) ℝ × ℝ) → ℝ}
    (hconv : ConvexOn ℝ {m | 0 < m.2.2} h) {C₀ : ℝ}
    (hbdd : ∀ m, 0 < m.2.2 → -C₀ ≤ h m)
    (hcompat : ∀ F : Matrix (Fin 3) (Fin 3) ℝ,
      0 < F.det → Ψb F = (h (F, Matrix.cofactor3 F, F.det) : EReal))
    (hblow : ∀ B : ℝ, ∃ δ > 0, ∀ F : Matrix (Fin 3) (Fin 3) ℝ,
      0 < F.det → F.det < δ → (B : EReal) ≤ Ψb F) :
    ∫⁻ x in (Ω : Set E3), (Ψb (deformationGradMat y₀ x) + (C₀ : EReal)).toENNReal ≤
      liminf (fun n ↦ ∫⁻ x in (Ω : Set E3),
        (Ψb (deformationGradMat (y n) x) + (C₀ : EReal)).toENNReal) atTop := by
  let μ := volume.restrict (Ω : Set E3)
  let I : ℕ → ℝ≥0∞ := fun n ↦
    ∫⁻ x in (Ω : Set E3), (Ψb (deformationGradMat (y n) x) + (C₀ : EReal)).toENNReal
  change ∫⁻ x in (Ω : Set E3), (Ψb (deformationGradMat y₀ x) + (C₀ : EReal)).toENNReal ≤
    liminf I atTop
  rcases eq_or_ne (liminf I atTop) ⊤ with htop | hne
  · rw [htop]; exact le_top
  have hpos₀ : ∀ᵐ x ∂μ, 0 < (deformationGradMat y₀ x).det :=
    ae_det_pos_of_tendsto_toWeakSpace hΩ hb hp hweak hpos Ψb C₀ hblow (lt_top_iff_ne_top.mpr hne)
  have heq : ∀ z : W1pVec3 Ω p, (∀ᵐ x ∂μ, 0 < (deformationGradMat z x).det) →
      (fun x ↦ (Ψb (deformationGradMat z x) + (C₀ : EReal)).toENNReal) =ᵐ[μ]
        fun x ↦ ENNReal.ofReal (h (minorTuple z x) + C₀) := fun z hz ↦ hz.mono fun x hx ↦ by
    dsimp only; rw [hcompat _ hx, ← EReal.coe_add, EReal.real_coe_toENNReal]; rfl
  rw [lintegral_congr_ae (heq y₀ hpos₀), show I = fun n ↦
    ∫⁻ x in (Ω : Set E3), ENNReal.ofReal (h (minorTuple (y n) x) + C₀) from
    funext fun n ↦ lintegral_congr_ae (heq (y n) (hpos n))]
  exact lintegral_polyconvex_le_liminf_of_tendsto_toWeakSpace hΩ hb hp hweak hconv hpos hpos₀ hbdd

/-- **Bochner-integral polyconvex WLSC on open convex domains (`3 < p`)**: if each
`h (minorTuple (y n) ·)` is integrable on `Ω` and cobounded (`IsCoboundedUnder`), then
`h (minorTuple y₀ ·)` is integrable on `Ω` and
`∫_Ω h(minorTuple y₀) ≤ liminf ∫_Ω h(minorTuple y_n)`. -/
theorem setIntegral_polyconvex_le_liminf_of_open_convex {L : ℝ≥0}
    (hΩ : (Ω : Set E3).IsLipschitzDomainWith L) (hb : IsBounded (Ω : Set E3)) (hp : 3 < p)
    {y : ℕ → W1pVec3 Ω p} {y₀ : W1pVec3 Ω p}
    (hweak : Tendsto (fun n ↦ toWeakSpace ℝ (W1pVec3 Ω p) (y n))
      atTop (𝓝 (toWeakSpace ℝ (W1pVec3 Ω p) y₀)))
    {S : Set (Matrix (Fin 3) (Fin 3) ℝ × Matrix (Fin 3) (Fin 3) ℝ × ℝ)} (hS_open : IsOpen S)
    {h : (Matrix (Fin 3) (Fin 3) ℝ × Matrix (Fin 3) (Fin 3) ℝ × ℝ) → ℝ}
    (hconv : ConvexOn ℝ S h)
    (hmem_n : ∀ n, ∀ᵐ x ∂volume.restrict (Ω : Set E3), minorTuple (y n) x ∈ S)
    (hmem_0 : ∀ᵐ x ∂volume.restrict (Ω : Set E3), minorTuple y₀ x ∈ S)
    {C₀ : ℝ} (hbdd : ∀ m ∈ S, -C₀ ≤ h m)
    (hint_n : ∀ n, IntegrableOn (fun x ↦ h (minorTuple (y n) x)) (Ω : Set E3) volume)
    (hcob : IsCoboundedUnder (· ≥ ·) atTop
      (fun n ↦ ∫ x in (Ω : Set E3), h (minorTuple (y n) x))) :
    IntegrableOn (fun x ↦ h (minorTuple y₀ x)) (Ω : Set E3) volume ∧
      ∫ x in (Ω : Set E3), h (minorTuple y₀ x) ≤
        liminf (fun n ↦ ∫ x in (Ω : Set E3), h (minorTuple (y n) x)) atTop := by
  classical
  let μ := volume.restrict (Ω : Set E3)
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let J : ℕ → ℝ := fun n ↦ ∫ x in (Ω : Set E3), h (minorTuple (y n) x)
  let volΩ : ℝ := (volume (Ω : Set E3)).toReal
  have hconst : Integrable (fun _ : E3 ↦ C₀) μ := integrableOn_const hb.measure_lt_top.ne
  have hadd (g : E3 → ℝ) (hg : Integrable g μ) :
      ∫ x, g x + C₀ ∂μ = (∫ x, g x ∂μ) + C₀ * volΩ :=
    (integral_add hg hconst).trans <| by
      rw [integral_const, Measure.real_def, Measure.restrict_apply_univ, smul_eq_mul, mul_comm]
  have hshift_nn : ∀ z : W1pVec3 Ω p,
      (∀ᵐ x ∂μ, minorTuple z x ∈ S) → ∀ᵐ x ∂μ, 0 ≤ h (minorTuple z x) + C₀ := fun _ hz ↦
    hz.mono fun _ hx ↦ by linarith [hbdd _ hx]
  have hJ_bdd : ∀ n, -C₀ * volΩ ≤ J n := fun n ↦ by
    simpa only [setIntegral_const, smul_eq_mul, Measure.real_def, mul_comm] using
      integral_mono_ae (integrableOn_const hb.measure_lt_top.ne) (hint_n n)
        ((hmem_n n).mono fun _ hx ↦ hbdd _ hx)
  obtain ⟨τ, hτ_lim, hτ_top⟩ := exists_seq_tendsto_liminf hcob
    ⟨-C₀ * volΩ, Filter.eventually_map.mpr (Filter.Eventually.of_forall hJ_bdd)⟩
  let L_seq : ℕ → ℝ≥0∞ := fun n ↦ ∫⁻ x, ENNReal.ofReal (h (minorTuple (y n) x) + C₀) ∂μ
  have hL_eq : ∀ n, L_seq n = ENNReal.ofReal (J n + C₀ * volΩ) := fun n ↦ by
    have hsum : Integrable (fun x ↦ h (minorTuple (y n) x) + C₀) μ := (hint_n n).add hconst
    have hof := ofReal_integral_eq_lintegral_ofReal hsum (hshift_nn (y n) (hmem_n n))
    dsimp only [L_seq]; rw [← hof, hadd _ (hint_n n)]
  have hL_tend : Tendsto (L_seq ∘ τ) atTop (𝓝 (ENNReal.ofReal (liminf J atTop + C₀ * volΩ))) :=
    ((ENNReal.continuous_ofReal.tendsto (liminf J atTop + C₀ * volΩ)).comp
      (hτ_lim.add tendsto_const_nhds (b := C₀ * volΩ))).congr fun k ↦ (hL_eq (τ k)).symm
  have hlin0 : ∫⁻ x in (Ω : Set E3), ENNReal.ofReal (h (minorTuple y₀ x) + C₀) ≤
      ENNReal.ofReal (liminf J atTop + C₀ * volΩ) :=
    (lintegral_polyconvex_le_liminf_of_open_convex hΩ hb hp hweak hS_open hconv hmem_n hmem_0
      hbdd).trans (hτ_top.liminf_le_liminf_comp.trans_eq hL_tend.liminf_eq)
  have hint_shift0 : Integrable (fun x ↦ h (minorTuple y₀ x) + C₀) μ :=
    ⟨(aemeasurable_ofReal_minorTuple (hp := hp) hb hS_open hconv
        hmem_0).ennreal_toReal.aestronglyMeasurable.congr
        ((hshift_nn y₀ hmem_0).mono fun _ hx ↦ ENNReal.toReal_ofReal hx),
      (hasFiniteIntegral_iff_ofReal (hshift_nn y₀ hmem_0)).mpr
        (hlin0.trans_lt ENNReal.ofReal_lt_top)⟩
  have hint_0 : IntegrableOn (fun x ↦ h (minorTuple y₀ x)) (Ω : Set E3) volume := by
    rw [IntegrableOn, show (fun x ↦ h (minorTuple y₀ x)) = (fun x ↦ h (minorTuple y₀ x) + C₀) -
      fun _ ↦ C₀ from funext fun _ ↦ (add_sub_cancel_right _ _).symm]
    exact hint_shift0.sub hconst
  refine ⟨hint_0, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hint_shift0 (hshift_nn y₀ hmem_0)] at hlin0
  have hJ₀_nn : 0 ≤ liminf J atTop + C₀ * volΩ :=
    ge_of_tendsto (hτ_lim.add tendsto_const_nhds) (Filter.Eventually.of_forall fun k ↦ by
      change 0 ≤ J (τ k) + C₀ * volΩ; linarith [hJ_bdd (τ k)])
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlin0
  rw [ENNReal.toReal_ofReal (integral_nonneg_of_ae (hshift_nn y₀ hmem_0)),
    ENNReal.toReal_ofReal hJ₀_nn, hadd _ hint_0] at hreal
  linarith

/-- **Bochner-integral polyconvex WLSC on `{det > 0}` (`3 < p`)**: specialization of
`setIntegral_polyconvex_le_liminf_of_open_convex` to `{m | 0 < m.2.2}`. -/
theorem setIntegral_polyconvex_le_liminf_of_tendsto_toWeakSpace {L : ℝ≥0}
    (hΩ : (Ω : Set E3).IsLipschitzDomainWith L) (hb : IsBounded (Ω : Set E3)) (hp : 3 < p)
    {y : ℕ → W1pVec3 Ω p} {y₀ : W1pVec3 Ω p}
    (hweak : Tendsto (fun n ↦ toWeakSpace ℝ (W1pVec3 Ω p) (y n))
      atTop (𝓝 (toWeakSpace ℝ (W1pVec3 Ω p) y₀)))
    {h : (Matrix (Fin 3) (Fin 3) ℝ × Matrix (Fin 3) (Fin 3) ℝ × ℝ) → ℝ}
    (hconv : ConvexOn ℝ {m | 0 < m.2.2} h)
    (hpos_n : ∀ n, ∀ᵐ x ∂volume.restrict (Ω : Set E3), 0 < (deformationGradMat (y n) x).det)
    (hpos_0 : ∀ᵐ x ∂volume.restrict (Ω : Set E3), 0 < (deformationGradMat y₀ x).det)
    {C₀ : ℝ} (hbdd : ∀ m, 0 < m.2.2 → -C₀ ≤ h m)
    (hint_n : ∀ n, IntegrableOn (fun x ↦ h (minorTuple (y n) x)) (Ω : Set E3) volume)
    (hcob : IsCoboundedUnder (· ≥ ·) atTop
      (fun n ↦ ∫ x in (Ω : Set E3), h (minorTuple (y n) x))) :
    IntegrableOn (fun x ↦ h (minorTuple y₀ x)) (Ω : Set E3) volume ∧
      ∫ x in (Ω : Set E3), h (minorTuple y₀ x) ≤
        liminf (fun n ↦ ∫ x in (Ω : Set E3), h (minorTuple (y n) x)) atTop :=
  setIntegral_polyconvex_le_liminf_of_open_convex hΩ hb hp hweak
    (isOpen_lt continuous_const (continuous_snd.comp continuous_snd))
    hconv hpos_n hpos_0 hbdd hint_n hcob

end W1pVec3

end CalculusOfVariations
