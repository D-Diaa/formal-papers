module

public import PaperLib.RepresentationTheory.Compact.HausdorffYoung.Schatten

import Mathlib.Analysis.Complex.Hadamard
import TauCeti.Analysis.MeanInequalities

/-!
# Kunze's Noncommutative Hausdorff–Young Inequality and Its Dual

Analytic Riesz–Thorin / Hadamard three-lines interpolation over finite-dimensional Schatten ideals
and `TauCeti.fourierSynthesis`, establishing Kunze's noncommutative Hausdorff–Young inequality
(`1 ≤ p ≤ 2`, `p.HolderConjugate q`) and its dual $L^q(G, \mu_G)$-bound on compact topological
groups.

## Main declarations

* `CompactHarmonic.schattenFamilyENorm_fourierOp_le_eLpNorm`: Kunze's noncommutative
  Hausdorff–Young inequality
  `schattenFamilyENorm models q (fun i ↦ (models i).fourierOp f) ≤ eLpNorm f p (haarProb G)`
  for `1 ≤ p ≤ 2`, `p.HolderConjugate q`, and `f ∈ L¹(haarProb G)`.
* `CompactHarmonic.schattenFamilyENorm_fourierOp_le_of_lp`,
  `CompactHarmonic.schattenFamilyENorm_irrepClass_fourierOp_le_eLpNorm`: `Lp` and canonical
  `IrrepClass` specializations of Kunze's Hausdorff–Young inequality.
* `CompactHarmonic.eLpNorm_le_schattenFamilyENorm_fourierOp`,
  `CompactHarmonic.eLpNorm_le_schattenFamilyENorm_irrepClass_fourierOp`: dual noncommutative
  Hausdorff–Young inequality
  `eLpNorm f q (haarProb G) ≤ schattenFamilyENorm models p (fun i ↦ (models i).fourierOp f)`
  for `1 ≤ p ≤ 2`, `p.HolderConjugate q`, and `f : Lp ℂ q (haarProb G)`.
-/

public section

open Filter MeasureTheory Module TauCeti Topology
open scoped ComplexConjugate ENNReal InnerProductSpace

namespace CompactHarmonic

section KunzeHausdorffYoung

open Complex.HadamardThreeLines

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

local notation "EndModel " m =>
  EuclideanSpace ℂ (Fin (IrrepModel.dim m)) →L[ℂ] EuclideanSpace ℂ (Fin (IrrepModel.dim m))
local notation "trEnd " m:arg T:arg =>
  LinearMap.trace ℂ (EuclideanSpace ℂ (Fin (IrrepModel.dim m)))
    (ContinuousLinearMap.toLinearMap T)

private lemma integrable_conj_of_integrable {g : G → ℂ} (hg : Integrable g (haarProb G)) :
    Integrable (fun x ↦ conj (g x)) (haarProb G) :=
  Complex.conjCLE.toContinuousLinearMap.integrable_comp hg

private lemma integral_conj_mul_fourierSynthesis {ι : Type*} (models : ι → IrrepModel ℂ G)
    (S : Finset ι) (F : ∀ i, EndModel (models i)) {g : G → ℂ} (hg : Integrable g (haarProb G)) :
    ∫ x, conj (g x) * fourierSynthesis models S F x ∂haarProb G =
      ∑ i ∈ S, ((models i).dim : ℂ) *
        trEnd (models i) (((models i).fourierOp g).adjoint ∘L F i) := by
  have hint_term (i : ι) : Integrable (fun x ↦ conj (g x) *
      (((models i).dim : ℂ) * trEnd (models i) ((models i).rep x ∘L F i))) (haarProb G) := by
    let ψ : C(G, ℂ) :=
      { toFun := fun x ↦ ((models i).dim : ℂ) * trEnd (models i) ((models i).rep x ∘L F i)
        continuous_toFun := continuous_const.mul (((traceCLM ℂ _).continuous.comp
          ((models i).continuous_rep.clm_comp continuous_const)).congr fun _ ↦ traceCLM_apply _) }
    exact ((integrable_conj_of_integrable hg).bdd_mul ψ.continuous.aestronglyMeasurable
      (.of_forall fun x ↦ ψ.norm_coe_le_norm x)).congr (.of_forall fun x ↦ mul_comm _ _)
  have hfun : (fun x ↦ conj (g x) * fourierSynthesis models S F x) = fun x ↦
      ∑ i ∈ S, conj (g x) * (((models i).dim : ℂ) * trEnd (models i) ((models i).rep x ∘L F i)) :=
    funext fun x ↦ by rw [fourierSynthesis_apply, Finset.mul_sum]
  rw [hfun, integral_finsetSum S fun i _ ↦ hint_term i]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [show (fun x ↦
        conj (g x) * (((models i).dim : ℂ) * trEnd (models i) ((models i).rep x ∘L F i))) =
      fun x ↦ ((models i).dim : ℂ) * (conj (g x) * trEnd (models i) ((models i).rep x ∘L F i))
      from funext fun _ ↦ by ring, integral_const_mul]
  congr 1; rw [LinearMap.trace_eq_sum_inner _ (models i).basis]
  have htr_x (x : G) : conj (g x) * trEnd (models i) ((models i).rep x ∘L F i) =
      ∑ k : Fin (models i).dim,
        conj (g x * ⟪(models i).rep x (F i ((models i).basis k)), (models i).basis k⟫_ℂ) := by
    rw [LinearMap.trace_eq_sum_inner _ (models i).basis, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    change conj (g x) * ⟪(models i).basis k, (models i).rep x (F i ((models i).basis k))⟫_ℂ = _
    rw [map_mul, inner_conj_symm]
  simp_rw [htr_x]
  have hint_k (k : Fin (models i).dim) : Integrable (fun x ↦
      conj (g x * ⟪(models i).rep x (F i ((models i).basis k)), (models i).basis k⟫_ℂ))
      (haarProb G) := by
    let ψ : C(G, ℂ) := ⟨_, ((models i).continuous_rep.clm_apply
      (continuous_const : Continuous fun _ : G ↦ F i ((models i).basis k))).inner
      (continuous_const : Continuous fun _ : G ↦ (models i).basis k)⟩
    exact integrable_conj_of_integrable <| (hg.bdd_mul ψ.continuous.aestronglyMeasurable
      (.of_forall fun x ↦ ψ.norm_coe_le_norm x)).congr (.of_forall fun x ↦ mul_comm _ _)
  rw [integral_finsetSum Finset.univ fun k _ ↦ hint_k k]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  change ∫ x, starRingEnd ℂ
      (g x * ⟪(models i).rep x (F i ((models i).basis k)), (models i).basis k⟫_ℂ) ∂haarProb G =
    ⟪(models i).basis k, ((models i).fourierOp g).adjoint (F i ((models i).basis k))⟫_ℂ
  rw [integral_conj, ← (models i).inner_fourierOp_right hg,
    ContinuousLinearMap.adjoint_inner_right, inner_conj_symm]

/-- Analytic interpolation core via Hadamard's three-lines theorem on simple functions. -/
private lemma norm_sum_trace_adjoint_fourierOp_simpleFunc_le
    {ι : Type*} {models : ι → IrrepModel ℂ G} (h : IsIrrepSkeleton models)
    {p : ℝ} (hp1 : 1 < p) (hp2 : p < 2) [Fact (1 ≤ ENNReal.ofReal p)]
    (ψ : SimpleFunc G ℂ) (S : Finset ι) (F : ∀ i, EndModel (models i)) :
    ‖∑ i ∈ S, ((models i).dim : ℂ) * trEnd (models i) (((models i).fourierOp ψ).adjoint ∘L F i)‖ ≤
      (eLpNorm ψ (ENNReal.ofReal p) (haarProb G)).toReal *
        (∑ i ∈ S, ((models i).dim : ℝ) *
          schattenOpNorm (ENNReal.ofReal p) (F i) ^ p) ^ (1 / p) := by
  classical
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hpE_ne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have hpE_ne_top : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
  have hpE_toReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp0.le
  let θ : ℝ := 2 - 2 / p
  have hθ0 : 0 < θ := by dsimp only [θ]; rw [sub_pos, div_lt_iff₀ hp0]; linarith
  have hθ1 : θ < 1 := by dsimp only [θ]; have : 1 < 2 / p := (one_lt_div hp0).mpr hp2; linarith
  let α : ℂ → ℂ := fun z ↦ (p : ℂ) * (1 - z + z / 2)
  have hα_re (z : ℂ) : (α z).re = p * (1 - z.re / 2) := by
    simp only [α, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
      Complex.sub_re, Complex.one_re, Complex.div_ofNat_re, zero_mul, sub_zero]; ring
  have hα_θ : α (θ : ℂ) = 1 := by
    dsimp only [α, θ]; push_cast
    have hpC : (p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp0.ne'
    field_simp; ring
  let Rψ : Finset ℂ := ψ.range.filter (· ≠ 0)
  let Eψ (c : ℂ) : Set G := ψ ⁻¹' {c}
  have hEψ_meas (c : ℂ) : MeasurableSet (Eψ c) := ψ.measurableSet_fiber c
  let ψz (z : ℂ) (x : G) : ℂ :=
    ∑ c ∈ Rψ, Complex.exp ((Real.log ‖c‖ : ℂ) * α z) * (conj c / (‖c‖ : ℂ)) * (Eψ c).indicator 1 x
  have hψz_meas (z : ℂ) : Measurable (ψz z) :=
    Finset.measurable_sum Rψ fun c _ ↦
      measurable_const.mul (measurable_const.indicator (hEψ_meas c))
  have hψz_norm (z : ℂ) (hz : 0 < (α z).re) (x : G) : ‖ψz z x‖ = ‖ψ x‖ ^ (α z).re := by
    by_cases hx0 : ψ x = 0
    · have h0 : ψz z x = 0 := Finset.sum_eq_zero fun c hc ↦ by
        simp [Set.indicator_of_notMem (show x ∉ Eψ c by
          simp [Eψ, hx0, (Finset.mem_filter.mp hc).2.symm])]
      rw [h0, hx0, norm_zero, Real.zero_rpow hz.ne']
    · have hxmem : ψ x ∈ Rψ := Finset.mem_filter.mpr ⟨ψ.mem_range_self x, hx0⟩
      have heval : ψz z x =
          Complex.exp ((Real.log ‖ψ x‖ : ℂ) * α z) * (conj (ψ x) / (‖ψ x‖ : ℂ)) := by
        rw [show ψz z x = ∑ c ∈ Rψ, Complex.exp ((Real.log ‖c‖ : ℂ) * α z) *
            (conj c / (‖c‖ : ℂ)) * (Eψ c).indicator 1 x from rfl, Finset.sum_eq_single (ψ x)]
        · simp [Set.indicator_of_mem (show x ∈ Eψ (ψ x) from rfl)]
        · intro c _ hne; simp [Set.indicator_of_notMem (show x ∉ Eψ c by simp [Eψ, hne.symm])]
        · intro hnot; exact (hnot hxmem).elim
      rw [heval, norm_mul, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, norm_div, RCLike.norm_conj, Complex.norm_real,
        Real.norm_of_nonneg (norm_nonneg _), div_self (norm_ne_zero_iff.mpr hx0), mul_one,
        ← Real.rpow_def_of_pos (norm_pos_iff.mpr hx0)]
  have hψz_θ (x : G) : ψz (θ : ℂ) x = conj (ψ x) := by
    by_cases hx0 : ψ x = 0
    · have h0 : ψz (θ : ℂ) x = 0 := Finset.sum_eq_zero fun c hc ↦ by
        simp [Set.indicator_of_notMem (show x ∉ Eψ c by
          simp [Eψ, hx0, (Finset.mem_filter.mp hc).2.symm])]
      rw [h0, hx0, map_zero]
    · have hxmem : ψ x ∈ Rψ := Finset.mem_filter.mpr ⟨ψ.mem_range_self x, hx0⟩
      rw [show ψz (θ : ℂ) x = ∑ c ∈ Rψ, Complex.exp ((Real.log ‖c‖ : ℂ) * α (θ : ℂ)) *
          (conj c / (‖c‖ : ℂ)) * (Eψ c).indicator 1 x from rfl, Finset.sum_eq_single (ψ x)]
      · rw [Set.indicator_of_mem (show x ∈ Eψ (ψ x) from rfl), Pi.one_apply, mul_one, hα_θ,
          mul_one, ← Complex.ofReal_exp, Real.exp_log (norm_pos_iff.mpr hx0),
          mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hx0))]
      · intro c _ hne; simp [Set.indicator_of_notMem (show x ∉ Eψ c by simp [Eψ, hne.symm])]
      · intro hnot; exact (hnot hxmem).elim
  have hψz_int (z : ℂ) : Integrable (ψz z) (haarProb G) :=
    integrable_finsetSum Rψ fun c _ ↦
      ((integrable_const (1 : ℂ)).indicator (hEψ_meas c)).const_mul _
  choose sv sw hsv hsw hF_svd using fun i : ι ↦
    exists_orthonormal_eq_sum_singularValues_smul_rankOne_clm (F i)
  let σ (i : ι) (k : Fin (models i).dim) : ℝ := (F i).toLinearMap.singularValues k
  have hσ_nonneg (i : ι) (k : Fin (models i).dim) : 0 ≤ σ i k :=
    (F i).toLinearMap.singularValues_nonneg k
  let coeff (i : ι) (k : Fin (models i).dim) (z : ℂ) : ℂ :=
    if σ i k = 0 then 0 else Complex.exp ((Real.log (σ i k) : ℂ) * α z)
  let Fz (z : ℂ) (i : ι) : EndModel (models i) :=
    ∑ k : Fin (models i).dim, coeff i k z • InnerProductSpace.rankOne ℂ (sw i k) (sv i k)
  have hcoeff_norm (i : ι) (k : Fin (models i).dim) (z : ℂ) (hz : 0 < (α z).re) :
      ‖coeff i k z‖ = (σ i k) ^ (α z).re := by
    dsimp only [coeff]; split_ifs with h0
    · rw [norm_zero, h0, Real.zero_rpow hz.ne']
    · rw [Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        sub_zero, ← Real.rpow_def_of_pos (lt_of_le_of_ne (hσ_nonneg i k) (Ne.symm h0))]
  have hFz_θ (i : ι) : Fz (θ : ℂ) i = F i := by
    rw [hF_svd i]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1; dsimp only [coeff]; split_ifs with h0
    · simp [σ] at h0; simp [h0]
    · rw [hα_θ, mul_one, ← Complex.ofReal_exp,
        Real.exp_log (lt_of_le_of_ne (hσ_nonneg i k) (Ne.symm h0))]
  let Φ (z : ℂ) : ℂ := ∫ x, ψz z x * fourierSynthesis models S (Fz z) x ∂haarProb G
  have hΦ_exp (z : ℂ) : Φ z =
      ∑ c ∈ Rψ, ∑ i ∈ S, ∑ k : Fin (models i).dim,
        Complex.exp ((Real.log ‖c‖ : ℂ) * α z) * coeff i k z *
          ((conj c / (‖c‖ : ℂ)) * ((models i).dim : ℂ) *
            ∫ x, (Eψ c).indicator 1 x *
              trEnd (models i) ((models i).rep x ∘L InnerProductSpace.rankOne ℂ (sw i k) (sv i k))
              ∂haarProb G) := by
    have htr_lin (i : ι) (x : G) : trEnd (models i) ((models i).rep x ∘L Fz z i) =
        ∑ k : Fin (models i).dim, coeff i k z *
          trEnd (models i) ((models i).rep x ∘L InnerProductSpace.rankOne ℂ (sw i k) (sv i k)) := by
      have hcomp : ((models i).rep x ∘L Fz z i).toLinearMap =
          ∑ k : Fin (models i).dim, coeff i k z •
            ((models i).rep x ∘L InnerProductSpace.rankOne ℂ (sw i k) (sv i k)).toLinearMap :=
        LinearMap.ext fun v ↦ by simp [Fz, map_sum, map_smul, LinearMap.sum_apply]
      rw [hcomp, map_sum]; exact Finset.sum_congr rfl fun k _ ↦ map_smul _ _ _
    have hpt (x : G) : ψz z x * fourierSynthesis models S (Fz z) x =
        ∑ c ∈ Rψ, ∑ i ∈ S, ∑ k : Fin (models i).dim,
          (Complex.exp ((Real.log ‖c‖ : ℂ) * α z) * coeff i k z *
            ((conj c / (‖c‖ : ℂ)) * ((models i).dim : ℂ))) *
            ((Eψ c).indicator 1 x *
              trEnd (models i)
                ((models i).rep x ∘L InnerProductSpace.rankOne ℂ (sw i k) (sv i k))) := by
      rw [fourierSynthesis_apply]; dsimp only [ψz]; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun c _ ↦ ?_; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [htr_lin i x, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hint_triple (c : ℂ) (i : ι) (k : Fin (models i).dim) :
        Integrable (fun x : G ↦ (Eψ c).indicator 1 x *
          trEnd (models i) ((models i).rep x ∘L InnerProductSpace.rankOne ℂ (sw i k) (sv i k)))
          (haarProb G) := by
      let ψtr : C(G, ℂ) :=
        { toFun := fun x ↦
            trEnd (models i) ((models i).rep x ∘L InnerProductSpace.rankOne ℂ (sw i k) (sv i k))
          continuous_toFun := ((traceCLM ℂ _).continuous.comp
            ((models i).continuous_rep.clm_comp continuous_const)).congr fun _ ↦ traceCLM_apply _ }
      exact (((integrable_const (1 : ℂ)).indicator (hEψ_meas c)).bdd_mul
        ψtr.continuous.aestronglyMeasurable
        (.of_forall fun x ↦ ψtr.norm_coe_le_norm x)).congr (.of_forall fun x ↦ mul_comm _ _)
    dsimp only [Φ]; simp_rw [hpt]
    rw [integral_finsetSum Rψ fun c _ ↦ integrable_finsetSum S fun i _ ↦
      integrable_finsetSum Finset.univ fun k _ ↦ (hint_triple c i k).const_mul _]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [integral_finsetSum S fun i _ ↦ integrable_finsetSum Finset.univ fun k _ ↦
      (hint_triple c i k).const_mul _]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun k _ ↦ (hint_triple c i k).const_mul _]
    refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [integral_const_mul]; ring
  have hα_diff : Differentiable ℂ α :=
    (differentiable_const _).mul
      (((differentiable_const _).sub differentiable_id).add (differentiable_id.div_const 2))
  have hΦ_diff : Differentiable ℂ Φ := by
    rw [show Φ = _ from funext hΦ_exp]
    refine Differentiable.fun_sum fun c _ ↦ Differentiable.fun_sum fun i _ ↦
      Differentiable.fun_sum fun k _ ↦
        (((Complex.differentiable_exp.comp ((differentiable_const _).mul hα_diff)).mul ?_).mul
          (differentiable_const _))
    dsimp only [coeff]; split_ifs
    · exact differentiable_const 0
    · exact Complex.differentiable_exp.comp ((differentiable_const _).mul hα_diff)
  have hΦ_bdd : BddAbove ((norm ∘ Φ) '' verticalClosedStrip 0 1) := by
    let Bterm (c : ℂ) (i : ι) (k : Fin (models i).dim) : ℝ :=
      max (‖c‖ ^ (p / 2)) (‖c‖ ^ p) * max ((σ i k) ^ (p / 2)) ((σ i k) ^ p) *
        ‖(conj c / (‖c‖ : ℂ)) * ((models i).dim : ℂ) *
          ∫ x, (Eψ c).indicator 1 x *
            trEnd (models i) ((models i).rep x ∘L InnerProductSpace.rankOne ℂ (sw i k) (sv i k))
            ∂haarProb G‖
    refine ⟨∑ c ∈ Rψ, ∑ i ∈ S, ∑ k : Fin (models i).dim, Bterm c i k, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    have hα_lo : p / 2 ≤ (α z).re := by rw [hα_re]; nlinarith [hz.1, hz.2]
    have hα_hi : (α z).re ≤ p := by rw [hα_re]; nlinarith [hz.1, hz.2]
    have hα_pos : 0 < (α z).re := lt_of_lt_of_le (half_pos hp0) hα_lo
    have hrpow_le {t : ℝ} (ht : 0 ≤ t) : t ^ (α z).re ≤ max (t ^ (p / 2)) (t ^ p) := by
      rcases eq_or_lt_of_le ht with rfl | ht_pos
      · rw [Real.zero_rpow hα_pos.ne', Real.zero_rpow (half_pos hp0).ne',
          Real.zero_rpow hp0.ne', max_self]
      · rcases le_or_gt 1 t with ht1 | ht1
        · exact (Real.rpow_le_rpow_of_exponent_le ht1 hα_hi).trans (le_max_right _ _)
        · exact (Real.rpow_le_rpow_of_exponent_ge ht_pos ht1.le hα_lo).trans (le_max_left _ _)
    change ‖Φ z‖ ≤ _; rw [hΦ_exp]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c hc ↦
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)))
    have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr (Finset.mem_filter.mp hc).2
    rw [norm_mul, norm_mul, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, ← Real.rpow_def_of_pos hc_pos, hcoeff_norm i k z hα_pos]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (hrpow_le hc_pos.le) (hrpow_le (hσ_nonneg i k))
        (Real.rpow_nonneg (hσ_nonneg i k) _) (le_max_of_le_right (Real.rpow_nonneg hc_pos.le _)))
      (norm_nonneg _)
  let Mψ : ℝ := (eLpNorm ψ (ENNReal.ofReal p) (haarProb G)).toReal
  let MF : ℝ := (∑ i ∈ S, ((models i).dim : ℝ) *
    schattenOpNorm (ENNReal.ofReal p) (F i) ^ p) ^ (1 / p)
  have hMψ_nonneg : 0 ≤ Mψ := ENNReal.toReal_nonneg
  have hMF_nonneg : 0 ≤ MF := Real.rpow_nonneg
    (Finset.sum_nonneg fun i _ ↦ mul_nonneg (Nat.cast_nonneg _)
      (Real.rpow_nonneg (schattenOpNorm_nonneg _ _) _)) _
  have hMψ_pow : ∫ x, ‖ψ x‖ ^ p ∂haarProb G = Mψ ^ p := by
    have hlp := eLpNorm_eq_lintegral_rpow_eNorm_toReal (μ := haarProb G) hpE_ne0 hpE_ne_top
      ψ.aestronglyMeasurable
    rw [hpE_toReal] at hlp
    have hpow_en : (eLpNorm ψ (ENNReal.ofReal p) (haarProb G)) ^ p =
        ∫⁻ x, ‖ψ x‖ₑ ^ p ∂haarProb G := by
      rw [hlp, ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
    rw [show Mψ ^ p = (∫⁻ x, ‖ψ x‖ₑ ^ p ∂haarProb G).toReal from by
        rw [← hpow_en, ENNReal.toReal_rpow],
      integral_eq_lintegral_of_nonneg_ae
        (.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
        (ψ.measurable.norm.pow_const p).aestronglyMeasurable]
    congr 1; exact lintegral_congr fun x ↦ by
      rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le, ofReal_norm]
  have hMF_pow :
      ∑ i ∈ S, ((models i).dim : ℝ) * (∑ k : Fin (models i).dim, σ i k ^ p) = MF ^ p := by
    have hsum_nn : 0 ≤ ∑ i ∈ S, ((models i).dim : ℝ) *
        schattenOpNorm (ENNReal.ofReal p) (F i) ^ p :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (Nat.cast_nonneg _)
        (Real.rpow_nonneg (schattenOpNorm_nonneg _ _) _)
    rw [show MF ^ p = ∑ i ∈ S, ((models i).dim : ℝ) *
        schattenOpNorm (ENNReal.ofReal p) (F i) ^ p from by
      dsimp only [MF]; rw [← Real.rpow_mul hsum_nn, one_div_mul_cancel hp0.ne', Real.rpow_one]]
    refine Finset.sum_congr rfl fun i _ ↦ congrArg _ ?_
    have hnorm : schattenOpNorm (ENNReal.ofReal p) (F i) =
        (∑ k : Fin (models i).dim, σ i k ^ p) ^ (1 / p) := by
      rw [hF_svd i, schattenOpNorm_sum_rankOne_orthonormal (ENNReal.ofReal p) (hsv i) (hsw i),
        PiLp.norm_eq_sum (by rw [hpE_toReal]; exact hp0), hpE_toReal]
      congr 1; exact Finset.sum_congr rfl fun k _ ↦ by
        simp [σ, Real.norm_of_nonneg (hσ_nonneg i k)]
    rw [hnorm, ← Real.rpow_mul (Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg (hσ_nonneg i k) _),
      one_div_mul_cancel hp0.ne', Real.rpow_one]
  have hleft : ∀ z ∈ Complex.re ⁻¹' {(0 : ℝ)}, ‖Φ z‖ ≤ Mψ ^ p * MF ^ p := by
    intro z hz
    have hαz : (α z).re = p := by rw [hα_re, show z.re = 0 from hz]; ring
    have hα_pos : 0 < (α z).re := hαz ▸ hp0
    have hΦ_eq : Φ z = ∑ i ∈ S, ((models i).dim : ℂ) *
        trEnd (models i) (((models i).fourierOp (fun x ↦ conj (ψz z x))).adjoint ∘L Fz z i) := by
      rw [← integral_conj_mul_fourierSynthesis models S (Fz z)
        (integrable_conj_of_integrable (hψz_int z))]
      exact integral_congr_ae (.of_forall fun _ ↦ by simp)
    rw [hΦ_eq]
    have hL1 : ∫ x, ‖conj (ψz z x)‖ ∂haarProb G = Mψ ^ p := by
      rw [← hMψ_pow]
      exact integral_congr_ae (.of_forall fun x ↦ by
        dsimp only; rw [RCLike.norm_conj, hψz_norm z hα_pos x, hαz])
    have hsch1 (i : ι) : schattenOpNorm 1 (Fz z i) = ∑ k : Fin (models i).dim, σ i k ^ p := by
      rw [schattenOpNorm_sum_rankOne_orthonormal 1 (hsv i) (hsw i), PiLp.norm_eq_sum (by simp)]
      simp only [ENNReal.toReal_one, Real.rpow_one, one_div_one]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [Real.norm_of_nonneg (norm_nonneg _), hcoeff_norm i k z hα_pos, hαz]
    calc ‖∑ i ∈ S, ((models i).dim : ℂ) *
            trEnd (models i) (((models i).fourierOp (fun x ↦ conj (ψz z x))).adjoint ∘L Fz z i)‖
        ≤ ∑ i ∈ S, ((models i).dim : ℝ) * (Mψ ^ p * schattenOpNorm 1 (Fz z i)) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
          rw [norm_mul, Complex.norm_natCast]
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          have htr := norm_trace_adjoint_comp_le_schattenOpNorm_mul ENNReal.HolderConjugate.one_top
            ((models i).fourierOp (fun x ↦ conj (ψz z x))) (Fz z i)
          rw [schattenOpNorm_top_eq_norm] at htr
          exact htr.trans (mul_le_mul_of_nonneg_right
            (((models i).norm_fourierOp_le _).trans_eq hL1) (schattenOpNorm_nonneg 1 _))
      _ = Mψ ^ p * MF ^ p := by
          rw [← hMF_pow, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by rw [hsch1 i]; ring
  have hright : ∀ z ∈ Complex.re ⁻¹' {(1 : ℝ)}, ‖Φ z‖ ≤ Mψ ^ (p / 2) * MF ^ (p / 2) := by
    intro z hz
    have hαz : (α z).re = p / 2 := by rw [hα_re, show z.re = 1 from hz]; ring
    have hα_pos : 0 < (α z).re := hαz ▸ half_pos hp0
    have hψ_mem2 : MemLp (fun x ↦ conj (ψz z x)) 2 (haarProb G) := by
      refine MemLp.of_bound
        (Complex.conjCLE.continuous.comp_aestronglyMeasurable (hψz_meas z).aestronglyMeasurable)
        (∑ c ∈ Rψ, ‖Complex.exp ((Real.log ‖c‖ : ℂ) * α z) * (conj c / (‖c‖ : ℂ))‖)
        (.of_forall fun x ↦ ?_)
      rw [RCLike.norm_conj]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ ↦ ?_)
      rw [norm_mul]; by_cases hx : x ∈ Eψ c
      · simp [Set.indicator_of_mem hx]
      · rw [Set.indicator_of_notMem hx, norm_zero, mul_zero]; exact norm_nonneg _
    let g₂ : Lp ℂ 2 (haarProb G) := hψ_mem2.toLp _
    let P₂ : Lp ℂ 2 (haarProb G) := ContinuousMap.toLp 2 (haarProb G) ℂ
      (fourierSynthesis models S (Fz z))
    have hinner : Φ z = ⟪g₂, P₂⟫_ℂ := by
      rw [L2.inner_def]; refine integral_congr_ae ?_
      filter_upwards [hψ_mem2.coeFn_toLp,
        ContinuousMap.coeFn_toLp (E := ℂ) (p := 2) (haarProb G) (𝕜 := ℂ) _] with x hgx hPx
      rw [hgx, hPx, RCLike.inner_apply', starRingEnd_self_apply]
    have hg₂_norm : ‖g₂‖ = Mψ ^ (p / 2) := by
      have hsq : ‖g₂‖ ^ 2 = Mψ ^ p := by
        rw [← hMψ_pow, ← real_inner_self_eq_norm_sq, L2.inner_def,
          show ∫ x, ⟪g₂ x, g₂ x⟫_ℝ ∂haarProb G = ∫ x, ‖g₂ x‖ ^ 2 ∂haarProb G from
            integral_congr_ae (.of_forall fun _ ↦ real_inner_self_eq_norm_sq _)]
        refine integral_congr_ae ?_
        filter_upwards [hψ_mem2.coeFn_toLp] with x hgx
        rw [hgx, RCLike.norm_conj, hψz_norm z hα_pos x, hαz,
          ← Real.rpow_natCast (‖ψ x‖ ^ (p / 2)) 2, ← Real.rpow_mul (norm_nonneg _)]; norm_num
      rw [← Real.sqrt_sq (norm_nonneg g₂), hsq, Real.sqrt_eq_rpow,
        ← Real.rpow_mul hMψ_nonneg]; congr 1; ring
    have hP₂_norm : ‖P₂‖ = MF ^ (p / 2) := by
      have hsq : ‖P₂‖ ^ 2 = MF ^ p := by
        rw [← tsum_hilbertSchmidtNorm_sq_fourierOp h P₂, ← hMF_pow]
        have hcoeff (i : ι) : (models i).fourierOp P₂ = if i ∈ S then Fz z i else 0 := by
          rw [(models i).fourierOp_congr_ae
            (ContinuousMap.coeFn_toLp (E := ℂ) (p := 2) (haarProb G) (𝕜 := ℂ) _)]
          exact fourierOp_fourierSynthesis h S (Fz z) i
        rw [tsum_eq_sum (s := S) fun i hi ↦ by simp [hcoeff i, hi]]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        simp only [hcoeff i, hi, ↓reduceIte]; congr 1
        rw [← schattenOpNorm_two_eq_hilbertSchmidtNorm,
          schattenOpNorm_sum_rankOne_orthonormal 2 (hsv i) (hsw i),
          PiLp.norm_eq_sum (by simp), ENNReal.toReal_ofNat, ← Real.sqrt_eq_rpow,
          Real.sq_sqrt (Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Real.norm_of_nonneg (norm_nonneg _), hcoeff_norm i k z hα_pos, hαz,
          ← Real.rpow_mul (hσ_nonneg i k)]; norm_num
      rw [← Real.sqrt_sq (norm_nonneg P₂), hsq, Real.sqrt_eq_rpow,
        ← Real.rpow_mul hMF_nonneg]; congr 1; ring
    rw [hinner]; exact (norm_inner_le_norm g₂ P₂).trans_eq (by rw [hg₂_norm, hP₂_norm])
  have hθ_strip : (θ : ℂ) ∈ verticalClosedStrip 0 1 := by
    simp only [verticalClosedStrip, Set.mem_preimage, Complex.ofReal_re, Set.mem_Icc]
    exact ⟨hθ0.le, hθ1.le⟩
  have h3 := norm_le_interp_of_mem_verticalClosedStrip'
    (f := Φ) (z := (θ : ℂ)) (a := Mψ ^ p * MF ^ p) (b := Mψ ^ (p / 2) * MF ^ (p / 2))
    zero_lt_one hθ_strip hΦ_diff.diffContOnCl hΦ_bdd hleft hright
  have hΦ_θ : Φ (θ : ℂ) = ∑ i ∈ S, ((models i).dim : ℂ) *
      trEnd (models i) (((models i).fourierOp ψ).adjoint ∘L F i) := by
    rw [← integral_conj_mul_fourierSynthesis models S F
      ((ψ.memLp_of_isFiniteMeasure 1 (haarProb G)).integrable le_rfl)]
    exact integral_congr_ae (.of_forall fun x ↦ by
      dsimp only; rw [hψz_θ x, show Fz (θ : ℂ) = F from funext hFz_θ])
  rw [hΦ_θ] at h3
  have hexp_eq : (Mψ ^ p * MF ^ p) ^ (1 - (((θ : ℂ).re - 0) / (1 - 0))) *
      (Mψ ^ (p / 2) * MF ^ (p / 2)) ^ (((θ : ℂ).re - 0) / (1 - 0)) = Mψ * MF := by
    simp only [Complex.ofReal_re, sub_zero, div_one]
    rw [Real.mul_rpow (Real.rpow_nonneg hMψ_nonneg _) (Real.rpow_nonneg hMF_nonneg _),
      Real.mul_rpow (Real.rpow_nonneg hMψ_nonneg _) (Real.rpow_nonneg hMF_nonneg _),
      ← Real.rpow_mul hMψ_nonneg, ← Real.rpow_mul hMF_nonneg,
      ← Real.rpow_mul hMψ_nonneg, ← Real.rpow_mul hMF_nonneg]
    have hcomb : p * (1 - θ) + p / 2 * θ = 1 := by dsimp only [θ]; field_simp; ring
    have hr {x : ℝ} (hx : 0 ≤ x) : x ^ (p * (1 - θ)) * x ^ (p / 2 * θ) = x := by
      rcases eq_or_lt_of_le hx with rfl | hpos
      · rw [Real.zero_rpow (by nlinarith), zero_mul]
      · rw [← Real.rpow_add hpos, hcomb, Real.rpow_one]
    calc Mψ ^ (p * (1 - θ)) * MF ^ (p * (1 - θ)) * (Mψ ^ (p / 2 * θ) * MF ^ (p / 2 * θ))
        = (Mψ ^ (p * (1 - θ)) * Mψ ^ (p / 2 * θ)) *
            (MF ^ (p * (1 - θ)) * MF ^ (p / 2 * θ)) := by ring
      _ = Mψ * MF := by rw [hr hMψ_nonneg, hr hMF_nonneg]
  exact h3.trans_eq hexp_eq

private lemma norm_sum_trace_adjoint_fourierOp_le
    {ι : Type*} {models : ι → IrrepModel ℂ G} (h : IsIrrepSkeleton models)
    {p : ℝ} (hp1 : 1 < p) (hp2 : p < 2) [Fact (1 ≤ ENNReal.ofReal p)]
    {f : G → ℂ} (hf : Integrable f (haarProb G))
    (hfp : eLpNorm f (ENNReal.ofReal p) (haarProb G) ≠ ∞)
    (S : Finset ι) (F : ∀ i, EndModel (models i)) :
    ‖∑ i ∈ S, ((models i).dim : ℂ) * trEnd (models i) (((models i).fourierOp f).adjoint ∘L F i)‖ ≤
      (eLpNorm f (ENNReal.ofReal p) (haarProb G)).toReal *
        (∑ i ∈ S, ((models i).dim : ℝ) *
          schattenOpNorm (ENNReal.ofReal p) (F i) ^ p) ^ (1 / p) := by
  have hfm := hf.aestronglyMeasurable
  set f' := hfm.mk f
  have hff' : f =ᵐ[haarProb G] f' := hfm.ae_eq_mk
  have hf'i : Integrable f' (haarProb G) := hf.congr hff'
  have hf'm : StronglyMeasurable f' := hfm.stronglyMeasurable_mk
  have hfp' : eLpNorm f' (ENNReal.ofReal p) (haarProb G) < ∞ := by
    rw [← eLpNorm_congr_ae hff']; exact hfp.lt_top
  rw [show (∑ i ∈ S, ((models i).dim : ℂ) *
        trEnd (models i) (((models i).fourierOp f).adjoint ∘L F i)) =
      ∑ i ∈ S, ((models i).dim : ℂ) *
        trEnd (models i) (((models i).fourierOp f').adjoint ∘L F i) from
    Finset.sum_congr rfl fun i _ ↦ by rw [(models i).fourierOp_congr_ae hff'],
    eLpNorm_congr_ae hff']
  set g : ℕ → SimpleFunc G ℂ := fun n ↦
    SimpleFunc.approxOn f' hf'm.measurable (Set.range f' ∪ {0}) 0 (by simp) n
  have hcl : ∀ᵐ x ∂haarProb G, f' x ∈ closure (Set.range f' ∪ {0}) :=
    ae_of_all _ fun x ↦ subset_closure (Or.inl (Set.mem_range_self x))
  have hg1 : Tendsto (fun n ↦ eLpNorm (⇑(g n) - f') 1 (haarProb G)) atTop (𝓝 0) :=
    SimpleFunc.tendsto_approxOn_Lp_eLpNorm hf'm.measurable _ ENNReal.one_ne_top hcl
      (by simpa using (memLp_one_iff_integrable.2 hf'i).eLpNorm_lt_top)
  have hgp : Tendsto (fun n ↦ eLpNorm (⇑(g n) - f') (ENNReal.ofReal p) (haarProb G)) atTop (𝓝 0) :=
    SimpleFunc.tendsto_approxOn_Lp_eLpNorm hf'm.measurable _ ENNReal.ofReal_ne_top hcl
      (by simpa using hfp')
  set MF : ℝ := (∑ i ∈ S, ((models i).dim : ℝ) *
    schattenOpNorm (ENNReal.ofReal p) (F i) ^ p) ^ (1 / p)
  have hMF_nonneg : 0 ≤ MF := Real.rpow_nonneg
    (Finset.sum_nonneg fun i _ ↦ mul_nonneg (Nat.cast_nonneg _)
      (Real.rpow_nonneg (schattenOpNorm_nonneg _ _) _)) _
  have hL_tend : Tendsto (fun n ↦ ‖∑ i ∈ S, ((models i).dim : ℂ) *
      trEnd (models i) (((models i).fourierOp (g n)).adjoint ∘L F i)‖) atTop
      (𝓝 ‖∑ i ∈ S, ((models i).dim : ℂ) *
        trEnd (models i) (((models i).fourierOp f').adjoint ∘L F i)‖) := by
    refine (continuous_norm.tendsto _).comp
      (tendsto_finsetSum S fun i _ ↦ tendsto_const_nhds.mul ?_)
    have hfour : Tendsto (fun n ↦ (models i).fourierOp (g n)) atTop
        (𝓝 ((models i).fourierOp f')) := by
      rw [Metric.tendsto_nhds]; intro ε hε
      filter_upwards [(tendsto_order.mp hg1).2 (ENNReal.ofReal (ε / 2))
        (ENNReal.ofReal_pos.mpr (half_pos hε))] with n hn
      rw [dist_eq_norm, ← (models i).fourierOp_sub
        (((g n).memLp_of_isFiniteMeasure 1 (haarProb G)).integrable le_rfl) hf'i]
      have hre : ‖(models i).fourierOp (⇑(g n) - f')‖ ≤ ε / 2 := by
        simpa [toReal_eNorm, ENNReal.toReal_ofReal (half_pos hε).le] using
          ENNReal.toReal_mono ENNReal.ofReal_ne_top (((models i).enorm_fourierOp_le _).trans hn.le)
      linarith
    have hcont_tr : Continuous fun T : EndModel (models i) ↦ trEnd (models i) (T.adjoint ∘L F i) :=
      (((traceCLM ℂ (EuclideanSpace ℂ (Fin (models i).dim))).continuous.comp
        ((ContinuousLinearMap.adjoint (𝕜 := ℂ) (E := EuclideanSpace ℂ (Fin (models i).dim))
          (F := EuclideanSpace ℂ (Fin (models i).dim))).continuous.clm_comp
          continuous_const)).congr fun _ ↦ traceCLM_apply _)
    exact (hcont_tr.tendsto _).comp hfour
  have hR_tend : Tendsto (fun n ↦ ((eLpNorm f' (ENNReal.ofReal p) (haarProb G)).toReal +
      (eLpNorm (⇑(g n) - f') (ENNReal.ofReal p) (haarProb G)).toReal) * MF) atTop
      (𝓝 ((eLpNorm f' (ENNReal.ofReal p) (haarProb G)).toReal * MF)) := by
    have hto0 : Tendsto (fun n ↦ (eLpNorm (⇑(g n) - f') (ENNReal.ofReal p) (haarProb G)).toReal)
        atTop (𝓝 0) :=
      ((ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hgp).trans (by simp)
    simpa using (tendsto_const_nhds.add hto0).mul_const MF
  refine le_of_tendsto_of_tendsto hL_tend hR_tend (Eventually.of_forall fun n ↦ ?_)
  refine (norm_sum_trace_adjoint_fourierOp_simpleFunc_le h hp1 hp2 (g n) S F).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ hMF_nonneg
  have htri : eLpNorm (g n) (ENNReal.ofReal p) (haarProb G) ≤
      eLpNorm f' (ENNReal.ofReal p) (haarProb G) +
        eLpNorm (⇑(g n) - f') (ENNReal.ofReal p) (haarProb G) := by
    calc eLpNorm (g n) (ENNReal.ofReal p) (haarProb G)
        = eLpNorm (f' + (⇑(g n) - f')) (ENNReal.ofReal p) (haarProb G) := by rw [add_sub_cancel]
      _ ≤ _ := eLpNorm_add_le Fact.out
  have hf'_mem : MemLp f' (ENNReal.ofReal p) (haarProb G) := memLp_iff.mpr hfp'
  have hgn_ne : eLpNorm (⇑(g n) - f') (ENNReal.ofReal p) (haarProb G) ≠ ∞ :=
    (((g n).memLp_of_isFiniteMeasure _ (haarProb G)).sub hf'_mem).eLpNorm_lt_top.ne
  exact (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfp'.ne, hgn_ne⟩) htri).trans_eq
    (ENNReal.toReal_add hfp'.ne hgn_ne)

/-- **Kunze's noncommutative Hausdorff–Young inequality** on compact groups. -/
theorem schattenFamilyENorm_fourierOp_le_eLpNorm {ι : Type*} {models : ι → IrrepModel ℂ G}
    (h : IsIrrepSkeleton models) {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hp2 : p ≤ 2) (hpq : p.HolderConjugate q) {f : G → ℂ} (hf : Integrable f (haarProb G)) :
    schattenFamilyENorm models q (fun i ↦ (models i).fourierOp f) ≤ eLpNorm f p (haarProb G) := by
  have _ : p.HolderConjugate q := hpq
  rcases eq_or_lt_of_le (Fact.out : (1 : ℝ≥0∞) ≤ p) with rfl | hp1
  · have hq_top : q = ∞ := ENNReal.HolderConjugate.unique 1 q ∞
    subst hq_top; rw [schattenFamilyENorm_top]
    exact iSup_le fun i ↦ by simpa [ofReal_norm] using (models i).enorm_fourierOp_le f
  · rcases eq_or_lt_of_le hp2 with rfl | hp2_lt
    · have hq2 : q = 2 := ENNReal.HolderConjugate.unique 2 q 2
      subst hq2
      rcases eq_or_ne (eLpNorm f 2 (haarProb G)) ∞ with htop | hfin
      · rw [htop]; exact le_top
      · have hmem : MemLp f 2 (haarProb G) := memLp_iff.mpr hfin.lt_top
        let f₂ : Lp ℂ 2 (haarProb G) := hmem.toLp f
        have hcoe : (f₂ : G → ℂ) =ᵐ[haarProb G] f := hmem.coeFn_toLp
        rw [show (fun i : ι ↦ (models i).fourierOp f) = fun i ↦ (models i).fourierOp f₂ from
            funext fun i ↦ ((models i).fourierOp_congr_ae hcoe).symm,
          schattenFamilyENorm_two_fourierOp h f₂, eLpNorm_congr_ae hcoe]
    · rcases eq_or_ne (eLpNorm f p (haarProb G)) ∞ with htop | hfin
      · rw [htop]; exact le_top
      have hp_ne_top : p ≠ ∞ := (hp2.trans_lt ENNReal.ofNat_lt_top).ne
      have hq_ne_top : q ≠ ∞ := by
        rintro rfl; have _ : ∞.HolderConjugate p := hpq.symm
        exact hp1.ne (ENNReal.HolderConjugate.unique ∞ p 1).symm
      have hpq_r := ENNReal.HolderConjugate.toReal_of_ne_top hp_ne_top hq_ne_top
      have hp1_r : 1 < p.toReal := hpq_r.lt
      have hp2_r : p.toReal < 2 := by
        simpa [ENNReal.toReal_ofNat] using (ENNReal.toReal_lt_toReal hp_ne_top
          (by simp : (2 : ℝ≥0∞) ≠ ∞)).mpr hp2_lt
      have hp0_r : 0 < p.toReal := zero_lt_one.trans hp1_r
      have hq0_r : 0 < q.toReal := hpq_r.symm.pos
      have hp_ofReal : ENNReal.ofReal p.toReal = p := ENNReal.ofReal_toReal hp_ne_top
      have _ : Fact (1 ≤ ENNReal.ofReal p.toReal) := ⟨by rw [hp_ofReal]; exact Fact.out⟩
      have hfin_ofReal : eLpNorm f (ENNReal.ofReal p.toReal) (haarProb G) ≠ ∞ := by rwa [hp_ofReal]
      rw [schattenFamilyENorm_of_ne_top models hq_ne_top,
        ← ENNReal.rpow_le_rpow_iff hq0_r, ← ENNReal.rpow_mul, one_div_mul_cancel hq0_r.ne',
        ENNReal.rpow_one, tsum_eq_iSup_sum]
      refine iSup_le fun S ↦ ?_
      choose fv fw hfv hfw hfour_svd using fun i : ι ↦
        exists_orthonormal_eq_sum_singularValues_smul_rankOne_clm ((models i).fourierOp f)
      let s (i : ι) (k : Fin (models i).dim) : ℝ :=
        ((models i).fourierOp f).toLinearMap.singularValues k
      have hs_nonneg (i : ι) (k : Fin (models i).dim) : 0 ≤ s i k :=
        ((models i).fourierOp f).toLinearMap.singularValues_nonneg k
      let F (i : ι) : EndModel (models i) :=
        ∑ k : Fin (models i).dim,
          ((s i k ^ (q.toReal - 1) : ℝ) : ℂ) • InnerProductSpace.rankOne ℂ (fw i k) (fv i k)
      have hsch_q (i : ι) :
          schattenOpNorm q ((models i).fourierOp f) ^ q.toReal =
            ∑ k : Fin (models i).dim, s i k ^ q.toReal := by
        rw [hfour_svd i, schattenOpNorm_sum_rankOne_orthonormal q (hfv i) (hfw i),
          PiLp.norm_eq_sum hq0_r,
          ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
          one_div_mul_cancel hq0_r.ne', Real.rpow_one]
        exact Finset.sum_congr rfl fun k _ ↦ by simp [s, Real.norm_of_nonneg (hs_nonneg i k)]
      have hsch_p (i : ι) :
          schattenOpNorm (ENNReal.ofReal p.toReal) (F i) ^ p.toReal =
            ∑ k : Fin (models i).dim, s i k ^ q.toReal := by
        rw [schattenOpNorm_sum_rankOne_orthonormal (ENNReal.ofReal p.toReal) (hfv i) (hfw i),
          PiLp.norm_eq_sum (by rw [ENNReal.toReal_ofReal hp0_r.le]; exact hp0_r),
          ENNReal.toReal_ofReal hp0_r.le,
          ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
          one_div_mul_cancel hp0_r.ne', Real.rpow_one]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hnon : 0 ≤ s i k ^ (q.toReal - 1) := Real.rpow_nonneg (hs_nonneg i k) _
        rw [norm_norm, Complex.norm_real, Real.norm_of_nonneg hnon,
          ← Real.rpow_mul (hs_nonneg i k), hpq_r.symm.sub_one_mul_conj]
      have htr_i (i : ι) : trEnd (models i) (((models i).fourierOp f).adjoint ∘L F i) =
          ((∑ k : Fin (models i).dim, s i k ^ q.toReal : ℝ) : ℂ) := by
        let bv : OrthonormalBasis (Fin (models i).dim) ℂ (EuclideanSpace ℂ (Fin (models i).dim)) :=
          OrthonormalBasis.mk (hfv i)
            ((hfv i).linearIndependent.span_eq_top_of_card_eq_finrank'
              ((Fintype.card_fin _).trans finrank_euclideanSpace_fin.symm)).ge
        rw [LinearMap.trace_eq_sum_inner _ bv, Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        change ⟪bv k, ((models i).fourierOp f).adjoint (F i (bv k))⟫_ℂ = _
        have hbv : bv k = fv i k := by simp [bv]
        rw [hbv, ContinuousLinearMap.adjoint_inner_right]
        have hAk : (models i).fourierOp f (fv i k) = (s i k : ℂ) • fw i k := by
          rw [hfour_svd i, sum_apply, Finset.sum_eq_single k]
          · simp [InnerProductSpace.rankOne_apply, inner_self_eq_norm_sq_to_K, (hfv i).1 k, s]
          · intro j _ hjk; simp [InnerProductSpace.rankOne_apply, (hfv i).2 hjk]
          · intro hnot; exact (hnot (Finset.mem_univ _)).elim
        have hFk : F i (fv i k) = ((s i k ^ (q.toReal - 1) : ℝ) : ℂ) • fw i k := by
          rw [sum_apply, Finset.sum_eq_single k]
          · simp [InnerProductSpace.rankOne_apply, inner_self_eq_norm_sq_to_K, (hfv i).1 k]
          · intro j _ hjk; simp [InnerProductSpace.rankOne_apply, (hfv i).2 hjk]
          · intro hnot; exact (hnot (Finset.mem_univ _)).elim
        have hfw1 : ⟪fw i k, fw i k⟫_ℂ = 1 := by simp [inner_self_eq_norm_sq_to_K, (hfw i).1 k]
        rw [hAk, hFk, inner_smul_left, inner_smul_right, hfw1, mul_one,
          Complex.conj_ofReal, ← Complex.ofReal_mul]
        congr 1
        rcases eq_or_lt_of_le (hs_nonneg i k) with h0 | hpos
        · rw [← h0, zero_mul, Real.zero_rpow hq0_r.ne']
        · calc s i k * s i k ^ (q.toReal - 1)
              = s i k ^ (1 : ℝ) * s i k ^ (q.toReal - 1) := by rw [Real.rpow_one]
            _ = s i k ^ q.toReal := by rw [← Real.rpow_add hpos, add_sub_cancel]
      set R : ℝ := ∑ i ∈ S, ((models i).dim : ℝ) *
        schattenOpNorm q ((models i).fourierOp f) ^ q.toReal
      have hR_nonneg : 0 ≤ R := Finset.sum_nonneg fun i _ ↦
        mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (schattenOpNorm_nonneg q _) _)
      have hR_eq :
          R = ∑ i ∈ S, ((models i).dim : ℝ) * (∑ k : Fin (models i).dim, s i k ^ q.toReal) :=
        Finset.sum_congr rfl fun i _ ↦ by rw [hsch_q i]
      have hkey := norm_sum_trace_adjoint_fourierOp_le h hp1_r hp2_r hf hfin_ofReal S F
      rw [show (∑ i ∈ S, ((models i).dim : ℂ) *
            trEnd (models i) (((models i).fourierOp f).adjoint ∘L F i)) = (R : ℂ) from by
          rw [hR_eq, Complex.ofReal_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by
            rw [htr_i i, Complex.ofReal_mul, Complex.ofReal_natCast],
        Complex.norm_real, Real.norm_of_nonneg hR_nonneg,
        show (∑ i ∈ S, ((models i).dim : ℝ) *
            schattenOpNorm (ENNReal.ofReal p.toReal) (F i) ^ p.toReal) = R from by
          rw [hR_eq]; exact Finset.sum_congr rfl fun i _ ↦ by rw [hsch_p i],
        hp_ofReal] at hkey
      have hR_le : R ≤ (eLpNorm f p (haarProb G)).toReal ^ q.toReal := by
        rcases eq_or_lt_of_le hR_nonneg with hR0 | hR_pos
        · rw [← hR0]; exact Real.rpow_nonneg ENNReal.toReal_nonneg _
        · have hR_split : R ^ (1 / q.toReal) * R ^ (1 / p.toReal) = R := by
            rw [← Real.rpow_add hR_pos, one_div, one_div, add_comm, hpq_r.inv_add_inv_eq_one,
              Real.rpow_one]
          have hdiv : R ^ (1 / q.toReal) ≤ (eLpNorm f p (haarProb G)).toReal :=
            le_of_mul_le_mul_right (hR_split.trans_le hkey) (Real.rpow_pos_of_pos hR_pos _)
          calc R = (R ^ (1 / q.toReal)) ^ q.toReal := by
                rw [← Real.rpow_mul hR_pos.le, one_div_mul_cancel hq0_r.ne', Real.rpow_one]
            _ ≤ (eLpNorm f p (haarProb G)).toReal ^ q.toReal :=
                Real.rpow_le_rpow (Real.rpow_nonneg hR_pos.le _) hdiv hq0_r.le
      have hsum_en : ∑ i ∈ S, ((models i).dim : ℝ≥0∞) *
          ENNReal.ofReal (schattenOpNorm q ((models i).fourierOp f)) ^ q.toReal =
          ENNReal.ofReal R := by
        rw [ENNReal.ofReal_sum_of_nonneg fun i _ ↦
          mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (schattenOpNorm_nonneg q _) _)]
        exact Finset.sum_congr rfl fun i _ ↦ by
          rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
            ENNReal.ofReal_rpow_of_nonneg (schattenOpNorm_nonneg q _) hq0_r.le]
      rw [hsum_en, ← ENNReal.ofReal_toReal hfin,
        ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hq0_r.le]
      exact ENNReal.ofReal_le_ofReal hR_le

/-- **`Lp` specialization of Kunze's noncommutative Hausdorff–Young inequality.** -/
theorem schattenFamilyENorm_fourierOp_le_of_lp {ι : Type*} {models : ι → IrrepModel ℂ G}
    (h : IsIrrepSkeleton models) {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hp2 : p ≤ 2) (hpq : p.HolderConjugate q) (f : Lp ℂ p (haarProb G)) :
    schattenFamilyENorm models q (fun i ↦ (models i).fourierOp f) ≤ eLpNorm f p (haarProb G) :=
  schattenFamilyENorm_fourierOp_le_eLpNorm h hp2 hpq ((Lp.memLp f).integrable Fact.out)

/-- **Canonical `IrrepClass` specialization of Kunze's noncommutative Hausdorff–Young
inequality.** -/
theorem schattenFamilyENorm_irrepClass_fourierOp_le_eLpNorm {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hp2 : p ≤ 2) (hpq : p.HolderConjugate q)
    {f : G → ℂ} (hf : Integrable f (haarProb G)) :
    schattenFamilyENorm (IrrepClass.model (𝕜 := ℂ) (G := G)) q
        (fun π ↦ (IrrepClass.model π).fourierOp f) ≤ eLpNorm f p (haarProb G) :=
  schattenFamilyENorm_fourierOp_le_eLpNorm (isIrrepSkeleton_model ℂ G) hp2 hpq hf

private lemma eLpNorm_top_le_schattenFamilyENorm_one_fourierOp
    {ι : Type*} {models : ι → IrrepModel ℂ G} (h : IsIrrepSkeleton models)
    (f : Lp ℂ ∞ (haarProb G))
    (hfin : schattenFamilyENorm models 1 (fun i ↦ (models i).fourierOp f) ≠ ∞) :
    eLpNorm f ∞ (haarProb G) ≤ schattenFamilyENorm models 1 (fun i ↦ (models i).fourierOp f) := by
  have hsum1 : Summable fun i : ι ↦
      ((models i).dim : ℝ) * schattenOpNorm 1 ((models i).fourierOp f) := by
    simpa [ENNReal.toReal_one, Real.rpow_one] using
      (schattenFamilyENorm_lt_top_iff models ENNReal.one_ne_top
        (fun i ↦ (models i).fourierOp f)).mp hfin.lt_top
  let term (i : ι) : C(G, ℂ) :=
    { toFun := fun x ↦ ((models i).dim : ℂ) *
        trEnd (models i) ((models i).rep x ∘L (models i).fourierOp f)
      continuous_toFun := continuous_const.mul (((traceCLM ℂ _).continuous.comp
        ((models i).continuous_rep.clm_comp continuous_const)).congr fun _ ↦ traceCLM_apply _) }
  have hterm_norm (i : ι) : ‖term i‖ ≤
      ((models i).dim : ℝ) * schattenOpNorm 1 ((models i).fourierOp f) := by
    rw [ContinuousMap.norm_le _ (mul_nonneg (Nat.cast_nonneg _) (schattenOpNorm_nonneg 1 _))]
    intro x
    change ‖((models i).dim : ℂ) *
      trEnd (models i) ((models i).rep x ∘L (models i).fourierOp f)‖ ≤ _
    rw [norm_mul, Complex.norm_natCast]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    rw [show (models i).rep x = ((models i).rep x⁻¹).adjoint by
      rw [(models i).isUnitary.adjoint_eq_inv, inv_inv]]
    have htr := norm_trace_adjoint_comp_le_schattenOpNorm_mul ENNReal.HolderConjugate.one_top
      ((models i).rep x⁻¹) ((models i).fourierOp f)
    rw [schattenOpNorm_top_eq_norm] at htr
    exact htr.trans (by
      have hle1 := (models i).isUnitary.norm_le_one x⁻¹
      nlinarith [schattenOpNorm_nonneg 1 ((models i).fourierOp f)])
  have hsum_norm : Summable fun i : ι ↦ ‖term i‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_norm hsum1
  have hsum_term : Summable term := Summable.of_norm_bounded hsum1 hterm_norm
  let gC : C(G, ℂ) := ∑' i : ι, term i
  have hgC_norm : ‖gC‖ ≤ ∑' i : ι, ((models i).dim : ℝ) *
      schattenOpNorm 1 ((models i).fourierOp f) :=
    (norm_tsum_le_tsum_norm hsum_norm).trans (hsum_norm.tsum_le_tsum hterm_norm hsum1)
  have hgC_four (i₀ : ι) : (models i₀).fourierOp gC = (models i₀).fourierOp f := by
    classical
    let L : C(G, ℂ) →L[ℂ] EndModel (models i₀) :=
      LinearMap.mkContinuous
        { toFun φ := (models i₀).fourierOp φ
          map_add' φ₁ φ₂ := (models i₀).fourierOp_add (integrable_continuousMap G φ₁)
            (integrable_continuousMap G φ₂)
          map_smul' c φ := (models i₀).fourierOp_smul c φ }
        1 fun φ ↦ by
          dsimp only [LinearMap.coe_mk, AddHom.coe_mk]; rw [one_mul]
          refine ((models i₀).norm_fourierOp_le φ).trans ?_
          simpa using integral_mono (integrable_continuousMap G φ).norm (integrable_const _)
            fun x ↦ φ.norm_coe_le_norm x
    have hhas : HasSum (fun i : ι ↦ (models i₀).fourierOp (term i)) ((models i₀).fourierOp gC) :=
      hsum_term.hasSum.map L L.continuous
    have hterm_four (i : ι) : (models i₀).fourierOp (term i) =
        if i = i₀ then (models i₀).fourierOp f else 0 := by
      have hsyn : (term i : G → ℂ) =
          fourierSynthesis models {i} (fun j ↦ (models j).fourierOp f) :=
        funext fun x ↦ by simp [term, fourierSynthesis_apply]
      rw [hsyn, fourierOp_fourierSynthesis h {i} (fun j ↦ (models j).fourierOp f) i₀]
      simp [eq_comm]
    exact hhas.unique (by
      rw [show (fun i : ι ↦ (models i₀).fourierOp (term i)) = _ from funext hterm_four]
      exact hasSum_ite_eq i₀ ((models i₀).fourierOp f))
  have hae : (f : G → ℂ) =ᵐ[haarProb G] gC := by
    have hsub_zero : ∀ i : ι, (models i).fourierOp ((f : G → ℂ) - (gC : G → ℂ)) = 0 := fun i ↦ by
      rw [(models i).fourierOp_sub ((Lp.memLp f).integrable Fact.out)
        (integrable_continuousMap G gC), hgC_four i, sub_self]
    filter_upwards [ae_eq_zero_of_fourierOp_eq_zero h
      (((Lp.memLp f).integrable Fact.out).sub (integrable_continuousMap G gC)) hsub_zero]
      with x hx
    exact sub_eq_zero.mp hx
  rw [eLpNorm_congr_ae hae, eLpNorm_exponent_top gC.continuous.aestronglyMeasurable,
    schattenFamilyENorm_of_ne_top models ENNReal.one_ne_top]
  simp only [ENNReal.toReal_one, ENNReal.rpow_one, one_div_one]
  calc eLpNormEssSup (gC : G → ℂ) (haarProb G)
      ≤ ENNReal.ofReal ‖gC‖ := by
        rw [eLpNormEssSup_eq_essSup_eNorm]
        exact essSup_le_of_ae_le _ (ae_of_all _ fun x ↦ by
          dsimp only; rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (gC.norm_coe_le_norm x))
    _ ≤ ENNReal.ofReal (∑' i : ι, ((models i).dim : ℝ) *
          schattenOpNorm 1 ((models i).fourierOp f)) := ENNReal.ofReal_le_ofReal hgC_norm
    _ = ∑' i : ι, ((models i).dim : ℝ≥0∞) *
          ENNReal.ofReal (schattenOpNorm 1 ((models i).fourierOp f)) := by
        rw [ENNReal.ofReal_tsum_of_nonneg
          (fun i ↦ mul_nonneg (Nat.cast_nonneg _) (schattenOpNorm_nonneg 1 _)) hsum1]
        exact tsum_congr fun i ↦ by
          rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]

/-- **Dual noncommutative Hausdorff–Young inequality** on compact groups. -/
theorem eLpNorm_le_schattenFamilyENorm_fourierOp {ι : Type*} {models : ι → IrrepModel ℂ G}
    (h : IsIrrepSkeleton models) {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hp2 : p ≤ 2) (hpq : p.HolderConjugate q) (f : Lp ℂ q (haarProb G)) :
    eLpNorm f q (haarProb G) ≤ schattenFamilyENorm models p (fun i ↦ (models i).fourierOp f) := by
  have _ : p.HolderConjugate q := hpq
  rcases eq_or_ne (schattenFamilyENorm models p (fun i ↦ (models i).fourierOp f)) ∞ with
    htop | hfin
  · rw [htop]; exact le_top
  have h2q : (2 : ℝ≥0∞) ≤ q := by
    by_contra hlt; push Not at hlt
    have hq_ne : q ≠ ∞ := (hlt.trans ENNReal.ofNat_lt_top).ne
    have hp_ne : p ≠ ∞ := (hp2.trans_lt ENNReal.ofNat_lt_top).ne
    have hpq_r := ENNReal.HolderConjugate.toReal_of_ne_top hp_ne hq_ne
    have hp2_r : p.toReal ≤ 2 := by
      simpa [ENNReal.toReal_ofNat] using ENNReal.toReal_mono (by simp : (2 : ℝ≥0∞) ≠ ∞) hp2
    have hq2_r : q.toReal < 2 := by
      simpa [ENNReal.toReal_ofNat] using
        (ENNReal.toReal_lt_toReal hq_ne (by simp : (2 : ℝ≥0∞) ≠ ∞)).mpr hlt
    have h1 : (2 : ℝ)⁻¹ ≤ p.toReal⁻¹ := inv_anti₀ hpq_r.pos hp2_r
    have h2 : (2 : ℝ)⁻¹ < q.toReal⁻¹ := inv_strictAnti₀ hpq_r.symm.pos hq2_r
    linarith [hpq_r.inv_add_inv_eq_one]
  rcases eq_or_lt_of_le (Fact.out : (1 : ℝ≥0∞) ≤ p) with rfl | hp1
  · have hq_top : q = ∞ := ENNReal.HolderConjugate.unique 1 q ∞
    subst hq_top; exact eLpNorm_top_le_schattenFamilyENorm_one_fourierOp h f hfin
  · rcases eq_or_lt_of_le hp2 with rfl | hp2_lt
    · have hq2 : q = 2 := ENNReal.HolderConjugate.unique 2 q 2
      subst hq2; exact (schattenFamilyENorm_two_fourierOp h f).ge
    · have hp_ne_top : p ≠ ∞ := (hp2.trans_lt ENNReal.ofNat_lt_top).ne
      have hq_ne_top : q ≠ ∞ := by
        rintro rfl; have _ : ∞.HolderConjugate p := hpq.symm
        exact hp1.ne (ENNReal.HolderConjugate.unique ∞ p 1).symm
      have hpq_r := ENNReal.HolderConjugate.toReal_of_ne_top hp_ne_top hq_ne_top
      have hp0_r : 0 < p.toReal := hpq_r.pos
      have hq0_r : 0 < q.toReal := hpq_r.symm.pos
      have hq2_r : 2 < q.toReal := by
        have hp2_r : p.toReal < 2 := by
          simpa [ENNReal.toReal_ofNat] using
            (ENNReal.toReal_lt_toReal hp_ne_top (by simp : (2 : ℝ≥0∞) ≠ ∞)).mpr hp2_lt
        have h1 : (2 : ℝ)⁻¹ < p.toReal⁻¹ := inv_strictAnti₀ hp0_r hp2_r
        have h2 : q.toReal⁻¹ < (2 : ℝ)⁻¹ := by linarith [hpq_r.inv_add_inv_eq_one]
        exact (inv_lt_inv₀ hq0_r zero_lt_two).mp h2
      have hf2_mem : MemLp (f : G → ℂ) 2 (haarProb G) := (Lp.memLp f).mono_exponent h2q
      let f₂ : Lp ℂ 2 (haarProb G) := hf2_mem.toLp (f : G → ℂ)
      have hf2_coe : (f₂ : G → ℂ) =ᵐ[haarProb G] f := hf2_mem.coeFn_toLp
      let gN (N : ℕ) (x : G) : ℂ :=
        if ‖f x‖ ≤ (N : ℝ) then ((‖f x‖ ^ (q.toReal - 2) : ℝ) : ℂ) * f x else 0
      have hgN_meas (N : ℕ) : AEStronglyMeasurable (gN N) (haarProb G) := by
        have hset : MeasurableSet {x : G | ‖f x‖ ≤ (N : ℝ)} :=
          measurableSet_le (Lp.stronglyMeasurable f).measurable.norm measurable_const
        have hfn : Measurable (fun x : G ↦ ((‖f x‖ ^ (q.toReal - 2) : ℝ) : ℂ) * f x) :=
          (Complex.continuous_ofReal.measurable.comp
            ((Lp.stronglyMeasurable f).measurable.norm.pow_const _)).mul
            (Lp.stronglyMeasurable f).measurable
        exact (hfn.aestronglyMeasurable.indicator hset).congr (.of_forall fun x ↦ by
          by_cases hx : ‖f x‖ ≤ (N : ℝ) <;> simp [gN, Set.indicator, hx])
      have hgN_norm (N : ℕ) (x : G) :
          ‖gN N x‖ = if ‖f x‖ ≤ (N : ℝ) then ‖f x‖ ^ (q.toReal - 1) else 0 := by
        dsimp only [gN]; split_ifs with hx
        · rw [norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
          rcases eq_or_lt_of_le (norm_nonneg (f x)) with h0 | hpos
          · rw [← h0, mul_zero, Real.zero_rpow (by linarith)]
          · rw [show ‖f x‖ ^ (q.toReal - 2) * ‖f x‖ = ‖f x‖ ^ (q.toReal - 2) * ‖f x‖ ^ (1 : ℝ) by
              rw [Real.rpow_one], ← Real.rpow_add hpos]; congr 1; ring
        · simp
      have hgN_mem2 (N : ℕ) : MemLp (gN N) 2 (haarProb G) :=
        MemLp.of_bound (hgN_meas N) ((N : ℝ) ^ (q.toReal - 1)) (.of_forall fun x ↦ by
          rw [hgN_norm N x]; split_ifs with hx
          · exact Real.rpow_le_rpow (norm_nonneg _) hx (by linarith)
          · exact Real.rpow_nonneg (Nat.cast_nonneg N) _)
      have hgN_le_p (N : ℕ) :
          eLpNorm (gN N) p (haarProb G) ≤ eLpNorm f q (haarProb G) ^ (q.toReal - 1) := by
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (zero_lt_one.trans_le Fact.out).ne' hp_ne_top
            (hgN_meas N),
          eLpNorm_eq_lintegral_rpow_eNorm_toReal (zero_lt_one.trans_le Fact.out).ne' hq_ne_top
            (Lp.aestronglyMeasurable f),
          ← ENNReal.rpow_mul, one_div_mul_eq_div,
          show (q.toReal - 1) / q.toReal = 1 / p.toReal from by
            rw [sub_div, div_self hq0_r.ne', one_div, one_div]; linarith [hpq_r.inv_add_inv_eq_one]]
        refine ENNReal.rpow_le_rpow (lintegral_mono fun x ↦ ?_) (one_div_nonneg.mpr hp0_r.le)
        dsimp only; rw [← ofReal_norm (gN N x), hgN_norm N x]; split_ifs
        · rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by linarith),
            ← ENNReal.rpow_mul, hpq_r.symm.sub_one_mul_conj, ofReal_norm]
        · rw [ENNReal.ofReal_zero, ENNReal.zero_rpow_of_pos hp0_r]; exact bot_le
      have htrunc (N : ℕ) :
          ∫⁻ x, (if ‖f x‖ ≤ (N : ℝ) then ‖f x‖ₑ ^ q.toReal else 0) ∂haarProb G ≤
            eLpNorm f q (haarProb G) ^ (q.toReal - 1) *
              schattenFamilyENorm models p (fun i ↦ (models i).fourierOp f) := by
        let g₂ : Lp ℂ 2 (haarProb G) := (hgN_mem2 N).toLp (gN N)
        have hparseval := tsum_trace_adjoint_fourierOp h g₂ f₂
        have hinner_val : ⟪g₂, f₂⟫_ℂ =
            ((∫ x, (if ‖f x‖ ≤ (N : ℝ) then ‖f x‖ ^ q.toReal else 0) ∂haarProb G : ℝ) : ℂ) := by
          rw [L2.inner_def]
          refine (integral_congr_ae ?_).trans
            (integral_ofReal (f := fun x ↦ if ‖f x‖ ≤ (N : ℝ) then ‖f x‖ ^ q.toReal else 0))
          filter_upwards [(hgN_mem2 N).coeFn_toLp, hf2_coe] with x hgx hfx
          rw [hgx, hfx, RCLike.inner_apply']; dsimp only [gN]; split_ifs with hx
          · rw [map_mul, Complex.conj_ofReal, mul_assoc, ← Complex.normSq_eq_conj_mul_self,
              Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul]
            congr 1
            rcases eq_or_lt_of_le (norm_nonneg (f x)) with h0 | hpos
            · rw [← h0, zero_pow two_ne_zero, mul_zero, Real.zero_rpow hq0_r.ne']; simp
            · rw [← Real.rpow_natCast ‖f x‖ 2, ← Real.rpow_add hpos]; congr 1; ring
          · simp
        have htsum_le : ‖⟪g₂, f₂⟫_ℂ‖ₑ ≤
            schattenFamilyENorm models q (fun i ↦ (models i).fourierOp g₂) *
              schattenFamilyENorm models p (fun i ↦ (models i).fourierOp f₂) := by
          rw [← hparseval]
          have hnorm_le : ‖∑' i : ι, ((models i).dim : ℂ) *
              trEnd (models i) (((models i).fourierOp g₂).adjoint ∘L (models i).fourierOp f₂)‖ₑ ≤
              ∑' i : ι, ((models i).dim : ℝ≥0∞) *
                (ENNReal.ofReal (schattenOpNorm q ((models i).fourierOp g₂)) *
                  ENNReal.ofReal (schattenOpNorm p ((models i).fourierOp f₂))) :=
            eNorm_tsum_le_tsum_eNorm.trans (tsum_le_tsum fun i ↦ by
              dsimp only
              rw [← ofReal_norm, norm_mul, Complex.norm_natCast,
                ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
                ← ENNReal.ofReal_mul (schattenOpNorm_nonneg q _)]
              gcongr; exact norm_trace_adjoint_comp_le_schattenOpNorm_mul hpq _ _)
          refine hnorm_le.trans ?_
          rw [schattenFamilyENorm_of_ne_top models hq_ne_top,
            schattenFamilyENorm_of_ne_top models hp_ne_top]
          let wq : ι → ℝ≥0∞ := fun i ↦ ((models i).dim : ℝ≥0∞) ^ (1 / q.toReal)
          let wp : ι → ℝ≥0∞ := fun i ↦ ((models i).dim : ℝ≥0∞) ^ (1 / p.toReal)
          have hsplit (i : ι) : ((models i).dim : ℝ≥0∞) = wq i * wp i := by
            dsimp only [wq, wp]
            rw [← ENNReal.rpow_add_of_nonneg _ _ (one_div_nonneg.mpr hq0_r.le)
                (one_div_nonneg.mpr hp0_r.le),
              one_div, one_div, add_comm, hpq_r.inv_add_inv_eq_one, ENNReal.rpow_one]
          rw [show (∑' i : ι, ((models i).dim : ℝ≥0∞) *
                (ENNReal.ofReal (schattenOpNorm q ((models i).fourierOp g₂)) *
                  ENNReal.ofReal (schattenOpNorm p ((models i).fourierOp f₂)))) =
              ∑' i : ι, (wq i * ENNReal.ofReal (schattenOpNorm q ((models i).fourierOp g₂))) *
                (wp i * ENNReal.ofReal (schattenOpNorm p ((models i).fourierOp f₂))) from
            tsum_congr fun i ↦ by rw [hsplit i]; ring]
          refine (ENNReal.inner_le_Lp_mul_Lq_tsum _ _ hpq_r.symm).trans_eq ?_
          congr 1 <;> congr 1
          · exact tsum_congr fun i ↦ by
              rw [ENNReal.mul_rpow_of_nonneg _ _ hq0_r.le, ← ENNReal.rpow_mul,
                one_div_mul_cancel hq0_r.ne', ENNReal.rpow_one]
          · exact tsum_congr fun i ↦ by
              rw [ENNReal.mul_rpow_of_nonneg _ _ hp0_r.le, ← ENNReal.rpow_mul,
                one_div_mul_cancel hp0_r.ne', ENNReal.rpow_one]
        have hlhs : ∫⁻ x, (if ‖f x‖ ≤ (N : ℝ) then ‖f x‖ₑ ^ q.toReal else 0) ∂haarProb G =
            ‖⟪g₂, f₂⟫_ℂ‖ₑ := by
          have hnon (x : G) : 0 ≤ if ‖f x‖ ≤ (N : ℝ) then ‖f x‖ ^ q.toReal else 0 := by
            split_ifs
            · exact Real.rpow_nonneg (norm_nonneg _) _
            · exact le_rfl
          have hint_t : Integrable (fun x ↦ if ‖f x‖ ≤ (N : ℝ) then ‖f x‖ ^ q.toReal else 0)
              (haarProb G) := by
            have hset : MeasurableSet {x : G | ‖f x‖ ≤ (N : ℝ)} :=
              measurableSet_le (Lp.stronglyMeasurable f).measurable.norm measurable_const
            have hae_m : AEStronglyMeasurable
                (fun x ↦ if ‖f x‖ ≤ (N : ℝ) then ‖f x‖ ^ q.toReal else 0) (haarProb G) :=
              ((((Lp.stronglyMeasurable f).measurable.norm.pow_const
                q.toReal).aestronglyMeasurable).indicator hset).congr
                (.of_forall fun x ↦ by by_cases hx : ‖f x‖ ≤ (N : ℝ) <;> simp [Set.indicator, hx])
            exact Integrable.of_bound hae_m ((N : ℝ) ^ q.toReal) (.of_forall fun x ↦ by
              rw [Real.norm_of_nonneg (hnon x)]; split_ifs with hx
              · exact Real.rpow_le_rpow (norm_nonneg _) hx hq0_r.le
              · exact Real.rpow_nonneg (Nat.cast_nonneg N) _)
          rw [hinner_val, ← ofReal_norm, Complex.norm_real,
            Real.norm_of_nonneg (integral_nonneg hnon),
            ofReal_integral_eq_lintegral_ofReal hint_t (.of_forall hnon)]
          refine lintegral_congr fun x ↦ ?_; split_ifs
          · rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq0_r.le]
          · simp
        rw [hlhs]; refine htsum_le.trans ?_
        rw [show (fun i : ι ↦ (models i).fourierOp g₂) = fun i ↦ (models i).fourierOp (gN N) from
            funext fun i ↦ (models i).fourierOp_congr_ae (hgN_mem2 N).coeFn_toLp,
          show (fun i : ι ↦ (models i).fourierOp f₂) = fun i ↦ (models i).fourierOp f from
            funext fun i ↦ (models i).fourierOp_congr_ae hf2_coe]
        exact mul_le_mul_left
          ((schattenFamilyENorm_fourierOp_le_eLpNorm h hp2 hpq
            ((hgN_mem2 N).integrable one_le_two)).trans (hgN_le_p N)) _
      have hmon : Monotone (fun N : ℕ ↦ fun x : G ↦
          if ‖f x‖ ≤ (N : ℝ) then ‖f x‖ₑ ^ q.toReal else 0) := fun M N hMN x ↦ by
        dsimp only
        have hMN' : (M : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hMN
        by_cases hM : ‖f x‖ ≤ (M : ℝ) <;> [simp [hM, hM.trans hMN']; simp [hM]]
      have hmeasN (N : ℕ) : Measurable (fun x : G ↦
          if ‖f x‖ ≤ (N : ℝ) then ‖f x‖ₑ ^ q.toReal else 0) :=
        Measurable.ite (measurableSet_le (Lp.stronglyMeasurable f).measurable.norm measurable_const)
          ((Lp.stronglyMeasurable f).measurable.eNorm.pow_const q.toReal) measurable_const
      have hsup (x : G) : (⨆ N : ℕ, if ‖f x‖ ≤ (N : ℝ) then ‖f x‖ₑ ^ q.toReal else 0) =
          ‖f x‖ₑ ^ q.toReal := by
        refine le_antisymm (iSup_le fun N ↦ by split_ifs <;> [exact le_rfl; exact bot_le]) ?_
        obtain ⟨N, hN⟩ := exists_nat_ge ‖f x‖
        simpa [hN] using le_iSup (fun N : ℕ ↦ if ‖f x‖ ≤ (N : ℝ) then ‖f x‖ₑ ^ q.toReal else 0) N
      have hpow_le : eLpNorm f q (haarProb G) ^ q.toReal ≤
           eLpNorm f q (haarProb G) ^ (q.toReal - 1) *
            schattenFamilyENorm models p (fun i ↦ (models i).fourierOp f) := by
        conv_lhs =>
          rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (zero_lt_one.trans_le Fact.out).ne' hq_ne_top
              (Lp.aestronglyMeasurable f),
            ← ENNReal.rpow_mul, one_div_mul_cancel hq0_r.ne', ENNReal.rpow_one,
            ← lintegral_congr hsup, lintegral_iSup hmeasN hmon]
        exact iSup_le htrunc
      rcases eq_or_ne (eLpNorm f q (haarProb G)) 0 with h0 | hne0
      · rw [h0]; exact bot_le
      have hf_ne_top : eLpNorm f q (haarProb G) ≠ ∞ := (Lp.memLp f).eLpNorm_lt_top.ne
      have hfac_ne0 : eLpNorm f q (haarProb G) ^ (q.toReal - 1) ≠ 0 :=
        (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hne0) hf_ne_top).ne'
      have hfac_ne_top : eLpNorm f q (haarProb G) ^ (q.toReal - 1) ≠ ∞ :=
        ENNReal.rpow_ne_top_of_nonneg (by linarith) hf_ne_top
      have hsplit_q : eLpNorm f q (haarProb G) ^ q.toReal =
          eLpNorm f q (haarProb G) ^ (q.toReal - 1) * eLpNorm f q (haarProb G) := by
        conv_lhs => rw [← sub_add_cancel q.toReal 1]
        rw [ENNReal.rpow_add (q.toReal - 1) 1 hne0 hf_ne_top, ENNReal.rpow_one]
      rw [hsplit_q] at hpow_le
      exact (ENNReal.mul_le_mul_iff_right hfac_ne0 hfac_ne_top).mp hpow_le

/-- **Canonical `IrrepClass` specialization of the dual noncommutative Hausdorff–Young
inequality.** -/
theorem eLpNorm_le_schattenFamilyENorm_irrepClass_fourierOp {p q : ℝ≥0∞} [Fact (1 ≤ p)]
    [Fact (1 ≤ q)] (hp2 : p ≤ 2) (hpq : p.HolderConjugate q) (f : Lp ℂ q (haarProb G)) :
    eLpNorm f q (haarProb G) ≤ schattenFamilyENorm (IrrepClass.model (𝕜 := ℂ) (G := G)) p
      (fun π ↦ (IrrepClass.model π).fourierOp f) :=
  eLpNorm_le_schattenFamilyENorm_fourierOp (isIrrepSkeleton_model ℂ G) hp2 hpq f
end KunzeHausdorffYoung
end CompactHarmonic
