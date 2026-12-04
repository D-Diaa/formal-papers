module

public import PaperLib.Analysis.BanachLocalTheory.SummingCotype

import PaperLib.Analysis.BanachLocalTheory.SymmetricStable
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Analysis.Normed.Operator.AbsolutelySumming.Grothendieck

/-!
# Grothendieck's Theorem on `ℓ_1(I)` and Maurey's `ℓ_∞ → ℓ_r` Summing Theorem

Under standard Lean axioms, summing theorems for operators on `ℓ_1(I)` and finite-dimensional
`ℓ_∞(F) → ℓ_r(G)`:

1. **Grothendieck's theorem on `ℓ_1(I, 𝕜)`**: `π₁(S) ≤ 16 ‖S‖` for every bounded linear operator
   `S : ℓ_1(I, 𝕜) → H` into an inner product space over `ℝ` or `ℂ`
   (`lp.summingENorm_one_to_innerProductSpace`).
2. **Maurey's `ℓ_∞(F) → ℓ_r(G)` `p`-summing theorem (`2 ≤ r < p < ∞`)**: uniform constant
   `C(p, r) ≥ 0`, independent of finite index types `F, G`, such that every bounded linear operator
   `V : PiLp ∞ (fun _ : F ↦ 𝕜) →L[𝕜] PiLp r (fun _ : G ↦ 𝕜)` satisfies
   `V.summingENorm p ≤ ENNReal.ofReal (C * ‖V‖)`
   (`ContinuousLinearMap.exists_summingENorm_piLp_top_le`). The boundary case `r = 2` follows from
   Grothendieck duality on `ℓ_1(F)`; the interior regime `2 < r < p < ∞` uses symmetric `p'`-stable
   Gaussian-mixture laws with `p' = p / (p - 1) < r' = r / (r - 1) < 2`.

## Main declarations

- `lp.summingENorm_one_to_innerProductSpace`.
- `ContinuousLinearMap.exists_summingENorm_piLp_top_le`.
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Real
open scoped BigOperators ENNReal InnerProductSpace NNReal Topology

/-! ### Private `PiLp`, measure, and Grothendieck utilities -/

private lemma piLp_norm_rpow {ι : Type*} [Fintype ι] {E : ι → Type*}
    [∀ i, SeminormedAddCommGroup (E i)] {p : ℝ≥0∞} (hp : 0 < p.toReal) (x : PiLp p E) :
    ‖x‖ ^ p.toReal = ∑ i : ι, ‖x.ofLp i‖ ^ p.toReal := by
  rw [PiLp.norm_eq_sum hp, ← Real.rpow_mul (sum_nonneg fun _ _ ↦ by positivity),
    one_div_mul_cancel hp.ne', Real.rpow_one]

private lemma piLp_norm_mono {ι : Type*} [Fintype ι] {E F : Type*}
    [SeminormedAddCommGroup E] [SeminormedAddCommGroup F] {p : ℝ≥0∞} (hp : 0 < p.toReal)
    {x : ι → E} {y : ι → F} (h : ∀ i, ‖x i‖ ≤ ‖y i‖) :
    ‖WithLp.toLp p x‖ ≤ ‖WithLp.toLp p y‖ := by
  rw [PiLp.norm_eq_sum hp, PiLp.norm_eq_sum hp]
  exact Real.rpow_le_rpow (sum_nonneg fun _ _ ↦ by positivity)
    (sum_le_sum fun i _ ↦ Real.rpow_le_rpow (norm_nonneg _) (h i) hp.le) (by positivity)

private lemma piLp_top_eq_sum_single {𝕜 F : Type*} [RCLike 𝕜] [Fintype F] [DecidableEq F]
    (y : PiLp ∞ (fun _ : F ↦ 𝕜)) :
    y = ∑ k : F, y.ofLp k • PiLp.single ∞ k (1 : 𝕜) := by
  ext k; simp [Pi.single_apply]

private lemma piLp_top_expand {𝕜 F G : Type*} [RCLike 𝕜] [Fintype F] [DecidableEq F]
    {r : ℝ≥0∞} (V : PiLp ∞ (fun _ : F ↦ 𝕜) →L[𝕜] PiLp r (fun _ : G ↦ 𝕜))
    (y : PiLp ∞ (fun _ : F ↦ 𝕜)) (j : G) :
    (V y).ofLp j = ∑ k : F, y.ofLp k * (V (PiLp.single ∞ k 1)).ofLp j := by
  conv_lhs => rw [piLp_top_eq_sum_single y]
  rw [map_sum]; simp [smul_eq_mul]

private lemma weakLpNorm_piLp_top_coord_le {𝕜 F : Type*} [RCLike 𝕜] [Fintype F]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {n : ℕ} (x : Fin n → PiLp ∞ (fun _ : F ↦ 𝕜)) (k : F) :
    ‖WithLp.toLp p (fun i : Fin n ↦ (x i).ofLp k)‖ ≤
      TauCeti.weakLpNorm (𝕜 := 𝕜) p x :=
  (TauCeti.norm_eval_le_weakLpNorm (𝕜 := 𝕜) p x
    ((ContinuousLinearMap.proj k).comp
      (PiLp.continuousLinearEquiv ∞ 𝕜 _).toContinuousLinearMap)).trans <|
    mul_le_of_le_one_right (apply_nonneg _ _) (ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      fun y ↦ by rw [one_mul]; exact PiLp.norm_apply_le y k)

private lemma rpow_le_one_add_rpow {x a b : ℝ} (hx : 0 ≤ x) (ha : 0 < a) (hab : a ≤ b) :
    x ^ a ≤ 1 + x ^ b := by
  by_cases h1 : x ≤ 1
  · linarith [Real.rpow_le_one hx h1 ha.le, Real.rpow_nonneg hx b]
  · linarith [Real.rpow_le_rpow_of_exponent_le (le_of_not_ge h1) hab]

private lemma integrable_eval_pi {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} [IsProbabilityMeasure μ] {n : ℕ} {f : α → E}
    (hf : Integrable f μ) (i : Fin n) :
    Integrable (fun ω : Fin n → α ↦ f (ω i)) (Measure.pi fun _ : Fin n ↦ μ) :=
  (measurePreserving_eval (fun _ : Fin n ↦ μ) i).integrable_comp_of_integrable hf

private lemma integral_eval_pi {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] {n : ℕ} {f : α → ℝ}
    (hf : AEStronglyMeasurable f μ) (i : Fin n) :
    ∫ ω : Fin n → α, f (ω i) ∂(Measure.pi fun _ : Fin n ↦ μ) = ∫ u, f u ∂μ := by
  have hmp := measurePreserving_eval (fun _ : Fin n ↦ μ) i
  have h := integral_map (μ := Measure.pi fun _ : Fin n ↦ μ) hmp.measurable.aemeasurable
    (hmp.map_eq.symm ▸ hf)
  rw [hmp.map_eq] at h; exact h.symm

/-! ### Section 1: Grothendieck's theorem on `ℓ_1(I, 𝕜)` -/

namespace lp

/-- **Grothendieck's theorem on `ℓ_1(I, 𝕜)`.** Every bounded operator from
`lp (fun _ : I ↦ 𝕜) 1` into an inner product space `H` over `ℝ` or `ℂ` is absolutely
`1`-summing with `π₁(S) ≤ 16 ‖S‖`. -/
theorem summingENorm_one_to_innerProductSpace {𝕜 I H : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] (S : lp (fun _ : I ↦ 𝕜) 1 →L[𝕜] H) :
    S.summingENorm 1 ≤ ENNReal.ofReal (16 * ‖S‖) := by
  let _ : MeasurableSpace I := ⊤
  have : MeasurableSingletonClass I := ⟨fun _ ↦ trivial⟩
  have hmemLp (x : lp (fun _ : I ↦ 𝕜) 1) : MemLp (⇑x) 1 (Measure.count : Measure I) := by
    rw [memLp_one_iff_integrable]
    exact ⟨(show Measurable (⇑x) from fun _ _ ↦ trivial).stronglyMeasurable.aestronglyMeasurable,
      by rw [HasFiniteIntegral, lintegral_count, (lp.hasSum_enorm_one x).tsum_eq]
         exact eNorm_lt_top⟩
  let Φ : lp (fun _ : I ↦ 𝕜) 1 →ₗᵢ[𝕜] Lp 𝕜 1 (Measure.count : Measure I) :=
    { toFun := fun x ↦ (hmemLp x).toLp (⇑x)
      map_add' := fun x y ↦ Lp.ext <| (MemLp.coeFn_toLp (hmemLp (x + y))).trans <|
        Filter.EventuallyEq.trans (by
          filter_upwards [MemLp.coeFn_toLp (hmemLp x), MemLp.coeFn_toLp (hmemLp y)] with i hx hy
          simp [hx, hy]) (Lp.coeFn_add _ _).symm
      map_smul' := fun c x ↦ Lp.ext <| (MemLp.coeFn_toLp (hmemLp (c • x))).trans <|
        Filter.EventuallyEq.trans (by
          filter_upwards [MemLp.coeFn_toLp (hmemLp x)] with i hx; simp [hx])
          (Lp.coeFn_smul c _).symm
      norm_map' := fun x ↦ by
        change ‖(hmemLp x).toLp (⇑x)‖ = ‖x‖
        rw [Lp.norm_toLp, eLpNorm_one_eq_lintegral_eNorm, lintegral_count,
          (lp.hasSum_enorm_one x).tsum_eq, toReal_eNorm]
        exact (hmemLp x).aestronglyMeasurable }
  have hmemlp (g : Lp 𝕜 1 (Measure.count : Measure I)) : Memℓp (⇑g) 1 := by
    rw [memℓp_gen_iff (by simp)]
    have htsum : ∑' i : I, ‖g i‖ₑ ≠ ∞ := by
      rw [← lintegral_count, ← eLpNorm_one_eq_lintegral_eNorm]
      · exact (Lp.memLp g).eLpNorm_lt_top.ne
      · exact Lp.aestronglyMeasurable g
    simpa [ENNReal.toReal_one, Real.rpow_one, toReal_eNorm] using ENNReal.summable_toReal htsum
  let Ψ : Lp 𝕜 1 (Measure.count : Measure I) →ₗᵢ[𝕜] lp (fun _ : I ↦ 𝕜) 1 :=
    { toFun := fun g ↦ ⟨⇑g, hmemlp g⟩
      map_add' := fun f g ↦ lp.ext <| funext fun i ↦
        (Measure.ae_count_iff.1 (Lp.coeFn_add f g)) i
      map_smul' := fun c g ↦ lp.ext <| funext fun i ↦
        (Measure.ae_count_iff.1 (Lp.coeFn_smul c g)) i
      norm_map' := fun g ↦ by
        have h1 : ‖(⟨⇑g, hmemlp g⟩ : lp (fun _ : I ↦ 𝕜) 1)‖ₑ = ‖g‖ₑ := by
          rw [← (lp.hasSum_enorm_one ⟨⇑g, hmemlp g⟩).tsum_eq]
          change ∑' i : I, ‖g i‖ₑ = ‖g‖ₑ
          rw [← lintegral_count, ← eLpNorm_one_eq_lintegral_eNorm, Lp.eNorm_def]
          exact Lp.aestronglyMeasurable g
        simpa [toReal_eNorm] using congrArg ENNReal.toReal h1 }
  have hcomp : (S.comp Ψ.toContinuousLinearMap).comp Φ.toContinuousLinearMap = S := by
    ext x; change S (Ψ (Φ x)) = S x; congr 1
    exact lp.ext <| funext fun i ↦ (Measure.ae_count_iff.1 (MemLp.coeFn_toLp (hmemLp x))) i
  have hnorm_le : ‖S.comp Ψ.toContinuousLinearMap‖ ≤ ‖S‖ :=
    (ContinuousLinearMap.opNorm_comp_le S Ψ.toContinuousLinearMap).trans
      (mul_le_of_le_one_right (norm_nonneg S) Ψ.norm_toContinuousLinearMap_le)
  have hΦ_le : ‖Φ.toContinuousLinearMap‖ₑ ≤ 1 := by
    rw [← ofReal_norm]; exact ENNReal.ofReal_le_one.2 Φ.norm_toContinuousLinearMap_le
  calc S.summingENorm 1
      = ((S.comp Ψ.toContinuousLinearMap).comp Φ.toContinuousLinearMap).summingENorm 1 := by
          rw [hcomp]
    _ ≤ (S.comp Ψ.toContinuousLinearMap).summingENorm 1 * ‖Φ.toContinuousLinearMap‖ₑ :=
          ContinuousLinearMap.summingENorm_comp_right_le _ _
    _ ≤ ENNReal.ofReal (16 * ‖S.comp Ψ.toContinuousLinearMap‖) * 1 :=
          mul_le_mul' (ContinuousLinearMap.summingENorm_one_le_ofReal_sixteen_mul_norm _) hΦ_le
    _ ≤ ENNReal.ofReal (16 * ‖S‖) := by
          rw [mul_one]; exact ENNReal.ofReal_le_ofReal (by gcongr)

end lp

/-! ### Section 2: Symmetric `p'`-stable laws and `ℓ_r'` moment estimates -/

section MaureyLInftyLr

private lemma integral_rpow_le_rpow_integral {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] {f : α → ℝ} {θ : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hf_nn : ∀ x, 0 ≤ f x) (hf : Integrable f μ)
    (hfθ : Integrable (fun x ↦ f x ^ θ) μ) :
    ∫ x, f x ^ θ ∂μ ≤ (∫ x, f x ∂μ) ^ θ := by
  set M := ∫ x, f x ∂μ
  have hM_nn : 0 ≤ M := integral_nonneg (f := f) (fun x ↦ hf_nn x)
  rcases hM_nn.eq_or_lt with hM0 | hM_pos
  · have hzero : f =ᵐ[μ] 0 := (integral_eq_zero_iff_of_nonneg (fun x ↦ hf_nn x) hf).1 hM0.symm
    have hzeroθ : (fun x ↦ f x ^ θ) =ᵐ[μ] fun _ ↦ (0 : ℝ) :=
      hzero.mono fun x hx ↦ by
        dsimp only; rw [show f x = 0 from hx, Real.zero_rpow hθ0.ne']
    rw [integral_congr_ae hzeroθ, integral_zero, ← hM0, Real.zero_rpow hθ0.ne']
  · have hrew : (fun x ↦ (f x / M) ^ θ) = fun x ↦ M ^ (-θ) * f x ^ θ := funext fun x ↦ by
      rw [Real.div_rpow (hf_nn x) hM_pos.le, div_eq_inv_mul, Real.rpow_neg hM_pos.le]
    have hle := integral_mono (hrew ▸ hfθ.const_mul _)
      (((hf.div_const M).const_mul θ).add (integrable_const (1 - θ))) fun x ↦ by
        simpa [Real.one_rpow] using Real.geom_mean_le_arith_mean2_weighted hθ0.le
          (sub_nonneg.2 hθ1.le) (div_nonneg (hf_nn x) hM_pos.le) zero_le_one (by ring)
    have hadd_eq : ∫ x, (((fun x ↦ θ * (f x / M)) + fun _ ↦ 1 - θ : α → ℝ) x) ∂μ =
        (∫ x, θ * (f x / M) ∂μ) + ∫ _ : α, (1 - θ) ∂μ :=
      integral_add ((hf.div_const M).const_mul θ) (integrable_const _)
    rw [hrew, integral_const_mul, hadd_eq,
      integral_const_mul, integral_div, integral_const, probReal_univ, one_smul,
      div_self hM_pos.ne', mul_one, add_sub_cancel] at hle
    have hmul := mul_le_mul_of_nonneg_left hle (Real.rpow_pos_of_pos hM_pos θ).le
    rwa [← mul_assoc, ← Real.rpow_add hM_pos, add_neg_cancel, Real.rpow_zero, one_mul,
      mul_one] at hmul

private lemma rpow_sum_le_sum_rpow {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    (∑ i ∈ s, f i) ^ θ ≤ ∑ i ∈ s, f i ^ θ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Real.zero_rpow hθ0.ne']
  | insert a t ha ih =>
    rw [sum_insert ha, sum_insert ha]
    linarith [Real.rpow_add_le_add_rpow (hf a (mem_insert_self a t))
      (sum_nonneg fun i hi ↦ hf i (mem_insert_of_mem hi)) hθ0.le hθ1,
      ih fun i hi ↦ hf i (mem_insert_of_mem hi)]

private lemma integrable_sq_gaussianReal :
    Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 1) := by
  simpa [Real.norm_eq_abs, sq_abs] using (memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable_sq

private lemma integral_sq_gaussianReal : ∫ x : ℝ, x ^ 2 ∂(gaussianReal 0 1) = 1 := by
  have hv := variance_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_sub (memLp_id_gaussianReal 2)] at hv
  simpa [Pi.pow_apply, integral_id_gaussianReal] using hv

private lemma integral_abs_gaussianReal_le_one : ∫ g : ℝ, |g| ∂(gaussianReal 0 1) ≤ 1 := by
  have heq : (fun x : ℝ ↦ (x ^ 2) ^ (1 / 2 : ℝ)) = fun x ↦ |x| := funext fun x ↦ by
    rw [← Real.sqrt_eq_rpow, Real.sqrt_sq_eq_abs]
  have h := integral_rpow_le_rpow_integral (μ := gaussianReal 0 1) (f := fun x ↦ x ^ 2)
    (θ := 1 / 2) (by norm_num) (by norm_num) (fun _ ↦ sq_nonneg _) integrable_sq_gaussianReal
    (heq ▸ ((memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl).abs)
  rwa [heq, integral_sq_gaussianReal, Real.one_rpow] at h

private lemma one_sub_exp_neg_one_pos : (0 : ℝ) < 1 - rexp (-1) := by
  have : rexp (-1) < 1 := Real.exp_lt_one_iff.2 (by norm_num); linarith

private lemma integral_rpow_posStableMeasure_Iic_le {α β : ℝ}
    (hα0 : 0 < α) (hαβ : α < β) (hβ1 : β < 1) {R : ℝ} (hR : 0 < R) :
    ∫ s in Set.Iic R, s ^ β ∂(TauCeti.posStableMeasure α) ≤
      (β * TauCeti.posStableConst α / ((1 - rexp (-1)) * (β - α))) * R ^ (β - α) := by
  let μ := TauCeti.posStableMeasure α
  have hα1 : α < 1 := hαβ.trans hβ1
  have hβ0 : 0 < β := hα0.trans hαβ
  have he1 := one_sub_exp_neg_one_pos
  have hc0 := TauCeti.posStableConst_pos hα0 hα1
  have hdiff : 0 < β - α := sub_pos.2 hαβ
  rw [setIntegral_congr_set ((TauCeti.ae_nonneg_posStableMeasure α).mono fun s hs ↦
    ⟨fun hR ↦ ⟨hs, hR⟩, fun h ↦ h.2⟩ : (Set.Iic R : Set ℝ) =ᵐ[μ] Set.Icc 0 R)]
  have hint : IntegrableOn (fun s : ℝ ↦ s ^ β) (Set.Icc 0 R) μ :=
    Integrable.mono' (integrableOn_const (C := R ^ β) (hs := measure_ne_top _ _))
      (measurable_id.pow_const β).aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Icc).mono fun s hs ↦ by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg hs.1 _)]
        exact Real.rpow_le_rpow hs.1 hs.2 hβ0.le)
  rw [hint.integral_eq_integral_Ioc_meas_le
    ((ae_restrict_mem measurableSet_Icc).mono fun _ hs ↦ Real.rpow_nonneg hs.1 _)
    ((ae_restrict_mem measurableSet_Icc).mono fun _ hs ↦ Real.rpow_le_rpow hs.1 hs.2 hβ0.le)]
  simp_rw [measureReal_def]
  rw [integral_congr_ae ((ae_restrict_of_ae_restrict_of_subset Set.Ioc_subset_Ioi_self
    (meas_le_ae_eq_meas_lt (μ.restrict (Set.Icc 0 R)) (volume.restrict (Set.Ioi 0))
      (fun s : ℝ ↦ s ^ β))).mono fun _ ht ↦ congrArg ENNReal.toReal ht)]
  have hint_lhs :
      IntegrableOn (fun t : ℝ ↦ ((μ.restrict (Set.Icc 0 R)) {s | t < s ^ β}).toReal)
        (Set.Ioc 0 (R ^ β)) volume :=
    Integrable.mono' (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioc_lt_top.ne))
      (Measurable.ennreal_toReal (Antitone.measurable fun _ _ hst ↦
        measure_mono fun _ h ↦ hst.trans_lt h)).aestronglyMeasurable
      (Eventually.of_forall fun _ ↦ by
        rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
        exact (ENNReal.toReal_mono (measure_ne_top _ _)
          ((measure_mono (Set.subset_univ _)).trans
            (Measure.restrict_le_self Set.univ))).trans_eq
          (by simp [μ]))
  have hlt1 : (-1 : ℝ) < -α / β := by rw [lt_div_iff₀ hβ0]; linarith
  set C₀ : ℝ := TauCeti.posStableConst α / (1 - rexp (-1))
  have hint_rhs :
      IntegrableOn (fun t : ℝ ↦ C₀ * t ^ (-α / β)) (Set.Ioc 0 (R ^ β)) volume :=
    (intervalIntegral.intervalIntegrable_rpow' hlt1).1.const_mul C₀
  have hmono : ∫ t in Set.Ioc 0 (R ^ β), ((μ.restrict (Set.Icc 0 R)) {s | t < s ^ β}).toReal ≤
      ∫ t in Set.Ioc 0 (R ^ β), C₀ * t ^ (-α / β) := by
    refine integral_mono_ae hint_lhs hint_rhs
      ((ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ ?_)
    have hsub : {s : ℝ | t < s ^ β} ∩ Set.Icc 0 R ⊆ Set.Ioi (t ^ (1 / β)) :=
      fun s ⟨hs1, hs2⟩ ↦ by
      have hs1' : t < s ^ β := hs1
      have hs0 : 0 < s := hs2.1.lt_of_ne' fun h0 ↦ by
        rw [h0, Real.zero_rpow hβ0.ne'] at hs1'; linarith [ht.1]
      have h := Real.rpow_lt_rpow ht.1.le hs1' (one_div_pos.2 hβ0)
      rwa [← Real.rpow_mul hs0.le, mul_one_div_cancel hβ0.ne', Real.rpow_one] at h
    calc ((μ.restrict (Set.Icc 0 R)) {s | t < s ^ β}).toReal
        ≤ μ.real (Set.Ioi (t ^ (1 / β))) := by
          rw [measureReal_def, Measure.restrict_apply' measurableSet_Icc]
          exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
      _ ≤ C₀ * (t ^ (1 / β)) ^ (-α) :=
          TauCeti.posStableMeasure_Ioi_le hα0 hα1 (Real.rpow_pos_of_pos ht.1 _)
      _ = C₀ * t ^ (-α / β) := by rw [← Real.rpow_mul ht.1.le, one_div_mul_eq_div]
  refine hmono.trans_eq ?_
  have hexp : -α / β + 1 = (β - α) / β := by field_simp [hβ0.ne']; ring
  rw [integral_const_mul, ← intervalIntegral.integral_of_le (Real.rpow_nonneg hR.le _),
    integral_rpow (Or.inl hlt1), hexp, Real.zero_rpow (div_pos hdiff hβ0).ne', sub_zero,
    ← Real.rpow_mul hR.le, mul_div_cancel₀ _ hβ0.ne']
  dsimp [C₀]; field_simp [he1.ne', hβ0.ne', hdiff.ne']

private def rStableBase (p' : ℝ) : Measure (ℝ × ℝ) :=
  (TauCeti.posStableMeasure (p' / 2)).prod (gaussianReal 0 1)

private instance (p' : ℝ) : IsProbabilityMeasure (rStableBase p') := by
  rw [rStableBase]; infer_instance

private def rStableSample (u : ℝ × ℝ) : ℝ := √u.1 * u.2

private def rStableLaw (p' : ℝ) : Measure ℝ := (rStableBase p').map rStableSample

private lemma continuous_rStableSample : Continuous rStableSample :=
  (Real.continuous_sqrt.comp continuous_fst).mul continuous_snd

private instance (p' : ℝ) : IsProbabilityMeasure (rStableLaw p') :=
  (Measure.isProbabilityMeasure_map_iff continuous_rStableSample.measurable.aemeasurable).2
    inferInstance

private lemma integrable_abs_rStableSample {p' : ℝ} (hp1 : 1 < p') (hp2 : p' < 2) :
    Integrable (fun u : ℝ × ℝ ↦ |rStableSample u|) (rStableBase p') := by
  rw [show (fun u : ℝ × ℝ ↦ |rStableSample u|) = fun u ↦ √u.1 * |u.2| by
    ext ⟨s, g⟩; simp [rStableSample, abs_mul, abs_of_nonneg (Real.sqrt_nonneg s)], rStableBase]
  exact (TauCeti.integrable_sqrt_posStableMeasure (by linarith) (by linarith)).mul_prod
    ((memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl).abs

private lemma integrable_norm_rStable_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p' : ℝ} (hp1 : 1 < p') (hp2 : p' < 2) {n : ℕ} (v : Fin n → E) :
    Integrable (fun ω : Fin n → ℝ × ℝ ↦ ‖∑ i : Fin n, rStableSample (ω i) • v i‖)
      (Measure.pi fun _ : Fin n ↦ rStableBase p') :=
  Integrable.mono' (integrable_finsetSum univ fun i _ ↦
      (integrable_eval_pi (integrable_abs_rStableSample hp1 hp2) i).mul_const ‖v i‖)
    (Finset.stronglyMeasurable_fun_sum univ fun i _ ↦ (continuous_rStableSample.comp
      (continuous_apply i)).stronglyMeasurable.smul_const _).norm.aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact (norm_sum_le _ _).trans (sum_le_sum fun i _ ↦ by rw [norm_smul, Real.norm_eq_abs]))

private lemma charFun_rStableLaw {p' : ℝ} (hp1 : 1 < p') (hp2 : p' < 2) (t : ℝ) :
    charFun (rStableLaw p') t =
      Complex.exp ((-(TauCeti.posStableConst (p' / 2) * (t ^ 2 / 2) ^ (p' / 2)) : ℝ) : ℂ) := by
  have hexp_cont : Continuous fun x : ℝ ↦ Complex.exp ((t : ℂ) * x * Complex.I) :=
    Complex.continuous_exp.comp
      ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)
  have hint_prod : Integrable (fun u : ℝ × ℝ ↦ Complex.exp ((t : ℂ) * rStableSample u * Complex.I))
      ((TauCeti.posStableMeasure (p' / 2)).prod (gaussianReal 0 1)) :=
    Integrable.mono' (integrable_const (1 : ℝ))
      (hexp_cont.comp continuous_rStableSample).aestronglyMeasurable
      (Eventually.of_forall fun u ↦ by
        rw [show (t : ℂ) * rStableSample u * Complex.I =
            ((t * rStableSample u : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I])
  rw [charFun_apply_real, rStableLaw,
    integral_map continuous_rStableSample.measurable.aemeasurable hexp_cont.aestronglyMeasurable,
    rStableBase, integral_prod _ hint_prod]
  have hinner (s : ℝ) : ∫ g : ℝ, Complex.exp ((t : ℂ) * rStableSample (s, g) * Complex.I)
      ∂(gaussianReal 0 1) = Complex.exp ((-(t ^ 2 / 2 * (√s ^ 2)) : ℝ) : ℂ) := by
    have h := charFun_gaussianReal (μ := 0) (v := 1) (t * √s); rw [charFun_apply_real] at h
    convert h using 1
    · exact integral_congr_ae (Eventually.of_forall fun g ↦ by
        dsimp [rStableSample]; congr 1; push_cast; ring)
    · congr 1; push_cast; ring
  simp_rw [hinner]
  rw [integral_congr_ae (g := fun s : ℝ ↦ (RCLike.ofReal (K := ℂ) (rexp (-(t ^ 2 / 2) * s))))
      ((TauCeti.ae_nonneg_posStableMeasure (p' / 2)).mono fun s hs ↦ by
        dsimp only
        rw [Real.sq_sqrt hs, RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_exp]; congr 2; ring),
    integral_ofReal (𝕜 := ℂ) (f := fun s : ℝ ↦ rexp (-(t ^ 2 / 2) * s)),
    TauCeti.laplace_posStableMeasure (by linarith) (by linarith) (by positivity),
    RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_exp]
  congr 2; ring

private lemma rStableLaw_sum_eq {p' : ℝ} (hp1 : 1 < p') (hp2 : p' < 2) {n : ℕ} (a : Fin n → ℝ) :
    (Measure.pi fun _ : Fin n ↦ rStableLaw p').map (fun θ ↦ ∑ i : Fin n, a i * θ i) =
      (rStableLaw p').map (fun z ↦ ‖WithLp.toLp (ENNReal.ofReal p') a‖ * z) := by
  have hp0 : 0 < p' := by linarith
  have : Fact (1 ≤ ENNReal.ofReal p') := ⟨ENNReal.one_le_ofReal.2 hp1.le⟩
  have hp_toReal : (ENNReal.ofReal p').toReal = p' := ENNReal.toReal_ofReal hp0.le
  refine Measure.ext_of_charFun (funext fun t ↦ ?_)
  have hcont_e (c : ℝ) : Continuous fun x : ℝ ↦ Complex.exp ((c : ℂ) * x * Complex.I) :=
    Complex.continuous_exp.comp
      ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)
  have hmeas_sum : Measurable (fun θ : Fin n → ℝ ↦ ∑ i : Fin n, a i * θ i) :=
    Finset.measurable_sum univ fun i _ ↦ measurable_const.mul (measurable_pi_apply i)
  have hmeas_mul : Measurable (fun z : ℝ ↦ ‖WithLp.toLp (ENNReal.ofReal p') a‖ * z) :=
    measurable_const.mul measurable_id
  rw [charFun_apply_real, charFun_apply_real,
    integral_map hmeas_sum.aemeasurable (hcont_e t).aestronglyMeasurable,
    integral_map hmeas_mul.aemeasurable (hcont_e t).aestronglyMeasurable,
    show (fun θ : Fin n → ℝ ↦ Complex.exp ((t : ℂ) * (∑ i, a i * θ i : ℝ) * Complex.I)) =
      fun θ ↦ ∏ i : Fin n, Complex.exp (((a i * t : ℝ) : ℂ) * θ i * Complex.I) by
        ext θ; rw [← Complex.exp_sum]; congr 1; push_cast; rw [mul_sum, sum_mul]
        exact sum_congr rfl fun _ _ ↦ by ring,
    integral_fintype_prod_eq_prod (f := fun i (x : ℝ) ↦
      Complex.exp (((a i * t : ℝ) : ℂ) * x * Complex.I))]
  simp_rw [show ∀ i : Fin n, ∫ x : ℝ, Complex.exp (((a i * t : ℝ) : ℂ) * x * Complex.I)
      ∂(rStableLaw p') = Complex.exp
        ((-(TauCeti.posStableConst (p' / 2) * ((a i * t) ^ 2 / 2) ^ (p' / 2)) : ℝ) : ℂ) from
      fun i ↦ by simpa [charFun_apply_real] using charFun_rStableLaw hp1 hp2 (a i * t),
    ← Complex.exp_sum]
  rw [show ∫ z : ℝ, Complex.exp ((t : ℂ) * (‖WithLp.toLp (ENNReal.ofReal p') a‖ * z : ℝ) *
        Complex.I) ∂(rStableLaw p') =
      Complex.exp ((-(TauCeti.posStableConst (p' / 2) *
        ((‖WithLp.toLp (ENNReal.ofReal p') a‖ * t) ^ 2 / 2) ^ (p' / 2)) : ℝ) : ℂ) by
    simpa [charFun_apply_real, mul_assoc, mul_comm, mul_left_comm] using
      charFun_rStableLaw hp1 hp2 (‖WithLp.toLp (ENNReal.ofReal p') a‖ * t)]
  congr 1; rw [← Complex.ofReal_sum]; congr 1
  have hsq_rpow (x : ℝ) : (x ^ 2 / 2) ^ (p' / 2) = |x| ^ p' / 2 ^ (p' / 2) := by
    rw [Real.div_rpow (sq_nonneg x) zero_le_two, ← sq_abs x, ← Real.rpow_natCast |x| 2,
      ← Real.rpow_mul (abs_nonneg x)]; congr 2; push_cast; ring
  simp_rw [hsq_rpow, abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
  have ha_pow : ‖WithLp.toLp (ENNReal.ofReal p') a‖ ^ p' = ∑ i : Fin n, |a i| ^ p' := by
    have h1 := piLp_norm_rpow (by rw [hp_toReal]; exact hp0)
      (WithLp.toLp (ENNReal.ofReal p') a : PiLp (ENNReal.ofReal p') fun _ : Fin n ↦ ℝ)
    rw [hp_toReal] at h1; simpa [Real.norm_eq_abs] using h1
  rw [abs_of_nonneg (norm_nonneg (WithLp.toLp (ENNReal.ofReal p') a)),
    ha_pow, sum_neg_distrib, ← mul_sum]
  congr 2; simp_rw [← sum_div, ← sum_mul]

private lemma integral_norm_sum_gaussian_rpow_le {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    {r' : ℝ} (hr0 : 0 < r') (hr2 : r' < 2) (a : Fin n → 𝕜) :
    Integrable (fun g : Fin n → ℝ ↦ ‖∑ i : Fin n, a i * (g i : 𝕜)‖ ^ r')
      (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) ∧
    ∫ g : Fin n → ℝ, ‖∑ i : Fin n, a i * (g i : 𝕜)‖ ^ r'
      ∂(Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) ≤ ∑ i : Fin n, ‖a i‖ ^ r' := by
  classical
  let μg := Measure.pi fun _ : Fin n ↦ gaussianReal 0 1
  have hcont : Continuous fun g : Fin n → ℝ ↦ ‖∑ i : Fin n, a i * (g i : 𝕜)‖ :=
    (continuous_finsetSum _ fun i _ ↦
      continuous_const.mul (RCLike.continuous_ofReal.comp (continuous_apply i))).norm
  have hsq_int : Integrable (fun g : Fin n → ℝ ↦ ‖∑ i, a i * (g i : 𝕜)‖ ^ 2) μg := by
    refine Integrable.mono' ((integrable_finsetSum univ fun i _ ↦
        (integrable_eval_pi integrable_sq_gaussianReal i).const_mul (‖a i‖ ^ 2)).const_mul (n : ℝ))
      (hcont.pow 2).aestronglyMeasurable (Eventually.of_forall fun g ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin n))
      (fun _ ↦ (1 : ℝ)) (fun i ↦ ‖a i‖ * |g i|)
    simp only [one_pow, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, mul_pow,
      sq_abs] at hcs
    exact (pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans (sum_le_sum fun i _ ↦ by
      rw [one_mul, norm_mul, RCLike.norm_ofReal])) 2).trans hcs
  have hr_int : Integrable (fun g : Fin n → ℝ ↦ ‖∑ i, a i * (g i : 𝕜)‖ ^ r') μg :=
    Integrable.mono' ((integrable_const (1 : ℝ)).add hsq_int)
      (hcont.rpow_const fun _ ↦ Or.inr hr0.le).aestronglyMeasurable (Eventually.of_forall fun g ↦ by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), Pi.add_apply]
        simpa [Real.rpow_two] using rpow_le_one_add_rpow (norm_nonneg _) hr0 hr2.le)
  refine ⟨hr_int, ?_⟩
  have hsq_eq : ∫ g : Fin n → ℝ, ‖∑ i, a i * (g i : 𝕜)‖ ^ 2 ∂μg = ∑ i, ‖a i‖ ^ 2 := by
    have hpair (i k : Fin n) : Integrable (fun g : Fin n → ℝ ↦
        RCLike.re (starRingEnd 𝕜 (a i) * a k) * (g i * g k)) μg :=
      Integrable.mono' (((integrable_eval_pi integrable_sq_gaussianReal i).const_mul
          |RCLike.re (starRingEnd 𝕜 (a i) * a k)|).add ((integrable_eval_pi
          integrable_sq_gaussianReal k).const_mul |RCLike.re (starRingEnd 𝕜 (a i) * a k)|))
        (continuous_const.mul ((continuous_apply i).mul (continuous_apply k))).aestronglyMeasurable
        (Eventually.of_forall fun g ↦ by
          rw [Pi.add_apply, Real.norm_eq_abs, abs_mul, abs_mul]
          nlinarith [sq_nonneg (|g i| - |g k|),
            abs_nonneg (RCLike.re (starRingEnd 𝕜 (a i) * a k)), sq_abs (g i), sq_abs (g k)])
    simp_rw [show ∀ g : Fin n → ℝ, ‖∑ i, a i * (g i : 𝕜)‖ ^ 2 =
        ∑ i, ∑ k, RCLike.re (starRingEnd 𝕜 (a i) * a k) * (g i * g k) from fun g ↦ by
      rw [← RCLike.ofReal_re (K := 𝕜) (‖∑ i, a i * (g i : 𝕜)‖ ^ 2), RCLike.ofReal_pow,
        ← RCLike.conj_mul, map_sum, sum_mul, map_sum]
      refine sum_congr rfl fun i _ ↦ ?_; rw [mul_sum, map_sum]
      refine sum_congr rfl fun k _ ↦ ?_
      rw [map_mul (starRingEnd 𝕜), RCLike.conj_ofReal,
        show starRingEnd 𝕜 (a i) * (g i : 𝕜) * (a k * (g k : 𝕜)) =
          starRingEnd 𝕜 (a i) * a k * ((g i * g k : ℝ) : 𝕜) by push_cast; ring,
        RCLike.mul_re, RCLike.ofReal_re, RCLike.ofReal_im, mul_zero, sub_zero]]
    rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun k _ ↦ hpair i k]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum _ fun k _ ↦ hpair i k,
      sum_eq_single i (fun k _ hki ↦ ?_) (fun h ↦ absurd (mem_univ i) h)]
    · rw [RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re, integral_const_mul,
        show (fun g : Fin n → ℝ ↦ g i * g i) = fun g ↦ g i ^ 2 by ext g; ring,
        integral_eval_pi (continuous_pow 2).aestronglyMeasurable i, integral_sq_gaussianReal,
        mul_one]
    · rw [integral_const_mul]
      let F : Fin n → ℝ → ℝ := fun j u ↦ if j = i then u else if j = k then u else 1
      simp_rw [show ∀ g : Fin n → ℝ, g i * g k = ∏ j, F j (g j) from fun g ↦ by
        rw [← Finset.mul_prod_erase univ (fun j ↦ F j (g j)) (mem_univ i),
          ← Finset.mul_prod_erase (univ.erase i) (fun j ↦ F j (g j))
            (mem_erase.2 ⟨hki, mem_univ k⟩), prod_eq_one fun j hj ↦ by
            simp [F, (mem_erase.1 hj).1, (mem_erase.1 (mem_erase.1 hj).2).1]]; simp [F, hki]]
      rw [integral_fintype_prod_eq_prod, prod_eq_zero (mem_univ k) (by
        rw [show F k = id by ext u; simp [F, hki]]; exact integral_id_gaussianReal), mul_zero]
  have heq : (fun g : Fin n → ℝ ↦ (‖∑ i, a i * (g i : 𝕜)‖ ^ 2) ^ (r' / 2)) =
      fun g ↦ ‖∑ i, a i * (g i : 𝕜)‖ ^ r' := funext fun g ↦ by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (norm_nonneg _)]; congr 1; push_cast; ring
  have hjens := integral_rpow_le_rpow_integral (μ := μg)
    (f := fun g ↦ ‖∑ i, a i * (g i : 𝕜)‖ ^ 2) (θ := r' / 2)
    (by linarith) (by linarith) (fun _ ↦ sq_nonneg _) hsq_int (heq ▸ hr_int)
  rw [heq, hsq_eq] at hjens
  exact (hjens.trans (rpow_sum_le_sum_rpow univ _ (fun _ _ ↦ sq_nonneg _) (by linarith)
    (by linarith))).trans_eq (sum_congr rfl fun i _ ↦ by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (norm_nonneg _)]; congr 1; push_cast; ring)

private def stablePiLpConst (p' r' : ℝ) : ℝ :=
  (TauCeti.posStableConst (p' / 2) / (1 - rexp (-1))) * (1 + 1 / (p' - 1)) +
    ((r' / 2) * TauCeti.posStableConst (p' / 2) /
      ((1 - rexp (-1)) * (r' / 2 - p' / 2))) ^ (1 / r')

private lemma stablePiLpConst_nonneg {p' r' : ℝ} (hp1 : 1 < p') (hpr : p' < r') (hr2 : r' < 2) :
    0 ≤ stablePiLpConst p' r' := by
  unfold stablePiLpConst
  have := TauCeti.posStableConst_pos (by linarith : 0 < p' / 2) (by linarith : p' / 2 < 1)
  have := one_sub_exp_neg_one_pos
  have : 0 < p' - 1 := by linarith
  have : 0 < r' / 2 - p' / 2 := by linarith
  have : 0 < r' := by linarith
  positivity

private lemma integral_norm_rStable_trunc_rpow_le {𝕜 G : Type*} [RCLike 𝕜] [Fintype G]
    {p' r' : ℝ} (hp1 : 1 < p') (hpr : p' < r') (hr2 : r' < 2) {n : ℕ}
    (c : Fin n → ℝ) (hc_nn : ∀ i, 0 ≤ c i) (hc_sum : ∑ i : Fin n, c i ^ p' ≤ 1)
    (b : Fin n → PiLp (ENNReal.ofReal r') (fun _ : G ↦ 𝕜)) (hb : ∀ i, ‖b i‖ ≤ 1) :
    let μn := Measure.pi fun _ : Fin n ↦ rStableBase p'
    let Ztr : (Fin n → ℝ × ℝ) → PiLp (ENNReal.ofReal r') (fun _ : G ↦ 𝕜) := fun ω ↦
      ∑ i, ((if (ω i).1 ≤ c i ^ (-2 : ℝ) then rStableSample (ω i) else 0 : ℝ) : 𝕜) •
        ((c i : 𝕜) • b i)
    Integrable (fun ω ↦ ‖Ztr ω‖ ^ r') μn ∧
      ∫ ω, ‖Ztr ω‖ ^ r' ∂μn ≤ (r' / 2) * TauCeti.posStableConst (p' / 2) /
        ((1 - rexp (-1)) * (r' / 2 - p' / 2)) := by
  classical
  have hr0 : 0 < r' := by linarith
  have : Fact (1 ≤ ENNReal.ofReal r') := ⟨ENNReal.one_le_ofReal.2 (by linarith)⟩
  have hr_toReal : (ENNReal.ofReal r').toReal = r' := ENNReal.toReal_ofReal hr0.le
  have hα0 : 0 < p' / 2 := by linarith
  have hc_pos := TauCeti.posStableConst_pos hα0 (by linarith)
  have he1 := one_sub_exp_neg_one_pos
  let μn := Measure.pi fun _ : Fin n ↦ rStableBase p'
  let R : Fin n → ℝ := fun i ↦ c i ^ (-2 : ℝ)
  let trunc : Fin n → ℝ × ℝ → ℝ := fun i u ↦ if u.1 ≤ R i then rStableSample u else 0
  have hmeas_tr (i : Fin n) : Measurable (trunc i) :=
    Measurable.ite (measurableSet_Iic.preimage measurable_fst)
      continuous_rStableSample.measurable measurable_const
  let Ztr : (Fin n → ℝ × ℝ) → PiLp (ENNReal.ofReal r') (fun _ : G ↦ 𝕜) :=
    fun ω ↦ ∑ i, (trunc i (ω i) : 𝕜) • ((c i : 𝕜) • b i)
  let μs : Measure (Fin n → ℝ) := Measure.pi fun _ ↦ TauCeti.posStableMeasure (p' / 2)
  let μg : Measure (Fin n → ℝ) := Measure.pi fun _ ↦ gaussianReal 0 1
  have hmp_arrow := measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin n)
    (fun _ ↦ TauCeti.posStableMeasure (p' / 2)) (fun _ ↦ gaussianReal 0 1)
  have hZtr_sm : StronglyMeasurable fun ω ↦ ‖Ztr ω‖ :=
    (Finset.stronglyMeasurable_fun_sum univ fun i _ ↦ (RCLike.continuous_ofReal.measurable.comp
      ((hmeas_tr i).comp (measurable_pi_apply i))).stronglyMeasurable.smul_const _).norm
  have hZtr_rpow_int : Integrable (fun ω ↦ ‖Ztr ω‖ ^ r') μn := by
    refine Integrable.mono' ((integrable_const (1 : ℝ)).add <|
        (integrable_finsetSum univ fun i _ ↦
          (integrable_eval_pi (integrable_sq_gaussianReal.comp_snd
            (TauCeti.posStableMeasure (p' / 2))) i).const_mul (max (R i) 0 * c i ^ 2)).const_mul
        (n : ℝ)) (hZtr_sm.measurable.pow_const r').aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    have hle1 : ‖Ztr ω‖ ≤ ∑ i : Fin n, (1 : ℝ) * (√(max (R i) 0) * c i * |(ω i).2|) :=
      (norm_sum_le _ _).trans <| sum_le_sum fun i _ ↦ by
        rw [one_mul, norm_smul, norm_smul, RCLike.norm_ofReal, RCLike.norm_ofReal,
          abs_of_nonneg (hc_nn i)]
        refine (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (hc_nn i) (hb i))
          (abs_nonneg _)).trans ?_
        rw [mul_assoc, mul_comm (c i), ← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ (hc_nn i)
        dsimp [trunc]; split_ifs with hs
        · rw [rStableSample, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
          exact mul_le_mul_of_nonneg_right
            (Real.sqrt_le_sqrt (hs.trans (le_max_left _ _))) (abs_nonneg _)
        · rw [abs_zero]; positivity
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin n))
      (fun _ ↦ (1 : ℝ)) (fun i ↦ √(max (R i) 0) * c i * |(ω i).2|)
    simp only [one_pow, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, mul_pow,
      sq_abs, Real.sq_sqrt (le_max_right _ _)] at hcs
    have hr2_le : ‖Ztr ω‖ ^ r' ≤ 1 + ‖Ztr ω‖ ^ 2 := by
      simpa [Real.rpow_two] using rpow_le_one_add_rpow (norm_nonneg (Ztr ω)) hr0 hr2.le
    exact hr2_le.trans (add_le_add_right ((pow_le_pow_left₀ (norm_nonneg _) hle1 2).trans hcs) 1)
  refine ⟨hZtr_rpow_int, ?_⟩
  let e := MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin n)
  have hint_prod : Integrable (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ ‖Ztr (e.symm p)‖ ^ r')
      (μs.prod μg) := hmp_arrow.symm.integrable_comp_of_integrable hZtr_rpow_int
  have hrew_prod : (∫ ω, ‖Ztr ω‖ ^ r' ∂μn) = ∫ p, ‖Ztr (e.symm p)‖ ^ r' ∂(μs.prod μg) :=
    (hmp_arrow.symm.integral_comp' (g := fun ω ↦ ‖Ztr ω‖ ^ r')).symm
  change ∫ ω, ‖Ztr ω‖ ^ r' ∂μn ≤ _
  rw [hrew_prod, integral_prod _ hint_prod]
  let coeff : (Fin n → ℝ) → G → Fin n → 𝕜 := fun s j i ↦
    (((if s i ≤ R i then √(s i) else 0) * c i : ℝ) : 𝕜) * (b i).ofLp j
  have hnorm_eq (s g : Fin n → ℝ) :
      ‖Ztr (e.symm (s, g))‖ ^ r' = ∑ j : G, ‖∑ i, coeff s j i * (g i : 𝕜)‖ ^ r' := by
    have hp := piLp_norm_rpow (by rw [hr_toReal]; exact hr0) (Ztr (e.symm (s, g)))
    rw [hr_toReal] at hp; rw [hp]
    refine sum_congr rfl fun j _ ↦ congrArg (· ^ r') <| congrArg norm ?_
    change (∑ i, (trunc i (s i, g i) : 𝕜) • ((c i : 𝕜) • b i)).ofLp j = _
    simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    refine sum_congr rfl fun i _ ↦ ?_; dsimp only [trunc, coeff]
    split_ifs; · dsimp only [rStableSample]; push_cast; ring
    · simp
  have hslice (s : Fin n → ℝ) (hs_nn : ∀ i, 0 ≤ s i) :
      ∫ g, ‖Ztr (e.symm (s, g))‖ ^ r' ∂μg ≤
        ∑ i, (if s i ≤ R i then s i ^ (r' / 2) else 0) * c i ^ r' := by
    simp_rw [hnorm_eq s]
    rw [integral_finsetSum _ fun j _ ↦ (integral_norm_sum_gaussian_rpow_le hr0 hr2 (coeff s j)).1]
    have hcoeff (i : Fin n) (j : G) : ‖coeff s j i‖ ^ r' =
        (if s i ≤ R i then s i ^ (r' / 2) else 0) * c i ^ r' * ‖(b i).ofLp j‖ ^ r' := by
      dsimp only [coeff]
      rw [norm_mul, RCLike.norm_ofReal, Real.mul_rpow (abs_nonneg _) (norm_nonneg _)]; congr 1
      by_cases hsi : s i ≤ R i
      · rw [ite_eq_left hsi, ite_eq_left hsi, abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _)
          (hc_nn i)), Real.mul_rpow (Real.sqrt_nonneg _) (hc_nn i), Real.sqrt_eq_rpow,
          ← Real.rpow_mul (hs_nn i), show (1 / 2 : ℝ) * r' = r' / 2 by ring]
      · simp [hsi, Real.zero_rpow hr0.ne']
    calc ∑ j : G, ∫ g, ‖∑ i, coeff s j i * (g i : 𝕜)‖ ^ r' ∂μg
        ≤ ∑ j : G, ∑ i, ‖coeff s j i‖ ^ r' :=
          sum_le_sum fun j _ ↦ (integral_norm_sum_gaussian_rpow_le hr0 hr2 (coeff s j)).2
      _ = ∑ i, ((if s i ≤ R i then s i ^ (r' / 2) else 0) * c i ^ r') *
            ∑ j : G, ‖(b i).ofLp j‖ ^ r' := by
          rw [sum_comm]; refine sum_congr rfl fun i _ ↦ ?_
          rw [mul_sum]; exact sum_congr rfl fun j _ ↦ hcoeff i j
      _ ≤ _ := sum_le_sum fun i _ ↦ mul_le_of_le_one_right (mul_nonneg (by
            by_cases h : s i ≤ R i
            · simp [h, Real.rpow_nonneg (hs_nn i) _]
            · simp [h]) (Real.rpow_nonneg (hc_nn i) _))
          (by have hbp := piLp_norm_rpow (by rw [hr_toReal]; exact hr0) (b i)
              rw [hr_toReal] at hbp; rw [← hbp]
              exact Real.rpow_le_one (norm_nonneg _) (hb i) hr0.le)
  have hsm_s (i : Fin n) :
      Measurable fun t : ℝ ↦ (if t ≤ R i then t ^ (r' / 2) else 0) * c i ^ r' :=
    (Measurable.ite measurableSet_Iic
      (measurable_id.pow_const (r' / 2)) measurable_const).mul measurable_const
  have hs_int (i : Fin n) : Integrable (fun s : Fin n → ℝ ↦
      (if s i ≤ R i then s i ^ (r' / 2) else 0) * c i ^ r') μs :=
    integrable_eval_pi (Integrable.mono'
      (integrable_const (max (R i) 0 ^ (r' / 2) * c i ^ r')) (hsm_s i).aestronglyMeasurable
      ((TauCeti.ae_nonneg_posStableMeasure (p' / 2)).mono fun t ht0 ↦ by
        change ‖(if t ≤ R i then t ^ (r' / 2) else 0) * c i ^ r'‖ ≤
          max (R i) 0 ^ (r' / 2) * c i ^ r'
        split_ifs with htR
        · rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg ht0 _)
            (Real.rpow_nonneg (hc_nn i) _))]
          exact mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow ht0 (htR.trans (le_max_left _ _)) (by linarith))
            (Real.rpow_nonneg (hc_nn i) _)
        · rw [zero_mul, norm_zero]
          exact mul_nonneg (Real.rpow_nonneg (le_max_right _ _) _)
            (Real.rpow_nonneg (hc_nn i) _))) i
  have hs_ae : ∀ᵐ s ∂μs, ∀ i : Fin n, 0 ≤ s i := ae_all_iff.2 fun i ↦
    (measurePreserving_eval (fun _ : Fin n ↦
      TauCeti.posStableMeasure (p' / 2)) i).quasiMeasurePreserving.ae
      (TauCeti.ae_nonneg_posStableMeasure (p' / 2))
  refine (integral_mono_ae hint_prod.integral_prod_left
    (integrable_finsetSum univ fun i _ ↦ hs_int i) (hs_ae.mono fun s hs ↦ hslice s hs)).trans ?_
  rw [integral_finsetSum _ fun i _ ↦ hs_int i]
  have hsi_le (i : Fin n) : ∫ s, (if s i ≤ R i then s i ^ (r' / 2) else 0) * c i ^ r' ∂μs ≤
      ((r' / 2) * TauCeti.posStableConst (p' / 2) / ((1 - rexp (-1)) * (r' / 2 - p' / 2))) *
        c i ^ p' := by
    rcases (hc_nn i).eq_or_lt with hci0 | hci_pos
    · simp [← hci0, Real.zero_rpow hr0.ne', Real.zero_rpow (by linarith : p' ≠ 0)]
    · rw [integral_eval_pi (f := fun t ↦ (if t ≤ R i then t ^ (r' / 2) else 0) * c i ^ r')
          (hsm_s i).aestronglyMeasurable i, integral_mul_const,
        show (fun t : ℝ ↦ if t ≤ R i then t ^ (r' / 2) else 0) =
          (Set.Iic (R i)).indicator (fun t ↦ t ^ (r' / 2)) by ext t; simp [Set.indicator],
        integral_indicator measurableSet_Iic]
      have hIic := integral_rpow_posStableMeasure_Iic_le (β := r' / 2) hα0 (by linarith)
        (by linarith) (Real.rpow_pos_of_pos hci_pos (-2 : ℝ))
      have hpow : R i ^ (r' / 2 - p' / 2) * c i ^ r' = c i ^ p' := by
        dsimp [R]; rw [← Real.rpow_mul hci_pos.le, ← Real.rpow_add hci_pos]; congr 1; ring
      exact (mul_le_mul_of_nonneg_right hIic (Real.rpow_nonneg hci_pos.le _)).trans_eq
        (by rw [mul_assoc, hpow])
  have : 0 < r' / 2 - p' / 2 := by linarith
  exact (sum_le_sum fun i _ ↦ hsi_le i).trans
    (by rw [← mul_sum]; exact mul_le_of_le_one_right (by positivity) hc_sum)

private lemma integral_norm_rStableSum_piLp_le {𝕜 G : Type*} [RCLike 𝕜] [Fintype G]
    {p' r' : ℝ} (hp1 : 1 < p') (hpr : p' < r') (hr2 : r' < 2) {n : ℕ}
    (c : Fin n → ℝ) (hc_nn : ∀ i, 0 ≤ c i) (hc_sum : ∑ i : Fin n, c i ^ p' ≤ 1)
    (b : Fin n → PiLp (ENNReal.ofReal r') (fun _ : G ↦ 𝕜)) (hb : ∀ i, ‖b i‖ ≤ 1) :
    ∫ ω : Fin n → ℝ × ℝ, ‖∑ i, (rStableSample (ω i) : 𝕜) • ((c i : 𝕜) • b i)‖
      ∂(Measure.pi fun _ : Fin n ↦ rStableBase p') ≤ stablePiLpConst p' r' := by
  classical
  have hr0 : 0 < r' := by linarith
  have : Fact (1 ≤ ENNReal.ofReal r') := ⟨ENNReal.one_le_ofReal.2 (by linarith)⟩
  have hα1 : p' / 2 < 1 := by linarith
  have hc_pos := TauCeti.posStableConst_pos (by linarith : 0 < p' / 2) hα1
  have he1 := one_sub_exp_neg_one_pos
  have : 0 < p' - 1 := by linarith
  let μn := Measure.pi fun _ : Fin n ↦ rStableBase p'
  let R : Fin n → ℝ := fun i ↦ c i ^ (-2 : ℝ)
  let tail : Fin n → ℝ × ℝ → ℝ := fun i u ↦ if R i < u.1 then rStableSample u else 0
  let trunc : Fin n → ℝ × ℝ → ℝ := fun i u ↦ if u.1 ≤ R i then rStableSample u else 0
  have hmeas_tl (i : Fin n) : Measurable (tail i) :=
    Measurable.ite (measurableSet_Ioi.preimage measurable_fst)
      continuous_rStableSample.measurable measurable_const
  have hmeas_tr (i : Fin n) : Measurable (trunc i) :=
    Measurable.ite (measurableSet_Iic.preimage measurable_fst)
      continuous_rStableSample.measurable measurable_const
  let Ztl : (Fin n → ℝ × ℝ) → PiLp (ENNReal.ofReal r') (fun _ : G ↦ 𝕜) :=
    fun ω ↦ ∑ i, (tail i (ω i) : 𝕜) • ((c i : 𝕜) • b i)
  let Ztr : (Fin n → ℝ × ℝ) → PiLp (ENNReal.ofReal r') (fun _ : G ↦ 𝕜) :=
    fun ω ↦ ∑ i, (trunc i (ω i) : 𝕜) • ((c i : 𝕜) • b i)
  obtain ⟨hZtr_rpow_int0, hZtr_rpow_le0⟩ :=
    integral_norm_rStable_trunc_rpow_le hp1 hpr hr2 c hc_nn hc_sum b hb
  have hZtr_rpow_int : Integrable (fun ω ↦ ‖Ztr ω‖ ^ r') μn := hZtr_rpow_int0
  have hZtr_rpow_le : ∫ ω, ‖Ztr ω‖ ^ r' ∂μn ≤ (r' / 2) * TauCeti.posStableConst (p' / 2) /
      ((1 - rexp (-1)) * (r' / 2 - p' / 2)) := hZtr_rpow_le0
  have hZtr_int : Integrable (fun ω ↦ ‖Ztr ω‖) μn :=
    Integrable.mono' ((integrable_const (1 : ℝ)).add hZtr_rpow_int)
      (Finset.stronglyMeasurable_fun_sum univ fun i _ ↦ (RCLike.continuous_ofReal.measurable.comp
        ((hmeas_tr i).comp (measurable_pi_apply i))).stronglyMeasurable.smul_const
        _).norm.aestronglyMeasurable (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (norm_nonneg _), Pi.add_apply]
        have h1r : (1 : ℝ) ≤ r' := by linarith
        simpa [Real.rpow_one] using rpow_le_one_add_rpow (norm_nonneg (Ztr ω)) zero_lt_one h1r)
  have hZtr_le : ∫ ω, ‖Ztr ω‖ ∂μn ≤ ((r' / 2) * TauCeti.posStableConst (p' / 2) /
      ((1 - rexp (-1)) * (r' / 2 - p' / 2))) ^ (1 / r') := by
    have heq : (fun ω ↦ (‖Ztr ω‖ ^ r') ^ (1 / r')) = fun ω ↦ ‖Ztr ω‖ := funext fun ω ↦ by
      rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hr0.ne', Real.rpow_one]
    have hj := integral_rpow_le_rpow_integral (μ := μn) (f := fun ω ↦ ‖Ztr ω‖ ^ r') (θ := 1 / r')
      (by positivity) ((div_lt_one hr0).2 (by linarith))
      (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hZtr_rpow_int (heq ▸ hZtr_int)
    rw [heq] at hj
    exact hj.trans (Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
      hZtr_rpow_le (by positivity))
  have htail_L1 (i : Fin n) : ∫ u, |tail i u| * c i ∂(rStableBase p') ≤
      ((TauCeti.posStableConst (p' / 2) / (1 - rexp (-1))) * (1 + 1 / (p' - 1))) * c i ^ p' := by
    rcases (hc_nn i).eq_or_lt with hci0 | hci_pos
    · simp [← hci0, Real.zero_rpow (by linarith : p' ≠ 0)]
    · rw [show (fun u : ℝ × ℝ ↦ |tail i u| * c i) = fun u ↦
          ((Set.Ioi (R i)).indicator (fun s ↦ √s) u.1) * (c i * |u.2|) by
          ext ⟨s, g⟩; by_cases hsR : R i < s
          · dsimp only [tail]; rw [ite_eq_left hsR, rStableSample, abs_mul,
              abs_of_nonneg (Real.sqrt_nonneg s), Set.indicator_of_mem (Set.mem_Ioi.2 hsR)]; ring
          · simp [tail, hsR],
        rStableBase, integral_prod_mul (f := fun s ↦ (Set.Ioi (R i)).indicator (fun s ↦ √s) s)
          (g := fun g ↦ c i * |g|), integral_indicator measurableSet_Ioi, integral_const_mul]
      have h1 := TauCeti.integral_sqrt_posStableMeasure_Ioi_le (by linarith) hα1
        (Real.rpow_pos_of_pos hci_pos (-2 : ℝ))
      rw [show 2 * (p' / 2) - 1 = p' - 1 by ring] at h1
      have hpow : R i ^ (1 / 2 - p' / 2) * c i = c i ^ p' := by
        dsimp [R]; rw [← Real.rpow_mul hci_pos.le, ← Real.rpow_add_one hci_pos.ne']; congr 1; ring
      exact (mul_le_mul h1 (mul_le_mul_of_nonneg_left integral_abs_gaussianReal_le_one hci_pos.le)
        (mul_nonneg hci_pos.le (integral_nonneg fun _ ↦ abs_nonneg _)) (by positivity)).trans_eq
        (by rw [mul_one, mul_assoc, hpow])
  have hZtl_term (i : Fin n) : Integrable (fun ω : Fin n → ℝ × ℝ ↦ |tail i (ω i)| * c i) μn :=
    integrable_eval_pi (Integrable.mono'
      ((integrable_abs_rStableSample hp1 (hpr.trans hr2)).mul_const (c i))
      ((continuous_abs.measurable.comp (hmeas_tl i)).mul measurable_const).aestronglyMeasurable
      (Eventually.of_forall fun u ↦ by
        change ‖|tail i u| * c i‖ ≤ |rStableSample u| * c i
        rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (hc_nn i))]
        exact mul_le_mul_of_nonneg_right (by dsimp [tail]; split_ifs <;> simp) (hc_nn i))) i
  have hpt (ω : Fin n → ℝ × ℝ) : ‖Ztl ω‖ ≤ ∑ i, |tail i (ω i)| * c i :=
    (norm_sum_le _ _).trans (sum_le_sum fun i _ ↦ by
      rw [norm_smul, norm_smul, RCLike.norm_ofReal, RCLike.norm_ofReal, abs_of_nonneg (hc_nn i)]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (hc_nn i) (hb i)) (abs_nonneg _))
  have hZtl_int : Integrable (fun ω ↦ ‖Ztl ω‖) μn :=
    Integrable.mono' (integrable_finsetSum univ fun i _ ↦ hZtl_term i)
      (Finset.stronglyMeasurable_fun_sum univ fun i _ ↦ (RCLike.continuous_ofReal.measurable.comp
        ((hmeas_tl i).comp (measurable_pi_apply i))).stronglyMeasurable.smul_const
        _).norm.aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hpt ω)
  have hZtl_le : ∫ ω, ‖Ztl ω‖ ∂μn ≤
      (TauCeti.posStableConst (p' / 2) / (1 - rexp (-1))) * (1 + 1 / (p' - 1)) := by
    refine (integral_mono hZtl_int (integrable_finsetSum univ fun i _ ↦ hZtl_term i) hpt).trans ?_
    rw [integral_finsetSum _ fun i _ ↦ hZtl_term i]
    refine (sum_le_sum fun i _ ↦ (integral_eval_pi (f := fun u ↦ |tail i u| * c i)
      ((continuous_abs.measurable.comp (hmeas_tl i)).mul measurable_const).aestronglyMeasurable
      i).trans_le (htail_L1 i)).trans ?_
    rw [← mul_sum]; exact mul_le_of_le_one_right (by positivity) hc_sum
  have hZ_int := (integrable_norm_rStable_sum hp1 (hpr.trans hr2) (fun i ↦ (c i : 𝕜) • b i)).congr
    (Eventually.of_forall fun ω ↦ congrArg norm <| sum_congr rfl fun i _ ↦
      RCLike.real_smul_eq_coe_smul (K := 𝕜) _ _)
  have htri : ∫ ω, ‖∑ i, (rStableSample (ω i) : 𝕜) • ((c i : 𝕜) • b i)‖ ∂μn ≤
      (∫ ω, ‖Ztr ω‖ ∂μn) + ∫ ω, ‖Ztl ω‖ ∂μn := by
    rw [← integral_add hZtr_int hZtl_int]
    refine integral_mono hZ_int (hZtr_int.add hZtl_int) fun ω ↦ ?_
    rw [show ∑ i, (rStableSample (ω i) : 𝕜) • ((c i : 𝕜) • b i) = Ztr ω + Ztl ω by
      dsimp only [Ztr, Ztl, trunc, tail]; rw [← sum_add_distrib]
      refine sum_congr rfl fun i _ ↦ ?_
      rw [← add_smul]; congr 1; rw [← RCLike.ofReal_add]; congr 1; split_ifs <;> linarith]
    exact norm_add_le _ _
  unfold stablePiLpConst; linarith

private lemma summingENorm_two_piLp_top_to_two {𝕜 F G : Type*} [RCLike 𝕜] [Fintype F] [Fintype G]
    (V : PiLp ∞ (fun _ : F ↦ 𝕜) →L[𝕜] PiLp 2 (fun _ : G ↦ 𝕜)) :
    V.summingENorm 2 ≤ ENNReal.ofReal (16 * ‖V‖) := by
  classical
  rw [ContinuousLinearMap.summingENorm_le_ofReal_iff (by positivity)]; intro n x
  let Sₗ : lp (fun _ : F ↦ 𝕜) 1 →ₗ[𝕜] EuclideanSpace 𝕜 (Fin n) :=
    { toFun := fun z ↦ WithLp.toLp 2 (fun i : Fin n ↦ ∑ k : F, z k * (x i).ofLp k)
      map_add' := fun _ _ ↦ by ext i; simp [add_mul, sum_add_distrib]
      map_smul' := fun _ _ ↦ by ext i; simp [mul_sum, mul_assoc] }
  have hS_bound (z : lp (fun _ : F ↦ 𝕜) 1) : ‖Sₗ z‖ ≤ TauCeti.weakLpNorm (𝕜 := 𝕜) 2 x * ‖z‖ := by
    rcases (norm_nonneg (Sₗ z)).eq_or_lt with h0 | hpos
    · rw [← h0]; positivity
    · refine le_of_mul_le_mul_left ?_ hpos; rw [← sq, EuclideanSpace.norm_sq_eq]
      have hcoord_w (k : F) :
          √(∑ i : Fin n, ‖(x i).ofLp k‖ ^ 2) ≤ TauCeti.weakLpNorm (𝕜 := 𝕜) 2 x := by
        simpa [PiLp.norm_eq_of_L2] using weakLpNorm_piLp_top_coord_le (p := 2) x k
      have hinner : ∑ i : Fin n, ‖(Sₗ z).ofLp i‖ ^ 2 =
          RCLike.re (∑ k : F, z k * ∑ i : Fin n, starRingEnd 𝕜 ((Sₗ z).ofLp i) * (x i).ofLp k) := by
        rw [show ∑ i : Fin n, ‖(Sₗ z).ofLp i‖ ^ 2 =
            RCLike.re (∑ i : Fin n, starRingEnd 𝕜 ((Sₗ z).ofLp i) * (Sₗ z).ofLp i) by
          rw [map_sum]; exact sum_congr rfl fun i _ ↦ by
            rw [RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re]]
        congr 1; rw [show ∑ i : Fin n, starRingEnd 𝕜 ((Sₗ z).ofLp i) * (Sₗ z).ofLp i =
            ∑ i : Fin n, ∑ k : F, z k * (starRingEnd 𝕜 ((Sₗ z).ofLp i) * (x i).ofLp k) from
          sum_congr rfl fun i _ ↦ by
            change starRingEnd 𝕜 ((Sₗ z).ofLp i) * ∑ k : F, z k * (x i).ofLp k = _
            rw [mul_sum]; exact sum_congr rfl fun k _ ↦ by ring, sum_comm]
        exact sum_congr rfl fun k _ ↦ (mul_sum _ _ _).symm
      rw [hinner]
      have hz_norm : ∑ k : F, ‖z k‖ = ‖z‖ := by
        simpa [tsum_fintype] using (lp.hasSum_norm_one z).tsum_eq
      calc RCLike.re (∑ k : F, z k * ∑ i : Fin n, starRingEnd 𝕜 ((Sₗ z).ofLp i) * (x i).ofLp k)
          ≤ ∑ k : F, ‖z k‖ * ‖∑ i : Fin n, starRingEnd 𝕜 ((Sₗ z).ofLp i) * (x i).ofLp k‖ :=
            (RCLike.re_le_norm _).trans <|
              (norm_sum_le _ _).trans (sum_le_sum fun _ _ ↦ by rw [norm_mul])
        _ ≤ ∑ k : F, ‖z k‖ * (‖Sₗ z‖ * TauCeti.weakLpNorm (𝕜 := 𝕜) 2 x) :=
            sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (by
              calc ‖∑ i : Fin n, starRingEnd 𝕜 ((Sₗ z).ofLp i) * (x i).ofLp k‖
                  ≤ ∑ i : Fin n, ‖(Sₗ z).ofLp i‖ * ‖(x i).ofLp k‖ := (norm_sum_le _ _).trans <|
                      sum_le_sum fun _ _ ↦ by rw [norm_mul, starRingEnd_apply, norm_star]
                _ ≤ √(∑ i : Fin n, ‖(Sₗ z).ofLp i‖ ^ 2) * √(∑ i : Fin n, ‖(x i).ofLp k‖ ^ 2) :=
                    Real.sum_mul_le_sqrt_mul_sqrt _ _ _
                _ ≤ ‖Sₗ z‖ * TauCeti.weakLpNorm (𝕜 := 𝕜) 2 x := by
                    rw [← EuclideanSpace.norm_sq_eq, Real.sqrt_sq (norm_nonneg _)]
                    exact mul_le_mul_of_nonneg_left (hcoord_w k) (norm_nonneg _)) (norm_nonneg _)
        _ = ‖Sₗ z‖ * (TauCeti.weakLpNorm (𝕜 := 𝕜) 2 x * ‖z‖) := by rw [← sum_mul, hz_norm]; ring
  let S := Sₗ.mkContinuous (TauCeti.weakLpNorm (𝕜 := 𝕜) 2 x) hS_bound
  have hS_norm : ‖S‖ ≤ TauCeti.weakLpNorm (𝕜 := 𝕜) 2 x :=
    Sₗ.mkContinuous_norm_le (apply_nonneg _ _) hS_bound
  let v : G → lp (fun _ : F ↦ 𝕜) 1 := fun j ↦
    ∑ k : F, (V (PiLp.single ∞ k 1)).ofLp j • lp.single (E := fun _ : F ↦ 𝕜) 1 k (1 : 𝕜)
  have hSv (j : G) (i : Fin n) : (S (v j)).ofLp i = (V (x i)).ofLp j := by
    have hv_k (k : F) : v j k = (V (PiLp.single ∞ k 1)).ofLp j := by
      let ev : lp (fun _ : F ↦ 𝕜) 1 →+ 𝕜 := ⟨⟨fun f ↦ f k, rfl⟩, fun _ _ ↦ rfl⟩
      change ev (∑ m : F, (V (PiLp.single ∞ m 1)).ofLp j •
        lp.single (E := fun _ : F ↦ 𝕜) 1 m 1) = _
      rw [map_sum, sum_eq_single k (fun m _ hmk ↦ by
        change (V (PiLp.single ∞ m 1)).ofLp j * (lp.single (E := fun _ : F ↦ 𝕜) 1 m (1 : 𝕜) k) = 0
        simp [lp.single_apply, hmk.symm]) (fun h ↦ absurd (mem_univ k) h)]
      change (V (PiLp.single ∞ k 1)).ofLp j * (lp.single (E := fun _ : F ↦ 𝕜) 1 k (1 : 𝕜) k) = _
      simp [lp.single_apply]
    change ∑ k : F, v j k * (x i).ofLp k = _
    rw [piLp_top_expand V (x i) j]; exact sum_congr rfl fun k _ ↦ by rw [hv_k k, mul_comm]
  have hv_weak : TauCeti.weakLpNorm (𝕜 := 𝕜) 2 v ≤ ‖V‖ := by
    rw [TauCeti.weakLpNorm_le_iff 2 v (norm_nonneg V)]; intro φ
    let f : PiLp ∞ (fun _ : F ↦ 𝕜) := WithLp.toLp ∞ (fun k ↦ φ (lp.single 1 k 1))
    have hf_norm : ‖f‖ ≤ ‖φ‖ := by
      rw [PiLp.norm_eq_ciSup]; refine Real.iSup_le (fun k ↦ ?_) (norm_nonneg φ)
      calc ‖φ (lp.single 1 k 1)‖ ≤ ‖φ‖ * ‖lp.single (E := fun _ : F ↦ 𝕜) 1 k 1‖ := φ.le_opNorm _
        _ = ‖φ‖ := by rw [lp.norm_single one_pos, norm_one, mul_one]
    rw [show ‖WithLp.toLp 2 (fun j : G ↦ φ (v j))‖ = ‖V f‖ from congrArg norm <| by
      ext j; dsimp [v]; rw [map_sum, piLp_top_expand V f j]
      exact sum_congr rfl fun k _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]]
    exact (V.le_opNorm f).trans (mul_le_mul_of_nonneg_left hf_norm (norm_nonneg V))
  have hS2 : S.summingENorm 2 ≤ ENNReal.ofReal (16 * ‖S‖) :=
    (S.summingENorm_le_summingENorm_of_exponent_le one_le_two).trans
      (lp.summingENorm_one_to_innerProductSpace S)
  have htoReal : (S.summingENorm 2).toReal ≤ 16 * ‖S‖ := by
    simpa [ENNReal.toReal_ofReal (by positivity : 0 ≤ 16 * ‖S‖)] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hS2
  have hLHS : ‖WithLp.toLp 2 (fun i : Fin n ↦ V (x i))‖ =
      ‖WithLp.toLp 2 (fun j : G ↦ S (v j))‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2, Real.sq_sqrt (sum_nonneg fun _ _ ↦ sq_nonneg _),
      Real.sq_sqrt (sum_nonneg fun _ _ ↦ sq_nonneg _)]
    have h1 (i : Fin n) : ‖V (x i)‖ ^ 2 = ∑ j : G, ‖(V (x i)).ofLp j‖ ^ 2 := by
      rw [PiLp.norm_eq_of_L2, Real.sq_sqrt (sum_nonneg fun _ _ ↦ sq_nonneg _)]
    have h2 (j : G) : ‖S (v j)‖ ^ 2 = ∑ i : Fin n, ‖(S (v j)).ofLp i‖ ^ 2 :=
      EuclideanSpace.norm_sq_eq _
    change ∑ i : Fin n, ‖V (x i)‖ ^ 2 = ∑ j : G, ‖S (v j)‖ ^ 2
    simp_rw [h1, h2, hSv]; exact sum_comm
  calc ‖WithLp.toLp 2 (fun i : Fin n ↦ V (x i))‖
      ≤ (S.summingENorm 2).toReal * TauCeti.weakLpNorm (𝕜 := 𝕜) 2 v :=
        hLHS.trans_le (ContinuousLinearMap.norm_toLp_le_toReal_summingENorm_mul
          (hS2.trans_lt ENNReal.ofReal_lt_top).ne v)
    _ ≤ (16 * TauCeti.weakLpNorm (𝕜 := 𝕜) 2 x) * ‖V‖ :=
        (mul_le_mul htoReal hv_weak (apply_nonneg _ _) (by positivity)).trans (by gcongr)
    _ = 16 * ‖V‖ * TauCeti.weakLpNorm (𝕜 := 𝕜) 2 x := by ring

private lemma exists_dual_weights_piLp {𝕜 G : Type*} [RCLike 𝕜] [Fintype G]
    {r : ℝ≥0∞} [Fact (1 ≤ r)] (hr2 : 2 < r.toReal) (y : PiLp r (fun _ : G ↦ 𝕜)) :
    ∃ b : PiLp (ENNReal.ofReal (r.toReal / (r.toReal - 1))) (fun _ : G ↦ 𝕜),
      ‖b‖ ≤ 1 ∧ ∑ j : G, b.ofLp j * y.ofLp j = (‖y‖ : 𝕜) := by
  let R := r.toReal; let R' := R / (R - 1)
  have hR0 : 0 < R := by linarith
  have hR'0 : 0 < R' := div_pos hR0 (by linarith)
  have : Fact (1 ≤ ENNReal.ofReal R') :=
    ⟨ENNReal.one_le_ofReal.2 ((one_le_div (by linarith)).2 (by linarith))⟩
  have hR'_toReal : (ENNReal.ofReal R').toReal = R' := ENNReal.toReal_ofReal hR'0.le
  have hRconj : R.HolderConjugate R' :=
    ⟨by dsimp only [R']; field_simp [hR0.ne', show R - 1 ≠ 0 by linarith]; ring, hR0, hR'0⟩
  by_cases h0 : ‖y‖ = 0
  · exact ⟨0, by simp, by simp [h0]⟩
  · have hpos : 0 < ‖y‖ := (norm_nonneg _).lt_of_ne' h0
    let b : PiLp (ENNReal.ofReal R') (fun _ : G ↦ 𝕜) := WithLp.toLp _ fun j ↦
      (((‖y.ofLp j‖ ^ (R - 2) / ‖y‖ ^ (R - 1) : ℝ) : 𝕜) * starRingEnd 𝕜 (y.ofLp j))
    refine ⟨b, ?_, ?_⟩
    · rw [PiLp.norm_eq_sum (by rw [hR'_toReal]; exact hR'0), hR'_toReal]
      refine Real.rpow_le_one (sum_nonneg fun _ _ ↦ by positivity) (le_of_eq ?_) (by positivity)
      rw [show ∑ j : G, ‖b.ofLp j‖ ^ R' = ∑ j : G, ‖y.ofLp j‖ ^ R / ‖y‖ ^ R from
        sum_congr rfl fun j _ ↦ by
          dsimp [b]; rw [norm_mul, RCLike.norm_ofReal, abs_of_nonneg (div_nonneg
            (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg hpos.le _)), starRingEnd_apply,
            norm_star, div_mul_eq_mul_div, ← Real.rpow_add_one' (norm_nonneg _) (by linarith),
            show R - 2 + 1 = R - 1 by ring, Real.div_rpow (by positivity) (by positivity),
            ← Real.rpow_mul (norm_nonneg _), ← Real.rpow_mul hpos.le, hRconj.sub_one_mul_conj],
        ← sum_div, ← piLp_norm_rpow hR0 y, div_self (Real.rpow_pos_of_pos hpos R).ne']
    · rw [show ∑ j : G, b.ofLp j * y.ofLp j =
          ∑ j : G, ((‖y.ofLp j‖ ^ R / ‖y‖ ^ (R - 1) : ℝ) : 𝕜) from sum_congr rfl fun j _ ↦ by
        dsimp [b]; rw [mul_assoc, RCLike.conj_mul, ← RCLike.ofReal_pow, ← RCLike.ofReal_mul]
        congr 1; rw [div_mul_eq_mul_div]; congr 1
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_add' (norm_nonneg _) (by push_cast; linarith)]
        congr 1; push_cast; ring, ← RCLike.ofReal_sum, ← sum_div, ← piLp_norm_rpow hR0 y]
      congr 1; rw [← Real.rpow_sub hpos, sub_sub_cancel, Real.rpow_one]

private lemma rStable_norm_le_two_integral {𝕜 : Type*} [RCLike 𝕜] {p' : ℝ}
    (hp1 : 1 < p') (hp2 : p' < 2) {n : ℕ} (a : Fin n → 𝕜) :
    (∫ z : ℝ, |z| ∂(rStableLaw p')) * ‖WithLp.toLp (ENNReal.ofReal p') a‖ ≤
      2 * ∫ ω : Fin n → ℝ × ℝ, ‖∑ i : Fin n, a i * (rStableSample (ω i) : 𝕜)‖
        ∂(Measure.pi fun _ : Fin n ↦ rStableBase p') := by
  have hp0 : 0 < p' := by linarith
  have hp_toReal : (ENNReal.ofReal p').toReal = p' := ENNReal.toReal_ofReal hp0.le
  have : Fact (1 ≤ ENNReal.ofReal p') := ⟨ENNReal.one_le_ofReal.2 hp1.le⟩
  set κ := ∫ z : ℝ, |z| ∂(rStableLaw p')
  let μ_base := Measure.pi fun _ : Fin n ↦ rStableBase p'
  have hreal (v : Fin n → ℝ) : κ * ‖WithLp.toLp (ENNReal.ofReal p') v‖ =
      ∫ ω : Fin n → ℝ × ℝ, |∑ i : Fin n, v i * rStableSample (ω i)| ∂μ_base := by
    have h1 : ∫ θ : Fin n → ℝ, |∑ i : Fin n, v i * θ i|
          ∂(Measure.pi fun _ : Fin n ↦ rStableLaw p') =
        κ * ‖WithLp.toLp (ENNReal.ofReal p') v‖ := by
      have hmeas_lin : Measurable (fun θ : Fin n → ℝ ↦ ∑ i : Fin n, v i * θ i) :=
        Finset.measurable_sum univ fun i _ ↦ measurable_const.mul (measurable_pi_apply i)
      have hmeas_mul : Measurable (fun z : ℝ ↦ ‖WithLp.toLp (ENNReal.ofReal p') v‖ * z) :=
        measurable_const.mul measurable_id
      rw [← integral_map (μ := Measure.pi fun _ : Fin n ↦ rStableLaw p') hmeas_lin.aemeasurable
          continuous_abs.aestronglyMeasurable, rStableLaw_sum_eq hp1 hp2 v,
        integral_map hmeas_mul.aemeasurable continuous_abs.aestronglyMeasurable]
      simp_rw [abs_mul, abs_of_nonneg (norm_nonneg _)]; rw [integral_const_mul, mul_comm]
    have hmp : MeasurePreserving (fun ω : Fin n → ℝ × ℝ ↦ fun i ↦ rStableSample (ω i))
        μ_base (Measure.pi fun _ : Fin n ↦ rStableLaw p') :=
      measurePreserving_pi _ _ fun _ ↦ ⟨continuous_rStableSample.measurable, rfl⟩
    have hcont : Continuous fun θ : Fin n → ℝ ↦ |∑ i : Fin n, v i * θ i| :=
      (continuous_finsetSum _ fun i _ ↦ continuous_const.mul (continuous_apply i)).abs
    rw [← h1, ← hmp.map_eq, integral_map hmp.measurable.aemeasurable hcont.aestronglyMeasurable]
  have hint_a : Integrable (fun ω : Fin n → ℝ × ℝ ↦
      ‖∑ i : Fin n, a i * (rStableSample (ω i) : 𝕜)‖) μ_base :=
    (integrable_norm_rStable_sum hp1 hp2 a).congr (Eventually.of_forall fun ω ↦
      congrArg norm <| sum_congr rfl fun i _ ↦ by
        rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), smul_eq_mul, mul_comm])
  have hint_r (v : Fin n → ℝ) : Integrable (fun ω : Fin n → ℝ × ℝ ↦
      |∑ i : Fin n, v i * rStableSample (ω i)|) μ_base :=
    (integrable_norm_rStable_sum hp1 hp2 v).congr
      (Eventually.of_forall fun ω ↦ by simp [Real.norm_eq_abs, smul_eq_mul, mul_comm])
  have hre_im : ‖WithLp.toLp (ENNReal.ofReal p') a‖ ≤
      ‖WithLp.toLp (ENNReal.ofReal p') (fun i ↦ RCLike.re (a i))‖ +
        ‖WithLp.toLp (ENNReal.ofReal p') (fun i ↦ RCLike.im (a i))‖ := by
    have htri := norm_add_le (WithLp.toLp (ENNReal.ofReal p') (fun i ↦ |RCLike.re (a i)|))
      (WithLp.toLp (ENNReal.ofReal p') (fun i ↦ |RCLike.im (a i)|))
    have hre_abs : ‖WithLp.toLp (ENNReal.ofReal p') (fun i ↦ |RCLike.re (a i)|)‖ =
        ‖WithLp.toLp (ENNReal.ofReal p') (fun i ↦ RCLike.re (a i))‖ := by
      simpa [Real.norm_eq_abs] using
        PiLp.norm_norm (WithLp.toLp (ENNReal.ofReal p') (fun i ↦ RCLike.re (a i)))
    have him_abs : ‖WithLp.toLp (ENNReal.ofReal p') (fun i ↦ |RCLike.im (a i)|)‖ =
        ‖WithLp.toLp (ENNReal.ofReal p') (fun i ↦ RCLike.im (a i))‖ := by
      simpa [Real.norm_eq_abs] using
        PiLp.norm_norm (WithLp.toLp (ENNReal.ofReal p') (fun i ↦ RCLike.im (a i)))
    rw [hre_abs, him_abs] at htri
    exact (piLp_norm_mono (y := fun i ↦ |RCLike.re (a i)| + |RCLike.im (a i)|)
      (by rw [hp_toReal]; exact hp0) fun i ↦ by
      rw [Real.norm_of_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))]
      conv_lhs => rw [← RCLike.re_add_im (a i)]
      refine (norm_add_le _ _).trans (add_le_add (by rw [RCLike.norm_ofReal]) ?_)
      by_cases hI : (RCLike.I : 𝕜) = 0
      · rw [hI, mul_zero, norm_zero]; exact abs_nonneg _
      · rw [norm_mul, RCLike.norm_ofReal, RCLike.norm_I_of_ne_zero hI, mul_one]).trans htri
  calc κ * ‖WithLp.toLp (ENNReal.ofReal p') a‖
      ≤ (∫ ω, |∑ i : Fin n, RCLike.re (a i) * rStableSample (ω i)| ∂μ_base) +
          ∫ ω, |∑ i : Fin n, RCLike.im (a i) * rStableSample (ω i)| ∂μ_base := by
        rw [← hreal, ← hreal, ← mul_add]
        exact mul_le_mul_of_nonneg_left hre_im (integral_nonneg fun _ ↦ abs_nonneg _)
    _ ≤ (∫ ω, ‖∑ i : Fin n, a i * (rStableSample (ω i) : 𝕜)‖ ∂μ_base) +
          ∫ ω, ‖∑ i : Fin n, a i * (rStableSample (ω i) : 𝕜)‖ ∂μ_base :=
        add_le_add
          (integral_mono (hint_r _) hint_a fun ω ↦ by
            rw [show ∑ i, RCLike.re (a i) * rStableSample (ω i) =
                RCLike.re (∑ i, a i * (rStableSample (ω i) : 𝕜)) by
              rw [map_sum]; exact sum_congr rfl fun i _ ↦ by
                rw [RCLike.mul_re, RCLike.ofReal_re, RCLike.ofReal_im, mul_zero, sub_zero]]
            exact RCLike.abs_re_le_norm _)
          (integral_mono (hint_r _) hint_a fun ω ↦ by
            rw [show ∑ i, RCLike.im (a i) * rStableSample (ω i) =
                RCLike.im (∑ i, a i * (rStableSample (ω i) : 𝕜)) by
              rw [map_sum]; exact sum_congr rfl fun i _ ↦ by
                rw [RCLike.mul_im, RCLike.ofReal_re, RCLike.ofReal_im, mul_zero, zero_add]]
            exact RCLike.abs_im_le_norm _)
    _ = _ := by ring

private lemma sum_norm_pair_le_opNorm_mul {𝕜 F G : Type*} [RCLike 𝕜] [Fintype F] [DecidableEq F]
    [Fintype G] {r : ℝ≥0∞} [Fact (1 ≤ r)] (hr2 : 2 < r.toReal)
    (V : PiLp ∞ (fun _ : F ↦ 𝕜) →L[𝕜] PiLp r (fun _ : G ↦ 𝕜))
    (y : PiLp (ENNReal.ofReal (r.toReal / (r.toReal - 1))) (fun _ : G ↦ 𝕜)) :
    ∑ k : F, ‖∑ j : G, y.ofLp j * (V (PiLp.single ∞ k 1)).ofLp j‖ ≤ ‖V‖ * ‖y‖ := by
  let R := r.toReal; let R' := R / (R - 1)
  have hR0 : 0 < R := by linarith
  have hR'0 : 0 < R' := div_pos hR0 (by linarith)
  have : Fact (1 ≤ ENNReal.ofReal R') :=
    ⟨ENNReal.one_le_ofReal.2 ((one_le_div (by linarith)).2 (by linarith))⟩
  have hR'_toReal : (ENNReal.ofReal R').toReal = R' := ENNReal.toReal_ofReal hR'0.le
  have hRconj : R.HolderConjugate R' :=
    ⟨by dsimp only [R']; field_simp [hR0.ne', show R - 1 ≠ 0 by linarith]; ring, hR0, hR'0⟩
  choose σ hσ_norm hσ_mul using fun k : F ↦
    RCLike.exists_norm_eq_mul_self (∑ j : G, y.ofLp j * (V (PiLp.single ∞ k 1)).ofLp j)
  let f : PiLp ∞ (fun _ : F ↦ 𝕜) := WithLp.toLp ∞ σ
  have hf_norm : ‖f‖ ≤ 1 := by
    rw [PiLp.norm_eq_ciSup]; exact Real.iSup_le (fun k ↦ (hσ_norm k).le) zero_le_one
  rw [show ∑ k : F, ‖∑ j : G, y.ofLp j * (V (PiLp.single ∞ k 1)).ofLp j‖ =
      RCLike.re (∑ j : G, y.ofLp j * (V f).ofLp j) by
    rw [show ∑ k : F, ‖∑ j : G, y.ofLp j * (V (PiLp.single ∞ k 1)).ofLp j‖ =
        RCLike.re (∑ k : F, σ k * ∑ j : G, y.ofLp j * (V (PiLp.single ∞ k 1)).ofLp j) by
      rw [map_sum]; exact sum_congr rfl fun k _ ↦ by rw [← hσ_mul k, RCLike.ofReal_re]]
    congr 1; simp_rw [mul_sum]; rw [sum_comm]; refine sum_congr rfl fun j _ ↦ ?_
    rw [piLp_top_expand V f j, mul_sum]; exact sum_congr rfl fun k _ ↦ by dsimp [f]; ring]
  have hhold := Real.inner_le_Lp_mul_Lq (univ : Finset G)
    (fun j ↦ ‖y.ofLp j‖) (fun j ↦ ‖(V f).ofLp j‖) hRconj.symm
  rw [show (∑ j : G, |‖y.ofLp j‖| ^ R') ^ (1 / R') = ‖y‖ by
        rw [PiLp.norm_eq_sum (by rw [hR'_toReal]; exact hR'0), hR'_toReal]
        congr 1; exact sum_congr rfl fun _ _ ↦ by rw [abs_norm],
      show (∑ j : G, |‖(V f).ofLp j‖| ^ R) ^ (1 / R) = ‖V f‖ by
        rw [PiLp.norm_eq_sum hR0]; congr 1; exact sum_congr rfl fun _ _ ↦ by rw [abs_norm]] at hhold
  have hVf : ‖V f‖ ≤ ‖V‖ :=
    (V.le_opNorm f).trans (mul_le_of_le_one_right (norm_nonneg V) hf_norm)
  exact ((RCLike.re_le_norm _).trans <| ((norm_sum_le _ _).trans
    (sum_le_sum fun _ _ ↦ by rw [norm_mul])).trans hhold).trans (by nlinarith [norm_nonneg y])

namespace ContinuousLinearMap

/-- **Maurey's `ℓ_∞(F) → ℓ_r(G)` `p`-summing theorem (`2 ≤ r < p < ∞`).** There exists a constant
`C(p, r) ≥ 0`, independent of finite index types `F, G`, such that every bounded linear operator
`V : PiLp ∞ (fun _ : F ↦ 𝕜) →L[𝕜] PiLp r (fun _ : G ↦ 𝕜)` satisfies
`V.summingENorm p ≤ ENNReal.ofReal (C * ‖V‖)`. -/
theorem exists_summingENorm_piLp_top_le.{u, v} {𝕜 : Type*} [RCLike 𝕜]
    {p r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ r)]
    (hr2 : 2 ≤ r) (hrp : r < p) (hp_top : p ≠ ∞) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {F : Type u} {G : Type v} [Fintype F] [Fintype G]
        (V : PiLp ∞ (fun _ : F ↦ 𝕜) →L[𝕜] PiLp r (fun _ : G ↦ 𝕜)),
        V.summingENorm p ≤ ENNReal.ofReal (C * ‖V‖) := by
  classical
  rcases hr2.eq_or_lt with rfl | hr2_lt
  · exact ⟨16, by norm_num, fun V ↦
      (V.summingENorm_le_summingENorm_of_exponent_le hrp.le).trans
        (summingENorm_two_piLp_top_to_two V)⟩
  · set R := r.toReal; set P := p.toReal
    have hR2 : 2 < R := by
      simpa using (ENNReal.toReal_lt_toReal ENNReal.ofNat_ne_top (ne_top_of_lt hrp)).2 hr2_lt
    have hRP : R < P := ENNReal.toReal_strict_mono hp_top hrp
    have hP0 : 0 < P := by linarith
    set R' := R / (R - 1); set P' := P / (P - 1)
    have hPconj : P.HolderConjugate P' :=
      ⟨by dsimp only [P']; field_simp [hP0.ne', show P - 1 ≠ 0 by linarith]; ring,
        hP0, div_pos hP0 (by linarith)⟩
    have hP'1 : 1 < P' := (one_lt_div (by linarith)).2 (by linarith)
    have hR'2 : R' < 2 := (div_lt_iff₀ (by linarith)).2 (by linarith)
    have hP'R' : P' < R' := by rw [div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith
    have hP'0 : 0 < P' := by linarith
    have : Fact (1 ≤ ENNReal.ofReal P') := ⟨ENNReal.one_le_ofReal.2 hP'1.le⟩
    have : Fact (1 ≤ ENNReal.ofReal R') := ⟨ENNReal.one_le_ofReal.2 (hP'1.trans hP'R').le⟩
    have hP'_toReal : (ENNReal.ofReal P').toReal = P' := ENNReal.toReal_ofReal hP'0.le
    set κ := ∫ z : ℝ, |z| ∂(rStableLaw P')
    have hκ_pos : 0 < κ := by
      rw [show κ = (∫ s, √s ∂(TauCeti.posStableMeasure (P' / 2))) *
          ∫ g : ℝ, |g| ∂(gaussianReal 0 1) by
        dsimp only [κ, rStableLaw]
        rw [integral_map continuous_rStableSample.measurable.aemeasurable
            continuous_abs.aestronglyMeasurable,
          show (fun u : ℝ × ℝ ↦ |rStableSample u|) = fun u ↦ √u.1 * |u.2| by
            ext ⟨s, g⟩; simp [rStableSample, abs_mul, abs_of_nonneg (Real.sqrt_nonneg s)],
          rStableBase, integral_prod_mul (f := fun s : ℝ ↦ √s) (g := fun g : ℝ ↦ |g|)]]
      exact mul_pos (TauCeti.integral_sqrt_posStableMeasure_pos (by linarith) (by linarith))
        TauCeti.integral_abs_gaussianReal_pos
    set C := 2 * stablePiLpConst P' R' / κ
    have hC_nn : 0 ≤ C :=
      div_nonneg (mul_nonneg zero_le_two (stablePiLpConst_nonneg hP'1 hP'R' hR'2)) hκ_pos.le
    refine ⟨C, hC_nn, fun {F G} _ _ V ↦ ?_⟩
    rw [ContinuousLinearMap.summingENorm_le_ofReal_iff (mul_nonneg hC_nn (norm_nonneg V))]
    intro n x
    set L := ‖WithLp.toLp p (fun i : Fin n ↦ V (x i))‖
    have hL_nn : 0 ≤ L := norm_nonneg _
    rcases hL_nn.eq_or_lt with hL0 | hL_pos
    · rw [← hL0]; positivity
    have hL_pow : L ^ P = ∑ i : Fin n, ‖V (x i)‖ ^ P := piLp_norm_rpow hP0 _
    let c : Fin n → ℝ := fun i ↦ ‖V (x i)‖ ^ (P - 1) / L ^ (P - 1)
    have hc_nn (i : Fin n) : 0 ≤ c i := by positivity
    have hc_sum : ∑ i : Fin n, c i ^ P' ≤ 1 := le_of_eq <| by
      rw [show ∑ i : Fin n, c i ^ P' = ∑ i : Fin n, ‖V (x i)‖ ^ P / L ^ P from
        sum_congr rfl fun i _ ↦ by
          dsimp [c]; rw [Real.div_rpow (by positivity) (by positivity),
            ← Real.rpow_mul (norm_nonneg _), ← Real.rpow_mul hL_pos.le, hPconj.sub_one_mul_conj],
        ← sum_div, ← hL_pow, div_self (Real.rpow_pos_of_pos hL_pos P).ne']
    choose b hb_norm hb_pair using fun i : Fin n ↦ exists_dual_weights_piLp hR2 (V (x i))
    let a : F → Fin n → 𝕜 := fun k i ↦
      (c i : 𝕜) * ∑ j : G, (b i).ofLp j * (V (PiLp.single ∞ k 1)).ofLp j
    have hL_le_sum : L ≤ TauCeti.weakLpNorm (𝕜 := 𝕜) p x *
        ∑ k : F, ‖WithLp.toLp (ENNReal.ofReal P') (a k)‖ := by
      have hL_eq : (L : 𝕜) = ∑ k : F, ∑ i : Fin n, (x i).ofLp k * a k i := by
        rw [show (L : 𝕜) = ∑ i : Fin n, (c i : 𝕜) * (‖V (x i)‖ : 𝕜) by
          simp_rw [← RCLike.ofReal_mul]; rw [← RCLike.ofReal_sum]; congr 1
          rw [show ∑ i : Fin n, c i * ‖V (x i)‖ = ∑ i : Fin n, ‖V (x i)‖ ^ P / L ^ (P - 1) from
            sum_congr rfl fun i _ ↦ by
              dsimp [c]; rw [div_mul_eq_mul_div]; congr 1
              rw [← Real.rpow_add_one' (norm_nonneg _) (by linarith), sub_add_cancel],
            ← sum_div, ← hL_pow, ← Real.rpow_sub hL_pos, sub_sub_cancel, Real.rpow_one], sum_comm]
        refine sum_congr rfl fun i _ ↦ ?_; rw [← hb_pair i]
        rw [show ∑ j : G, (b i).ofLp j * (V (x i)).ofLp j =
            ∑ k : F, (x i).ofLp k * ∑ j : G, (b i).ofLp j * (V (PiLp.single ∞ k 1)).ofLp j by
          simp_rw [piLp_top_expand V (x i), mul_sum]; rw [sum_comm]
          exact sum_congr rfl fun k _ ↦ sum_congr rfl fun j _ ↦ by ring, mul_sum]
        exact sum_congr rfl fun k _ ↦ by dsimp [a]; ring
      rw [show L = ‖(L : 𝕜)‖ by rw [RCLike.norm_ofReal, abs_of_pos hL_pos], hL_eq, mul_sum]
      refine (norm_sum_le _ _).trans (sum_le_sum fun k _ ↦ ?_)
      have hcoord_w : (∑ i : Fin n, ‖(x i).ofLp k‖ ^ P) ^ (1 / P) ≤
          TauCeti.weakLpNorm (𝕜 := 𝕜) p x := by
        simpa [PiLp.norm_eq_sum hP0] using weakLpNorm_piLp_top_coord_le (p := p) x k
      have hhold := Real.inner_le_Lp_mul_Lq (univ : Finset (Fin n))
        (fun i ↦ ‖(x i).ofLp k‖) (fun i ↦ ‖a k i‖) hPconj
      rw [show (∑ i : Fin n, |‖(x i).ofLp k‖| ^ P) ^ (1 / P) =
            (∑ i : Fin n, ‖(x i).ofLp k‖ ^ P) ^ (1 / P) by
            congr 1; exact sum_congr rfl fun _ _ ↦ by rw [abs_norm],
          show (∑ i : Fin n, |‖a k i‖| ^ P') ^ (1 / P') =
            ‖WithLp.toLp (ENNReal.ofReal P') (a k)‖ by
            rw [PiLp.norm_eq_sum (by rw [hP'_toReal]; exact hP'0), hP'_toReal]
            congr 1; exact sum_congr rfl fun _ _ ↦ by rw [abs_norm]] at hhold
      exact ((norm_sum_le _ _).trans (sum_le_sum fun _ _ ↦ by rw [norm_mul])).trans <|
        hhold.trans (mul_le_mul_of_nonneg_right hcoord_w (norm_nonneg _))
    let μ_base := Measure.pi fun _ : Fin n ↦ rStableBase P'
    have hint_k (k : F) : Integrable (fun ω : Fin n → ℝ × ℝ ↦
        ‖∑ i : Fin n, a k i * (rStableSample (ω i) : 𝕜)‖) μ_base :=
      (integrable_norm_rStable_sum hP'1 (hP'R'.trans hR'2) (a k)).congr
        (Eventually.of_forall fun ω ↦ congrArg norm <| sum_congr rfl fun i _ ↦ by
          rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), smul_eq_mul, mul_comm])
    have hZ_int : Integrable (fun ω : Fin n → ℝ × ℝ ↦
        ‖∑ i : Fin n, (rStableSample (ω i) : 𝕜) • ((c i : 𝕜) • b i)‖) μ_base :=
      (integrable_norm_rStable_sum hP'1 (hP'R'.trans hR'2) (fun i ↦ (c i : 𝕜) • b i)).congr
        (Eventually.of_forall fun ω ↦ congrArg norm <| sum_congr rfl fun i _ ↦
          RCLike.real_smul_eq_coe_smul (K := 𝕜) _ _)
    have hpt_V (ω : Fin n → ℝ × ℝ) :
        ∑ k : F, ‖∑ i : Fin n, a k i * (rStableSample (ω i) : 𝕜)‖ ≤
          ‖V‖ * ‖∑ i : Fin n, (rStableSample (ω i) : 𝕜) • ((c i : 𝕜) • b i)‖ := by
      set y := ∑ i : Fin n, (rStableSample (ω i) : 𝕜) • ((c i : 𝕜) • b i)
      simp_rw [show ∀ k : F, ∑ i : Fin n, a k i * (rStableSample (ω i) : 𝕜) =
          ∑ j : G, y.ofLp j * (V (PiLp.single ∞ k 1)).ofLp j from fun k ↦ by
        have hy_j (j : G) : y.ofLp j =
            ∑ i : Fin n, (rStableSample (ω i) : 𝕜) * (c i : 𝕜) * (b i).ofLp j := by
          dsimp [y]; simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
            smul_eq_mul]; exact sum_congr rfl fun i _ ↦ by ring
        simp_rw [hy_j, sum_mul]; rw [sum_comm]; refine sum_congr rfl fun i _ ↦ ?_
        dsimp [a]; rw [mul_sum, sum_mul]; exact sum_congr rfl fun j _ ↦ by ring]
      exact sum_norm_pair_le_opNorm_mul hR2 V y
    have hsum_bound : κ * ∑ k : F, ‖WithLp.toLp (ENNReal.ofReal P') (a k)‖ ≤
        2 * (‖V‖ * stablePiLpConst P' R') :=
      calc κ * ∑ k : F, ‖WithLp.toLp (ENNReal.ofReal P') (a k)‖
          ≤ 2 * ∫ ω, ∑ k : F, ‖∑ i : Fin n, a k i * (rStableSample (ω i) : 𝕜)‖ ∂μ_base := by
            rw [mul_sum, integral_finsetSum _ fun k _ ↦ hint_k k, mul_sum]
            exact sum_le_sum fun k _ ↦ rStable_norm_le_two_integral hP'1 (hP'R'.trans hR'2) (a k)
        _ ≤ 2 * (‖V‖ * ∫ ω, ‖∑ i : Fin n, (rStableSample (ω i) : 𝕜) • ((c i : 𝕜) • b i)‖
              ∂μ_base) := by
            conv_rhs => rw [← integral_const_mul (μ := μ_base)]
            exact mul_le_mul_of_nonneg_left (integral_mono (integrable_finsetSum univ fun k _ ↦
              hint_k k) (hZ_int.const_mul ‖V‖) hpt_V) zero_le_two
        _ ≤ 2 * (‖V‖ * stablePiLpConst P' R') := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (integral_norm_rStableSum_piLp_le hP'1 hP'R' hR'2 c hc_nn
              hc_sum b hb_norm) (norm_nonneg V)) zero_le_two
    have hsum_div : ∑ k : F, ‖WithLp.toLp (ENNReal.ofReal P') (a k)‖ ≤ C * ‖V‖ := by
      rw [show C * ‖V‖ = (2 * (‖V‖ * stablePiLpConst P' R')) / κ by dsimp [C]; ring]
      exact (le_div_iff₀' hκ_pos).2 hsum_bound
    exact (hL_le_sum.trans (mul_le_mul_of_nonneg_left hsum_div (apply_nonneg _ _))).trans_eq
      (mul_comm _ _)

end ContinuousLinearMap

end MaureyLInftyLr

end
