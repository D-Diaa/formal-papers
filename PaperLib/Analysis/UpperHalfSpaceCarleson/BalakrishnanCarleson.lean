module

public import PaperLib.Analysis.UpperHalfSpaceCarleson.BalakrishnanEquiv

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Auxiliary Balakrishnan Carleson Seminorm Equivalence for `α ∈ (-1, 1)`

This module proves Lemma `\label{lem:uhc-balakrishnan}`(ii) and the harmonic inclusion chain of
Proposition `\label{prop:uhc-qspace-carleson}`(ii) on an arbitrary finite-dimensional real inner
product space `E`:

1. **Auxiliary Balakrishnan Carleson seminorm**
   `balakrishnanCarlesonSeminorm α u := harmonicCarlesonSeminorm α (balakrishnanOp α u)`, together
   with its exact isotropic dilation invariance `balakrishnanCarlesonSeminorm_isotropicDilation`.
2. **Two-sided seminorm equivalence `‖u‖_{ℋ^{α, 2}} ∼ ‖(-Δ)^{-α/2} u‖_{H^{α, 2}}` for all
   `α ∈ (-1, 1)`**:
   - `balakrishnanCarlesonSeminorm_le_scaledHarmonicCarlesonSeminorm`: for all harmonic `u`,
     `balakrishnanCarlesonSeminorm α u ≤ C₁(E, α) * scaledHarmonicCarlesonSeminorm α u`.
   - `scaledHarmonicCarlesonSeminorm_balakrishnanOp_neg_le`: for all harmonic `v`,
     `scaledHarmonicCarlesonSeminorm α (balakrishnanOp (-α) v) ≤ C₂ * harmonicCarlesonSeminorm α v`.
   - `scaledHarmonicCarlesonSeminorm_le_balakrishnanCarlesonSeminorm`: for all `u ∈ HB(E × (0, ∞))`,
     `scaledHarmonicCarlesonSeminorm α u ≤ C₂(E, α) * balakrishnanCarlesonSeminorm α u`.
   - `memScaledHarmonicCarleson_iff_memHarmonicCarleson_balakrishnanOp`: membership equivalence
     on `HB(E × (0, ∞))`.
3. **Nested harmonic Carleson inclusion chain**: for `0 < β < 1`,
   `ℋ^{-1, 2} ⊆ ℋ^{-β, 2} ⊆ H^{0, 2} (HMO) ⊆ ℋ^{β, 2} = HB`.

## Main declarations

* `MeasureTheory.balakrishnanCarlesonSeminorm`,
  `MeasureTheory.balakrishnanCarlesonSeminorm_isotropicDilation`.
* `MeasureTheory.balakrishnanCarlesonSeminorm_le_scaledHarmonicCarlesonSeminorm`.
-/

@[expose] public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Module Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace MeasureTheory

private lemma ennrpow_sq_half_bc (x : ℝ≥0∞) : (x ^ 2) ^ (1 / 2 : ℝ) = x := by
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num

private lemma ofReal_rpow_half_eq_sqrt_bc {a : ℝ} (ha : 0 ≤ a) :
    ENNReal.ofReal a ^ (1 / 2 : ℝ) = ENNReal.ofReal (Real.sqrt a) := by
  rw [ENNReal.ofReal_rpow_of_nonneg ha (by positivity), ← Real.sqrt_eq_rpow]

private lemma add_two_sq_le_bc (a b : ℝ≥0∞) : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
  by_cases ha : a = ⊤
  · subst ha; simp
  by_cases hb : b = ⊤
  · subst hb; simp
  lift a to ℝ≥0 using ha
  lift b to ℝ≥0 using hb
  norm_cast
  have h : ((a + b : ℝ≥0) : ℝ) ^ 2 ≤ (2 * (a ^ 2 + b ^ 2) : ℝ) := by
    push_cast; nlinarith [sq_nonneg ((a : ℝ) - b)]
  exact_mod_cast h

private lemma add_three_sq_le_bc (a b c : ℝ≥0∞) :
    (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
  by_cases ha : a = ⊤
  · subst ha; simp
  by_cases hb : b = ⊤
  · subst hb; simp
  by_cases hc : c = ⊤
  · subst hc; simp
  lift a to ℝ≥0 using ha
  lift b to ℝ≥0 using hb
  lift c to ℝ≥0 using hc
  norm_cast
  have h : ((a + b + c : ℝ≥0) : ℝ) ^ 2 ≤ (3 * (a ^ 2 + b ^ 2 + c ^ 2) : ℝ) := by
    push_cast
    nlinarith [sq_nonneg ((a : ℝ) - b), sq_nonneg ((b : ℝ) - c), sq_nonneg ((c : ℝ) - a)]
  exact_mod_cast h

private lemma lintegral_mul_sq_le {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {f g : α → ℝ≥0∞} (hf : AEMeasurable f μ) (hg : AEMeasurable g μ) :
    (∫⁻ a, f a * g a ∂μ) ^ 2 ≤ (∫⁻ a, f a ^ 2 ∂μ) * (∫⁻ a, g a ^ 2 ∂μ) := by
  have h := pow_le_pow_left'
    (ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two hf hg) 2
  rw [mul_pow] at h
  have hpow (x : ℝ≥0∞) : (x ^ (1 / 2 : ℝ)) ^ 2 = x := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
  simpa only [Pi.mul_apply, ENNReal.rpow_two, hpow] using h

private lemma measurable_indicator_of_continuousOn_isOpen {α β : Type*} [TopologicalSpace α]
    [MeasurableSpace α] [OpensMeasurableSpace α] [TopologicalSpace β] [MeasurableSpace β]
    [BorelSpace β] [Zero β] {U : Set α} (hU : IsOpen U) {f : α → β} (hf : ContinuousOn f U) :
    Measurable (U.indicator f) := by
  refine measurable_of_isOpen fun V hV ↦ ?_
  have h1 : IsOpen (U ∩ f ⁻¹' V) := hf.isOpen_inter_preimage hU hV
  have heq : (U.indicator f) ⁻¹' V = (U ∩ f ⁻¹' V) ∪ (Uᶜ ∩ {x : α | (0 : β) ∈ V}) := by
    ext x; by_cases hx : x ∈ U <;> simp [hx]
  rw [heq]
  refine h1.measurableSet.union (hU.measurableSet.compl.inter ?_)
  by_cases h0 : (0 : β) ∈ V <;> simp [h0]

private lemma lintegral_Ioo_rpow {p r : ℝ} (hp : -1 < p) (hr : 0 < r) :
    ∫⁻ t in Ioo (0 : ℝ) r, ENNReal.ofReal (t ^ p) = ENNReal.ofReal (r ^ (p + 1) / (p + 1)) := by
  have hint : IntervalIntegrable (fun t : ℝ ↦ t ^ p) volume 0 r :=
    intervalIntegral.intervalIntegrable_rpow' hp
  have hintOn : IntegrableOn (fun t : ℝ ↦ t ^ p) (Ioo 0 r) volume := by
    rw [← integrableOn_Ioc_iff_integrableOn_Ioo]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hr.le).mp hint
  rw [← ofReal_integral_eq_lintegral_ofReal hintOn
    (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦ Real.rpow_nonneg ht.1.le _),
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hr.le,
    integral_rpow (Or.inl hp), Real.zero_rpow (by linarith), sub_zero]

private lemma lintegral_Ici_rpow {p r : ℝ} (hp : p < -1) (hr : 0 < r) :
    ∫⁻ s in Ici r, ENNReal.ofReal (s ^ p) = ENNReal.ofReal (r ^ (p + 1) / (-(p + 1))) := by
  rw [Measure.restrict_congr_set Ioi_ae_eq_Ici.symm]
  have hintOn : IntegrableOn (fun s : ℝ ↦ s ^ p) (Ioi r) volume :=
    integrableOn_Ioi_rpow_of_lt hp hr
  rw [← ofReal_integral_eq_lintegral_ofReal hintOn
    (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs ↦
      Real.rpow_nonneg (lt_trans hr hs).le _)]
  congr 1
  rw [integral_Ioi_rpow_of_lt hp hr, neg_div, div_neg]

/-! ### 1. Auxiliary Balakrishnan Carleson seminorm and dilation invariance -/

section BalakrishnanCarlesonDef

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Auxiliary Balakrishnan Carleson seminorm** `‖u‖_{α, 2, ⋆} := ‖(-Δ)^{-α/2} u‖_{H^{α, 2}}`
for `α ∈ (-1, 1)` (`\label{lem:uhc-balakrishnan}`(ii)). -/
def balakrishnanCarlesonSeminorm (α : ℝ) (u : E → ℝ → ℝ) : ℝ≥0∞ :=
  harmonicCarlesonSeminorm α (balakrishnanOp α u)

theorem balakrishnanCarlesonSeminorm_def (α : ℝ) (u : E → ℝ → ℝ) :
    balakrishnanCarlesonSeminorm α u = harmonicCarlesonSeminorm α (balakrishnanOp α u) := rfl

@[simp] theorem balakrishnanCarlesonSeminorm_zero_param (u : E → ℝ → ℝ) :
    balakrishnanCarlesonSeminorm 0 u = harmonicCarlesonSeminorm 0 u := by
  simp [balakrishnanCarlesonSeminorm_def]

@[simp] theorem balakrishnanCarlesonSeminorm_zero (α : ℝ) :
    balakrishnanCarlesonSeminorm α (0 : E → ℝ → ℝ) = 0 := by
  have h : balakrishnanOp α (0 : E → ℝ → ℝ) = 0 := by
    funext x t; exact balakrishnanOp_zero_fun α x t
  rw [balakrishnanCarlesonSeminorm_def, h, harmonicCarlesonSeminorm_zero]

@[simp] theorem balakrishnanCarlesonSeminorm_const (α c : ℝ) :
    balakrishnanCarlesonSeminorm α (fun (_ : E) (_ : ℝ) ↦ c) = 0 := by
  rw [balakrishnanCarlesonSeminorm_def]
  by_cases hpos : 0 < α
  · have h : balakrishnanOp α (fun (_ : E) (_ : ℝ) ↦ c) = 0 := by
      funext x t; rw [balakrishnanOp_pos hpos]; simp [balakrishnanNeg_def]
    rw [h, harmonicCarlesonSeminorm_zero]
  · by_cases hneg : α < 0
    · have h : balakrishnanOp α (fun (_ : E) (_ : ℝ) ↦ c) = 0 := by
        funext x t; rw [balakrishnanOp_neg hneg]; simp [balakrishnanPos_def]
      rw [h, harmonicCarlesonSeminorm_zero]
    · have h0 : α = 0 := le_antisymm (not_lt.mp hpos) (not_lt.mp hneg)
      subst h0; simp

/-- **Exact isotropic dilation invariance of `balakrishnanCarlesonSeminorm`**:
for `α ∈ (-1, 1)`, `c > 0`, and harmonic `u` with `‖∇ u(y, τ)‖ ≤ A τ^{γ - 1}` (`γ < 1 - α`),
`balakrishnanCarlesonSeminorm α (fun y s ↦ u (c • y) (c * s))` equals
`balakrishnanCarlesonSeminorm α u`. -/
theorem balakrishnanCarlesonSeminorm_isotropicDilation {α γ A c : ℝ} (hα_gt : -1 < α)
    (hγ : γ < 1 - α) (hA : 0 ≤ A) (hc : 0 < c) {u : E → ℝ → ℝ}
    (hu : IsHarmonicOnUpperHalfSpace u)
    (hgrad : ∀ (y : E) {τ : ℝ}, 0 < τ →
      ‖fderiv ℝ (toUpperHalfSpace u) (WithLp.toLp 2 (y, τ))‖ ≤ A * τ ^ (γ - 1)) :
    balakrishnanCarlesonSeminorm α (fun y s ↦ u (c • y) (c * s)) =
      balakrishnanCarlesonSeminorm α u := by
  set v : E → ℝ → ℝ := balakrishnanOp α u
  set w : E → ℝ → ℝ := balakrishnanOp α (fun y s ↦ u (c • y) (c * s))
  have hgrad_eq (x : E) {t : ℝ} (ht : 0 < t) :
      totalGradNormSq w x t =
        c ^ (-2 * α) * totalGradNormSq (fun y s ↦ v (c • y) (c * s)) x t := by
    have hv_harm : IsHarmonicOnUpperHalfSpace v :=
      isHarmonicOnUpperHalfSpace_balakrishnanOp hα_gt hγ hA hu hgrad
    have hdiff : DifferentiableAt ℝ (toUpperHalfSpace v) (WithLp.toLp 2 (c • x, c * t)) :=
      (hv_harm _ (mul_pos hc ht)).1.differentiableAt (by simp)
    have hvdil : totalGradNormSq (fun y s ↦ v (c • y) (c * s)) x t =
        c ^ 2 * totalGradNormSq v (c • x) (c * t) := by
      have hfun : toUpperHalfSpace (fun y s ↦ v (c • y) (c * s)) =
          toUpperHalfSpace v ∘ (fun z : WithLp 2 (E × ℝ) ↦ c • z) := by ext z; rfl
      have hcz : c • WithLp.toLp 2 (x, t) = WithLp.toLp 2 (c • x, c * t) :=
        (WithLp.equiv 2 (E × ℝ)).injective (Prod.ext rfl (smul_eq_mul c t))
      have hfd : fderiv ℝ (toUpperHalfSpace (fun y s ↦ v (c • y) (c * s))) (WithLp.toLp 2 (x, t)) =
          c • fderiv ℝ (toUpperHalfSpace v) (WithLp.toLp 2 (c • x, c * t)) := by
        rw [hfun]
        have hcomp := (hcz ▸ hdiff.hasFDerivAt).comp (WithLp.toLp 2 (x, t))
          ((hasFDerivAt_id _).const_smul c)
        rw [hcomp.fderiv, hcz]; ext z; simp
      rw [totalGradNormSq_def, totalGradNormSq_def, hfd, norm_smul,
        Real.norm_of_nonneg hc.le, mul_pow]
    rw [totalGradNormSq_balakrishnanOp_isotropicDilation hα_gt hγ hA hc hu hgrad x ht, hvdil,
      ← mul_assoc]
    congr 1
    rw [← Real.rpow_natCast c 2, Nat.cast_ofNat, ← Real.rpow_add hc]; congr 1; ring
  have hsq : harmonicCarlesonSeminorm α w ^ 2 =
      ENNReal.ofReal (c ^ (-2 * α)) *
        harmonicCarlesonSeminorm α (fun y s ↦ v (c • y) (c * s)) ^ 2 := by
    rw [harmonicCarlesonSeminorm_sq, harmonicCarlesonSeminorm_sq, ENNReal.mul_iSup]
    refine iSup_congr fun x₀ ↦ ?_
    rw [ENNReal.mul_iSup]; refine iSup_congr fun r ↦ ?_
    rw [ENNReal.mul_iSup]; refine iSup_congr fun hr ↦ ?_
    rw [← mul_assoc, mul_comm (ENNReal.ofReal (c ^ (-2 * α))), mul_assoc]
    congr 1
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun measurableSet_ball fun x _ ↦ ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    rw [hgrad_eq x ht.1, mul_assoc, ENNReal.ofReal_mul (Real.rpow_nonneg hc.le _)]
  have h1 := congrArg (fun z : ℝ≥0∞ ↦ z ^ (1 / 2 : ℝ)) hsq
  simp only [ennrpow_sq_half_bc,
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ 1 / 2)] at h1
  rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hc.le _) (by positivity),
    ← Real.rpow_mul hc.le, show -2 * α * (1 / 2 : ℝ) = -α by ring,
    harmonicCarlesonSeminorm_isotropicDilation α v hc, ← mul_assoc,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hc.le _), ← Real.rpow_add hc, neg_add_cancel,
    Real.rpow_zero, ENNReal.ofReal_one, one_mul] at h1
  exact h1

end BalakrishnanCarlesonDef

/-! ### 2. Unified Tonelli box estimate and forward Carleson equivalence (`α ∈ (-1, 1)`) -/

section ForwardCarleson

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma measurable_indicator_totalGradNormSq {u : E → ℝ → ℝ}
    (hu : IsHarmonicOnUpperHalfSpace u) :
    Measurable (fun p : E × ℝ ↦
      (Ioi (0 : ℝ)).indicator (fun σ ↦ ENNReal.ofReal (totalGradNormSq u p.1 σ)) p.2) := by
  have hU : IsOpen (univ ×ˢ Ioi (0 : ℝ) : Set (E × ℝ)) := isOpen_univ.prod isOpen_Ioi
  have hfd_c : ContinuousOn (fderiv ℝ (toUpperHalfSpace u)) (upperHalfSpaceSet E) :=
    (hu.contDiffOn : ContDiffOn ℝ 2 (toUpperHalfSpace u) (upperHalfSpaceSet E))
      |>.continuousOn_fderiv_of_isOpen (isOpen_upperHalfSpaceSet E) (by norm_num)
  have hcont : ContinuousOn (fun p : E × ℝ ↦ ENNReal.ofReal (totalGradNormSq u p.1 p.2))
      (univ ×ˢ Ioi (0 : ℝ)) := by
    have hnorm : ContinuousOn (fun p : E × ℝ ↦
        ‖fderiv ℝ (toUpperHalfSpace u) (WithLp.toLp 2 (p.1, p.2))‖ ^ 2) (univ ×ˢ Ioi (0 : ℝ)) :=
      ((hfd_c.comp (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.continuous.continuousOn
        fun (p : E × ℝ) (hp : p ∈ univ ×ˢ Ioi (0 : ℝ)) ↦
          mem_upperHalfSpaceSet_iff.mpr hp.2).norm).pow 2
    exact ENNReal.continuous_ofReal.comp_continuousOn hnorm
  have heq : (fun p : E × ℝ ↦
      (Ioi (0 : ℝ)).indicator (fun σ ↦ ENNReal.ofReal (totalGradNormSq u p.1 σ)) p.2) =
      (univ ×ˢ Ioi (0 : ℝ)).indicator
        (fun p : E × ℝ ↦ ENNReal.ofReal (totalGradNormSq u p.1 p.2)) := by
    ext p; by_cases hp : 0 < p.2 <;> simp [hp]
  rw [heq]
  exact measurable_indicator_of_continuousOn_isOpen hU hcont

private lemma measurable_box_integral_prod {u : E → ℝ → ℝ}
    (hu : IsHarmonicOnUpperHalfSpace u) :
    Measurable (fun p : E × ℝ ↦
      ∫⁻ y in ball p.1 (p.2 / 2), ∫⁻ σ in Ioo (p.2 / 2) (5 * p.2 / 2),
        ENNReal.ofReal (totalGradNormSq u y σ)) := by
  set G : E → ℝ → ℝ≥0∞ := fun y σ ↦
    (Ioi (0 : ℝ)).indicator (fun τ ↦ ENNReal.ofReal (totalGradNormSq u y τ)) σ
  have hG_meas : Measurable (Function.uncurry G) := measurable_indicator_totalGradNormSq hu
  have h2 : Measurable (fun q : (E × ℝ) × E ↦
      ∫⁻ σ in Ioo (q.1.2 / 2) (5 * q.1.2 / 2), G q.2 σ) := by
    have hset : MeasurableSet {r : ((E × ℝ) × E) × ℝ |
        r.1.1.2 / 2 < r.2 ∧ r.2 < 5 * r.1.1.2 / 2} :=
      (measurableSet_lt ((measurable_snd.comp (measurable_fst.comp measurable_fst)).div_const 2)
        measurable_snd).inter
      (measurableSet_lt measurable_snd
        (((measurable_snd.comp (measurable_fst.comp measurable_fst)).const_mul 5).div_const 2))
    have hm : Measurable (fun r : ((E × ℝ) × E) × ℝ ↦
        (Ioo (r.1.1.2 / 2) (5 * r.1.1.2 / 2)).indicator (G r.1.2) r.2) := by
      have hrew : (fun r : ((E × ℝ) × E) × ℝ ↦
          (Ioo (r.1.1.2 / 2) (5 * r.1.1.2 / 2)).indicator (G r.1.2) r.2) =
          {r : ((E × ℝ) × E) × ℝ | r.1.1.2 / 2 < r.2 ∧ r.2 < 5 * r.1.1.2 / 2}.indicator
            (fun r ↦ Function.uncurry G (r.1.2, r.2)) := by
        ext r; by_cases hr' : r.1.1.2 / 2 < r.2 ∧ r.2 < 5 * r.1.1.2 / 2 <;> simp [hr']
      rw [hrew]
      exact (hG_meas.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)).indicator
        hset
    simpa only [lintegral_indicator measurableSet_Ioo] using hm.lintegral_prod_right'
  have h3 : Measurable (fun p : E × ℝ ↦
      ∫⁻ y in ball p.1 (p.2 / 2), ∫⁻ σ in Ioo (p.2 / 2) (5 * p.2 / 2), G y σ) := by
    have hset : MeasurableSet {q : (E × ℝ) × E | dist q.2 q.1.1 < q.1.2 / 2} :=
      measurableSet_lt (continuous_dist.measurable.comp
        (measurable_snd.prodMk (measurable_fst.comp measurable_fst)))
        ((measurable_snd.comp measurable_fst).div_const 2)
    have hm : Measurable (fun q : (E × ℝ) × E ↦
        (ball q.1.1 (q.1.2 / 2)).indicator
          (fun y ↦ ∫⁻ σ in Ioo (q.1.2 / 2) (5 * q.1.2 / 2), G y σ) q.2) := by
      have hrew : (fun q : (E × ℝ) × E ↦
          (ball q.1.1 (q.1.2 / 2)).indicator
            (fun y ↦ ∫⁻ σ in Ioo (q.1.2 / 2) (5 * q.1.2 / 2), G y σ) q.2) =
          {q : (E × ℝ) × E | dist q.2 q.1.1 < q.1.2 / 2}.indicator
            (fun q ↦ ∫⁻ σ in Ioo (q.1.2 / 2) (5 * q.1.2 / 2), G q.2 σ) := by
        ext q; by_cases hq : dist q.2 q.1.1 < q.1.2 / 2 <;> simp [mem_ball, hq]
      rw [hrew]; exact h2.indicator hset
    simpa only [lintegral_indicator measurableSet_ball] using hm.lintegral_prod_right'
  have heq : (fun p : E × ℝ ↦ ∫⁻ y in ball p.1 (p.2 / 2), ∫⁻ σ in Ioo (p.2 / 2) (5 * p.2 / 2),
      ENNReal.ofReal (totalGradNormSq u y σ)) = fun p : E × ℝ ↦
      if 0 < p.2 then ∫⁻ y in ball p.1 (p.2 / 2), ∫⁻ σ in Ioo (p.2 / 2) (5 * p.2 / 2), G y σ
      else 0 := by
    ext p; by_cases hp : 0 < p.2
    · simp only [hp, ↓reduceIte]
      refine setLIntegral_congr_fun measurableSet_ball fun y _ ↦
        setLIntegral_congr_fun measurableSet_Ioo fun σ hσ ↦ ?_
      simp [G, show 0 < σ by linarith [hσ.1]]
    · simp only [hp, ↓reduceIte, ball_eq_empty.mpr (show p.2 / 2 ≤ 0 by linarith),
        Measure.restrict_empty, lintegral_zero_measure]
  rw [heq]
  exact Measurable.ite (measurableSet_lt measurable_const measurable_snd) h3 measurable_const

/-- Unified Tonelli box estimate used for both `(0, t)` and `(t, r)` intervals in the `α < 0`
forward Balakrishnan Carleson bound. -/
private lemma tonelli_box_scaledHarmonicCarleson {β : ℝ} (hβ0 : 0 < β)
    {u : E → ℝ → ℝ} (hu : IsHarmonicOnUpperHalfSpace u) (x₀ : E) {r : ℝ} (hr : 0 < r) :
    ∫⁻ x in ball x₀ r, ∫⁻ s in Ioo (0 : ℝ) r,
      ENNReal.ofReal (s ^ (-((finrank ℝ E : ℝ) + 2 * β))) *
        ∫⁻ y in ball x (s / 2), ∫⁻ σ in Ioo (s / 2) (5 * s / 2),
          ENNReal.ofReal (totalGradNormSq u y σ) ≤
      ENNReal.ofReal (volume.real (ball (0 : E) 1) * (2 : ℝ) ^ (-(finrank ℝ E : ℝ)) *
        ((8 / 5 : ℝ) * (5 / 2 : ℝ) ^ (2 * β)) * (3 : ℝ) ^ ((finrank ℝ E : ℝ) - 2 * β) *
        r ^ ((finrank ℝ E : ℝ) - 2 * β)) * scaledHarmonicCarlesonSeminorm (-β) u ^ 2 := by
  set n : ℝ := (finrank ℝ E : ℝ)
  set ω : ℝ := volume.real (ball (0 : E) 1)
  set G : E → ℝ → ℝ≥0∞ := fun y σ ↦
    (Ioi (0 : ℝ)).indicator (fun τ ↦ ENNReal.ofReal (totalGradNormSq u y τ)) σ
  have hG_meas : Measurable (Function.uncurry G) := measurable_indicator_totalGradNormSq hu
  have hbox_eq (x : E) {s : ℝ} (hs : 0 < s) :
      ∫⁻ y in ball x (s / 2), ∫⁻ σ in Ioo (s / 2) (5 * s / 2),
          ENNReal.ofReal (totalGradNormSq u y σ) =
        ∫⁻ y in ball x (s / 2), ∫⁻ σ in Ioo (s / 2) (5 * s / 2), G y σ := by
    refine setLIntegral_congr_fun measurableSet_ball fun y _ ↦
      setLIntegral_congr_fun measurableSet_Ioo fun σ hσ ↦ ?_
    simp [G, show 0 < σ by linarith [hσ.1]]
  -- Step 1: swap `x ∈ B(x₀, r)` and `s ∈ (0, r)`
  have hmeas_xs : Measurable (fun p : E × ℝ ↦
      ENNReal.ofReal (p.2 ^ (-(n + 2 * β))) *
        ∫⁻ y in ball p.1 (p.2 / 2), ∫⁻ σ in Ioo (p.2 / 2) (5 * p.2 / 2),
          ENNReal.ofReal (totalGradNormSq u y σ)) :=
    ((measurable_snd.pow_const _).ennreal_ofReal).mul (measurable_box_integral_prod hu)
  have hstep1 : ∫⁻ x in ball x₀ r, ∫⁻ s in Ioo (0 : ℝ) r,
        ENNReal.ofReal (s ^ (-(n + 2 * β))) *
          ∫⁻ y in ball x (s / 2), ∫⁻ σ in Ioo (s / 2) (5 * s / 2),
            ENNReal.ofReal (totalGradNormSq u y σ) =
      ∫⁻ s in Ioo (0 : ℝ) r, ENNReal.ofReal (s ^ (-(n + 2 * β))) *
        ∫⁻ x in ball x₀ r, ∫⁻ y in ball x (s / 2),
          ∫⁻ σ in Ioo (s / 2) (5 * s / 2), G y σ := by
    rw [lintegral_lintegral_swap hmeas_xs.aemeasurable]
    refine setLIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    congr 1
    exact setLIntegral_congr_fun measurableSet_ball fun x _ ↦ hbox_eq x hs.1
  -- Step 2: for each `s ∈ (0, r)`, swap `x ∈ B(x₀, r)` and `y ∈ B(x, s/2)`
  have hstep2 (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) r) :
      ∫⁻ x in ball x₀ r, ∫⁻ y in ball x (s / 2), ∫⁻ σ in Ioo (s / 2) (5 * s / 2), G y σ ≤
        ENNReal.ofReal (ω * (s / 2) ^ n) *
          ∫⁻ y in ball x₀ (3 * r), ∫⁻ σ in Ioo (s / 2) (5 * s / 2), G y σ := by
    set H : E → ℝ≥0∞ := fun y ↦ ∫⁻ σ in Ioo (s / 2) (5 * s / 2), G y σ
    have hH_meas : Measurable H := by
      have hm : Measurable (fun p : E × ℝ ↦ (Ioo (s / 2) (5 * s / 2)).indicator (G p.1) p.2) := by
        have hrew : (fun p : E × ℝ ↦ (Ioo (s / 2) (5 * s / 2)).indicator (G p.1) p.2) =
            (univ ×ˢ Ioo (s / 2) (5 * s / 2)).indicator (Function.uncurry G) := by
          ext p; by_cases hp : p.2 ∈ Ioo (s / 2) (5 * s / 2) <;> simp [hp, Function.uncurry]
        rw [hrew]
        exact hG_meas.indicator (MeasurableSet.univ.prod measurableSet_Ioo)
      simpa only [H, lintegral_indicator measurableSet_Ioo] using hm.lintegral_prod_right'
    have hxy_meas : Measurable (fun p : E × E ↦ (ball p.1 (s / 2)).indicator H p.2) := by
      have hset : MeasurableSet {p : E × E | dist p.2 p.1 < s / 2} :=
        measurableSet_lt (continuous_dist.measurable.comp (measurable_snd.prodMk measurable_fst))
          measurable_const
      have hrew : (fun p : E × E ↦ (ball p.1 (s / 2)).indicator H p.2) =
          {p : E × E | dist p.2 p.1 < s / 2}.indicator (fun p ↦ H p.2) := by
        ext p; by_cases hp : dist p.2 p.1 < s / 2 <;> simp [mem_ball, hp]
      rw [hrew]; exact (hH_meas.comp measurable_snd).indicator hset
    calc ∫⁻ x in ball x₀ r, ∫⁻ y in ball x (s / 2), H y
      _ ≤ ∫⁻ x in ball x₀ r, ∫⁻ y in ball x₀ (3 * r), (ball x (s / 2)).indicator H y := by
          refine setLIntegral_mono' measurableSet_ball fun x hx ↦ ?_
          rw [← lintegral_indicator measurableSet_ball,
            ← lintegral_indicator measurableSet_ball (s := ball x₀ (3 * r))]
          refine lintegral_mono fun y ↦ ?_
          by_cases hy : y ∈ ball x (s / 2)
          · have hy3 : y ∈ ball x₀ (3 * r) := by
              rw [mem_ball] at hx hy ⊢
              linarith [dist_triangle y x x₀, hs.2]
            simp [hy, hy3]
          · simp [hy]
      _ = ∫⁻ y in ball x₀ (3 * r), ∫⁻ x in ball x₀ r, (ball x (s / 2)).indicator H y :=
          lintegral_lintegral_swap hxy_meas.aemeasurable
      _ ≤ ∫⁻ y in ball x₀ (3 * r), ENNReal.ofReal (ω * (s / 2) ^ n) * H y := by
          refine setLIntegral_mono' measurableSet_ball fun y _ ↦ ?_
          have hsym : ∀ x, (ball x (s / 2)).indicator H y =
              (ball y (s / 2)).indicator (fun _ ↦ H y) x := fun x ↦ by
            by_cases hxy : dist y x < s / 2
            · simp [mem_ball, hxy, dist_comm]
            · simp [mem_ball, hxy, dist_comm]
          simp_rw [hsym]
          calc ∫⁻ x in ball x₀ r, (ball y (s / 2)).indicator (fun _ ↦ H y) x
            _ ≤ ∫⁻ x, (ball y (s / 2)).indicator (fun _ ↦ H y) x :=
                setLIntegral_le_lintegral _ _
            _ = H y * volume (ball y (s / 2)) := by
                rw [lintegral_indicator measurableSet_ball, setLIntegral_const]
            _ = ENNReal.ofReal (ω * (s / 2) ^ n) * H y := by
                rw [mul_comm, Measure.addHaar_ball_of_pos volume y (half_pos hs.1),
                  ← Real.rpow_natCast (s / 2),
                  ← ENNReal.ofReal_toReal (measure_ball_lt_top (μ := volume) (x := (0 : E))
                    (r := 1)).ne, ← measureReal_def,
                  ← ENNReal.ofReal_mul (Real.rpow_nonneg (half_pos hs.1).le _), mul_comm ω]
      _ = ENNReal.ofReal (ω * (s / 2) ^ n) * ∫⁻ y in ball x₀ (3 * r), H y :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  -- Step 3: combine `s^{-(n + 2β)} * (s/2)^n = 2^{-n} s^{-2β}`, swap `(s, y)`, then `(s, σ)`
  have hstep3 : ∫⁻ s in Ioo (0 : ℝ) r, ENNReal.ofReal (s ^ (-(n + 2 * β))) *
        (ENNReal.ofReal (ω * (s / 2) ^ n) *
          ∫⁻ y in ball x₀ (3 * r), ∫⁻ σ in Ioo (s / 2) (5 * s / 2), G y σ) ≤
      ENNReal.ofReal (ω * (2 : ℝ) ^ (-n) * ((8 / 5 : ℝ) * (5 / 2 : ℝ) ^ (2 * β))) *
        ∫⁻ y in ball x₀ (3 * r), ∫⁻ σ in Ioo (0 : ℝ) (3 * r),
          ENNReal.ofReal (totalGradNormSq u y σ * σ ^ (1 + 2 * (-β))) := by
    have hcoeff (s : ℝ) (hs : 0 < s) :
        ENNReal.ofReal (s ^ (-(n + 2 * β))) * ENNReal.ofReal (ω * (s / 2) ^ n) =
          ENNReal.ofReal (ω * (2 : ℝ) ^ (-n)) * ENNReal.ofReal (s ^ (-2 * β)) := by
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hs.le _),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [div_eq_mul_inv, Real.mul_rpow hs.le (by positivity), Real.inv_rpow zero_le_two,
        ← Real.rpow_neg zero_le_two]
      have hsp : s ^ (-(n + 2 * β)) * s ^ n = s ^ (-2 * β) := by
        rw [← Real.rpow_add hs]; congr 1; ring
      calc s ^ (-(n + 2 * β)) * (ω * (s ^ n * (2 : ℝ) ^ (-n)))
        _ = ω * (2 : ℝ) ^ (-n) * (s ^ (-(n + 2 * β)) * s ^ n) := by ring
        _ = _ := by rw [hsp]
    have hmeas_sy : Measurable (fun p : ℝ × E ↦
        ENNReal.ofReal (p.1 ^ (-2 * β)) * ∫⁻ σ in Ioo (p.1 / 2) (5 * p.1 / 2), G p.2 σ) := by
      have h1 : Measurable (fun p : ℝ × E ↦ ENNReal.ofReal (p.1 ^ (-2 * β))) :=
        (measurable_fst.pow_const _).ennreal_ofReal
      have h2 : Measurable (fun p : ℝ × E ↦ ∫⁻ σ in Ioo (p.1 / 2) (5 * p.1 / 2), G p.2 σ) := by
        have hset : MeasurableSet {q : (ℝ × E) × ℝ | q.1.1 / 2 < q.2 ∧ q.2 < 5 * q.1.1 / 2} :=
          (measurableSet_lt ((measurable_fst.comp measurable_fst).div_const 2) measurable_snd).inter
            (measurableSet_lt measurable_snd
              (((measurable_fst.comp measurable_fst).const_mul 5).div_const 2))
        have hm : Measurable (fun q : (ℝ × E) × ℝ ↦
            (Ioo (q.1.1 / 2) (5 * q.1.1 / 2)).indicator (G q.1.2) q.2) := by
          have hrew : (fun q : (ℝ × E) × ℝ ↦
              (Ioo (q.1.1 / 2) (5 * q.1.1 / 2)).indicator (G q.1.2) q.2) =
              {q : (ℝ × E) × ℝ | q.1.1 / 2 < q.2 ∧ q.2 < 5 * q.1.1 / 2}.indicator
                (fun q ↦ Function.uncurry G (q.1.2, q.2)) := by
            ext q; by_cases hq : q.1.1 / 2 < q.2 ∧ q.2 < 5 * q.1.1 / 2 <;> simp [hq]
          rw [hrew]
          exact (hG_meas.comp
            ((measurable_snd.comp measurable_fst).prodMk measurable_snd)).indicator hset
        simpa only [lintegral_indicator measurableSet_Ioo] using hm.lintegral_prod_right'
      exact h1.mul h2
    have hinner_y (y : E) :
        ∫⁻ s in Ioo (0 : ℝ) r, ENNReal.ofReal (s ^ (-2 * β)) *
            ∫⁻ σ in Ioo (s / 2) (5 * s / 2), G y σ ≤
          ENNReal.ofReal ((8 / 5 : ℝ) * (5 / 2 : ℝ) ^ (2 * β)) *
            ∫⁻ σ in Ioo (0 : ℝ) (3 * r),
              ENNReal.ofReal (totalGradNormSq u y σ * σ ^ (1 + 2 * (-β))) := by
      have hmeas_sσ : Measurable (fun p : ℝ × ℝ ↦
          (Ioo (p.1 / 2) (5 * p.1 / 2)).indicator
            (fun σ ↦ ENNReal.ofReal (p.1 ^ (-2 * β)) * G y σ) p.2) := by
        have hset : MeasurableSet {p : ℝ × ℝ | p.1 / 2 < p.2 ∧ p.2 < 5 * p.1 / 2} :=
          (measurableSet_lt (measurable_fst.div_const 2) measurable_snd).inter
            (measurableSet_lt measurable_snd ((measurable_fst.const_mul 5).div_const 2))
        have hrew : (fun p : ℝ × ℝ ↦ (Ioo (p.1 / 2) (5 * p.1 / 2)).indicator
            (fun σ ↦ ENNReal.ofReal (p.1 ^ (-2 * β)) * G y σ) p.2) =
            {p : ℝ × ℝ | p.1 / 2 < p.2 ∧ p.2 < 5 * p.1 / 2}.indicator
              (fun p ↦ ENNReal.ofReal (p.1 ^ (-2 * β)) * Function.uncurry G (y, p.2)) := by
          ext p; by_cases hp : p.1 / 2 < p.2 ∧ p.2 < 5 * p.1 / 2 <;> simp [hp]
        rw [hrew]
        exact (((measurable_fst.pow_const _).ennreal_ofReal).mul
          (hG_meas.comp (measurable_const.prodMk measurable_snd))).indicator hset
      calc ∫⁻ s in Ioo (0 : ℝ) r, ENNReal.ofReal (s ^ (-2 * β)) *
              ∫⁻ σ in Ioo (s / 2) (5 * s / 2), G y σ
        _ ≤ ∫⁻ s in Ioo (0 : ℝ) r, ∫⁻ σ in Ioo (0 : ℝ) (3 * r),
              (Ioo (s / 2) (5 * s / 2)).indicator
                (fun σ ↦ ENNReal.ofReal (s ^ (-2 * β)) * G y σ) σ := by
            refine setLIntegral_mono' measurableSet_Ioo fun s hs ↦ ?_
            rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
              ← lintegral_indicator measurableSet_Ioo,
              ← lintegral_indicator measurableSet_Ioo (s := Ioo 0 (3 * r))]
            refine lintegral_mono fun σ ↦ ?_
            by_cases hσ : σ ∈ Ioo (s / 2) (5 * s / 2)
            · have hσ3 : σ ∈ Ioo (0 : ℝ) (3 * r) :=
                ⟨by linarith [hs.1, hσ.1], by linarith [hs.2, hσ.2]⟩
              simp [hσ, hσ3]
            · simp [hσ]
        _ = ∫⁻ σ in Ioo (0 : ℝ) (3 * r), ∫⁻ s in Ioo (0 : ℝ) r,
              (Ioo (s / 2) (5 * s / 2)).indicator
                (fun σ ↦ ENNReal.ofReal (s ^ (-2 * β)) * G y σ) σ :=
            lintegral_lintegral_swap hmeas_sσ.aemeasurable
        _ ≤ ∫⁻ σ in Ioo (0 : ℝ) (3 * r),
              ENNReal.ofReal ((8 / 5 : ℝ) * (5 / 2 : ℝ) ^ (2 * β)) *
                ENNReal.ofReal (totalGradNormSq u y σ * σ ^ (1 + 2 * (-β))) := by
            refine setLIntegral_mono' measurableSet_Ioo fun σ hσ ↦ ?_
            have hσ0 : 0 < σ := hσ.1
            calc ∫⁻ s in Ioo (0 : ℝ) r, (Ioo (s / 2) (5 * s / 2)).indicator
                    (fun τ ↦ ENNReal.ofReal (s ^ (-2 * β)) * G y τ) σ
              _ ≤ ∫⁻ s in Ioo (2 * σ / 5) (2 * σ),
                    ENNReal.ofReal ((5 / 2 : ℝ) ^ (2 * β) * σ ^ (-2 * β)) * G y σ := by
                  rw [← lintegral_indicator measurableSet_Ioo,
                    ← lintegral_indicator measurableSet_Ioo (s := Ioo (2 * σ / 5) (2 * σ))]
                  refine lintegral_mono fun s ↦ ?_
                  by_cases h1 : s ∈ Ioo (0 : ℝ) r ∧ σ ∈ Ioo (s / 2) (5 * s / 2)
                  · have hsI : s ∈ Ioo (2 * σ / 5) (2 * σ) :=
                      ⟨by linarith [h1.2.2], by linarith [h1.2.1]⟩
                    simp only [indicator_of_mem h1.1, indicator_of_mem h1.2, indicator_of_mem hsI]
                    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
                    calc s ^ (-2 * β)
                      _ ≤ (2 * σ / 5) ^ (-2 * β) :=
                          Real.rpow_le_rpow_of_nonpos (by positivity) hsI.1.le (by linarith)
                      _ = ((2 / 5 : ℝ) * σ) ^ (-2 * β) := by congr 1; ring
                      _ = (2 / 5 : ℝ) ^ (-2 * β) * σ ^ (-2 * β) :=
                          Real.mul_rpow (by positivity) hσ0.le
                      _ = (5 / 2 : ℝ) ^ (2 * β) * σ ^ (-2 * β) := by
                          rw [show -2 * β = -(2 * β) by ring, Real.rpow_neg (by positivity),
                            ← Real.inv_rpow (by positivity)]; norm_num
                  · by_cases hs1 : s ∈ Ioo (0 : ℝ) r
                    · have hnot : σ ∉ Ioo (s / 2) (5 * s / 2) := fun h ↦ h1 ⟨hs1, h⟩
                      simp [hs1, hnot]
                    · simp [hs1]
              _ = ENNReal.ofReal ((8 / 5 : ℝ) * (5 / 2 : ℝ) ^ (2 * β)) *
                    ENNReal.ofReal (totalGradNormSq u y σ * σ ^ (1 + 2 * (-β))) := by
                  rw [setLIntegral_const, Real.volume_Ioo,
                    show 2 * σ - 2 * σ / 5 = (8 / 5 : ℝ) * σ by ring]
                  simp only [G, indicator_of_mem (mem_Ioi.mpr hσ0)]
                  rw [mul_assoc, mul_comm (ENNReal.ofReal (totalGradNormSq u y σ)),
                    ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
                    ← ENNReal.ofReal_mul (by positivity),
                    ← ENNReal.ofReal_mul (by positivity)]
                  congr 1
                  have hsp : σ ^ (-2 * β) * σ = σ ^ (1 + 2 * (-β)) := by
                    calc σ ^ (-2 * β) * σ = σ ^ (-2 * β) * σ ^ (1 : ℝ) := by rw [Real.rpow_one]
                      _ = σ ^ (1 + 2 * (-β)) := by rw [← Real.rpow_add hσ0]; congr 1; ring
                  calc (5 / 2 : ℝ) ^ (2 * β) * σ ^ (-2 * β) * ((8 / 5 : ℝ) * σ) *
                        totalGradNormSq u y σ
                    _ = (8 / 5 : ℝ) * (5 / 2 : ℝ) ^ (2 * β) *
                          (totalGradNormSq u y σ * (σ ^ (-2 * β) * σ)) := by ring
                    _ = _ := by rw [hsp]
        _ = ENNReal.ofReal ((8 / 5 : ℝ) * (5 / 2 : ℝ) ^ (2 * β)) *
              ∫⁻ σ in Ioo (0 : ℝ) (3 * r),
                ENNReal.ofReal (totalGradNormSq u y σ * σ ^ (1 + 2 * (-β))) :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    calc ∫⁻ s in Ioo (0 : ℝ) r, ENNReal.ofReal (s ^ (-(n + 2 * β))) *
            (ENNReal.ofReal (ω * (s / 2) ^ n) *
              ∫⁻ y in ball x₀ (3 * r), ∫⁻ σ in Ioo (s / 2) (5 * s / 2), G y σ)
      _ = ENNReal.ofReal (ω * (2 : ℝ) ^ (-n)) *
            ∫⁻ s in Ioo (0 : ℝ) r, ∫⁻ y in ball x₀ (3 * r),
              ENNReal.ofReal (s ^ (-2 * β)) * ∫⁻ σ in Ioo (s / 2) (5 * s / 2), G y σ := by
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine setLIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
          rw [← mul_assoc, hcoeff s hs.1, mul_assoc, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ = ENNReal.ofReal (ω * (2 : ℝ) ^ (-n)) *
            ∫⁻ y in ball x₀ (3 * r), ∫⁻ s in Ioo (0 : ℝ) r,
              ENNReal.ofReal (s ^ (-2 * β)) * ∫⁻ σ in Ioo (s / 2) (5 * s / 2), G y σ := by
          rw [lintegral_lintegral_swap hmeas_sy.aemeasurable]
      _ ≤ ENNReal.ofReal (ω * (2 : ℝ) ^ (-n)) *
            (ENNReal.ofReal ((8 / 5 : ℝ) * (5 / 2 : ℝ) ^ (2 * β)) *
              ∫⁻ y in ball x₀ (3 * r), ∫⁻ σ in Ioo (0 : ℝ) (3 * r),
                ENNReal.ofReal (totalGradNormSq u y σ * σ ^ (1 + 2 * (-β)))) := by
          refine mul_le_mul_right ?_ _
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          exact setLIntegral_mono' measurableSet_ball fun y _ ↦ hinner_y y
      _ = _ := by rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  -- Combine Steps 1–3 and invoke `le_scaledHarmonicCarlesonSeminorm_sq` on `B(x₀, 3r) × (0, 3r)`
  have h3r : 0 < 3 * r := by positivity
  have hcarl := le_scaledHarmonicCarlesonSeminorm_sq (α := -β) (u := u) x₀ h3r
  have hbox_le : ∫⁻ y in ball x₀ (3 * r), ∫⁻ σ in Ioo (0 : ℝ) (3 * r),
        ENNReal.ofReal (totalGradNormSq u y σ * σ ^ (1 + 2 * (-β))) ≤
      ENNReal.ofReal ((3 * r) ^ (n - 2 * β)) * scaledHarmonicCarlesonSeminorm (-β) u ^ 2 := by
    have hmul := mul_le_mul_right hcarl (ENNReal.ofReal ((3 * r) ^ (n - 2 * β)))
    rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg h3r.le _), ← Real.rpow_add h3r] at hmul
    have hexp : n - 2 * β + -(2 * -β + (finrank ℝ E : ℝ)) = 0 := by dsimp [n]; ring
    rw [hexp, Real.rpow_zero, ENNReal.ofReal_one, one_mul] at hmul
    exact hmul
  calc ∫⁻ x in ball x₀ r, ∫⁻ s in Ioo (0 : ℝ) r,
        ENNReal.ofReal (s ^ (-(n + 2 * β))) *
          ∫⁻ y in ball x (s / 2), ∫⁻ σ in Ioo (s / 2) (5 * s / 2),
            ENNReal.ofReal (totalGradNormSq u y σ)
    _ = ∫⁻ s in Ioo (0 : ℝ) r, ENNReal.ofReal (s ^ (-(n + 2 * β))) *
          ∫⁻ x in ball x₀ r, ∫⁻ y in ball x (s / 2),
            ∫⁻ σ in Ioo (s / 2) (5 * s / 2), G y σ := hstep1
    _ ≤ ∫⁻ s in Ioo (0 : ℝ) r, ENNReal.ofReal (s ^ (-(n + 2 * β))) *
          (ENNReal.ofReal (ω * (s / 2) ^ n) *
            ∫⁻ y in ball x₀ (3 * r), ∫⁻ σ in Ioo (s / 2) (5 * s / 2), G y σ) :=
        setLIntegral_mono' measurableSet_Ioo fun s hs ↦ mul_le_mul_right (hstep2 s hs) _
    _ ≤ ENNReal.ofReal (ω * (2 : ℝ) ^ (-n) * ((8 / 5 : ℝ) * (5 / 2 : ℝ) ^ (2 * β))) *
          ∫⁻ y in ball x₀ (3 * r), ∫⁻ σ in Ioo (0 : ℝ) (3 * r),
            ENNReal.ofReal (totalGradNormSq u y σ * σ ^ (1 + 2 * (-β))) := hstep3
    _ ≤ ENNReal.ofReal (ω * (2 : ℝ) ^ (-n) * ((8 / 5 : ℝ) * (5 / 2 : ℝ) ^ (2 * β))) *
          (ENNReal.ofReal ((3 * r) ^ (n - 2 * β)) * scaledHarmonicCarlesonSeminorm (-β) u ^ 2) :=
        mul_le_mul_right hbox_le _
    _ = _ := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
          Real.mul_rpow (by positivity) hr.le]
        congr 2; ring

/-- Forward Balakrishnan Carleson bound for `α ∈ (0, 1)`. -/
private lemma balakrishnanCarlesonSeminorm_le_of_pos {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {u : E → ℝ → ℝ}, IsHarmonicOnUpperHalfSpace u →
      balakrishnanCarlesonSeminorm α u ≤
        ENNReal.ofReal C * scaledHarmonicCarlesonSeminorm α u := by
  set n : ℝ := (finrank ℝ E : ℝ)
  set ω : ℝ := volume.real (ball (0 : E) 1)
  have hω : 0 < ω :=
    ENNReal.toReal_pos (measure_ball_pos volume (0 : E) one_pos).ne' measure_ball_lt_top.ne
  set C_HB : ℝ := Real.sqrt (max ((2 : ℝ) ^ (2 * n + 4 * α + 2)) ((2 : ℝ) ^ (2 * n)) /
    volume.real (ball (0 : WithLp 2 (E × ℝ)) 1))
  have hCHB_pos : 0 < C_HB := by
    have hV : 0 < volume.real (ball (0 : WithLp 2 (E × ℝ)) 1) :=
      ENNReal.toReal_pos (measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne
    exact Real.sqrt_pos.mpr (div_pos (lt_max_of_lt_left (by positivity)) hV)
  set C : ℝ := Real.Gamma (1 - α) * Real.sqrt (ω / (2 * α)) * C_HB
  have hG : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos (by linarith)
  refine ⟨C, by positivity, fun {u} hu ↦ ?_⟩
  by_cases htop : scaledHarmonicCarlesonSeminorm α u = ⊤
  · rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne']; exact le_top
  have hHB_le : harmonicBlochSeminorm u ≤
      ENNReal.ofReal C_HB * scaledHarmonicCarlesonSeminorm α u :=
    harmonicBlochSeminorm_le_scaledHarmonicCarlesonSeminorm α hu
  have hHB_lt : harmonicBlochSeminorm u < ⊤ :=
    hHB_le.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_top_iff_ne_top.mpr htop))
  set A : ℝ := (harmonicBlochSeminorm u).toReal
  have hgrad : ∀ (y : E) {τ : ℝ}, 0 < τ →
      ‖fderiv ℝ (toUpperHalfSpace u) (WithLp.toLp 2 (y, τ))‖ ≤ A * τ ^ ((0 : ℝ) - 1) := by
    intro y τ hτ
    have h1 :=
      (ENNReal.ofReal_le_iff_le_toReal hHB_lt.ne).mp (le_harmonicBlochSeminorm (u := u) y hτ)
    rw [sqrt_totalGradNormSq] at h1
    rw [show (0 : ℝ) - 1 = -1 by ring, Real.rpow_neg_one, ← div_eq_mul_inv]
    exact (le_div_iff₀ hτ).mpr (by linarith)
  have hsq : balakrishnanCarlesonSeminorm α u ^ 2 ≤
      ENNReal.ofReal (Real.Gamma (1 - α) ^ 2 * (ω / (2 * α))) * harmonicBlochSeminorm u ^ 2 := by
    rw [balakrishnanCarlesonSeminorm_def, balakrishnanOp_pos hα0,
      harmonicCarlesonSeminorm_sq_le_iff]
    intro x₀ r hr
    have hpt (x : E) {t : ℝ} (ht : 0 < t) :
        ENNReal.ofReal (totalGradNormSq (balakrishnanNeg α u) x t * t) ≤
          ENNReal.ofReal (Real.Gamma (1 - α) ^ 2 * A ^ 2) * ENNReal.ofReal (t ^ (2 * α - 1)) := by
      have hnb := norm_fderiv_balakrishnanNeg_le_of_grad_bound hα0 (by linarith)
        ENNReal.toReal_nonneg hu hgrad x ht
      rw [sub_zero, Real.Gamma_one, div_one, zero_add] at hnb
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hsq' : totalGradNormSq (balakrishnanNeg α u) x t ≤
          (Real.Gamma (1 - α) * A * t ^ (α - 1)) ^ 2 := by
        rw [totalGradNormSq_def]
        exact pow_le_pow_left₀ (norm_nonneg _) hnb 2
      have htp : (t ^ (α - 1)) ^ 2 * t = t ^ (2 * α - 1) := by
        rw [← Real.rpow_natCast (t ^ (α - 1)) 2, Nat.cast_ofNat, ← Real.rpow_mul ht.le]
        calc t ^ ((α - 1) * 2) * t = t ^ ((α - 1) * 2) * t ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = t ^ (2 * α - 1) := by rw [← Real.rpow_add ht]; congr 1; ring
      calc totalGradNormSq (balakrishnanNeg α u) x t * t
        _ ≤ (Real.Gamma (1 - α) * A * t ^ (α - 1)) ^ 2 * t := mul_le_mul_of_nonneg_right hsq' ht.le
        _ = Real.Gamma (1 - α) ^ 2 * A ^ 2 * ((t ^ (α - 1)) ^ 2 * t) := by ring
        _ = _ := by rw [htp]
    calc ENNReal.ofReal (r ^ (-(2 * α + n))) *
          ∫⁻ x in ball x₀ r, ∫⁻ t in Ioo (0 : ℝ) r,
            ENNReal.ofReal (totalGradNormSq (balakrishnanNeg α u) x t * t)
      _ ≤ ENNReal.ofReal (r ^ (-(2 * α + n))) *
            ∫⁻ _ in ball x₀ r,
              (ENNReal.ofReal (Real.Gamma (1 - α) ^ 2 * A ^ 2) *
                ENNReal.ofReal (r ^ (2 * α) / (2 * α))) := by
          refine mul_le_mul_right (setLIntegral_mono' measurableSet_ball fun x _ ↦ ?_) _
          calc _ ≤ ∫⁻ t in Ioo (0 : ℝ) r,
                    ENNReal.ofReal (Real.Gamma (1 - α) ^ 2 * A ^ 2) *
                      ENNReal.ofReal (t ^ (2 * α - 1)) :=
                setLIntegral_mono' measurableSet_Ioo fun t ht ↦ hpt x ht.1
            _ = ENNReal.ofReal (Real.Gamma (1 - α) ^ 2 * A ^ 2) *
                  ENNReal.ofReal (r ^ (2 * α) / (2 * α)) := by
                rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
                  lintegral_Ioo_rpow (by linarith) hr, show 2 * α - 1 + 1 = 2 * α by ring]
      _ = ENNReal.ofReal (Real.Gamma (1 - α) ^ 2 * (ω / (2 * α))) *
            harmonicBlochSeminorm u ^ 2 := by
          rw [setLIntegral_const, Measure.addHaar_ball_of_pos volume x₀ hr, ← Real.rpow_natCast r,
            ← ENNReal.ofReal_toReal (measure_ball_lt_top (μ := volume) (x := (0 : E)) (r := 1)).ne,
            ← measureReal_def, ← ENNReal.ofReal_toReal hHB_lt.ne, ← ENNReal.ofReal_pow
              ENNReal.toReal_nonneg]
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have hrp : r ^ (-(2 * α + n)) * r ^ (2 * α) * r ^ n = 1 := by
            rw [← Real.rpow_add hr, ← Real.rpow_add hr,
              show -(2 * α + n) + 2 * α + n = 0 by ring, Real.rpow_zero]
          calc r ^ (-(2 * α + n)) * (Real.Gamma (1 - α) ^ 2 * A ^ 2 * (r ^ (2 * α) / (2 * α)) *
                (r ^ n * ω))
            _ = (r ^ (-(2 * α + n)) * r ^ (2 * α) * r ^ n) *
                  (Real.Gamma (1 - α) ^ 2 * (ω / (2 * α)) * A ^ 2) := by ring
            _ = _ := by rw [hrp, one_mul]
  have h1 := ENNReal.rpow_le_rpow hsq (by positivity : (0 : ℝ) ≤ 1 / 2)
  rw [ennrpow_sq_half_bc, ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ennrpow_sq_half_bc,
    ofReal_rpow_half_eq_sqrt_bc (by positivity), Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq hG.le] at h1
  exact h1.trans ((mul_le_mul_right hHB_le _).trans_eq (by
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]))

/-- Forward Balakrishnan Carleson bound for `α = -β ∈ (-1, 0)`. -/
private lemma balakrishnanCarlesonSeminorm_le_of_neg {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {u : E → ℝ → ℝ}, IsHarmonicOnUpperHalfSpace u →
      balakrishnanCarlesonSeminorm (-β) u ≤
        ENNReal.ofReal C * scaledHarmonicCarlesonSeminorm (-β) u := by
  set n : ℝ := (finrank ℝ E : ℝ)
  set ω : ℝ := volume.real (ball (0 : E) 1)
  have hω : 0 < ω :=
    ENNReal.toReal_pos (measure_ball_pos volume (0 : E) one_pos).ne' measure_ball_lt_top.ne
  set V : ℝ := volume.real (ball (0 : WithLp 2 (E × ℝ)) 1)
  have hV : 0 < V :=
    ENNReal.toReal_pos (measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne
  set C_box : ℝ := (2 ^ (finrank ℝ E + 1) * ((finrank ℝ E + 1 : ℕ) : ℝ) * 4) ^ 2 *
    (2 : ℝ) ^ (finrank ℝ E + 1) / V
  set C_ton : ℝ := ω * (2 : ℝ) ^ (-n) * ((8 / 5 : ℝ) * (5 / 2 : ℝ) ^ (2 * β)) *
    (3 : ℝ) ^ (n - 2 * β)
  set C_d : ℝ := 2 ^ (finrank ℝ E + 1) * ((finrank ℝ E + 1 : ℕ) : ℝ) * 4 *
    max ((2 : ℝ) ^ (1 - (0 : ℝ))) ((3 / 2 : ℝ) ^ ((0 : ℝ) - 1))
  set C_HB : ℝ := Real.sqrt (max ((2 : ℝ) ^ (2 * n + 4 * (-β) + 2)) ((2 : ℝ) ^ (2 * n)) / V)
  have hG : 0 < Real.Gamma (1 - β) := Real.Gamma_pos_of_pos (by linarith)
  set C_sq : ℝ := (Real.Gamma (1 - β))⁻¹ ^ 2 * 3 *
    ((1 - β)⁻¹ ^ 2 * (C_box * (2 : ℝ) ^ (n + 3) * C_ton) +
      (C_box * (2 : ℝ) ^ (n + 3) * C_ton) +
      (C_d / (1 + β)) ^ 2 * (ω / 2) * C_HB ^ 2)
  have hC_sq : 0 < C_sq := by
    have h1 : 0 < C_box := by positivity
    have h2 : 0 < C_ton := by positivity
    have h3 : 0 < (1 - β)⁻¹ ^ 2 * (C_box * (2 : ℝ) ^ (n + 3) * C_ton) := by positivity
    have h4 : 0 < (C_d / (1 + β)) ^ 2 * (ω / 2) * C_HB ^ 2 := by
      have hCHB : 0 < C_HB := Real.sqrt_pos.mpr (div_pos (lt_max_of_lt_left (by positivity)) hV)
      have hCd : 0 < C_d := by
        have hmax : (0 : ℝ) < max ((2 : ℝ) ^ (1 - (0 : ℝ))) ((3 / 2 : ℝ) ^ ((0 : ℝ) - 1)) :=
          lt_max_of_lt_left (by positivity)
        positivity
      positivity
    positivity
  refine ⟨Real.sqrt C_sq, Real.sqrt_pos.mpr hC_sq, fun {u} hu ↦ ?_⟩
  by_cases htop : scaledHarmonicCarlesonSeminorm (-β) u = ⊤
  · rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (Real.sqrt_pos.mpr hC_sq)).ne']; exact le_top
  suffices hsq : balakrishnanCarlesonSeminorm (-β) u ^ 2 ≤
      ENNReal.ofReal C_sq * scaledHarmonicCarlesonSeminorm (-β) u ^ 2 by
    have h := ENNReal.rpow_le_rpow hsq (by positivity : (0 : ℝ) ≤ 1 / 2)
    rwa [ennrpow_sq_half_bc, ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ennrpow_sq_half_bc,
      ofReal_rpow_half_eq_sqrt_bc hC_sq.le] at h
  have hHB_le : harmonicBlochSeminorm u ≤
      ENNReal.ofReal C_HB * scaledHarmonicCarlesonSeminorm (-β) u :=
    harmonicBlochSeminorm_le_scaledHarmonicCarlesonSeminorm (-β) hu
  have hHB_lt : harmonicBlochSeminorm u < ⊤ :=
    hHB_le.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_top_iff_ne_top.mpr htop))
  set A : ℝ := (harmonicBlochSeminorm u).toReal
  have hgrad : ∀ (y : E) {τ : ℝ}, 0 < τ →
      ‖fderiv ℝ (toUpperHalfSpace u) (WithLp.toLp 2 (y, τ))‖ ≤ A * τ ^ ((0 : ℝ) - 1) := by
    intro y τ hτ
    have h1 :=
      (ENNReal.ofReal_le_iff_le_toReal hHB_lt.ne).mp (le_harmonicBlochSeminorm (u := u) y hτ)
    rw [sqrt_totalGradNormSq] at h1
    rw [show (0 : ℝ) - 1 = -1 by ring, Real.rpow_neg_one, ← div_eq_mul_inv]
    exact (le_div_iff₀ hτ).mpr (by linarith)
  set w : E → ℝ → ℝ := fun y τ ↦ -(deriv (fun σ ↦ u y σ) τ)
  have hw_harm : IsHarmonicOnUpperHalfSpace w := (isHarmonicOnUpperHalfSpace_timeDeriv hu).neg
  have hdw_eq (y : E) (τ : ℝ) :
      ‖fderiv ℝ (toUpperHalfSpace w) (WithLp.toLp 2 (y, τ))‖ =
        ‖fderiv ℝ (toUpperHalfSpace (fun a b ↦ deriv (fun σ ↦ u a σ) b))
          (WithLp.toLp 2 (y, τ))‖ := by
    have hneg : toUpperHalfSpace w =
        -(toUpperHalfSpace (fun a b ↦ deriv (fun σ ↦ u a σ) b)) := rfl
    rw [hneg, fderiv_neg, norm_neg]
  set B : E → ℝ → ℝ≥0∞ := fun x s ↦
    ∫⁻ y in ball x (s / 2), ∫⁻ σ in Ioo (s / 2) (5 * s / 2),
      ENNReal.ofReal (totalGradNormSq u y σ)
  have hbox_pt (x : E) {t s ρ : ℝ} (hρ : 0 < ρ) (hρts : ρ ≤ (t + s) / 2)
      (hsub : Ioo (t + s - ρ) (t + s + ρ) ⊆ Ioo (ρ) (5 * ρ)) :
      ENNReal.ofReal (‖fderiv ℝ (toUpperHalfSpace w) (WithLp.toLp 2 (x, t + s))‖ ^ 2) ≤
        ENNReal.ofReal (C_box * ρ ^ (-(n + 3))) * B x (2 * ρ) := by
    rw [hdw_eq]
    refine (norm_fderiv_timeDeriv_sq_le_setLIntegral_box hu x hρ hρts).trans ?_
    dsimp only [C_box, B, n]
    rw [show 2 * ρ / 2 = ρ by ring, show 5 * (2 * ρ) / 2 = 5 * ρ by ring]
    exact mul_le_mul_right (setLIntegral_mono' measurableSet_ball fun y _ ↦
      lintegral_mono_set hsub) _
  rw [balakrishnanCarlesonSeminorm_def, balakrishnanOp_neg (neg_lt_zero.mpr hβ0), neg_neg,
    harmonicCarlesonSeminorm_sq_le_iff]
  intro x₀ r hr
  -- Pointwise split of `‖∇ (balakrishnanPos β u)(x, t)‖` into `(0, t)`, `(t, r)`, `[r, ∞)`
  have hpt_split (x : E) {t : ℝ} (ht0 : 0 < t) (htr : t < r) :
      ENNReal.ofReal (totalGradNormSq (balakrishnanPos β u) x t * t) ≤
        ENNReal.ofReal ((Real.Gamma (1 - β))⁻¹ ^ 2 * 3) *
          (ENNReal.ofReal ((1 - β)⁻¹ ^ 2 * (C_box * (2 : ℝ) ^ (n + 3))) *
              (ENNReal.ofReal (t ^ (-(n + 2 * β))) * B x t) +
            ENNReal.ofReal t *
              (∫⁻ s in Ioo t r,
                ENNReal.ofReal (s ^ (-β) *
                  ‖fderiv ℝ (toUpperHalfSpace w) (WithLp.toLp 2 (x, t + s))‖)) ^ 2 +
            ENNReal.ofReal ((C_d * A / (1 + β)) ^ 2 * r ^ (-2 - 2 * β) * t)) := by
    have hfd := (hasFDerivAt_balakrishnanPos hβ1 (by linarith) ENNReal.toReal_nonneg hu hgrad
      x ht0).fderiv
    have hnorm_le : ‖fderiv ℝ (toUpperHalfSpace (balakrishnanPos β u)) (WithLp.toLp 2 (x, t))‖ ≤
        (Real.Gamma (1 - β))⁻¹ * ∫ s in Ioi (0 : ℝ),
          s ^ (-β) * ‖fderiv ℝ (toUpperHalfSpace w) (WithLp.toLp 2 (x, t + s))‖ := by
      rw [hfd, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hG.le)]
      refine mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans_eq ?_)
        (inv_nonneg.mpr hG.le)
      refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
      rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (mem_Ioi.mp hs).le _)]
    have hlin_le : ENNReal.ofReal
        (‖fderiv ℝ (toUpperHalfSpace (balakrishnanPos β u)) (WithLp.toLp 2 (x, t))‖) ≤
        ENNReal.ofReal (Real.Gamma (1 - β))⁻¹ *
          ((∫⁻ s in Ioo (0 : ℝ) t, ENNReal.ofReal (s ^ (-β) *
              ‖fderiv ℝ (toUpperHalfSpace w) (WithLp.toLp 2 (x, t + s))‖)) +
            (∫⁻ s in Ioo t r, ENNReal.ofReal (s ^ (-β) *
              ‖fderiv ℝ (toUpperHalfSpace w) (WithLp.toLp 2 (x, t + s))‖)) +
            (∫⁻ s in Ici r, ENNReal.ofReal (s ^ (-β) *
              ‖fderiv ℝ (toUpperHalfSpace w) (WithLp.toLp 2 (x, t + s))‖))) := by
      refine (ENNReal.ofReal_le_ofReal hnorm_le).trans ?_
      rw [ENNReal.ofReal_mul (inv_nonneg.mpr hG.le)]
      refine mul_le_mul_right ?_ _
      have hint_to_lin : ENNReal.ofReal (∫ s in Ioi (0 : ℝ),
            s ^ (-β) * ‖fderiv ℝ (toUpperHalfSpace w) (WithLp.toLp 2 (x, t + s))‖) ≤
          ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal
            (s ^ (-β) * ‖fderiv ℝ (toUpperHalfSpace w) (WithLp.toLp 2 (x, t + s))‖) := by
        calc ENNReal.ofReal (∫ s in Ioi (0 : ℝ),
                s ^ (-β) * ‖fderiv ℝ (toUpperHalfSpace w) (WithLp.toLp 2 (x, t + s))‖)
          _ ≤ ‖∫ s in Ioi (0 : ℝ),
                s ^ (-β) * ‖fderiv ℝ (toUpperHalfSpace w) (WithLp.toLp 2 (x, t + s))‖‖ₑ := by
              rw [Real.eNorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal (le_abs_self _)
          _ ≤ ∫⁻ s in Ioi (0 : ℝ),
                ‖s ^ (-β) * ‖fderiv ℝ (toUpperHalfSpace w) (WithLp.toLp 2 (x, t + s))‖‖ₑ :=
              eNorm_integral_le_lintegral_eNorm _
          _ = _ := setLIntegral_congr_fun measurableSet_Ioi fun s hs ↦
              Real.eNorm_eq_ofReal (mul_nonneg (Real.rpow_nonneg (mem_Ioi.mp hs).le _)
                (norm_nonneg _))
      refine hint_to_lin.trans ?_
      have hcov : Ioi (0 : ℝ) ⊆ Ioo 0 t ∪ Ioo t r ∪ Ici r ∪ {t} := fun s hs ↦ by
        rcases lt_trichotomy s t with hlt | rfl | hgt
        · exact Or.inl (Or.inl (Or.inl ⟨hs, hlt⟩))
        · exact Or.inr rfl
        · rcases lt_or_ge s r with hsr | hrs
          · exact Or.inl (Or.inl (Or.inr ⟨hgt, hsr⟩))
          · exact Or.inl (Or.inr hrs)
      calc ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (s ^ (-β) *
              ‖fderiv ℝ (toUpperHalfSpace w) (WithLp.toLp 2 (x, t + s))‖)
        _ ≤ ∫⁻ s in Ioo 0 t ∪ Ioo t r ∪ Ici r ∪ {t}, _ := lintegral_mono_set hcov
        _ ≤ _ := by
            refine (lintegral_union_le _ _ _).trans ?_
            rw [lintegral_singleton, Real.volume_singleton, mul_zero, add_zero]
            exact (lintegral_union_le _ _ _).trans
              (add_le_add_left (lintegral_union_le _ _ _) _)
    have hsq_le := pow_le_pow_left' hlin_le 2
    rw [← ENNReal.ofReal_pow (norm_nonneg _), mul_pow,
      ← ENNReal.ofReal_pow (inv_nonneg.mpr hG.le)] at hsq_le
    -- Bound Piece 1: `s ∈ (0, t)` via `hbox_pt` with `ρ = t / 2`
    have hI1 : ENNReal.ofReal t * (∫⁻ s in Ioo (0 : ℝ) t,
          ENNReal.ofReal (s ^ (-β) *
            ‖fderiv ℝ (toUpperHalfSpace w) (WithLp.toLp 2 (x, t + s))‖)) ^ 2 ≤
        ENNReal.ofReal ((1 - β)⁻¹ ^ 2 * (C_box * (2 : ℝ) ^ (n + 3))) *
          (ENNReal.ofReal (t ^ (-(n + 2 * β))) * B x t) := by
      have hM : ∀ s ∈ Ioo (0 : ℝ) t,
          ENNReal.ofReal (‖fderiv ℝ (toUpperHalfSpace w) (WithLp.toLp 2 (x, t + s))‖) ≤
            (ENNReal.ofReal (C_box * (t / 2) ^ (-(n + 3))) * B x t) ^ (1 / 2 : ℝ) := by
        intro s hs
        have h1 := hbox_pt x (t := t) (s := s) (ρ := t / 2) (half_pos ht0) (by linarith [hs.1])
          (fun σ hσ ↦ ⟨by linarith [hs.1, hσ.1], by linarith [hs.2, hσ.2]⟩)
        rw [show 2 * (t / 2) = t by ring] at h1
        have h2 := ENNReal.rpow_le_rpow h1 (by positivity : (0 : ℝ) ≤ 1 / 2)
        rwa [ENNReal.ofReal_pow (norm_nonneg _), ennrpow_sq_half_bc] at h2
      have hlin1 : ∫⁻ s in Ioo (0 : ℝ) t, ENNReal.ofReal (s ^ (-β) *
            ‖fderiv ℝ (toUpperHalfSpace w) (WithLp.toLp 2 (x, t + s))‖) ≤
          ENNReal.ofReal (t ^ (1 - β) / (1 - β)) *
            (ENNReal.ofReal (C_box * (t / 2) ^ (-(n + 3))) * B x t) ^ (1 / 2 : ℝ) := by
        calc _ ≤ ∫⁻ s in Ioo (0 : ℝ) t, ENNReal.ofReal (s ^ (-β)) *
                  (ENNReal.ofReal (C_box * (t / 2) ^ (-(n + 3))) * B x t) ^ (1 / 2 : ℝ) := by
              refine setLIntegral_mono' measurableSet_Ioo fun s hs ↦ ?_
              rw [ENNReal.ofReal_mul (Real.rpow_nonneg hs.1.le _)]
              exact mul_le_mul_right (hM s hs) _
          _ = (∫⁻ s in Ioo (0 : ℝ) t, ENNReal.ofReal (s ^ (-β))) * _ :=
              lintegral_mul_const'' _ ((measurable_id.pow_const _).ennreal_ofReal.aemeasurable)
          _ = _ := by
              rw [lintegral_Ioo_rpow (by linarith) ht0, show -β + 1 = 1 - β by ring]
      have hsq1 := mul_le_mul_right (pow_le_pow_left' hlin1 2) (ENNReal.ofReal t)
      rw [mul_pow,
        show ((ENNReal.ofReal (C_box * (t / 2) ^ (-(n + 3))) * B x t) ^ (1 / 2 : ℝ)) ^ 2 =
          ENNReal.ofReal (C_box * (t / 2) ^ (-(n + 3))) * B x t by
            rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num,
        ← ENNReal.ofReal_pow (by positivity)] at hsq1
      refine hsq1.trans_eq ?_
      rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul ht0.le,
        ← ENNReal.ofReal_mul (by positivity), ← mul_assoc (ENNReal.ofReal _),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 2
      have h1 : (t / 2) ^ (-(n + 3)) = (2 : ℝ) ^ (n + 3) * t ^ (-(n + 3)) := by
        rw [div_eq_mul_inv, Real.mul_rpow ht0.le (by positivity), Real.inv_rpow zero_le_two,
          ← Real.rpow_neg zero_le_two, neg_neg, mul_comm]
      have h2 : t * (t ^ (1 - β)) ^ 2 * t ^ (-(n + 3)) = t ^ (-(n + 2 * β)) := by
        rw [← Real.rpow_natCast (t ^ (1 - β)) 2, Nat.cast_ofNat, ← Real.rpow_mul ht0.le]
        calc t * t ^ ((1 - β) * 2) * t ^ (-(n + 3))
          _ = t ^ (1 : ℝ) * t ^ ((1 - β) * 2) * t ^ (-(n + 3)) := by rw [Real.rpow_one]
          _ = t ^ (-(n + 2 * β)) := by
              rw [← Real.rpow_add ht0, ← Real.rpow_add ht0]; congr 1; ring
      rw [h1]
      calc t * (t ^ (1 - β) / (1 - β)) ^ 2 * (C_box * ((2 : ℝ) ^ (n + 3) * t ^ (-(n + 3))))
        _ = (1 - β)⁻¹ ^ 2 * (C_box * (2 : ℝ) ^ (n + 3)) *
              (t * (t ^ (1 - β)) ^ 2 * t ^ (-(n + 3))) := by ring
        _ = _ := by rw [h2]
    -- Bound Piece 3: `s ∈ [r, ∞)` via pointwise `C_d * A * s^{-2}`
    have hI3 : ENNReal.ofReal t * (∫⁻ s in Ici r,
          ENNReal.ofReal (s ^ (-β) *
            ‖fderiv ℝ (toUpperHalfSpace w) (WithLp.toLp 2 (x, t + s))‖)) ^ 2 ≤
        ENNReal.ofReal ((C_d * A / (1 + β)) ^ 2 * r ^ (-2 - 2 * β) * t) := by
      have hlin3 : ∫⁻ s in Ici r, ENNReal.ofReal (s ^ (-β) *
            ‖fderiv ℝ (toUpperHalfSpace w) (WithLp.toLp 2 (x, t + s))‖) ≤
          ENNReal.ofReal (C_d * A / (1 + β) * r ^ (-1 - β)) := by
        calc _ ≤ ∫⁻ s in Ici r, ENNReal.ofReal (C_d * A) * ENNReal.ofReal (s ^ (-β - 2)) := by
              refine setLIntegral_mono' measurableSet_Ici fun s hs ↦ ?_
              have hs0 : 0 < s := lt_of_lt_of_le hr hs
              rw [← ENNReal.ofReal_mul (by positivity)]
              refine ENNReal.ofReal_le_ofReal ?_
              have hbd := hdw_eq x (t + s) ▸
                norm_fderiv_timeDeriv_le_of_grad_bound ENNReal.toReal_nonneg hu hgrad x
                  (show 0 < t + s by linarith)
              rw [show (0 : ℝ) - 2 = -2 by ring] at hbd
              have hts : (t + s) ^ (-2 : ℝ) ≤ s ^ (-2 : ℝ) :=
                Real.rpow_le_rpow_of_nonpos hs0 (by linarith) (by norm_num)
              have hsp : s ^ (-β) * s ^ (-2 : ℝ) = s ^ (-β - 2) := by
                rw [← Real.rpow_add hs0, sub_eq_add_neg]
              calc s ^ (-β) * ‖fderiv ℝ (toUpperHalfSpace w) (WithLp.toLp 2 (x, t + s))‖
                _ ≤ s ^ (-β) * (C_d * A * s ^ (-2 : ℝ)) :=
                    mul_le_mul_of_nonneg_left (hbd.trans (mul_le_mul_of_nonneg_left hts
                      (by positivity))) (Real.rpow_nonneg hs0.le _)
                _ = C_d * A * (s ^ (-β) * s ^ (-2 : ℝ)) := by ring
                _ = _ := by rw [hsp]
          _ = ENNReal.ofReal (C_d * A) * ENNReal.ofReal (r ^ (-β - 2 + 1) / (-(-β - 2 + 1))) := by
              rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
                lintegral_Ici_rpow (by linarith) hr]
          _ = _ := by
              rw [← ENNReal.ofReal_mul (by positivity)]
              congr 1; rw [show -β - 2 + 1 = -1 - β by ring, show -(-1 - β) = 1 + β by ring]; ring
      have hsq3 := mul_le_mul_right (pow_le_pow_left' hlin3 2) (ENNReal.ofReal t)
      rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul ht0.le] at hsq3
      refine hsq3.trans_eq ?_
      congr 1
      have hrp : (r ^ (-1 - β)) ^ 2 = r ^ (-2 - 2 * β) := by
        rw [← Real.rpow_natCast (r ^ (-1 - β)) 2, Nat.cast_ofNat, ← Real.rpow_mul hr.le]
        congr 1; ring
      rw [mul_pow, hrp]; ring
    rw [totalGradNormSq_def, ENNReal.ofReal_mul (sq_nonneg _)]
    calc ENNReal.ofReal (‖fderiv ℝ (toUpperHalfSpace (balakrishnanPos β u))
            (WithLp.toLp 2 (x, t))‖ ^ 2) * ENNReal.ofReal t
      _ ≤ (ENNReal.ofReal ((Real.Gamma (1 - β))⁻¹ ^ 2) *
            (3 * ((∫⁻ s in Ioo (0 : ℝ) t, _) ^ 2 + (∫⁻ s in Ioo t r, _) ^ 2 +
              (∫⁻ s in Ici r, _) ^ 2))) * ENNReal.ofReal t :=
          mul_le_mul_left (hsq_le.trans (mul_le_mul_right (add_three_sq_le_bc _ _ _) _)) _
      _ = ENNReal.ofReal ((Real.Gamma (1 - β))⁻¹ ^ 2 * 3) *
            (ENNReal.ofReal t * (∫⁻ s in Ioo (0 : ℝ) t, _) ^ 2 +
              ENNReal.ofReal t * (∫⁻ s in Ioo t r, _) ^ 2 +
              ENNReal.ofReal t * (∫⁻ s in Ici r, _) ^ 2) := by
          rw [ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_ofNat]; ring
      _ ≤ _ := mul_le_mul_right (add_le_add (add_le_add hI1 le_rfl) hI3) _
  -- Bound the integral of Piece 2 (`Ioo t r`) via Cauchy–Schwarz + Tonelli
  have hB_prod_meas : Measurable (fun p : E × ℝ ↦ B p.1 p.2) :=
    measurable_box_integral_prod hu
  have hcs (x : E) (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) r) :
      ENNReal.ofReal t * (∫⁻ s in Ioo t r,
          ENNReal.ofReal (s ^ (-β) *
            ‖fderiv ℝ (toUpperHalfSpace w) (WithLp.toLp 2 (x, t + s))‖)) ^ 2 ≤
        ∫⁻ s in Ioo t r, ENNReal.ofReal (s ^ (2 - 2 * β) *
          (C_box * (s / 2) ^ (-(n + 3)))) * B x s := by
    have hM_meas : Measurable (fun s : ℝ ↦
        ENNReal.ofReal (s ^ (2 - 2 * β) * (C_box * (s / 2) ^ (-(n + 3)))) * B x s) :=
      (((measurable_id.pow_const _).mul
        (((measurable_id.div_const 2).pow_const _).const_mul C_box)).ennreal_ofReal).mul
        (hB_prod_meas.comp (measurable_const.prodMk measurable_id))
    set g : ℝ → ℝ≥0∞ := fun s ↦
      (ENNReal.ofReal (s ^ (2 - 2 * β) * (C_box * (s / 2) ^ (-(n + 3)))) * B x s) ^ (1 / 2 : ℝ)
    have hpt_cs (s : ℝ) (hs : s ∈ Ioo t r) :
        ENNReal.ofReal (s ^ (-β) *
            ‖fderiv ℝ (toUpperHalfSpace w) (WithLp.toLp 2 (x, t + s))‖) ≤
          ENNReal.ofReal (s⁻¹) * g s := by
      have hs0 : 0 < s := lt_trans ht.1 hs.1
      have h1 := hbox_pt x (t := t) (s := s) (ρ := s / 2) (half_pos hs0) (by linarith [ht.1])
        (fun σ hσ ↦ ⟨by linarith [ht.1, hσ.1], by linarith [hs.1, hσ.2]⟩)
      rw [show 2 * (s / 2) = s by ring] at h1
      have h2 := ENNReal.rpow_le_rpow h1 (by positivity : (0 : ℝ) ≤ 1 / 2)
      rw [ENNReal.ofReal_pow (norm_nonneg _), ennrpow_sq_half_bc] at h2
      rw [ENNReal.ofReal_mul (Real.rpow_nonneg hs0.le _)]
      have hsp : ENNReal.ofReal (s ^ (-β)) =
          ENNReal.ofReal (s⁻¹) * (ENNReal.ofReal (s ^ (2 - 2 * β))) ^ (1 / 2 : ℝ) := by
        rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hs0.le _) (by positivity),
          ← Real.rpow_mul hs0.le, ← ENNReal.ofReal_mul (inv_nonneg.mpr hs0.le),
          ← Real.rpow_neg_one s, ← Real.rpow_add hs0]
        congr 2; ring
      rw [hsp, mul_assoc]
      refine mul_le_mul_right ?_ _
      refine (mul_le_mul_right h2 _).trans_eq ?_
      rw [← ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← mul_assoc,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg hs0.le _)]
    have h1 : (∫⁻ s in Ioo t r, ENNReal.ofReal (s ^ (-β) *
          ‖fderiv ℝ (toUpperHalfSpace w) (WithLp.toLp 2 (x, t + s))‖)) ^ 2 ≤
        (∫⁻ s in Ioo t r, ENNReal.ofReal (s⁻¹) ^ 2) * (∫⁻ s in Ioo t r, g s ^ 2) := by
      refine (pow_le_pow_left'
        (setLIntegral_mono' measurableSet_Ioo fun s hs ↦ hpt_cs s hs) 2).trans
        (lintegral_mul_sq_le _ ?_ ?_)
      · exact (measurable_id.inv.ennreal_ofReal).aemeasurable
      · exact (hM_meas.pow_const _).aemeasurable
    have hinv : ∫⁻ s in Ioo t r, ENNReal.ofReal (s⁻¹) ^ 2 ≤ ENNReal.ofReal (t⁻¹) := by
      calc ∫⁻ s in Ioo t r, ENNReal.ofReal (s⁻¹) ^ 2
        _ ≤ ∫⁻ s in Ici t, ENNReal.ofReal (s ^ (-2 : ℝ)) := by
            refine (setLIntegral_mono' measurableSet_Ioo fun s hs ↦ ?_).trans
              (lintegral_mono_set fun s hs ↦ hs.1.le)
            have hs0 : 0 < s := lt_trans ht.1 hs.1
            rw [← ENNReal.ofReal_pow (inv_nonneg.mpr hs0.le)]
            refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
            rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hs0.le,
              Real.rpow_natCast, inv_pow]
        _ = ENNReal.ofReal (t⁻¹) := by
            rw [lintegral_Ici_rpow (by norm_num) ht.1]
            congr 1; norm_num; rw [Real.rpow_neg_one]
    have hg2 (s : ℝ) : g s ^ 2 =
        ENNReal.ofReal (s ^ (2 - 2 * β) * (C_box * (s / 2) ^ (-(n + 3)))) * B x s := by
      dsimp only [g]; rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
    simp_rw [hg2] at h1
    calc ENNReal.ofReal t * _
      _ ≤ ENNReal.ofReal t * (ENNReal.ofReal (t⁻¹) * _) :=
          mul_le_mul_right (h1.trans (mul_le_mul_left hinv _)) _
      _ = _ := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul ht.1.le, mul_inv_cancel₀ ht.1.ne',
            ENNReal.ofReal_one, one_mul]
  have hI2_swap (x : E) : ∫⁻ t in Ioo (0 : ℝ) r, ∫⁻ s in Ioo t r,
        ENNReal.ofReal (s ^ (2 - 2 * β) * (C_box * (s / 2) ^ (-(n + 3)))) * B x s =
      ENNReal.ofReal (C_box * (2 : ℝ) ^ (n + 3)) *
        ∫⁻ s in Ioo (0 : ℝ) r, ENNReal.ofReal (s ^ (-(n + 2 * β))) * B x s := by
    set M : ℝ → ℝ≥0∞ := fun s ↦
      ENNReal.ofReal (s ^ (2 - 2 * β) * (C_box * (s / 2) ^ (-(n + 3)))) * B x s
    have hM_meas : Measurable M :=
      (((measurable_id.pow_const _).mul
        (((measurable_id.div_const 2).pow_const _).const_mul C_box)).ennreal_ofReal).mul
        (hB_prod_meas.comp (measurable_const.prodMk measurable_id))
    have hts_meas : Measurable (fun p : ℝ × ℝ ↦ (Ioo p.1 r).indicator M p.2) := by
      have hset : MeasurableSet {p : ℝ × ℝ | p.1 < p.2 ∧ p.2 < r} :=
        (measurableSet_lt measurable_fst measurable_snd).inter
          (measurableSet_lt measurable_snd measurable_const)
      have hrew : (fun p : ℝ × ℝ ↦ (Ioo p.1 r).indicator M p.2) =
          {p : ℝ × ℝ | p.1 < p.2 ∧ p.2 < r}.indicator (fun p ↦ M p.2) := by
        ext p; by_cases hp : p.1 < p.2 ∧ p.2 < r <;> simp [hp]
      rw [hrew]; exact (hM_meas.comp measurable_snd).indicator hset
    have h1 : ∫⁻ t in Ioo (0 : ℝ) r, ∫⁻ s in Ioo t r, M s =
        ∫⁻ t in Ioo (0 : ℝ) r, ∫⁻ s in Ioo (0 : ℝ) r, (Ioo t r).indicator M s := by
      refine setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
      rw [lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
        inter_eq_self_of_subset_left (Ioo_subset_Ioo ht.1.le le_rfl)]
    rw [h1, lintegral_lintegral_swap hts_meas.aemeasurable,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    have h2 : ∫⁻ t in Ioo (0 : ℝ) r, (Ioo t r).indicator M s =
        ∫⁻ t in Ioo (0 : ℝ) s, M s := by
      rw [← lintegral_indicator measurableSet_Ioo (s := Ioo 0 r),
        ← lintegral_indicator measurableSet_Ioo (s := Ioo 0 s)]
      refine lintegral_congr fun t ↦ ?_
      by_cases hts : t ∈ Ioo 0 s
      · simp [hts, show t ∈ Ioo 0 r from ⟨hts.1, lt_trans hts.2 hs.2⟩,
          show s ∈ Ioo t r from ⟨hts.2, hs.2⟩]
      · by_cases htr : t ∈ Ioo 0 r
        · have hnot : s ∉ Ioo t r := fun h ↦ hts ⟨htr.1, h.1⟩
          simp [hts, htr, hnot]
        · simp [hts, htr]
    rw [h2, setLIntegral_const, Real.volume_Ioo, sub_zero, ← mul_assoc, mul_comm (M s)]
    dsimp only [M]
    rw [← mul_assoc, ← ENNReal.ofReal_mul hs.1.le, ← mul_assoc,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 2
    have h1' : (s / 2) ^ (-(n + 3)) = (2 : ℝ) ^ (n + 3) * s ^ (-(n + 3)) := by
      rw [div_eq_mul_inv, Real.mul_rpow hs.1.le (by positivity), Real.inv_rpow zero_le_two,
        ← Real.rpow_neg zero_le_two, neg_neg, mul_comm]
    have h2' : s * s ^ (2 - 2 * β) * s ^ (-(n + 3)) = s ^ (-(n + 2 * β)) := by
      calc s * s ^ (2 - 2 * β) * s ^ (-(n + 3))
        _ = s ^ (1 : ℝ) * s ^ (2 - 2 * β) * s ^ (-(n + 3)) := by rw [Real.rpow_one]
        _ = s ^ (-(n + 2 * β)) := by
            rw [← Real.rpow_add hs.1, ← Real.rpow_add hs.1]; congr 1; ring
    rw [h1']
    calc s * s ^ (2 - 2 * β) * (C_box * ((2 : ℝ) ^ (n + 3) * s ^ (-(n + 3))))
      _ = C_box * (2 : ℝ) ^ (n + 3) * (s * s ^ (2 - 2 * β) * s ^ (-(n + 3))) := by ring
      _ = _ := by rw [h2']
  have hton := tonelli_box_scaledHarmonicCarleson hβ0 hu x₀ hr
  have hI3_box : ∫⁻ _ in ball x₀ r, ∫⁻ t in Ioo (0 : ℝ) r,
        ENNReal.ofReal ((C_d * A / (1 + β)) ^ 2 * r ^ (-2 - 2 * β) * t) ≤
      ENNReal.ofReal ((C_d / (1 + β)) ^ 2 * (ω / 2) * C_HB ^ 2 * r ^ (n - 2 * β)) *
        scaledHarmonicCarlesonSeminorm (-β) u ^ 2 := by
    have htime : ∫⁻ t in Ioo (0 : ℝ) r,
        ENNReal.ofReal ((C_d * A / (1 + β)) ^ 2 * r ^ (-2 - 2 * β) * t) =
        ENNReal.ofReal ((C_d * A / (1 + β)) ^ 2 * r ^ (-2 - 2 * β) * (r ^ 2 / 2)) := by
      have hcongr : ∀ t ∈ Ioo (0 : ℝ) r,
          ENNReal.ofReal ((C_d * A / (1 + β)) ^ 2 * r ^ (-2 - 2 * β) * t) =
            ENNReal.ofReal ((C_d * A / (1 + β)) ^ 2 * r ^ (-2 - 2 * β)) *
              ENNReal.ofReal (t ^ (1 : ℝ)) := fun t _ ↦ by
        rw [Real.rpow_one, ← ENNReal.ofReal_mul (by positivity)]
      rw [setLIntegral_congr_fun measurableSet_Ioo hcongr,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_Ioo_rpow (by norm_num) hr,
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [show (1 : ℝ) + 1 = 2 by norm_num, Real.rpow_two]
    rw [htime, setLIntegral_const, Measure.addHaar_ball_of_pos volume x₀ hr,
      ← Real.rpow_natCast r (finrank ℝ E),
      ← ENNReal.ofReal_toReal (measure_ball_lt_top (μ := volume) (x := (0 : E)) (r := 1)).ne,
      ← measureReal_def]
    have hA_sq : ENNReal.ofReal (A ^ 2) ≤
        ENNReal.ofReal (C_HB ^ 2) * scaledHarmonicCarlesonSeminorm (-β) u ^ 2 := by
      have h := pow_le_pow_left' hHB_le 2
      rwa [mul_pow, ← ENNReal.ofReal_toReal hHB_lt.ne, ← ENNReal.ofReal_pow ENNReal.toReal_nonneg,
        ← ENNReal.ofReal_pow (Real.sqrt_nonneg _)] at h
    calc ENNReal.ofReal ((C_d * A / (1 + β)) ^ 2 * r ^ (-2 - 2 * β) * (r ^ 2 / 2)) *
          (ENNReal.ofReal (r ^ n) * ENNReal.ofReal ω)
      _ = ENNReal.ofReal ((C_d / (1 + β)) ^ 2 * (ω / 2) * r ^ (n - 2 * β)) *
            ENNReal.ofReal (A ^ 2) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have hrp : r ^ (-2 - 2 * β) * r ^ 2 * r ^ n = r ^ (n - 2 * β) := by
            rw [← Real.rpow_natCast r 2, Nat.cast_ofNat, ← Real.rpow_add hr, ← Real.rpow_add hr]
            congr 1; ring
          calc (C_d * A / (1 + β)) ^ 2 * r ^ (-2 - 2 * β) * (r ^ 2 / 2) * (r ^ n * ω)
            _ = (C_d / (1 + β)) ^ 2 * (ω / 2) * (r ^ (-2 - 2 * β) * r ^ 2 * r ^ n) * A ^ 2 := by
                ring
            _ = _ := by rw [hrp]
      _ ≤ ENNReal.ofReal ((C_d / (1 + β)) ^ 2 * (ω / 2) * C_HB ^ 2 * r ^ (n - 2 * β)) *
            scaledHarmonicCarlesonSeminorm (-β) u ^ 2 := by
          refine (mul_le_mul_right hA_sq _).trans_eq ?_
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
          congr 2; ring
  have hterm1_meas : Measurable (fun p : E × ℝ ↦
      ENNReal.ofReal (p.2 ^ (-(n + 2 * β))) * B p.1 p.2) :=
    ((measurable_snd.pow_const _).ennreal_ofReal).mul hB_prod_meas
  have hterm1_x_meas : Measurable (fun x : E ↦
      ∫⁻ t in Ioo (0 : ℝ) r, ENNReal.ofReal (t ^ (-(n + 2 * β))) * B x t) :=
    hterm1_meas.lintegral_prod_right'
  have hbox_sum : ∫⁻ x in ball x₀ r, ∫⁻ t in Ioo (0 : ℝ) r,
        ENNReal.ofReal (totalGradNormSq (balakrishnanPos β u) x t * t) ≤
      ENNReal.ofReal (C_sq * r ^ (n - 2 * β)) * scaledHarmonicCarlesonSeminorm (-β) u ^ 2 := by
    have hinner_x (x : E) : ∫⁻ t in Ioo (0 : ℝ) r,
          ENNReal.ofReal (totalGradNormSq (balakrishnanPos β u) x t * t) ≤
        ENNReal.ofReal ((Real.Gamma (1 - β))⁻¹ ^ 2 * 3) *
          (ENNReal.ofReal (((1 - β)⁻¹ ^ 2 + 1) * (C_box * (2 : ℝ) ^ (n + 3))) *
              (∫⁻ t in Ioo (0 : ℝ) r, ENNReal.ofReal (t ^ (-(n + 2 * β))) * B x t) +
            ∫⁻ t in Ioo (0 : ℝ) r,
              ENNReal.ofReal ((C_d * A / (1 + β)) ^ 2 * r ^ (-2 - 2 * β) * t)) := by
      have hm1 : Measurable (fun t : ℝ ↦
          ENNReal.ofReal ((1 - β)⁻¹ ^ 2 * (C_box * (2 : ℝ) ^ (n + 3))) *
            (ENNReal.ofReal (t ^ (-(n + 2 * β))) * B x t)) :=
        measurable_const.mul (hterm1_meas.comp (measurable_const.prodMk measurable_id))
      have hm3 : Measurable (fun t : ℝ ↦
          ENNReal.ofReal ((C_d * A / (1 + β)) ^ 2 * r ^ (-2 - 2 * β) * t)) :=
        (measurable_const.mul measurable_id).ennreal_ofReal
      calc ∫⁻ t in Ioo (0 : ℝ) r, ENNReal.ofReal (totalGradNormSq (balakrishnanPos β u) x t * t)
        _ ≤ ∫⁻ t in Ioo (0 : ℝ) r, ENNReal.ofReal ((Real.Gamma (1 - β))⁻¹ ^ 2 * 3) *
              (ENNReal.ofReal ((1 - β)⁻¹ ^ 2 * (C_box * (2 : ℝ) ^ (n + 3))) *
                  (ENNReal.ofReal (t ^ (-(n + 2 * β))) * B x t) +
                (∫⁻ s in Ioo t r, ENNReal.ofReal (s ^ (2 - 2 * β) *
                  (C_box * (s / 2) ^ (-(n + 3)))) * B x s) +
                ENNReal.ofReal ((C_d * A / (1 + β)) ^ 2 * r ^ (-2 - 2 * β) * t)) := by
            refine setLIntegral_mono' measurableSet_Ioo fun t ht ↦
              (hpt_split x ht.1 ht.2).trans (mul_le_mul_right
                (add_le_add_left (add_le_add_right (hcs x t ht) _) _) _)
        _ = ENNReal.ofReal ((Real.Gamma (1 - β))⁻¹ ^ 2 * 3) *
              ((∫⁻ t in Ioo (0 : ℝ) r,
                  ENNReal.ofReal ((1 - β)⁻¹ ^ 2 * (C_box * (2 : ℝ) ^ (n + 3))) *
                    (ENNReal.ofReal (t ^ (-(n + 2 * β))) * B x t)) +
                (∫⁻ t in Ioo (0 : ℝ) r, ∫⁻ s in Ioo t r,
                  ENNReal.ofReal (s ^ (2 - 2 * β) * (C_box * (s / 2) ^ (-(n + 3)))) * B x s) +
                ∫⁻ t in Ioo (0 : ℝ) r,
                  ENNReal.ofReal ((C_d * A / (1 + β)) ^ 2 * r ^ (-2 - 2 * β) * t)) := by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_right _ hm3,
              lintegral_add_left hm1]
        _ = _ := by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hI2_swap x, ← add_mul,
              ← ENNReal.ofReal_add (by positivity) (by positivity)]
            have hc : (1 - β)⁻¹ ^ 2 * (C_box * (2 : ℝ) ^ (n + 3)) + C_box * (2 : ℝ) ^ (n + 3) =
                ((1 - β)⁻¹ ^ 2 + 1) * (C_box * (2 : ℝ) ^ (n + 3)) := by ring
            rw [hc]
    calc ∫⁻ x in ball x₀ r, ∫⁻ t in Ioo (0 : ℝ) r,
          ENNReal.ofReal (totalGradNormSq (balakrishnanPos β u) x t * t)
      _ ≤ ∫⁻ x in ball x₀ r, ENNReal.ofReal ((Real.Gamma (1 - β))⁻¹ ^ 2 * 3) *
            (ENNReal.ofReal (((1 - β)⁻¹ ^ 2 + 1) * (C_box * (2 : ℝ) ^ (n + 3))) *
                (∫⁻ t in Ioo (0 : ℝ) r, ENNReal.ofReal (t ^ (-(n + 2 * β))) * B x t) +
              ∫⁻ t in Ioo (0 : ℝ) r,
                ENNReal.ofReal ((C_d * A / (1 + β)) ^ 2 * r ^ (-2 - 2 * β) * t)) :=
          setLIntegral_mono' measurableSet_ball fun x _ ↦ hinner_x x
      _ = ENNReal.ofReal ((Real.Gamma (1 - β))⁻¹ ^ 2 * 3) *
            (ENNReal.ofReal (((1 - β)⁻¹ ^ 2 + 1) * (C_box * (2 : ℝ) ^ (n + 3))) *
                (∫⁻ x in ball x₀ r, ∫⁻ t in Ioo (0 : ℝ) r,
                  ENNReal.ofReal (t ^ (-(n + 2 * β))) * B x t) +
              ∫⁻ _ in ball x₀ r, ∫⁻ t in Ioo (0 : ℝ) r,
                ENNReal.ofReal ((C_d * A / (1 + β)) ^ 2 * r ^ (-2 - 2 * β) * t)) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_add_right _ measurable_const,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ ENNReal.ofReal ((Real.Gamma (1 - β))⁻¹ ^ 2 * 3) *
            (ENNReal.ofReal (((1 - β)⁻¹ ^ 2 + 1) * (C_box * (2 : ℝ) ^ (n + 3))) *
                (ENNReal.ofReal (C_ton * r ^ (n - 2 * β)) *
                  scaledHarmonicCarlesonSeminorm (-β) u ^ 2) +
              ENNReal.ofReal ((C_d / (1 + β)) ^ 2 * (ω / 2) * C_HB ^ 2 * r ^ (n - 2 * β)) *
                scaledHarmonicCarlesonSeminorm (-β) u ^ 2) :=
          mul_le_mul_right (add_le_add (mul_le_mul_right hton _) hI3_box) _
      _ = _ := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← add_mul,
            ← ENNReal.ofReal_add (by positivity) (by positivity), ← mul_assoc,
            ← ENNReal.ofReal_mul (by positivity)]
          congr 2; dsimp only [C_sq]; ring
  calc ENNReal.ofReal (r ^ (-(2 * -β + n))) * _
    _ ≤ ENNReal.ofReal (r ^ (-(2 * -β + n))) *
          (ENNReal.ofReal (C_sq * r ^ (n - 2 * β)) * scaledHarmonicCarlesonSeminorm (-β) u ^ 2) :=
        mul_le_mul_right hbox_sum _
    _ = ENNReal.ofReal C_sq * scaledHarmonicCarlesonSeminorm (-β) u ^ 2 := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _)]
        congr 2
        have hrp : r ^ (-(2 * -β + n)) * r ^ (n - 2 * β) = 1 := by
          rw [← Real.rpow_add hr, show -(2 * -β + n) + (n - 2 * β) = 0 by ring, Real.rpow_zero]
        calc r ^ (-(2 * -β + n)) * (C_sq * r ^ (n - 2 * β))
          _ = C_sq * (r ^ (-(2 * -β + n)) * r ^ (n - 2 * β)) := by ring
          _ = C_sq := by rw [hrp, mul_one]

/-- **Forward auxiliary Balakrishnan Carleson bound** (`\label{lem:uhc-balakrishnan}`(ii)):
for every `α ∈ (-1, 1)`, there exists `C > 0` depending only on `(E, α)` such that for every
harmonic function `u` on `E × (0, ∞)`,
`balakrishnanCarlesonSeminorm α u ≤ ENNReal.ofReal C * scaledHarmonicCarlesonSeminorm α u`. -/
theorem balakrishnanCarlesonSeminorm_le_scaledHarmonicCarlesonSeminorm {α : ℝ}
    (hα_gt : -1 < α) (hα_lt : α < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {u : E → ℝ → ℝ}, IsHarmonicOnUpperHalfSpace u →
      balakrishnanCarlesonSeminorm α u ≤
        ENNReal.ofReal C * scaledHarmonicCarlesonSeminorm α u := by
  by_cases hpos : 0 < α
  · exact balakrishnanCarlesonSeminorm_le_of_pos hpos hα_lt
  · by_cases hneg : α < 0
    · have h := balakrishnanCarlesonSeminorm_le_of_neg (E := E) (β := -α) (by linarith)
        (by linarith)
      rwa [neg_neg] at h
    · have h0 : α = 0 := le_antisymm (not_lt.mp hpos) (not_lt.mp hneg)
      subst h0
      exact ⟨1, one_pos, fun {u} _ ↦ by simp [scaledHarmonicCarlesonSeminorm_zero_param]⟩

end ForwardCarleson

end MeasureTheory
