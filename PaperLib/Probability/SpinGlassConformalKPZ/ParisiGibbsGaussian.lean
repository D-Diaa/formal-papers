module

public import PaperLib.Probability.SpinGlassConformalKPZ.LiftedRandomDuality
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Probability.Distributions.Gaussian.Real

import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Parisi Gibbs Tilted Expectations and Gaussian Quadratic Moments

This module develops recursive tilted expectations along a `k`-level Parisi cascade and their
exact decoupling and moment formulas on quadratic Gaussian cascades:

1. **Parisi Gibbs tilted expectation (`parisiGibbsIntegral`)**: recursive tilted expectation along
   `k`-level product measures, convexity upper bound `parisiCascadeSeq_sub_le_parisiGibbsIntegral`,
   measurability `measurable_parisiGibbsIntegral`, dominated integrability
   `parisiGibbsIntegrable_of_le`, and the finite-branch log-sum-exp union bound
   `parisiCascadeSeq_le_sum_log_add_sup`.
2. **Product decoupling and Gaussian quadratic moments**: closed-form tilted law
   `tilted_sq_gaussianReal`, coordinatewise factorization `parisiGibbsIntegral_pi_prod_eq`, exact
   second-moment formula `parisiGibbsIntegral_sq_eq` in terms of `parisiGibbsQuadSum`, and exact
   fourth-moment polynomial `parisiGibbsIntegral_pow_four_eq`.

## Main declarations

All public declarations below live in namespace `ProbabilityTheory`:

* `parisiGibbsIntegral`, `parisiGibbsIntegral_zero`, `parisiGibbsIntegral_succ`,
  `ParisiGibbsIntegrable`, `parisiGibbsIntegrable_zero`, `parisiGibbsIntegrable_succ`,
  `parisiLogMoment_sub_le_tilted`, `parisiCascadeSeq_sub_le_parisiGibbsIntegral`,
  `measurable_parisiGibbsIntegral`, `parisiGibbsIntegrable_of_le`,
  `parisiCascadeSeq_le_sum_log_add_sup`.
* `tilted_sq_gaussianReal`, `parisiGibbsIntegral_pi_prod_eq`, `parisiGibbsQuadSum`,
  `parisiGibbsIntegral_sq_eq`, `parisiGibbsFourCoeffs`, `parisiGibbsIntegral_pow_four_eq`.
-/

public section

noncomputable section

open Filter MeasureTheory Real Set
open scoped BigOperators NNReal RealInnerProductSpace Topology

namespace ProbabilityTheory

/-! ### 1. Parisi Gibbs tilted expectation and convexity bound -/

section ParisiGibbs

private lemma integral_exp_pos_of_integrable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : Integrable (fun ω ↦ Real.exp (f ω)) μ) :
    0 < ∫ ω, Real.exp (f ω) ∂μ := by
  simpa only [mgf, one_mul] using
    mgf_pos (μ := μ) (t := 1) (X := f) (by simpa only [one_mul] using hf)

private lemma tilted_const_add {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : Integrable (fun ω ↦ Real.exp (f ω)) μ)
    (c : ℝ) :
    μ.tilted (fun ω ↦ f ω + c) = μ.tilted f := by
  have : IsProbabilityMeasure (μ.tilted f) := MeasureTheory.isProbabilityMeasure_tilted hf
  rw [show (fun ω ↦ f ω + c) = f + fun _ ↦ c from rfl,
    ← MeasureTheory.tilted_tilted hf (fun _ ↦ c), MeasureTheory.tilted_const]

private lemma tilted_pi_sum_eq {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ a, MeasurableSpace (α a)] (μ : ∀ a, Measure (α a)) [∀ a, IsProbabilityMeasure (μ a)]
    {φ : ∀ a, α a → ℝ} (hφ : ∀ a, Integrable (fun x ↦ Real.exp (φ a x)) (μ a)) :
    (Measure.pi μ).tilted (fun x ↦ ∑ a, φ a (x a)) = Measure.pi fun a ↦ (μ a).tilted (φ a) := by
  have hZpos (a : ι) : 0 < ∫ y, Real.exp (φ a y) ∂(μ a) := integral_exp_pos_of_integrable (hφ a)
  classical
  have hpi_int : Integrable (fun x : ∀ a, α a ↦ Real.exp (∑ a, φ a (x a))) (Measure.pi μ) := by
    rw [show (fun x : ∀ a, α a ↦ Real.exp (∑ a, φ a (x a))) =
        fun x ↦ ∏ a, Real.exp (φ a (x a)) from funext fun _ ↦ Real.exp_sum _ _]
    exact Integrable.fintype_prod_dep (μ := μ) (f := fun a x ↦ Real.exp (φ a x)) hφ
  have hZpi : ∫ y : ∀ a, α a, Real.exp (∑ a, φ a (y a)) ∂(Measure.pi μ) =
      ∏ a, ∫ y, Real.exp (φ a y) ∂(μ a) := by
    rw [show (fun y : ∀ a, α a ↦ Real.exp (∑ a, φ a (y a))) =
        fun y ↦ ∏ a, Real.exp (φ a (y a)) from funext fun _ ↦ Real.exp_sum _ _]
    exact integral_fintype_prod_eq_prod (fun a y ↦ Real.exp (φ a y))
  have (a : ι) : IsProbabilityMeasure ((μ a).tilted (φ a)) :=
    MeasureTheory.isProbabilityMeasure_tilted (hφ a)
  symm
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [MeasureTheory.tilted_apply_eq_ofReal_integral' _ (MeasurableSet.univ_pi hs),
    ← MeasureTheory.integral_indicator (MeasurableSet.univ_pi hs)]
  have hind : (fun x : ∀ a, α a ↦ (Set.univ.pi s).indicator
      (fun x ↦ Real.exp (∑ a, φ a (x a)) /
        ∫ y : ∀ a, α a, Real.exp (∑ a, φ a (y a)) ∂(Measure.pi μ)) x) =
      fun x ↦ ∏ a : ι, (s a).indicator
        (fun z ↦ Real.exp (φ a z) / ∫ y, Real.exp (φ a y) ∂(μ a)) (x a) := by
    ext x
    by_cases hx : x ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hx, hZpi, Real.exp_sum]
      calc (∏ x_1 : ι, Real.exp (φ x_1 (x x_1))) / ∏ a : ι, ∫ y, Real.exp (φ a y) ∂(μ a)
          = ∏ a : ι, (Real.exp (φ a (x a)) / ∫ y, Real.exp (φ a y) ∂(μ a)) := by
            rw [Finset.prod_div_distrib]
        _ = ∏ a : ι, (s a).indicator
              (fun z ↦ Real.exp (φ a z) / ∫ y, Real.exp (φ a y) ∂(μ a)) (x a) :=
            Finset.prod_congr rfl fun a _ ↦
              (Set.indicator_of_mem (hx a (Set.mem_univ a))
                (fun z ↦ Real.exp (φ a z) / ∫ y, Real.exp (φ a y) ∂(μ a))).symm
    · rw [Set.indicator_of_notMem hx]
      simp only [Set.mem_univ_pi, not_forall] at hx
      obtain ⟨a₀, ha₀⟩ := hx
      exact (Finset.prod_eq_zero (Finset.mem_univ a₀)
        (Set.indicator_of_notMem ha₀ _)).symm
  rw [hind, integral_fintype_prod_eq_prod
    (fun a z ↦ (s a).indicator (fun z ↦ Real.exp (φ a z) / ∫ y, Real.exp (φ a y) ∂(μ a)) z)]
  have hnn (a : ι) : 0 ≤ ∫ z, (s a).indicator
      (fun z ↦ Real.exp (φ a z) / ∫ y, Real.exp (φ a y) ∂(μ a)) z ∂(μ a) := by
    refine integral_nonneg fun z ↦ ?_
    by_cases hz : z ∈ s a
    · simp only [Set.indicator_of_mem hz]
      exact div_nonneg (Real.exp_pos _).le (hZpos a).le
    · simp [hz]
  have hofReal : ENNReal.ofReal (∏ a : ι, ∫ z, (s a).indicator
      (fun z ↦ Real.exp (φ a z) / ∫ y, Real.exp (φ a y) ∂(μ a)) z ∂(μ a)) =
      ∏ a : ι, ENNReal.ofReal (∫ z, (s a).indicator
        (fun z ↦ Real.exp (φ a z) / ∫ y, Real.exp (φ a y) ∂(μ a)) z ∂(μ a)) := by
    induction (Finset.univ : Finset ι) using Finset.induction_on with
    | empty => simp
    | insert a S ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha, ENNReal.ofReal_mul (hnn a), ih]
  rw [hofReal]
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  rw [MeasureTheory.integral_indicator (hs a),
    ← MeasureTheory.tilted_apply_eq_ofReal_integral' _ (hs a)]

/-- Recursive `k`-level Parisi Gibbs tilted expectation of `H` with respect to potential `G`
under product probability measures `μ` and exponents `m`. -/
@[expose] def parisiGibbsIntegral :
    ∀ {k : ℕ} {Ω : Fin k → Type*} [∀ i, MeasurableSpace (Ω i)],
      (∀ i, Measure (Ω i)) → (Fin k → ℝ) → ((∀ i, Ω i) → ℝ) → ((∀ i, Ω i) → ℝ) → ℝ
  | 0, _, _, _, _, _, H => H fun i ↦ Fin.elim0 i
  | _ + 1, _, _, μ, m, G, H =>
      ∫ u₀, parisiGibbsIntegral (fun i ↦ μ i.succ) (fun i ↦ m i.succ)
          (fun v ↦ G (Fin.cons u₀ v)) (fun v ↦ H (Fin.cons u₀ v))
        ∂((μ 0).tilted (fun u₀ ↦ m 0 * parisiCascadeSeq (fun i ↦ μ i.succ) (fun i ↦ m i.succ)
          (fun v ↦ G (Fin.cons u₀ v))))

@[simp]
lemma parisiGibbsIntegral_zero {Ω : Fin 0 → Type*} [∀ i, MeasurableSpace (Ω i)]
    (μ : ∀ i, Measure (Ω i)) (m : Fin 0 → ℝ) (G H : (∀ i, Ω i) → ℝ) :
    parisiGibbsIntegral μ m G H = H (fun i ↦ Fin.elim0 i) := rfl

@[simp]
lemma parisiGibbsIntegral_succ {k : ℕ} {Ω : Fin (k + 1) → Type*} [∀ i, MeasurableSpace (Ω i)]
    (μ : ∀ i, Measure (Ω i)) (m : Fin (k + 1) → ℝ) (G H : (∀ i, Ω i) → ℝ) :
    parisiGibbsIntegral μ m G H =
      ∫ u₀, parisiGibbsIntegral (fun i ↦ μ i.succ) (fun i ↦ m i.succ)
          (fun v ↦ G (Fin.cons u₀ v)) (fun v ↦ H (Fin.cons u₀ v))
        ∂((μ 0).tilted (fun u₀ ↦ m 0 * parisiCascadeSeq (fun i ↦ μ i.succ) (fun i ↦ m i.succ)
          (fun v ↦ G (Fin.cons u₀ v)))) := rfl

/-- Recursive integrability predicate ensuring each tilted integration step in
`parisiGibbsIntegral μ m G H` is well-posed. -/
@[expose] def ParisiGibbsIntegrable :
    ∀ {k : ℕ} {Ω : Fin k → Type*} [∀ i, MeasurableSpace (Ω i)],
      (∀ i, Measure (Ω i)) → (Fin k → ℝ) → ((∀ i, Ω i) → ℝ) → ((∀ i, Ω i) → ℝ) → Prop
  | 0, _, _, _, _, _, _ => True
  | _ + 1, _, _, μ, m, G, H =>
      (∀ u₀, ParisiGibbsIntegrable (fun i ↦ μ i.succ) (fun i ↦ m i.succ)
        (fun v ↦ G (Fin.cons u₀ v)) (fun v ↦ H (Fin.cons u₀ v))) ∧
      Integrable (fun u₀ ↦ parisiGibbsIntegral (fun i ↦ μ i.succ) (fun i ↦ m i.succ)
          (fun v ↦ G (Fin.cons u₀ v)) (fun v ↦ H (Fin.cons u₀ v)))
        ((μ 0).tilted (fun u₀ ↦ m 0 * parisiCascadeSeq (fun i ↦ μ i.succ) (fun i ↦ m i.succ)
          (fun v ↦ G (Fin.cons u₀ v))))

@[simp]
lemma parisiGibbsIntegrable_zero {Ω : Fin 0 → Type*} [∀ i, MeasurableSpace (Ω i)]
    (μ : ∀ i, Measure (Ω i)) (m : Fin 0 → ℝ) (G H : (∀ i, Ω i) → ℝ) :
    ParisiGibbsIntegrable μ m G H ↔ True := Iff.rfl

@[simp]
lemma parisiGibbsIntegrable_succ {k : ℕ} {Ω : Fin (k + 1) → Type*} [∀ i, MeasurableSpace (Ω i)]
    (μ : ∀ i, Measure (Ω i)) (m : Fin (k + 1) → ℝ) (G H : (∀ i, Ω i) → ℝ) :
    ParisiGibbsIntegrable μ m G H ↔
      (∀ u₀, ParisiGibbsIntegrable (fun i ↦ μ i.succ) (fun i ↦ m i.succ)
        (fun v ↦ G (Fin.cons u₀ v)) (fun v ↦ H (Fin.cons u₀ v))) ∧
      Integrable (fun u₀ ↦ parisiGibbsIntegral (fun i ↦ μ i.succ) (fun i ↦ m i.succ)
          (fun v ↦ G (Fin.cons u₀ v)) (fun v ↦ H (Fin.cons u₀ v)))
        ((μ 0).tilted (fun u₀ ↦ m 0 * parisiCascadeSeq (fun i ↦ μ i.succ) (fun i ↦ m i.succ)
          (fun v ↦ G (Fin.cons u₀ v)))) := Iff.rfl

/-- One-level convexity bound for `parisiLogMoment`:
`parisiLogMoment μ m G - parisiLogMoment μ m F ≤ ∫ ω, (G ω - F ω) ∂(μ.tilted (m * G))`. -/
theorem parisiLogMoment_sub_le_tilted {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m : ℝ} (hm : 0 < m) {F G : Ω → ℝ}
    (hF : Integrable (fun ω ↦ Real.exp (m * F ω)) μ)
    (hG : Integrable (fun ω ↦ Real.exp (m * G ω)) μ)
    (hGF : Integrable (fun ω ↦ G ω - F ω) (μ.tilted (fun ω ↦ m * G ω))) :
    parisiLogMoment μ m G - parisiLogMoment μ m F ≤
      ∫ ω, (G ω - F ω) ∂(μ.tilted (fun ω ↦ m * G ω)) := by
  let ν : Measure Ω := μ.tilted (fun ω ↦ m * G ω)
  have hν : IsProbabilityMeasure ν := MeasureTheory.isProbabilityMeasure_tilted hG
  have hX_int : Integrable (fun ω ↦ F ω - G ω) ν := by
    rw [show (fun ω ↦ F ω - G ω) = fun ω ↦ -(G ω - F ω) from funext fun _ ↦ (neg_sub _ _).symm]
    exact hGF.neg
  have hexp_ν : Integrable (fun ω ↦ Real.exp (m * (F ω - G ω))) ν := by
    rw [MeasureTheory.integrable_tilted_iff hG]
    simpa only [smul_eq_mul, ← Real.exp_add, show ∀ ω, m * G ω + m * (F ω - G ω) = m * F ω
      from fun ω ↦ by ring] using hF
  have hjensen := integral_le_parisiLogMoment (μ := ν) hm hX_int hexp_ν
  have hexp_eq : ∫ ω, Real.exp (m * (F ω - G ω)) ∂ν =
      (∫ ω, Real.exp (m * F ω) ∂μ) / (∫ ω, Real.exp (m * G ω) ∂μ) := by
    rw [MeasureTheory.integral_exp_tilted]
    congr 1; congr 1; ext ω; simp only [Pi.add_apply]; ring_nf
  have hFpos : 0 < ∫ ω, Real.exp (m * F ω) ∂μ := integral_exp_pos_of_integrable hF
  have hGpos : 0 < ∫ ω, Real.exp (m * G ω) ∂μ := integral_exp_pos_of_integrable hG
  have hlog : parisiLogMoment ν m (fun ω ↦ F ω - G ω) =
      parisiLogMoment μ m F - parisiLogMoment μ m G := by
    rw [parisiLogMoment_def, parisiLogMoment_def, parisiLogMoment_def, hexp_eq,
      Real.log_div hFpos.ne' hGpos.ne']
    ring
  rw [hlog] at hjensen
  have hneg : -(∫ ω, (F ω - G ω) ∂ν) = ∫ ω, (G ω - F ω) ∂ν := by
    rw [← integral_neg]; congr 1; ext ω; ring
  linarith

/-- Multi-level convexity upper bound: for `∀ i, 0 < m i` and pointwise `F ≤ G`,
`parisiCascadeSeq μ m G - parisiCascadeSeq μ m F ≤ parisiGibbsIntegral μ m G (G - F)`. -/
theorem parisiCascadeSeq_sub_le_parisiGibbsIntegral :
    ∀ {k : ℕ} {Ω : Fin k → Type*} [∀ i, MeasurableSpace (Ω i)]
      (μ : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (μ i)]
      (m : Fin k → ℝ) (_ : ∀ i, 0 < m i) {F G : (∀ i, Ω i) → ℝ}
      (_ : ∀ v, F v ≤ G v) (_ : ParisiCascadeIntegrable μ m F) (_ : ParisiCascadeIntegrable μ m G)
      (_ : ParisiGibbsIntegrable μ m G (fun v ↦ G v - F v)),
      parisiCascadeSeq μ m G - parisiCascadeSeq μ m F ≤
        parisiGibbsIntegral μ m G (fun v ↦ G v - F v)
  | 0, _, _, _, _, _, _, _, _, _, _, _, _ => by simp
  | k + 1, _, _, μ, _, m, hm, F, G, hFG, hF, hG, hGibbs => by
      let μ' := fun i : Fin k ↦ μ i.succ
      let m' := fun i : Fin k ↦ m i.succ
      let Fsub := fun u₀ ↦ parisiCascadeSeq μ' m' (fun v ↦ F (Fin.cons u₀ v))
      let Gsub := fun u₀ ↦ parisiCascadeSeq μ' m' (fun v ↦ G (Fin.cons u₀ v))
      let Hsub := fun u₀ ↦ parisiGibbsIntegral μ' m' (fun v ↦ G (Fin.cons u₀ v))
        (fun v ↦ G (Fin.cons u₀ v) - F (Fin.cons u₀ v))
      let ν₀ := (μ 0).tilted (fun u₀ ↦ m 0 * Gsub u₀)
      have hν₀ : IsProbabilityMeasure ν₀ := MeasureTheory.isProbabilityMeasure_tilted hG.2
      have hsub_nn (u₀) : 0 ≤ Gsub u₀ - Fsub u₀ :=
        sub_nonneg.mpr (parisiCascadeSeq_mono μ' m' (fun i ↦ hm i.succ)
          (fun v ↦ hFG (Fin.cons u₀ v)) (hF.1 u₀) (hG.1 u₀))
      have hsub_le (u₀) : Gsub u₀ - Fsub u₀ ≤ Hsub u₀ :=
        parisiCascadeSeq_sub_le_parisiGibbsIntegral μ' m' (fun i ↦ hm i.succ)
          (fun v ↦ hFG (Fin.cons u₀ v)) (hF.1 u₀) (hG.1 u₀) (hGibbs.1 u₀)
      have hFsub_ae : AEMeasurable Fsub (μ 0) :=
        Real.aemeasurable_of_aemeasurable_exp_mul (hm 0).ne' hF.2.1.aemeasurable
      have hGsub_ae : AEMeasurable Gsub (μ 0) :=
        Real.aemeasurable_of_aemeasurable_exp_mul (hm 0).ne' hG.2.1.aemeasurable
      have hdiff_ae : AEStronglyMeasurable (fun u₀ ↦ Gsub u₀ - Fsub u₀) ν₀ :=
        ((hGsub_ae.sub hFsub_ae).mono_ac
          (MeasureTheory.tilted_absolutelyContinuous (μ 0) _)).aestronglyMeasurable
      have hdiff_int : Integrable (fun u₀ ↦ Gsub u₀ - Fsub u₀) ν₀ :=
        hGibbs.2.mono' hdiff_ae (ae_of_all _ fun u₀ ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (hsub_nn u₀)]; exact hsub_le u₀)
      rw [parisiCascadeSeq_succ, parisiCascadeSeq_succ, parisiGibbsIntegral_succ]
      exact (parisiLogMoment_sub_le_tilted (hm 0) hF.2 hG.2 hdiff_int).trans
        (integral_mono hdiff_int hGibbs.2 hsub_le)


private lemma measurable_fin_cons {k : ℕ} {Ω : Fin (k + 1) → Type*} [∀ i, MeasurableSpace (Ω i)] :
    Measurable (fun p : Ω 0 × (∀ i : Fin k, Ω i.succ) ↦ Fin.cons (α := Ω) p.1 p.2) :=
  measurable_pi_iff.mpr fun i ↦
    Fin.cases measurable_fst (fun j ↦ (measurable_pi_apply j).comp measurable_snd) i

/-- Joint measurability of `a ↦ parisiGibbsIntegral μ m (G (a, ·)) (H (a, ·))`. -/
lemma measurable_parisiGibbsIntegral.{u} :
    ∀ {k : ℕ} {α : Type u} [MeasurableSpace α] {Ω : Fin k → Type u}
      [∀ i, MeasurableSpace (Ω i)] (μ : ∀ i, Measure (Ω i))
      [∀ i, IsProbabilityMeasure (μ i)] (m : Fin k → ℝ)
      {G H : α × (∀ i, Ω i) → ℝ}, Measurable G → Measurable H →
      Measurable (fun a : α ↦ parisiGibbsIntegral μ m (fun v ↦ G (a, v)) (fun v ↦ H (a, v)))
  | 0, _, _, _, _, _, _, _, _, _, _, hH => by
      simp only [parisiGibbsIntegral_zero]
      exact hH.comp (measurable_id.prodMk measurable_const)
  | k + 1, α, _, Ω, _, μ, _, m, G, H, hG, hH => by
      let G' : (α × Ω 0) × (∀ i : Fin k, Ω i.succ) → ℝ :=
        fun q ↦ G (q.1.1, Fin.cons (α := Ω) q.1.2 q.2)
      let H' : (α × Ω 0) × (∀ i : Fin k, Ω i.succ) → ℝ :=
        fun q ↦ H (q.1.1, Fin.cons (α := Ω) q.1.2 q.2)
      have harg_m : Measurable (fun q : (α × Ω 0) × (∀ i : Fin k, Ω i.succ) ↦
          (q.1.1, Fin.cons (α := Ω) q.1.2 q.2)) :=
        (measurable_fst.comp measurable_fst).prodMk
          (measurable_fin_cons.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
      have hG' : Measurable G' := hG.comp harg_m
      have hH' : Measurable H' := hH.comp harg_m
      have ih : Measurable (fun q : α × Ω 0 ↦
          parisiGibbsIntegral (fun i ↦ μ i.succ) (fun i ↦ m i.succ)
            (fun v ↦ G' (q, v)) (fun v ↦ H' (q, v))) :=
        measurable_parisiGibbsIntegral (fun i ↦ μ i.succ) (fun i ↦ m i.succ) hG' hH'
      have hGsub : Measurable (fun q : α × Ω 0 ↦
          parisiCascadeSeq (fun i ↦ μ i.succ) (fun i ↦ m i.succ)
            (fun v ↦ G' (q, v))) :=
        measurable_parisiCascadeSeq (fun i ↦ μ i.succ) (fun i ↦ m i.succ) hG'
      have hexp : StronglyMeasurable (fun q : α × Ω 0 ↦ Real.exp (m 0 *
          parisiCascadeSeq (fun i ↦ μ i.succ) (fun i ↦ m i.succ)
            (fun v ↦ G (q.1, Fin.cons (α := Ω) q.2 v)))) :=
        (Real.continuous_exp.measurable.comp (measurable_const.mul hGsub)).stronglyMeasurable
      have hZ : Measurable (fun a : α ↦ ∫ u₀, Real.exp (m 0 *
          parisiCascadeSeq (fun i ↦ μ i.succ) (fun i ↦ m i.succ)
            (fun v ↦ G (a, Fin.cons (α := Ω) u₀ v))) ∂(μ 0)) :=
        hexp.integral_prod_right.measurable
      have hprod : StronglyMeasurable (fun q : α × Ω 0 ↦
          (Real.exp (m 0 * parisiCascadeSeq (fun i ↦ μ i.succ) (fun i ↦ m i.succ)
            (fun v ↦ G (q.1, Fin.cons (α := Ω) q.2 v))) /
            ∫ u₀, Real.exp (m 0 * parisiCascadeSeq (fun i ↦ μ i.succ) (fun i ↦ m i.succ)
              (fun v ↦ G (q.1, Fin.cons (α := Ω) u₀ v))) ∂(μ 0)) *
          parisiGibbsIntegral (fun i ↦ μ i.succ) (fun i ↦ m i.succ)
            (fun v ↦ G (q.1, Fin.cons (α := Ω) q.2 v))
            (fun v ↦ H (q.1, Fin.cons (α := Ω) q.2 v))) :=
        ((hexp.measurable.div (hZ.comp measurable_fst)).mul ih).stronglyMeasurable
      simpa only [parisiGibbsIntegral_succ, MeasureTheory.integral_tilted, smul_eq_mul] using
        hprod.integral_prod_right.measurable

private lemma parisiGibbsIntegrable_of_le_aux :
    ∀ {k : ℕ} {Ω : Fin k → Type*} [∀ i, MeasurableSpace (Ω i)]
      (μ : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (μ i)]
      (m : Fin k → ℝ) {G H B : (∀ i, Ω i) → ℝ},
      Measurable G → Measurable H → (∀ v, |H v| ≤ B v) → ParisiGibbsIntegrable μ m G B →
      ParisiGibbsIntegrable μ m G H ∧
        |parisiGibbsIntegral μ m G H| ≤ parisiGibbsIntegral μ m G B
  | 0, _, _, _, _, _, _, _, _, _, _, hHB, _ => ⟨trivial, hHB _⟩
  | _ + 1, _, _, μ, _, m, G, H, B, hGm, hHm, hHB, hB => by
      have hslice (u₀) := parisiGibbsIntegrable_of_le_aux (fun i ↦ μ i.succ)
        (fun i ↦ m i.succ)
        (hGm.comp (measurable_fin_cons.comp (measurable_const.prodMk measurable_id)))
        (hHm.comp (measurable_fin_cons.comp (measurable_const.prodMk measurable_id)))
        (fun v ↦ hHB (Fin.cons u₀ v)) (hB.1 u₀)
      have hmeas : Measurable (fun u₀ ↦ parisiGibbsIntegral (fun i ↦ μ i.succ) (fun i ↦ m i.succ)
          (fun v ↦ G (Fin.cons u₀ v)) (fun v ↦ H (Fin.cons u₀ v))) :=
        measurable_parisiGibbsIntegral (fun i ↦ μ i.succ) (fun i ↦ m i.succ)
          (hGm.comp measurable_fin_cons) (hHm.comp measurable_fin_cons)
      have hint : Integrable (fun u₀ ↦ parisiGibbsIntegral (fun i ↦ μ i.succ) (fun i ↦ m i.succ)
          (fun v ↦ G (Fin.cons u₀ v)) (fun v ↦ H (Fin.cons u₀ v)))
          ((μ 0).tilted (fun u₀ ↦ m 0 * parisiCascadeSeq (fun i ↦ μ i.succ) (fun i ↦ m i.succ)
            (fun v ↦ G (Fin.cons u₀ v)))) :=
        hB.2.mono' hmeas.aestronglyMeasurable
          (ae_of_all _ fun u₀ ↦ by rw [Real.norm_eq_abs]; exact (hslice u₀).2)
      refine ⟨⟨fun u₀ ↦ (hslice u₀).1, hint⟩, ?_⟩
      rw [parisiGibbsIntegral_succ, parisiGibbsIntegral_succ]
      calc |∫ u₀, parisiGibbsIntegral (fun i ↦ μ i.succ) (fun i ↦ m i.succ)
              (fun v ↦ G (Fin.cons u₀ v)) (fun v ↦ H (Fin.cons u₀ v))
            ∂((μ 0).tilted _)|
          ≤ ∫ u₀, |parisiGibbsIntegral (fun i ↦ μ i.succ) (fun i ↦ m i.succ)
              (fun v ↦ G (Fin.cons u₀ v)) (fun v ↦ H (Fin.cons u₀ v))|
            ∂((μ 0).tilted _) := by
              simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun u₀ ↦
                parisiGibbsIntegral (fun i ↦ μ i.succ) (fun i ↦ m i.succ)
                  (fun v ↦ G (Fin.cons u₀ v)) (fun v ↦ H (Fin.cons u₀ v)))
        _ ≤ ∫ u₀, parisiGibbsIntegral (fun i ↦ μ i.succ) (fun i ↦ m i.succ)
              (fun v ↦ G (Fin.cons u₀ v)) (fun v ↦ B (Fin.cons u₀ v))
            ∂((μ 0).tilted _) := integral_mono hint.abs hB.2 fun u₀ ↦ (hslice u₀).2

/-- Dominated integrability for `parisiGibbsIntegral`: if `G, H` are measurable, `|H| ≤ B`, and
`B` is `ParisiGibbsIntegrable`, then so is `H`. -/
lemma parisiGibbsIntegrable_of_le {k : ℕ} {Ω : Fin k → Type*} [∀ i, MeasurableSpace (Ω i)]
    (μ : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (μ i)]
    (m : Fin k → ℝ) {G H B : (∀ i, Ω i) → ℝ}
    (hGm : Measurable G) (hHm : Measurable H) (hHB : ∀ v, |H v| ≤ B v)
    (hB : ParisiGibbsIntegrable μ m G B) :
    ParisiGibbsIntegrable μ m G H :=
  (parisiGibbsIntegrable_of_le_aux μ m hGm hHm hHB hB).1

/-- Multi-branch log-sum-exp supremum bound for `parisiCascadeSeq`: if `H` is everywhere
dominated by `sup' S G`, then `parisiCascadeSeq μ m H` is bounded above by the finite branch
supremum plus `(∑ i, (m i)⁻¹) * log S.card`. -/
theorem parisiCascadeSeq_le_sum_log_add_sup :
    ∀ {k : ℕ} {Ω : Fin k → Type*} [∀ i, MeasurableSpace (Ω i)]
      (μ : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (μ i)]
      (m : Fin k → ℝ) (_ : ∀ i, 0 < m i)
      {ι : Type*} (S : Finset ι) (hS : S.Nonempty)
      {H : (∀ i, Ω i) → ℝ} {G : ι → (∀ i, Ω i) → ℝ}
      (_ : ∀ v, H v ≤ S.sup' hS (fun j ↦ G j v))
      (_ : ParisiCascadeIntegrable μ m H)
      (_ : ∀ j ∈ S, ParisiCascadeIntegrable μ m (G j)),
      parisiCascadeSeq μ m H ≤
        (∑ i : Fin k, (m i)⁻¹) * Real.log (S.card : ℝ) +
          S.sup' hS (fun j ↦ parisiCascadeSeq μ m (G j))
  | 0, _, _, _, _, _, _, _, _, hS, H, G, hdom, _, _ => by
      simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_mul, zero_add, parisiCascadeSeq_zero]
      exact hdom (fun i ↦ Fin.elim0 i)
  | k + 1, _, _, μ, _, m, hm, ι, S, hS, H, G, hdom, hH, hG => by
      let μ' := fun i : Fin k ↦ μ i.succ
      let m' := fun i : Fin k ↦ m i.succ
      let C : ℝ := (∑ i : Fin k, (m' i)⁻¹) * Real.log (S.card : ℝ)
      let Hsub := fun u₀ ↦ parisiCascadeSeq μ' m' (fun v ↦ H (Fin.cons u₀ v))
      let Gsub := fun j u₀ ↦ parisiCascadeSeq μ' m' (fun v ↦ G j (Fin.cons u₀ v))
      have ih (u₀) : Hsub u₀ ≤ C + S.sup' hS (fun j ↦ Gsub j u₀) :=
        parisiCascadeSeq_le_sum_log_add_sup μ' m' (fun i ↦ hm i.succ) S hS
          (fun v ↦ hdom (Fin.cons u₀ v)) (hH.1 u₀) (fun j hj ↦ (hG j hj).1 u₀)
      let M : ℝ := S.sup' hS (fun j ↦ parisiCascadeSeq μ m (G j))
      have hexp_pt (u₀) :
          Real.exp (m 0 * Hsub u₀) ≤ Real.exp (m 0 * C) * ∑ j ∈ S, Real.exp (m 0 * Gsub j u₀) := by
        obtain ⟨j₀, hj₀, hsup⟩ := Finset.exists_mem_eq_sup' hS (fun j ↦ Gsub j u₀)
        calc Real.exp (m 0 * Hsub u₀)
            ≤ Real.exp (m 0 * (C + Gsub j₀ u₀)) := by
              refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ (hm 0).le)
              have := ih u₀; rwa [hsup] at this
          _ = Real.exp (m 0 * C) * Real.exp (m 0 * Gsub j₀ u₀) := by
              rw [mul_add, Real.exp_add]
          _ ≤ Real.exp (m 0 * C) * ∑ j ∈ S, Real.exp (m 0 * Gsub j u₀) := by
              refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
              exact Finset.single_le_sum (fun j _ ↦ (Real.exp_pos (m 0 * Gsub j u₀)).le) hj₀
      have hint_sum : Integrable (fun u₀ ↦ Real.exp (m 0 * C) *
          ∑ j ∈ S, Real.exp (m 0 * Gsub j u₀)) (μ 0) :=
        (integrable_finsetSum S fun j hj ↦ (hG j hj).2).const_mul _
      have hint_H : Integrable (fun u₀ ↦ Real.exp (m 0 * Hsub u₀)) (μ 0) := hH.2
      have hmono := integral_mono hint_H hint_sum hexp_pt
      have hterm_le (j : ι) (hj : j ∈ S) :
          ∫ u₀, Real.exp (m 0 * Gsub j u₀) ∂(μ 0) ≤ Real.exp (m 0 * M) := by
        have hj_le : parisiCascadeSeq μ m (G j) ≤ M :=
          Finset.le_sup' (fun j ↦ parisiCascadeSeq μ m (G j)) hj
        have heq_j : ∫ u₀, Real.exp (m 0 * Gsub j u₀) ∂(μ 0) =
            Real.exp (m 0 * parisiCascadeSeq μ m (G j)) := by
          rw [parisiCascadeSeq_succ, parisiLogMoment_def, ← mul_assoc,
            mul_inv_cancel₀ (hm 0).ne', one_mul,
            Real.exp_log (integral_exp_pos_of_integrable (hG j hj).2)]
        rw [heq_j]
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hj_le (hm 0).le)
      have hsum_bd : Real.exp (m 0 * C) * ∑ j ∈ S, ∫ u₀, Real.exp (m 0 * Gsub j u₀) ∂(μ 0) ≤
          Real.exp (m 0 * C) * ((S.card : ℝ) * Real.exp (m 0 * M)) := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        calc ∑ j ∈ S, ∫ u₀, Real.exp (m 0 * Gsub j u₀) ∂(μ 0)
            ≤ ∑ _j ∈ S, Real.exp (m 0 * M) := Finset.sum_le_sum fun j hj ↦ hterm_le j hj
          _ = (S.card : ℝ) * Real.exp (m 0 * M) := by rw [Finset.sum_const, nsmul_eq_mul]
      have hRHS_eq : ∫ u₀, Real.exp (m 0 * C) * ∑ j ∈ S, Real.exp (m 0 * Gsub j u₀) ∂(μ 0) =
          Real.exp (m 0 * C) * ∑ j ∈ S, ∫ u₀, Real.exp (m 0 * Gsub j u₀) ∂(μ 0) := by
        rw [integral_const_mul, integral_finsetSum _ fun j hj ↦ (hG j hj).2]
      rw [hRHS_eq] at hmono
      have htot := hmono.trans hsum_bd
      have hHpos : 0 < ∫ u₀, Real.exp (m 0 * Hsub u₀) ∂(μ 0) :=
        integral_exp_pos_of_integrable hint_H
      have hScard_pos : (0 : ℝ) < S.card := Nat.cast_pos.mpr hS.card_pos
      have hlog := Real.log_le_log hHpos htot
      rw [Real.log_mul (Real.exp_pos _).ne' (mul_pos hScard_pos (Real.exp_pos _)).ne',
        Real.log_mul hScard_pos.ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_exp] at hlog
      have hdiv := div_le_div_of_nonneg_right hlog (hm 0).le
      rw [parisiCascadeSeq_succ, parisiLogMoment_def]
      calc (m 0)⁻¹ * Real.log (∫ u₀, Real.exp (m 0 * Hsub u₀) ∂(μ 0))
          = Real.log (∫ u₀, Real.exp (m 0 * Hsub u₀) ∂(μ 0)) / m 0 := inv_mul_eq_div _ _
        _ ≤ (m 0 * C + (Real.log (S.card : ℝ) + m 0 * M)) / m 0 := hdiv
        _ = ((m 0)⁻¹ + ∑ i : Fin k, (m' i)⁻¹) * Real.log (S.card : ℝ) + M := by
            dsimp only [C]; field_simp [(hm 0).ne']; ring
        _ = (∑ i : Fin (k + 1), (m i)⁻¹) * Real.log (S.card : ℝ) + M := by
            rw [Fin.sum_univ_succ]

end ParisiGibbs

/-! ### 2. Exact Gaussian tilted law and Gibbs product decoupling -/

section GaussianGibbs

lemma parisiGibbsIntegral_add_const_G :
    ∀ {k : ℕ} {Ω : Fin k → Type*} [∀ i, MeasurableSpace (Ω i)]
      (μ : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (μ i)]
      (m : Fin k → ℝ) (_hm : ∀ i, m i ≠ 0) {G : (∀ i, Ω i) → ℝ}
      (_ : ParisiCascadeIntegrable μ m G) (c : ℝ) (H : (∀ i, Ω i) → ℝ),
      parisiGibbsIntegral μ m (fun x ↦ G x + c) H = parisiGibbsIntegral μ m G H
  | 0, _, _, _, _, _, _, _, _, _, _ => rfl
  | _ + 1, _, _, μ, _, m, hm, G, hG, c, H => by
      have ih (u₀) := parisiGibbsIntegral_add_const_G (fun i ↦ μ i.succ) (fun i ↦ m i.succ)
        (fun i ↦ hm i.succ) (hG.1 u₀) c (fun v ↦ H (Fin.cons u₀ v))
      have hcseq (u₀) : parisiCascadeSeq (fun i ↦ μ i.succ) (fun i ↦ m i.succ)
          (fun v ↦ G (Fin.cons u₀ v) + c) =
          parisiCascadeSeq (fun i ↦ μ i.succ) (fun i ↦ m i.succ)
            (fun v ↦ G (Fin.cons u₀ v)) + c :=
        parisiCascadeSeq_add_const (fun i ↦ μ i.succ) (fun i ↦ m i.succ)
          (fun i ↦ hm i.succ) (hG.1 u₀) c
      rw [parisiGibbsIntegral_succ, parisiGibbsIntegral_succ]
      simp_rw [ih, hcseq, mul_add, tilted_const_add (μ 0) hG.2 (m 0 * c)]

lemma parisiGibbsIntegrable_add_const_G :
    ∀ {k : ℕ} {Ω : Fin k → Type*} [∀ i, MeasurableSpace (Ω i)]
      (μ : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (μ i)]
      (m : Fin k → ℝ) (_hm : ∀ i, m i ≠ 0) {G : (∀ i, Ω i) → ℝ}
      (_ : ParisiCascadeIntegrable μ m G) (c : ℝ) {H : (∀ i, Ω i) → ℝ}
      (_ : ParisiGibbsIntegrable μ m G H),
      ParisiGibbsIntegrable μ m (fun x ↦ G x + c) H
  | 0, _, _, _, _, _, _, _, _, _, _, _ => trivial
  | _ + 1, _, _, μ, _, m, hm, G, hG, c, H, hH => by
      have h1 (u₀) := parisiGibbsIntegrable_add_const_G (fun i ↦ μ i.succ) (fun i ↦ m i.succ)
        (fun i ↦ hm i.succ) (hG.1 u₀) c (hH.1 u₀)
      have heq (u₀) := parisiGibbsIntegral_add_const_G (fun i ↦ μ i.succ) (fun i ↦ m i.succ)
        (fun i ↦ hm i.succ) (hG.1 u₀) c (fun v ↦ H (Fin.cons u₀ v))
      have hcseq (u₀) : parisiCascadeSeq (fun i ↦ μ i.succ) (fun i ↦ m i.succ)
          (fun v ↦ G (Fin.cons u₀ v) + c) =
          parisiCascadeSeq (fun i ↦ μ i.succ) (fun i ↦ m i.succ)
            (fun v ↦ G (Fin.cons u₀ v)) + c :=
        parisiCascadeSeq_add_const (fun i ↦ μ i.succ) (fun i ↦ m i.succ)
          (fun i ↦ hm i.succ) (hG.1 u₀) c
      refine ⟨h1, ?_⟩
      simp_rw [heq, hcseq, mul_add, tilted_const_add (μ 0) hG.2 (m 0 * c)]
      exact hH.2

lemma parisiGibbsIntegral_const_H :
    ∀ {k : ℕ} {Ω : Fin k → Type*} [∀ i, MeasurableSpace (Ω i)]
      (μ : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (μ i)]
      (m : Fin k → ℝ) {G : (∀ i, Ω i) → ℝ} (_ : ParisiCascadeIntegrable μ m G) (c : ℝ),
      ParisiGibbsIntegrable μ m G (fun _ ↦ c) ∧ parisiGibbsIntegral μ m G (fun _ ↦ c) = c
  | 0, _, _, _, _, _, _, _, c => ⟨trivial, rfl⟩
  | _ + 1, _, _, μ, _, m, G, hG, c => by
      have ih (u₀) := parisiGibbsIntegral_const_H (fun i ↦ μ i.succ) (fun i ↦ m i.succ)
        (hG.1 u₀) c
      have hprob : IsProbabilityMeasure ((μ 0).tilted (fun u₀ ↦ m 0 * parisiCascadeSeq
          (fun i ↦ μ i.succ) (fun i ↦ m i.succ) (fun v ↦ G (Fin.cons u₀ v)))) :=
        MeasureTheory.isProbabilityMeasure_tilted hG.2
      refine ⟨⟨fun u₀ ↦ (ih u₀).1, ?_⟩, ?_⟩
      · simp_rw [fun u₀ ↦ (ih u₀).2]; exact integrable_const _
      · rw [parisiGibbsIntegral_succ]
        simp_rw [fun u₀ ↦ (ih u₀).2]
        rw [integral_const, probReal_univ, one_smul]

lemma parisiGibbsIntegral_add_H :
    ∀ {k : ℕ} {Ω : Fin k → Type*} [∀ i, MeasurableSpace (Ω i)]
      (μ : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (μ i)]
      (m : Fin k → ℝ) {G H₁ H₂ : (∀ i, Ω i) → ℝ}
      (_ : ParisiGibbsIntegrable μ m G H₁) (_ : ParisiGibbsIntegrable μ m G H₂),
      ParisiGibbsIntegrable μ m G (fun x ↦ H₁ x + H₂ x) ∧
        parisiGibbsIntegral μ m G (fun x ↦ H₁ x + H₂ x) =
          parisiGibbsIntegral μ m G H₁ + parisiGibbsIntegral μ m G H₂
  | 0, _, _, _, _, _, _, _, _, _, _ => ⟨trivial, rfl⟩
  | _ + 1, _, _, μ, _, m, G, H₁, H₂, h1, h2 => by
      have ih (u₀) := parisiGibbsIntegral_add_H (fun i ↦ μ i.succ) (fun i ↦ m i.succ)
        (h1.1 u₀) (h2.1 u₀)
      refine ⟨⟨fun u₀ ↦ (ih u₀).1, ?_⟩, ?_⟩
      · simp_rw [fun u₀ ↦ (ih u₀).2]; exact h1.2.add h2.2
      · rw [parisiGibbsIntegral_succ, parisiGibbsIntegral_succ, parisiGibbsIntegral_succ]
        simp_rw [fun u₀ ↦ (ih u₀).2]
        exact integral_add h1.2 h2.2

lemma parisiGibbsIntegral_const_mul_H :
    ∀ {k : ℕ} {Ω : Fin k → Type*} [∀ i, MeasurableSpace (Ω i)]
      (μ : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (μ i)]
      (m : Fin k → ℝ) {G H : (∀ i, Ω i) → ℝ} (c : ℝ)
      (_ : ParisiGibbsIntegrable μ m G H),
      ParisiGibbsIntegrable μ m G (fun x ↦ c * H x) ∧
        parisiGibbsIntegral μ m G (fun x ↦ c * H x) = c * parisiGibbsIntegral μ m G H
  | 0, _, _, _, _, _, _, _, _, _ => ⟨trivial, rfl⟩
  | _ + 1, _, _, μ, _, m, G, H, c, hH => by
      have ih (u₀) := parisiGibbsIntegral_const_mul_H (fun i ↦ μ i.succ) (fun i ↦ m i.succ)
        c (hH.1 u₀)
      refine ⟨⟨fun u₀ ↦ (ih u₀).1, ?_⟩, ?_⟩
      · simp_rw [fun u₀ ↦ (ih u₀).2]; exact hH.2.const_mul c
      · rw [parisiGibbsIntegral_succ, parisiGibbsIntegral_succ]
        simp_rw [fun u₀ ↦ (ih u₀).2]
        exact integral_const_mul c _

lemma parisiGibbsIntegral_mono_H :
    ∀ {k : ℕ} {Ω : Fin k → Type*} [∀ i, MeasurableSpace (Ω i)]
      (μ : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (μ i)]
      (m : Fin k → ℝ) {G H₁ H₂ : (∀ i, Ω i) → ℝ}
      (_ : ∀ x, H₁ x ≤ H₂ x)
      (_ : ParisiGibbsIntegrable μ m G H₁) (_ : ParisiGibbsIntegrable μ m G H₂),
      parisiGibbsIntegral μ m G H₁ ≤ parisiGibbsIntegral μ m G H₂
  | 0, _, _, _, _, _, _, _, _, h12, _, _ => h12 (fun i ↦ Fin.elim0 i)
  | _ + 1, _, _, μ, _, m, G, H₁, H₂, h12, h1, h2 => by
      rw [parisiGibbsIntegral_succ, parisiGibbsIntegral_succ]
      exact integral_mono h1.2 h2.2 fun u₀ ↦ parisiGibbsIntegral_mono_H
        (fun i ↦ μ i.succ) (fun i ↦ m i.succ) (fun v ↦ h12 (Fin.cons u₀ v)) (h1.1 u₀) (h2.1 u₀)

/-- Finite-product factorization of `parisiGibbsIntegral` over i.i.d. coordinate copies
`Measure.pi (fun _ : ι ↦ μ j)` when the potential splits additively and the observable splits
multiplicatively across `a : ι`. -/
theorem parisiGibbsIntegral_pi_prod_eq :
    ∀ {ι : Type*} [Fintype ι] {k : ℕ} {Ω : Fin k → Type*} [∀ j, MeasurableSpace (Ω j)]
      (μ : ∀ j, Measure (Ω j)) [∀ j, IsProbabilityMeasure (μ j)]
      (m : Fin k → ℝ) (_ : ∀ j, m j ≠ 0) (g h : ι → (∀ j, Ω j) → ℝ)
      (_ : ∀ a, ParisiCascadeIntegrable μ m (g a))
      (_ : ∀ a, ParisiGibbsIntegrable μ m (g a) (h a)),
      ParisiGibbsIntegrable (fun j ↦ Measure.pi fun _ : ι ↦ μ j) m
          (fun u ↦ ∑ a : ι, g a fun j ↦ u j a)
          (fun u ↦ ∏ a : ι, h a fun j ↦ u j a) ∧
        parisiGibbsIntegral (fun j ↦ Measure.pi fun _ : ι ↦ μ j) m
            (fun u ↦ ∑ a : ι, g a fun j ↦ u j a)
            (fun u ↦ ∏ a : ι, h a fun j ↦ u j a) =
          ∏ a : ι, parisiGibbsIntegral μ m (g a) (h a)
  | ι, _, 0, _, _, _, _, _, _, g, h, _, _ => by
      refine ⟨trivial, ?_⟩
      rw [parisiGibbsIntegral_zero]
      refine Finset.prod_congr rfl fun a _ ↦ ?_
      rw [parisiGibbsIntegral_zero]
      congr 1; exact funext fun j ↦ j.elim0
  | ι, _, k + 1, Ω, _, μ, _, m, hm, g, h, hg, hh => by
      let μ' := fun i : Fin k ↦ μ i.succ
      let m' := fun i : Fin k ↦ m i.succ
      let μPi (j : Fin (k + 1)) : Measure (ι → Ω j) := Measure.pi fun _ : ι ↦ μ j
      let gsub : ι → Ω 0 → ℝ := fun a x ↦ parisiCascadeSeq μ' m' fun w ↦ g a (Fin.cons x w)
      let fsub : ι → Ω 0 → ℝ :=
        fun a x ↦ parisiGibbsIntegral μ' m' (fun w ↦ g a (Fin.cons x w))
          (fun w ↦ h a (Fin.cons x w))
      let ν : ι → Measure (Ω 0) := fun a ↦ (μ 0).tilted (fun x ↦ m 0 * gsub a x)
      have hν (a : ι) : IsProbabilityMeasure (ν a) :=
        MeasureTheory.isProbabilityMeasure_tilted (hg a).2
      have hslice (u₀ : ι → Ω 0) :
          ParisiGibbsIntegrable (fun i : Fin k ↦ μPi i.succ) m'
              (fun v ↦ ∑ a : ι, g a fun j ↦ Fin.cons (α := fun j ↦ ι → Ω j) u₀ v j a)
              (fun v ↦ ∏ a : ι, h a fun j ↦ Fin.cons (α := fun j ↦ ι → Ω j) u₀ v j a) ∧
            parisiGibbsIntegral (fun i : Fin k ↦ μPi i.succ) m'
                (fun v ↦ ∑ a : ι, g a fun j ↦ Fin.cons (α := fun j ↦ ι → Ω j) u₀ v j a)
                (fun v ↦ ∏ a : ι, h a fun j ↦ Fin.cons (α := fun j ↦ ι → Ω j) u₀ v j a) =
              ∏ a : ι, fsub a (u₀ a) := by
        have hgeq : (fun v : ∀ i : Fin k, ι → Ω i.succ ↦
              ∑ a : ι, g a fun j ↦ Fin.cons (α := fun j ↦ ι → Ω j) u₀ v j a) =
            fun v ↦ ∑ a : ι, g a (Fin.cons (α := Ω) (u₀ a) fun i : Fin k ↦ v i a) := by
          ext v; refine Finset.sum_congr rfl fun a _ ↦ congrArg (g a) ?_
          ext j; exact Fin.cases rfl (fun _ ↦ rfl) j
        have hheq : (fun v : ∀ i : Fin k, ι → Ω i.succ ↦
              ∏ a : ι, h a fun j ↦ Fin.cons (α := fun j ↦ ι → Ω j) u₀ v j a) =
            fun v ↦ ∏ a : ι, h a (Fin.cons (α := Ω) (u₀ a) fun i : Fin k ↦ v i a) := by
          ext v; refine Finset.prod_congr rfl fun a _ ↦ congrArg (h a) ?_
          ext j; exact Fin.cases rfl (fun _ ↦ rfl) j
        rw [hgeq, hheq]
        exact parisiGibbsIntegral_pi_prod_eq μ' m' (fun i ↦ hm i.succ)
          (fun a w ↦ g a (Fin.cons (u₀ a) w)) (fun a w ↦ h a (Fin.cons (u₀ a) w))
          (fun a ↦ (hg a).1 (u₀ a)) (fun a ↦ (hh a).1 (u₀ a))
      have hcasc (u₀ : ι → Ω 0) :
          m 0 * parisiCascadeSeq (fun i : Fin k ↦ μPi i.succ) m'
              (fun v ↦ ∑ a : ι, g a fun j ↦ Fin.cons (α := fun j ↦ ι → Ω j) u₀ v j a) =
            ∑ a : ι, m 0 * gsub a (u₀ a) := by
        have hgeq : (fun v : ∀ i : Fin k, ι → Ω i.succ ↦
              ∑ a : ι, g a fun j ↦ Fin.cons (α := fun j ↦ ι → Ω j) u₀ v j a) =
            fun v ↦ ∑ a : ι, g a (Fin.cons (α := Ω) (u₀ a) fun i : Fin k ↦ v i a) := by
          ext v; refine Finset.sum_congr rfl fun a _ ↦ congrArg (g a) ?_
          ext j; exact Fin.cases rfl (fun _ ↦ rfl) j
        rw [hgeq, parisiCascadeSeq_pi_sum μ' m' (fun i ↦ hm i.succ)
          (fun a w ↦ g a (Fin.cons (u₀ a) w)) (fun a ↦ (hg a).1 (u₀ a)), Finset.mul_sum]
      have htilt : (μPi 0).tilted (fun u₀ ↦ m 0 * parisiCascadeSeq (fun i : Fin k ↦ μPi i.succ) m'
          (fun v ↦ ∑ a : ι, g a fun j ↦ Fin.cons (α := fun j ↦ ι → Ω j) u₀ v j a)) =
          Measure.pi ν := by
        rw [show (fun u₀ : ι → Ω 0 ↦ m 0 * parisiCascadeSeq (fun i : Fin k ↦ μPi i.succ) m'
            (fun v ↦ ∑ a : ι, g a fun j ↦ Fin.cons (α := fun j ↦ ι → Ω j) u₀ v j a)) =
          fun u₀ ↦ ∑ a : ι, m 0 * gsub a (u₀ a) from funext hcasc]
        exact tilted_pi_sum_eq (fun _ : ι ↦ μ 0) (φ := fun a x ↦ m 0 * gsub a x) (fun a ↦ (hg a).2)
      have hint_pi : Integrable (fun u₀ : ι → Ω 0 ↦ ∏ a : ι, fsub a (u₀ a)) (Measure.pi ν) :=
        Integrable.fintype_prod fun a ↦ (hh a).2
      have hrew_prod : (fun u₀ : ι → Ω 0 ↦ parisiGibbsIntegral (fun i : Fin k ↦ μPi i.succ) m'
          (fun v ↦ ∑ a : ι, g a fun j ↦ Fin.cons (α := fun j ↦ ι → Ω j) u₀ v j a)
          (fun v ↦ ∏ a : ι, h a fun j ↦ Fin.cons (α := fun j ↦ ι → Ω j) u₀ v j a)) =
          fun u₀ ↦ ∏ a : ι, fsub a (u₀ a) :=
        funext fun u₀ ↦ (hslice u₀).2
      refine ⟨⟨fun u₀ ↦ (hslice u₀).1, ?_⟩, ?_⟩
      · rw [htilt, hrew_prod]; exact hint_pi
      · rw [parisiGibbsIntegral_succ, htilt, hrew_prod, integral_fintype_prod_eq_prod fsub]
        rfl

lemma parisiGibbsIntegral_pi_coord {ι : Type*} [Fintype ι] {k : ℕ}
    {Ω : Fin k → Type*} [∀ j, MeasurableSpace (Ω j)]
    (μ : ∀ j, Measure (Ω j)) [∀ j, IsProbabilityMeasure (μ j)]
    (m : Fin k → ℝ) (hm : ∀ j, m j ≠ 0) (g : ι → (∀ j, Ω j) → ℝ)
    (hg : ∀ a, ParisiCascadeIntegrable μ m (g a))
    (i₀ : ι) (hi : (∀ j, Ω j) → ℝ) (hhi : ParisiGibbsIntegrable μ m (g i₀) hi) :
    ParisiGibbsIntegrable (fun j ↦ Measure.pi fun _ : ι ↦ μ j) m
        (fun u ↦ ∑ a : ι, g a fun j ↦ u j a) (fun u ↦ hi fun j ↦ u j i₀) ∧
      parisiGibbsIntegral (fun j ↦ Measure.pi fun _ : ι ↦ μ j) m
          (fun u ↦ ∑ a : ι, g a fun j ↦ u j a) (fun u ↦ hi fun j ↦ u j i₀) =
        parisiGibbsIntegral μ m (g i₀) hi := by
  classical
  let h : ι → (∀ j, Ω j) → ℝ := fun a w ↦ if a = i₀ then hi w else 1
  have hh (a : ι) : ParisiGibbsIntegrable μ m (g a) (h a) := by
    by_cases ha : a = i₀
    · subst ha; simpa only [h, ↓reduceIte] using hhi
    · simpa only [h, ha, ite_false] using (parisiGibbsIntegral_const_H μ m (hg a) 1).1
  have hprod := parisiGibbsIntegral_pi_prod_eq μ m hm g h hg hh
  have hfn : (fun u : ∀ j, ι → Ω j ↦ ∏ a : ι, h a fun j ↦ u j a) =
      fun u ↦ hi fun j ↦ u j i₀ := by
    ext u
    rw [Finset.prod_eq_single i₀ (fun a _ ha ↦ by simp [h, ha])
      (fun h0 ↦ absurd (Finset.mem_univ _) h0)]
    simp [h]
  rw [hfn] at hprod
  refine ⟨hprod.1, hprod.2.trans ?_⟩
  rw [Finset.prod_eq_single i₀
    (fun a _ ha ↦ by
      simp only [h, ha, ite_false]
      exact (parisiGibbsIntegral_const_H μ m (hg a) 1).2)
    (fun h0 ↦ absurd (Finset.mem_univ _) h0)]
  simp [h]

lemma parisiGibbsIntegral_pi_prod_two {ι : Type*} [Fintype ι] {k : ℕ}
    {Ω : Fin k → Type*} [∀ j, MeasurableSpace (Ω j)]
    (μ : ∀ j, Measure (Ω j)) [∀ j, IsProbabilityMeasure (μ j)]
    (m : Fin k → ℝ) (hm : ∀ j, m j ≠ 0) (g : ι → (∀ j, Ω j) → ℝ)
    (hg : ∀ a, ParisiCascadeIntegrable μ m (g a))
    {i₀ j₀ : ι} (hij : i₀ ≠ j₀) (h₁ h₂ : (∀ j, Ω j) → ℝ)
    (hh₁ : ParisiGibbsIntegrable μ m (g i₀) h₁)
    (hh₂ : ParisiGibbsIntegrable μ m (g j₀) h₂) :
    ParisiGibbsIntegrable (fun j ↦ Measure.pi fun _ : ι ↦ μ j) m
        (fun u ↦ ∑ a : ι, g a fun j ↦ u j a)
        (fun u ↦ h₁ (fun j ↦ u j i₀) * h₂ (fun j ↦ u j j₀)) ∧
      parisiGibbsIntegral (fun j ↦ Measure.pi fun _ : ι ↦ μ j) m
          (fun u ↦ ∑ a : ι, g a fun j ↦ u j a)
          (fun u ↦ h₁ (fun j ↦ u j i₀) * h₂ (fun j ↦ u j j₀)) =
        parisiGibbsIntegral μ m (g i₀) h₁ * parisiGibbsIntegral μ m (g j₀) h₂ := by
  classical
  let h : ι → (∀ j, Ω j) → ℝ := fun a w ↦ if a = i₀ then h₁ w else if a = j₀ then h₂ w else 1
  have hh (a : ι) : ParisiGibbsIntegrable μ m (g a) (h a) := by
    by_cases ha : a = i₀
    · subst ha; simpa only [h, ↓reduceIte] using hh₁
    · by_cases hb : a = j₀
      · subst hb; simpa only [h, ha, ite_false, ↓reduceIte] using hh₂
      · simpa only [h, ha, hb, ite_false] using (parisiGibbsIntegral_const_H μ m (hg a) 1).1
  have hprod := parisiGibbsIntegral_pi_prod_eq μ m hm g h hg hh
  have hfn : (fun u : ∀ j, ι → Ω j ↦ ∏ a : ι, h a fun j ↦ u j a) =
      fun u ↦ h₁ (fun j ↦ u j i₀) * h₂ (fun j ↦ u j j₀) := by
    ext u
    have hmul : ∏ a : ι, h a (fun j ↦ u j a) =
        h i₀ (fun j ↦ u j i₀) * h j₀ (fun j ↦ u j j₀) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
        ← Finset.mul_prod_erase (Finset.univ.erase i₀) _
          (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j₀⟩)]
      have hone : ∏ a ∈ (Finset.univ.erase i₀).erase j₀, h a (fun j ↦ u j a) = 1 :=
        Finset.prod_eq_one fun a ha ↦ by
          have ha2 := Finset.mem_erase.mp ha
          have ha1 := Finset.mem_erase.mp ha2.2
          simp [h, ha1.1, ha2.1]
      rw [hone, mul_one]
    rw [hmul]; simp [h, hij.symm]
  rw [hfn] at hprod
  refine ⟨hprod.1, hprod.2.trans ?_⟩
  have hmul : ∏ a : ι, parisiGibbsIntegral μ m (g a) (h a) =
      parisiGibbsIntegral μ m (g i₀) (h i₀) * parisiGibbsIntegral μ m (g j₀) (h j₀) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
      ← Finset.mul_prod_erase (Finset.univ.erase i₀) _
        (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j₀⟩)]
    have hone : ∏ a ∈ (Finset.univ.erase i₀).erase j₀, parisiGibbsIntegral μ m (g a) (h a) = 1 :=
      Finset.prod_eq_one fun a ha ↦ by
        have ha2 := Finset.mem_erase.mp ha
        have ha1 := Finset.mem_erase.mp ha2.2
        simp only [h, ha1.1, ha2.1, ite_false]
        exact (parisiGibbsIntegral_const_H μ m (hg a) 1).2
    rw [hone, mul_one]
  rw [hmul]
  simp [h, hij.symm]

/-- Exact Gaussian identification for quadratic tilting of `gaussianReal 0 1`. -/
theorem tilted_sq_gaussianReal (u a θ c : ℝ) (hθ : θ ≠ 0)
    (hpos : 0 < (θ - c * a ^ 2) / θ) :
    (gaussianReal 0 1).tilted (fun z ↦ c * ((u + a * z) ^ 2 / (2 * θ))) =
      gaussianReal (c * a * u / (θ - c * a ^ 2))
        ⟨θ / (θ - c * a ^ 2), (inv_div (θ - c * a ^ 2) θ ▸ inv_pos.mpr hpos).le⟩ := by
  set θ' : ℝ := θ - c * a ^ 2
  have hθ' : θ' ≠ 0 := by intro h0; rw [h0, zero_div] at hpos; exact lt_irrefl 0 hpos
  have hθ'_val : θ - c * a ^ 2 ≠ 0 := hθ'
  have hvpos : 0 < θ / θ' := inv_div θ' θ ▸ inv_pos.mpr hpos
  let v' : ℝ≥0 := ⟨θ / θ', hvpos.le⟩
  have hv'_ne : v' ≠ 0 := fun h0 ↦ hvpos.ne' (congrArg Subtype.val h0)
  let μ' : ℝ := c * a * u / θ'
  let f : ℝ → ℝ := fun z ↦ c * ((u + a * z) ^ 2 / (2 * θ))
  let C : ℝ := √(θ / θ') * Real.exp (c * u ^ 2 / (2 * θ'))
  have hid (z : ℝ) : gaussianPDFReal 0 1 z * Real.exp (f z) = C * gaussianPDFReal μ' v' z := by
    rw [TauCeti.Probability.gaussianPDFReal_zero_one, gaussianPDFReal_def]
    have hsq : √(2 * π * (θ / θ')) = √(2 * π) * √(θ / θ') := Real.sqrt_mul (by positivity) _
    have hsqrt_ne : √(θ / θ') ≠ 0 := (Real.sqrt_pos.mpr hvpos).ne'
    have hv_coe : (v' : ℝ) = θ / θ' := rfl
    have hexp : -(z ^ 2 / 2) + f z =
        c * u ^ 2 / (2 * θ') + -(z - μ') ^ 2 / (2 * (θ / θ')) := by
      dsimp only [f, μ', θ']; field_simp [hθ, hθ'_val]; ring
    dsimp only [C]
    rw [hv_coe]
    calc (√(2 * π))⁻¹ * Real.exp (-(z ^ 2 / 2)) * Real.exp (f z)
        = (√(2 * π))⁻¹ * Real.exp (-(z ^ 2 / 2) + f z) := by rw [mul_assoc, ← Real.exp_add]
      _ = (√(2 * π))⁻¹ * (Real.exp (c * u ^ 2 / (2 * θ')) *
            Real.exp (-(z - μ') ^ 2 / (2 * (θ / θ')))) := by rw [hexp, Real.exp_add]
      _ = √(θ / θ') * Real.exp (c * u ^ 2 / (2 * θ')) *
            ((√(2 * π * (θ / θ')))⁻¹ * Real.exp (-(z - μ') ^ 2 / (2 * (θ / θ')))) := by
          rw [hsq, mul_inv]; field_simp [hsqrt_ne]
  have hint_exp : Integrable (fun z ↦ Real.exp (f z)) (gaussianReal 0 1) := by
    rw [TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul one_ne_zero]
    simp_rw [smul_eq_mul, hid]
    exact (integrable_gaussianPDFReal μ' v').const_mul C
  have hZ : ∫ z, Real.exp (f z) ∂(gaussianReal 0 1) = C := by
    rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
    simp_rw [smul_eq_mul, hid, integral_const_mul,
      integral_gaussianPDFReal_eq_one μ' hv'_ne, mul_one]
  have hC_pos : 0 < C := mul_pos (Real.sqrt_pos.mpr hvpos) (Real.exp_pos _)
  refine Measure.ext fun s hs ↦ ?_
  rw [MeasureTheory.tilted_apply_eq_ofReal_integral' _ hs, gaussianReal_apply_eq_integral _ hv'_ne,
    ← MeasureTheory.integral_indicator hs, integral_gaussianReal_eq_integral_smul one_ne_zero]
  congr 1
  calc ∫ z, gaussianPDFReal 0 1 z * s.indicator (fun z ↦ Real.exp (f z) /
          ∫ y, Real.exp (f y) ∂gaussianReal 0 1) z
      = ∫ z, s.indicator (fun z ↦ gaussianPDFReal 0 1 z * (Real.exp (f z) / C)) z := by
        congr 1; ext z; rw [hZ]
        by_cases hz : z ∈ s <;> simp [hz]
    _ = ∫ z, s.indicator (gaussianPDFReal μ' v') z := by
        congr 1; ext z; by_cases hz : z ∈ s
        · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz, ← mul_div_assoc, hid,
            mul_div_cancel_left₀ _ hC_pos.ne']
        · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz]
    _ = ∫ z in s, gaussianPDFReal μ' v' z := MeasureTheory.integral_indicator hs

/-- Recursive second-moment / radial-derivative sum
`∑ k, a_k^2 / (Θ_k * Θ_{k+1})` for the `r`-level quadratic Gaussian Parisi cascade. -/
@[expose] def parisiGibbsQuadSum : ∀ {r : ℕ}, ℝ → (Fin r → ℝ) → (Fin r → ℝ) → ℝ
  | 0, _, _, _ => 0
  | _ + 1, θ₀, a, m =>
      a 0 ^ 2 / (parisiThetaSeq θ₀ (fun i ↦ a i.succ) (fun i ↦ m i.succ) *
        parisiThetaSeq θ₀ a m) +
      parisiGibbsQuadSum θ₀ (fun i ↦ a i.succ) (fun i ↦ m i.succ)

@[simp]
lemma parisiGibbsQuadSum_zero (θ₀ : ℝ) (a m : Fin 0 → ℝ) :
    parisiGibbsQuadSum θ₀ a m = 0 := rfl

@[simp]
lemma parisiGibbsQuadSum_succ {r : ℕ} (θ₀ : ℝ) (a m : Fin (r + 1) → ℝ) :
    parisiGibbsQuadSum θ₀ a m =
      a 0 ^ 2 / (parisiThetaSeq θ₀ (fun i ↦ a i.succ) (fun i ↦ m i.succ) *
        parisiThetaSeq θ₀ a m) +
      parisiGibbsQuadSum θ₀ (fun i ↦ a i.succ) (fun i ↦ m i.succ) := rfl

lemma parisiGibbsQuadSum_nonneg :
    ∀ {r : ℕ} {θ₀ : ℝ} (a m : Fin r → ℝ),
      ParisiThetaAdmissible θ₀ a m → 0 ≤ parisiGibbsQuadSum θ₀ a m
  | 0, _, _, _, _ => le_rfl
  | _ + 1, θ₀, a, m, hadm =>
      add_nonneg (div_nonneg (sq_nonneg _)
        (by
          have hrat : 0 < parisiThetaSeq θ₀ a m /
              parisiThetaSeq θ₀ (fun i ↦ a i.succ) (fun i ↦ m i.succ) := hadm.2
          have hne := parisiThetaSeq_ne_zero_of_admissible hadm.1
          nlinarith [mul_pos hrat (sq_pos_of_ne_zero hne),
            show parisiThetaSeq θ₀ a m /
              parisiThetaSeq θ₀ (fun i ↦ a i.succ) (fun i ↦ m i.succ) *
              parisiThetaSeq θ₀ (fun i ↦ a i.succ) (fun i ↦ m i.succ) ^ 2 =
              parisiThetaSeq θ₀ (fun i ↦ a i.succ) (fun i ↦ m i.succ) *
              parisiThetaSeq θ₀ a m by field_simp [hne]]))
        (parisiGibbsQuadSum_nonneg _ _ hadm.1)

lemma parisiGibbsQuadSum_antitone_neg :
    ∀ {r : ℕ} {θ₁ θ₂ : ℝ} (a m : Fin r → ℝ),
      θ₂ ≤ θ₁ → θ₁ < 0 → (∀ i, 0 ≤ m i) →
      parisiGibbsQuadSum θ₂ a m ≤ parisiGibbsQuadSum θ₁ a m
  | 0, _, _, _, _, _, _, _ => le_rfl
  | r + 1, θ₁, θ₂, a, m, hle, hθ₁, hm => by
      let a' := fun i : Fin r ↦ a i.succ
      let m' := fun i : Fin r ↦ m i.succ
      have hθ₂ : θ₂ < 0 := lt_of_le_of_lt hle hθ₁
      have h1a := (parisiThetaSeq_neg_of_neg a' m' hθ₁ (fun i ↦ hm i.succ)).2
      have h1b := (parisiThetaSeq_neg_of_neg a m hθ₁ hm).2
      have h2a : parisiThetaSeq θ₂ a' m' ≤ parisiThetaSeq θ₁ a' m' := by
        rw [parisiThetaSeq_eq_sub_sum, parisiThetaSeq_eq_sub_sum]; linarith
      have h2b : parisiThetaSeq θ₂ a m ≤ parisiThetaSeq θ₁ a m := by
        rw [parisiThetaSeq_eq_sub_sum, parisiThetaSeq_eq_sub_sum]; linarith
      have hneg1a : parisiThetaSeq θ₁ a' m' < 0 := lt_of_le_of_lt h1a hθ₁
      have hneg1b : parisiThetaSeq θ₁ a m < 0 := lt_of_le_of_lt h1b hθ₁
      have hprod_pos : 0 < parisiThetaSeq θ₁ a' m' * parisiThetaSeq θ₁ a m :=
        mul_pos_of_neg_of_neg hneg1a hneg1b
      have hprod_le : parisiThetaSeq θ₁ a' m' * parisiThetaSeq θ₁ a m ≤
          parisiThetaSeq θ₂ a' m' * parisiThetaSeq θ₂ a m := by
        nlinarith [mul_le_mul (neg_le_neg h2a) (neg_le_neg h2b)
          (neg_pos.mpr hneg1b).le (neg_pos.mpr (lt_of_le_of_lt h2a hneg1a)).le]
      refine add_le_add ?_ (parisiGibbsQuadSum_antitone_neg a' m' hle hθ₁ (fun i ↦ hm i.succ))
      exact div_le_div_of_nonneg_left (sq_nonneg _) hprod_pos hprod_le

private lemma continuousAt_parisiThetaSeq_eval {r : ℕ} {α : Type*} [TopologicalSpace α]
    {θ : α → ℝ} {a m : α → Fin r → ℝ} (x : α) (hθ : ContinuousAt θ x)
    (ha : ∀ i, ContinuousAt (fun y ↦ a y i) x) (hm : ∀ i, ContinuousAt (fun y ↦ m y i) x) :
    ContinuousAt (fun y ↦ parisiThetaSeq (θ y) (a y) (m y)) x := by
  simp_rw [parisiThetaSeq_eq_sub_sum]
  refine hθ.sub ?_
  induction (Finset.univ : Finset (Fin r)) using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact continuousAt_const
  | insert i S hi ih =>
      simp_rw [Finset.sum_insert hi]
      exact ((hm i).mul ((ha i).pow 2)).add ih

lemma continuousAt_parisiGibbsQuadSum_eval {r : ℕ} {α : Type*} [TopologicalSpace α]
    {θ : α → ℝ} {a m : α → Fin r → ℝ} (x : α) (hθ : ContinuousAt θ x)
    (ha : ∀ i, ContinuousAt (fun y ↦ a y i) x) (hm : ∀ i, ContinuousAt (fun y ↦ m y i) x)
    (hadm : ParisiThetaAdmissible (θ x) (a x) (m x)) :
    ContinuousAt (fun y ↦ parisiGibbsQuadSum (θ y) (a y) (m y)) x := by
  induction r with
  | zero => exact continuousAt_const
  | succ r ih =>
      have hΘa_c := continuousAt_parisiThetaSeq_eval x hθ (fun i ↦ ha i.succ) (fun i ↦ hm i.succ)
      have hΘb_c := continuousAt_parisiThetaSeq_eval x hθ ha hm
      have hΘa_ne := parisiThetaSeq_ne_zero_of_admissible hadm.1
      have hΘb_ne := parisiThetaSeq_ne_zero_of_admissible hadm
      have hdiv := ((ha 0).pow 2).div (hΘa_c.mul hΘb_c) (mul_ne_zero hΘa_ne hΘb_ne)
      exact hdiv.add (ih (fun i ↦ ha i.succ) (fun i ↦ hm i.succ) hadm.1)

lemma parisiGibbsIntegral_sq_eq :
    ∀ {r : ℕ} (θ₀ u : ℝ) (a m : Fin r → ℝ),
      (∀ i, m i ≠ 0) → ParisiThetaAdmissible θ₀ a m →
      ParisiGibbsIntegrable (fun _ : Fin r ↦ gaussianReal 0 1) m
          (fun z ↦ (u + ∑ i : Fin r, a i * z i) ^ 2 / (2 * θ₀))
          (fun z ↦ (u + ∑ i : Fin r, a i * z i) ^ 2) ∧
        parisiGibbsIntegral (fun _ : Fin r ↦ gaussianReal 0 1) m
            (fun z ↦ (u + ∑ i : Fin r, a i * z i) ^ 2 / (2 * θ₀))
            (fun z ↦ (u + ∑ i : Fin r, a i * z i) ^ 2) =
          (θ₀ / parisiThetaSeq θ₀ a m) ^ 2 * u ^ 2 + θ₀ ^ 2 * parisiGibbsQuadSum θ₀ a m
  | 0, θ₀, u, _, _, _, hadm => by
      have hθ : θ₀ ≠ 0 := hadm
      refine ⟨trivial, ?_⟩
      simp [parisiThetaSeq_zero, div_self hθ]
  | r + 1, θ₀, u, a, m, hm, hadm => by
      let a' := fun i : Fin r ↦ a i.succ
      let m' := fun i : Fin r ↦ m i.succ
      let Θr := parisiThetaSeq θ₀ a' m'
      let Θs := parisiThetaSeq θ₀ a m
      have hΘr : Θr ≠ 0 := parisiThetaSeq_ne_zero_of_admissible hadm.1
      have hΘs : Θs ≠ 0 := parisiThetaSeq_ne_zero_of_admissible hadm
      have hsplit (z₀ : ℝ) (v : Fin r → ℝ) :
          (u + ∑ i : Fin (r + 1), a i * Fin.cons (α := fun _ ↦ ℝ) z₀ v i) ^ 2 =
            ((u + a 0 * z₀) + ∑ i : Fin r, a' i * v i) ^ 2 := by
        rw [Fin.sum_univ_succ, Fin.cons_zero]; simp only [Fin.cons_succ]; ring
      have hsplit_div (z₀ : ℝ) (v : Fin r → ℝ) :
          (u + ∑ i : Fin (r + 1), a i * Fin.cons (α := fun _ ↦ ℝ) z₀ v i) ^ 2 / (2 * θ₀) =
            ((u + a 0 * z₀) + ∑ i : Fin r, a' i * v i) ^ 2 / (2 * θ₀) := by
        rw [hsplit z₀ v]
      have ih (z₀ : ℝ) := parisiGibbsIntegral_sq_eq θ₀ (u + a 0 * z₀) a' m'
        (fun i ↦ hm i.succ) hadm.1
      have hG_sub (z₀ : ℝ) : parisiCascadeSeq (fun _ : Fin r ↦ gaussianReal 0 1) m'
          (fun v ↦ (u + ∑ i, a i * Fin.cons (α := fun _ ↦ ℝ) z₀ v i) ^ 2 / (2 * θ₀)) =
          (u + a 0 * z₀) ^ 2 / (2 * Θr) + parisiThetaLogSum θ₀ a' m' := by
        simp_rw [hsplit_div z₀]
        rw [parisiCascadeSeq_sq_div_two_eq θ₀ (u + a 0 * z₀) a' m' (fun i ↦ hm i.succ) hadm.1,
          add_comm]
      have hratio : 0 < (Θr - m 0 * a 0 ^ 2) / Θr := by
        simpa only [Θr, Θs, parisiThetaSeq_succ] using hadm.2
      have htilted : (gaussianReal 0 1).tilted (fun z₀ ↦ m 0 *
          ((u + a 0 * z₀) ^ 2 / (2 * Θr) + parisiThetaLogSum θ₀ a' m')) =
          gaussianReal (m 0 * a 0 * u / Θs)
            ⟨Θr / Θs, (inv_div Θs Θr ▸ inv_pos.mpr hratio).le⟩ := by
        have hmul : (fun z₀ ↦ m 0 * ((u + a 0 * z₀) ^ 2 / (2 * Θr) + parisiThetaLogSum θ₀ a' m')) =
            fun z₀ ↦ m 0 * ((u + a 0 * z₀) ^ 2 / (2 * Θr)) +
              m 0 * parisiThetaLogSum θ₀ a' m' := by
          ext z₀; ring
        have hint0 : Integrable (fun z₀ ↦ Real.exp (m 0 * ((u + a 0 * z₀) ^ 2 / (2 * Θr))))
            (gaussianReal 0 1) := by
          have hg := parisiCascadeIntegrable_sq_div_two θ₀ u a m hm hadm
          have hsub : (fun z₀ : ℝ ↦ Real.exp (m 0 * ((u + a 0 * z₀) ^ 2 / (2 * Θr)))) =
              fun z₀ ↦ Real.exp (-(m 0 * parisiThetaLogSum θ₀ a' m')) *
                Real.exp (m 0 * parisiCascadeSeq (fun _ ↦ gaussianReal 0 1) m'
                  (fun v ↦ (u + ∑ i, a i * Fin.cons (α := fun _ ↦ ℝ) z₀ v i) ^ 2 / (2 * θ₀))) := by
            ext z₀; rw [hG_sub z₀, ← Real.exp_add]; congr 1; ring
          rw [hsub]; exact hg.2.const_mul _
        rw [hmul, tilted_const_add (gaussianReal 0 1) hint0]
        simpa only [Θs, parisiThetaSeq_succ] using
          tilted_sq_gaussianReal u (a 0) Θr (m 0) hΘr hratio
      have htilt_rw : (gaussianReal 0 1).tilted (fun z₀ ↦ m 0 * parisiCascadeSeq
          (fun _ : Fin r ↦ gaussianReal 0 1) m'
            (fun v ↦ (u + ∑ i, a i * Fin.cons (α := fun _ ↦ ℝ) z₀ v i) ^ 2 / (2 * θ₀))) =
          gaussianReal (m 0 * a 0 * u / Θs)
            ⟨Θr / Θs, (inv_div Θs Θr ▸ inv_pos.mpr hratio).le⟩ := by
        simp_rw [hG_sub]; exact htilted
      let μ₀ := m 0 * a 0 * u / Θs
      let v₀ : ℝ≥0 := ⟨Θr / Θs, (inv_div Θs Θr ▸ inv_pos.mpr hratio).le⟩
      have hrew (z₀ : ℝ) : parisiGibbsIntegral (fun _ : Fin r ↦ gaussianReal 0 1) m'
          (fun v ↦ (u + ∑ i, a i * Fin.cons (α := fun _ ↦ ℝ) z₀ v i) ^ 2 / (2 * θ₀))
          (fun v ↦ (u + ∑ i, a i * Fin.cons (α := fun _ ↦ ℝ) z₀ v i) ^ 2) =
          (θ₀ / Θr) ^ 2 * (u + a 0 * z₀) ^ 2 + θ₀ ^ 2 * parisiGibbsQuadSum θ₀ a' m' := by
        simp_rw [hsplit_div z₀, hsplit z₀]; exact (ih z₀).2
      have hmem1 : Integrable (fun z₀ : ℝ ↦ z₀) (gaussianReal μ₀ v₀) :=
        (memLp_id_gaussianReal' (μ := μ₀) (v := v₀) 1 ENNReal.one_ne_top).integrable le_rfl
      have hmem2 : Integrable (fun z₀ : ℝ ↦ z₀ ^ 2) (gaussianReal μ₀ v₀) :=
        (memLp_two_iff_integrable_sq aestronglyMeasurable_id).mp
          (memLp_id_gaussianReal' (μ := μ₀) (v := v₀) 2 ENNReal.ofNat_ne_top)
      have hexp_sq : Integrable (fun z₀ : ℝ ↦ (u + a 0 * z₀) ^ 2) (gaussianReal μ₀ v₀) := by
        rw [show (fun z₀ : ℝ ↦ (u + a 0 * z₀) ^ 2) =
            fun z₀ ↦ u ^ 2 + (2 * u * a 0) * z₀ + a 0 ^ 2 * z₀ ^ 2 from funext fun _ ↦ by ring]
        exact ((integrable_const _).add (hmem1.const_mul _)).add (hmem2.const_mul _)
      have hinner_int : Integrable (fun z₀ : ℝ ↦ parisiGibbsIntegral
          (fun _ : Fin r ↦ gaussianReal 0 1) m'
          (fun v ↦ (u + ∑ i, a i * Fin.cons (α := fun _ ↦ ℝ) z₀ v i) ^ 2 / (2 * θ₀))
          (fun v ↦ (u + ∑ i, a i * Fin.cons (α := fun _ ↦ ℝ) z₀ v i) ^ 2))
          (gaussianReal μ₀ v₀) := by
        rw [show (fun z₀ : ℝ ↦ parisiGibbsIntegral (fun _ : Fin r ↦ gaussianReal 0 1) m'
            (fun v ↦ (u + ∑ i, a i * Fin.cons (α := fun _ ↦ ℝ) z₀ v i) ^ 2 / (2 * θ₀))
            (fun v ↦ (u + ∑ i, a i * Fin.cons (α := fun _ ↦ ℝ) z₀ v i) ^ 2)) =
          fun z₀ ↦ (θ₀ / Θr) ^ 2 * (u + a 0 * z₀) ^ 2 + θ₀ ^ 2 * parisiGibbsQuadSum θ₀ a' m'
          from funext hrew]
        exact (hexp_sq.const_mul _).add (integrable_const _)
      refine ⟨⟨fun z₀ ↦ by simp_rw [hsplit_div z₀, hsplit z₀]; exact (ih z₀).1, ?_⟩, ?_⟩
      · change Integrable _ ((gaussianReal 0 1).tilted _); rw [htilt_rw]; exact hinner_int
      · rw [parisiGibbsIntegral_succ]; change ∫ z₀, _ ∂((gaussianReal 0 1).tilted _) = _
        rw [htilt_rw, show (fun z₀ : ℝ ↦ parisiGibbsIntegral
            (fun _ : Fin r ↦ gaussianReal 0 1) m'
            (fun v ↦ (u + ∑ i, a i * Fin.cons (α := fun _ ↦ ℝ) z₀ v i) ^ 2 / (2 * θ₀))
            (fun v ↦ (u + ∑ i, a i * Fin.cons (α := fun _ ↦ ℝ) z₀ v i) ^ 2)) =
          fun z₀ ↦ (θ₀ / Θr) ^ 2 * (u + a 0 * z₀) ^ 2 + θ₀ ^ 2 * parisiGibbsQuadSum θ₀ a' m'
          from funext hrew]
        have hmean : ∫ z₀ : ℝ, z₀ ∂gaussianReal μ₀ v₀ = μ₀ :=
          integral_id_gaussianReal (μ := μ₀) (v := v₀)
        have hsec : ∫ z₀ : ℝ, z₀ ^ 2 ∂gaussianReal μ₀ v₀ = (v₀ : ℝ) + μ₀ ^ 2 :=
          TauCeti.Probability.integral_sq_gaussianReal μ₀ v₀
        have hz_eq : ∫ z₀ : ℝ, (u + a 0 * z₀) ^ 2 ∂gaussianReal μ₀ v₀ =
            (Θr / Θs) ^ 2 * u ^ 2 + a 0 ^ 2 * (Θr / Θs) := by
          have hi1 : Integrable (fun z₀ : ℝ ↦ u ^ 2 + (2 * u * a 0) * z₀)
              (gaussianReal μ₀ v₀) := (integrable_const _).add (hmem1.const_mul _)
          rw [show (fun z₀ : ℝ ↦ (u + a 0 * z₀) ^ 2) =
              fun z₀ ↦ (u ^ 2 + (2 * u * a 0) * z₀) + a 0 ^ 2 * z₀ ^ 2 from funext fun _ ↦ by ring,
            integral_add hi1 (hmem2.const_mul _),
            integral_add (integrable_const _) (hmem1.const_mul _),
            integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul,
            hmean, hsec]
          dsimp only [μ₀, v₀]
          have hΘs_eq : Θs = Θr - m 0 * a 0 ^ 2 := parisiThetaSeq_succ θ₀ a m
          have hv₀_coe : (v₀ : ℝ) = Θr / Θs := rfl
          rw [hv₀_coe]
          field_simp [hΘs]
          rw [hΘs_eq]; ring
        rw [integral_add (hexp_sq.const_mul _) (integrable_const _), integral_const_mul, hz_eq,
          integral_const, probReal_univ, one_smul, parisiGibbsQuadSum_succ]
        dsimp only [Θr, Θs, a', m'] at hΘr hΘs ⊢
        field_simp [hΘr, hΘs]; ring

/-- Fourth-moment polynomial coefficients `(c₁, c₂, c₃)` of `u⁴`, `u²`, `1` in
`parisiGibbsIntegral_pow_four_eq`. -/
@[expose] noncomputable def parisiGibbsFourCoeffs :
    ∀ {r : ℕ}, ℝ → (Fin r → ℝ) → (Fin r → ℝ) → ℝ × ℝ × ℝ
  | 0, _, _, _ => (1, 0, 0)
  | _ + 1, θ₀, a, m =>
      let c := parisiGibbsFourCoeffs θ₀ (fun i ↦ a i.succ) (fun i ↦ m i.succ)
      let Θr := parisiThetaSeq θ₀ (fun i ↦ a i.succ) (fun i ↦ m i.succ)
      let Θs := parisiThetaSeq θ₀ a m
      let q := Θr / Θs
      let v := Θr / Θs
      (c.1 * q ^ 4,
        6 * c.1 * q ^ 2 * a 0 ^ 2 * v + c.2.1 * q ^ 2,
        3 * c.1 * a 0 ^ 4 * v ^ 2 + c.2.1 * a 0 ^ 2 * v + c.2.2)

lemma continuousAt_parisiGibbsFourCoeffs {r : ℕ} {α : Type*} [TopologicalSpace α]
    {θ : α → ℝ} {a m : α → Fin r → ℝ} (x : α) (hθ : ContinuousAt θ x)
    (ha : ∀ i, ContinuousAt (fun y ↦ a y i) x) (hm : ∀ i, ContinuousAt (fun y ↦ m y i) x)
    (hadm : ParisiThetaAdmissible (θ x) (a x) (m x)) :
    ContinuousAt (fun y ↦ (parisiGibbsFourCoeffs (θ y) (a y) (m y)).1) x ∧
      ContinuousAt (fun y ↦ (parisiGibbsFourCoeffs (θ y) (a y) (m y)).2.1) x ∧
      ContinuousAt (fun y ↦ (parisiGibbsFourCoeffs (θ y) (a y) (m y)).2.2) x := by
  induction r with
  | zero => exact ⟨continuousAt_const, continuousAt_const, continuousAt_const⟩
  | succ r ih =>
      have hΘa_c := continuousAt_parisiThetaSeq_eval x hθ (fun i ↦ ha i.succ) (fun i ↦ hm i.succ)
      have hΘb_c := continuousAt_parisiThetaSeq_eval x hθ ha hm
      have hΘb_ne := parisiThetaSeq_ne_zero_of_admissible hadm
      obtain ⟨h1, h2, h3⟩ := ih (fun i ↦ ha i.succ) (fun i ↦ hm i.succ) hadm.1
      have hrat := hΘa_c.div hΘb_c hΘb_ne
      refine ⟨h1.mul (hrat.pow 4), ?_, ?_⟩
      · exact (((((continuousAt_const.mul h1).mul (hrat.pow 2)).mul ((ha 0).pow 2)).mul hrat).add
          (h2.mul (hrat.pow 2)))
      · exact ((((continuousAt_const.mul h1).mul ((ha 0).pow 4)).mul (hrat.pow 2)).add
          ((h2.mul ((ha 0).pow 2)).mul hrat)).add h3

lemma parisiGibbsIntegral_pow_four_eq :
    ∀ {r : ℕ} (θ₀ u : ℝ) (a m : Fin r → ℝ),
      (∀ i, m i ≠ 0) → ParisiThetaAdmissible θ₀ a m →
      ParisiGibbsIntegrable (fun _ : Fin r ↦ gaussianReal 0 1) m
          (fun z ↦ (u + ∑ i : Fin r, a i * z i) ^ 2 / (2 * θ₀))
          (fun z ↦ (u + ∑ i : Fin r, a i * z i) ^ 4) ∧
        parisiGibbsIntegral (fun _ : Fin r ↦ gaussianReal 0 1) m
            (fun z ↦ (u + ∑ i : Fin r, a i * z i) ^ 2 / (2 * θ₀))
            (fun z ↦ (u + ∑ i : Fin r, a i * z i) ^ 4) =
          (parisiGibbsFourCoeffs θ₀ a m).1 * u ^ 4 +
            (parisiGibbsFourCoeffs θ₀ a m).2.1 * u ^ 2 +
            (parisiGibbsFourCoeffs θ₀ a m).2.2
  | 0, θ₀, u, _, _, _, _ => ⟨trivial, by simp [parisiGibbsFourCoeffs]⟩
  | r + 1, θ₀, u, a, m, hm, hadm => by
      let a' := fun i : Fin r ↦ a i.succ
      let m' := fun i : Fin r ↦ m i.succ
      let Θr := parisiThetaSeq θ₀ a' m'
      let Θs := parisiThetaSeq θ₀ a m
      have hΘr : Θr ≠ 0 := parisiThetaSeq_ne_zero_of_admissible hadm.1
      have hΘs : Θs ≠ 0 := parisiThetaSeq_ne_zero_of_admissible hadm
      have hsplit (z₀ : ℝ) (v : Fin r → ℝ) :
          (u + ∑ i : Fin (r + 1), a i * Fin.cons (α := fun _ ↦ ℝ) z₀ v i) ^ 4 =
            ((u + a 0 * z₀) + ∑ i : Fin r, a' i * v i) ^ 4 := by
        rw [Fin.sum_univ_succ, Fin.cons_zero]; simp only [Fin.cons_succ]; ring
      have hsplit_div (z₀ : ℝ) (v : Fin r → ℝ) :
          (u + ∑ i : Fin (r + 1), a i * Fin.cons (α := fun _ ↦ ℝ) z₀ v i) ^ 2 / (2 * θ₀) =
            ((u + a 0 * z₀) + ∑ i : Fin r, a' i * v i) ^ 2 / (2 * θ₀) := by
        rw [Fin.sum_univ_succ, Fin.cons_zero]; simp only [Fin.cons_succ]; ring
      have ih (z₀ : ℝ) := parisiGibbsIntegral_pow_four_eq θ₀ (u + a 0 * z₀) a' m'
        (fun i ↦ hm i.succ) hadm.1
      have hG_sub (z₀ : ℝ) : parisiCascadeSeq (fun _ : Fin r ↦ gaussianReal 0 1) m'
          (fun v ↦ (u + ∑ i, a i * Fin.cons (α := fun _ ↦ ℝ) z₀ v i) ^ 2 / (2 * θ₀)) =
          (u + a 0 * z₀) ^ 2 / (2 * Θr) + parisiThetaLogSum θ₀ a' m' := by
        simp_rw [hsplit_div z₀]
        rw [parisiCascadeSeq_sq_div_two_eq θ₀ (u + a 0 * z₀) a' m' (fun i ↦ hm i.succ) hadm.1,
          add_comm]
      have hratio : 0 < (Θr - m 0 * a 0 ^ 2) / Θr := by
        simpa only [Θr, Θs, parisiThetaSeq_succ] using hadm.2
      have htilted : (gaussianReal 0 1).tilted (fun z₀ ↦ m 0 * parisiCascadeSeq
          (fun _ : Fin r ↦ gaussianReal 0 1) m'
            (fun v ↦ (u + ∑ i, a i * Fin.cons (α := fun _ ↦ ℝ) z₀ v i) ^ 2 / (2 * θ₀))) =
          gaussianReal (m 0 * a 0 * u / Θs)
            ⟨Θr / Θs, (inv_div Θs Θr ▸ inv_pos.mpr hratio).le⟩ := by
        have hint0 : Integrable (fun z₀ ↦ Real.exp (m 0 * ((u + a 0 * z₀) ^ 2 / (2 * Θr))))
            (gaussianReal 0 1) := by
          have hg := parisiCascadeIntegrable_sq_div_two θ₀ u a m hm hadm
          have hsub : (fun z₀ : ℝ ↦ Real.exp (m 0 * ((u + a 0 * z₀) ^ 2 / (2 * Θr)))) =
              fun z₀ ↦ Real.exp (-(m 0 * parisiThetaLogSum θ₀ a' m')) *
                Real.exp (m 0 * parisiCascadeSeq (fun _ ↦ gaussianReal 0 1) m'
                  (fun v ↦ (u + ∑ i, a i * Fin.cons (α := fun _ ↦ ℝ) z₀ v i) ^ 2 / (2 * θ₀))) := by
            ext z₀; rw [hG_sub z₀, ← Real.exp_add]; congr 1; ring
          rw [hsub]; exact hg.2.const_mul _
        simp_rw [hG_sub]
        rw [show (fun z₀ ↦ m 0 * ((u + a 0 * z₀) ^ 2 / (2 * Θr) + parisiThetaLogSum θ₀ a' m')) =
            fun z₀ ↦ m 0 * ((u + a 0 * z₀) ^ 2 / (2 * Θr)) + m 0 * parisiThetaLogSum θ₀ a' m'
          from funext fun _ ↦ by ring, tilted_const_add (gaussianReal 0 1) hint0]
        simpa only [Θs, parisiThetaSeq_succ] using
          tilted_sq_gaussianReal u (a 0) Θr (m 0) hΘr hratio
      let μ₀ := m 0 * a 0 * u / Θs
      let v₀ : ℝ≥0 := ⟨Θr / Θs, (inv_div Θs Θr ▸ inv_pos.mpr hratio).le⟩
      let c := parisiGibbsFourCoeffs θ₀ a' m'
      have hrew (z₀ : ℝ) : parisiGibbsIntegral (fun _ : Fin r ↦ gaussianReal 0 1) m'
          (fun v ↦ (u + ∑ i, a i * Fin.cons (α := fun _ ↦ ℝ) z₀ v i) ^ 2 / (2 * θ₀))
          (fun v ↦ (u + ∑ i, a i * Fin.cons (α := fun _ ↦ ℝ) z₀ v i) ^ 4) =
          c.1 * (u + a 0 * z₀) ^ 4 + c.2.1 * (u + a 0 * z₀) ^ 2 + c.2.2 := by
        simp_rw [hsplit_div z₀, hsplit z₀]; exact (ih z₀).2
      have hmem (k : ℕ) : Integrable (fun w : ℝ ↦ w ^ (k + 1)) (gaussianReal 0 v₀) := by
        have hm_k := (memLp_id_gaussianReal' (μ := 0) (v := v₀) (k + 1 : ℕ)
          (ENNReal.natCast_ne_top (k + 1)))
        exact (hm_k.integrable_norm_pow (by simp)).mono' (by fun_prop)
          (ae_of_all _ fun w ↦ by simp)
      let k0 : ℝ := c.1 * (u * (Θr / Θs)) ^ 4 + c.2.1 * (u * (Θr / Θs)) ^ 2 + c.2.2
      let k1 : ℝ := 4 * c.1 * (u * (Θr / Θs)) ^ 3 * a 0 + 2 * c.2.1 * (u * (Θr / Θs)) * a 0
      let k2 : ℝ := 6 * c.1 * (u * (Θr / Θs)) ^ 2 * a 0 ^ 2 + c.2.1 * a 0 ^ 2
      let k3 : ℝ := 4 * c.1 * (u * (Θr / Θs)) * a 0 ^ 3
      let k4 : ℝ := c.1 * a 0 ^ 4
      have hk1 : Integrable (fun w : ℝ ↦ k0 + k1 * w ^ 1) (gaussianReal 0 v₀) :=
        (integrable_const _).add ((hmem 0).const_mul _)
      have hk2 : Integrable (fun w : ℝ ↦ (k0 + k1 * w ^ 1) + k2 * w ^ 2) (gaussianReal 0 v₀) :=
        hk1.add ((hmem 1).const_mul _)
      have hk3 : Integrable (fun w : ℝ ↦ ((k0 + k1 * w ^ 1) + k2 * w ^ 2) + k3 * w ^ 3)
          (gaussianReal 0 v₀) := hk2.add ((hmem 2).const_mul _)
      have hpoly_w (w : ℝ) : c.1 * (u * (Θr / Θs) + a 0 * w) ^ 4 +
          c.2.1 * (u * (Θr / Θs) + a 0 * w) ^ 2 + c.2.2 =
          (((k0 + k1 * w ^ 1) + k2 * w ^ 2) + k3 * w ^ 3) + k4 * w ^ 4 := by
        dsimp only [k0, k1, k2, k3, k4]; ring
      have hint_w4 : Integrable (fun w : ℝ ↦
          c.1 * (u * (Θr / Θs) + a 0 * w) ^ 4 + c.2.1 * (u * (Θr / Θs) + a 0 * w) ^ 2 +
            c.2.2) (gaussianReal 0 v₀) := by
        simp_rw [hpoly_w]; exact hk3.add ((hmem 3).const_mul _)
      have hmap : (gaussianReal 0 v₀).map (· + μ₀) = gaussianReal μ₀ v₀ := by
        simpa only [zero_add] using gaussianReal_map_add_const (μ := 0) (v := v₀) μ₀
      have hshift_fn (w : ℝ) : u + a 0 * (w + μ₀) = u * (Θr / Θs) + a 0 * w := by
        have hΘs_eq : Θs = Θr - m 0 * a 0 ^ 2 := parisiThetaSeq_succ θ₀ a m
        dsimp only [μ₀]; field_simp [hΘs]; rw [hΘs_eq]; ring
      have hinner_int : Integrable (fun z₀ : ℝ ↦ parisiGibbsIntegral
          (fun _ : Fin r ↦ gaussianReal 0 1) m'
          (fun v ↦ (u + ∑ i, a i * Fin.cons (α := fun _ ↦ ℝ) z₀ v i) ^ 2 / (2 * θ₀))
          (fun v ↦ (u + ∑ i, a i * Fin.cons (α := fun _ ↦ ℝ) z₀ v i) ^ 4))
          (gaussianReal μ₀ v₀) := by
        rw [show (fun z₀ : ℝ ↦ parisiGibbsIntegral (fun _ : Fin r ↦ gaussianReal 0 1) m'
            (fun v ↦ (u + ∑ i, a i * Fin.cons (α := fun _ ↦ ℝ) z₀ v i) ^ 2 / (2 * θ₀))
            (fun v ↦ (u + ∑ i, a i * Fin.cons (α := fun _ ↦ ℝ) z₀ v i) ^ 4)) =
          fun z₀ ↦ c.1 * (u + a 0 * z₀) ^ 4 + c.2.1 * (u + a 0 * z₀) ^ 2 + c.2.2
          from funext hrew]
        rw [← hmap, integrable_map_measure (by fun_prop) (by fun_prop)]
        simpa only [Function.comp_def, hshift_fn] using hint_w4
      refine ⟨⟨fun z₀ ↦ by simp_rw [hsplit_div z₀, hsplit z₀]; exact (ih z₀).1, ?_⟩, ?_⟩
      · change Integrable _ ((gaussianReal 0 1).tilted _); rw [htilted]; exact hinner_int
      · rw [parisiGibbsIntegral_succ]; change ∫ z₀, _ ∂((gaussianReal 0 1).tilted _) = _
        rw [htilted, show (fun z₀ : ℝ ↦ parisiGibbsIntegral
            (fun _ : Fin r ↦ gaussianReal 0 1) m'
            (fun v ↦ (u + ∑ i, a i * Fin.cons (α := fun _ ↦ ℝ) z₀ v i) ^ 2 / (2 * θ₀))
            (fun v ↦ (u + ∑ i, a i * Fin.cons (α := fun _ ↦ ℝ) z₀ v i) ^ 4)) =
          fun z₀ ↦ c.1 * (u + a 0 * z₀) ^ 4 + c.2.1 * (u + a 0 * z₀) ^ 2 + c.2.2
          from funext hrew]
        have hcomp : ∫ z₀ : ℝ, (c.1 * (u + a 0 * z₀) ^ 4 + c.2.1 * (u + a 0 * z₀) ^ 2 + c.2.2)
            ∂(gaussianReal μ₀ v₀) =
            ∫ w : ℝ, (c.1 * (u * (Θr / Θs) + a 0 * w) ^ 4 +
              c.2.1 * (u * (Θr / Θs) + a 0 * w) ^ 2 + c.2.2) ∂(gaussianReal 0 v₀) := by
          rw [← hmap, integral_map (by fun_prop) (by fun_prop)]
          congr 1; ext w; simp only [hshift_fn]
        rw [hcomp]; simp_rw [hpoly_w]
        rw [integral_add hk3 ((hmem 3).const_mul _), integral_add hk2 ((hmem 2).const_mul _),
          integral_add hk1 ((hmem 1).const_mul _), integral_add (integrable_const _)
            ((hmem 0).const_mul _), integral_const, probReal_univ, one_smul, integral_const_mul,
          integral_const_mul, integral_const_mul, integral_const_mul]
        have hm1 : ∫ w : ℝ, w ^ 1 ∂(gaussianReal 0 v₀) = 0 := by simp
        have hm2 : ∫ w : ℝ, w ^ 2 ∂(gaussianReal 0 v₀) = (v₀ : ℝ) := by
          simpa using TauCeti.Probability.integral_sq_gaussianReal 0 v₀
        have hm3 : ∫ w : ℝ, w ^ 3 ∂(gaussianReal 0 v₀) = 0 := by
          rw [show (fun w : ℝ ↦ w ^ 3) =
              fun w ↦ (id w - ∫ y, id y ∂(gaussianReal 0 v₀)) ^ (2 * 1 + 1) from by
            ext w; simp [integral_id_gaussianReal]]
          exact TauCeti.Probability.centralMoment_id_two_mul_add_one_gaussianReal 0 v₀ 1
        have hm4 : ∫ w : ℝ, w ^ 4 ∂(gaussianReal 0 v₀) = 3 * (v₀ : ℝ) ^ 2 := by
          simpa using TauCeti.Probability.integral_sub_pow_four_gaussianReal 0 v₀
        rw [hm1, hm2, hm3, hm4, show (v₀ : ℝ) = Θr / Θs from rfl, parisiGibbsFourCoeffs]
        dsimp only [c, k0, k1, k2, k3, k4, Θr, Θs, a', m']; ring

end GaussianGibbs

end ProbabilityTheory
