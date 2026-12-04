module

public import PaperLib.Probability.EastModel.BoundaryReplay

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.Normed.Operator.Exponential
import TauCeti.Probability.Renewal.Exponential.Basic

/-!
# Feynman–Kac Semigroup Representation for Exterior-Conditioned East Dynamics

Proves the exact identification of the finite-volume interior Feynman–Kac functional
`eastInteriorFK` with the matrix exponential semigroup `eastBoundaryFKSemigroup` on any
constant-boundary interval, and extends this via Markov restart to the finite composition
factorization along any piecewise-constant external boundary trajectory `eastPiecewiseExt pieces`.

## Main declarations

* `ProbabilityTheory.eastInteriorFK_const_eq_eastBoundaryFKSemigroup`: exact Feynman–Kac
  semigroup identity `eastInteriorFK Λ (fun _ ↦ ext₀) p V t h =
  eastBoundaryFKSemigroup Λ ext₀ p V t h`.
* `ProbabilityTheory.eastPiecewiseExt`: recursive piecewise-constant external boundary trajectory
  indexed by a list of `(duration, boundary_config)` segments.
* `ProbabilityTheory.eastInteriorFK_piecewise_eq_foldr`: exact factorization of `eastInteriorFK`
  along `eastPiecewiseExt pieces` into `pieces.foldr (eastBoundaryFKSemigroup ...)` for nonnegative
  segment durations.
-/

@[expose] public section
noncomputable section

namespace ProbabilityTheory

open Filter MeasureTheory TauCeti.Probability
open scoped ENNReal NNReal Topology

section FeynmanKacRepresentation

variable {d : ℕ}

private def eastFKIntegrand (Λ : Finset (Fin d → ℤ)) (ext : ℝ → (Fin d → ℤ) → Bool)
    (V : (↥Λ → Bool) → ℝ) (t : ℝ) (h : (↥Λ → Bool) → ℝ) (σ : ↥Λ → Bool)
    (ω_in : EastSample ↥Λ) : ℝ :=
  Real.exp (- ∫ s in Set.Ioc 0 t, V (eastInteriorReplay Λ ext σ ω_in s)) *
    h (eastInteriorReplay Λ ext σ ω_in t)

private def finSupBound {α : Type*} [Fintype α] (f : α → ℝ) : ℝ := ∑ a : α, |f a|

private theorem abs_le_finSupBound {α : Type*} [Fintype α] (f : α → ℝ) (a : α) :
    |f a| ≤ finSupBound f :=
  Finset.single_le_sum (f := fun x ↦ |f x|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ a)

private theorem finSupBound_nonneg {α : Type*} [Fintype α] (f : α → ℝ) : 0 ≤ finSupBound f :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

private theorem abs_setIntegral_potential_le (Λ : Finset (Fin d → ℤ))
    (ext : ℝ → (Fin d → ℤ) → Bool) (V : (↥Λ → Bool) → ℝ) (σ : ↥Λ → Bool)
    (ω_in : EastSample ↥Λ) {t : ℝ} (ht : 0 ≤ t) :
    |∫ s in Set.Ioc 0 t, V (eastInteriorReplay Λ ext σ ω_in s)| ≤ t * finSupBound V := by
  have hle := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Set.Ioc 0 t)
    (f := fun s ↦ V (eastInteriorReplay Λ ext σ ω_in s)) (C := finSupBound V)
    measure_Ioc_lt_top fun s _ ↦ by
      simpa only [Real.norm_eq_abs] using abs_le_finSupBound V _
  rw [Real.norm_eq_abs, Real.volume_real_Ioc_of_le ht, sub_zero, mul_comm] at hle
  exact hle

private theorem abs_eastFKIntegrand_le (Λ : Finset (Fin d → ℤ)) (ext : ℝ → (Fin d → ℤ) → Bool)
    (V : (↥Λ → Bool) → ℝ) {t : ℝ} (ht : 0 ≤ t) (h : (↥Λ → Bool) → ℝ) (σ : ↥Λ → Bool)
    (ω_in : EastSample ↥Λ) :
    |eastFKIntegrand Λ ext V t h σ ω_in| ≤ Real.exp (t * finSupBound V) * finSupBound h := by
  rw [eastFKIntegrand, abs_mul, abs_of_pos (Real.exp_pos _)]
  refine mul_le_mul (Real.exp_le_exp.mpr ?_) (abs_le_finSupBound h _) (abs_nonneg _)
    (Real.exp_nonneg _)
  have h1 := abs_setIntegral_potential_le Λ ext V σ ω_in ht
  linarith [(abs_le.mp h1).1]

private theorem measurable_eastFKIntegrand_const (Λ : Finset (Fin d → ℤ))
    (ext₀ : (Fin d → ℤ) → Bool) (V : (↥Λ → Bool) → ℝ) (t : ℝ) (h : (↥Λ → Bool) → ℝ)
    (σ : ↥Λ → Bool) :
    Measurable (eastFKIntegrand Λ (fun _ ↦ ext₀) V t h σ) := by
  have hjoint := measurable_eastInteriorReplay_const_joint Λ ext₀ σ
  have hV_joint : Measurable (Function.uncurry fun s ω_in ↦
      V (eastInteriorReplay Λ (fun _ ↦ ext₀) σ ω_in s)) :=
    (measurable_of_countable V).comp hjoint
  have hint_m : Measurable (fun ω_in : EastSample ↥Λ ↦
      ∫ s in Set.Ioc 0 t, V (eastInteriorReplay Λ (fun _ ↦ ext₀) σ ω_in s)) :=
    (hV_joint.stronglyMeasurable.integral_prod_left
      (μ := volume.restrict (Set.Ioc 0 t))).measurable
  have hrep_m : Measurable (fun ω_in : EastSample ↥Λ ↦
      eastInteriorReplay Λ (fun _ ↦ ext₀) σ ω_in t) :=
    hjoint.comp (measurable_const.prodMk measurable_id)
  exact (Real.continuous_exp.measurable.comp hint_m.neg).mul
    ((measurable_of_countable h).comp hrep_m)

private theorem integrable_eastFKIntegrand_const (Λ : Finset (Fin d → ℤ))
    (ext₀ : (Fin d → ℤ) → Bool) (p : unitInterval) (V : (↥Λ → Bool) → ℝ) {t : ℝ} (ht : 0 ≤ t)
    (h : (↥Λ → Bool) → ℝ) (σ : ↥Λ → Bool) :
    Integrable (eastFKIntegrand Λ (fun _ ↦ ext₀) V t h σ) (eastGraphicalMeasure ↥Λ p) :=
  Integrable.of_bound (measurable_eastFKIntegrand_const Λ ext₀ V t h σ).aestronglyMeasurable
    (Real.exp (t * finSupBound V) * finSupBound h)
    (ae_of_all _ fun ω_in ↦ by
      rw [Real.norm_eq_abs]; exact abs_eastFKIntegrand_le Λ _ V ht h σ ω_in)

private theorem integrableOn_potential_const (Λ : Finset (Fin d → ℤ))
    (ext₀ : (Fin d → ℤ) → Bool) (V : (↥Λ → Bool) → ℝ) (σ : ↥Λ → Bool)
    (ω_in : EastSample ↥Λ) (t : ℝ) :
    IntegrableOn (fun s ↦ V (eastInteriorReplay Λ (fun _ ↦ ext₀) σ ω_in s)) (Set.Ioc 0 t) := by
  have hm : Measurable (fun s : ℝ ↦ V (eastInteriorReplay Λ (fun _ ↦ ext₀) σ ω_in s)) :=
    (measurable_of_countable V).comp
      ((measurable_eastInteriorReplay_const_joint Λ ext₀ σ).comp
        (measurable_id.prodMk measurable_const))
  exact Integrable.of_bound (μ := volume.restrict (Set.Ioc 0 t)) hm.aestronglyMeasurable
    (finSupBound V) (ae_of_all _ fun s ↦ by
      rw [Real.norm_eq_abs]; exact abs_le_finSupBound V _)

private theorem eastInteriorFK_path_split {Λ : Finset (Fin d → ℤ)}
    {ext : ℝ → (Fin d → ℤ) → Bool} {ext₀ : (Fin d → ℤ) → Bool} (p : unitInterval)
    (V : (↥Λ → Bool) → ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : (↥Λ → Bool) → ℝ)
    (hpref_ext : ∀ s, 0 < s → s ≤ a → ∀ y ∉ Λ, ext s y = ext₀ y)
    (hfut_int : ∀ σ', ∀ᵐ ω_in ∂eastGraphicalMeasure ↥Λ p,
      IntegrableOn (fun r ↦ V (eastInteriorReplay Λ (fun r' ↦ ext (a + r')) σ' ω_in r))
        (Set.Ioc 0 b))
    (σ : ↥Λ → Bool) :
    ∀ᵐ ω_in ∂eastGraphicalMeasure ↥Λ p,
      IntegrableOn (fun s ↦ V (eastInteriorReplay Λ ext σ ω_in s)) (Set.Ioc 0 (a + b)) ∧
      eastFKIntegrand Λ ext V (a + b) h σ ω_in =
        ∑ σ' : ↥Λ → Bool,
          (if eastInteriorReplay Λ (fun _ ↦ ext₀) σ (eastRegionTrunc (Real.toNNReal a) ω_in) a = σ'
          then
            Real.exp (- ∫ s in Set.Ioc 0 a,
              V (eastInteriorReplay Λ (fun _ ↦ ext₀) σ (eastRegionTrunc (Real.toNNReal a) ω_in) s))
          else 0) *
          eastFKIntegrand Λ (fun r ↦ ext (a + r)) V b h σ'
            (eastRegionFuture (Real.toNNReal a) ω_in) := by
  let aNN : ℝ≥0 := Real.toNNReal a
  have haNN : (aNN : ℝ) = a := Real.coe_toNNReal a ha
  set μ := eastGraphicalMeasure ↥Λ p
  have hfut_mp := (indepFun_and_measurePreserving_eastRegionRestart (V := ↥Λ) aNN p).2
  have hrep_pref (ω_in : EastSample ↥Λ) {u : ℝ} (hu : u ≤ a) :
      eastInteriorReplay Λ ext σ ω_in u = eastInteriorReplay Λ (fun _ ↦ ext₀) σ ω_in u := by
    funext x
    rw [eastInteriorReplay_eq_eastReplayWithExt (ext₂ := fun _ ↦ ext₀) (σ := σ)
        (η := eastPatchConfig Λ σ (fun _ ↦ false)) (ω := eastExtendSample Λ ω_in)
        (fun y ↦ eastPatchConfig_of_mem Λ σ _ y.2)
        (fun y ↦ eastExtendSample_fst_of_mem Λ ω_in y.2)
        (fun y ↦ eastExtendSample_snd_of_mem Λ ω_in y.2)
        (fun s hs1 hs2 y hy ↦ hpref_ext s hs1 (hs2.trans hu) y hy) x]
    rfl
  have hfut_int_ae : ∀ᵐ ω_in ∂μ, ∀ σ' : ↥Λ → Bool,
      IntegrableOn (fun r ↦ V (eastInteriorReplay Λ (fun r' ↦ ext (a + r')) σ'
        (eastRegionFuture aNN ω_in) r)) (Set.Ioc 0 b) :=
    ae_all_iff.mpr fun σ' ↦ hfut_mp.quasiMeasurePreserving.ae (hfut_int σ')
  filter_upwards [ae_isGoodInteriorSample Λ p, hfut_int_ae] with ω_in hg hfi
  let σa := eastInteriorReplay Λ ext σ ω_in a
  have hσa_eq : σa = eastInteriorReplay Λ (fun _ ↦ ext₀) σ (eastRegionTrunc aNN ω_in) a := by
    rw [show σa = eastInteriorReplay Λ ext σ ω_in a from rfl, hrep_pref ω_in le_rfl,
      ← eastInteriorReplay_trunc_eq (fun _ ↦ ext₀) σ hg aNN haNN.ge]
  have hint1 : IntegrableOn (fun s ↦ V (eastInteriorReplay Λ ext σ ω_in s)) (Set.Ioc 0 a) := by
    refine (integrableOn_potential_const Λ ext₀ V σ ω_in a).congr_fun (fun s hs ↦ ?_)
      measurableSet_Ioc
    rw [hrep_pref ω_in hs.2]
  have hshift_eq : Set.EqOn (fun s ↦ V (eastInteriorReplay Λ ext σ ω_in s))
      (fun s ↦ V (eastInteriorReplay Λ (fun r' ↦ ext (a + r')) σa
        (eastRegionFuture aNN ω_in) (s - a))) (Set.Ioc a (a + b)) := by
    intro s hs
    have hsub : 0 ≤ s - a := sub_nonneg.mpr hs.1.le
    have hadd := eastInteriorReplay_add_eq ext σ hg aNN hsub
    rw [haNN, add_sub_cancel] at hadd
    dsimp only
    rw [hadd]
  have hint2 : IntegrableOn (fun s ↦ V (eastInteriorReplay Λ ext σ ω_in s))
      (Set.Ioc a (a + b)) := by
    have hcomp : IntegrableOn (fun s ↦ V (eastInteriorReplay Λ (fun r' ↦ ext (a + r')) σa
        (eastRegionFuture aNN ω_in) (s - a))) (Set.Ioc a (a + b)) := by
      have hpre : (fun s : ℝ ↦ s - a) ⁻¹' Set.Ioc 0 b = Set.Ioc a (a + b) := by
        ext s; simp only [Set.mem_preimage, Set.mem_Ioc]
        constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
      rw [← hpre]
      exact ((measurePreserving_sub_right volume a).integrableOn_comp_preimage
        (MeasurableEquiv.subRight a).measurableEmbedding).mpr (hfi σa)
    exact hcomp.congr_fun (fun s hs ↦ (hshift_eq hs).symm) measurableSet_Ioc
  have hunion : Set.Ioc 0 (a + b) = Set.Ioc 0 a ∪ Set.Ioc a (a + b) :=
    (Set.Ioc_union_Ioc_eq_Ioc ha (le_add_of_nonneg_right hb)).symm
  have hint_ab : IntegrableOn (fun s ↦ V (eastInteriorReplay Λ ext σ ω_in s))
      (Set.Ioc 0 (a + b)) := by
    rw [hunion]; exact hint1.union hint2
  refine ⟨hint_ab, ?_⟩
  have hI_split : ∫ s in Set.Ioc 0 (a + b), V (eastInteriorReplay Λ ext σ ω_in s) =
      (∫ s in Set.Ioc 0 a, V (eastInteriorReplay Λ (fun _ ↦ ext₀) σ
        (eastRegionTrunc aNN ω_in) s)) +
      ∫ r in Set.Ioc 0 b, V (eastInteriorReplay Λ (fun r' ↦ ext (a + r')) σa
        (eastRegionFuture aNN ω_in) r) := by
    rw [hunion,
      setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc hint1 hint2]
    congr 1
    · refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
      rw [hrep_pref ω_in hs.2,
        ← eastInteriorReplay_trunc_eq (fun _ ↦ ext₀) σ hg aNN (hs.2.trans haNN.ge)]
    · rw [setIntegral_congr_fun measurableSet_Ioc hshift_eq,
        ← intervalIntegral.integral_of_le (le_add_of_nonneg_right hb),
        intervalIntegral.integral_comp_sub_right
          (fun r ↦ V (eastInteriorReplay Λ (fun r' ↦ ext (a + r')) σa
            (eastRegionFuture aNN ω_in) r)) a,
        sub_self, add_sub_cancel_left, intervalIntegral.integral_of_le hb]
  have hrep_ab : eastInteriorReplay Λ ext σ ω_in (a + b) =
      eastInteriorReplay Λ (fun r' ↦ ext (a + r')) σa (eastRegionFuture aNN ω_in) b := by
    simpa only [haNN] using eastInteriorReplay_add_eq ext σ hg aNN hb
  rw [eastFKIntegrand, hI_split, hrep_ab, neg_add, Real.exp_add, mul_assoc]
  dsimp only [aNN] at hσa_eq ⊢
  rw [Finset.sum_eq_single σa
    (fun σ' _ hne ↦ by rw [← hσa_eq, ite_eq_right hne.symm, zero_mul])
    (fun h ↦ (h (Finset.mem_univ _)).elim)]
  rw [← hσa_eq, ite_eq_left rfl]
  rfl

private theorem eastInteriorFK_add_step {Λ : Finset (Fin d → ℤ)}
    {ext : ℝ → (Fin d → ℤ) → Bool} {ext₀ : (Fin d → ℤ) → Bool} (p : unitInterval)
    (V : (↥Λ → Bool) → ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : (↥Λ → Bool) → ℝ)
    (hpref_ext : ∀ s, 0 < s → s ≤ a → ∀ y ∉ Λ, ext s y = ext₀ y)
    (hfut_meas : ∀ σ', AEStronglyMeasurable
      (eastFKIntegrand Λ (fun r ↦ ext (a + r)) V b h σ') (eastGraphicalMeasure ↥Λ p))
    (hfut_int : ∀ σ', ∀ᵐ ω_in ∂eastGraphicalMeasure ↥Λ p,
      IntegrableOn (fun r ↦ V (eastInteriorReplay Λ (fun r' ↦ ext (a + r')) σ' ω_in r))
        (Set.Ioc 0 b)) :
    (∀ σ, AEStronglyMeasurable (eastFKIntegrand Λ ext V (a + b) h σ)
      (eastGraphicalMeasure ↥Λ p)) ∧
    (∀ σ, ∀ᵐ ω_in ∂eastGraphicalMeasure ↥Λ p,
      IntegrableOn (fun s ↦ V (eastInteriorReplay Λ ext σ ω_in s)) (Set.Ioc 0 (a + b))) ∧
    eastInteriorFK Λ ext p V (a + b) h =
      eastInteriorFK Λ (fun _ ↦ ext₀) p V a
        (eastInteriorFK Λ (fun r ↦ ext (a + r)) p V b h) := by
  let aNN : ℝ≥0 := Real.toNNReal a
  have haNN : (aNN : ℝ) = a := Real.coe_toNNReal a ha
  set μ := eastGraphicalMeasure ↥Λ p
  obtain ⟨hind, hfut_mp⟩ := indepFun_and_measurePreserving_eastRegionRestart (V := ↥Λ) aNN p
  have hpath (σ : ↥Λ → Bool) :=
    eastInteriorFK_path_split p V ha hb h hpref_ext hfut_int σ
  let prefFn (σ σ' : ↥Λ → Bool) (ω_in : EastSample ↥Λ) : ℝ :=
    if eastInteriorReplay Λ (fun _ ↦ ext₀) σ ω_in a = σ' then
      Real.exp (- ∫ s in Set.Ioc 0 a, V (eastInteriorReplay Λ (fun _ ↦ ext₀) σ ω_in s))
    else 0
  have hmeas_pref_fn (σ σ' : ↥Λ → Bool) : Measurable (prefFn σ σ') := by
    have h1 : Measurable (fun ω_in : EastSample ↥Λ ↦
        eastInteriorReplay Λ (fun _ ↦ ext₀) σ ω_in a) :=
      (measurable_eastInteriorReplay_const_joint Λ ext₀ σ).comp
        (measurable_const.prodMk measurable_id)
    have h2 : Measurable (fun ω_in : EastSample ↥Λ ↦
        Real.exp (- ∫ s in Set.Ioc 0 a, V (eastInteriorReplay Λ (fun _ ↦ ext₀) σ ω_in s))) := by
      have hV : Measurable (Function.uncurry fun s ω_in ↦
          V (eastInteriorReplay Λ (fun _ ↦ ext₀) σ ω_in s)) :=
        (measurable_of_countable V).comp (measurable_eastInteriorReplay_const_joint Λ ext₀ σ)
      exact Real.continuous_exp.measurable.comp
        ((hV.stronglyMeasurable.integral_prod_left
          (μ := volume.restrict (Set.Ioc 0 a))).measurable.neg)
    exact Measurable.ite (h1 (measurableSet_singleton σ')) h2 measurable_const
  refine ⟨fun σ ↦ ?_, fun σ ↦ (hpath σ).mono fun _ h ↦ h.1, ?_⟩
  · refine AEStronglyMeasurable.congr ?_ ((hpath σ).mono fun _ h ↦ h.2.symm)
    refine Finset.aestronglyMeasurable_fun_sum _ fun σ' _ ↦ ?_
    exact ((hmeas_pref_fn σ σ').comp (measurable_eastRegionTrunc aNN)).aestronglyMeasurable.mul
      ((hfut_meas σ').comp_measurePreserving hfut_mp)
  · funext σ
    rw [eastInteriorFK_def]
    change ∫ ω_in, eastFKIntegrand Λ ext V (a + b) h σ ω_in ∂μ = _
    rw [integral_congr_ae ((hpath σ).mono fun _ h ↦ h.2)]
    have hint_term (σ' : ↥Λ → Bool) :
        Integrable (fun ω_in ↦ prefFn σ σ' (eastRegionTrunc aNN ω_in) *
          eastFKIntegrand Λ (fun r ↦ ext (a + r)) V b h σ' (eastRegionFuture aNN ω_in)) μ := by
      refine Integrable.of_bound
        (((hmeas_pref_fn σ σ').comp (measurable_eastRegionTrunc aNN)).aestronglyMeasurable.mul
          ((hfut_meas σ').comp_measurePreserving hfut_mp))
        (Real.exp (a * finSupBound V) * (Real.exp (b * finSupBound V) * finSupBound h))
        (ae_of_all _ fun ω_in ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul]
      refine mul_le_mul ?_ (abs_eastFKIntegrand_le Λ _ V hb h σ' _) (abs_nonneg _)
        (Real.exp_nonneg _)
      dsimp only [prefFn]
      split_ifs
      · rw [abs_of_pos (Real.exp_pos _)]
        have h1 := abs_setIntegral_potential_le Λ (fun _ ↦ ext₀) V σ (eastRegionTrunc aNN ω_in) ha
        exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp h1).1])
      · simp [Real.exp_nonneg]
    rw [MeasureTheory.integral_finsetSum _ fun σ' _ ↦ hint_term σ']
    have hfactor (σ' : ↥Λ → Bool) :
        ∫ ω_in, prefFn σ σ' (eastRegionTrunc aNN ω_in) *
          eastFKIntegrand Λ (fun r ↦ ext (a + r)) V b h σ' (eastRegionFuture aNN ω_in) ∂μ =
        (∫ ω_in, prefFn σ σ' ω_in ∂μ) *
        eastInteriorFK Λ (fun r ↦ ext (a + r)) p V b h σ' := by
      let g₂ := (hfut_meas σ').mk (eastFKIntegrand Λ (fun r ↦ ext (a + r)) V b h σ')
      have hg₂_eq : eastFKIntegrand Λ (fun r ↦ ext (a + r)) V b h σ' =ᵐ[μ] g₂ :=
        (hfut_meas σ').ae_eq_mk
      have hg₂_meas : Measurable g₂ := (hfut_meas σ').stronglyMeasurable_mk.measurable
      have hmul_ae : (fun ω_in ↦ prefFn σ σ' (eastRegionTrunc aNN ω_in) *
          eastFKIntegrand Λ (fun r ↦ ext (a + r)) V b h σ' (eastRegionFuture aNN ω_in)) =ᵐ[μ]
          fun ω_in ↦ prefFn σ σ' (eastRegionTrunc aNN ω_in) * g₂ (eastRegionFuture aNN ω_in) :=
        (hfut_mp.quasiMeasurePreserving.ae hg₂_eq).mono fun ω_in hEq ↦ by
          dsimp only; rw [hEq]
      rw [integral_congr_ae hmul_ae]
      have hind' := hind.comp (hmeas_pref_fn σ σ') hg₂_meas
      have hprod_mul := hind'.integral_fun_mul_eq_mul_integral
        ((hmeas_pref_fn σ σ').comp (measurable_eastRegionTrunc aNN)).aestronglyMeasurable
        (hg₂_meas.comp (measurable_eastRegionFuture aNN)).aestronglyMeasurable
      have hfut_int_eq : ∫ ω_in, g₂ (eastRegionFuture aNN ω_in) ∂μ = ∫ ω_in, g₂ ω_in ∂μ := by
        rw [← integral_map hfut_mp.measurable.aemeasurable hg₂_meas.aestronglyMeasurable,
          hfut_mp.map_eq]
      change ∫ ω_in, ((prefFn σ σ' ∘ eastRegionTrunc aNN) ω_in *
          (g₂ ∘ eastRegionFuture aNN) ω_in) ∂μ = _
      rw [hprod_mul]
      change (∫ ω_in, prefFn σ σ' (eastRegionTrunc aNN ω_in) ∂μ) *
          (∫ ω_in, g₂ (eastRegionFuture aNN ω_in) ∂μ) = _
      rw [hfut_int_eq, ← integral_congr_ae hg₂_eq]
      congr 1
      refine integral_congr_ae ((ae_isGoodInteriorSample Λ p).mono fun ω_in hg ↦ ?_)
      dsimp only [prefFn]
      have h1 := eastInteriorReplay_trunc_eq (fun _ ↦ ext₀) σ hg aNN haNN.ge
      rw [h1]
      split_ifs
      · congr 2
        exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
          rw [eastInteriorReplay_trunc_eq (fun _ ↦ ext₀) σ hg aNN (hs.2.trans haNN.ge)]
      · rfl
    simp_rw [hfactor]
    rw [eastInteriorFK_def]
    have hsum_in :
        ∑ σ' : ↥Λ → Bool,
          (∫ ω_in, prefFn σ σ' ω_in ∂μ) * eastInteriorFK Λ (fun r ↦ ext (a + r)) p V b h σ' =
        ∑ σ' : ↥Λ → Bool,
          ∫ ω_in, prefFn σ σ' ω_in * eastInteriorFK Λ (fun r ↦ ext (a + r)) p V b h σ' ∂μ :=
      Finset.sum_congr rfl fun σ' _ ↦ (integral_mul_const _ _).symm
    have hint_pref (σ' : ↥Λ → Bool) :
        Integrable (fun ω_in ↦
          prefFn σ σ' ω_in * eastInteriorFK Λ (fun r ↦ ext (a + r)) p V b h σ') μ := by
      refine (Integrable.of_bound (hmeas_pref_fn σ σ').aestronglyMeasurable
        (Real.exp (a * finSupBound V)) (ae_of_all _ fun ω_in ↦ ?_)).mul_const _
      rw [Real.norm_eq_abs]; dsimp only [prefFn]
      split_ifs
      · rw [abs_of_pos (Real.exp_pos _)]
        have h1 := abs_setIntegral_potential_le Λ (fun _ ↦ ext₀) V σ ω_in ha
        exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp h1).1])
      · simp [Real.exp_nonneg]
    rw [hsum_in, ← MeasureTheory.integral_finsetSum _ fun σ' _ ↦ hint_pref σ']
    refine integral_congr_ae (ae_of_all _ fun ω_in ↦ ?_)
    dsimp only [prefFn]
    rw [Finset.sum_eq_single (eastInteriorReplay Λ (fun _ ↦ ext₀) σ ω_in a)
      (fun σ' _ hne ↦ by simp [hne.symm]) (fun h ↦ (h (Finset.mem_univ _)).elim)]
    simp only [↓reduceIte]

private theorem eastInteriorFK_const_add (Λ : Finset (Fin d → ℤ))
    (ext₀ : (Fin d → ℤ) → Bool) (p : unitInterval) (V : (↥Λ → Bool) → ℝ)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : (↥Λ → Bool) → ℝ) :
    eastInteriorFK Λ (fun _ ↦ ext₀) p V (a + b) h =
      eastInteriorFK Λ (fun _ ↦ ext₀) p V a (eastInteriorFK Λ (fun _ ↦ ext₀) p V b h) :=
  (eastInteriorFK_add_step (Λ := Λ) (ext := fun _ ↦ ext₀) (ext₀ := ext₀) p V ha hb h
    (fun _ _ _ _ _ ↦ rfl)
    (fun σ' ↦ (measurable_eastFKIntegrand_const Λ ext₀ V b h σ').aestronglyMeasurable)
    (fun σ' ↦ ae_of_all _ fun ω_in ↦ integrableOn_potential_const Λ ext₀ V σ' ω_in b)).2.2

private theorem hasDerivWithinAt_eastInteriorFK_const_zero (Λ : Finset (Fin d → ℤ))
    (ext₀ : (Fin d → ℤ) → Bool) (p : unitInterval) (V : (↥Λ → Bool) → ℝ)
    (h : (↥Λ → Bool) → ℝ) :
    HasDerivWithinAt (fun t ↦ eastInteriorFK Λ (fun _ ↦ ext₀) p V t h)
      (eastBoundaryFKCLM Λ ext₀ p V h) (Set.Ici 0) 0 := by
  rw [hasDerivWithinAt_pi]
  intro σ
  set μ := eastGraphicalMeasure ↥Λ p
  set c : ℝ := (Λ.card : ℝ)
  set MV : ℝ := finSupBound V
  set Mh : ℝ := finSupBound h
  let stepSpin (x : ↥Λ) (b : Bool) : ↥Λ → Bool :=
    if eastBoundaryFac Λ ext₀ x σ = 1 then setCoord σ x b else σ
  have hstep_exp (x : ↥Λ) :
      ∫ ω_in, h (stepSpin x (ω_in.2 x 0)) ∂μ =
        h σ + eastBoundaryFac Λ ext₀ x σ *
          ((p : ℝ) * h (setCoord σ x true) + (1 - (p : ℝ)) * h (setCoord σ x false) - h σ) := by
    have hmp : MeasurePreserving (fun ω_in : EastSample ↥Λ ↦ eastProposedSpin ω_in x 0)
        μ (bernoulliMeasure true false p) :=
      ⟨measurable_eastProposedSpin x 0, map_eastProposedSpin_eq_bernoulliMeasure ↥Λ p x 0⟩
    have hint : ∫ ω_in, h (stepSpin x (eastProposedSpin ω_in x 0)) ∂μ =
        ∫ b, h (stepSpin x b) ∂bernoulliMeasure true false p := by
      rw [← hmp.map_eq,
        integral_map hmp.measurable.aemeasurable
          (measurable_of_countable (fun b ↦ h (stepSpin x b))).aestronglyMeasurable]
    rw [integral_bernoulliMeasure] at hint
    change ∫ ω_in, h (stepSpin x (eastProposedSpin ω_in x 0)) ∂μ = _
    rw [hint]
    rw [eastBoundaryFac_def]
    split_ifs with hf
    · simp only [stepSpin, eastBoundaryFac_def, hf, ↓reduceIte, one_mul]; ring
    · simp only [stepSpin, eastBoundaryFac_def, hf, ↓reduceIte, zero_ne_one, zero_mul, add_zero]
      ring
  have hsum_step :
      ∑ x : ↥Λ, ∫ ω_in, h (stepSpin x (ω_in.2 x 0)) ∂μ =
        c * h σ + eastBoundaryGenerator Λ ext₀ p h σ := by
    simp_rw [hstep_exp, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_coe, nsmul_eq_mul, eastBoundaryGenerator_apply, c]
  have hbound : ∀ t : ℝ, 0 < t →
      |(eastInteriorFK Λ (fun _ ↦ ext₀) p V t h σ - h σ) / t -
        eastBoundaryFKCLM Λ ext₀ p V h σ| ≤
        |((Real.exp (-(c + V σ) * t) - 1) / t - (-(c + V σ))) * h σ| +
        |(Real.exp (-c * t) - 1) * (c * h σ + eastBoundaryGenerator Λ ext₀ p h σ)| +
        c * Real.exp (-c * t) * (Real.exp (t * MV) - 1) * Mh +
        ((1 - Real.exp (-c * t) - c * t * Real.exp (-c * t)) / t) *
          Real.exp (t * MV) * Mh := by
    intro t ht
    let tNN : ℝ≥0 := Real.toNNReal t
    have htNN : (tNN : ℝ) = t := Real.coe_toNNReal t ht.le
    let A0 : Set (↥Λ → ℕ → ℝ) := Set.univ.pi fun _ : ↥Λ ↦
      {w : ℕ → ℝ | renewalCountNat eastStreamGap tNN w = 0}
    let A1 (x : ↥Λ) : Set (↥Λ → ℕ → ℝ) := Set.univ.pi fun y : ↥Λ ↦
      {w : ℕ → ℝ | renewalCountNat eastStreamGap tNN w = if y = x then 1 else 0}
    have hA0_m : MeasurableSet A0 := MeasurableSet.univ_pi fun _ ↦
      (measurable_renewalCountNat measurable_eastStreamGap tNN) (measurableSet_singleton 0)
    have hA1_m (x : ↥Λ) : MeasurableSet (A1 x) := MeasurableSet.univ_pi fun y ↦
      (measurable_renewalCountNat measurable_eastStreamGap tNN) (measurableSet_singleton _)
    let E0 : Set (EastSample ↥Λ) := Prod.fst ⁻¹' A0
    let E1 (x : ↥Λ) : Set (EastSample ↥Λ) := Prod.fst ⁻¹' A1 x
    let E1U : Set (EastSample ↥Λ) := ⋃ x ∈ (Finset.univ : Finset ↥Λ), E1 x
    let E2 : Set (EastSample ↥Λ) := (E0 ∪ E1U)ᶜ
    have hE0_m : MeasurableSet E0 := measurable_fst hA0_m
    have hE1_m (x : ↥Λ) : MeasurableSet (E1 x) := measurable_fst (hA1_m x)
    have hE1U_m : MeasurableSet E1U := Finset.measurableSet_biUnion _ fun x _ ↦ hE1_m x
    have hdisj_01 : Disjoint E0 E1U := Set.disjoint_left.mpr fun ω h0 h1 ↦ by
      simp only [E1U, Set.mem_iUnion, Finset.mem_univ, exists_prop] at h1
      rcases h1 with ⟨x, _, hx⟩
      have h0x := h0 x (Set.mem_univ x)
      have h1x := hx x (Set.mem_univ x)
      simp only [Set.mem_ofPred_eq, ↓reduceIte] at h0x h1x
      omega
    have hdisj_1 : Set.PairwiseDisjoint (Finset.univ : Finset ↥Λ) E1 := fun x _ y _ hxy ↦
      Set.disjoint_left.mpr fun ω hx hy ↦ by
        have h1 := hx x (Set.mem_univ x)
        have h2 := hy x (Set.mem_univ x)
        simp only [Set.mem_ofPred_eq, ↓reduceIte, hxy] at h1 h2
        omega
    have hprob0 : (eastClockMeasure ↥Λ).real A0 = Real.exp (-c * t) := by
      have hm_eq : eastClockMeasure ↥Λ A0 =
          ∏ _x : ↥Λ, eastClockStreamMeasure {w | renewalCountNat eastStreamGap tNN w = 0} := by
        rw [eastClockMeasure_def]
        simpa only [Finset.coe_univ] using
          Measure.infinitePi_pi (fun _ : ↥Λ ↦ eastClockStreamMeasure)
            (s := Finset.univ) (t := fun _ ↦ {w | renewalCountNat eastStreamGap tNN w = 0})
            fun _ _ ↦ (measurable_renewalCountNat measurable_eastStreamGap tNN)
              (measurableSet_singleton 0)
      rw [measureReal_def, hm_eq, ENNReal.toReal_prod]
      have h1 :
          (eastClockStreamMeasure {w | renewalCountNat eastStreamGap tNN w = 0}).toReal =
            Real.exp (-t) := by
        rw [← measureReal_def,
          measureReal_renewalCountNat_eq_of_expMeasure
            iIndepFun_eastStreamGap hasLaw_eastStreamGap tNN 0]
        simp only [NNReal.coe_one, one_mul, htNN, pow_zero, mul_one, Nat.factorial_zero,
          Nat.cast_one, div_one]
      simp_rw [h1, Finset.prod_const, Finset.card_univ, Fintype.card_coe, ← Real.exp_nat_mul]
      dsimp only [c]; ring_nf
    have hprob1 (x : ↥Λ) : (eastClockMeasure ↥Λ).real (A1 x) = t * Real.exp (-c * t) := by
      have hm_eq : eastClockMeasure ↥Λ (A1 x) =
          ∏ y : ↥Λ, eastClockStreamMeasure
            {w | renewalCountNat eastStreamGap tNN w = if y = x then 1 else 0} := by
        rw [eastClockMeasure_def]
        simpa only [Finset.coe_univ] using
          Measure.infinitePi_pi (fun _ : ↥Λ ↦ eastClockStreamMeasure)
            (s := Finset.univ)
            (t := fun y ↦ {w | renewalCountNat eastStreamGap tNN w = if y = x then 1 else 0})
            fun _ _ ↦ (measurable_renewalCountNat measurable_eastStreamGap tNN)
              (measurableSet_singleton _)
      rw [measureReal_def, hm_eq, ENNReal.toReal_prod,
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ x)]
      have hx1 : (eastClockStreamMeasure {w | renewalCountNat eastStreamGap tNN w =
          if x = x then 1 else 0}).toReal = Real.exp (-t) * t := by
        simp only [↓reduceIte, ← measureReal_def,
          measureReal_renewalCountNat_eq_of_expMeasure
            iIndepFun_eastStreamGap hasLaw_eastStreamGap tNN 1, NNReal.coe_one, one_mul, htNN,
          pow_one, Nat.factorial_one, Nat.cast_one, div_one]
      have hy0 : ∀ y ∈ Finset.univ.erase x,
          (eastClockStreamMeasure {w | renewalCountNat eastStreamGap tNN w =
            if y = x then 1 else 0}).toReal = Real.exp (-t) := fun y hy ↦ by
        have hne : y ≠ x := (Finset.mem_erase.mp hy).1
        simp only [hne, ↓reduceIte, ← measureReal_def,
          measureReal_renewalCountNat_eq_of_expMeasure
            iIndepFun_eastStreamGap hasLaw_eastStreamGap tNN 0, NNReal.coe_one, one_mul, htNN,
          pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one]
      rw [hx1, Finset.prod_congr rfl hy0, Finset.prod_const,
        Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, Fintype.card_coe,
        ← Real.exp_nat_mul]
      have hpos : 1 ≤ Λ.card := Finset.card_pos.mpr ⟨x.1, x.2⟩
      rw [mul_comm (Real.exp (-t)) t, mul_assoc, ← Real.exp_add]
      congr 2
      have hcast : ((Λ.card - 1 : ℕ) : ℝ) = c - 1 := by
        rw [Nat.cast_sub hpos, Nat.cast_one]
      rw [hcast]; ring
    have hE0_prob : μ.real E0 = Real.exp (-c * t) := by
      rw [← hprob0, ← eastGraphicalMeasure_fst ↥Λ p,
        map_measureReal_apply measurable_fst hA0_m]
    have hE1_prob (x : ↥Λ) : μ.real (E1 x) = t * Real.exp (-c * t) := by
      rw [← hprob1 x, ← eastGraphicalMeasure_fst ↥Λ p,
        map_measureReal_apply measurable_fst (hA1_m x)]
    have hE2_prob : μ.real E2 = 1 - Real.exp (-c * t) - c * t * Real.exp (-c * t) := by
      have hU_eq : μ.real E1U = ∑ x : ↥Λ, μ.real (E1 x) := by
        rw [measureReal_def, measure_biUnion_finset hdisj_1 (fun x _ ↦ hE1_m x),
          ENNReal.toReal_sum (fun x _ ↦ measure_ne_top μ (E1 x))]
        rfl
      rw [measureReal_compl (hE0_m.union hE1U_m),
        measureReal_union hdisj_01 hE1U_m (measure_ne_top μ E0) (measure_ne_top μ E1U),
        hU_eq]
      simp_rw [hE0_prob, hE1_prob, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
        nsmul_eq_mul, probReal_univ]
      ring
    have hint_E0 : ∫ ω_in in E0, eastFKIntegrand Λ (fun _ ↦ ext₀) V t h σ ω_in ∂μ =
        Real.exp (-(c + V σ) * t) * h σ := by
      have hae0 : ∀ᵐ ω_in ∂μ, ω_in ∈ E0 →
          eastFKIntegrand Λ (fun _ ↦ ext₀) V t h σ ω_in = Real.exp (-t * V σ) * h σ := by
        filter_upwards [ae_isGoodInteriorSample Λ p] with ω_in hg h0
        have hzero (u : ℝ) (hu : u ≤ t) :
            eastInteriorReplay Λ (fun _ ↦ ext₀) σ ω_in u = σ := by
          have hnil : eastRingList Λ (eastExtendSample Λ ω_in) u = [] := by
            refine List.eq_nil_iff_forall_not_mem.mpr fun e he ↦ ?_
            have hm := mem_eastRingList_iff.mp he
            have hcnt_t := eastSiteRingCount_eq_renewalCountNat hg ⟨e.2.1, hm.1⟩ tNN
            have h0x : renewalCountNat eastStreamGap tNN (ω_in.1 ⟨e.2.1, hm.1⟩) = 0 :=
              h0 ⟨e.2.1, hm.1⟩ (Set.mem_univ _)
            have hle_t : eastClockTime (eastExtendSample Λ ω_in) e.2.1 e.2.2 ≤ t :=
              hm.2.2.1 ▸ hm.2.2.2.2.trans hu
            have hlt_t : e.2.2 < renewalCountNat eastStreamGap tNN (ω_in.1 ⟨e.2.1, hm.1⟩) := by
              rw [Nat.lt_iff_add_one_le, le_renewalCountNat_iff (hg.2 ⟨e.2.1, hm.1⟩),
                ← NNReal.coe_le_coe, htNN,
                ← eastClockTime_eq_arrival_of_good ⟨e.2.1, hm.1⟩ e.2.2]
              exact hle_t
            omega
          funext x
          rw [eastInteriorReplay_def, eastReplayWithExt_def, hnil, replayRingListWithExt_nil]
          dsimp only
          exact eastPatchConfig_of_mem Λ σ _ x.2
        rw [eastFKIntegrand, hzero t le_rfl]
        have hI : ∫ s in Set.Ioc 0 t,
            V (eastInteriorReplay Λ (fun _ ↦ ext₀) σ ω_in s) = t * V σ := by
          rw [setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by rw [hzero s hs.2],
            setIntegral_const, Real.volume_real_Ioc_of_le ht.le, sub_zero, smul_eq_mul]
        rw [hI, neg_mul]
      rw [setIntegral_congr_ae hE0_m hae0, setIntegral_const, hE0_prob,
        smul_eq_mul, ← mul_assoc, ← Real.exp_add]
      congr 2; ring
    have hint_E1 (x : ↥Λ) :
        |∫ ω_in in E1 x, eastFKIntegrand Λ (fun _ ↦ ext₀) V t h σ ω_in ∂μ -
          t * Real.exp (-c * t) * ∫ ω_in, h (stepSpin x (ω_in.2 x 0)) ∂μ| ≤
        t * Real.exp (-c * t) * (Real.exp (t * MV) - 1) * Mh := by
      have hae1 : ∀ᵐ ω_in ∂(μ.restrict (E1 x)),
          eastInteriorReplay Λ (fun _ ↦ ext₀) σ ω_in t = stepSpin x (ω_in.2 x 0) := by
        filter_upwards [ae_restrict_of_ae (ae_isGoodInteriorSample Λ p),
          ae_restrict_mem (hE1_m x)] with ω_in hg h1
        have hlist : eastRingList Λ (eastExtendSample Λ ω_in) t =
            [(eastClockTime (eastExtendSample Λ ω_in) x.1 0, x.1, 0)] := by
          have hcx : eastSiteRingCount (eastExtendSample Λ ω_in) x.1 t = 1 := by
            rw [← htNN, eastSiteRingCount_eq_renewalCountNat hg x tNN]
            simpa using h1 x (Set.mem_univ x)
          have hcy (y : ↥Λ) (hyx : y ≠ x) :
              eastSiteRingCount (eastExtendSample Λ ω_in) y.1 t = 0 := by
            rw [← htNN, eastSiteRingCount_eq_renewalCountNat hg y tNN]
            simpa [hyx] using h1 y (Set.mem_univ y)
          refine eq_of_nodup_pairwise_eastRingLE (eastRingList_nodup _ _ _)
            (List.nodup_singleton _) (eastRingList_pairwise _ _ _) (List.pairwise_singleton _ _)
            fun e ↦ ?_
          rw [mem_eastRingList_iff, List.mem_singleton]
          refine ⟨fun ⟨hy, hn, hs, _, _⟩ ↦ ?_, fun heq ↦ ?_⟩
          · by_cases hyx : (⟨e.2.1, hy⟩ : ↥Λ) = x
            · have hy_eq : e.2.1 = x.1 := congrArg Subtype.val hyx
              have hn0 : e.2.2 = 0 := by rw [hy_eq, hcx] at hn; omega
              exact Prod.ext (by rw [hs, hy_eq, hn0]) (Prod.ext hy_eq hn0)
            · rw [hcy ⟨e.2.1, hy⟩ hyx] at hn; omega
          · subst heq
            have hle_t : eastClockTime (eastExtendSample Λ ω_in) x.1 0 ≤ t := by
              rw [eastClockTime_eq_arrival_of_good x 0, ← htNN, NNReal.coe_le_coe,
                ← le_renewalCountNat_iff (hg.2 x)]
              have : renewalCountNat eastStreamGap tNN (ω_in.1 x) = 1 := by
                simpa using h1 x (Set.mem_univ x)
              omega
            have hpos_0 : 0 < eastClockTime (eastExtendSample Λ ω_in) x.1 0 := by
              rw [eastClockTime_zero, eastExtendSample_fst_of_mem Λ ω_in x.2]
              exact lt_max_of_lt_left (hg.1 x 0)
            exact ⟨x.2, by dsimp only; omega, rfl, hpos_0, hle_t⟩
        funext z
        rw [eastInteriorReplay_def, eastReplayWithExt_def, hlist, replayRingListWithExt_def,
          List.foldl_cons, List.foldl_nil, replayRingStepWithExt_def]
        have hfac_iff :
            (∃ y ∈ eastPredecessors x.1,
              (if y ∈ Λ then eastPatchConfig Λ σ (fun _ ↦ false) y else ext₀ y) = false) ↔
            eastBoundaryFac Λ ext₀ x σ = 1 := by
          rw [eastBoundaryFac_def]
          have hcond :
              (∃ y ∈ eastPredecessors x.1,
                (if y ∈ Λ then eastPatchConfig Λ σ (fun _ ↦ false) y else ext₀ y) = false) ↔
              (∃ y ∈ eastPredecessors x.1, eastPatchConfig Λ σ ext₀ y = false) :=
            exists_congr fun y ↦ and_congr_right fun _ ↦ by
              by_cases hy : y ∈ Λ <;> simp [hy, eastPatchConfig_of_mem, eastPatchConfig_of_notMem]
          rw [hcond]
          split_ifs with hc
          · simp only [iff_true]; exact hc
          · simp only [zero_ne_one, iff_false]; exact hc
        split_ifs with hf
        · have h1fac : eastBoundaryFac Λ ext₀ x σ = 1 := hfac_iff.mp hf
          simp only [stepSpin, h1fac, ↓reduceIte, eastProposedSpin_def,
            eastExtendSample_snd_of_mem Λ ω_in x.2]
          by_cases hzx : z = x
          · subst hzx; simp [setCoord_same]
          · have hne : z.1 ≠ x.1 := fun hEq ↦ hzx (Subtype.ext hEq)
            rw [setCoord_of_ne _ _ hne, setCoord_of_ne _ _ hzx, eastPatchConfig_of_mem Λ σ _ z.2]
        · have h0fac : eastBoundaryFac Λ ext₀ x σ ≠ 1 := fun h1 ↦ hf (hfac_iff.mpr h1)
          simp only [stepSpin, h0fac, ↓reduceIte, eastPatchConfig_of_mem Λ σ _ z.2]
      have hprod_eval :
          ∫ ω_in in E1 x, h (stepSpin x (ω_in.2 x 0)) ∂μ =
            t * Real.exp (-c * t) * ∫ ω_in, h (stepSpin x (ω_in.2 x 0)) ∂μ := by
        rw [← integral_indicator (hE1_m x)]
        have hind_eq :
            (E1 x).indicator (fun ω_in : EastSample ↥Λ ↦ h (stepSpin x (ω_in.2 x 0))) =
            fun ω_in ↦ (A1 x).indicator (1 : (↥Λ → ℕ → ℝ) → ℝ) ω_in.1 *
              h (stepSpin x (ω_in.2 x 0)) := by
          funext ⟨c, m⟩
          by_cases hc : c ∈ A1 x <;> simp [E1, hc]
        rw [hind_eq, show μ = (eastClockMeasure ↥Λ).prod (eastMarkMeasure ↥Λ p) from
          eastGraphicalMeasure_def ↥Λ p,
          MeasureTheory.integral_prod_mul (f := (A1 x).indicator (1 : (↥Λ → ℕ → ℝ) → ℝ))
            (g := fun m : ↥Λ → ℕ → Bool ↦ h (stepSpin x (m x 0))),
          integral_indicator_one (hA1_m x), hprob1 x]
        congr 1
        have hcomp : ∫ ω_in, h (stepSpin x (ω_in.2 x 0))
            ∂(eastClockMeasure ↥Λ).prod (eastMarkMeasure ↥Λ p) =
            ∫ m, h (stepSpin x (m x 0)) ∂eastMarkMeasure ↥Λ p := by
          have hmp := measurePreserving_snd (μ := eastClockMeasure ↥Λ) (ν := eastMarkMeasure ↥Λ p)
          have hmeas : Measurable (fun m : ↥Λ → ℕ → Bool ↦ h (stepSpin x (m x 0))) :=
            (measurable_of_countable (fun b ↦ h (stepSpin x b))).comp
              ((measurable_pi_apply 0).comp (measurable_pi_apply x))
          calc ∫ ω_in, h (stepSpin x (ω_in.2 x 0))
                ∂(eastClockMeasure ↥Λ).prod (eastMarkMeasure ↥Λ p)
              = ∫ m, h (stepSpin x (m x 0))
                  ∂((eastClockMeasure ↥Λ).prod (eastMarkMeasure ↥Λ p)).map Prod.snd :=
                (integral_map hmp.measurable.aemeasurable hmeas.aestronglyMeasurable).symm
            _ = ∫ m, h (stepSpin x (m x 0)) ∂eastMarkMeasure ↥Λ p := by rw [hmp.map_eq]
        exact hcomp.symm
      have hstep_int : Integrable (fun ω_in : EastSample ↥Λ ↦ h (stepSpin x (ω_in.2 x 0))) μ :=
        Integrable.of_bound
          ((measurable_of_countable (fun b ↦ h (stepSpin x b))).comp
            (measurable_eastProposedSpin x 0)).aestronglyMeasurable Mh
          (ae_of_all _ fun _ ↦ by rw [Real.norm_eq_abs]; exact abs_le_finSupBound h _)
      rw [← hprod_eval, ← integral_sub
        (integrable_eastFKIntegrand_const Λ ext₀ p V ht.le h σ).integrableOn
        hstep_int.integrableOn]
      have hdiff_bound : ∀ᵐ ω_in ∂(μ.restrict (E1 x)),
          ‖eastFKIntegrand Λ (fun _ ↦ ext₀) V t h σ ω_in - h (stepSpin x (ω_in.2 x 0))‖ ≤
            (Real.exp (t * MV) - 1) * Mh := by
        filter_upwards [hae1] with ω_in hrep
        rw [Real.norm_eq_abs, eastFKIntegrand, hrep, ← sub_one_mul, abs_mul]
        refine mul_le_mul ?_ (abs_le_finSupBound h _) (abs_nonneg _)
          (sub_nonneg.mpr (Real.one_le_exp (mul_nonneg ht.le (finSupBound_nonneg V))))
        have hI := abs_setIntegral_potential_le Λ (fun _ ↦ ext₀) V σ ω_in ht.le
        have hle_u :
            - ∫ s in Set.Ioc 0 t, V (eastInteriorReplay Λ (fun _ ↦ ext₀) σ ω_in s) ≤ t * MV := by
          linarith [(abs_le.mp hI).1]
        have hge_l :
            -(t * MV) ≤ - ∫ s in Set.Ioc 0 t, V (eastInteriorReplay Λ (fun _ ↦ ext₀) σ ω_in s) := by
          linarith [(abs_le.mp hI).2]
        rw [abs_le]
        have hexp_pos : 0 < Real.exp (t * MV) := Real.exp_pos _
        refine ⟨?_, by linarith [Real.exp_le_exp.mpr hle_u]⟩
        have hinv : Real.exp (-(t * MV)) ≤ Real.exp (- ∫ s in Set.Ioc 0 t,
            V (eastInteriorReplay Λ (fun _ ↦ ext₀) σ ω_in s)) := Real.exp_le_exp.mpr hge_l
        have hdiv : 1 - Real.exp (-(t * MV)) ≤ Real.exp (t * MV) - 1 := by
          rw [Real.exp_neg]
          have hsub : Real.exp (t * MV) - 1 - (1 - (Real.exp (t * MV))⁻¹) =
              (Real.exp (t * MV) - 1) ^ 2 / Real.exp (t * MV) := by
            field_simp [hexp_pos.ne']
          have hnn : 0 ≤ (Real.exp (t * MV) - 1) ^ 2 / Real.exp (t * MV) :=
            div_nonneg (sq_nonneg _) hexp_pos.le
          linarith
        linarith
      have hnorm := norm_integral_le_of_norm_le_const (μ := μ.restrict (E1 x))
        (C := (Real.exp (t * MV) - 1) * Mh) hdiff_bound
      rw [Real.norm_eq_abs, measureReal_def, Measure.restrict_apply_univ, ← measureReal_def,
        hE1_prob x] at hnorm
      exact hnorm.trans_eq (by ring)
    have hint_E2 :
        |∫ ω_in in E2, eastFKIntegrand Λ (fun _ ↦ ext₀) V t h σ ω_in ∂μ| ≤
          (1 - Real.exp (-c * t) - c * t * Real.exp (-c * t)) * Real.exp (t * MV) * Mh := by
      have hnorm := norm_integral_le_of_norm_le_const (μ := μ.restrict E2)
        (C := Real.exp (t * MV) * Mh) (ae_of_all _ fun ω_in ↦ by
          rw [Real.norm_eq_abs]; exact abs_eastFKIntegrand_le Λ (fun _ ↦ ext₀) V ht.le h σ ω_in)
      rw [Real.norm_eq_abs, measureReal_def, Measure.restrict_apply_univ, ← measureReal_def,
        hE2_prob] at hnorm
      exact hnorm.trans_eq (by ring)
    have hint_all := integrable_eastFKIntegrand_const Λ ext₀ p V ht.le h σ
    have hdecomp : eastInteriorFK Λ (fun _ ↦ ext₀) p V t h σ =
        (∫ ω_in in E0, eastFKIntegrand Λ (fun _ ↦ ext₀) V t h σ ω_in ∂μ) +
        (∑ x : ↥Λ, ∫ ω_in in E1 x, eastFKIntegrand Λ (fun _ ↦ ext₀) V t h σ ω_in ∂μ) +
        (∫ ω_in in E2, eastFKIntegrand Λ (fun _ ↦ ext₀) V t h σ ω_in ∂μ) := by
      rw [eastInteriorFK_def]
      change ∫ ω_in, eastFKIntegrand Λ (fun _ ↦ ext₀) V t h σ ω_in ∂μ = _
      rw [← integral_add_compl (hE0_m.union hE1U_m) hint_all,
        setIntegral_union hdisj_01 hE1U_m hint_all.integrableOn hint_all.integrableOn,
        integral_biUnion_finset Finset.univ (fun x _ ↦ hE1_m x) hdisj_1
          (fun x _ ↦ hint_all.integrableOn)]
    have hfk_eq : eastBoundaryFKCLM Λ ext₀ p V h σ =
        eastBoundaryGenerator Λ ext₀ p h σ - V σ * h σ := by
      simp [eastBoundaryFKCLM_apply, eastBoundaryGenerator_def]
    let R1 : ℝ := ∑ x : ↥Λ,
      (∫ ω_in in E1 x, eastFKIntegrand Λ (fun _ ↦ ext₀) V t h σ ω_in ∂μ -
        t * Real.exp (-c * t) * ∫ ω_in, h (stepSpin x (ω_in.2 x 0)) ∂μ)
    have hR1_le : |R1| ≤ c * t * Real.exp (-c * t) * (Real.exp (t * MV) - 1) * Mh := by
      calc |R1| ≤ ∑ x : ↥Λ,
            |∫ ω_in in E1 x, eastFKIntegrand Λ (fun _ ↦ ext₀) V t h σ ω_in ∂μ -
              t * Real.exp (-c * t) * ∫ ω_in, h (stepSpin x (ω_in.2 x 0)) ∂μ| :=
          Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _x : ↥Λ, t * Real.exp (-c * t) * (Real.exp (t * MV) - 1) * Mh :=
          Finset.sum_le_sum fun x _ ↦ hint_E1 x
        _ = c * t * Real.exp (-c * t) * (Real.exp (t * MV) - 1) * Mh := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]; ring
    have halg : (eastInteriorFK Λ (fun _ ↦ ext₀) p V t h σ - h σ) / t -
        eastBoundaryFKCLM Λ ext₀ p V h σ =
        ((Real.exp (-(c + V σ) * t) - 1) / t - (-(c + V σ))) * h σ +
        (Real.exp (-c * t) - 1) * (c * h σ + eastBoundaryGenerator Λ ext₀ p h σ) +
        R1 / t +
        (∫ ω_in in E2, eastFKIntegrand Λ (fun _ ↦ ext₀) V t h σ ω_in ∂μ) / t := by
      rw [hdecomp, hint_E0, hfk_eq]
      have hsum_R1 :
          ∑ x : ↥Λ, ∫ ω_in in E1 x, eastFKIntegrand Λ (fun _ ↦ ext₀) V t h σ ω_in ∂μ =
          t * Real.exp (-c * t) * (c * h σ + eastBoundaryGenerator Λ ext₀ p h σ) + R1 := by
        rw [← hsum_step, Finset.mul_sum]
        simp only [R1, Finset.sum_sub_distrib]; ring
      rw [hsum_R1]; field_simp [ht.ne']; ring
    rw [halg]
    have htri := abs_add_le
      (((Real.exp (-(c + V σ) * t) - 1) / t - (-(c + V σ))) * h σ +
        (Real.exp (-c * t) - 1) * (c * h σ + eastBoundaryGenerator Λ ext₀ p h σ) + R1 / t)
      ((∫ ω_in in E2, eastFKIntegrand Λ (fun _ ↦ ext₀) V t h σ ω_in ∂μ) / t)
    have htri2 := abs_add_le
      (((Real.exp (-(c + V σ) * t) - 1) / t - (-(c + V σ))) * h σ +
        (Real.exp (-c * t) - 1) * (c * h σ + eastBoundaryGenerator Λ ext₀ p h σ)) (R1 / t)
    have htri3 := abs_add_le
      (((Real.exp (-(c + V σ) * t) - 1) / t - (-(c + V σ))) * h σ)
      ((Real.exp (-c * t) - 1) * (c * h σ + eastBoundaryGenerator Λ ext₀ p h σ))
    have hR1_div : |R1 / t| ≤ c * Real.exp (-c * t) * (Real.exp (t * MV) - 1) * Mh := by
      rw [abs_div, abs_of_pos ht, div_le_iff₀ ht]
      calc |R1| ≤ c * t * Real.exp (-c * t) * (Real.exp (t * MV) - 1) * Mh := hR1_le
        _ = c * Real.exp (-c * t) * (Real.exp (t * MV) - 1) * Mh * t := by ring
    have hE2_div : |(∫ ω_in in E2, eastFKIntegrand Λ (fun _ ↦ ext₀) V t h σ ω_in ∂μ) / t| ≤
        ((1 - Real.exp (-c * t) - c * t * Real.exp (-c * t)) / t) *
          Real.exp (t * MV) * Mh := by
      rw [abs_div, abs_of_pos ht, div_le_iff₀ ht]
      calc |∫ ω_in in E2, eastFKIntegrand Λ (fun _ ↦ ext₀) V t h σ ω_in ∂μ|
          ≤ (1 - Real.exp (-c * t) - c * t * Real.exp (-c * t)) * Real.exp (t * MV) * Mh := hint_E2
        _ = ((1 - Real.exp (-c * t) - c * t * Real.exp (-c * t)) / t) *
              Real.exp (t * MV) * Mh * t := by field_simp [ht.ne']
    linarith
  rw [hasDerivWithinAt_iff_tendsto_slope,
    show Set.Ici (0 : ℝ) \ {0} = Set.Ioi 0 from by
      ext r; simp [lt_iff_le_and_ne, eq_comm],
    tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero_norm' (a := fun t : ℝ ↦
      |((Real.exp (-(c + V σ) * t) - 1) / t - (-(c + V σ))) * h σ| +
      |(Real.exp (-c * t) - 1) * (c * h σ + eastBoundaryGenerator Λ ext₀ p h σ)| +
      c * Real.exp (-c * t) * (Real.exp (t * MV) - 1) * Mh +
      ((1 - Real.exp (-c * t) - c * t * Real.exp (-c * t)) / t) *
        Real.exp (t * MV) * Mh) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with t ht
    have hgt : 0 < t := ht
    have hslope : slope (fun s ↦ eastInteriorFK Λ (fun _ ↦ ext₀) p V s h σ) 0 t =
        (eastInteriorFK Λ (fun _ ↦ ext₀) p V t h σ - h σ) / t := by
      rw [slope_def_field, sub_zero, eastInteriorFK_zero_time]
    rw [hslope, Real.norm_eq_abs, Real.norm_eq_abs, abs_abs]
    exact hbound t hgt
  · have hlim1 : Tendsto (fun t : ℝ ↦
        |((Real.exp (-(c + V σ) * t) - 1) / t - (-(c + V σ))) * h σ|)
        (𝓝[>] 0) (𝓝 0) := by
      have hd : HasDerivAt (fun t : ℝ ↦ Real.exp (-(c + V σ) * t)) (-(c + V σ)) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (-(c + V σ))).exp
      have hsl := hd.tendsto_slope_zero_right
      have hsl' : Tendsto (fun t : ℝ ↦ (Real.exp (-(c + V σ) * t) - 1) / t)
          (𝓝[>] 0) (𝓝 (-(c + V σ))) := by
        refine hsl.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with t ht
        simp [smul_eq_mul, div_eq_inv_mul]
      simpa using ((hsl'.sub (tendsto_const_nhds (x := -(c + V σ)))).mul_const (h σ)).abs
    have hlim2 : Tendsto (fun t : ℝ ↦
        |(Real.exp (-c * t) - 1) * (c * h σ + eastBoundaryGenerator Λ ext₀ p h σ)|)
        (𝓝[>] 0) (𝓝 0) := by
      have hcont : Continuous (fun t : ℝ ↦
          |(Real.exp (-c * t) - 1) * (c * h σ + eastBoundaryGenerator Λ ext₀ p h σ)|) := by
        fun_prop
      simpa using (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    have hlim3 : Tendsto (fun t : ℝ ↦
        c * Real.exp (-c * t) * (Real.exp (t * MV) - 1) * Mh) (𝓝[>] 0) (𝓝 0) := by
      have hcont : Continuous (fun t : ℝ ↦
          c * Real.exp (-c * t) * (Real.exp (t * MV) - 1) * Mh) := by
        fun_prop
      simpa using (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    have hlim4 : Tendsto (fun t : ℝ ↦
        ((1 - Real.exp (-c * t) - c * t * Real.exp (-c * t)) / t) *
          Real.exp (t * MV) * Mh) (𝓝[>] 0) (𝓝 0) := by
      have hd : HasDerivAt (fun t : ℝ ↦ Real.exp (-c * t)) (-c) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (-c)).exp
      have hsl' : Tendsto (fun t : ℝ ↦ (Real.exp (-c * t) - 1) / t) (𝓝[>] 0) (𝓝 (-c)) := by
        refine hd.tendsto_slope_zero_right.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with t ht
        simp [smul_eq_mul, div_eq_inv_mul]
      have hq : Tendsto (fun t : ℝ ↦ (1 - Real.exp (-c * t) - c * t * Real.exp (-c * t)) / t)
          (𝓝[>] 0) (𝓝 0) := by
        have hce : Tendsto (fun t : ℝ ↦ c * Real.exp (-c * t)) (𝓝[>] 0) (𝓝 c) := by
          have hcont : Continuous (fun t : ℝ ↦ c * Real.exp (-c * t)) := by fun_prop
          simpa using (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
        refine (show Tendsto (fun t : ℝ ↦ -((Real.exp (-c * t) - 1) / t) - c * Real.exp (-c * t))
            (𝓝[>] 0) (𝓝 0) from by simpa using hsl'.neg.sub hce).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with t ht
        have hne : t ≠ 0 := ne_of_gt ht
        field_simp [hne]; ring
      have hev : Tendsto (fun t : ℝ ↦ Real.exp (t * MV) * Mh) (𝓝[>] 0) (𝓝 Mh) := by
        have hcont : Continuous (fun t : ℝ ↦ Real.exp (t * MV) * Mh) := by fun_prop
        simpa using (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
      simpa [mul_assoc] using hq.mul hev
    simpa using ((hlim1.add hlim2).add hlim3).add hlim4

/-- Exact Feynman–Kac semigroup representation on a constant-boundary interval: for any `t ≥ 0`,
`eastInteriorFK Λ (fun _ ↦ ext₀) p V t h = eastBoundaryFKSemigroup Λ ext₀ p V t h`. -/
theorem eastInteriorFK_const_eq_eastBoundaryFKSemigroup (Λ : Finset (Fin d → ℤ))
    (ext₀ : (Fin d → ℤ) → Bool) (p : unitInterval) (V : (↥Λ → Bool) → ℝ)
    {t : ℝ} (ht : 0 ≤ t) (h : (↥Λ → Bool) → ℝ) :
    eastInteriorFK Λ (fun _ ↦ ext₀) p V t h = eastBoundaryFKSemigroup Λ ext₀ p V t h := by
  let z : ℝ → ((↥Λ → Bool) → ℝ) := fun s ↦ eastInteriorFK Λ (fun _ ↦ ext₀) p V s h
  have hderiv : ∀ s ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt z (eastBoundaryFKCLM Λ ext₀ p V (z s)) (Set.Ici s) s := by
    intro s hs
    have h0 : HasDerivWithinAt (fun r ↦ eastInteriorFK Λ (fun _ ↦ ext₀) p V r (z s))
        (eastBoundaryFKCLM Λ ext₀ p V (z s)) (Set.Ici 0) (s - s) := by
      simpa only [sub_self] using hasDerivWithinAt_eastInteriorFK_const_zero Λ ext₀ p V (z s)
    have hsub_d : HasDerivWithinAt (fun u : ℝ ↦ u - s) 1 (Set.Ici s) s :=
      ((hasDerivAt_id s).sub_const s).hasDerivWithinAt
    have hcomp := HasDerivWithinAt.scomp (h := fun u : ℝ ↦ u - s) s h0 hsub_d
      (fun u hu ↦ Set.mem_Ici.mpr (sub_nonneg.mpr (Set.mem_Ici.mp hu)))
    rw [one_smul] at hcomp
    refine hcomp.congr (fun u hu ↦ ?_) (by simp [z])
    have hu_sub : 0 ≤ u - s := sub_nonneg.mpr (Set.mem_Ici.mp hu)
    have hadd := eastInteriorFK_const_add Λ ext₀ p V hu_sub hs h
    simpa only [z, Function.comp_apply, sub_add_cancel] using hadd
  have hcont : ContinuousOn z (Set.Ici 0) := by
    intro s hs
    have hright : ContinuousWithinAt z (Set.Ici s) s := (hderiv s hs).continuousWithinAt
    by_cases hs0 : s = 0
    · subst hs0; exact hright
    · have hleft : ContinuousWithinAt z (Set.Icc 0 s) s := by
        rw [Metric.continuousWithinAt_iff]
        intro ε hε
        have h0c := (hderiv 0 (le_refl 0)).continuousWithinAt
        rw [Metric.continuousWithinAt_iff] at h0c
        let C : ℝ := Real.exp (s * finSupBound V)
        have hC_pos : 0 < C := Real.exp_pos _
        obtain ⟨δ, hδ, hδ_bound⟩ := h0c (ε / C) (div_pos hε hC_pos)
        refine ⟨δ, hδ, fun u hu hdist ↦ ?_⟩
        rw [dist_eq_norm, pi_norm_lt_iff hε]
        intro σ
        have hsu : 0 ≤ s - u := sub_nonneg.mpr hu.2
        have hsub : z s σ - z u σ =
            eastInteriorFK Λ (fun _ ↦ ext₀) p V u (z (s - u) - h) σ := by
          have hadd := eastInteriorFK_const_add Λ ext₀ p V hu.1 hsu h
          have hlin : eastInteriorFK Λ (fun _ ↦ ext₀) p V u (z (s - u) - h) σ =
              eastInteriorFK Λ (fun _ ↦ ext₀) p V u (z (s - u)) σ -
                eastInteriorFK Λ (fun _ ↦ ext₀) p V u h σ := by
            simp only [eastInteriorFK_def, Pi.sub_apply, mul_sub]
            exact integral_sub
              (integrable_eastFKIntegrand_const Λ ext₀ p V hu.1 (z (s - u)) σ)
              (integrable_eastFKIntegrand_const Λ ext₀ p V hu.1 h σ)
          rw [hlin, ← hadd, add_sub_cancel]
        rw [show (z u - z s) σ = -(z s σ - z u σ) from by simp [Pi.sub_apply], norm_neg, hsub,
          eastInteriorFK_def, Real.norm_eq_abs]
        have hbound_u : |∫ ω_in, eastFKIntegrand Λ (fun _ ↦ ext₀) V u (z (s - u) - h) σ ω_in
            ∂eastGraphicalMeasure ↥Λ p| ≤
            Real.exp (u * finSupBound V) * ‖z (s - u) - h‖ := by
          have hnorm := norm_integral_le_of_norm_le_const (μ := eastGraphicalMeasure ↥Λ p)
            (f := eastFKIntegrand Λ (fun _ ↦ ext₀) V u (z (s - u) - h) σ)
            (C := Real.exp (u * finSupBound V) * ‖z (s - u) - h‖) (ae_of_all _ fun ω_in ↦ by
              dsimp only [eastFKIntegrand]
              rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
              refine mul_le_mul (Real.exp_le_exp.mpr ?_)
                (norm_le_pi_norm (z (s - u) - h) _) (abs_nonneg _) (Real.exp_nonneg _)
              have hI := abs_setIntegral_potential_le Λ (fun _ ↦ ext₀) V σ ω_in hu.1
              linarith [(abs_le.mp hI).1])
          simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using hnorm
        have hsmall : ‖z (s - u) - h‖ < ε / C := by
          have hmem : s - u ∈ Set.Ici (0 : ℝ) := hsu
          have hd' : dist (s - u) 0 < δ := by
            rw [Real.dist_eq, sub_zero, abs_of_nonneg hsu]
            rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg hsu] at hdist
            exact hdist
          simpa [dist_eq_norm, z] using hδ_bound hmem hd'
        have hCu : Real.exp (u * finSupBound V) ≤ C :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hu.2 (finSupBound_nonneg V))
        calc |∫ ω_in, eastFKIntegrand Λ (fun _ ↦ ext₀) V u (z (s - u) - h) σ ω_in
              ∂eastGraphicalMeasure ↥Λ p|
            ≤ Real.exp (u * finSupBound V) * ‖z (s - u) - h‖ := hbound_u
          _ ≤ C * ‖z (s - u) - h‖ := mul_le_mul_of_nonneg_right hCu (norm_nonneg _)
          _ < C * (ε / C) := mul_lt_mul_of_pos_left hsmall hC_pos
          _ = ε := mul_div_cancel₀ ε hC_pos.ne'
      have hunion : Set.Ici (0 : ℝ) = Set.Icc 0 s ∪ Set.Ici s :=
        (Set.Icc_union_Ici_eq_Ici hs).symm
      rw [hunion]
      exact hleft.union hright
  have heq := ContinuousLinearMap.eq_exp_smul_apply_of_hasDerivWithinAt hcont hderiv ht
  simpa only [z, eastInteriorFK_zero_time, eastBoundaryFKSemigroup_def] using heq

/-- Recursive piecewise-constant external boundary trajectory on a list of
`(duration, boundary_config)` segments. -/
def eastPiecewiseExt (pieces : List (ℝ × ((Fin d → ℤ) → Bool))) (s : ℝ) : (Fin d → ℤ) → Bool :=
  match pieces with
  | [] => fun _ ↦ true
  | (Δ, ext₀) :: rest => if s ≤ Δ then ext₀ else eastPiecewiseExt rest (s - Δ)

theorem eastPiecewiseExt_def (pieces : List (ℝ × ((Fin d → ℤ) → Bool))) (s : ℝ) :
    eastPiecewiseExt pieces s =
      match pieces with
      | [] => fun _ ↦ true
      | (Δ, ext₀) :: rest => if s ≤ Δ then ext₀ else eastPiecewiseExt rest (s - Δ) := by
  cases pieces <;> rfl

@[simp] theorem eastPiecewiseExt_nil (s : ℝ) :
    eastPiecewiseExt (d := d) [] s = fun _ ↦ true := rfl

@[simp] theorem eastPiecewiseExt_cons (Δ : ℝ) (ext₀ : (Fin d → ℤ) → Bool)
    (rest : List (ℝ × ((Fin d → ℤ) → Bool))) (s : ℝ) :
    eastPiecewiseExt ((Δ, ext₀) :: rest) s =
      if s ≤ Δ then ext₀ else eastPiecewiseExt rest (s - Δ) := rfl

/-- Exact composition factorization of `eastInteriorFK` along any piecewise-constant external
boundary trajectory `eastPiecewiseExt pieces` with nonnegative segment durations. -/
theorem eastInteriorFK_piecewise_eq_foldr (Λ : Finset (Fin d → ℤ)) (p : unitInterval)
    (V : (↥Λ → Bool) → ℝ) (pieces : List (ℝ × ((Fin d → ℤ) → Bool)))
    (hnn : ∀ piece ∈ pieces, 0 ≤ piece.1) (h : (↥Λ → Bool) → ℝ) :
    eastInteriorFK Λ (eastPiecewiseExt pieces) p V (pieces.map Prod.fst).sum h =
      pieces.foldr (fun piece u ↦ eastBoundaryFKSemigroup Λ piece.2 p V piece.1 u) h := by
  suffices hstrong :
      (∀ σ, AEStronglyMeasurable
        (eastFKIntegrand Λ (eastPiecewiseExt pieces) V (pieces.map Prod.fst).sum h σ)
        (eastGraphicalMeasure ↥Λ p)) ∧
      (∀ σ, ∀ᵐ ω_in ∂eastGraphicalMeasure ↥Λ p,
        IntegrableOn (fun s ↦ V (eastInteriorReplay Λ (eastPiecewiseExt pieces) σ ω_in s))
          (Set.Ioc 0 (pieces.map Prod.fst).sum)) ∧
      eastInteriorFK Λ (eastPiecewiseExt pieces) p V (pieces.map Prod.fst).sum h =
        pieces.foldr (fun piece u ↦ eastBoundaryFKSemigroup Λ piece.2 p V piece.1 u) h from
    hstrong.2.2
  induction pieces with
  | nil =>
    refine ⟨fun σ ↦ ?_, fun σ ↦ ae_of_all _ fun _ ↦ by simp, by simp⟩
    have hconst : eastFKIntegrand Λ (eastPiecewiseExt []) V 0 h σ = fun _ ↦ h σ := by
      funext ω_in; simp [eastFKIntegrand, eastInteriorReplay_of_nonpos Λ _ σ ω_in le_rfl]
    simp only [List.map_nil, List.sum_nil]
    rw [hconst]; exact aestronglyMeasurable_const
  | cons head rest ih =>
    rcases head with ⟨Δ, ext₀⟩
    have hΔ : 0 ≤ Δ := hnn (Δ, ext₀) List.mem_cons_self
    have hrest_nn : ∀ q ∈ rest, 0 ≤ q.1 := fun q hq ↦ hnn q (List.mem_cons_of_mem _ hq)
    have hT_nn : 0 ≤ (rest.map Prod.fst).sum :=
      List.sum_nonneg fun x hx ↦ by
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx; exact hrest_nn q hq
    obtain ⟨hrmeas, hrint, hrfold⟩ := ih hrest_nn
    have hshift_ext (σ' : ↥Λ → Bool) (ω_in : EastSample ↥Λ) (r : ℝ) :
        eastInteriorReplay Λ (fun u ↦ eastPiecewiseExt ((Δ, ext₀) :: rest) (Δ + u)) σ' ω_in r =
          eastInteriorReplay Λ (eastPiecewiseExt rest) σ' ω_in r := by
      funext x
      rw [eastInteriorReplay_eq_eastReplayWithExt (ext₂ := eastPiecewiseExt rest) (σ := σ')
          (η := eastPatchConfig Λ σ' (fun _ ↦ false)) (ω := eastExtendSample Λ ω_in)
          (fun y ↦ eastPatchConfig_of_mem Λ σ' _ y.2)
          (fun y ↦ eastExtendSample_fst_of_mem Λ ω_in y.2)
          (fun y ↦ eastExtendSample_snd_of_mem Λ ω_in y.2)
          (fun u hu _ y _ ↦ by
            simp only [eastPiecewiseExt_cons, show ¬ (Δ + u ≤ Δ) from not_le.mpr (by linarith),
              ↓reduceIte, add_sub_cancel_left]) x]
      rfl
    have hshift_fk (σ' : ↥Λ → Bool) :
        eastFKIntegrand Λ (fun u ↦ eastPiecewiseExt ((Δ, ext₀) :: rest) (Δ + u)) V
          (rest.map Prod.fst).sum h σ' =
        eastFKIntegrand Λ (eastPiecewiseExt rest) V (rest.map Prod.fst).sum h σ' := by
      funext ω_in
      simp only [eastFKIntegrand, hshift_ext]
    have hstep := eastInteriorFK_add_step (ext := eastPiecewiseExt ((Δ, ext₀) :: rest))
      (ext₀ := ext₀) p V hΔ hT_nn h
      (fun s _ hs y _ ↦ by simp [eastPiecewiseExt_cons, hs])
      (fun σ' ↦ by rw [hshift_fk σ']; exact hrmeas σ')
      (fun σ' ↦ (hrint σ').mono fun ω_in hint ↦ by simpa only [hshift_ext] using hint)
    refine ⟨hstep.1, hstep.2.1, ?_⟩
    simp only [List.map_cons, List.sum_cons, List.foldr_cons]
    rw [hstep.2.2]
    have hfk_eq : eastInteriorFK Λ (fun r ↦ eastPiecewiseExt ((Δ, ext₀) :: rest) (Δ + r)) p V
        (rest.map Prod.fst).sum h =
        eastInteriorFK Λ (eastPiecewiseExt rest) p V (rest.map Prod.fst).sum h := by
      funext σ'; simp only [eastInteriorFK_def, hshift_ext]
    rw [hfk_eq, hrfold, eastInteriorFK_const_eq_eastBoundaryFKSemigroup Λ ext₀ p V hΔ]

end FeynmanKacRepresentation

/-! ### Non-vacuity witness -/

section NonVacuity

/-- Concrete `[Nontrivial]` non-vacuity witness: on the one-site 1D region `{(-1)}` with vacant
constant boundary at `p = 1 / 2` and horizon `t = 1`, `eastInteriorFK` agrees with
`eastBoundaryFKSemigroup` and is strictly positive on the constant observable `1` under `V ≡ 1`. -/
theorem exists_nontrivial_eastInteriorFK_eq_semigroup :
    ∃ (Λ : Finset (Fin 1 → ℤ)) (p : unitInterval) (ext₀ : (Fin 1 → ℤ) → Bool)
      (V : (↥Λ → Bool) → ℝ),
      Nontrivial (↥Λ → Bool) ∧
      eastInteriorFK Λ (fun _ ↦ ext₀) p V 1 (fun _ ↦ 1) =
        eastBoundaryFKSemigroup Λ ext₀ p V 1 (fun _ ↦ 1) ∧
      ∀ σ, 0 < eastInteriorFK Λ (fun _ ↦ ext₀) p V 1 (fun _ ↦ 1) σ := by
  let x : Fin 1 → ℤ := fun _ ↦ -1
  let Λ : Finset (Fin 1 → ℤ) := {x}
  let p : unitInterval := ⟨(1 / 2 : ℝ), by norm_num, by norm_num⟩
  let ext₀ : (Fin 1 → ℤ) → Bool := fun _ ↦ false
  let V : (↥Λ → Bool) → ℝ := fun _ ↦ 1
  refine ⟨Λ, p, ext₀, V, ?_,
    eastInteriorFK_const_eq_eastBoundaryFKSemigroup Λ ext₀ p V zero_le_one (fun _ ↦ 1),
    fun σ ↦ ?_⟩
  · exact ⟨⟨fun _ ↦ false, fun _ ↦ true, fun h ↦
      Bool.false_ne_true (congrFun h ⟨x, Finset.mem_singleton_self x⟩)⟩⟩
  · simp only [eastInteriorFK_def, V, mul_one, integral_const, probReal_univ, smul_eq_mul, one_mul]
    exact Real.exp_pos _

end NonVacuity

end ProbabilityTheory
