module

public import Mathlib.Analysis.InnerProductSpace.LaxMilgram
public import TauCeti.Analysis.Sobolev.EvolutionSpace.Basic

import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import TauCeti.Analysis.Sobolev.EvolutionSpace.IntegrationByParts
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Weak Evolution Equations in Hilbert Gelfand Triples

For a bounded linear map `ι : V →L[ℝ] H` between real Hilbert spaces and a continuous bilinear form
`aForm : V →L[ℝ] V →L[ℝ] ℝ`, this module defines weak forward and backward evolution solutions in
the Bochner–Sobolev evolution space `TauCeti.EvolutionSpace ι a b` on a bounded interval `(a, b)`
(`a < b`) and establishes the variational energy identity, a priori energy and time-derivative
bounds, and uniqueness under coercivity:

$$\partial_t u + A u = f \quad\text{in } L^2(a, b; V^*), \qquad u(a) = u_0 \in H.$$

## Main declarations

* `GelfandParabolic.IsWeakEvolutionSolution`, `GelfandParabolic.isWeakEvolutionSolution_def`,
  `GelfandParabolic.IsWeakEvolutionSolution.ae_forall_eq`,
  `GelfandParabolic.isWeakEvolutionSolution_iff_integral`:
  weak solution predicate for $\partial_t u + A u = f$ with $u(a) = u_0$, its separable
  full-measure upgrade, and its integrated `L²(a, b; V)` test-function characterization.
* `GelfandParabolic.IsWeakBackwardEvolutionSolution`,
  `GelfandParabolic.isWeakBackwardEvolutionSolution_def`:
  weak solution predicate for $-\partial_t \tilde{u} + A \tilde{u} = \tilde{f}$ with
  $\tilde{u}(b) = u_T$.
* `GelfandParabolic.norm_sq_sub_norm_sq_add_two_integral_eq`,
  `GelfandParabolic.norm_value_sq_le_of_isWeakEvolutionSolution`,
  `GelfandParabolic.norm_timeDeriv_le_of_isWeakEvolutionSolution`,
  `GelfandParabolic.eq_of_isWeakEvolutionSolution`:
  variational energy identity, a priori `L²(a, b; V)` and `L²(a, b; V*)` estimates, and
  uniqueness of weak evolution solutions.
-/

public section

noncomputable section

namespace GelfandParabolic

open Bornology Filter Function MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ENNReal InnerProductSpace Interval Topology

universe u v

section Definitions

variable {V : Type u} {H : Type v} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [CompleteSpace V] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Weak evolution solution predicate on `(a, b)` (`a < b`) in `TauCeti.EvolutionSpace ι a b` for
the forward equation $\partial_t u + A u = f$ with initial condition $u(a) = u_0$, where
`aForm : V →L[ℝ] V →L[ℝ] ℝ` represents $A$ and `f : Lp H 2 (volume.restrict (Ioo a b))`. -/
def IsWeakEvolutionSolution (ι : V →L[ℝ] H) (aForm : V →L[ℝ] V →L[ℝ] ℝ)
    {a b : ℝ} (hab : a < b) (f : Lp H 2 (volume.restrict (Ioo a b))) (u₀ : H)
    (u : TauCeti.EvolutionSpace ι a b) : Prop :=
  TauCeti.EvolutionSpace.toContinuousMap hab u ⟨a, left_mem_Icc.mpr hab.le⟩ = u₀ ∧
    ∀ v : V, ∀ᵐ t ∂(volume.restrict (Ioo a b)),
      TauCeti.EvolutionSpace.timeDeriv u t v + aForm (TauCeti.EvolutionSpace.value u t) v =
        ⟪f t, ι v⟫_ℝ

/-- Definitional characterization of `IsWeakEvolutionSolution`. -/
theorem isWeakEvolutionSolution_def (ι : V →L[ℝ] H) (aForm : V →L[ℝ] V →L[ℝ] ℝ)
    {a b : ℝ} (hab : a < b) (f : Lp H 2 (volume.restrict (Ioo a b))) (u₀ : H)
    (u : TauCeti.EvolutionSpace ι a b) :
    IsWeakEvolutionSolution ι aForm hab f u₀ u ↔
      TauCeti.EvolutionSpace.toContinuousMap hab u ⟨a, left_mem_Icc.mpr hab.le⟩ = u₀ ∧
        ∀ v : V, ∀ᵐ t ∂(volume.restrict (Ioo a b)),
          TauCeti.EvolutionSpace.timeDeriv u t v + aForm (TauCeti.EvolutionSpace.value u t) v =
            ⟪f t, ι v⟫_ℝ :=
  Iff.rfl

/-- Weak backward evolution solution predicate on `(a, b)` (`a < b`) in
`TauCeti.EvolutionSpace ι a b` for $-\partial_t \tilde{u} + A \tilde{u} = \tilde{f}$ with
terminal condition $\tilde{u}(b) = u_T$. -/
def IsWeakBackwardEvolutionSolution (ι : V →L[ℝ] H) (aForm : V →L[ℝ] V →L[ℝ] ℝ)
    {a b : ℝ} (hab : a < b) (f : Lp H 2 (volume.restrict (Ioo a b))) (uT : H)
    (u : TauCeti.EvolutionSpace ι a b) : Prop :=
  TauCeti.EvolutionSpace.toContinuousMap hab u ⟨b, right_mem_Icc.mpr hab.le⟩ = uT ∧
    ∀ v : V, ∀ᵐ t ∂(volume.restrict (Ioo a b)),
      -(TauCeti.EvolutionSpace.timeDeriv u t v) + aForm (TauCeti.EvolutionSpace.value u t) v =
        ⟪f t, ι v⟫_ℝ

/-- Definitional characterization of `IsWeakBackwardEvolutionSolution`. -/
theorem isWeakBackwardEvolutionSolution_def (ι : V →L[ℝ] H) (aForm : V →L[ℝ] V →L[ℝ] ℝ)
    {a b : ℝ} (hab : a < b) (f : Lp H 2 (volume.restrict (Ioo a b))) (uT : H)
    (u : TauCeti.EvolutionSpace ι a b) :
    IsWeakBackwardEvolutionSolution ι aForm hab f uT u ↔
      TauCeti.EvolutionSpace.toContinuousMap hab u ⟨b, right_mem_Icc.mpr hab.le⟩ = uT ∧
        ∀ v : V, ∀ᵐ t ∂(volume.restrict (Ioo a b)),
          -(TauCeti.EvolutionSpace.timeDeriv u t v) + aForm (TauCeti.EvolutionSpace.value u t) v =
            ⟪f t, ι v⟫_ℝ :=
  Iff.rfl

end Definitions

section EnergyAndUniqueness

variable {V : Type u} {H : Type v} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [CompleteSpace V] [SeparableSpace V] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H]

private lemma integrable_norm_sq_lp2 {E : Type*} [MeasurableSpace E]
    {μ : Measure E} {F : Type*} [NormedAddCommGroup F] (g : Lp F 2 μ) :
    Integrable (fun x ↦ ‖g x‖ ^ 2) μ := by
  simpa using (Lp.memLp g).integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top

omit [CompleteSpace V] [SeparableSpace V] [CompleteSpace H] in
private lemma integrableOn_bilin_value {ι : V →L[ℝ] H} (aForm : V →L[ℝ] V →L[ℝ] ℝ)
    {a b : ℝ} (u : TauCeti.EvolutionSpace ι a b) :
    IntegrableOn (fun t ↦ aForm (TauCeti.EvolutionSpace.value u t)
      (TauCeti.EvolutionSpace.value u t)) (Ioo a b) := by
  refine Integrable.mono' ((integrable_norm_sq_lp2 (TauCeti.EvolutionSpace.value u)).const_mul
    ‖aForm‖) ?_ ?_
  · exact (aForm.isBoundedBilinearMap.continuous.comp_aestronglyMeasurable
      ((Lp.aestronglyMeasurable _).prodMk (Lp.aestronglyMeasurable _)))
  · refine .of_forall fun t ↦ ?_
    rw [Real.norm_eq_abs, sq, ← mul_assoc]
    exact aForm.le_opNorm₂ (TauCeti.EvolutionSpace.value u t) (TauCeti.EvolutionSpace.value u t)

omit [CompleteSpace V] [SeparableSpace V] [CompleteSpace H] in
private lemma integrableOn_inner_value {ι : V →L[ℝ] H} {a b : ℝ}
    (f : Lp H 2 (volume.restrict (Ioo a b))) (u : TauCeti.EvolutionSpace ι a b) :
    IntegrableOn (fun t ↦ ⟪f t, ι (TauCeti.EvolutionSpace.value u t)⟫_ℝ) (Ioo a b) := by
  refine Integrable.mono' ((integrable_norm_sq_lp2 f).add
    ((integrable_norm_sq_lp2 (TauCeti.EvolutionSpace.value u)).const_mul (‖ι‖ ^ 2))) ?_ ?_
  · exact (Continuous.inner continuous_fst
      (ι.continuous.comp continuous_snd)).comp_aestronglyMeasurable
      ((Lp.aestronglyMeasurable f).prodMk (Lp.aestronglyMeasurable _))
  · refine .of_forall fun t ↦ ?_
    have hcs : |⟪f t, ι (TauCeti.EvolutionSpace.value u t)⟫_ℝ| ≤
        ‖f t‖ * (‖ι‖ * ‖TauCeti.EvolutionSpace.value u t‖) :=
      (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (ι.le_opNorm _) (norm_nonneg _))
    have hyoung : ‖f t‖ * (‖ι‖ * ‖TauCeti.EvolutionSpace.value u t‖) ≤
        ‖f t‖ ^ 2 + ‖ι‖ ^ 2 * ‖TauCeti.EvolutionSpace.value u t‖ ^ 2 := by
      nlinarith [sq_nonneg (‖f t‖ - ‖ι‖ * ‖TauCeti.EvolutionSpace.value u t‖)]
    simpa [Real.norm_eq_abs] using hcs.trans hyoung

/-- On a separable space `V`, the pointwise-in-`V` a.e. weak equation upgrades to a single
full-measure set holding simultaneously for all `v : V`. -/
theorem IsWeakEvolutionSolution.ae_forall_eq {ι : V →L[ℝ] H} {aForm : V →L[ℝ] V →L[ℝ] ℝ}
    {a b : ℝ} {hab : a < b} {f : Lp H 2 (volume.restrict (Ioo a b))} {u₀ : H}
    {u : TauCeti.EvolutionSpace ι a b}
    (hu : IsWeakEvolutionSolution ι aForm hab f u₀ u) :
    ∀ᵐ t ∂(volume.restrict (Ioo a b)), ∀ v : V,
      TauCeti.EvolutionSpace.timeDeriv u t v + aForm (TauCeti.EvolutionSpace.value u t) v =
        ⟪f t, ι v⟫_ℝ := by
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq V
  have hall : ∀ᵐ t ∂(volume.restrict (Ioo a b)), ∀ n : ℕ,
      TauCeti.EvolutionSpace.timeDeriv u t (d n) + aForm (TauCeti.EvolutionSpace.value u t) (d n) =
        ⟪f t, ι (d n)⟫_ℝ :=
    ae_all_iff.mpr fun n ↦ hu.2 (d n)
  filter_upwards [hall] with t ht v
  have h1 : Continuous fun w : V ↦
      TauCeti.EvolutionSpace.timeDeriv u t w + aForm (TauCeti.EvolutionSpace.value u t) w :=
    (TauCeti.EvolutionSpace.timeDeriv u t).continuous.add
      (aForm (TauCeti.EvolutionSpace.value u t)).continuous
  have h2 : Continuous fun w : V ↦ ⟪f t, ι w⟫_ℝ :=
    continuous_const.inner ι.continuous
  have hsub : range d ⊆ {w : V |
      TauCeti.EvolutionSpace.timeDeriv u t w + aForm (TauCeti.EvolutionSpace.value u t) w =
        ⟪f t, ι w⟫_ℝ} :=
    range_subset_iff.mpr ht
  have hcl : univ ⊆ {w : V |
      TauCeti.EvolutionSpace.timeDeriv u t w + aForm (TauCeti.EvolutionSpace.value u t) w =
        ⟪f t, ι w⟫_ℝ} :=
    hd.closure_range ▸ (isClosed_eq h1 h2).closure_subset_iff.mpr hsub
  exact hcl (mem_univ v)

/-- Equivalent integrated `L²(a, b; V)` test-function characterization of
`IsWeakEvolutionSolution`. -/
theorem isWeakEvolutionSolution_iff_integral {ι : V →L[ℝ] H} {aForm : V →L[ℝ] V →L[ℝ] ℝ}
    {a b : ℝ} (hab : a < b) {f : Lp H 2 (volume.restrict (Ioo a b))} {u₀ : H}
    {u : TauCeti.EvolutionSpace ι a b} :
    IsWeakEvolutionSolution ι aForm hab f u₀ u ↔
      TauCeti.EvolutionSpace.toContinuousMap hab u ⟨a, left_mem_Icc.mpr hab.le⟩ = u₀ ∧
        ∀ w : Lp V 2 (volume.restrict (Ioo a b)),
          ∫ t in Ioo a b,
            (TauCeti.EvolutionSpace.timeDeriv u t (w t) +
              aForm (TauCeti.EvolutionSpace.value u t) (w t)) =
            ∫ t in Ioo a b, ⟪f t, ι (w t)⟫_ℝ := by
  have : IsFiniteMeasure (volume.restrict (Ioo a b)) := ⟨by simp [Real.volume_Ioo]⟩
  refine ⟨fun hu ↦ ⟨hu.1, fun w ↦ ?_⟩, fun ⟨hinit, hint⟩ ↦ ⟨hinit, fun v ↦ ?_⟩⟩
  · refine integral_congr_ae ?_
    filter_upwards [hu.ae_forall_eq] with t ht
    exact ht (w t)
  · have h1 : Integrable (fun t ↦ TauCeti.EvolutionSpace.timeDeriv u t v)
        (volume.restrict (Ioo a b)) :=
      (ContinuousLinearMap.apply ℝ ℝ v).integrable_comp
        ((Lp.memLp (TauCeti.EvolutionSpace.timeDeriv u)).integrable one_le_two)
    have h2 : Integrable (fun t ↦ aForm (TauCeti.EvolutionSpace.value u t) v)
        (volume.restrict (Ioo a b)) :=
      ((ContinuousLinearMap.apply ℝ ℝ v).comp aForm).integrable_comp
        ((Lp.memLp (TauCeti.EvolutionSpace.value u)).integrable one_le_two)
    have h3 : Integrable (fun t ↦ ⟪f t, ι v⟫_ℝ) (volume.restrict (Ioo a b)) :=
      ((InnerProductSpace.toDual ℝ H (ι v)).integrable_comp
        ((Lp.memLp f).integrable one_le_two)).congr
        (.of_forall fun t ↦ by simp [real_inner_comm])
    have hdiff_int : Integrable (fun t ↦
        TauCeti.EvolutionSpace.timeDeriv u t v + aForm (TauCeti.EvolutionSpace.value u t) v -
          ⟪f t, ι v⟫_ℝ) (volume.restrict (Ioo a b)) :=
      (h1.add h2).sub h3
    have hzero : ∀ s : Set ℝ, MeasurableSet s →
        ∫ t in s, (TauCeti.EvolutionSpace.timeDeriv u t v +
          aForm (TauCeti.EvolutionSpace.value u t) v - ⟪f t, ι v⟫_ℝ)
            ∂(volume.restrict (Ioo a b)) = 0 := by
      intro s hs
      let w : Lp V 2 (volume.restrict (Ioo a b)) := indicatorConstLp 2 hs (measure_ne_top _ s) v
      have hw_ae : (w : ℝ → V) =ᵐ[volume.restrict (Ioo a b)] s.indicator (fun _ ↦ v) :=
        indicatorConstLp_coeFn
      have hlhs : ∫ t in Ioo a b,
          (TauCeti.EvolutionSpace.timeDeriv u t (w t) +
            aForm (TauCeti.EvolutionSpace.value u t) (w t)) =
          ∫ t in s, (TauCeti.EvolutionSpace.timeDeriv u t v +
            aForm (TauCeti.EvolutionSpace.value u t) v) ∂(volume.restrict (Ioo a b)) := by
        rw [← MeasureTheory.integral_indicator hs]
        refine integral_congr_ae ?_
        filter_upwards [hw_ae] with t ht
        rw [ht]
        by_cases hts : t ∈ s <;> simp [hts]
      have hrhs : ∫ t in Ioo a b, ⟪f t, ι (w t)⟫_ℝ =
          ∫ t in s, ⟪f t, ι v⟫_ℝ ∂(volume.restrict (Ioo a b)) := by
        rw [← MeasureTheory.integral_indicator hs]
        refine integral_congr_ae ?_
        filter_upwards [hw_ae] with t ht
        rw [ht]
        by_cases hts : t ∈ s <;> simp [hts]
      have hsub := sub_eq_zero.mpr (hint w)
      rw [hlhs, hrhs] at hsub
      exact (MeasureTheory.integral_sub (h1.add h2).integrableOn h3.integrableOn).trans hsub
    have hae := MeasureTheory.ae_eq_zero_of_forall_setIntegral_eq_of_sigmaFinite
      (fun s _ _ ↦ hdiff_int.integrableOn) (fun s hs _ ↦ hzero s hs)
    filter_upwards [hae] with t ht
    exact sub_eq_zero.mp ht

/-- **Energy identity** for weak evolution solutions on `(a, b)`:
`‖u(b)‖² - ‖u₀‖² + 2 ∫_a^b aForm(u(t), u(t)) dt = 2 ∫_a^b ⟪f(t), ι(u(t))⟫ dt`. -/
theorem norm_sq_sub_norm_sq_add_two_integral_eq {ι : V →L[ℝ] H} {aForm : V →L[ℝ] V →L[ℝ] ℝ}
    {a b : ℝ} {hab : a < b} {f : Lp H 2 (volume.restrict (Ioo a b))} {u₀ : H}
    {u : TauCeti.EvolutionSpace ι a b}
    (hu : IsWeakEvolutionSolution ι aForm hab f u₀ u) :
    ‖TauCeti.EvolutionSpace.toContinuousMap hab u ⟨b, right_mem_Icc.mpr hab.le⟩‖ ^ 2 -
        ‖u₀‖ ^ 2 +
      2 * ∫ t in Ioo a b, aForm (TauCeti.EvolutionSpace.value u t)
        (TauCeti.EvolutionSpace.value u t) =
      2 * ∫ t in Ioo a b, ⟪f t, ι (TauCeti.EvolutionSpace.value u t)⟫_ℝ := by
  have he := TauCeti.EvolutionSpace.norm_sq_sub_norm_sq_eq_integral hab u
    ⟨a, left_mem_Icc.mpr hab.le⟩ ⟨b, right_mem_Icc.mpr hab.le⟩
  rw [hu.1, intervalIntegral.integral_of_le hab.le,
    MeasureTheory.integral_Ioc_eq_integral_Ioo] at he
  have h1 := integrableOn_bilin_value aForm u
  have h2 := integrableOn_inner_value f u
  have hint_eq : ∫ r in Ioo a b, TauCeti.EvolutionSpace.timeDeriv u r
      (TauCeti.EvolutionSpace.value u r) =
      (∫ t in Ioo a b, ⟪f t, ι (TauCeti.EvolutionSpace.value u t)⟫_ℝ) -
        ∫ t in Ioo a b, aForm (TauCeti.EvolutionSpace.value u t)
          (TauCeti.EvolutionSpace.value u t) := by
    rw [← MeasureTheory.integral_sub h2 h1]
    refine integral_congr_ae ?_
    filter_upwards [hu.ae_forall_eq] with t ht
    exact eq_sub_of_add_eq (ht (TauCeti.EvolutionSpace.value u t))
  rw [hint_eq] at he
  linarith

/-- **A priori `L²(a, b; V)` energy bound** for weak evolution solutions under coercivity
`∀ v, α * ‖v‖² ≤ aForm v v` (`α > 0`). -/
theorem norm_value_sq_le_of_isWeakEvolutionSolution {ι : V →L[ℝ] H}
    {aForm : V →L[ℝ] V →L[ℝ] ℝ} {α : ℝ} (hα : 0 < α)
    (hcoer : ∀ v : V, α * ‖v‖ ^ 2 ≤ aForm v v)
    {a b : ℝ} {hab : a < b} {f : Lp H 2 (volume.restrict (Ioo a b))} {u₀ : H}
    {u : TauCeti.EvolutionSpace ι a b}
    (hu : IsWeakEvolutionSolution ι aForm hab f u₀ u) :
    α * ‖TauCeti.EvolutionSpace.value u‖ ^ 2 ≤ ‖u₀‖ ^ 2 + (‖ι‖ ^ 2 / α) * ‖f‖ ^ 2 := by
  have he := norm_sq_sub_norm_sq_add_two_integral_eq hu
  have hval_sq : ‖TauCeti.EvolutionSpace.value u‖ ^ 2 =
      ∫ t in Ioo a b, ‖TauCeti.EvolutionSpace.value u t‖ ^ 2 :=
    (Lp.integral_norm_sq_eq_norm_sq (TauCeti.EvolutionSpace.value u)).symm
  have hf_sq : ‖f‖ ^ 2 = ∫ t in Ioo a b, ‖f t‖ ^ 2 :=
    (Lp.integral_norm_sq_eq_norm_sq f).symm
  have hval_int := integrable_norm_sq_lp2 (TauCeti.EvolutionSpace.value u)
  have hf_int := integrable_norm_sq_lp2 f
  have hint_a : α * ∫ t in Ioo a b, ‖TauCeti.EvolutionSpace.value u t‖ ^ 2 ≤
      ∫ t in Ioo a b, aForm (TauCeti.EvolutionSpace.value u t)
        (TauCeti.EvolutionSpace.value u t) := by
    rw [← MeasureTheory.integral_const_mul]
    exact integral_mono (hval_int.const_mul α) (integrableOn_bilin_value aForm u) fun t ↦ hcoer _
  have hint_f : 2 * ∫ t in Ioo a b, ⟪f t, ι (TauCeti.EvolutionSpace.value u t)⟫_ℝ ≤
      (‖ι‖ ^ 2 / α) * (∫ t in Ioo a b, ‖f t‖ ^ 2) +
        α * ∫ t in Ioo a b, ‖TauCeti.EvolutionSpace.value u t‖ ^ 2 := by
    rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul,
      ← MeasureTheory.integral_const_mul,
      ← MeasureTheory.integral_add (hf_int.const_mul (‖ι‖ ^ 2 / α)) (hval_int.const_mul α)]
    refine integral_mono ((integrableOn_inner_value f u).const_mul 2)
      ((hf_int.const_mul (‖ι‖ ^ 2 / α)).add (hval_int.const_mul α)) fun t ↦ ?_
    have hcs : ⟪f t, ι (TauCeti.EvolutionSpace.value u t)⟫_ℝ ≤
        ‖f t‖ * (‖ι‖ * ‖TauCeti.EvolutionSpace.value u t‖) :=
      (real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (ι.le_opNorm _) (norm_nonneg _))
    have hsq : 0 ≤ (‖ι‖ * ‖f t‖ - α * ‖TauCeti.EvolutionSpace.value u t‖) ^ 2 := sq_nonneg _
    have hmul : 2 * α * (‖f t‖ * (‖ι‖ * ‖TauCeti.EvolutionSpace.value u t‖)) ≤
        ‖ι‖ ^ 2 * ‖f t‖ ^ 2 + α ^ 2 * ‖TauCeti.EvolutionSpace.value u t‖ ^ 2 := by
      nlinarith
    have hdiv : 2 * (‖f t‖ * (‖ι‖ * ‖TauCeti.EvolutionSpace.value u t‖)) ≤
        (‖ι‖ ^ 2 / α) * ‖f t‖ ^ 2 + α * ‖TauCeti.EvolutionSpace.value u t‖ ^ 2 := by
      rw [div_mul_eq_mul_div, div_add' _ _ _ hα.ne', le_div_iff₀ hα]
      nlinarith [sq_nonneg α]
    linarith
  have hnonneg : 0 ≤ ‖TauCeti.EvolutionSpace.toContinuousMap hab u
      ⟨b, right_mem_Icc.mpr hab.le⟩‖ ^ 2 := sq_nonneg _
  rw [hval_sq, hf_sq]
  linarith

omit [CompleteSpace V] [SeparableSpace V] [CompleteSpace H] in
private lemma integral_norm_mul_norm_le {ι : V →L[ℝ] H} {a b : ℝ}
    (f : Lp H 2 (volume.restrict (Ioo a b))) (u : TauCeti.EvolutionSpace ι a b) :
    ∫ t in Ioo a b, ‖f t‖ * ‖TauCeti.EvolutionSpace.value u t‖ ≤
      ‖f‖ * ‖TauCeti.EvolutionSpace.value u‖ := by
  have hint : Integrable (fun t ↦ ‖f t‖ * ‖TauCeti.EvolutionSpace.value u t‖)
      (volume.restrict (Ioo a b)) :=
    (Lp.memLp f).norm.integrable_mul (Lp.memLp (TauCeti.EvolutionSpace.value u)).norm
  by_cases hf0 : ‖f‖ = 0
  · have hfae : ∀ᵐ t ∂(volume.restrict (Ioo a b)), ‖f t‖ = 0 := by
      have h0 : (f : ℝ → H) =ᵐ[volume.restrict (Ioo a b)] 0 :=
        norm_eq_zero.mp hf0 ▸ Lp.coeFn_zero H 2 (volume.restrict (Ioo a b))
      filter_upwards [h0] with t ht
      simp [ht]
    have hzero : ∫ t in Ioo a b, ‖f t‖ * ‖TauCeti.EvolutionSpace.value u t‖ = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hfae] with t ht
      simp [ht]
    simp [hf0, hzero]
  by_cases hu0 : ‖TauCeti.EvolutionSpace.value u‖ = 0
  · have huae : ∀ᵐ t ∂(volume.restrict (Ioo a b)), ‖TauCeti.EvolutionSpace.value u t‖ = 0 := by
      have h0 : (TauCeti.EvolutionSpace.value u : ℝ → V) =ᵐ[volume.restrict (Ioo a b)] 0 :=
        norm_eq_zero.mp hu0 ▸ Lp.coeFn_zero V 2 (volume.restrict (Ioo a b))
      filter_upwards [h0] with t ht
      simp [ht]
    have hzero : ∫ t in Ioo a b, ‖f t‖ * ‖TauCeti.EvolutionSpace.value u t‖ = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [huae] with t ht
      simp [ht]
    simp [hu0, hzero]
  have hfp : 0 < ‖f‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hf0)
  have hup : 0 < ‖TauCeti.EvolutionSpace.value u‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hu0)
  set A : ℝ := ‖f‖
  set B : ℝ := ‖TauCeti.EvolutionSpace.value u‖
  have hsum : ∫ t in Ioo a b, (2 / (A * B)) * (‖f t‖ * ‖TauCeti.EvolutionSpace.value u t‖) ≤
      ∫ t in Ioo a b, ((1 / A ^ 2) * ‖f t‖ ^ 2 +
        (1 / B ^ 2) * ‖TauCeti.EvolutionSpace.value u t‖ ^ 2) := by
    refine integral_mono (hint.const_mul _)
      (((integrable_norm_sq_lp2 f).const_mul _).add
        ((integrable_norm_sq_lp2 (TauCeti.EvolutionSpace.value u)).const_mul _)) fun t ↦ ?_
    have hsq : 0 ≤ (B * ‖f t‖ - A * ‖TauCeti.EvolutionSpace.value u t‖) ^ 2 := sq_nonneg _
    have hmul : 2 * A * B * (‖f t‖ * ‖TauCeti.EvolutionSpace.value u t‖) ≤
        B ^ 2 * ‖f t‖ ^ 2 + A ^ 2 * ‖TauCeti.EvolutionSpace.value u t‖ ^ 2 := by
      nlinarith
    have hmul' := mul_le_mul_of_nonneg_left hmul (mul_nonneg hfp.le hup.le)
    have hab_pos : 0 < A ^ 2 * B ^ 2 := by positivity
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div, div_add_div _ _
      (sq_pos_of_pos hfp).ne' (sq_pos_of_pos hup).ne', div_le_div_iff₀ (by positivity) hab_pos]
    linarith only [hmul']
  rw [MeasureTheory.integral_const_mul,
    MeasureTheory.integral_add ((integrable_norm_sq_lp2 f).const_mul _)
      ((integrable_norm_sq_lp2 (TauCeti.EvolutionSpace.value u)).const_mul _),
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
    Lp.integral_norm_sq_eq_norm_sq f,
    Lp.integral_norm_sq_eq_norm_sq (TauCeti.EvolutionSpace.value u)] at hsum
  have hrhs : (1 / A ^ 2) * A ^ 2 + (1 / B ^ 2) * B ^ 2 = 2 := by
    field_simp [hfp.ne', hup.ne']
    ring
  rw [hrhs, div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at hsum
  linarith

private lemma integral_timeDeriv_norm_sq_le {ι : V →L[ℝ] H}
    {aForm : V →L[ℝ] V →L[ℝ] ℝ} {a b : ℝ} {hab : a < b}
    {f : Lp H 2 (volume.restrict (Ioo a b))} {u₀ : H}
    {u : TauCeti.EvolutionSpace ι a b}
    (hu : IsWeakEvolutionSolution ι aForm hab f u₀ u) :
    ∫ t in Ioo a b, ‖TauCeti.EvolutionSpace.timeDeriv u t‖ ^ 2 ≤
      (‖ι‖ * ‖f‖ + ‖aForm‖ * ‖TauCeti.EvolutionSpace.value u‖) ^ 2 := by
  have hpt : ∀ᵐ t ∂(volume.restrict (Ioo a b)),
      ‖TauCeti.EvolutionSpace.timeDeriv u t‖ ≤
        ‖ι‖ * ‖f t‖ + ‖aForm‖ * ‖TauCeti.EvolutionSpace.value u t‖ := by
    filter_upwards [hu.ae_forall_eq] with t ht
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    have heq : TauCeti.EvolutionSpace.timeDeriv u t v =
        ⟪f t, ι v⟫_ℝ - aForm (TauCeti.EvolutionSpace.value u t) v :=
      eq_sub_of_add_eq (ht v)
    rw [heq, Real.norm_eq_abs]
    have h1 : |⟪f t, ι v⟫_ℝ| ≤ ‖ι‖ * ‖f t‖ * ‖v‖ := by
      calc |⟪f t, ι v⟫_ℝ| ≤ ‖f t‖ * ‖ι v‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖f t‖ * (‖ι‖ * ‖v‖) := mul_le_mul_of_nonneg_left (ι.le_opNorm v) (norm_nonneg _)
        _ = ‖ι‖ * ‖f t‖ * ‖v‖ := by ring
    have h2 : |aForm (TauCeti.EvolutionSpace.value u t) v| ≤
        ‖aForm‖ * ‖TauCeti.EvolutionSpace.value u t‖ * ‖v‖ := by
      simpa [Real.norm_eq_abs] using aForm.le_opNorm₂ (TauCeti.EvolutionSpace.value u t) v
    calc |⟪f t, ι v⟫_ℝ - aForm (TauCeti.EvolutionSpace.value u t) v|
        ≤ |⟪f t, ι v⟫_ℝ| + |aForm (TauCeti.EvolutionSpace.value u t) v| := abs_sub _ _
      _ ≤ (‖ι‖ * ‖f t‖ + ‖aForm‖ * ‖TauCeti.EvolutionSpace.value u t‖) * ‖v‖ := by linarith
  have hpt_cross : ∀ᵐ t ∂(volume.restrict (Ioo a b)),
      ‖TauCeti.EvolutionSpace.timeDeriv u t‖ ^ 2 ≤
        ‖ι‖ ^ 2 * ‖f t‖ ^ 2 +
          2 * ‖ι‖ * ‖aForm‖ * (‖f t‖ * ‖TauCeti.EvolutionSpace.value u t‖) +
          ‖aForm‖ ^ 2 * ‖TauCeti.EvolutionSpace.value u t‖ ^ 2 := by
    filter_upwards [hpt] with t ht
    have hsq1 : ‖TauCeti.EvolutionSpace.timeDeriv u t‖ ^ 2 ≤
        (‖ι‖ * ‖f t‖ + ‖aForm‖ * ‖TauCeti.EvolutionSpace.value u t‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) ht 2
    linarith [show (‖ι‖ * ‖f t‖ + ‖aForm‖ * ‖TauCeti.EvolutionSpace.value u t‖) ^ 2 =
      ‖ι‖ ^ 2 * ‖f t‖ ^ 2 +
        2 * ‖ι‖ * ‖aForm‖ * (‖f t‖ * ‖TauCeti.EvolutionSpace.value u t‖) +
        ‖aForm‖ ^ 2 * ‖TauCeti.EvolutionSpace.value u t‖ ^ 2 by ring]
  have int1 : Integrable (fun t ↦ ‖ι‖ ^ 2 * ‖f t‖ ^ 2) (volume.restrict (Ioo a b)) :=
    (integrable_norm_sq_lp2 f).const_mul (‖ι‖ ^ 2)
  have int2 : Integrable (fun t ↦ 2 * ‖ι‖ * ‖aForm‖ * (‖f t‖ * ‖TauCeti.EvolutionSpace.value u t‖))
      (volume.restrict (Ioo a b)) :=
    ((Lp.memLp f).norm.integrable_mul (Lp.memLp (TauCeti.EvolutionSpace.value u)).norm).const_mul
      (2 * ‖ι‖ * ‖aForm‖)
  have int3 : Integrable (fun t ↦ ‖aForm‖ ^ 2 * ‖TauCeti.EvolutionSpace.value u t‖ ^ 2)
      (volume.restrict (Ioo a b)) :=
    (integrable_norm_sq_lp2 (TauCeti.EvolutionSpace.value u)).const_mul (‖aForm‖ ^ 2)
  have hmono := integral_mono_ae (integrable_norm_sq_lp2 (TauCeti.EvolutionSpace.timeDeriv u))
    ((int1.add int2).add int3) hpt_cross
  dsimp only [Pi.add_apply] at hmono
  rw [MeasureTheory.integral_add (f := fun t ↦ ‖ι‖ ^ 2 * ‖f t‖ ^ 2 +
        2 * ‖ι‖ * ‖aForm‖ * (‖f t‖ * ‖TauCeti.EvolutionSpace.value u t‖))
      (g := fun t ↦ ‖aForm‖ ^ 2 * ‖TauCeti.EvolutionSpace.value u t‖ ^ 2)
      (int1.add int2) int3,
    MeasureTheory.integral_add (f := fun t ↦ ‖ι‖ ^ 2 * ‖f t‖ ^ 2)
      (g := fun t ↦ 2 * ‖ι‖ * ‖aForm‖ * (‖f t‖ * ‖TauCeti.EvolutionSpace.value u t‖))
      int1 int2,
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_const_mul, Lp.integral_norm_sq_eq_norm_sq f,
    Lp.integral_norm_sq_eq_norm_sq (TauCeti.EvolutionSpace.value u)] at hmono
  have hcs := integral_norm_mul_norm_le f u
  have hnn : 0 ≤ 2 * ‖ι‖ * ‖aForm‖ := by positivity
  calc ∫ t in Ioo a b, ‖TauCeti.EvolutionSpace.timeDeriv u t‖ ^ 2
      ≤ ‖ι‖ ^ 2 * ‖f‖ ^ 2 +
          2 * ‖ι‖ * ‖aForm‖ * (∫ t in Ioo a b, ‖f t‖ * ‖TauCeti.EvolutionSpace.value u t‖) +
          ‖aForm‖ ^ 2 * ‖TauCeti.EvolutionSpace.value u‖ ^ 2 := hmono
    _ ≤ ‖ι‖ ^ 2 * ‖f‖ ^ 2 + 2 * ‖ι‖ * ‖aForm‖ * (‖f‖ * ‖TauCeti.EvolutionSpace.value u‖) +
          ‖aForm‖ ^ 2 * ‖TauCeti.EvolutionSpace.value u‖ ^ 2 := by nlinarith
    _ = (‖ι‖ * ‖f‖ + ‖aForm‖ * ‖TauCeti.EvolutionSpace.value u‖) ^ 2 := by ring

/-- **A priori `L²(a, b; V*)` time-derivative bound** for weak evolution solutions:
`‖timeDeriv u‖ ≤ ‖ι‖ * ‖f‖ + ‖aForm‖ * ‖value u‖`. -/
theorem norm_timeDeriv_le_of_isWeakEvolutionSolution {ι : V →L[ℝ] H}
    {aForm : V →L[ℝ] V →L[ℝ] ℝ} {a b : ℝ} {hab : a < b}
    {f : Lp H 2 (volume.restrict (Ioo a b))} {u₀ : H}
    {u : TauCeti.EvolutionSpace ι a b}
    (hu : IsWeakEvolutionSolution ι aForm hab f u₀ u) :
    ‖TauCeti.EvolutionSpace.timeDeriv u‖ ≤
      ‖ι‖ * ‖f‖ + ‖aForm‖ * ‖TauCeti.EvolutionSpace.value u‖ := by
  have hsq : ‖TauCeti.EvolutionSpace.timeDeriv u‖ ^ 2 ≤
      (‖ι‖ * ‖f‖ + ‖aForm‖ * ‖TauCeti.EvolutionSpace.value u‖) ^ 2 :=
    (Lp.integral_norm_sq_eq_norm_sq _).symm.trans_le (integral_timeDeriv_norm_sq_le hu)
  nlinarith [norm_nonneg (TauCeti.EvolutionSpace.timeDeriv u),
    show 0 ≤ ‖ι‖ * ‖f‖ + ‖aForm‖ * ‖TauCeti.EvolutionSpace.value u‖ by positivity]

end EnergyAndUniqueness

section Uniqueness

variable {V : Type u} {H : Type v} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [CompleteSpace V] [SeparableSpace V] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H]

/-- **Uniqueness of weak evolution solutions**: when `aForm` is coercive (`IsCoercive aForm`),
any two weak evolution solutions with the same forcing `f` and initial data `u₀` are equal. -/
theorem eq_of_isWeakEvolutionSolution {ι : V →L[ℝ] H} {aForm : V →L[ℝ] V →L[ℝ] ℝ}
    (hcoer : IsCoercive aForm) {a b : ℝ} {hab : a < b}
    {f : Lp H 2 (volume.restrict (Ioo a b))} {u₀ : H}
    {u₁ u₂ : TauCeti.EvolutionSpace ι a b}
    (hu₁ : IsWeakEvolutionSolution ι aForm hab f u₀ u₁)
    (hu₂ : IsWeakEvolutionSolution ι aForm hab f u₀ u₂) : u₁ = u₂ := by
  obtain ⟨α, hα, hα_coer⟩ := hcoer
  have hdiff : IsWeakEvolutionSolution ι aForm hab 0 0 (u₁ - u₂) := by
    refine ⟨?_, fun v ↦ ?_⟩
    · have hmap : TauCeti.EvolutionSpace.toContinuousMap hab (u₁ - u₂) =
          TauCeti.EvolutionSpace.toContinuousMap hab u₁ -
            TauCeti.EvolutionSpace.toContinuousMap hab u₂ :=
        map_sub (TauCeti.EvolutionSpace.toContinuousMap hab) u₁ u₂
      rw [hmap, ContinuousMap.sub_apply, hu₁.1, hu₂.1, sub_self]
    · filter_upwards [hu₁.2 v, hu₂.2 v,
        Lp.coeFn_sub (TauCeti.EvolutionSpace.timeDeriv u₁)
          (TauCeti.EvolutionSpace.timeDeriv u₂),
        Lp.coeFn_sub (TauCeti.EvolutionSpace.value u₁)
          (TauCeti.EvolutionSpace.value u₂),
        Lp.coeFn_zero H 2 (volume.restrict (Ioo a b))] with t ht1 ht2 hdt hvt hz
      have htd : (TauCeti.EvolutionSpace.timeDeriv (u₁ - u₂) t) v =
          TauCeti.EvolutionSpace.timeDeriv u₁ t v - TauCeti.EvolutionSpace.timeDeriv u₂ t v := by
        rw [TauCeti.EvolutionSpace.timeDeriv_sub, hdt, Pi.sub_apply, sub_apply]
      have hval : aForm (TauCeti.EvolutionSpace.value (u₁ - u₂) t) v =
          aForm (TauCeti.EvolutionSpace.value u₁ t) v -
            aForm (TauCeti.EvolutionSpace.value u₂ t) v := by
        rw [TauCeti.EvolutionSpace.value_sub, hvt, Pi.sub_apply, map_sub, sub_apply]
      have hrhs : ⟪(0 : Lp H 2 (volume.restrict (Ioo a b))) t, ι v⟫_ℝ = 0 := by
        rw [hz, Pi.zero_apply, inner_zero_left]
      rw [htd, hval, hrhs, sub_add_sub_comm, ht1, ht2, sub_self]
  have hbound := norm_value_sq_le_of_isWeakEvolutionSolution hα (fun v ↦ by
    have h := hα_coer v
    rw [sq, ← mul_assoc]
    exact h) hdiff
  have hbound0 : α * ‖TauCeti.EvolutionSpace.value (u₁ - u₂)‖ ^ 2 ≤ 0 := by
    calc α * ‖TauCeti.EvolutionSpace.value (u₁ - u₂)‖ ^ 2
        ≤ ‖(0 : H)‖ ^ 2 +
            (‖ι‖ ^ 2 / α) * ‖(0 : Lp H 2 (volume.restrict (Ioo a b)))‖ ^ 2 := hbound
      _ = 0 := by rw [norm_zero, norm_zero]; ring
  have hv_zero : TauCeti.EvolutionSpace.value (u₁ - u₂) = 0 := by
    rw [← norm_le_zero_iff]
    have hsq0 : ‖TauCeti.EvolutionSpace.value (u₁ - u₂)‖ ^ 2 ≤ 0 :=
      nonpos_of_mul_nonpos_right hbound0 hα
    by_contra hpos
    push Not at hpos
    have hmul : 0 < ‖TauCeti.EvolutionSpace.value (u₁ - u₂)‖ ^ 2 := by
      rw [sq]
      exact mul_pos hpos hpos
    linarith only [hsq0, hmul]
  exact TauCeti.EvolutionSpace.ext (ι := ι) (a := a) (b := b)
    (sub_eq_zero.mp
      ((TauCeti.EvolutionSpace.value_sub (ι := ι) (a := a) (b := b) u₁ u₂).symm.trans hv_zero))

end Uniqueness

end GelfandParabolic
