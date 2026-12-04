module

public import PaperLib.Analysis.PDE.GelfandParabolic
public import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreservingEquiv

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Analysis.Sobolev.EvolutionSpace.IntegrationByParts

/-!
# Time-Reversal Involution and Forward–Backward Green Duality in Gelfand Triples

For a bounded linear map `ι : V →L[ℝ] H` between real Hilbert spaces and a continuous bilinear form
`aForm : V →L[ℝ] V →L[ℝ] ℝ`, this module develops the time-reversal involution $t \mapsto a + b - t$
on $L^2(a, b; E)$ and on the Bochner–Sobolev evolution space `TauCeti.EvolutionSpace ι a b`
(`a < b`), deduces the backward a priori energy estimates and uniqueness from the forward theory in
`PaperLib.Analysis.PDE.GelfandParabolic`, establishes the forward–backward adjoint Green
duality formula for symmetric forms, and constructs an explicit non-degenerate solution witness on
$\mathbb{R}$.

## Main declarations

* `GelfandParabolic.timeReverseLpIoo`, `GelfandParabolic.timeReverseLpIoo_symm`,
  `GelfandParabolic.timeReverseLpIoo_apply_apply`, `GelfandParabolic.coeFn_timeReverseLpIoo`:
  involutive linear isometric equivalence $g(t) \mapsto g(a + b - t)$ on $L^2(a, b; E)$.
* `GelfandParabolic.timeReverseEvolution`, `GelfandParabolic.value_timeReverseEvolution`,
  `GelfandParabolic.timeDeriv_timeReverseEvolution`,
  `GelfandParabolic.timeReverseEvolution_timeReverseEvolution`,
  `GelfandParabolic.toContinuousMap_timeReverseEvolution`,
  `GelfandParabolic.toContinuousMap_timeReverseEvolution_left`,
  `GelfandParabolic.toContinuousMap_timeReverseEvolution_right`:
  time-reversal involution on `TauCeti.EvolutionSpace ι a b` and its action on continuous traces.
* `GelfandParabolic.isWeakBackwardEvolutionSolution_iff_timeReverse`,
  `GelfandParabolic.IsWeakBackwardEvolutionSolution.ae_forall_eq`,
  `GelfandParabolic.norm_value_sq_le_of_isWeakBackwardEvolutionSolution`,
  `GelfandParabolic.norm_timeDeriv_le_of_isWeakBackwardEvolutionSolution`,
  `GelfandParabolic.eq_of_isWeakBackwardEvolutionSolution`:
  equivalence between backward and time-reversed forward solutions, a priori backward energy and
  time-derivative estimates, and backward uniqueness under coercivity.
* `GelfandParabolic.integral_inner_eq_inner_of_forward_backward`:
  forward–backward adjoint Green duality identity for symmetric bilinear forms.
* `GelfandParabolic.exists_nontrivial_weakEvolutionSolution_witness`:
  concrete non-degenerate weak evolution solution $u(t) = e^{-t}$ on $(0, 1)$.
-/

public section

noncomputable section

namespace GelfandParabolic

open Bornology Filter Function MeasureTheory Set TopologicalSpace
open scoped Distributions ENNReal InnerProductSpace Interval Topology

universe u v

section TimeReverseLp

private lemma preimage_sub_left_Ioo (a b : ℝ) :
    (fun t : ℝ ↦ a + b - t) ⁻¹' Ioo a b = Ioo a b := by
  ext t
  simp only [mem_preimage, mem_Ioo]
  constructor <;> intro h <;> constructor <;> linarith

private lemma measurePreserving_sub_left_Ioo (a b : ℝ) :
    MeasurePreserving (fun t : ℝ ↦ a + b - t)
      (volume.restrict (Ioo a b)) (volume.restrict (Ioo a b)) := by
  have hmp := ((volume : Measure ℝ).measurePreserving_sub_left (a + b)).restrict_preimage
    (measurableSet_Ioo (a := a) (b := b))
  rwa [preimage_sub_left_Ioo] at hmp

private lemma sub_left_comp_sub_left_ae (a b : ℝ) :
    (fun t : ℝ ↦ a + b - t) ∘ (fun t : ℝ ↦ a + b - t) =ᵐ[volume.restrict (Ioo a b)] id :=
  Filter.Eventually.of_forall fun t ↦ sub_sub_cancel (a + b) t

/-- Time-reversal involution `g(t) ↦ g(a + b - t)` as a linear isometric equivalence on
`Lp E 2 (volume.restrict (Ioo a b))`. -/
def timeReverseLpIoo {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (a b : ℝ) :
    Lp E 2 (volume.restrict (Ioo a b)) ≃ₗᵢ[ℝ] Lp E 2 (volume.restrict (Ioo a b)) :=
  MeasureTheory.Lp.compMeasurePreservingₗᵢEquiv ℝ
    (measurePreserving_sub_left_Ioo a b) (measurePreserving_sub_left_Ioo a b)
    (sub_left_comp_sub_left_ae a b)

/-- `timeReverseLpIoo a b` is self-inverse. -/
@[simp]
theorem timeReverseLpIoo_symm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (a b : ℝ) :
    (timeReverseLpIoo (E := E) a b).symm = timeReverseLpIoo a b :=
  LinearIsometryEquiv.ext fun g ↦ by
    simp only [timeReverseLpIoo, MeasureTheory.Lp.compMeasurePreservingₗᵢEquiv_symm_apply,
      MeasureTheory.Lp.compMeasurePreservingₗᵢEquiv_apply]

/-- Applying `timeReverseLpIoo a b` twice recovers the original `L²` function. -/
@[simp]
theorem timeReverseLpIoo_apply_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b : ℝ) (g : Lp E 2 (volume.restrict (Ioo a b))) :
    timeReverseLpIoo a b (timeReverseLpIoo a b g) = g := by
  conv_lhs =>
    arg 1
    rw [← timeReverseLpIoo_symm]
  exact (timeReverseLpIoo a b).symm_apply_apply g

/-- Almost-everywhere pointwise action of `timeReverseLpIoo a b`. -/
theorem coeFn_timeReverseLpIoo {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b : ℝ) (g : Lp E 2 (volume.restrict (Ioo a b))) :
    ⇑(timeReverseLpIoo a b g) =ᵐ[volume.restrict (Ioo a b)] fun t ↦ g (a + b - t) :=
  MeasureTheory.Lp.coeFn_compMeasurePreservingₗᵢEquiv ℝ
    (measurePreserving_sub_left_Ioo a b) (measurePreserving_sub_left_Ioo a b)
    (sub_left_comp_sub_left_ae a b) g

end TimeReverseLp

section TimeReverseEvolution

private def reverseTestFunction {a b : ℝ} (φ : 𝓓(⟨Ioo a b, isOpen_Ioo⟩, ℝ)) :
    𝓓(⟨Ioo a b, isOpen_Ioo⟩, ℝ) where
  toFun t := (φ : ℝ → ℝ) (a + b - t)
  contDiff' := φ.contDiff.comp (contDiff_const.sub contDiff_id)
  hasCompactSupport' := by
    simpa [Function.comp_def] using
      φ.hasCompactSupport.comp_homeomorph (Homeomorph.subLeft (a + b))
  tsupport_subset' := by
    have hcomp : (fun t : ℝ ↦ (φ : ℝ → ℝ) (a + b - t)) =
        (φ : ℝ → ℝ) ∘ Homeomorph.subLeft (a + b) := rfl
    rw [hcomp, tsupport_comp_eq_preimage _ (Homeomorph.subLeft (a + b))]
    intro t ht
    simp only [Homeomorph.subLeft_apply, mem_preimage, Opens.coe_mk, mem_Ioo] at ht ⊢
    have hmem := φ.tsupport_subset ht
    simp only [Opens.coe_mk, mem_Ioo] at hmem
    exact ⟨by linarith, by linarith⟩

private lemma lineDeriv_testFunction_eq_zero_of_notMem {a b : ℝ}
    (φ : 𝓓(⟨Ioo a b, isOpen_Ioo⟩, ℝ)) {t : ℝ} (ht : t ∉ Ioo a b) :
    lineDeriv ℝ (φ : ℝ → ℝ) t 1 = 0 := by
  have hnot : t ∈ (tsupport (φ : ℝ → ℝ))ᶜ := fun hmem ↦ ht (φ.tsupport_subset hmem)
  have hopen : IsOpen (tsupport (φ : ℝ → ℝ))ᶜ :=
    (isClosed_tsupport (f := (φ : ℝ → ℝ))).isOpen_compl
  have hev : (φ : ℝ → ℝ) =ᶠ[𝓝 t] 0 :=
    Filter.eventuallyEq_of_mem (hopen.mem_nhds hnot) fun _ hx ↦
      image_eq_zero_of_notMem_tsupport hx
  simpa [lineDeriv_zero] using hev.lineDeriv_eq (𝕜 := ℝ) (v := (1 : ℝ))

private lemma lineDeriv_reverseTestFunction {a b : ℝ}
    (φ : 𝓓(⟨Ioo a b, isOpen_Ioo⟩, ℝ)) (t : ℝ) :
    lineDeriv ℝ (reverseTestFunction (a := a) (b := b) φ : ℝ → ℝ) t 1 =
      -(lineDeriv ℝ (φ : ℝ → ℝ) (a + b - t) 1) := by
  have hφ : HasDerivAt (φ : ℝ → ℝ) (deriv (φ : ℝ → ℝ) (a + b - t)) (a + b - t) :=
    (φ.contDiff.differentiable (by simp)).differentiableAt.hasDerivAt
  have hsub : HasDerivAt (fun s : ℝ ↦ a + b - s) (-1) t := by
    simpa using (hasDerivAt_id t).const_sub (a + b)
  have hcomp : HasDerivAt ((φ : ℝ → ℝ) ∘ fun s : ℝ ↦ a + b - s)
      (-(1 : ℝ) • deriv (φ : ℝ → ℝ) (a + b - t)) t :=
    hφ.scomp t hsub
  have hld1 : HasLineDerivAt ℝ ((φ : ℝ → ℝ) ∘ fun s : ℝ ↦ a + b - s)
      (-deriv (φ : ℝ → ℝ) (a + b - t)) t 1 := by
    simpa using hcomp.hasFDerivAt.hasLineDerivAt (v := (1 : ℝ))
  have hld2 : HasLineDerivAt ℝ (φ : ℝ → ℝ) (deriv (φ : ℝ → ℝ) (a + b - t)) (a + b - t) 1 := by
    simpa using hφ.hasFDerivAt.hasLineDerivAt (v := (1 : ℝ))
  exact hld1.lineDeriv.trans (by rw [hld2.lineDeriv])

private lemma hasWeakLineDerivOn_timeReverse {V : Type u} {H : Type v} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (ι : V →L[ℝ] H) {a b : ℝ} (u : TauCeti.EvolutionSpace ι a b) :
    TauCeti.HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
      (fun t ↦ ι.gelfandDual (ι (timeReverseLpIoo a b (TauCeti.EvolutionSpace.value u) t)))
      (-⇑(timeReverseLpIoo a b (TauCeti.EvolutionSpace.timeDeriv u))) 1 := by
  rw [TauCeti.hasWeakLineDerivOn_iff_testFunction]
  refine ⟨inferInstance, ?_, ?_, fun φ ↦ ?_⟩
  · have hmem : MemLp (timeReverseLpIoo a b (TauCeti.EvolutionSpace.value u)) 2
        (volume.restrict (Ioo a b)) :=
      Lp.memLp _
    exact IntegrableOn.locallyIntegrableOn (μ := volume) (s := Ioo a b)
      ((ι.gelfandDual.comp ι).integrable_comp (hmem.integrable one_le_two))
  · have hmem : MemLp (timeReverseLpIoo a b (TauCeti.EvolutionSpace.timeDeriv u)) 2
        (volume.restrict (Ioo a b)) :=
      Lp.memLp _
    exact IntegrableOn.locallyIntegrableOn (μ := volume) (s := Ioo a b)
      (hmem.integrable one_le_two).neg
  · let ψ := reverseTestFunction (a := a) (b := b) φ
    have hlhs_ae : (fun t ↦ lineDeriv ℝ (φ : ℝ → ℝ) t 1 •
          ι.gelfandDual (ι (timeReverseLpIoo a b (TauCeti.EvolutionSpace.value u) t))) =ᵐ[volume]
        fun t ↦ lineDeriv ℝ (φ : ℝ → ℝ) t 1 •
          ι.gelfandDual (ι (TauCeti.EvolutionSpace.value u (a + b - t))) := by
      have hres := ae_iff.mp (coeFn_timeReverseLpIoo a b (TauCeti.EvolutionSpace.value u))
      rw [Measure.restrict_apply' measurableSet_Ioo] at hres
      rw [Filter.EventuallyEq, ae_iff]
      refine measure_mono_null (fun t ht ↦ ?_) hres
      simp only [Set.mem_ofPred_eq, mem_inter_iff, mem_Ioo] at ht ⊢
      refine ⟨fun hval ↦ ht (by rw [hval]), ?_⟩
      by_contra hnot
      exact ht (by simp [lineDeriv_testFunction_eq_zero_of_notMem φ hnot])
    have hrhs_ae : (fun t ↦ (φ : ℝ → ℝ) t •
          (-⇑(timeReverseLpIoo a b (TauCeti.EvolutionSpace.timeDeriv u))) t) =ᵐ[volume]
        fun t ↦ -((φ : ℝ → ℝ) t • TauCeti.EvolutionSpace.timeDeriv u (a + b - t)) := by
      have hres := ae_iff.mp (coeFn_timeReverseLpIoo a b (TauCeti.EvolutionSpace.timeDeriv u))
      rw [Measure.restrict_apply' measurableSet_Ioo] at hres
      rw [Filter.EventuallyEq, ae_iff]
      refine measure_mono_null (fun t ht ↦ ?_) hres
      simp only [Set.mem_ofPred_eq, mem_inter_iff, mem_Ioo, Pi.neg_apply] at ht ⊢
      refine ⟨fun htd ↦ ht (by rw [htd, smul_neg]), ?_⟩
      by_contra hnot
      have hφ0 : (φ : ℝ → ℝ) t = 0 := φ.zero_on_compl hnot
      exact ht (by simp [hφ0])
    have hibp := (TauCeti.EvolutionSpace.hasWeakLineDerivOn
      u).integral_lineDeriv_smul_eq_neg_integral_smul ψ
    have hlhs : ∫ t, lineDeriv ℝ (φ : ℝ → ℝ) t 1 •
          ι.gelfandDual (ι (timeReverseLpIoo a b (TauCeti.EvolutionSpace.value u) t)) =
        -(∫ t, lineDeriv ℝ (ψ : ℝ → ℝ) t 1 •
          ι.gelfandDual (ι (TauCeti.EvolutionSpace.value u t))) := by
      rw [integral_congr_ae hlhs_ae,
        ← integral_sub_left_eq_self (μ := volume) (fun t ↦ lineDeriv ℝ (φ : ℝ → ℝ) t 1 •
          ι.gelfandDual (ι (TauCeti.EvolutionSpace.value u (a + b - t)))) (a + b),
        ← integral_neg]
      refine integral_congr_ae (.of_forall fun t ↦ ?_)
      simp only [sub_sub_cancel, ψ, lineDeriv_reverseTestFunction, neg_smul, neg_neg]
    have hrhs : -∫ t, (φ : ℝ → ℝ) t •
          (-⇑(timeReverseLpIoo a b (TauCeti.EvolutionSpace.timeDeriv u))) t =
        ∫ t, (ψ : ℝ → ℝ) t • TauCeti.EvolutionSpace.timeDeriv u t := by
      rw [integral_congr_ae hrhs_ae, integral_neg, neg_neg,
        ← integral_sub_left_eq_self (μ := volume) (fun t ↦ (φ : ℝ → ℝ) t •
          TauCeti.EvolutionSpace.timeDeriv u (a + b - t)) (a + b)]
      refine integral_congr_ae (.of_forall fun t ↦ ?_)
      simp only [sub_sub_cancel]
      rfl
    rw [hlhs, hrhs, hibp, neg_neg]

variable {V : Type u} {H : Type v} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [CompleteSpace V] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Time-reversal involution `u(t) ↦ u(a + b - t)` on `TauCeti.EvolutionSpace ι a b`. -/
def timeReverseEvolution (ι : V →L[ℝ] H) {a b : ℝ}
    (u : TauCeti.EvolutionSpace ι a b) : TauCeti.EvolutionSpace ι a b :=
  TauCeti.EvolutionSpace.mk
    (timeReverseLpIoo a b (TauCeti.EvolutionSpace.value u))
    (-(timeReverseLpIoo a b (TauCeti.EvolutionSpace.timeDeriv u)))
    ((hasWeakLineDerivOn_timeReverse ι u).congr_ae_deriv
      (Lp.coeFn_neg (timeReverseLpIoo a b (TauCeti.EvolutionSpace.timeDeriv u))).symm)

omit [CompleteSpace V] [CompleteSpace H] in
/-- The `L²(a, b; V)` value of `timeReverseEvolution` is `timeReverseLpIoo` of `value u`. -/
@[simp]
theorem value_timeReverseEvolution (ι : V →L[ℝ] H) {a b : ℝ}
    (u : TauCeti.EvolutionSpace ι a b) :
    TauCeti.EvolutionSpace.value (timeReverseEvolution ι u) =
      timeReverseLpIoo a b (TauCeti.EvolutionSpace.value u) :=
  TauCeti.EvolutionSpace.value_mk _ _ _

omit [CompleteSpace V] [CompleteSpace H] in
/-- The `L²(a, b; V*)` time derivative of `timeReverseEvolution` is `-timeReverseLpIoo` of
`timeDeriv u`. -/
@[simp]
theorem timeDeriv_timeReverseEvolution (ι : V →L[ℝ] H) {a b : ℝ}
    (u : TauCeti.EvolutionSpace ι a b) :
    TauCeti.EvolutionSpace.timeDeriv (timeReverseEvolution ι u) =
      -(timeReverseLpIoo a b (TauCeti.EvolutionSpace.timeDeriv u)) :=
  TauCeti.EvolutionSpace.timeDeriv_mk _ _ _

omit [CompleteSpace V] [CompleteSpace H] in
/-- `timeReverseEvolution` is an involution on `TauCeti.EvolutionSpace ι a b`. -/
@[simp]
theorem timeReverseEvolution_timeReverseEvolution (ι : V →L[ℝ] H) {a b : ℝ}
    (u : TauCeti.EvolutionSpace ι a b) :
    timeReverseEvolution ι (timeReverseEvolution ι u) = u := by
  apply TauCeti.EvolutionSpace.ext
  simp

/-- Pointwise evaluation of the continuous representative of `timeReverseEvolution`. -/
theorem toContinuousMap_timeReverseEvolution (ι : V →L[ℝ] H) {a b : ℝ} (hab : a < b)
    (u : TauCeti.EvolutionSpace ι a b) (t : Icc a b) :
    TauCeti.EvolutionSpace.toContinuousMap hab (timeReverseEvolution ι u) t =
      TauCeti.EvolutionSpace.toContinuousMap hab u
        ⟨a + b - t.1, ⟨by linarith [t.2.2], by linarith [t.2.1]⟩⟩ := by
  let revMap : Icc a b → Icc a b := fun s ↦
    ⟨a + b - s.1, ⟨by linarith [s.2.2], by linarith [s.2.1]⟩⟩
  have hrev_cont : Continuous revMap :=
    (continuous_const.sub continuous_subtype_val).subtype_mk _
  let w : C(Icc a b, H) := (TauCeti.EvolutionSpace.toContinuousMap hab u).comp ⟨revMap, hrev_cont⟩
  have hw : TauCeti.EvolutionSpace.toContinuousMap hab (timeReverseEvolution ι u) = w := by
    rw [TauCeti.EvolutionSpace.toContinuousMap_eq_iff]
    have hae_rep := (measurePreserving_sub_left_Ioo a b).quasiMeasurePreserving.ae
      (TauCeti.EvolutionSpace.value_ae_eq_toContinuousMap hab u)
    filter_upwards [coeFn_timeReverseLpIoo a b (TauCeti.EvolutionSpace.value u),
      hae_rep, ae_restrict_mem measurableSet_Ioo] with s hs_val hs_rep hs_mem
    have hs_rev : a + b - s ∈ Ioo a b := ⟨by linarith [hs_mem.2], by linarith [hs_mem.1]⟩
    have hproj1 : projIcc a b hab.le s = ⟨s, Ioo_subset_Icc_self hs_mem⟩ :=
      projIcc_of_mem hab.le (Ioo_subset_Icc_self hs_mem)
    have hproj2 : projIcc a b hab.le (a + b - s) = ⟨a + b - s, Ioo_subset_Icc_self hs_rev⟩ :=
      projIcc_of_mem hab.le (Ioo_subset_Icc_self hs_rev)
    rw [value_timeReverseEvolution, hs_val, hs_rep, hproj1, hproj2]
    rfl
  exact DFunLike.congr_fun hw t

/-- Left endpoint trace of `timeReverseEvolution` equals the right endpoint trace of `u`. -/
@[simp]
theorem toContinuousMap_timeReverseEvolution_left (ι : V →L[ℝ] H) {a b : ℝ} (hab : a < b)
    (u : TauCeti.EvolutionSpace ι a b) :
    TauCeti.EvolutionSpace.toContinuousMap hab (timeReverseEvolution ι u)
        ⟨a, left_mem_Icc.mpr hab.le⟩ =
      TauCeti.EvolutionSpace.toContinuousMap hab u ⟨b, right_mem_Icc.mpr hab.le⟩ := by
  rw [toContinuousMap_timeReverseEvolution]
  congr 1
  ext
  simp

/-- Right endpoint trace of `timeReverseEvolution` equals the left endpoint trace of `u`. -/
@[simp]
theorem toContinuousMap_timeReverseEvolution_right (ι : V →L[ℝ] H) {a b : ℝ} (hab : a < b)
    (u : TauCeti.EvolutionSpace ι a b) :
    TauCeti.EvolutionSpace.toContinuousMap hab (timeReverseEvolution ι u)
        ⟨b, right_mem_Icc.mpr hab.le⟩ =
      TauCeti.EvolutionSpace.toContinuousMap hab u ⟨a, left_mem_Icc.mpr hab.le⟩ := by
  rw [toContinuousMap_timeReverseEvolution]
  congr 1
  ext
  simp

/-- Equivalence between weak backward evolution solutions for `(f, uT)` and weak forward
evolution solutions for `(timeReverseLpIoo a b f, uT)` under `timeReverseEvolution`. -/
theorem isWeakBackwardEvolutionSolution_iff_timeReverse (ι : V →L[ℝ] H)
    (aForm : V →L[ℝ] V →L[ℝ] ℝ) {a b : ℝ} (hab : a < b)
    (f : Lp H 2 (volume.restrict (Ioo a b))) (uT : H)
    (u : TauCeti.EvolutionSpace ι a b) :
    IsWeakBackwardEvolutionSolution ι aForm hab f uT u ↔
      IsWeakEvolutionSolution ι aForm hab (timeReverseLpIoo a b f) uT
        (timeReverseEvolution ι u) := by
  rw [isWeakBackwardEvolutionSolution_def, isWeakEvolutionSolution_def,
    toContinuousMap_timeReverseEvolution_left]
  refine and_congr Iff.rfl (forall_congr' fun v ↦ ?_)
  constructor
  · intro hv
    have hv_rev := (measurePreserving_sub_left_Ioo a b).quasiMeasurePreserving.ae hv
    filter_upwards [hv_rev,
      Lp.coeFn_neg (timeReverseLpIoo a b (TauCeti.EvolutionSpace.timeDeriv u)),
      coeFn_timeReverseLpIoo a b (TauCeti.EvolutionSpace.timeDeriv u),
      coeFn_timeReverseLpIoo a b (TauCeti.EvolutionSpace.value u),
      coeFn_timeReverseLpIoo a b f] with t ht hneg htd hval hf
    rw [timeDeriv_timeReverseEvolution, hneg, Pi.neg_apply, htd, neg_apply,
      value_timeReverseEvolution, hval, hf]
    exact ht
  · intro hv
    have hv_rev := (measurePreserving_sub_left_Ioo a b).quasiMeasurePreserving.ae hv
    have hneg_rev := (measurePreserving_sub_left_Ioo a b).quasiMeasurePreserving.ae
      (Lp.coeFn_neg (timeReverseLpIoo a b (TauCeti.EvolutionSpace.timeDeriv u)))
    have htd_rev := (measurePreserving_sub_left_Ioo a b).quasiMeasurePreserving.ae
      (coeFn_timeReverseLpIoo a b (TauCeti.EvolutionSpace.timeDeriv u))
    have hval_rev := (measurePreserving_sub_left_Ioo a b).quasiMeasurePreserving.ae
      (coeFn_timeReverseLpIoo a b (TauCeti.EvolutionSpace.value u))
    have hf_rev := (measurePreserving_sub_left_Ioo a b).quasiMeasurePreserving.ae
      (coeFn_timeReverseLpIoo a b f)
    filter_upwards [hv_rev, hneg_rev, htd_rev, hval_rev, hf_rev] with t ht hneg htd hval hf
    rw [timeDeriv_timeReverseEvolution, hneg, Pi.neg_apply, htd, sub_sub_cancel,
      neg_apply, value_timeReverseEvolution, hval, sub_sub_cancel,
      hf, sub_sub_cancel] at ht
    exact ht

end TimeReverseEvolution

section BackwardEstimatesAndDuality

variable {V : Type u} {H : Type v} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [CompleteSpace V] [SeparableSpace V] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H]

/-- On a separable space `V`, a weak backward evolution solution satisfies the backward weak
identity simultaneously for all `v : V` on a single full-measure set. -/
theorem IsWeakBackwardEvolutionSolution.ae_forall_eq {ι : V →L[ℝ] H}
    {aForm : V →L[ℝ] V →L[ℝ] ℝ} {a b : ℝ} {hab : a < b}
    {f : Lp H 2 (volume.restrict (Ioo a b))} {uT : H}
    {u : TauCeti.EvolutionSpace ι a b}
    (hu : IsWeakBackwardEvolutionSolution ι aForm hab f uT u) :
    ∀ᵐ t ∂(volume.restrict (Ioo a b)), ∀ v : V,
      -(TauCeti.EvolutionSpace.timeDeriv u t v) + aForm (TauCeti.EvolutionSpace.value u t) v =
        ⟪f t, ι v⟫_ℝ := by
  have hrev := ((isWeakBackwardEvolutionSolution_iff_timeReverse ι aForm hab f uT u).mp
    hu).ae_forall_eq
  have hrev' := (measurePreserving_sub_left_Ioo a b).quasiMeasurePreserving.ae hrev
  have hneg := (measurePreserving_sub_left_Ioo a b).quasiMeasurePreserving.ae
    (Lp.coeFn_neg (timeReverseLpIoo a b (TauCeti.EvolutionSpace.timeDeriv u)))
  have htd := (measurePreserving_sub_left_Ioo a b).quasiMeasurePreserving.ae
    (coeFn_timeReverseLpIoo a b (TauCeti.EvolutionSpace.timeDeriv u))
  have hval := (measurePreserving_sub_left_Ioo a b).quasiMeasurePreserving.ae
    (coeFn_timeReverseLpIoo a b (TauCeti.EvolutionSpace.value u))
  have hf := (measurePreserving_sub_left_Ioo a b).quasiMeasurePreserving.ae
    (coeFn_timeReverseLpIoo a b f)
  filter_upwards [hrev', hneg, htd, hval, hf] with t ht hn hd hv hft v
  have htv := ht v
  rw [timeDeriv_timeReverseEvolution, hn, Pi.neg_apply, hd, sub_sub_cancel,
    neg_apply, value_timeReverseEvolution, hv, sub_sub_cancel,
    hft, sub_sub_cancel] at htv
  exact htv

/-- **A priori `L²(a, b; V)` energy bound** for weak backward evolution solutions under coercivity
`∀ v, α * ‖v‖² ≤ aForm v v` (`α > 0`). -/
theorem norm_value_sq_le_of_isWeakBackwardEvolutionSolution {ι : V →L[ℝ] H}
    {aForm : V →L[ℝ] V →L[ℝ] ℝ} {α : ℝ} (hα : 0 < α)
    (hcoer : ∀ v : V, α * ‖v‖ ^ 2 ≤ aForm v v)
    {a b : ℝ} {hab : a < b} {f : Lp H 2 (volume.restrict (Ioo a b))} {uT : H}
    {u : TauCeti.EvolutionSpace ι a b}
    (hu : IsWeakBackwardEvolutionSolution ι aForm hab f uT u) :
    α * ‖TauCeti.EvolutionSpace.value u‖ ^ 2 ≤ ‖uT‖ ^ 2 + (‖ι‖ ^ 2 / α) * ‖f‖ ^ 2 := by
  have hbound := norm_value_sq_le_of_isWeakEvolutionSolution hα hcoer
    ((isWeakBackwardEvolutionSolution_iff_timeReverse ι aForm hab f uT u).mp hu)
  rw [value_timeReverseEvolution, LinearIsometryEquiv.norm_map,
    LinearIsometryEquiv.norm_map] at hbound
  exact hbound

/-- **A priori `L²(a, b; V*)` time-derivative bound** for weak backward evolution solutions:
`‖timeDeriv u‖ ≤ ‖ι‖ * ‖f‖ + ‖aForm‖ * ‖value u‖`. -/
theorem norm_timeDeriv_le_of_isWeakBackwardEvolutionSolution {ι : V →L[ℝ] H}
    {aForm : V →L[ℝ] V →L[ℝ] ℝ} {a b : ℝ} {hab : a < b}
    {f : Lp H 2 (volume.restrict (Ioo a b))} {uT : H}
    {u : TauCeti.EvolutionSpace ι a b}
    (hu : IsWeakBackwardEvolutionSolution ι aForm hab f uT u) :
    ‖TauCeti.EvolutionSpace.timeDeriv u‖ ≤
      ‖ι‖ * ‖f‖ + ‖aForm‖ * ‖TauCeti.EvolutionSpace.value u‖ := by
  have hbound := norm_timeDeriv_le_of_isWeakEvolutionSolution
    ((isWeakBackwardEvolutionSolution_iff_timeReverse ι aForm hab f uT u).mp hu)
  rw [timeDeriv_timeReverseEvolution, norm_neg, LinearIsometryEquiv.norm_map,
    LinearIsometryEquiv.norm_map, value_timeReverseEvolution,
    LinearIsometryEquiv.norm_map] at hbound
  exact hbound

/-- **Uniqueness of weak backward evolution solutions**: when `aForm` is coercive
(`IsCoercive aForm`), any two weak backward evolution solutions with the same forcing `f` and
terminal data `uT` are equal. -/
theorem eq_of_isWeakBackwardEvolutionSolution {ι : V →L[ℝ] H}
    {aForm : V →L[ℝ] V →L[ℝ] ℝ} (hcoer : IsCoercive aForm)
    {a b : ℝ} {hab : a < b} {f : Lp H 2 (volume.restrict (Ioo a b))} {uT : H}
    {u₁ u₂ : TauCeti.EvolutionSpace ι a b}
    (hu₁ : IsWeakBackwardEvolutionSolution ι aForm hab f uT u₁)
    (hu₂ : IsWeakBackwardEvolutionSolution ι aForm hab f uT u₂) : u₁ = u₂ := by
  have hrev_eq := eq_of_isWeakEvolutionSolution hcoer
    ((isWeakBackwardEvolutionSolution_iff_timeReverse ι aForm hab f uT u₁).mp hu₁)
    ((isWeakBackwardEvolutionSolution_iff_timeReverse ι aForm hab f uT u₂).mp hu₂)
  have hback := congrArg (timeReverseEvolution ι) hrev_eq
  simpa only [timeReverseEvolution_timeReverseEvolution] using hback

omit [SeparableSpace V] in
private lemma integral_timeDeriv_add_timeDeriv_eq_sub {ι : V →L[ℝ] H} {a b : ℝ} (hab : a < b)
    (u p : TauCeti.EvolutionSpace ι a b) :
    ∫ t in Ioo a b,
        (TauCeti.EvolutionSpace.timeDeriv u t (TauCeti.EvolutionSpace.value p t) +
          TauCeti.EvolutionSpace.timeDeriv p t (TauCeti.EvolutionSpace.value u t)) =
      ⟪TauCeti.EvolutionSpace.toContinuousMap hab u ⟨b, right_mem_Icc.mpr hab.le⟩,
          TauCeti.EvolutionSpace.toContinuousMap hab p ⟨b, right_mem_Icc.mpr hab.le⟩⟫_ℝ -
        ⟪TauCeti.EvolutionSpace.toContinuousMap hab u ⟨a, left_mem_Icc.mpr hab.le⟩,
          TauCeti.EvolutionSpace.toContinuousMap hab p ⟨a, left_mem_Icc.mpr hab.le⟩⟫_ℝ := by
  have hibp := TauCeti.EvolutionSpace.integral_timeDeriv_value_eq_sub hab u p
    ⟨a, left_mem_Icc.mpr hab.le⟩ ⟨b, right_mem_Icc.mpr hab.le⟩
  have hint₁ : ∫ r in (⟨a, left_mem_Icc.mpr hab.le⟩ : Icc a b)..
        (⟨b, right_mem_Icc.mpr hab.le⟩ : Icc a b),
      TauCeti.EvolutionSpace.timeDeriv u r (TauCeti.EvolutionSpace.value p r) =
      ∫ r in Ioo a b,
        TauCeti.EvolutionSpace.timeDeriv u r (TauCeti.EvolutionSpace.value p r) :=
    (intervalIntegral.integral_of_le hab.le).trans MeasureTheory.integral_Ioc_eq_integral_Ioo
  have hint₂ : ∫ r in (⟨a, left_mem_Icc.mpr hab.le⟩ : Icc a b)..
        (⟨b, right_mem_Icc.mpr hab.le⟩ : Icc a b),
      TauCeti.EvolutionSpace.timeDeriv p r (TauCeti.EvolutionSpace.value u r) =
      ∫ r in Ioo a b,
        TauCeti.EvolutionSpace.timeDeriv p r (TauCeti.EvolutionSpace.value u r) :=
    (intervalIntegral.integral_of_le hab.le).trans MeasureTheory.integral_Ioc_eq_integral_Ioo
  have hadd : ∫ t in Ioo a b,
      (TauCeti.EvolutionSpace.timeDeriv u t (TauCeti.EvolutionSpace.value p t) +
        TauCeti.EvolutionSpace.timeDeriv p t (TauCeti.EvolutionSpace.value u t)) =
      (∫ r in (⟨a, left_mem_Icc.mpr hab.le⟩ : Icc a b)..
          (⟨b, right_mem_Icc.mpr hab.le⟩ : Icc a b),
        TauCeti.EvolutionSpace.timeDeriv u r (TauCeti.EvolutionSpace.value p r)) +
      (∫ r in (⟨a, left_mem_Icc.mpr hab.le⟩ : Icc a b)..
          (⟨b, right_mem_Icc.mpr hab.le⟩ : Icc a b),
        TauCeti.EvolutionSpace.timeDeriv p r (TauCeti.EvolutionSpace.value u r)) :=
    (MeasureTheory.integral_add (TauCeti.EvolutionSpace.integrableOn_timeDeriv_value u p)
      (TauCeti.EvolutionSpace.integrableOn_timeDeriv_value p u)).trans
      (congrArg₂ (· + ·) hint₁.symm hint₂.symm)
  linarith only [hibp, hadd]

/-- **Forward–backward adjoint Green duality**: for a symmetric continuous bilinear form `aForm`,
a forward solution `u` of $\partial_t u + A u = f$ with $u(a) = u_0$ and a backward solution
`p` of $-\partial_t p + A p = g$ with $p(b) = p_T$ satisfy
`⟪u(b), pT⟫ - ⟪u₀, p(a)⟫ = ∫_a^b (⟪f(t), ι(p(t))⟫ - ⟪g(t), ι(u(t))⟫) dt`. -/
theorem integral_inner_eq_inner_of_forward_backward {ι : V →L[ℝ] H}
    {aForm : V →L[ℝ] V →L[ℝ] ℝ} (hsym : ∀ v w : V, aForm v w = aForm w v)
    {a b : ℝ} {hab : a < b}
    {f g : Lp H 2 (volume.restrict (Ioo a b))} {u₀ pT : H}
    {u p : TauCeti.EvolutionSpace ι a b}
    (hu : IsWeakEvolutionSolution ι aForm hab f u₀ u)
    (hp : IsWeakBackwardEvolutionSolution ι aForm hab g pT p) :
    ⟪TauCeti.EvolutionSpace.toContinuousMap hab u ⟨b, right_mem_Icc.mpr hab.le⟩, pT⟫_ℝ -
        ⟪u₀, TauCeti.EvolutionSpace.toContinuousMap hab p ⟨a, left_mem_Icc.mpr hab.le⟩⟫_ℝ =
      ∫ t in Ioo a b,
        (⟪f t, ι (TauCeti.EvolutionSpace.value p t)⟫_ℝ -
          ⟪g t, ι (TauCeti.EvolutionSpace.value u t)⟫_ℝ) := by
  have hu_init : TauCeti.EvolutionSpace.toContinuousMap hab u ⟨a, left_mem_Icc.mpr hab.le⟩ = u₀ :=
    ((isWeakEvolutionSolution_def ι aForm hab f u₀ u).mp hu).1
  have hp_term : TauCeti.EvolutionSpace.toContinuousMap hab p ⟨b, right_mem_Icc.mpr hab.le⟩ = pT :=
    ((isWeakBackwardEvolutionSolution_def ι aForm hab g pT p).mp hp).1
  subst u₀ pT
  refine (integral_timeDeriv_add_timeDeriv_eq_sub hab u p).symm.trans (integral_congr_ae ?_)
  filter_upwards [hu.ae_forall_eq, hp.ae_forall_eq] with t htu htp
  have h1 := htu (TauCeti.EvolutionSpace.value p t)
  have h2 := htp (TauCeti.EvolutionSpace.value u t)
  have h3 := hsym (TauCeti.EvolutionSpace.value u t) (TauCeti.EvolutionSpace.value p t)
  linarith only [h1, h2, h3]

end BackwardEstimatesAndDuality

section Witness

private lemma memLp_expNeg_Ioo :
    MemLp (fun t : ℝ ↦ Real.exp (-t)) 2 (volume.restrict (Ioo (0 : ℝ) 1)) := by
  have _ : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 1)) := ⟨by simp [Real.volume_Ioo]⟩
  have hcont : Continuous fun t : ℝ ↦ Real.exp (-t) := Real.continuous_exp.comp continuous_neg
  refine MemLp.of_bound hcont.aestronglyMeasurable 1 ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_one_iff.mpr (by linarith [ht.1])

private lemma memLp_negExpNegDual_Ioo :
    MemLp (fun t : ℝ ↦ (-Real.exp (-t)) • ContinuousLinearMap.id ℝ ℝ) 2
      (volume.restrict (Ioo (0 : ℝ) 1)) := by
  have _ : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 1)) := ⟨by simp [Real.volume_Ioo]⟩
  have hcont : Continuous fun t : ℝ ↦ (-Real.exp (-t)) • ContinuousLinearMap.id ℝ ℝ :=
    (Real.continuous_exp.comp continuous_neg).neg.smul continuous_const
  refine MemLp.of_bound hcont.aestronglyMeasurable ‖ContinuousLinearMap.id ℝ ℝ‖ ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (Real.exp_pos _)]
  exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr (by linarith [ht.1]))

private lemma hasWeakLineDerivOn_expNeg_Ioo :
    TauCeti.HasWeakLineDerivOn volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩
      (fun t ↦ (ContinuousLinearMap.id ℝ ℝ).gelfandDual
        (ContinuousLinearMap.id ℝ ℝ (memLp_expNeg_Ioo.toLp (fun s : ℝ ↦ Real.exp (-s)) t)))
      (memLp_negExpNegDual_Ioo.toLp
        (fun s : ℝ ↦ (-Real.exp (-s)) • ContinuousLinearMap.id ℝ ℝ)) 1 := by
  let g : ℝ → ℝ := fun t ↦ Real.exp (-t)
  let dg : ℝ → StrongDual ℝ ℝ := fun t ↦ (-Real.exp (-t)) • ContinuousLinearMap.id ℝ ℝ
  let L : ℝ →L[ℝ] StrongDual ℝ ℝ :=
    (ContinuousLinearMap.id ℝ ℝ).gelfandDual.comp (ContinuousLinearMap.id ℝ ℝ)
  have hL_one : L 1 = ContinuousLinearMap.id ℝ ℝ :=
    ContinuousLinearMap.ext fun v ↦ by simp [L, ContinuousLinearMap.gelfandDual_apply]
  have hL_cont : Continuous (L ∘ g) :=
    L.continuous.comp (Real.continuous_exp.comp continuous_neg)
  have hdg_cont : Continuous dg :=
    (Real.continuous_exp.comp continuous_neg).neg.smul continuous_const
  have hweak_pt : TauCeti.HasWeakLineDerivOn volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩
      (fun t ↦ (ContinuousLinearMap.id ℝ ℝ).gelfandDual (ContinuousLinearMap.id ℝ ℝ (g t)))
      dg 1 := by
    refine TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt
      ((hL_cont.locallyIntegrable (μ := volume)).locallyIntegrableOn (s := Ioo (0 : ℝ) 1))
      ((hdg_cont.locallyIntegrable (μ := volume)).locallyIntegrableOn (s := Ioo (0 : ℝ) 1))
      fun t _ ↦ ?_
    have hderiv_g : HasDerivAt g (-Real.exp (-t)) t := by
      simpa [g] using ((hasDerivAt_id t).neg.exp)
    have hcomp : HasDerivAt (L ∘ g) (L (-Real.exp (-t))) t := by
      simpa using (L.hasFDerivAt.comp t hderiv_g.hasFDerivAt).hasDerivAt
    have hval : L (-Real.exp (-t)) = dg t := by
      calc L (-Real.exp (-t)) = (-Real.exp (-t)) • L 1 := by
            rw [← map_smul, smul_eq_mul, mul_one]
        _ = dg t := by rw [hL_one]
    have hcomp' : HasDerivAt (fun s ↦ (ContinuousLinearMap.id ℝ ℝ).gelfandDual
        (ContinuousLinearMap.id ℝ ℝ (g s))) (dg t) t := hval ▸ hcomp
    simpa using hcomp'.hasFDerivAt.hasLineDerivAt (v := (1 : ℝ))
  refine (hweak_pt.congr_ae ?_).congr_ae_deriv memLp_negExpNegDual_Ioo.coeFn_toLp.symm
  filter_upwards [memLp_expNeg_Ioo.coeFn_toLp] with t ht
  simp [g, ht]

/-- Concrete non-degenerate weak evolution solution on `V = H = ℝ`, `(a, b) = (0, 1)`,
`ι = id`, `aForm = mul`, `f = 0`, and `u₀ = 1`, realized explicitly by `u(t) = Real.exp (-t)`. -/
theorem exists_nontrivial_weakEvolutionSolution_witness :
    ∃ u : TauCeti.EvolutionSpace (ContinuousLinearMap.id ℝ ℝ) 0 1,
      IsWeakEvolutionSolution (ContinuousLinearMap.id ℝ ℝ)
        (ContinuousLinearMap.mul ℝ ℝ) zero_lt_one
        (0 : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) (1 : ℝ) u ∧ u ≠ 0 := by
  let u : TauCeti.EvolutionSpace (ContinuousLinearMap.id ℝ ℝ) 0 1 :=
    TauCeti.EvolutionSpace.mk
      (memLp_expNeg_Ioo.toLp (fun t : ℝ ↦ Real.exp (-t)))
      (memLp_negExpNegDual_Ioo.toLp
        (fun t : ℝ ↦ (-Real.exp (-t)) • ContinuousLinearMap.id ℝ ℝ))
      hasWeakLineDerivOn_expNeg_Ioo
  let uCont : C(Icc (0 : ℝ) 1, ℝ) :=
    ⟨fun t ↦ Real.exp (-(t : ℝ)),
      (Real.continuous_exp.comp continuous_neg).comp continuous_subtype_val⟩
  have hu_cont : TauCeti.EvolutionSpace.toContinuousMap zero_lt_one u = uCont := by
    rw [TauCeti.EvolutionSpace.toContinuousMap_eq_iff]
    filter_upwards [memLp_expNeg_Ioo.coeFn_toLp,
      ae_restrict_mem measurableSet_Ioo] with t ht hmem
    rw [TauCeti.EvolutionSpace.value_mk, ht]
    simp [uCont, projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hmem)]
  have hsol : IsWeakEvolutionSolution (ContinuousLinearMap.id ℝ ℝ)
      (ContinuousLinearMap.mul ℝ ℝ) zero_lt_one
      (0 : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) (1 : ℝ) u := by
    rw [isWeakEvolutionSolution_def]
    refine ⟨?_, fun v ↦ ?_⟩
    · rw [hu_cont]
      simp [uCont]
    · filter_upwards [memLp_negExpNegDual_Ioo.coeFn_toLp, memLp_expNeg_Ioo.coeFn_toLp,
        Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))] with t hdt hvt hz
      have htd : TauCeti.EvolutionSpace.timeDeriv u t =
          (-Real.exp (-t)) • ContinuousLinearMap.id ℝ ℝ := by
        have hmk := congrArg
          (fun x : Lp (StrongDual ℝ ℝ) 2 (volume.restrict (Ioo (0 : ℝ) 1)) ↦
            (x : ℝ → StrongDual ℝ ℝ) t)
          (TauCeti.EvolutionSpace.timeDeriv_mk
            (ι := ContinuousLinearMap.id ℝ ℝ)
            (memLp_expNeg_Ioo.toLp (fun s : ℝ ↦ Real.exp (-s)))
            (memLp_negExpNegDual_Ioo.toLp
              (fun s : ℝ ↦ (-Real.exp (-s)) • ContinuousLinearMap.id ℝ ℝ))
            hasWeakLineDerivOn_expNeg_Ioo)
        exact hmk.trans hdt
      have hval : TauCeti.EvolutionSpace.value u t = Real.exp (-t) := by
        have hmk := congrArg
          (fun x : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)) ↦ (x : ℝ → ℝ) t)
          (TauCeti.EvolutionSpace.value_mk
            (ι := ContinuousLinearMap.id ℝ ℝ)
            (memLp_expNeg_Ioo.toLp (fun s : ℝ ↦ Real.exp (-s)))
            (memLp_negExpNegDual_Ioo.toLp
              (fun s : ℝ ↦ (-Real.exp (-s)) • ContinuousLinearMap.id ℝ ℝ))
            hasWeakLineDerivOn_expNeg_Ioo)
        exact hmk.trans hvt
      rw [htd, hval, hz, smul_apply, ContinuousLinearMap.id_apply,
        ContinuousLinearMap.mul_apply', smul_eq_mul, Pi.zero_apply, inner_zero_left]
      ring
  have hu_init : TauCeti.EvolutionSpace.toContinuousMap zero_lt_one u
      ⟨0, left_mem_Icc.mpr zero_le_one⟩ = 1 :=
    ((isWeakEvolutionSolution_def (ContinuousLinearMap.id ℝ ℝ)
      (ContinuousLinearMap.mul ℝ ℝ) zero_lt_one
      (0 : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) (1 : ℝ) u).mp hsol).1
  refine ⟨u, hsol, fun hu0 ↦ ?_⟩
  have hval_zero : TauCeti.EvolutionSpace.value u = 0 := by
    rw [hu0]
    exact TauCeti.EvolutionSpace.value_zero
  have hzero_cont : TauCeti.EvolutionSpace.toContinuousMap zero_lt_one u = 0 := by
    rw [TauCeti.EvolutionSpace.toContinuousMap_eq_iff]
    filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))] with t ht
    rw [hval_zero, ht]
    simp
  have h0 : TauCeti.EvolutionSpace.toContinuousMap zero_lt_one u
      ⟨0, left_mem_Icc.mpr zero_le_one⟩ = 0 := by
    rw [hzero_cont]
    rfl
  rw [hu_init] at h0
  exact one_ne_zero h0

end Witness

end GelfandParabolic
