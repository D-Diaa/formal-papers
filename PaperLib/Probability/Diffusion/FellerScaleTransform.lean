/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.Diffusion.FellerDiffusion

import Mathlib.Topology.Order.Hom.Basic
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Probability.Martingale.Basic

/-!
# Natural-Scale Homeomorphism and Path-Law Reduction for One-Dimensional Feller Diffusions

When a scale function `u : StieltjesFunction ℝ` is continuous, strictly increasing, and satisfies
`Tendsto u atTop atTop` and `Tendsto u atBot atBot`, `u` defines an order-isomorphism (and hence
homeomorphism) `scaleOrderIso u` of `ℝ` onto `ℝ`. Changing spatial coordinates along `y = u x`
transforms Feller's generalized differential operator $D_v D_u$ into the natural-scale operator
$D_{\tilde{v}} D_{\mathrm{id}}$ with speed `naturalSpeed (scaleOrderIso u ...) v`, and establishes
an exact bijection between continuous-path Feller diffusion law families for `(u, v)` and for
`(StieltjesFunction.id, naturalSpeed (scaleOrderIso u ...) v)` under standard Lean axioms.

## Main definitions

* `PaperLib.ProbabilityTheory.scaleOrderIso`: order-isomorphism `ℝ ≃o ℝ` induced by a continuous,
  strictly increasing scale function `u` with `u(±∞) = ±∞`.
* `PaperLib.ProbabilityTheory.naturalSpeed`: pushed-forward speed `StieltjesFunction ℝ`
  `y ↦ v (e.symm y)` along an order-isomorphism `e : ℝ ≃o ℝ`.
* `PaperLib.ProbabilityTheory.pathOrderHomeomorph`: continuous-path homeomorphism
  `C(ℝ≥0, ℝ) ≃ₜ C(ℝ≥0, ℝ)` induced by post-composing paths with `e : ℝ ≃o ℝ`.
* `PaperLib.ProbabilityTheory.scaleTransformLaw`: pushforward transformation
  `y ↦ (P (e.symm y)).map (pathOrderHomeomorph e)` on continuous-path law families.

## Main results

* `PaperLib.ProbabilityTheory.strictMono_naturalSpeed`,
  `PaperLib.ProbabilityTheory.naturalSpeed_measure_eq_map`,
  `PaperLib.ProbabilityTheory.scaleOrderIso_measure_map`:
  strict monotonicity and Borel measure pushforward identities for `naturalSpeed` and
  `scaleOrderIso`.
* `PaperLib.ProbabilityTheory.hasFellerGen_iff_naturalScale`: covariance equivalence between
  `HasFellerGen u v f h` and `HasFellerGen StieltjesFunction.id (naturalSpeed e v) (f ∘ e.symm)
  (h ∘ e.symm)`.
* `PaperLib.ProbabilityTheory.isFellerDiffusion_iff_naturalScale`: equivalence between
  `IsFellerDiffusion u v P` and `IsFellerDiffusion StieltjesFunction.id (naturalSpeed e v)
  (scaleTransformLaw e P)`.
* `PaperLib.ProbabilityTheory.existsUnique_isFellerDiffusion_of_naturalScale`: reduces unique
  existence of `IsFellerDiffusion u v` under Feller's five hypotheses to unique existence on
  natural scale `(StieltjesFunction.id, w)` for strictly increasing `w`.

## References

* [W. Feller, *The parabolic differential equations and the associated semi-groups of
  transformations*][feller1952] (1952), Ann. of Math. (2) **55**, 468–519, doi:10.2307/1969644.
* [E. B. Dynkin, *Markov Processes*, Vols. I–II][dynkin1965] (1965), Grundlehren der
  mathematischen Wissenschaften **121–122**, Springer, Ch. 15, ISBN 978-3-662-00031-1.
* [O. Kallenberg, *Foundations of Modern Probability*][kallenberg2021] (2021), 3rd ed., Springer,
  Ch. 33, doi:10.1007/978-3-030-61871-1, ISBN 978-3-030-61870-4.

## Tags

Feller diffusion, scale function, natural scale, Stieltjes measure, Markov process
-/

public section

open Filter MeasureTheory Set TopologicalSpace
open _root_.ProbabilityTheory
open scoped BoundedContinuousFunction ENNReal NNReal Topology

namespace PaperLib.ProbabilityTheory

/-! ### 1. Scale order-automorphism, natural-scale speed, and path homeomorphism -/

section ScaleDefinitions

lemma surjective_of_continuous_tendsto {u : ℝ → ℝ} (hu_cont : Continuous u)
    (hu_top : Tendsto u atTop atTop) (hu_bot : Tendsto u atBot atBot) :
    Function.Surjective u := fun y ↦ by
  obtain ⟨a, ha⟩ := (hu_bot.eventually_le_atBot y).exists
  obtain ⟨b, hab, hb⟩ :=
    ((eventually_ge_atTop a).and (hu_top.eventually_ge_atTop y)).exists
  obtain ⟨x, _, hux⟩ := intermediate_value_Icc hab hu_cont.continuousOn ⟨ha, hb⟩
  exact ⟨x, hux⟩

/-- Order-isomorphism `ℝ ≃o ℝ` induced by a continuous, strictly increasing Stieltjes scale
function `u` satisfying `Tendsto u atTop atTop` and `Tendsto u atBot atBot`. -/
@[expose] noncomputable def scaleOrderIso (u : StieltjesFunction ℝ) (hu_cont : Continuous u)
    (hu_strict : StrictMono u) (hu_top : Tendsto u atTop atTop)
    (hu_bot : Tendsto u atBot atBot) : ℝ ≃o ℝ :=
  hu_strict.orderIsoOfSurjective u (surjective_of_continuous_tendsto hu_cont hu_top hu_bot)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.scaleOrderIso`. -/
lemma scaleOrderIso_def (u : StieltjesFunction ℝ) (hu_cont : Continuous u)
    (hu_strict : StrictMono u) (hu_top : Tendsto u atTop atTop)
    (hu_bot : Tendsto u atBot atBot) :
    scaleOrderIso u hu_cont hu_strict hu_top hu_bot =
      hu_strict.orderIsoOfSurjective u
        (surjective_of_continuous_tendsto hu_cont hu_top hu_bot) := rfl

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.scaleOrderIso`. -/
@[simp, grind =]
lemma scaleOrderIso_apply (u : StieltjesFunction ℝ) (hu_cont : Continuous u)
    (hu_strict : StrictMono u) (hu_top : Tendsto u atTop atTop)
    (hu_bot : Tendsto u atBot atBot) (x : ℝ) :
    scaleOrderIso u hu_cont hu_strict hu_top hu_bot x = u x := rfl

/-- Pushed-forward speed `StieltjesFunction ℝ` `y ↦ v (e.symm y)` along an order-automorphism
`e : ℝ ≃o ℝ`. -/
@[expose] noncomputable def naturalSpeed (e : ℝ ≃o ℝ) (v : StieltjesFunction ℝ) :
    StieltjesFunction ℝ where
  toFun y := v (e.symm y)
  mono' _ _ hy := v.mono (e.symm.monotone hy)
  right_continuous' y :=
    (v.right_continuous (e.symm y)).comp e.symm.continuous.continuousWithinAt
      fun _ hz ↦ e.symm.monotone hz

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.naturalSpeed` on reals. -/
lemma naturalSpeed_def (e : ℝ ≃o ℝ) (v : StieltjesFunction ℝ) :
    (naturalSpeed e v : ℝ → ℝ) = fun y ↦ v (e.symm y) := rfl

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.naturalSpeed`. -/
@[simp, grind =]
lemma naturalSpeed_apply (e : ℝ ≃o ℝ) (v : StieltjesFunction ℝ) (y : ℝ) :
    naturalSpeed e v y = v (e.symm y) := rfl

/-- If `v` is strictly increasing, then `naturalSpeed e v` is strictly increasing. -/
theorem strictMono_naturalSpeed (e : ℝ ≃o ℝ) {v : StieltjesFunction ℝ} (hv : StrictMono v) :
    StrictMono (naturalSpeed e v) :=
  hv.comp e.symm.strictMono

/-- Continuous-path homeomorphism `C(ℝ≥0, ℝ) ≃ₜ C(ℝ≥0, ℝ)` given by post-composing trajectories
with an order-automorphism `e : ℝ ≃o ℝ`. -/
@[expose] def pathOrderHomeomorph (e : ℝ ≃o ℝ) : C(ℝ≥0, ℝ) ≃ₜ C(ℝ≥0, ℝ) where
  toFun ω := ⟨fun t ↦ e (ω t), e.continuous.comp ω.continuous⟩
  invFun ω := ⟨fun t ↦ e.symm (ω t), e.symm.continuous.comp ω.continuous⟩
  left_inv ω := by ext t; exact e.symm_apply_apply (ω t)
  right_inv ω := by ext t; exact e.apply_symm_apply (ω t)
  continuous_toFun :=
    ContinuousMap.continuous_of_continuous_uncurry _ (e.continuous.comp continuous_eval)
  continuous_invFun :=
    ContinuousMap.continuous_of_continuous_uncurry _ (e.symm.continuous.comp continuous_eval)

/-- Definitional evaluation of `PaperLib.ProbabilityTheory.pathOrderHomeomorph`. -/
lemma pathOrderHomeomorph_def (e : ℝ ≃o ℝ) (ω : C(ℝ≥0, ℝ)) :
    pathOrderHomeomorph e ω = ⟨fun t ↦ e (ω t), e.continuous.comp ω.continuous⟩ := rfl

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.pathOrderHomeomorph`. -/
@[simp, grind =]
lemma pathOrderHomeomorph_apply (e : ℝ ≃o ℝ) (ω : C(ℝ≥0, ℝ)) (t : ℝ≥0) :
    pathOrderHomeomorph e ω t = e (ω t) := rfl

/-- Symmetry of `PaperLib.ProbabilityTheory.pathOrderHomeomorph` matches `e.symm`. -/
@[simp, grind =]
lemma pathOrderHomeomorph_symm (e : ℝ ≃o ℝ) :
    (pathOrderHomeomorph e).symm = pathOrderHomeomorph e.symm := rfl

/-- Scale-transformed path-law family `y ↦ (P (e.symm y)).map (pathOrderHomeomorph e)` along an
order-automorphism `e : ℝ ≃o ℝ`. -/
@[expose] noncomputable def scaleTransformLaw (e : ℝ ≃o ℝ) (P : ℝ → Measure C(ℝ≥0, ℝ)) (y : ℝ) :
    Measure C(ℝ≥0, ℝ) :=
  (P (e.symm y)).map (pathOrderHomeomorph e)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.scaleTransformLaw`. -/
lemma scaleTransformLaw_def (e : ℝ ≃o ℝ) (P : ℝ → Measure C(ℝ≥0, ℝ)) (y : ℝ) :
    scaleTransformLaw e P y = (P (e.symm y)).map (pathOrderHomeomorph e) := rfl

private lemma scaleTransformLaw_symm_cancel (e : ℝ ≃o ℝ) (P : ℝ → Measure C(ℝ≥0, ℝ)) :
    scaleTransformLaw e.symm (scaleTransformLaw e P) = P := by
  ext x : 1
  rw [scaleTransformLaw_def, scaleTransformLaw_def, e.symm_symm, e.symm_apply_apply,
    Measure.map_map (pathOrderHomeomorph e.symm).continuous.measurable
      (pathOrderHomeomorph e).continuous.measurable]
  have hcomp : (pathOrderHomeomorph e.symm : C(ℝ≥0, ℝ) → C(ℝ≥0, ℝ)) ∘ pathOrderHomeomorph e = id :=
    funext fun ω ↦ by ext t; simp
  rw [hcomp, Measure.map_id]

end ScaleDefinitions

/-! ### 2. Measure pushforward and `HasFellerGen` covariance -/

section OperatorCovariance

/-- For any order-automorphism `e : ℝ ≃o ℝ` and any `w : StieltjesFunction ℝ`, the Stieltjes Borel
measure of `naturalSpeed e w` equals the pushforward `w.measure.map e`. -/
theorem naturalSpeed_measure_eq_map (e : ℝ ≃o ℝ) (w : StieltjesFunction ℝ) :
    (naturalSpeed e w).measure = w.measure.map e := by
  have hm : Measurable (e : ℝ → ℝ) := e.continuous.measurable
  have : IsLocallyFiniteMeasure (w.measure.map e) := by
    refine ⟨fun y ↦ ⟨Ioo (y - 1) (y + 1), Ioo_mem_nhds (by linarith) (by linarith), ?_⟩⟩
    rw [Measure.map_apply hm measurableSet_Ioo]
    refine lt_of_le_of_lt
      (measure_mono (t := Ioc (e.symm (y - 1)) (e.symm (y + 1))) fun x hx ↦ ?_)
      (by simp [StieltjesFunction.measure_Ioc])
    exact ⟨e.symm_apply_lt.mpr hx.1, e.le_symm_apply.mpr hx.2.le⟩
  refine Measure.ext_of_Ioc _ _ fun a b _ ↦ ?_
  rw [StieltjesFunction.measure_Ioc, Measure.map_apply hm measurableSet_Ioc]
  have hpre : (e : ℝ → ℝ) ⁻¹' Ioc a b = Ioc (e.symm a) (e.symm b) := by
    ext x
    simp only [mem_preimage, mem_Ioc, e.symm_apply_lt, e.le_symm_apply]
  rw [hpre, StieltjesFunction.measure_Ioc, naturalSpeed_apply, naturalSpeed_apply]

/-- Pushing `u.measure` forward along `scaleOrderIso u` yields `StieltjesFunction.id.measure`. -/
theorem scaleOrderIso_measure_map (u : StieltjesFunction ℝ) (hu_cont : Continuous u)
    (hu_strict : StrictMono u) (hu_top : Tendsto u atTop atTop)
    (hu_bot : Tendsto u atBot atBot) :
    u.measure.map (scaleOrderIso u hu_cont hu_strict hu_top hu_bot) =
      StieltjesFunction.id.measure := by
  let e := scaleOrderIso u hu_cont hu_strict hu_top hu_bot
  rw [← naturalSpeed_measure_eq_map e u]
  have hid : naturalSpeed e u = StieltjesFunction.id := by
    ext y
    change u (e.symm y) = y
    exact (scaleOrderIso_apply u hu_cont hu_strict hu_top hu_bot (e.symm y)).symm.trans
      (e.apply_symm_apply y)
  rw [hid]

private lemma integrableOn_and_integral_comp_symm (e : ℝ ≃o ℝ) (w : StieltjesFunction ℝ)
    (g : ℝ → ℝ) (a b : ℝ) :
    (IntegrableOn (g ∘ e.symm) (Ioc a b) (naturalSpeed e w).measure ↔
      IntegrableOn g (Ioc (e.symm a) (e.symm b)) w.measure) ∧
      ∫ z in Ioc a b, g (e.symm z) ∂(naturalSpeed e w).measure =
        ∫ x in Ioc (e.symm a) (e.symm b), g x ∂w.measure := by
  let φ : ℝ ≃ᵐ ℝ := e.toHomeomorph.toMeasurableEquiv
  have hφ_coe : (φ : ℝ → ℝ) = e := rfl
  have hmap : (naturalSpeed e w).measure = w.measure.map φ :=
    (naturalSpeed_measure_eq_map e w).trans (by rw [hφ_coe])
  have hpre : φ ⁻¹' Ioc a b = Ioc (e.symm a) (e.symm b) := by
    ext x
    change a < e x ∧ e x ≤ b ↔ e.symm a < x ∧ x ≤ e.symm b
    rw [← e.symm_apply_lt, ← e.le_symm_apply]
  have hcomp : (g ∘ e.symm) ∘ φ = g := funext fun x ↦ congrArg g (e.symm_apply_apply x)
  constructor
  · rw [hmap, integrableOn_map_equiv φ, hcomp, hpre]
  · rw [hmap, φ.restrict_map, integral_map_equiv φ, hpre]
    refine setIntegral_congr_fun measurableSet_Ioc fun x _ ↦ ?_
    exact congrArg g (e.symm_apply_apply x)

private lemma hasFellerGen_orderIso_iff (e : ℝ ≃o ℝ) (u v : StieltjesFunction ℝ)
    (f h : ℝ → ℝ) :
    HasFellerGen u v f h ↔
      HasFellerGen (naturalSpeed e u) (naturalSpeed e v) (f ∘ e.symm) (h ∘ e.symm) := by
  rw [hasFellerGen_iff, hasFellerGen_iff]
  constructor
  · rintro ⟨D, hD_rc, hD_v, hD_u⟩
    refine ⟨D ∘ e.symm, fun y ↦ (hD_rc (e.symm y)).comp e.symm.continuous.continuousWithinAt
      (fun _ hz ↦ e.symm.monotone hz), fun a b hab ↦ ?_, fun a b hab ↦ ?_⟩
    · obtain ⟨hint, heq⟩ := hD_v (e.symm a) (e.symm b) (e.symm.monotone hab)
      obtain ⟨hiff, hint_eq⟩ := integrableOn_and_integral_comp_symm e v h a b
      exact ⟨hiff.mpr hint, heq.trans hint_eq.symm⟩
    · obtain ⟨hint, heq⟩ := hD_u (e.symm a) (e.symm b) (e.symm.monotone hab)
      obtain ⟨hiff, hint_eq⟩ := integrableOn_and_integral_comp_symm e u D a b
      exact ⟨hiff.mpr hint, heq.trans hint_eq.symm⟩
  · rintro ⟨D', hD'_rc, hD'_v, hD'_u⟩
    refine ⟨D' ∘ e, fun x ↦ (hD'_rc (e x)).comp e.continuous.continuousWithinAt
      (fun _ hz ↦ e.monotone hz), fun a' b' hab' ↦ ?_, fun a' b' hab' ↦ ?_⟩
    · obtain ⟨hint', heq'⟩ := hD'_v (e a') (e b') (e.monotone hab')
      obtain ⟨hiff, hint_eq⟩ := integrableOn_and_integral_comp_symm e v h (e a') (e b')
      simp only [e.symm_apply_apply] at hiff hint_eq
      exact ⟨hiff.mp hint', heq'.trans hint_eq⟩
    · obtain ⟨hint', heq'⟩ := hD'_u (e a') (e b') (e.monotone hab')
      obtain ⟨hiff, hint_eq⟩ := integrableOn_and_integral_comp_symm e u (D' ∘ e) (e a') (e b')
      have hD_comp : ((D' ∘ e) ∘ e.symm) = D' := funext fun y ↦ congrArg D' (e.apply_symm_apply y)
      rw [hD_comp] at hiff
      simp only [e.symm_apply_apply, Function.comp_apply, e.apply_symm_apply] at hiff hint_eq heq'
      exact ⟨hiff.mp hint', heq'.trans hint_eq⟩

/-- **Natural-scale covariance of `HasFellerGen`**: under Feller's scale hypotheses on `u`,
`HasFellerGen u v f h` holds if and only if `(f ∘ e.symm, h ∘ e.symm)` satisfies
`HasFellerGen StieltjesFunction.id (naturalSpeed e v)` for `e = scaleOrderIso u ...`. -/
theorem hasFellerGen_iff_naturalScale (u v : StieltjesFunction ℝ) (hu_cont : Continuous u)
    (hu_strict : StrictMono u) (hu_top : Tendsto u atTop atTop)
    (hu_bot : Tendsto u atBot atBot) (f h : ℝ → ℝ) :
    HasFellerGen u v f h ↔
      HasFellerGen StieltjesFunction.id
        (naturalSpeed (scaleOrderIso u hu_cont hu_strict hu_top hu_bot) v)
        (f ∘ (scaleOrderIso u hu_cont hu_strict hu_top hu_bot).symm)
        (h ∘ (scaleOrderIso u hu_cont hu_strict hu_top hu_bot).symm) := by
  let e := scaleOrderIso u hu_cont hu_strict hu_top hu_bot
  have hid : naturalSpeed e u = StieltjesFunction.id := by
    ext y
    change u (e.symm y) = y
    exact (scaleOrderIso_apply u hu_cont hu_strict hu_top hu_bot (e.symm y)).symm.trans
      (e.apply_symm_apply y)
  simpa only [hid] using hasFellerGen_orderIso_iff e u v f h

end OperatorCovariance

/-! ### 3. Equivalence of `IsFellerDiffusion` and reduction to natural scale -/

section DiffusionEquivalence

private lemma comap_pathOrderHomeomorph_pathFiltration (e : ℝ ≃o ℝ) (t : ℝ≥0) :
    MeasurableSpace.comap (pathOrderHomeomorph e) (pathFiltration ℝ t) = pathFiltration ℝ t := by
  have hle (g : ℝ ≃o ℝ) :
      MeasurableSpace.comap (pathOrderHomeomorph g) (pathFiltration ℝ t) ≤ pathFiltration ℝ t := by
    rw [pathFiltration_def]
    simp only [Filtration.natural, MeasurableSpace.comap_iSup, iSup_le_iff]
    intro s hs
    rw [MeasurableSpace.comap_comp]
    refine Measurable.comap_le ?_
    change Measurable[pathFiltration ℝ t, _] (fun ω : C(ℝ≥0, ℝ) ↦ g (ω s))
    exact g.continuous.measurable.comp
      ((measurable_eval_pathFiltration s).mono ((pathFiltration ℝ).mono hs) le_rfl)
  refine le_antisymm (hle e) fun A hA ↦
    ⟨pathOrderHomeomorph e.symm ⁻¹' A, hle e.symm _ ⟨A, hA, rfl⟩, by
      ext ω
      have hcancel : pathOrderHomeomorph e.symm (pathOrderHomeomorph e ω) = ω := by
        ext r; simp [pathOrderHomeomorph_apply]
      simp [hcancel]⟩

private lemma isFellerPathLawFamily_scaleTransformLaw (e : ℝ ≃o ℝ)
    {P : ℝ → Measure C(ℝ≥0, ℝ)} (hP : IsFellerPathLawFamily P) :
    IsFellerPathLawFamily (scaleTransformLaw e P) := by
  let Q := scaleTransformLaw e P
  have hφ : Measurable (pathOrderHomeomorph e) := (pathOrderHomeomorph e).continuous.measurable
  have hprob (y : ℝ) : IsProbabilityMeasure (Q y) := by
    have := hP.isProbabilityMeasure (e.symm y)
    exact ⟨by
      dsimp only [Q]
      rw [scaleTransformLaw_def, Measure.map_apply hφ .univ, preimage_univ, measure_univ]⟩
  have hQ_meas : Measurable Q :=
    Measure.measurable_of_measurable_coe _ fun A hA ↦ by
      rw [show (fun y : ℝ ↦ Q y A) = fun y ↦ P (e.symm y) (pathOrderHomeomorph e ⁻¹' A) from
        funext fun _ ↦ Measure.map_apply hφ hA]
      exact (Measure.measurable_coe (hφ hA)).comp
        (hP.isMarkovPathLawFamily.measurable.comp e.symm.continuous.measurable)
  refine ⟨IsMarkovPathLawFamily.mk hprob (fun y ↦ ?_) hQ_meas
    (fun s y G H M₁ M₂ hG hH hGb hHb ↦ ?_), fun F ↦ ?_⟩
  · rw [scaleTransformLaw_def, ae_map_iff hφ.aemeasurable
      (measurableSet_eq_fun (ContinuousMap.measurable_eval 0) measurable_const)]
    filter_upwards [hP.ae_eval_zero_eq (e.symm y)] with ω hω0
    simp [hω0]
  · have h1 := hP.isMarkovPathLawFamily.markov_integral s (e.symm y)
      (G := G ∘ pathOrderHomeomorph e) (H := H ∘ pathOrderHomeomorph e)
      (hG.comp hφ) (hH.comp hφ) (fun _ ↦ hGb _) (fun _ ↦ hHb _)
    have hstop (ω : C(ℝ≥0, ℝ)) :
        pathStop s (pathOrderHomeomorph e ω) = pathOrderHomeomorph e (pathStop s ω) := by
      ext r; rfl
    have hshift (ω : C(ℝ≥0, ℝ)) :
        pathShift s (pathOrderHomeomorph e ω) = pathOrderHomeomorph e (pathShift s ω) := by
      ext r; rfl
    have hL_m : Measurable (fun ω : C(ℝ≥0, ℝ) ↦ G (pathStop s ω) * H (pathShift s ω)) :=
      (hG.comp (measurable_pathStop s)).mul (hH.comp (measurable_pathShift s))
    let κ : Kernel ℝ C(ℝ≥0, ℝ) := ⟨Q, hQ_meas⟩
    have : IsMarkovKernel κ := ⟨hprob⟩
    have hR_m : Measurable (fun ω : C(ℝ≥0, ℝ) ↦ G (pathStop s ω) * ∫ ω', H ω' ∂Q (ω s)) :=
      (hG.comp (measurable_pathStop s)).mul
        ((hH.stronglyMeasurable.integral_kernel (κ := κ)).measurable.comp
          (ContinuousMap.measurable_eval s))
    rw [scaleTransformLaw_def, integral_map hφ.aemeasurable hL_m.aestronglyMeasurable,
      integral_map hφ.aemeasurable hR_m.aestronglyMeasurable]
    simp_rw [hstop, hshift]
    refine h1.trans (integral_congr_ae (.of_forall fun ω ↦ ?_))
    dsimp only [Q]
    rw [scaleTransformLaw_def, pathOrderHomeomorph_apply, e.symm_apply_apply,
      integral_map hφ.aemeasurable hH.aestronglyMeasurable]
    rfl
  · rw [show (fun y : ℝ ↦ ∫ ω, F ω ∂Q y) =
      fun y ↦ ∫ ω, F (pathOrderHomeomorph e ω) ∂P (e.symm y) from funext fun _ ↦
        integral_map hφ.aemeasurable F.continuous.measurable.aestronglyMeasurable]
    exact (hP.continuous_integral (M := ‖F‖)
      (F.continuous.comp (pathOrderHomeomorph e).continuous) fun ω ↦
        (Real.norm_eq_abs _).symm.trans_le (F.norm_coe_le_norm _)).comp e.symm.continuous

private lemma isFellerDiffusion_orderIso (e : ℝ ≃o ℝ) {u v : StieltjesFunction ℝ}
    {P : ℝ → Measure C(ℝ≥0, ℝ)} (hP : IsFellerDiffusion u v P) :
    IsFellerDiffusion (naturalSpeed e u) (naturalSpeed e v) (scaleTransformLaw e P) := by
  let Q := scaleTransformLaw e P
  have hQ_feller := isFellerPathLawFamily_scaleTransformLaw e hP.isFellerPathLawFamily
  refine isFellerDiffusion_iff _ _ _ |>.mpr ⟨hQ_feller, fun y f' h' hfg' hh' hf'_bdd hh'_bdd ↦ ?_⟩
  have := hP.isProbabilityMeasure (e.symm y)
  have := hQ_feller.isProbabilityMeasure y
  obtain ⟨Mf, hMf⟩ := hf'_bdd
  obtain ⟨Mh, hMh⟩ := hh'_bdd
  have hfg : HasFellerGen u v (f' ∘ e) (h' ∘ e) := by
    rw [hasFellerGen_orderIso_iff e u v (f' ∘ e) (h' ∘ e)]
    have hf_eq : (f' ∘ e) ∘ e.symm = f' := funext fun z ↦ congrArg f' (e.apply_symm_apply z)
    have hh_eq : (h' ∘ e) ∘ e.symm = h' := funext fun z ↦ congrArg h' (e.apply_symm_apply z)
    rwa [hf_eq, hh_eq]
  have hM := hP.martingale (e.symm y) hfg (hh'.comp e.continuous)
    ⟨Mf, fun x ↦ hMf (e x)⟩ ⟨Mh, fun x ↦ hMh (e x)⟩
  let M' : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ := fun t ω ↦
    f' (ω t) - f' (ω 0) - ∫ s in (0 : ℝ)..(t : ℝ), h' (ω s.toNNReal)
  let M : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ := fun t ω ↦
    (f' ∘ e) (ω t) - (f' ∘ e) (ω 0) - ∫ s in (0 : ℝ)..(t : ℝ), (h' ∘ e) (ω s.toNNReal)
  have hM_comp (t : ℝ≥0) (ω : C(ℝ≥0, ℝ)) : M' t (pathOrderHomeomorph e ω) = M t ω := rfl
  have hφ : Measurable (pathOrderHomeomorph e) := (pathOrderHomeomorph e).continuous.measurable
  have hM'_adp : StronglyAdapted (pathFiltration ℝ) M' := fun t ↦ by
    have hm_inv : Measurable[pathFiltration ℝ t, pathFiltration ℝ t]
        (pathOrderHomeomorph e.symm) := by
      rw [measurable_iff_comap_le, comap_pathOrderHomeomorph_pathFiltration]
    have hEq : M' t = M t ∘ pathOrderHomeomorph e.symm := funext fun ω ↦ by
      simp only [M', M, Function.comp_apply, pathOrderHomeomorph_apply, e.apply_symm_apply]
    exact hEq ▸ (hM.stronglyAdapted t).comp_measurable hm_inv
  have hM'_int (t : ℝ≥0) : Integrable (M' t) (Q y) := by
    rw [show Q y = (P (e.symm y)).map (pathOrderHomeomorph e) from rfl,
      integrable_map_measure ((hM'_adp t).mono ((pathFiltration ℝ).le t)).aestronglyMeasurable
        hφ.aemeasurable]
    exact (hM.integrable t).congr (.of_forall fun ω ↦ (hM_comp t ω).symm)
  refine (hM'_adp.martingale_iff_setIntegral_eq hM'_int).mpr fun s t hst A hA ↦ ?_
  have hA_pre : MeasurableSet[pathFiltration ℝ s] (pathOrderHomeomorph e ⁻¹' A) := by
    have hm : Measurable[pathFiltration ℝ s, pathFiltration ℝ s] (pathOrderHomeomorph e) := by
      rw [measurable_iff_comap_le, comap_pathOrderHomeomorph_pathFiltration]
    exact hm hA
  have hA_m : MeasurableSet A := (pathFiltration ℝ).le s A hA
  have heq_set (r : ℝ≥0) : ∫ ω in A, M' r ω ∂Q y =
      ∫ ω in pathOrderHomeomorph e ⁻¹' A, M r ω ∂P (e.symm y) := by
    rw [show Q y = (P (e.symm y)).map (pathOrderHomeomorph e) from rfl,
      setIntegral_map hA_m (((hM'_adp r).mono ((pathFiltration ℝ).le r)).aestronglyMeasurable)
        hφ.aemeasurable]
    exact setIntegral_congr_fun (hφ hA_m) fun ω _ ↦ hM_comp r ω
  rw [heq_set t, heq_set s]
  exact hM.setIntegral_eq hst hA_pre

/-- **Scale-transformation equivalence of `IsFellerDiffusion`**: under Feller's scale hypotheses on
`u`, `P` is a Feller diffusion for `(u, v)` if and only if `scaleTransformLaw e P` is a Feller
diffusion for `(StieltjesFunction.id, naturalSpeed e v)` with `e = scaleOrderIso u ...`. -/
theorem isFellerDiffusion_iff_naturalScale (u v : StieltjesFunction ℝ) (hu_cont : Continuous u)
    (hu_strict : StrictMono u) (hu_top : Tendsto u atTop atTop)
    (hu_bot : Tendsto u atBot atBot) (P : ℝ → Measure C(ℝ≥0, ℝ)) :
    IsFellerDiffusion u v P ↔
      IsFellerDiffusion StieltjesFunction.id
        (naturalSpeed (scaleOrderIso u hu_cont hu_strict hu_top hu_bot) v)
        (scaleTransformLaw (scaleOrderIso u hu_cont hu_strict hu_top hu_bot) P) := by
  let e := scaleOrderIso u hu_cont hu_strict hu_top hu_bot
  have hid : naturalSpeed e u = StieltjesFunction.id := by
    ext y
    change u (e.symm y) = y
    exact (scaleOrderIso_apply u hu_cont hu_strict hu_top hu_bot (e.symm y)).symm.trans
      (e.apply_symm_apply y)
  constructor
  · intro hP
    exact hid ▸ isFellerDiffusion_orderIso e hP
  · intro hQ
    have hP' := isFellerDiffusion_orderIso e.symm (u := StieltjesFunction.id)
      (v := naturalSpeed e v) hQ
    have hu_back : naturalSpeed e.symm StieltjesFunction.id = u := by
      ext x; exact (scaleOrderIso_apply u hu_cont hu_strict hu_top hu_bot x)
    have hv_back : naturalSpeed e.symm (naturalSpeed e v) = v := by
      ext x; change v (e.symm (e x)) = v x; rw [e.symm_apply_apply]
    rwa [hu_back, hv_back, scaleTransformLaw_symm_cancel e P] at hP'

/-- **Reduction of unique existence to natural scale**: if unique existence of `IsFellerDiffusion`
holds on natural scale `(StieltjesFunction.id, w)` for every strictly increasing `w`, then unique
existence holds for every `(u, v)` satisfying Feller's five regularity and non-explosion
hypotheses. -/
theorem existsUnique_isFellerDiffusion_of_naturalScale
    (h_nat : ∀ w : StieltjesFunction ℝ, StrictMono w →
      ∃! Q : ℝ → Measure C(ℝ≥0, ℝ), IsFellerDiffusion StieltjesFunction.id w Q)
    (u v : StieltjesFunction ℝ) (hu_cont : Continuous u) (hu_strict : StrictMono u)
    (hv_strict : StrictMono v) (hu_top : Tendsto u atTop atTop)
    (hu_bot : Tendsto u atBot atBot) :
    ∃! P : ℝ → Measure C(ℝ≥0, ℝ), IsFellerDiffusion u v P := by
  let e := scaleOrderIso u hu_cont hu_strict hu_top hu_bot
  obtain ⟨Q, hQ, hQ_uniq⟩ := h_nat (naturalSpeed e v) (strictMono_naturalSpeed e hv_strict)
  refine ⟨scaleTransformLaw e.symm Q, ?_, fun P' hP' ↦ ?_⟩
  · dsimp only
    rw [isFellerDiffusion_iff_naturalScale u v hu_cont hu_strict hu_top hu_bot]
    change IsFellerDiffusion _ _ (scaleTransformLaw e (scaleTransformLaw e.symm Q))
    have hcancel := scaleTransformLaw_symm_cancel e.symm Q
    rw [e.symm_symm] at hcancel
    rwa [hcancel]
  · have hQ' : IsFellerDiffusion StieltjesFunction.id (naturalSpeed e v) (scaleTransformLaw e P') :=
      (isFellerDiffusion_iff_naturalScale u v hu_cont hu_strict hu_top hu_bot P').mp hP'
    have heq := hQ_uniq (scaleTransformLaw e P') hQ'
    calc P' = scaleTransformLaw e.symm (scaleTransformLaw e P') :=
          (scaleTransformLaw_symm_cancel e P').symm
      _ = scaleTransformLaw e.symm Q := by rw [heq]

end DiffusionEquivalence

end PaperLib.ProbabilityTheory
