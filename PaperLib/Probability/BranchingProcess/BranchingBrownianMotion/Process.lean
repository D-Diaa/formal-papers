module

public import PaperLib.Probability.BranchingProcess.TreeMeasure
public import PaperLib.Probability.BrownianMotion.ReflectionHitting.FirstPassage
public import PaperLib.Probability.FunctionalLimit.Donsker
public import Mathlib.Probability.Distributions.Exponential

import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Canonical Ulam–Harris Branching Brownian Motion, Hitting Events, and Boundary Bounds

Constructs one-dimensional branching Brownian motion directly on the canonical Ulam–Harris product
space `List ℕ → ℕ × ℝ × (ℕ → C(unitInterval, ℝ))` equipped with
`PaperLib.ProbabilityTheory.bbmMeasure`, and establishes measure preservation under subtree
shifts, offspring projection, and spatial reflection, Borel measurability of hitting, extinction,
and origin-absorbed multiplicative functionals, reflection symmetry, boundary values, monotonicity,
and finite-horizon sandwich bounds.

## Main declarations

- `PaperLib.ProbabilityTheory.BBMSample`, `PaperLib.ProbabilityTheory.bbmNodeMeasure`,
  `PaperLib.ProbabilityTheory.bbmMeasure`,
  `PaperLib.ProbabilityTheory.isProbabilityMeasure_bbmNodeMeasure`,
  `PaperLib.ProbabilityTheory.isProbabilityMeasure_bbmMeasure`,
  `PaperLib.ProbabilityTheory.bbmOffspring`, `PaperLib.ProbabilityTheory.bbmLifetime`,
  `PaperLib.ProbabilityTheory.bbmWiener`, `PaperLib.ProbabilityTheory.bbmShift`,
  `PaperLib.ProbabilityTheory.bbmReflect`,
  `PaperLib.ProbabilityTheory.measurePreserving_bbmShift`,
  `PaperLib.ProbabilityTheory.measurePreserving_bbmOffspring`,
  `PaperLib.ProbabilityTheory.measurePreserving_bbmReflect`.
- `PaperLib.ProbabilityTheory.bbmLifeDur`, `PaperLib.ProbabilityTheory.bbmBirthTime`,
  `PaperLib.ProbabilityTheory.bbmDeathTime`, `PaperLib.ProbabilityTheory.bbmDisp`,
  `PaperLib.ProbabilityTheory.bbmBirthPos`, `PaperLib.ProbabilityTheory.bbmPos`,
  `PaperLib.ProbabilityTheory.bbmReachesEver`, `PaperLib.ProbabilityTheory.bbmReachesBy`,
  `PaperLib.ProbabilityTheory.bbmExtinctBy`,
  `PaperLib.ProbabilityTheory.measurableSet_bbmReachesEver`,
  `PaperLib.ProbabilityTheory.measurableSet_bbmReachesBy`,
  `PaperLib.ProbabilityTheory.measurableSet_bbmExtinctBy`.
- `PaperLib.ProbabilityTheory.bbmNeverReachProb`,
  `PaperLib.ProbabilityTheory.bbmNeverReachByProb`,
  `PaperLib.ProbabilityTheory.bbmExtinctNeverReachProb`,
  `PaperLib.ProbabilityTheory.bbmExtinctNeverReachEverProb`,
  `PaperLib.ProbabilityTheory.bbmActiveAt`, `PaperLib.ProbabilityTheory.bbmAbsorbedProd`,
  `PaperLib.ProbabilityTheory.measurable_bbmAbsorbedProd`,
  `PaperLib.ProbabilityTheory.bbmAbsorbedExpectation`,
  `PaperLib.ProbabilityTheory.bbmAbsorbedExpectation_zero_left`.
- `PaperLib.ProbabilityTheory.bbmNeverReachProb_neg`,
  `PaperLib.ProbabilityTheory.bbmNeverReachOriginProb_eq`,
  `PaperLib.ProbabilityTheory.bbmNeverReachProb_zero`,
  `PaperLib.ProbabilityTheory.bbmNeverReachProb_mem_Icc`,
  `PaperLib.ProbabilityTheory.monotoneOn_bbmNeverReachProb`,
  `PaperLib.ProbabilityTheory.antitoneOn_bbmNeverReachProb`,
  `PaperLib.ProbabilityTheory.measurable_bbmNeverReachProb`,
  `PaperLib.ProbabilityTheory.bbmExtinctNeverReachProb_zero_left`,
  `PaperLib.ProbabilityTheory.bbmExtinctNeverReachProb_zero_right`,
  `PaperLib.ProbabilityTheory.bbmNeverReachByProb_zero_left`,
  `PaperLib.ProbabilityTheory.bbmNeverReachByProb_zero_right`,
  `PaperLib.ProbabilityTheory.bbmExtinctNeverReachProb_le_bbmNeverReachProb`,
  `PaperLib.ProbabilityTheory.bbmNeverReachProb_le_bbmNeverReachByProb`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal MeasureTheory NNReal Topology

namespace PaperLib.ProbabilityTheory

/-! ### 1. Sample space, product measures, coordinates, shifts, and symmetry -/

section SampleSpaceAndMeasures

/-- Canonical Ulam–Harris sample space for one-dimensional branching Brownian motion. -/
abbrev BBMSample : Type := List ℕ → ℕ × ℝ × (ℕ → C(unitInterval, ℝ))

/-- Single-node product measure `μ.prod ((expMeasure lam).prod stdWienerInfinitePi)`. -/
def bbmNodeMeasure (μ : Measure ℕ) (lam : ℝ) :
    Measure (ℕ × ℝ × (ℕ → C(unitInterval, ℝ))) :=
  μ.prod ((expMeasure lam).prod stdWienerInfinitePi)

/-- Definitional expansion of `bbmNodeMeasure`. -/
theorem bbmNodeMeasure_def (μ : Measure ℕ) (lam : ℝ) :
    bbmNodeMeasure μ lam = μ.prod ((expMeasure lam).prod stdWienerInfinitePi) := by rfl

/-- Canonical Ulam–Harris product measure for branching Brownian motion. -/
def bbmMeasure (μ : Measure ℕ) (lam : ℝ) : Measure BBMSample :=
  Measure.infinitePi fun _ : List ℕ ↦ bbmNodeMeasure μ lam

/-- Definitional expansion of `bbmMeasure`. -/
theorem bbmMeasure_def (μ : Measure ℕ) (lam : ℝ) :
    bbmMeasure μ lam = Measure.infinitePi fun _ : List ℕ ↦ bbmNodeMeasure μ lam := by rfl

/-- `bbmNodeMeasure μ lam` is a probability measure whenever `μ` is a probability measure and
`0 < lam`. -/
theorem isProbabilityMeasure_bbmNodeMeasure (μ : Measure ℕ) [IsProbabilityMeasure μ]
    {lam : ℝ} (hlam : 0 < lam) : IsProbabilityMeasure (bbmNodeMeasure μ lam) := by
  let _ : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam
  rw [bbmNodeMeasure_def]; infer_instance

/-- `bbmMeasure μ lam` is a probability measure whenever `μ` is a probability measure and
`0 < lam`. -/
theorem isProbabilityMeasure_bbmMeasure (μ : Measure ℕ) [IsProbabilityMeasure μ]
    {lam : ℝ} (hlam : 0 < lam) : IsProbabilityMeasure (bbmMeasure μ lam) := by
  let _ := isProbabilityMeasure_bbmNodeMeasure μ hlam
  rw [bbmMeasure_def]; infer_instance

/-- Offspring count at node `u`. -/
def bbmOffspring (ω : BBMSample) (u : List ℕ) : ℕ := (ω u).1

/-- Definitional expansion of `bbmOffspring`. -/
theorem bbmOffspring_def (ω : BBMSample) : bbmOffspring ω = fun u ↦ (ω u).1 := by rfl

@[simp, grind =]
theorem bbmOffspring_apply (ω : BBMSample) (u : List ℕ) : bbmOffspring ω u = (ω u).1 := by rfl

/-- Raw exponential lifetime coordinate at node `u`. -/
def bbmLifetime (ω : BBMSample) (u : List ℕ) : ℝ := (ω u).2.1

/-- Definitional expansion of `bbmLifetime`. -/
theorem bbmLifetime_def (ω : BBMSample) : bbmLifetime ω = fun u ↦ (ω u).2.1 := by rfl

@[simp, grind =]
theorem bbmLifetime_apply (ω : BBMSample) (u : List ℕ) : bbmLifetime ω u = (ω u).2.1 := by rfl

/-- Driving Wiener path sequence at node `u`. -/
def bbmWiener (ω : BBMSample) (u : List ℕ) : ℕ → C(unitInterval, ℝ) := (ω u).2.2

/-- Definitional expansion of `bbmWiener`. -/
theorem bbmWiener_def (ω : BBMSample) : bbmWiener ω = fun u ↦ (ω u).2.2 := by rfl

@[simp, grind =]
theorem bbmWiener_apply (ω : BBMSample) (u : List ℕ) : bbmWiener ω u = (ω u).2.2 := by rfl

/-- Subtree shift `θ_v ω` rooted at `v : List ℕ`. -/
def bbmShift (v : List ℕ) (ω : BBMSample) : BBMSample := fun u ↦ ω (v ++ u)

/-- Definitional expansion of `bbmShift`. -/
theorem bbmShift_def (v : List ℕ) (ω : BBMSample) : bbmShift v ω = fun u ↦ ω (v ++ u) := by rfl

@[simp, grind =]
theorem bbmShift_apply (v : List ℕ) (ω : BBMSample) (u : List ℕ) :
    bbmShift v ω u = ω (v ++ u) := by rfl

@[simp, grind =]
theorem bbmShift_nil (ω : BBMSample) : bbmShift [] ω = ω := by rfl

@[simp, grind =]
theorem bbmShift_append (v w : List ℕ) (ω : BBMSample) :
    bbmShift (v ++ w) ω = bbmShift w (bbmShift v ω) := by ext u <;> simp [List.append_assoc]

@[simp, grind =]
theorem bbmOffspring_bbmShift (v : List ℕ) (ω : BBMSample) :
    bbmOffspring (bbmShift v ω) = ulamHarrisShift v (bbmOffspring ω) := by rfl

/-- Spatial reflection negating all driving Wiener paths while keeping offspring and lifetimes. -/
def bbmReflect (ω : BBMSample) : BBMSample := fun u ↦ ((ω u).1, (ω u).2.1, -(ω u).2.2)

/-- Definitional expansion of `bbmReflect`. -/
theorem bbmReflect_def (ω : BBMSample) :
    bbmReflect ω = fun u ↦ ((ω u).1, (ω u).2.1, -(ω u).2.2) := by rfl

@[simp, grind =]
theorem bbmReflect_apply (ω : BBMSample) (u : List ℕ) :
    bbmReflect ω u = ((ω u).1, (ω u).2.1, -(ω u).2.2) := by rfl

@[simp, grind =]
theorem bbmReflect_bbmReflect (ω : BBMSample) : bbmReflect (bbmReflect ω) = ω := by ext u <;> simp

@[simp, grind =]
theorem bbmOffspring_bbmReflect (ω : BBMSample) :
    bbmOffspring (bbmReflect ω) = bbmOffspring ω := by rfl

@[simp, grind =]
theorem bbmLifetime_bbmReflect (ω : BBMSample) :
    bbmLifetime (bbmReflect ω) = bbmLifetime ω := by rfl

@[simp, grind =]
theorem bbmShift_bbmReflect (v : List ℕ) (ω : BBMSample) :
    bbmShift v (bbmReflect ω) = bbmReflect (bbmShift v ω) := by rfl

/-- Measurability of offspring evaluation at node `u`. -/
@[fun_prop]
theorem measurable_bbmOffspring_eval (u : List ℕ) :
    Measurable fun ω : BBMSample ↦ bbmOffspring ω u :=
  measurable_fst.comp (measurable_pi_apply u)

/-- Measurability of the full offspring tree projection `bbmOffspring`. -/
@[fun_prop]
theorem measurable_bbmOffspring : Measurable bbmOffspring :=
  measurable_pi_iff.mpr measurable_bbmOffspring_eval

/-- Measurability of raw lifetime evaluation at node `u`. -/
@[fun_prop]
theorem measurable_bbmLifetime_eval (u : List ℕ) :
    Measurable fun ω : BBMSample ↦ bbmLifetime ω u :=
  measurable_fst.comp (measurable_snd.comp (measurable_pi_apply u))

/-- Measurability of Wiener sequence evaluation at node `u`. -/
@[fun_prop]
theorem measurable_bbmWiener_eval (u : List ℕ) :
    Measurable fun ω : BBMSample ↦ bbmWiener ω u :=
  measurable_snd.comp (measurable_snd.comp (measurable_pi_apply u))

/-- Measurability of the subtree shift `bbmShift v`. -/
@[fun_prop]
theorem measurable_bbmShift (v : List ℕ) : Measurable (bbmShift v) :=
  measurable_pi_iff.mpr fun u ↦ measurable_pi_apply (v ++ u)

private lemma measurable_neg_wienerSeq :
    Measurable fun w : ℕ → C(unitInterval, ℝ) ↦ -w :=
  measurable_pi_iff.mpr fun k ↦
    (continuous_neg : Continuous fun γ : C(unitInterval, ℝ) ↦ -γ).measurable.comp
      (measurable_pi_apply k)

/-- Measurability of spatial reflection `bbmReflect`. -/
@[fun_prop]
theorem measurable_bbmReflect : Measurable bbmReflect :=
  measurable_pi_iff.mpr fun u ↦
    (measurable_bbmOffspring_eval u).prodMk <|
      (measurable_bbmLifetime_eval u).prodMk <|
        measurable_neg_wienerSeq.comp (measurable_bbmWiener_eval u)

/-- Coordinate evaluation `ω ↦ ω u` preserves `bbmMeasure μ lam` onto `bbmNodeMeasure μ lam`. -/
theorem measurePreserving_eval_bbmMeasure (μ : Measure ℕ) [IsProbabilityMeasure μ]
    {lam : ℝ} (hlam : 0 < lam) (u : List ℕ) :
    MeasurePreserving (fun ω : BBMSample ↦ ω u) (bbmMeasure μ lam) (bbmNodeMeasure μ lam) := by
  let _ := isProbabilityMeasure_bbmNodeMeasure μ hlam
  exact measurePreserving_eval_infinitePi (fun _ : List ℕ ↦ bbmNodeMeasure μ lam) u

/-- Subtree shift `bbmShift v` preserves `bbmMeasure μ lam`. -/
theorem measurePreserving_bbmShift (μ : Measure ℕ) [IsProbabilityMeasure μ]
    {lam : ℝ} (hlam : 0 < lam) (v : List ℕ) :
    MeasurePreserving (bbmShift v) (bbmMeasure μ lam) (bbmMeasure μ lam) where
  measurable := measurable_bbmShift v
  map_eq := by
    let _ := isProbabilityMeasure_bbmNodeMeasure μ hlam
    rw [show bbmShift v = fun (ω : BBMSample) u ↦ ω (v ++ u) from rfl, bbmMeasure_def]
    exact Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : List ℕ ↦ bbmNodeMeasure μ lam)
      (f := fun u ↦ v ++ u) (fun _ _ h ↦ List.append_cancel_left h)

/-- Offspring projection `bbmOffspring` pushes `bbmMeasure μ lam` forward to `gwTreeMeasure μ`. -/
theorem measurePreserving_bbmOffspring (μ : Measure ℕ) [IsProbabilityMeasure μ]
    {lam : ℝ} (hlam : 0 < lam) :
    MeasurePreserving bbmOffspring (bbmMeasure μ lam) (gwTreeMeasure μ) where
  measurable := measurable_bbmOffspring
  map_eq := by
    let _ := isProbabilityMeasure_expMeasure hlam
    let _ := isProbabilityMeasure_bbmNodeMeasure μ hlam
    rw [show bbmOffspring = fun (ω : BBMSample) u ↦ (ω u).1 from rfl,
      bbmMeasure_def, gwTreeMeasure_def]
    have hfst : (bbmNodeMeasure μ lam).map Prod.fst = μ := by
      rw [bbmNodeMeasure_def]; simp [Measure.map_fst_prod]
    simpa [hfst] using Measure.infinitePi_map_pi (fun _ : List ℕ ↦ bbmNodeMeasure μ lam)
      (f := fun _ ↦ Prod.fst) (fun _ ↦ measurable_fst)

private lemma stdWienerMeasure_map_neg :
    (stdWienerMeasure : Measure C(unitInterval, ℝ)).map
      (fun γ : C(unitInterval, ℝ) ↦ -γ) = stdWienerMeasure := by
  have hW : IsWienerMeasure 1 (stdWienerMeasure : Measure C(unitInterval, ℝ)) :=
    isWienerMeasure_wienerMeasure 1
  refine eq_wienerMeasure_of_isWienerMeasure (isWienerMeasure_iff.mpr fun J ↦ ?_)
  rw [Measure.map_map (ContinuousMap.continuous_evalFinset J).measurable continuous_neg.measurable,
    show ContinuousMap.evalFinset J ∘ (fun γ : C(unitInterval, ℝ) ↦ -γ) =
      (fun x : J → ℝ ↦ -x) ∘ ContinuousMap.evalFinset J by ext; simp,
    ← Measure.map_map continuous_neg.measurable
      (ContinuousMap.continuous_evalFinset J).measurable, hW.map_evalFinset J]
  have h_lp : ((wienerFDD 1 J).map (fun x : J → ℝ ↦ -x)).map (WithLp.toLp 2) =
      (wienerFDD 1 J).map (WithLp.toLp 2) := by
    refine Measure.ext_of_charFun ?_; ext ξ
    rw [Measure.map_map (PiLp.continuous_toLp 2 _).measurable continuous_neg.measurable,
      show (WithLp.toLp 2 : (J → ℝ) → EuclideanSpace ℝ J) ∘ (fun x : J → ℝ ↦ -x) =
        (fun y : EuclideanSpace ℝ J ↦ -y) ∘ WithLp.toLp 2 from funext fun _ ↦ rfl,
      ← Measure.map_map continuous_neg.measurable (PiLp.continuous_toLp 2 _).measurable,
      charFun_apply, integral_map continuous_neg.measurable.aemeasurable (by fun_prop)]
    have hinner : ∀ y : EuclideanSpace ℝ J, inner ℝ (-y) ξ = inner ℝ y (-ξ) := fun y ↦ by
      rw [inner_neg_left, inner_neg_right]
    simp_rw [hinner, ← charFun_apply, charFun_map_toLp_wienerFDD]
    congr 2; rw [neg_inj]; refine congrArg Complex.ofReal (congrArg (_ * ·) ?_)
    exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by
      simp only [PiLp.neg_apply]; ring
  have h_inv (ν : Measure (J → ℝ)) :
      (ν.map (WithLp.toLp 2)).map WithLp.ofLp = ν := by
    rw [Measure.map_map (PiLp.continuous_ofLp 2 _).measurable
      (PiLp.continuous_toLp 2 _).measurable]
    simp [Function.comp_def]
  rw [← h_inv ((wienerFDD 1 J).map (fun x : J → ℝ ↦ -x)), h_lp, h_inv]

/-- Spatial reflection `bbmReflect` preserves `bbmMeasure μ lam`. -/
theorem measurePreserving_bbmReflect (μ : Measure ℕ) [IsProbabilityMeasure μ]
    {lam : ℝ} (hlam : 0 < lam) :
    MeasurePreserving bbmReflect (bbmMeasure μ lam) (bbmMeasure μ lam) where
  measurable := measurable_bbmReflect
  map_eq := by
    let _ := isProbabilityMeasure_expMeasure hlam
    let _ := isProbabilityMeasure_bbmNodeMeasure μ hlam
    have hneg_w : stdWienerInfinitePi.map (fun w : ℕ → C(unitInterval, ℝ) ↦ -w) =
        stdWienerInfinitePi := by
      rw [show (fun w : ℕ → C(unitInterval, ℝ) ↦ -w) = fun w k ↦ -w k from rfl,
        stdWienerInfinitePi_def]
      simpa [stdWienerMeasure_map_neg] using Measure.infinitePi_map_pi
        (fun _ : ℕ ↦ (stdWienerMeasure : Measure C(unitInterval, ℝ)))
        (f := fun _ γ ↦ -γ) (fun _ ↦ continuous_neg.measurable)
    let g : ℕ × ℝ × (ℕ → C(unitInterval, ℝ)) → ℕ × ℝ × (ℕ → C(unitInterval, ℝ)) :=
      Prod.map id (Prod.map id fun w ↦ -w)
    have hg_meas : Measurable g :=
      measurable_id.prodMap (measurable_id.prodMap measurable_neg_wienerSeq)
    have hg_map : (bbmNodeMeasure μ lam).map g = bbmNodeMeasure μ lam := by
      rw [bbmNodeMeasure_def]
      dsimp only [g]
      rw [← Measure.map_prod_map _ _ measurable_id (measurable_id.prodMap measurable_neg_wienerSeq),
        Measure.map_id, ← Measure.map_prod_map _ _ measurable_id measurable_neg_wienerSeq,
        Measure.map_id, hneg_w]
    rw [show bbmReflect = fun (ω : BBMSample) u ↦ g (ω u) from rfl, bbmMeasure_def]
    simpa [hg_map] using Measure.infinitePi_map_pi (fun _ : List ℕ ↦ bbmNodeMeasure μ lam)
      (f := fun _ ↦ g) (fun _ ↦ hg_meas)

end SampleSpaceAndMeasures

/-! ### 2. Birth/death times, spatial trajectories, hitting/extinction events, measurability -/

section TrajectoriesAndEvents

/-- Non-negative lifetime duration `max 0 (bbmLifetime ω u)` at node `u`. -/
def bbmLifeDur (ω : BBMSample) (u : List ℕ) : ℝ := max 0 (bbmLifetime ω u)

/-- Definitional expansion of `bbmLifeDur`. -/
theorem bbmLifeDur_def (ω : BBMSample) (u : List ℕ) :
    bbmLifeDur ω u = max 0 (bbmLifetime ω u) := by rfl

/-- Non-negativity of `bbmLifeDur`. -/
theorem bbmLifeDur_nonneg (ω : BBMSample) (u : List ℕ) : 0 ≤ bbmLifeDur ω u := le_max_left 0 _

@[simp, grind =]
theorem bbmLifeDur_bbmShift (v : List ℕ) (ω : BBMSample) (u : List ℕ) :
    bbmLifeDur (bbmShift v ω) u = bbmLifeDur ω (v ++ u) := by rfl

@[simp, grind =]
theorem bbmLifeDur_bbmReflect (ω : BBMSample) (u : List ℕ) :
    bbmLifeDur (bbmReflect ω) u = bbmLifeDur ω u := by rfl

/-- Measurability of `bbmLifeDur` at node `u`. -/
@[fun_prop]
theorem measurable_bbmLifeDur (u : List ℕ) : Measurable fun ω : BBMSample ↦ bbmLifeDur ω u :=
  measurable_const.max (measurable_bbmLifetime_eval u)

/-- Birth time of Ulam–Harris particle `u`. -/
def bbmBirthTime (ω : BBMSample) : List ℕ → ℝ
  | [] => 0
  | i :: u => bbmLifeDur ω [] + bbmBirthTime (bbmShift [i] ω) u

@[simp, grind =]
theorem bbmBirthTime_nil (ω : BBMSample) : bbmBirthTime ω [] = 0 := by rfl

@[simp, grind =]
theorem bbmBirthTime_cons (ω : BBMSample) (i : ℕ) (u : List ℕ) :
    bbmBirthTime ω (i :: u) = bbmLifeDur ω [] + bbmBirthTime (bbmShift [i] ω) u := by rfl

/-- Non-negativity of `bbmBirthTime`. -/
theorem bbmBirthTime_nonneg (ω : BBMSample) : ∀ u : List ℕ, 0 ≤ bbmBirthTime ω u
  | [] => le_rfl
  | i :: u => add_nonneg (bbmLifeDur_nonneg ω []) (bbmBirthTime_nonneg (bbmShift [i] ω) u)

/-- Additive cocycle identity for `bbmBirthTime` under prefix concatenation. -/
theorem bbmBirthTime_append (ω : BBMSample) (v u : List ℕ) :
    bbmBirthTime ω (v ++ u) = bbmBirthTime ω v + bbmBirthTime (bbmShift v ω) u := by
  induction v generalizing ω with
  | nil => simp
  | cons i w ih =>
    simp only [List.cons_append, bbmBirthTime_cons]
    rw [ih (bbmShift [i] ω), ← bbmShift_append, List.singleton_append, add_assoc]

@[simp, grind =]
theorem bbmBirthTime_bbmReflect (ω : BBMSample) :
    ∀ u : List ℕ, bbmBirthTime (bbmReflect ω) u = bbmBirthTime ω u
  | [] => rfl
  | i :: u => by simp [bbmBirthTime_bbmReflect (bbmShift [i] ω) u]

/-- Measurability of `bbmBirthTime` at node `u`. -/
@[fun_prop]
theorem measurable_bbmBirthTime : ∀ u : List ℕ, Measurable fun ω : BBMSample ↦ bbmBirthTime ω u
  | [] => measurable_const
  | i :: u => (measurable_bbmLifeDur []).add
      ((measurable_bbmBirthTime u).comp (measurable_bbmShift [i]))

/-- Death time `bbmBirthTime ω u + bbmLifeDur ω u` of Ulam–Harris particle `u`. -/
def bbmDeathTime (ω : BBMSample) (u : List ℕ) : ℝ := bbmBirthTime ω u + bbmLifeDur ω u

/-- Definitional expansion of `bbmDeathTime`. -/
theorem bbmDeathTime_def (ω : BBMSample) (u : List ℕ) :
    bbmDeathTime ω u = bbmBirthTime ω u + bbmLifeDur ω u := by rfl

/-- Every particle's birth time is at most its death time. -/
theorem bbmBirthTime_le_bbmDeathTime (ω : BBMSample) (u : List ℕ) :
    bbmBirthTime ω u ≤ bbmDeathTime ω u := le_add_of_nonneg_right (bbmLifeDur_nonneg ω u)

/-- A child `u ++ [i]` is born at the death time of its parent `u`. -/
theorem bbmBirthTime_snoc (ω : BBMSample) (u : List ℕ) (i : ℕ) :
    bbmBirthTime ω (u ++ [i]) = bbmDeathTime ω u := by
  rw [bbmBirthTime_append, bbmBirthTime_cons, bbmBirthTime_nil, add_zero, bbmDeathTime_def,
    bbmLifeDur_bbmShift, List.append_nil]

@[simp, grind =]
theorem bbmDeathTime_bbmReflect (ω : BBMSample) (u : List ℕ) :
    bbmDeathTime (bbmReflect ω) u = bbmDeathTime ω u := by simp [bbmDeathTime_def]

/-- Measurability of `bbmDeathTime` at node `u`. -/
@[fun_prop]
theorem measurable_bbmDeathTime (u : List ℕ) : Measurable fun ω : BBMSample ↦ bbmDeathTime ω u :=
  (measurable_bbmBirthTime u).add (measurable_bbmLifeDur u)

/-- Clamped Brownian displacement `gluedWienerProcess (Real.toNNReal s) (bbmWiener ω u)`. -/
def bbmDisp (ω : BBMSample) (u : List ℕ) (s : ℝ) : ℝ :=
  gluedWienerProcess (Real.toNNReal s) (bbmWiener ω u)

/-- Definitional expansion of `bbmDisp`. -/
theorem bbmDisp_def (ω : BBMSample) (u : List ℕ) (s : ℝ) :
    bbmDisp ω u s = gluedWienerProcess (Real.toNNReal s) (bbmWiener ω u) := by rfl

@[simp, grind =]
theorem bbmDisp_zero (ω : BBMSample) (u : List ℕ) : bbmDisp ω u 0 = 0 := by simp [bbmDisp_def]

@[simp, grind =]
theorem bbmDisp_bbmShift (v : List ℕ) (ω : BBMSample) (u : List ℕ) (s : ℝ) :
    bbmDisp (bbmShift v ω) u s = bbmDisp ω (v ++ u) s := by rfl

@[simp, grind =]
theorem bbmDisp_bbmReflect (ω : BBMSample) (u : List ℕ) (s : ℝ) :
    bbmDisp (bbmReflect ω) u s = -bbmDisp ω u s := by
  rw [bbmDisp_def, bbmDisp_def]
  change gluedWienerProcess (Real.toNNReal s) (-bbmWiener ω u) = _
  rw [gluedWienerProcess_def, gluedWienerProcess_def]
  have h1 : ∑ k ∈ Finset.range ⌊((Real.toNNReal s : ℝ≥0) : ℝ)⌋₊,
      ((-bbmWiener ω u) k 1 - (-bbmWiener ω u) k 0) =
      -∑ k ∈ Finset.range ⌊((Real.toNNReal s : ℝ≥0) : ℝ)⌋₊,
        (bbmWiener ω u k 1 - bbmWiener ω u k 0) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by simp only [Pi.neg_apply, ContinuousMap.neg_apply]; ring
  rw [h1]
  simp only [Pi.neg_apply, ContinuousMap.neg_apply]
  ring

/-- Pathwise continuity of `s ↦ bbmDisp ω u s`. -/
@[fun_prop]
theorem continuous_bbmDisp (ω : BBMSample) (u : List ℕ) : Continuous (bbmDisp ω u) :=
  (continuous_gluedWienerProcess (bbmWiener ω u)).comp continuous_real_toNNReal

/-- Joint continuity of `(t, w) ↦ gluedWienerProcess t w` on `ℝ≥0 × (ℕ → C(unitInterval, ℝ))`. -/
@[fun_prop]
theorem continuous_uncurry_gluedWienerProcess :
    Continuous fun p : ℝ≥0 × (ℕ → C(unitInterval, ℝ)) ↦ gluedWienerProcess p.1 p.2 := by
  rw [continuous_iff_continuousAt]; rintro ⟨t, w⟩
  let N : ℕ := ⌊(t : ℝ)⌋₊ + 1
  let U : Set (ℝ≥0 × (ℕ → C(unitInterval, ℝ))) := {p | p.1 < (N : ℝ≥0)}
  have htU : (t, w) ∈ U := by
    change t < (N : ℝ≥0); rw [← NNReal.coe_lt_coe]
    simpa [N, Nat.cast_add_one] using Nat.lt_floor_add_one (t : ℝ)
  let g (p : ℝ≥0 × (ℕ → C(unitInterval, ℝ))) : ℝ :=
    ∑ k ∈ Finset.range N,
      (p.2 k (Set.projIcc 0 1 zero_le_one ((p.1 : ℝ) - (k : ℝ))) - p.2 k 0)
  have hg_cont : Continuous g := by dsimp only [g]; fun_prop
  refine hg_cont.continuousAt.congr (Filter.mem_of_superset
    ((isOpen_lt continuous_fst continuous_const).mem_nhds htU) ?_)
  rintro ⟨s, w'⟩ hs; change g (s, w') = gluedWienerProcess s w'
  have hs_lt : ⌊(s : ℝ)⌋₊ < N :=
    (Nat.floor_lt s.coe_nonneg).mpr (by exact_mod_cast (hs : s < (N : ℝ≥0)))
  rw [gluedWienerProcess_def]; dsimp only [g]
  rw [← Finset.sum_range_add_sum_Ico _ (Nat.succ_le_of_lt hs_lt), Finset.sum_range_succ]
  have h1 : ∑ k ∈ Finset.range ⌊(s : ℝ)⌋₊,
      (w' k (Set.projIcc 0 1 zero_le_one ((s : ℝ) - (k : ℝ))) - w' k 0) =
      ∑ k ∈ Finset.range ⌊(s : ℝ)⌋₊, (w' k 1 - w' k 0) :=
    Finset.sum_congr rfl fun k hk ↦ by
      have hk1 : (1 : ℝ) ≤ (s : ℝ) - (k : ℝ) := by
        have : (k : ℝ) + 1 ≤ (⌊(s : ℝ)⌋₊ : ℝ) := by
          exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hk)
        linarith [Nat.floor_le s.coe_nonneg]
      rw [Set.projIcc_of_right_le zero_le_one hk1]; rfl
  have h2 : Set.projIcc 0 1 zero_le_one ((s : ℝ) - (⌊(s : ℝ)⌋₊ : ℝ)) =
      ⟨(s : ℝ) - (⌊(s : ℝ)⌋₊ : ℝ),
        ⟨sub_nonneg.mpr (Nat.floor_le s.coe_nonneg),
          sub_le_iff_le_add'.mpr (Nat.lt_floor_add_one (s : ℝ)).le⟩⟩ := by
    ext; simp [Set.coe_projIcc, sub_nonneg.mpr (Nat.floor_le s.coe_nonneg),
      sub_le_iff_le_add'.mpr (Nat.lt_floor_add_one (s : ℝ)).le]
  have h3 : ∑ k ∈ Finset.Ico (⌊(s : ℝ)⌋₊ + 1) N,
      (w' k (Set.projIcc 0 1 zero_le_one ((s : ℝ) - (k : ℝ))) - w' k 0) = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by
      have hk0 : (s : ℝ) - (k : ℝ) ≤ 0 := by
        have : (⌊(s : ℝ)⌋₊ : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hk).1
        linarith [Nat.lt_floor_add_one (s : ℝ)]
      rw [Set.projIcc_of_le_left zero_le_one hk0]; exact sub_self (w' k 0)
  rw [h1, h2, h3, add_zero]

/-- Measurability of `ω ↦ bbmDisp ω u (S ω)` for any measurable time functional `S`. -/
@[fun_prop]
theorem measurable_bbmDisp_of_measurable (u : List ℕ) {S : BBMSample → ℝ} (hS : Measurable S) :
    Measurable fun ω : BBMSample ↦ bbmDisp ω u (S ω) :=
  continuous_uncurry_gluedWienerProcess.measurable.comp
    ((continuous_real_toNNReal.measurable.comp hS).prodMk (measurable_bbmWiener_eval u))

/-- Spatial birth position of Ulam–Harris particle `u` starting from `x₀ : ℝ`. -/
def bbmBirthPos (x₀ : ℝ) (ω : BBMSample) : List ℕ → ℝ
  | [] => x₀
  | i :: u => bbmBirthPos (x₀ + bbmDisp ω [] (bbmLifeDur ω [])) (bbmShift [i] ω) u

@[simp, grind =]
theorem bbmBirthPos_nil (x₀ : ℝ) (ω : BBMSample) : bbmBirthPos x₀ ω [] = x₀ := by rfl

@[simp, grind =]
theorem bbmBirthPos_cons (x₀ : ℝ) (ω : BBMSample) (i : ℕ) (u : List ℕ) :
    bbmBirthPos x₀ ω (i :: u) =
      bbmBirthPos (x₀ + bbmDisp ω [] (bbmLifeDur ω [])) (bbmShift [i] ω) u := by rfl

/-- Spatial translation covariance of `bbmBirthPos`. -/
theorem bbmBirthPos_add_left (x₀ z : ℝ) (ω : BBMSample) (u : List ℕ) :
    bbmBirthPos (x₀ + z) ω u = z + bbmBirthPos x₀ ω u := by
  induction u generalizing x₀ ω with
  | nil => exact add_comm x₀ z
  | cons i w ih =>
    simp only [bbmBirthPos_cons]
    rw [show x₀ + z + bbmDisp ω [] (bbmLifeDur ω []) =
      x₀ + bbmDisp ω [] (bbmLifeDur ω []) + z by ring, ih]

/-- Prefix concatenation identity for `bbmBirthPos`. -/
theorem bbmBirthPos_append (x₀ : ℝ) (ω : BBMSample) (v u : List ℕ) :
    bbmBirthPos x₀ ω (v ++ u) = bbmBirthPos (bbmBirthPos x₀ ω v) (bbmShift v ω) u := by
  induction v generalizing x₀ ω with
  | nil => rfl
  | cons i w ih =>
    simp only [List.cons_append, bbmBirthPos_cons]
    rw [ih _ (bbmShift [i] ω), ← bbmShift_append, List.singleton_append]

/-- Birth position of a child `u ++ [i]` equals the terminal spatial position of its parent `u`. -/
theorem bbmBirthPos_snoc (x₀ : ℝ) (ω : BBMSample) (u : List ℕ) (i : ℕ) :
    bbmBirthPos x₀ ω (u ++ [i]) = bbmBirthPos x₀ ω u + bbmDisp ω u (bbmLifeDur ω u) := by
  rw [bbmBirthPos_append, bbmBirthPos_cons, bbmBirthPos_nil, bbmDisp_bbmShift, bbmLifeDur_bbmShift,
    List.append_nil]

@[simp, grind =]
theorem bbmBirthPos_bbmReflect (x₀ : ℝ) (ω : BBMSample) :
    ∀ u : List ℕ, bbmBirthPos (-x₀) (bbmReflect ω) u = -bbmBirthPos x₀ ω u
  | [] => rfl
  | i :: u => by
    simp only [bbmBirthPos_cons, bbmDisp_bbmReflect, bbmLifeDur_bbmReflect, bbmShift_bbmReflect]
    rw [show -x₀ + -bbmDisp ω [] (bbmLifeDur ω []) = -(x₀ + bbmDisp ω [] (bbmLifeDur ω [])) by ring]
    exact bbmBirthPos_bbmReflect _ (bbmShift [i] ω) u

/-- Measurability of `bbmBirthPos x₀` at node `u`. -/
@[fun_prop]
theorem measurable_bbmBirthPos (x₀ : ℝ) :
    ∀ u : List ℕ, Measurable fun ω : BBMSample ↦ bbmBirthPos x₀ ω u
  | [] => measurable_const
  | i :: u => by
    have hstep : ∀ ω : BBMSample, bbmBirthPos x₀ ω (i :: u) =
        (x₀ + bbmDisp ω [] (bbmLifeDur ω [])) + bbmBirthPos 0 (bbmShift [i] ω) u := fun ω ↦ by
      rw [bbmBirthPos_cons, ← bbmBirthPos_add_left 0 _ (bbmShift [i] ω) u, zero_add]
    rw [funext hstep]
    have hdisp : Measurable fun ω : BBMSample ↦ bbmDisp ω [] (bbmLifeDur ω []) :=
      measurable_bbmDisp_of_measurable [] (measurable_bbmLifeDur [])
    exact (measurable_const.add hdisp).add
      ((measurable_bbmBirthPos 0 u).comp (measurable_bbmShift [i]))

/-- Spatial position of particle `u` at time `t` starting from `x₀`. -/
def bbmPos (x₀ : ℝ) (ω : BBMSample) (u : List ℕ) (t : ℝ) : ℝ :=
  bbmBirthPos x₀ ω u + bbmDisp ω u (t - bbmBirthTime ω u)

/-- Definitional expansion of `bbmPos`. -/
theorem bbmPos_def (x₀ : ℝ) (ω : BBMSample) (u : List ℕ) (t : ℝ) :
    bbmPos x₀ ω u t = bbmBirthPos x₀ ω u + bbmDisp ω u (t - bbmBirthTime ω u) := by rfl

/-- Measurability of `ω ↦ bbmPos x₀ ω u t`. -/
@[fun_prop]
theorem measurable_bbmPos (x₀ : ℝ) (u : List ℕ) (t : ℝ) :
    Measurable fun ω : BBMSample ↦ bbmPos x₀ ω u t :=
  (measurable_bbmBirthPos x₀ u).add
    (measurable_bbmDisp_of_measurable u (measurable_const.sub (measurable_bbmBirthTime u)))

/-- All-time hitting event: starting from `x₀`, some alive particle reaches `target`. -/
def bbmReachesEver (x₀ target : ℝ) (ω : BBMSample) : Prop :=
  ∃ u : List ℕ, ulamHarrisAlive (bbmOffspring ω) u = true ∧
    ∃ s ∈ Icc 0 (bbmLifeDur ω u), bbmBirthPos x₀ ω u + bbmDisp ω u s = target

/-- Definitional expansion of `bbmReachesEver`. -/
theorem bbmReachesEver_def (x₀ target : ℝ) (ω : BBMSample) :
    bbmReachesEver x₀ target ω =
      (∃ u : List ℕ, ulamHarrisAlive (bbmOffspring ω) u = true ∧
        ∃ s ∈ Icc 0 (bbmLifeDur ω u), bbmBirthPos x₀ ω u + bbmDisp ω u s = target) := by rfl

/-- Finite-horizon hitting event up to time `t : ℝ`. -/
def bbmReachesBy (x₀ target t : ℝ) (ω : BBMSample) : Prop :=
  ∃ u : List ℕ, ulamHarrisAlive (bbmOffspring ω) u = true ∧ bbmBirthTime ω u ≤ t ∧
    ∃ s ∈ Icc 0 (min (bbmLifeDur ω u) (max 0 (t - bbmBirthTime ω u))),
      bbmBirthPos x₀ ω u + bbmDisp ω u s = target

/-- Definitional expansion of `bbmReachesBy`. -/
theorem bbmReachesBy_def (x₀ target t : ℝ) (ω : BBMSample) :
    bbmReachesBy x₀ target t ω =
      (∃ u : List ℕ, ulamHarrisAlive (bbmOffspring ω) u = true ∧ bbmBirthTime ω u ≤ t ∧
        ∃ s ∈ Icc 0 (min (bbmLifeDur ω u) (max 0 (t - bbmBirthTime ω u))),
          bbmBirthPos x₀ ω u + bbmDisp ω u s = target) := by rfl

/-- Finite-horizon extinction event: every alive particle dies at or before time `t`. -/
def bbmExtinctBy (ω : BBMSample) (t : ℝ) : Prop :=
  ∀ u : List ℕ, ulamHarrisAlive (bbmOffspring ω) u = true → bbmDeathTime ω u ≤ t

/-- Definitional expansion of `bbmExtinctBy`. -/
theorem bbmExtinctBy_def (ω : BBMSample) (t : ℝ) :
    bbmExtinctBy ω t =
      (∀ u : List ℕ, ulamHarrisAlive (bbmOffspring ω) u = true → bbmDeathTime ω u ≤ t) := by rfl

private lemma wienerScaleRange_eq_Icc (T : ℝ≥0) (w : ℕ → C(unitInterval, ℝ)) :
    (fun θ : unitInterval ↦ gluedWienerProcess (unitInterval.toNNReal θ * T) w) '' univ =
      (fun s : ℝ≥0 ↦ gluedWienerProcess s w) '' Icc 0 T := by
  ext y; simp only [mem_image, mem_univ, true_and, mem_Icc]; refine ⟨?_, ?_⟩
  · rintro ⟨θ, rfl⟩; refine ⟨unitInterval.toNNReal θ * T, ⟨zero_le, ?_⟩, rfl⟩
    calc unitInterval.toNNReal θ * T ≤ 1 * T :=
          mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mp θ.2.2) T.2
      _ = T := one_mul T
  · rintro ⟨s, ⟨_, hsT⟩, rfl⟩
    rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ T) with rfl | hT_pos
    · exact ⟨0, by simp [le_antisymm hsT (zero_le : (0 : ℝ≥0) ≤ s)]⟩
    · refine ⟨⟨(s : ℝ) / (T : ℝ), ⟨div_nonneg s.2 T.2, (div_le_one (NNReal.coe_pos.mpr hT_pos)).mpr
        (NNReal.coe_le_coe.mpr hsT)⟩⟩, ?_⟩
      congr 1; ext; exact div_mul_cancel₀ (s : ℝ) (NNReal.coe_ne_zero.mpr hT_pos.ne')

/-- Joint continuity of `(T, w) ↦ processRunningMax gluedWienerProcess T w`. -/
@[fun_prop]
theorem continuous_uncurry_processRunningMax_gluedWienerProcess :
    Continuous fun p : ℝ≥0 × (ℕ → C(unitInterval, ℝ)) ↦
      processRunningMax gluedWienerProcess p.1 p.2 := by
  have hfun : (fun p : ℝ≥0 × (ℕ → C(unitInterval, ℝ)) ↦
      processRunningMax gluedWienerProcess p.1 p.2) =
      fun p ↦ sSup ((fun θ : unitInterval ↦
        gluedWienerProcess (unitInterval.toNNReal θ * p.1) p.2) '' univ) := by
    ext ⟨T, w⟩; rw [processRunningMax_def, wienerScaleRange_eq_Icc]
  rw [hfun]; refine isCompact_univ.continuous_sSup ?_
  exact continuous_uncurry_gluedWienerProcess.comp
    (((unitInterval.toNNReal_continuous.comp continuous_snd).mul
      (continuous_fst.comp continuous_fst)).prodMk (continuous_snd.comp continuous_fst))

private lemma continuous_uncurry_runningMin_gluedWienerProcess :
    Continuous fun p : ℝ≥0 × (ℕ → C(unitInterval, ℝ)) ↦
      sInf ((fun s : ℝ≥0 ↦ gluedWienerProcess s p.2) '' Icc 0 p.1) := by
  have hfun : (fun p : ℝ≥0 × (ℕ → C(unitInterval, ℝ)) ↦
      sInf ((fun s : ℝ≥0 ↦ gluedWienerProcess s p.2) '' Icc 0 p.1)) =
      fun p ↦ sInf ((fun θ : unitInterval ↦
        gluedWienerProcess (unitInterval.toNNReal θ * p.1) p.2) '' univ) := by
    ext ⟨T, w⟩; rw [wienerScaleRange_eq_Icc]
  rw [hfun]; refine isCompact_univ.continuous_sInf ?_
  exact continuous_uncurry_gluedWienerProcess.comp
    (((unitInterval.toNNReal_continuous.comp continuous_snd).mul
      (continuous_fst.comp continuous_fst)).prodMk (continuous_snd.comp continuous_fst))

private lemma exists_mem_Icc_disp_eq_iff {Y target L : ℝ} (hL : 0 ≤ L) (ω : BBMSample)
    (u : List ℕ) :
    (∃ s ∈ Icc 0 L, Y + bbmDisp ω u s = target) ↔
      sInf ((fun s : ℝ≥0 ↦ gluedWienerProcess s (bbmWiener ω u)) ''
          Icc 0 (Real.toNNReal L)) ≤ target - Y ∧
      target - Y ≤ processRunningMax gluedWienerProcess (Real.toNNReal L) (bbmWiener ω u) := by
  let T : ℝ≥0 := Real.toNNReal L
  let g : ℝ≥0 → ℝ := fun s ↦ gluedWienerProcess s (bbmWiener ω u)
  have hg : Continuous g := continuous_gluedWienerProcess (bbmWiener ω u)
  have hK : IsCompact (g '' Icc 0 T) := isCompact_Icc.image hg
  have hne : (g '' Icc 0 T).Nonempty := (nonempty_Icc.mpr (zero_le : (0 : ℝ≥0) ≤ T)).image g
  have heq_set : (∃ s ∈ Icc 0 L, Y + bbmDisp ω u s = target) ↔
      ∃ t ∈ Icc (0 : ℝ≥0) T, g t = target - Y := by
    refine ⟨fun ⟨s, ⟨_, hsL⟩, hval⟩ ↦ ⟨Real.toNNReal s, ⟨zero_le, Real.toNNReal_mono hsL⟩,
        by have hdisp : bbmDisp ω u s = g (Real.toNNReal s) := rfl; linarith⟩,
      fun ⟨t, ⟨_, htT⟩, hval⟩ ↦ ⟨(t : ℝ), ⟨t.2, (NNReal.coe_le_coe.mpr htT).trans_eq
        (Real.coe_toNNReal L hL)⟩, by
          have hdisp : bbmDisp ω u (t : ℝ) = g t := by simp [bbmDisp_def, g]
          linarith⟩⟩
  rw [heq_set, processRunningMax_def]
  refine ⟨fun ⟨t, ht, hgt⟩ ↦ ⟨csInf_le hK.bddBelow ⟨t, ht, hgt⟩, le_csSup hK.bddAbove ⟨t, ht, hgt⟩⟩,
    fun ⟨hmin, hmax⟩ ↦ ?_⟩
  obtain ⟨t₁, ht₁, hgt₁⟩ := hK.sInf_mem hne
  obtain ⟨t₂, ht₂, hgt₂⟩ := hK.sSup_mem hne
  rcases le_total t₁ t₂ with h12 | h21
  · obtain ⟨t, ht, hgt⟩ := intermediate_value_Icc h12 hg.continuousOn ⟨hgt₁ ▸ hmin, hgt₂ ▸ hmax⟩
    exact ⟨t, ⟨ht₁.1.trans ht.1, ht.2.trans ht₂.2⟩, hgt⟩
  · obtain ⟨t, ht, hgt⟩ := intermediate_value_Icc' h21 hg.continuousOn ⟨hgt₁ ▸ hmin, hgt₂ ▸ hmax⟩
    exact ⟨t, ⟨ht₂.1.trans ht.1, ht.2.trans ht₁.2⟩, hgt⟩

private lemma measurableSet_ulamHarrisAlive_bbmOffspring (u : List ℕ) :
    MeasurableSet {ω : BBMSample | ulamHarrisAlive (bbmOffspring ω) u = true} := by
  induction u with
  | nil => simp
  | cons i w ih =>
    have hset : {ω : BBMSample | ulamHarrisAlive (bbmOffspring ω) (i :: w) = true} =
        {ω | i < bbmOffspring ω []} ∩
          bbmShift [i] ⁻¹' {ω | ulamHarrisAlive (bbmOffspring ω) w = true} := by
      ext ω; simp only [mem_ofPred, ulamHarrisAlive_cons, Bool.and_eq_true, decide_eq_true_eq,
        mem_inter_iff, mem_preimage, bbmOffspring_bbmShift]
    rw [hset]
    exact ((measurable_bbmOffspring_eval []) measurableSet_Ioi).inter ((measurable_bbmShift [i]) ih)

private lemma measurableSet_disp_reaches_of_measurable {x₀ target : ℝ} {L : List ℕ → BBMSample → ℝ}
    (hL_nonneg : ∀ u ω, 0 ≤ L u ω) (hL_meas : ∀ u, Measurable (L u)) (u : List ℕ) :
    MeasurableSet {ω : BBMSample |
      ∃ s ∈ Icc 0 (L u ω), bbmBirthPos x₀ ω u + bbmDisp ω u s = target} := by
  have hiff : {ω : BBMSample | ∃ s ∈ Icc 0 (L u ω), bbmBirthPos x₀ ω u + bbmDisp ω u s = target} =
      {ω | sInf ((fun s : ℝ≥0 ↦ gluedWienerProcess s (bbmWiener ω u)) ''
          Icc 0 (Real.toNNReal (L u ω))) ≤ target - bbmBirthPos x₀ ω u} ∩
      {ω | target - bbmBirthPos x₀ ω u ≤
        processRunningMax gluedWienerProcess (Real.toNNReal (L u ω)) (bbmWiener ω u)} := by
    ext ω; exact exists_mem_Icc_disp_eq_iff (hL_nonneg u ω) ω u
  rw [hiff]
  have hpair : Measurable fun ω : BBMSample ↦ (Real.toNNReal (L u ω), bbmWiener ω u) :=
    (continuous_real_toNNReal.measurable.comp (hL_meas u)).prodMk (measurable_bbmWiener_eval u)
  exact (measurableSet_le (continuous_uncurry_runningMin_gluedWienerProcess.measurable.comp hpair)
      (measurable_const.sub (measurable_bbmBirthPos x₀ u))).inter
    (measurableSet_le (measurable_const.sub (measurable_bbmBirthPos x₀ u))
      (continuous_uncurry_processRunningMax_gluedWienerProcess.measurable.comp hpair))

/-- Borel measurability of the all-time hitting event `{ω | bbmReachesEver x₀ target ω}`. -/
theorem measurableSet_bbmReachesEver (x₀ target : ℝ) :
    MeasurableSet {ω : BBMSample | bbmReachesEver x₀ target ω} := by
  have heq : {ω : BBMSample | bbmReachesEver x₀ target ω} =
      ⋃ u : List ℕ, {ω | ulamHarrisAlive (bbmOffspring ω) u = true} ∩
        {ω | ∃ s ∈ Icc 0 (bbmLifeDur ω u), bbmBirthPos x₀ ω u + bbmDisp ω u s = target} := by
    ext ω; simp [bbmReachesEver_def]
  rw [heq]
  exact MeasurableSet.iUnion fun u ↦ (measurableSet_ulamHarrisAlive_bbmOffspring u).inter
    (measurableSet_disp_reaches_of_measurable (fun u ω ↦ bbmLifeDur_nonneg ω u)
      measurable_bbmLifeDur u)

/-- Borel measurability of the finite-horizon hitting event `{ω | bbmReachesBy x₀ target t ω}`. -/
theorem measurableSet_bbmReachesBy (x₀ target t : ℝ) :
    MeasurableSet {ω : BBMSample | bbmReachesBy x₀ target t ω} := by
  let L (u : List ℕ) (ω : BBMSample) : ℝ :=
    min (bbmLifeDur ω u) (max 0 (t - bbmBirthTime ω u))
  have heq : {ω : BBMSample | bbmReachesBy x₀ target t ω} =
      ⋃ u : List ℕ,
        ({ω | ulamHarrisAlive (bbmOffspring ω) u = true} ∩ {ω | bbmBirthTime ω u ≤ t}) ∩
          {ω | ∃ s ∈ Icc 0 (L u ω), bbmBirthPos x₀ ω u + bbmDisp ω u s = target} := by
    ext ω; simp [bbmReachesBy_def, L, and_assoc]
  rw [heq]
  exact MeasurableSet.iUnion fun u ↦ ((measurableSet_ulamHarrisAlive_bbmOffspring u).inter
      (measurableSet_le (measurable_bbmBirthTime u) measurable_const)).inter
    (measurableSet_disp_reaches_of_measurable (fun u ω ↦ le_min (bbmLifeDur_nonneg ω u)
        (le_max_left 0 _)) (fun u ↦ (measurable_bbmLifeDur u).min
        (measurable_const.max (measurable_const.sub (measurable_bbmBirthTime u)))) u)

/-- Borel measurability of the finite-horizon extinction event `{ω | bbmExtinctBy ω t}`. -/
theorem measurableSet_bbmExtinctBy (t : ℝ) :
    MeasurableSet {ω : BBMSample | bbmExtinctBy ω t} := by
  have heq : {ω : BBMSample | bbmExtinctBy ω t} =
      ⋂ u : List ℕ, {ω | ulamHarrisAlive (bbmOffspring ω) u = true}ᶜ ∪
        {ω | bbmDeathTime ω u ≤ t} := by ext ω; simp [bbmExtinctBy_def, imp_iff_not_or]
  rw [heq]
  exact MeasurableSet.iInter fun u ↦ (measurableSet_ulamHarrisAlive_bbmOffspring u).compl.union
    (measurableSet_le (measurable_bbmDeathTime u) measurable_const)

end TrajectoriesAndEvents

/-! ### 3. Non-hitting probabilities, symmetry, boundary values, sandwich bounds, monotonicity -/

section ProbabilitiesAndBounds

/-- All-time non-hitting probability `p_{μ, λ}(x)` that no particle ever reaches `x`. -/
def bbmNeverReachProb (μ : Measure ℕ) (lam x : ℝ) : ℝ :=
  (bbmMeasure μ lam).real {ω | ¬ bbmReachesEver 0 x ω}

/-- Definitional expansion of `bbmNeverReachProb`. -/
theorem bbmNeverReachProb_def (μ : Measure ℕ) (lam x : ℝ) :
    bbmNeverReachProb μ lam x = (bbmMeasure μ lam).real {ω | ¬ bbmReachesEver 0 x ω} := by rfl

/-- Finite-horizon non-hitting probability `s_{μ, λ}(x, t)` up to time `t`. -/
def bbmNeverReachByProb (μ : Measure ℕ) (lam x t : ℝ) : ℝ :=
  (bbmMeasure μ lam).real {ω | ¬ bbmReachesBy 0 x t ω}

/-- Definitional expansion of `bbmNeverReachByProb`. -/
theorem bbmNeverReachByProb_def (μ : Measure ℕ) (lam x t : ℝ) :
    bbmNeverReachByProb μ lam x t = (bbmMeasure μ lam).real {ω | ¬ bbmReachesBy 0 x t ω} := by rfl

/-- Finite-horizon extinction-and-non-hitting probability `r_{μ, λ}(x, t)`. -/
def bbmExtinctNeverReachProb (μ : Measure ℕ) (lam x t : ℝ) : ℝ :=
  (bbmMeasure μ lam).real {ω | bbmExtinctBy ω t ∧ ¬ bbmReachesBy 0 x t ω}

/-- Definitional expansion of `bbmExtinctNeverReachProb`. -/
theorem bbmExtinctNeverReachProb_def (μ : Measure ℕ) (lam x t : ℝ) :
    bbmExtinctNeverReachProb μ lam x t =
      (bbmMeasure μ lam).real {ω | bbmExtinctBy ω t ∧ ¬ bbmReachesBy 0 x t ω} := by rfl

/-- Eventual extinction-and-non-hitting probability `r^∞_{μ, λ}(x)`. -/
def bbmExtinctNeverReachEverProb (μ : Measure ℕ) (lam x : ℝ) : ℝ :=
  (bbmMeasure μ lam).real
    {ω | ¬ HasInfiniteUlamHarrisRay (bbmOffspring ω) ∧ ¬ bbmReachesEver 0 x ω}

/-- Definitional expansion of `bbmExtinctNeverReachEverProb`. -/
theorem bbmExtinctNeverReachEverProb_def (μ : Measure ℕ) (lam x : ℝ) :
    bbmExtinctNeverReachEverProb μ lam x =
      (bbmMeasure μ lam).real
        {ω | ¬ HasInfiniteUlamHarrisRay (bbmOffspring ω) ∧ ¬ bbmReachesEver 0 x ω} := by rfl

/-- Set of alive particles at time `t : ℝ`. -/
def bbmActiveAt (ω : BBMSample) (t : ℝ) : Set (List ℕ) :=
  {u : List ℕ | ulamHarrisAlive (bbmOffspring ω) u = true ∧
    bbmBirthTime ω u ≤ t ∧ t < bbmDeathTime ω u}

/-- Definitional expansion of `bbmActiveAt`. -/
theorem bbmActiveAt_def (ω : BBMSample) (t : ℝ) :
    bbmActiveAt ω t =
      {u : List ℕ | ulamHarrisAlive (bbmOffspring ω) u = true ∧
        bbmBirthTime ω u ≤ t ∧ t < bbmDeathTime ω u} := by rfl

@[grind =]
theorem mem_bbmActiveAt_iff {ω : BBMSample} {t : ℝ} {u : List ℕ} :
    u ∈ bbmActiveAt ω t ↔
      ulamHarrisAlive (bbmOffspring ω) u = true ∧
        bbmBirthTime ω u ≤ t ∧ t < bbmDeathTime ω u := by rfl

/-- Origin-absorbed multiplicative functional `M_f(x, t, ω)`. -/
noncomputable def bbmAbsorbedProd (f : ℝ → ℝ) (x t : ℝ) (ω : BBMSample) : ℝ := by
  classical
  exact if h : ¬ bbmReachesBy x 0 t ω ∧ (bbmActiveAt ω t).Finite then
    ∏ u ∈ h.2.toFinset, f (bbmPos x ω u t)
  else 0

/-- Definitional expansion of `bbmAbsorbedProd`. -/
theorem bbmAbsorbedProd_def (f : ℝ → ℝ) (x t : ℝ) (ω : BBMSample) :
    bbmAbsorbedProd f x t ω = by
      classical
      exact if h : ¬ bbmReachesBy x 0 t ω ∧ (bbmActiveAt ω t).Finite then
        ∏ u ∈ h.2.toFinset, f (bbmPos x ω u t)
      else 0 := by rfl

/-- Borel measurability of the origin-absorbed multiplicative functional `ω ↦ M_f(x, t, ω)` for
every Borel measurable `f : ℝ → ℝ`. -/
@[fun_prop]
theorem measurable_bbmAbsorbedProd {f : ℝ → ℝ} (hf : Measurable f) (x t : ℝ) :
    Measurable (bbmAbsorbedProd f x t) := by
  classical
  have hm_mem (u : List ℕ) : MeasurableSet {ω : BBMSample | u ∈ bbmActiveAt ω t} := by
    have heq : {ω : BBMSample | u ∈ bbmActiveAt ω t} =
        ({ω | ulamHarrisAlive (bbmOffspring ω) u = true} ∩ {ω | bbmBirthTime ω u ≤ t}) ∩
          {ω | t < bbmDeathTime ω u} := by
      ext ω; simp [mem_bbmActiveAt_iff, and_assoc]
    rw [heq]
    exact ((measurableSet_ulamHarrisAlive_bbmOffspring u).inter
      (measurableSet_le (measurable_bbmBirthTime u) measurable_const)).inter
      (measurableSet_lt measurable_const (measurable_bbmDeathTime u))
  have hm_eq (s : Finset (List ℕ)) :
      MeasurableSet {ω : BBMSample | bbmActiveAt ω t = (s : Set (List ℕ))} := by
    have heq : {ω : BBMSample | bbmActiveAt ω t = (s : Set (List ℕ))} =
        ⋂ u : List ℕ, if u ∈ s then {ω | u ∈ bbmActiveAt ω t}
          else {ω | u ∈ bbmActiveAt ω t}ᶜ := by
      ext ω
      simp only [mem_ofPred, Set.ext_iff, mem_iInter, Finset.mem_coe]
      refine ⟨fun h u ↦ ?_, fun h u ↦ ?_⟩
      · split_ifs with hu
        · exact (h u).mpr hu
        · exact fun hmem ↦ hu ((h u).mp hmem)
      · have hu := h u
        by_cases hus : u ∈ s <;> simp_all
    rw [heq]
    refine MeasurableSet.iInter fun u ↦ ?_
    split_ifs
    · exact hm_mem u
    · exact (hm_mem u).compl
  have hm_fin : MeasurableSet {ω : BBMSample | (bbmActiveAt ω t).Finite} := by
    have heq : {ω : BBMSample | (bbmActiveAt ω t).Finite} =
        ⋃ s : Finset (List ℕ), {ω | bbmActiveAt ω t = (s : Set (List ℕ))} := by
      ext ω; simp only [mem_ofPred, mem_iUnion]
      exact ⟨fun h ↦ ⟨h.toFinset, h.coe_toFinset.symm⟩, fun ⟨s, hs⟩ ↦ hs ▸ s.finite_toSet⟩
    rw [heq]
    exact MeasurableSet.iUnion hm_eq
  let E (s : Finset (List ℕ)) : Set BBMSample :=
    {ω | ¬ bbmReachesBy x 0 t ω} ∩ {ω | bbmActiveAt ω t = (s : Set (List ℕ))}
  let E₀ : Set BBMSample :=
    ({ω | ¬ bbmReachesBy x 0 t ω} ∩ {ω | (bbmActiveAt ω t).Finite})ᶜ
  have hE_meas (s : Finset (List ℕ)) : MeasurableSet (E s) :=
    (measurableSet_bbmReachesBy x 0 t).compl.inter (hm_eq s)
  have hE₀_meas : MeasurableSet E₀ :=
    ((measurableSet_bbmReachesBy x 0 t).compl.inter hm_fin).compl
  intro U hU
  have hpre : bbmAbsorbedProd f x t ⁻¹' U =
      (E₀ ∩ ((fun _ : BBMSample ↦ (0 : ℝ)) ⁻¹' U)) ∪
        ⋃ s : Finset (List ℕ), E s ∩
          ((fun ω : BBMSample ↦ ∏ u ∈ s, f (bbmPos x ω u t)) ⁻¹' U) := by
    ext ω
    simp only [mem_preimage, mem_union, mem_inter_iff, mem_iUnion, E, E₀, mem_compl_iff,
      mem_ofPred]
    by_cases h : ¬ bbmReachesBy x 0 t ω ∧ (bbmActiveAt ω t).Finite
    · have hval : bbmAbsorbedProd f x t ω = ∏ u ∈ h.2.toFinset, f (bbmPos x ω u t) := by
        rw [bbmAbsorbedProd_def, dite_eq_left h]
      rw [hval]
      refine ⟨fun hmem ↦ Or.inr ⟨h.2.toFinset, ⟨h.1, h.2.coe_toFinset.symm⟩, hmem⟩, ?_⟩
      rintro (⟨hne, _⟩ | ⟨s, ⟨_, hs⟩, hmem⟩)
      · exact (hne h).elim
      · have hfin_eq : h.2.toFinset = s := by ext u; simp [hs]
        rwa [hfin_eq]
    · have hval : bbmAbsorbedProd f x t ω = 0 := by
        rw [bbmAbsorbedProd_def, dite_eq_right h]
      rw [hval]
      refine ⟨fun hmem ↦ Or.inl ⟨h, hmem⟩, ?_⟩
      rintro (⟨_, hmem⟩ | ⟨s, ⟨hno, hs⟩, _⟩)
      · exact hmem
      · exact (h ⟨hno, hs ▸ s.finite_toSet⟩).elim
  rw [hpre]
  exact (hE₀_meas.inter (measurable_const hU)).union
    (MeasurableSet.iUnion fun s ↦ (hE_meas s).inter
      ((Finset.measurable_prod s fun u _ ↦ hf.comp (measurable_bbmPos x u t)) hU))

/-- Expected value of `M_f(x, t, ·)`. -/
def bbmAbsorbedExpectation (μ : Measure ℕ) (lam : ℝ) (f : ℝ → ℝ) (x t : ℝ) : ℝ :=
  ∫ ω, bbmAbsorbedProd f x t ω ∂bbmMeasure μ lam

/-- Definitional expansion of `bbmAbsorbedExpectation`. -/
theorem bbmAbsorbedExpectation_def (μ : Measure ℕ) (lam : ℝ) (f : ℝ → ℝ) (x t : ℝ) :
    bbmAbsorbedExpectation μ lam f x t = ∫ ω, bbmAbsorbedProd f x t ω ∂bbmMeasure μ lam := by rfl

/-- Spatial translation invariance of `bbmReachesEver`. -/
theorem bbmReachesEver_add_left (x₀ z target : ℝ) (ω : BBMSample) :
    bbmReachesEver (x₀ + z) (target + z) ω ↔ bbmReachesEver x₀ target ω := by
  simp only [bbmReachesEver_def, bbmBirthPos_add_left]
  exact ⟨fun ⟨u, hu, s, hs, hv⟩ ↦ ⟨u, hu, s, hs, by linarith⟩,
    fun ⟨u, hu, s, hs, hv⟩ ↦ ⟨u, hu, s, hs, by linarith⟩⟩

/-- Spatial reflection covariance of `bbmReachesEver`. -/
theorem bbmReachesEver_reflect (x₀ target : ℝ) (ω : BBMSample) :
    bbmReachesEver (-x₀) (-target) (bbmReflect ω) ↔ bbmReachesEver x₀ target ω := by
  simp only [bbmReachesEver_def, bbmOffspring_bbmReflect, bbmLifeDur_bbmReflect,
    bbmBirthPos_bbmReflect, bbmDisp_bbmReflect]
  exact ⟨fun ⟨u, hu, s, hs, hv⟩ ↦ ⟨u, hu, s, hs, by linarith⟩,
    fun ⟨u, hu, s, hs, hv⟩ ↦ ⟨u, hu, s, hs, by linarith⟩⟩

/-- Spatial translation invariance of `bbmReachesBy`. -/
theorem bbmReachesBy_add_left (x₀ z target t : ℝ) (ω : BBMSample) :
    bbmReachesBy (x₀ + z) (target + z) t ω ↔ bbmReachesBy x₀ target t ω := by
  simp only [bbmReachesBy_def, bbmBirthPos_add_left]
  exact ⟨fun ⟨u, hu, hb, s, hs, hv⟩ ↦ ⟨u, hu, hb, s, hs, by linarith⟩,
    fun ⟨u, hu, hb, s, hs, hv⟩ ↦ ⟨u, hu, hb, s, hs, by linarith⟩⟩

/-- Spatial reflection covariance of `bbmReachesBy`. -/
theorem bbmReachesBy_reflect (x₀ target t : ℝ) (ω : BBMSample) :
    bbmReachesBy (-x₀) (-target) t (bbmReflect ω) ↔ bbmReachesBy x₀ target t ω := by
  simp only [bbmReachesBy_def, bbmOffspring_bbmReflect, bbmBirthTime_bbmReflect,
    bbmLifeDur_bbmReflect, bbmBirthPos_bbmReflect, bbmDisp_bbmReflect]
  exact ⟨fun ⟨u, hu, hb, s, hs, hv⟩ ↦ ⟨u, hu, hb, s, hs, by linarith⟩,
    fun ⟨u, hu, hb, s, hs, hv⟩ ↦ ⟨u, hu, hb, s, hs, by linarith⟩⟩

/-- Reflection symmetry `p_{μ, λ}(-x) = p_{μ, λ}(x)`. -/
theorem bbmNeverReachProb_neg (μ : Measure ℕ) [IsProbabilityMeasure μ]
    {lam : ℝ} (hlam : 0 < lam) (x : ℝ) :
    bbmNeverReachProb μ lam (-x) = bbmNeverReachProb μ lam x := by
  rw [bbmNeverReachProb_def, bbmNeverReachProb_def]
  have hpre : bbmReflect ⁻¹' {ω | ¬ bbmReachesEver 0 (-x) ω} = {ω | ¬ bbmReachesEver 0 x ω} := by
    ext ω; simpa [neg_zero] using not_congr (bbmReachesEver_reflect 0 x ω)
  rw [← hpre]
  exact ((measurePreserving_bbmReflect μ hlam).measureReal_preimage
    (measurableSet_bbmReachesEver 0 (-x)).compl.nullMeasurableSet).symm

/-- Dual starting-level identity: probability of starting from `x` and never reaching `0` equals
`bbmNeverReachProb μ lam x`. -/
theorem bbmNeverReachOriginProb_eq (μ : Measure ℕ) [IsProbabilityMeasure μ]
    {lam : ℝ} (hlam : 0 < lam) (x : ℝ) :
    (bbmMeasure μ lam).real {ω | ¬ bbmReachesEver x 0 ω} = bbmNeverReachProb μ lam x := by
  have heq : {ω | ¬ bbmReachesEver x 0 ω} = {ω | ¬ bbmReachesEver 0 (-x) ω} := by
    ext ω; simpa using not_congr (bbmReachesEver_add_left 0 x (-x) ω)
  rw [heq, ← bbmNeverReachProb_def, bbmNeverReachProb_neg μ hlam x]

/-- Starting at `0`, the root particle reaches `0` by any non-negative time `t`. -/
theorem bbmReachesBy_zero_zero {t : ℝ} (ht : 0 ≤ t) (ω : BBMSample) :
    bbmReachesBy 0 0 t ω :=
  ⟨[], ulamHarrisAlive_nil _, by simp [ht], 0,
    ⟨le_rfl, le_min (bbmLifeDur_nonneg ω []) (le_max_left 0 _)⟩, by simp⟩

/-- Boundary condition `p_{μ, λ}(0) = 0`. -/
@[simp, grind =]
theorem bbmNeverReachProb_zero (μ : Measure ℕ) (lam : ℝ) :
    bbmNeverReachProb μ lam 0 = 0 := by
  rw [bbmNeverReachProb_def, show {ω : BBMSample | ¬ bbmReachesEver 0 0 ω} = ∅ from
      eq_empty_iff_forall_notMem.mpr fun ω h ↦ h ⟨[], ulamHarrisAlive_nil _, 0,
        ⟨le_rfl, bbmLifeDur_nonneg ω []⟩, by simp⟩, measureReal_empty]

/-- Range bound `p_{μ, λ}(x) ∈ [0, 1]`. -/
theorem bbmNeverReachProb_mem_Icc (μ : Measure ℕ) [IsProbabilityMeasure μ]
    {lam : ℝ} (hlam : 0 < lam) (x : ℝ) :
    bbmNeverReachProb μ lam x ∈ Icc 0 1 := by
  let _ := isProbabilityMeasure_bbmMeasure μ hlam
  exact ⟨measureReal_nonneg, measureReal_le_one⟩

/-- Intermediate-value monotonicity of `bbmReachesEver`: if a tree starting at `x₀` reaches `b`
with `x₀ ≤ a ≤ b`, then an alive ancestor reaches `a`. -/
theorem bbmReachesEver_mono_between {x₀ a b : ℝ} (h₀a : x₀ ≤ a) (hab : a ≤ b)
    {ω : BBMSample} (h : bbmReachesEver x₀ b ω) : bbmReachesEver x₀ a ω := by
  rcases h with ⟨u, halive, s, ⟨hs0, hsL⟩, hval⟩
  induction u using List.reverseRecOn generalizing s b with
  | nil =>
    have hcont : ContinuousOn (fun r ↦ bbmBirthPos x₀ ω [] + bbmDisp ω [] r) (Icc 0 s) :=
      (continuous_const.add (continuous_bbmDisp ω [])).continuousOn
    obtain ⟨r, hr, hrval⟩ := intermediate_value_Icc hs0 hcont (show a ∈ Icc _ _ by
      simp only [bbmBirthPos_nil, bbmDisp_zero, add_zero]; exact ⟨h₀a, hval ▸ hab⟩)
    exact ⟨[], halive, r, ⟨hr.1, hr.2.trans hsL⟩, hrval⟩
  | append_singleton v i ih =>
    rcases le_total a (bbmBirthPos x₀ ω (v ++ [i])) with ha_le | hle_a
    · rw [ulamHarrisAlive_snoc, Bool.and_eq_true] at halive
      exact ih ha_le halive.1 (bbmLifeDur ω v) (bbmBirthPos_snoc x₀ ω v i).symm
        (bbmLifeDur_nonneg ω v) le_rfl
    · have hcont : ContinuousOn (fun r ↦ bbmBirthPos x₀ ω (v ++ [i]) + bbmDisp ω (v ++ [i]) r)
          (Icc 0 s) := (continuous_const.add (continuous_bbmDisp ω (v ++ [i]))).continuousOn
      obtain ⟨r, hr, hrval⟩ := intermediate_value_Icc hs0 hcont (show a ∈ Icc _ _ by
        simp only [bbmDisp_zero, add_zero]; exact ⟨hle_a, hval ▸ hab⟩)
      exact ⟨v ++ [i], halive, r, ⟨hr.1, hr.2.trans hsL⟩, hrval⟩

/-- Monotonicity of `p_{μ, λ}` on `[0, ∞)`. -/
theorem monotoneOn_bbmNeverReachProb (μ : Measure ℕ) [IsProbabilityMeasure μ]
    {lam : ℝ} (hlam : 0 < lam) :
    MonotoneOn (bbmNeverReachProb μ lam) (Ici 0) := by
  let _ := isProbabilityMeasure_bbmMeasure μ hlam
  exact fun _ hx₁ _ _ hx₁₂ ↦ measureReal_mono fun _ hω hreach₂ ↦
    hω (bbmReachesEver_mono_between hx₁ hx₁₂ hreach₂)

/-- Antitonicity of `p_{μ, λ}` on `(-∞, 0]`. -/
theorem antitoneOn_bbmNeverReachProb (μ : Measure ℕ) [IsProbabilityMeasure μ]
    {lam : ℝ} (hlam : 0 < lam) :
    AntitoneOn (bbmNeverReachProb μ lam) (Iic 0) := fun x₁ hx₁ x₂ hx₂ hx₁₂ ↦ by
  rw [← bbmNeverReachProb_neg μ hlam x₁, ← bbmNeverReachProb_neg μ hlam x₂]
  exact monotoneOn_bbmNeverReachProb μ hlam (neg_nonneg.mpr hx₂) (neg_nonneg.mpr hx₁)
    (neg_le_neg hx₁₂)

/-- Borel measurability of `x ↦ bbmNeverReachProb μ lam x` on `ℝ`. -/
@[fun_prop]
theorem measurable_bbmNeverReachProb (μ : Measure ℕ) [IsProbabilityMeasure μ]
    {lam : ℝ} (hlam : 0 < lam) :
    Measurable (bbmNeverReachProb μ lam) := by
  have hf_pos : Monotone fun x : ℝ ↦ bbmNeverReachProb μ lam (max 0 x) := fun _ _ h ↦
    monotoneOn_bbmNeverReachProb μ hlam (le_max_left 0 _) (le_max_left 0 _) (max_le_max_left 0 h)
  have hf_neg : Antitone fun x : ℝ ↦ bbmNeverReachProb μ lam (min 0 x) := fun _ _ h ↦
    antitoneOn_bbmNeverReachProb μ hlam (min_le_left 0 _) (min_le_left 0 _) (min_le_min_left 0 h)
  have heq : bbmNeverReachProb μ lam = fun x : ℝ ↦ if 0 ≤ x then bbmNeverReachProb μ lam (max 0 x)
      else bbmNeverReachProb μ lam (min 0 x) := by
    ext x; split_ifs with hx
    · rw [max_eq_right hx]
    · rw [min_eq_right (le_of_not_ge hx)]
  rw [heq]; exact Measurable.ite measurableSet_Ici hf_pos.measurable hf_neg.measurable

/-- Boundary condition `r_{μ, λ}(0, t) = 0` for `0 ≤ t`. -/
theorem bbmExtinctNeverReachProb_zero_left (μ : Measure ℕ) (lam : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    bbmExtinctNeverReachProb μ lam 0 t = 0 := by
  rw [bbmExtinctNeverReachProb_def,
    show {ω : BBMSample | bbmExtinctBy ω t ∧ ¬ bbmReachesBy 0 0 t ω} = ∅ from
      eq_empty_iff_forall_notMem.mpr fun ω h ↦ h.2 (bbmReachesBy_zero_zero ht ω), measureReal_empty]

/-- Boundary condition `s_{μ, λ}(0, t) = 0` for `0 ≤ t`. -/
theorem bbmNeverReachByProb_zero_left (μ : Measure ℕ) (lam : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    bbmNeverReachByProb μ lam 0 t = 0 := by
  rw [bbmNeverReachByProb_def, show {ω : BBMSample | ¬ bbmReachesBy 0 0 t ω} = ∅ from
      eq_empty_iff_forall_notMem.mpr fun ω h ↦ h (bbmReachesBy_zero_zero ht ω), measureReal_empty]

/-- Starting at the origin `x = 0`, the absorbed functional vanishes identically for `0 ≤ t`. -/
theorem bbmAbsorbedProd_zero_left (f : ℝ → ℝ) {t : ℝ} (ht : 0 ≤ t) (ω : BBMSample) :
    bbmAbsorbedProd f 0 t ω = 0 := by
  have h : ¬ (¬ bbmReachesBy 0 0 t ω ∧ (bbmActiveAt ω t).Finite) :=
    fun hc ↦ hc.1 (bbmReachesBy_zero_zero ht ω)
  rw [bbmAbsorbedProd_def]
  simp only [h, ↓reduceDIte]

/-- Boundary condition `q^f(0, t) = 0` for `0 ≤ t`: starting at `0`, the root reaches `0` at time
`0 ≤ t`, so `bbmAbsorbedProd f 0 t` vanishes identically. -/
theorem bbmAbsorbedExpectation_zero_left (μ : Measure ℕ) (lam : ℝ) (f : ℝ → ℝ)
    {t : ℝ} (ht : 0 ≤ t) :
    bbmAbsorbedExpectation μ lam f 0 t = 0 := by
  rw [bbmAbsorbedExpectation_def]
  simp [bbmAbsorbedProd_zero_left f ht]

private lemma ae_pos_bbmLifetime_nil (μ : Measure ℕ) [IsProbabilityMeasure μ]
    {lam : ℝ} (hlam : 0 < lam) :
    ∀ᵐ ω ∂bbmMeasure μ lam, 0 < bbmLifetime ω [] := by
  have hmp := measurePreserving_eval_bbmMeasure μ hlam []
  have hlaw : HasLaw (fun ω : BBMSample ↦ bbmLifetime ω []) (expMeasure lam)
      (bbmMeasure μ lam) := by
    let _ := isProbabilityMeasure_expMeasure hlam
    refine ⟨(measurable_bbmLifetime_eval []).aemeasurable, ?_⟩
    change (bbmMeasure μ lam).map ((Prod.fst ∘ Prod.snd) ∘ fun ω : BBMSample ↦ ω []) =
      expMeasure lam
    rw [← Measure.map_map (measurable_fst.comp measurable_snd) hmp.measurable, hmp.map_eq,
      bbmNodeMeasure_def, ← Measure.map_map measurable_fst measurable_snd, Measure.map_snd_prod]
    simp [Measure.map_fst_prod]
  exact TauCeti.Probability.ae_pos_of_hasLaw_expMeasure hlaw

/-- Boundary condition `r_{μ, λ}(x, 0) = 0`. -/
theorem bbmExtinctNeverReachProb_zero_right (μ : Measure ℕ) [IsProbabilityMeasure μ]
    {lam : ℝ} (hlam : 0 < lam) (x : ℝ) :
    bbmExtinctNeverReachProb μ lam x 0 = 0 := by
  let _ := isProbabilityMeasure_bbmMeasure μ hlam
  have hsub : {ω : BBMSample | bbmExtinctBy ω 0 ∧ ¬ bbmReachesBy 0 x 0 ω} ⊆
      {ω : BBMSample | ¬ 0 < bbmLifetime ω []} := fun ω h hpos ↦ by
    have h0 := h.1 [] (ulamHarrisAlive_nil _)
    have hdur : bbmDeathTime ω [] = bbmLifetime ω [] := by
      rw [bbmDeathTime_def, bbmBirthTime_nil, zero_add, bbmLifeDur_def, max_eq_right hpos.le]
    linarith
  rw [bbmExtinctNeverReachProb_def, measureReal_def,
    measure_mono_null hsub (ae_iff.mp (ae_pos_bbmLifetime_nil μ hlam)), ENNReal.toReal_zero]

/-- Boundary condition `s_{μ, λ}(x, 0) = 1` for `0 < x`. -/
theorem bbmNeverReachByProb_zero_right (μ : Measure ℕ) [IsProbabilityMeasure μ]
    {lam x : ℝ} (hlam : 0 < lam) (hx : 0 < x) :
    bbmNeverReachByProb μ lam x 0 = 1 := by
  let _ := isProbabilityMeasure_bbmMeasure μ hlam
  have hdisj : {ω : BBMSample | 0 < bbmLifetime ω []} ⊆
      {ω : BBMSample | ¬ bbmReachesBy 0 x 0 ω} := by
    intro ω hpos ⟨u, _, hbu, s, ⟨hs0, hsL⟩, hval⟩
    cases u with
    | nil =>
      rw [bbmBirthTime_nil, sub_zero, max_self, min_eq_right (bbmLifeDur_nonneg ω [])] at hsL
      rw [le_antisymm hsL hs0, bbmBirthPos_nil, bbmDisp_zero, add_zero] at hval; linarith
    | cons i w =>
      have hpos' : 0 < bbmLifeDur ω [] := by rw [bbmLifeDur_def, max_eq_right hpos.le]; exact hpos
      have hlt : 0 < bbmBirthTime ω (i :: w) := by
        rw [bbmBirthTime_cons]; linarith [bbmBirthTime_nonneg (bbmShift [i] ω) w]
      linarith
  have hnull : bbmMeasure μ lam (univ \ {ω : BBMSample | 0 < bbmLifetime ω []}) = 0 := by
    rw [show univ \ {ω : BBMSample | 0 < bbmLifetime ω []} =
        {ω : BBMSample | ¬ 0 < bbmLifetime ω []} by ext; simp]
    exact ae_iff.mp (ae_pos_bbmLifetime_nil μ hlam)
  have hprob : (bbmMeasure μ lam).real {ω | 0 < bbmLifetime ω []} = 1 := by
    rw [measureReal_def, measure_eq_measure_of_null_sdiff (subset_univ _) hnull,
      measure_univ, ENNReal.toReal_one]
  rw [bbmNeverReachByProb_def]
  exact le_antisymm measureReal_le_one (hprob ▸ measureReal_mono hdisj)

/-- Reaching `target` by time `t` implies reaching `target` at some time. -/
theorem bbmReachesBy_imp_bbmReachesEver {x₀ target t : ℝ} {ω : BBMSample}
    (h : bbmReachesBy x₀ target t ω) : bbmReachesEver x₀ target ω :=
  let ⟨u, hu, _, s, ⟨hs0, hsL⟩, hval⟩ := h
  ⟨u, hu, s, ⟨hs0, hsL.trans (min_le_left _ _)⟩, hval⟩

/-- On the event `bbmExtinctBy ω t`, reaching `target` at any time implies reaching `target` by
time `t`. -/
theorem bbmReachesEver_imp_bbmReachesBy_of_bbmExtinctBy {x₀ target t : ℝ} {ω : BBMSample}
    (hext : bbmExtinctBy ω t) (h : bbmReachesEver x₀ target ω) :
    bbmReachesBy x₀ target t ω := by
  rcases h with ⟨u, hu, s, ⟨hs0, hsL⟩, hval⟩
  have hdu := hext u hu; rw [bbmDeathTime_def] at hdu
  exact ⟨u, hu, by linarith [bbmLifeDur_nonneg ω u], s,
    ⟨hs0, le_min hsL (le_max_of_le_right (by linarith))⟩, hval⟩

/-- Lower sandwich bound `r_{μ, λ}(x, t) ≤ p_{μ, λ}(x)`. -/
theorem bbmExtinctNeverReachProb_le_bbmNeverReachProb (μ : Measure ℕ) [IsProbabilityMeasure μ]
    {lam : ℝ} (hlam : 0 < lam) (x t : ℝ) :
    bbmExtinctNeverReachProb μ lam x t ≤ bbmNeverReachProb μ lam x := by
  let _ := isProbabilityMeasure_bbmMeasure μ hlam
  exact measureReal_mono fun _ h hreach ↦
    h.2 (bbmReachesEver_imp_bbmReachesBy_of_bbmExtinctBy h.1 hreach)

/-- Upper sandwich bound `p_{μ, λ}(x) ≤ s_{μ, λ}(x, t)`. -/
theorem bbmNeverReachProb_le_bbmNeverReachByProb (μ : Measure ℕ) [IsProbabilityMeasure μ]
    {lam : ℝ} (hlam : 0 < lam) (x t : ℝ) :
    bbmNeverReachProb μ lam x ≤ bbmNeverReachByProb μ lam x t := by
  let _ := isProbabilityMeasure_bbmMeasure μ hlam
  exact measureReal_mono fun _ h hreach ↦ h (bbmReachesBy_imp_bbmReachesEver hreach)

end ProbabilitiesAndBounds

end PaperLib.ProbabilityTheory
