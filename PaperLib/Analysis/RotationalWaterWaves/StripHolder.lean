module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Unit-Strip Calculus, $C^{2,\gamma}(\overline{S})$ Hölder Spaces, and Translate Limits

This module develops strip-calculus and $C^{2,\gamma}(\overline{S})$ Hölder-space foundations on
the closed unit strip $\overline{S} = \mathbb{R} \times [0, 1]$ for the Dubreil–Jacotin height
formulation of steady two-dimensional rotational water waves: strip domains and `UniqueDiffOn`,
first- and second-order strip partial derivatives and $2$-jets, Fréchet-derivative identification
and Schwarz symmetry up to the boundary, the strip Hölder space $C^{2,\gamma}(\overline{S})$,
horizontal shifts and reflections, compact $C^{2,\gamma'}$ translate limits, pointwise $2$-jet
and vertical-integral limit persistence, and the within-$[a, b]$ Fundamental Theorem of Calculus.

## Main declarations

- `WaterWave.openUnitStrip`, `WaterWave.closedUnitStrip`, `WaterWave.closure_openUnitStrip`,
  `WaterWave.uniqueDiffOn_closedUnitStrip`: unit-strip geometry.
- `WaterWave.stripDerivQ`, `WaterWave.stripDerivP`, `WaterWave.stripDerivQQ`,
  `WaterWave.stripDerivQP`, `WaterWave.stripDerivPP`, `WaterWave.stripJet`: strip derivatives and
  $2$-jet.
- `WaterWave.hasDerivAt_stripDerivQ_of_contDiffOn_one`,
  `WaterWave.hasDerivWithinAt_stripDerivP_of_contDiffOn_one`,
  `WaterWave.contDiffOn_stripDerivQ_of_contDiffOn_two`,
  `WaterWave.contDiffOn_stripDerivP_of_contDiffOn_two`,
  `WaterWave.derivWithin_stripDerivQ_eq_stripDerivQP`: strip calculus and Schwarz symmetry.
- `WaterWave.MemStripC2Holder`, `WaterWave.MemStripC2Holder.exists_common_bounds`,
  `WaterWave.memStripC2Holder_of_common_bounds`: $C^{2,\gamma}(\overline{S})$ regularity.
- `WaterWave.horizShift`, `WaterWave.horizReflect`, `WaterWave.IsStripTranslateLimit`,
  `WaterWave.jet_eq_zero_of_isStripTranslateLimit`,
  `WaterWave.jet_nonneg_of_isStripTranslateLimit`,
  `WaterWave.intervalIntegral_eq_of_isStripTranslateLimit`,
  `WaterWave.integral_eq_sub_of_hasDerivWithinAt_Icc`: symmetries, translate limits, and FTC.
-/

@[expose] public section

namespace WaterWave

open Filter MeasureTheory Metric Set intervalIntegral
open scoped ContDiff Topology

/-! ### Unit strip domains -/

section StripDomains

/-- The open unit strip $S = \mathbb{R} \times (0, 1) \subseteq \mathbb{R}^2$. -/
def openUnitStrip : Set (ℝ × ℝ) := Set.univ ×ˢ Set.Ioo (0 : ℝ) 1

/-- Definitional set formula for `openUnitStrip`. -/
lemma openUnitStrip_def : openUnitStrip = Set.univ ×ˢ Set.Ioo (0 : ℝ) 1 := rfl

/-- Membership characterization of `openUnitStrip`. -/
@[simp, grind =] lemma mem_openUnitStrip_iff {z : ℝ × ℝ} :
    z ∈ openUnitStrip ↔ z.2 ∈ Set.Ioo (0 : ℝ) 1 := by simp [openUnitStrip]

/-- The closed unit strip $\overline{S} = \mathbb{R} \times [0, 1] \subseteq \mathbb{R}^2$. -/
def closedUnitStrip : Set (ℝ × ℝ) := Set.univ ×ˢ Set.Icc (0 : ℝ) 1

/-- Definitional set formula for `closedUnitStrip`. -/
lemma closedUnitStrip_def : closedUnitStrip = Set.univ ×ˢ Set.Icc (0 : ℝ) 1 := rfl

/-- Membership characterization of `closedUnitStrip`. -/
@[simp, grind =] lemma mem_closedUnitStrip_iff {z : ℝ × ℝ} :
    z ∈ closedUnitStrip ↔ z.2 ∈ Set.Icc (0 : ℝ) 1 := by simp [closedUnitStrip]

/-- Inclusion of the open unit strip in the closed unit strip. -/
theorem openUnitStrip_subset_closedUnitStrip : openUnitStrip ⊆ closedUnitStrip :=
  Set.prod_mono Subset.rfl Set.Ioo_subset_Icc_self

/-- The topological closure of the open unit strip is the closed unit strip. -/
theorem closure_openUnitStrip : closure openUnitStrip = closedUnitStrip := by
  rw [openUnitStrip_def, closedUnitStrip_def, closure_prod_eq, closure_univ,
    closure_Ioo (zero_ne_one : (0 : ℝ) ≠ 1)]

/-- The open unit strip $S = \mathbb{R} \times (0, 1)$ is open in $\mathbb{R}^2$. -/
theorem isOpen_openUnitStrip : IsOpen openUnitStrip := isOpen_univ.prod isOpen_Ioo

/-- The closed unit strip $\overline{S} = \mathbb{R} \times [0, 1]$ is closed in $\mathbb{R}^2$. -/
theorem isClosed_closedUnitStrip : IsClosed closedUnitStrip := isClosed_univ.prod isClosed_Icc

/-- The closed unit strip $\overline{S} = \mathbb{R} \times [0, 1]$ has unique derivatives. -/
theorem uniqueDiffOn_closedUnitStrip : UniqueDiffOn ℝ closedUnitStrip :=
  uniqueDiffOn_univ.prod (uniqueDiffOn_Icc zero_lt_one)

end StripDomains

/-! ### Strip partial derivatives and 2-jet -/

section StripDerivatives

/-- First horizontal partial derivative $\partial_q u(q, p)$ on the unit strip. -/
noncomputable def stripDerivQ (u : ℝ → ℝ → ℝ) (q p : ℝ) : ℝ := deriv (fun q' ↦ u q' p) q

/-- Definitional function formula for `stripDerivQ`. -/
lemma stripDerivQ_def (u : ℝ → ℝ → ℝ) : stripDerivQ u = fun q p ↦ deriv (fun q' ↦ u q' p) q := rfl

/-- Pointwise evaluation of `stripDerivQ`. -/
@[grind =] lemma stripDerivQ_apply (u : ℝ → ℝ → ℝ) (q p : ℝ) :
    stripDerivQ u q p = deriv (fun q' ↦ u q' p) q := rfl

/-- First vertical within-$[0, 1]$ partial derivative $\partial_p u(q, p)$ on the unit strip. -/
noncomputable def stripDerivP (u : ℝ → ℝ → ℝ) (q p : ℝ) : ℝ :=
  derivWithin (fun p' ↦ u q p') (Set.Icc (0 : ℝ) 1) p

/-- Definitional function formula for `stripDerivP`. -/
lemma stripDerivP_def (u : ℝ → ℝ → ℝ) :
    stripDerivP u = fun q p ↦ derivWithin (fun p' ↦ u q p') (Set.Icc (0 : ℝ) 1) p := rfl

/-- Pointwise evaluation of `stripDerivP`. -/
@[grind =] lemma stripDerivP_apply (u : ℝ → ℝ → ℝ) (q p : ℝ) :
    stripDerivP u q p = derivWithin (fun p' ↦ u q p') (Set.Icc (0 : ℝ) 1) p := rfl

/-- Second horizontal partial derivative $\partial_{qq} u(q, p)$ on the unit strip. -/
noncomputable def stripDerivQQ (u : ℝ → ℝ → ℝ) (q p : ℝ) : ℝ :=
  deriv (fun q' ↦ stripDerivQ u q' p) q

/-- Definitional function formula for `stripDerivQQ`. -/
lemma stripDerivQQ_def (u : ℝ → ℝ → ℝ) :
    stripDerivQQ u = fun q p ↦ deriv (fun q' ↦ stripDerivQ u q' p) q := rfl

/-- Pointwise evaluation of `stripDerivQQ`. -/
@[grind =] lemma stripDerivQQ_apply (u : ℝ → ℝ → ℝ) (q p : ℝ) :
    stripDerivQQ u q p = deriv (fun q' ↦ stripDerivQ u q' p) q := rfl

/-- Mixed second partial derivative $\partial_q \partial_p u(q, p)$ on the unit strip. -/
noncomputable def stripDerivQP (u : ℝ → ℝ → ℝ) (q p : ℝ) : ℝ :=
  deriv (fun q' ↦ stripDerivP u q' p) q

/-- Definitional function formula for `stripDerivQP`. -/
lemma stripDerivQP_def (u : ℝ → ℝ → ℝ) :
    stripDerivQP u = fun q p ↦ deriv (fun q' ↦ stripDerivP u q' p) q := rfl

/-- Pointwise evaluation of `stripDerivQP`. -/
@[grind =] lemma stripDerivQP_apply (u : ℝ → ℝ → ℝ) (q p : ℝ) :
    stripDerivQP u q p = deriv (fun q' ↦ stripDerivP u q' p) q := rfl

/-- Second vertical within-$[0, 1]$ partial derivative $\partial_{pp} u(q, p)$ on the unit strip. -/
noncomputable def stripDerivPP (u : ℝ → ℝ → ℝ) (q p : ℝ) : ℝ :=
  derivWithin (fun p' ↦ stripDerivP u q p') (Set.Icc (0 : ℝ) 1) p

/-- Definitional function formula for `stripDerivPP`. -/
lemma stripDerivPP_def (u : ℝ → ℝ → ℝ) :
    stripDerivPP u =
      fun q p ↦ derivWithin (fun p' ↦ stripDerivP u q p') (Set.Icc (0 : ℝ) 1) p := rfl

/-- Pointwise evaluation of `stripDerivPP`. -/
@[grind =] lemma stripDerivPP_apply (u : ℝ → ℝ → ℝ) (q p : ℝ) :
    stripDerivPP u q p = derivWithin (fun p' ↦ stripDerivP u q p') (Set.Icc (0 : ℝ) 1) p := rfl

/-- The $2$-jet $(u, u_q, u_p, u_{qq}, u_{qp}, u_{pp})(q, p) \in \mathbb{R}^6$ on the unit strip. -/
noncomputable def stripJet (u : ℝ → ℝ → ℝ) (q p : ℝ) : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ :=
  (u q p, stripDerivQ u q p, stripDerivP u q p,
    stripDerivQQ u q p, stripDerivQP u q p, stripDerivPP u q p)

/-- Definitional function formula for `stripJet`. -/
lemma stripJet_def (u : ℝ → ℝ → ℝ) :
    stripJet u = fun q p ↦ (u q p, stripDerivQ u q p, stripDerivP u q p,
      stripDerivQQ u q p, stripDerivQP u q p, stripDerivPP u q p) := rfl

/-- Pointwise evaluation of `stripJet`. -/
@[grind =] lemma stripJet_apply (u : ℝ → ℝ → ℝ) (q p : ℝ) :
    stripJet u q p = (u q p, stripDerivQ u q p, stripDerivP u q p,
      stripDerivQQ u q p, stripDerivQP u q p, stripDerivPP u q p) := rfl

end StripDerivatives

/-! ### `ContDiffOn` strip partial-derivative calculus and Schwarz symmetry -/

section StripCalculus

/-- Horizontal differentiability of a $C^1(\overline{S})$ function along $(1, 0)$. -/
theorem hasDerivAt_stripDerivQ_of_contDiffOn_one {u : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ 1 (Function.uncurry u) closedUnitStrip) {q p : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivAt (fun q' ↦ u q' p)
      (fderivWithin ℝ (Function.uncurry u) closedUnitStrip (q, p) (1, 0)) q := by
  have hdiff := (hu.differentiableOn one_ne_zero) (q, p) ⟨mem_univ q, hp⟩
  have hcurve : HasDerivWithinAt (fun q' : ℝ ↦ (q', p)) ((1 : ℝ), (0 : ℝ)) Set.univ q :=
    ((hasDerivAt_id q).prodMk (hasDerivAt_const q p)).hasDerivWithinAt
  have hcomp := hdiff.hasFDerivWithinAt.comp_hasDerivWithinAt q hcurve
    (fun q' _ ↦ (⟨mem_univ q', hp⟩ : (q', p) ∈ closedUnitStrip))
  exact hasDerivWithinAt_univ.mp hcomp

/-- Identification of `stripDerivQ` with `fderivWithin` along $(1, 0)$ for $C^1(\overline{S})$. -/
theorem stripDerivQ_eq_fderivWithin_of_contDiffOn_one {u : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ 1 (Function.uncurry u) closedUnitStrip) {q p : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    stripDerivQ u q p = fderivWithin ℝ (Function.uncurry u) closedUnitStrip (q, p) (1, 0) :=
  (hasDerivAt_stripDerivQ_of_contDiffOn_one hu hp).deriv

/-- Vertical within-$[0, 1]$ differentiability of a $C^1(\overline{S})$ function along $(0, 1)$. -/
theorem hasDerivWithinAt_stripDerivP_of_contDiffOn_one {u : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ 1 (Function.uncurry u) closedUnitStrip) {q p : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun p' ↦ u q p')
      (fderivWithin ℝ (Function.uncurry u) closedUnitStrip (q, p) (0, 1))
      (Set.Icc (0 : ℝ) 1) p := by
  have hdiff := (hu.differentiableOn one_ne_zero) (q, p) ⟨mem_univ q, hp⟩
  have hcurve : HasDerivWithinAt (fun p' : ℝ ↦ (q, p')) ((0 : ℝ), (1 : ℝ)) (Set.Icc (0 : ℝ) 1) p :=
    ((hasDerivAt_const p q).prodMk (hasDerivAt_id p)).hasDerivWithinAt
  exact hdiff.hasFDerivWithinAt.comp_hasDerivWithinAt p hcurve fun _ hp' ↦ ⟨mem_univ q, hp'⟩

/-- Identification of `stripDerivP` with `fderivWithin` along $(0, 1)$ for $C^1(\overline{S})$. -/
theorem stripDerivP_eq_fderivWithin_of_contDiffOn_one {u : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ 1 (Function.uncurry u) closedUnitStrip) {q p : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    stripDerivP u q p = fderivWithin ℝ (Function.uncurry u) closedUnitStrip (q, p) (0, 1) :=
  (hasDerivWithinAt_stripDerivP_of_contDiffOn_one hu hp).derivWithin
    (uniqueDiffOn_Icc zero_lt_one p hp)

/-- Continuity on $\overline{S}$ of `stripDerivQ` for $C^1(\overline{S})$ functions. -/
theorem continuousOn_stripDerivQ_of_contDiffOn_one {u : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ 1 (Function.uncurry u) closedUnitStrip) :
    ContinuousOn (Function.uncurry (stripDerivQ u)) closedUnitStrip :=
  ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).continuous.comp_continuousOn
    (hu.continuousOn_fderivWithin uniqueDiffOn_closedUnitStrip le_rfl)).congr
    fun _ hz ↦ stripDerivQ_eq_fderivWithin_of_contDiffOn_one hu (mem_closedUnitStrip_iff.mp hz)

/-- Continuity on $\overline{S}$ of `stripDerivP` for $C^1(\overline{S})$ functions. -/
theorem continuousOn_stripDerivP_of_contDiffOn_one {u : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ 1 (Function.uncurry u) closedUnitStrip) :
    ContinuousOn (Function.uncurry (stripDerivP u)) closedUnitStrip :=
  ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).continuous.comp_continuousOn
    (hu.continuousOn_fderivWithin uniqueDiffOn_closedUnitStrip le_rfl)).congr
    fun _ hz ↦ stripDerivP_eq_fderivWithin_of_contDiffOn_one hu (mem_closedUnitStrip_iff.mp hz)

/-- $C^1(\overline{S})$ regularity of `stripDerivQ` for $C^2(\overline{S})$ functions. -/
theorem contDiffOn_stripDerivQ_of_contDiffOn_two {u : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 (Function.uncurry u) closedUnitStrip) :
    ContDiffOn ℝ 1 (Function.uncurry (stripDerivQ u)) closedUnitStrip :=
  ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).contDiff.comp_contDiffOn
    (hu.fderivWithin uniqueDiffOn_closedUnitStrip (by decide))).congr
    fun _ hz ↦ stripDerivQ_eq_fderivWithin_of_contDiffOn_one (hu.of_le one_le_two)
      (mem_closedUnitStrip_iff.mp hz)

/-- $C^1(\overline{S})$ regularity of `stripDerivP` for $C^2(\overline{S})$ functions. -/
theorem contDiffOn_stripDerivP_of_contDiffOn_two {u : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 (Function.uncurry u) closedUnitStrip) :
    ContDiffOn ℝ 1 (Function.uncurry (stripDerivP u)) closedUnitStrip :=
  ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).contDiff.comp_contDiffOn
    (hu.fderivWithin uniqueDiffOn_closedUnitStrip (by decide))).congr
    fun _ hz ↦ stripDerivP_eq_fderivWithin_of_contDiffOn_one (hu.of_le one_le_two)
      (mem_closedUnitStrip_iff.mp hz)

private lemma derivWithin_stripDerivQ_eq_stripDerivQP_open {u : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 (Function.uncurry u) closedUnitStrip) {q p : ℝ}
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    derivWithin (fun p' ↦ stripDerivQ u q p') (Set.Icc (0 : ℝ) 1) p = stripDerivQP u q p := by
  have hnhds_open : openUnitStrip ∈ 𝓝 (q, p) := isOpen_openUnitStrip.mem_nhds ⟨mem_univ q, hp⟩
  have hu_at : ContDiffAt ℝ 2 (Function.uncurry u) (q, p) :=
    hu.contDiffAt (Filter.mem_of_superset hnhds_open openUnitStrip_subset_closedUnitStrip)
  have hf_eq : ∀ z ∈ openUnitStrip,
      fderivWithin ℝ (Function.uncurry u) closedUnitStrip z = fderiv ℝ (Function.uncurry u) z :=
    fun z hz ↦ fderivWithin_of_mem_nhds <| Filter.mem_of_superset
      (isOpen_openUnitStrip.mem_nhds hz) openUnitStrip_subset_closedUnitStrip
  have hQ_ev : Function.uncurry (stripDerivQ u) =ᶠ[𝓝 (q, p)]
      fun z ↦ fderiv ℝ (Function.uncurry u) z (1, 0) :=
    Filter.mem_of_superset hnhds_open fun ⟨q', p'⟩ hz ↦ by
      change stripDerivQ u q' p' = fderiv ℝ (Function.uncurry u) (q', p') (1, 0)
      rw [stripDerivQ_eq_fderivWithin_of_contDiffOn_one (hu.of_le one_le_two)
        (Ioo_subset_Icc_self (mem_openUnitStrip_iff.mp hz)), hf_eq (q', p') hz]
  have hP_ev : Function.uncurry (stripDerivP u) =ᶠ[𝓝 (q, p)]
      fun z ↦ fderiv ℝ (Function.uncurry u) z (0, 1) :=
    Filter.mem_of_superset hnhds_open fun ⟨q', p'⟩ hz ↦ by
      change stripDerivP u q' p' = fderiv ℝ (Function.uncurry u) (q', p') (0, 1)
      rw [stripDerivP_eq_fderivWithin_of_contDiffOn_one (hu.of_le one_le_two)
        (Ioo_subset_Icc_self (mem_openUnitStrip_iff.mp hz)), hf_eq (q', p') hz]
  have hdf := ((hu_at.fderiv_right (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have hdQ_f := (((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).hasFDerivAt.comp
    (q, p) hdf).congr_of_eventuallyEq hQ_ev)
  have hdP_f := (((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp
    (q, p) hdf).congr_of_eventuallyEq hP_ev)
  have hd_p : HasDerivAt (fun p' ↦ stripDerivQ u q p')
      (fderiv ℝ (fderiv ℝ (Function.uncurry u)) (q, p) (0, 1) (1, 0)) p :=
    hdQ_f.comp_hasDerivAt p ((hasDerivAt_const p q).prodMk (hasDerivAt_id p))
  have hd_q : HasDerivAt (fun q' ↦ stripDerivP u q' p)
      (fderiv ℝ (fderiv ℝ (Function.uncurry u)) (q, p) (1, 0) (0, 1)) q := by
    simpa [Function.comp_def] using
      hdP_f.comp_hasDerivAt q ((hasDerivAt_id' q).prodMk (hasDerivAt_const q p))
  rw [hd_p.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one p (Ioo_subset_Icc_self hp)),
    stripDerivQP_apply, hd_q.deriv]
  exact (hu_at.isSymmSndFDerivAt (by simp)).eq (0, 1) (1, 0)

/-- Schwarz symmetry $\partial_p \partial_q u = \partial_q \partial_p u$ across the closed unit
strip $\overline{S}$ for every $C^2(\overline{S})$ function. -/
theorem derivWithin_stripDerivQ_eq_stripDerivQP {u : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 (Function.uncurry u) closedUnitStrip) {q p : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    derivWithin (fun p' ↦ stripDerivQ u q p') (Set.Icc (0 : ℝ) 1) p = stripDerivQP u q p := by
  have hcont_lhs := continuousOn_stripDerivP_of_contDiffOn_one
    (contDiffOn_stripDerivQ_of_contDiffOn_two hu)
  have hcont_rhs := continuousOn_stripDerivQ_of_contDiffOn_one
    (contDiffOn_stripDerivP_of_contDiffOn_two hu)
  obtain ⟨zSeq, hz_mem, hz_tend⟩ := mem_closure_iff_seq_limit.mp
    (show (q, p) ∈ closure openUnitStrip by rw [closure_openUnitStrip]; exact ⟨mem_univ q, hp⟩)
  have ht_within : Tendsto zSeq atTop (𝓝[closedUnitStrip] (q, p)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hz_tend
      (Eventually.of_forall fun n ↦ openUnitStrip_subset_closedUnitStrip (hz_mem n))
  have heq : (Function.uncurry (stripDerivP (stripDerivQ u)) ∘ zSeq) =
      (Function.uncurry (stripDerivQP u) ∘ zSeq) :=
    funext fun n ↦ derivWithin_stripDerivQ_eq_stripDerivQP_open hu
      (mem_openUnitStrip_iff.mp (hz_mem n))
  exact tendsto_nhds_unique ((hcont_lhs (q, p) ⟨mem_univ q, hp⟩).tendsto.comp ht_within)
    (heq ▸ (hcont_rhs (q, p) ⟨mem_univ q, hp⟩).tendsto.comp ht_within)

end StripCalculus

/-! ### Strip $C^{2,\gamma}(\overline{S})$ Hölder space -/

section StripHolderSpace

/-- Membership of a strip function $u : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ in the Hölder
space $C^{2,\gamma}(\overline{S})$: $0 < \gamma < 1$, $u \in C^2(\overline{S})$, $u$ and its
partial derivatives up to second order are uniformly bounded on $\overline{S}$, and the second
partial derivatives $(u_{qq}, u_{qp}, u_{pp})$ are uniformly $\gamma$-Hölder on $\overline{S}$. -/
def MemStripC2Holder (γ : ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  0 < γ ∧ γ < 1 ∧
    ContDiffOn ℝ 2 (Function.uncurry u) closedUnitStrip ∧
    (∃ B : ℝ, 0 ≤ B ∧ ∀ z ∈ closedUnitStrip,
      |u z.1 z.2| ≤ B ∧ |stripDerivQ u z.1 z.2| ≤ B ∧ |stripDerivP u z.1 z.2| ≤ B ∧
        |stripDerivQQ u z.1 z.2| ≤ B ∧ |stripDerivQP u z.1 z.2| ≤ B ∧
        |stripDerivPP u z.1 z.2| ≤ B) ∧
    (∃ H : ℝ, 0 ≤ H ∧ ∀ z₁ ∈ closedUnitStrip, ∀ z₂ ∈ closedUnitStrip,
      |stripDerivQQ u z₁.1 z₁.2 - stripDerivQQ u z₂.1 z₂.2| ≤ H * dist z₁ z₂ ^ γ ∧
        |stripDerivQP u z₁.1 z₁.2 - stripDerivQP u z₂.1 z₂.2| ≤ H * dist z₁ z₂ ^ γ ∧
        |stripDerivPP u z₁.1 z₁.2 - stripDerivPP u z₂.1 z₂.2| ≤ H * dist z₁ z₂ ^ γ)

/-- Definitional unfolding of `MemStripC2Holder`. -/
@[simp, grind =] lemma memStripC2Holder_iff (γ : ℝ) (u : ℝ → ℝ → ℝ) :
    MemStripC2Holder γ u ↔
      0 < γ ∧ γ < 1 ∧
        ContDiffOn ℝ 2 (Function.uncurry u) closedUnitStrip ∧
        (∃ B : ℝ, 0 ≤ B ∧ ∀ z ∈ closedUnitStrip,
          |u z.1 z.2| ≤ B ∧ |stripDerivQ u z.1 z.2| ≤ B ∧ |stripDerivP u z.1 z.2| ≤ B ∧
            |stripDerivQQ u z.1 z.2| ≤ B ∧ |stripDerivQP u z.1 z.2| ≤ B ∧
            |stripDerivPP u z.1 z.2| ≤ B) ∧
        (∃ H : ℝ, 0 ≤ H ∧ ∀ z₁ ∈ closedUnitStrip, ∀ z₂ ∈ closedUnitStrip,
          |stripDerivQQ u z₁.1 z₁.2 - stripDerivQQ u z₂.1 z₂.2| ≤ H * dist z₁ z₂ ^ γ ∧
            |stripDerivQP u z₁.1 z₁.2 - stripDerivQP u z₂.1 z₂.2| ≤ H * dist z₁ z₂ ^ γ ∧
            |stripDerivPP u z₁.1 z₁.2 - stripDerivPP u z₂.1 z₂.2| ≤ H * dist z₁ z₂ ^ γ) :=
  Iff.rfl

/-- Positivity $0 < \gamma$ extracted from `MemStripC2Holder`. -/
lemma MemStripC2Holder.gamma_pos {γ : ℝ} {u : ℝ → ℝ → ℝ} (hu : MemStripC2Holder γ u) : 0 < γ := hu.1

/-- Upper bound $\gamma < 1$ extracted from `MemStripC2Holder`. -/
lemma MemStripC2Holder.gamma_lt_one {γ : ℝ} {u : ℝ → ℝ → ℝ} (hu : MemStripC2Holder γ u) : γ < 1 :=
  hu.2.1

/-- $C^2(\overline{S})$ regularity extracted from `MemStripC2Holder`. -/
lemma MemStripC2Holder.contDiffOn {γ : ℝ} {u : ℝ → ℝ → ℝ} (hu : MemStripC2Holder γ u) :
    ContDiffOn ℝ 2 (Function.uncurry u) closedUnitStrip := hu.2.2.1

/-- Extract simultaneous uniform $C^2$ and $\gamma$-Hölder constants $(B, H)$ from
`MemStripC2Holder`. -/
theorem MemStripC2Holder.exists_common_bounds {γ : ℝ} {u : ℝ → ℝ → ℝ} (hu : MemStripC2Holder γ u) :
    ∃ B H : ℝ, 0 ≤ B ∧ 0 ≤ H ∧
      (∀ z ∈ closedUnitStrip,
        |u z.1 z.2| ≤ B ∧ |stripDerivQ u z.1 z.2| ≤ B ∧ |stripDerivP u z.1 z.2| ≤ B ∧
          |stripDerivQQ u z.1 z.2| ≤ B ∧ |stripDerivQP u z.1 z.2| ≤ B ∧
          |stripDerivPP u z.1 z.2| ≤ B) ∧
      (∀ z₁ ∈ closedUnitStrip, ∀ z₂ ∈ closedUnitStrip,
        |stripDerivQQ u z₁.1 z₁.2 - stripDerivQQ u z₂.1 z₂.2| ≤ H * dist z₁ z₂ ^ γ ∧
          |stripDerivQP u z₁.1 z₁.2 - stripDerivQP u z₂.1 z₂.2| ≤ H * dist z₁ z₂ ^ γ ∧
          |stripDerivPP u z₁.1 z₁.2 - stripDerivPP u z₂.1 z₂.2| ≤ H * dist z₁ z₂ ^ γ) := by
  obtain ⟨_, _, _, ⟨B, hB, hbdd⟩, ⟨H, hH, hhold⟩⟩ := hu
  exact ⟨B, H, hB, hH, hbdd, hhold⟩

/-- Construct `MemStripC2Holder` from $C^2(\overline{S})$ regularity together with uniform $C^2$
bound $B \ge 0$ and second-derivative $\gamma$-Hölder constant $H \ge 0$. -/
theorem memStripC2Holder_of_common_bounds {γ B H : ℝ} {u : ℝ → ℝ → ℝ}
    (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (hcd : ContDiffOn ℝ 2 (Function.uncurry u) closedUnitStrip)
    (hB : 0 ≤ B) (hH : 0 ≤ H)
    (hbdd : ∀ z ∈ closedUnitStrip,
      |u z.1 z.2| ≤ B ∧ |stripDerivQ u z.1 z.2| ≤ B ∧ |stripDerivP u z.1 z.2| ≤ B ∧
        |stripDerivQQ u z.1 z.2| ≤ B ∧ |stripDerivQP u z.1 z.2| ≤ B ∧
        |stripDerivPP u z.1 z.2| ≤ B)
    (hhold : ∀ z₁ ∈ closedUnitStrip, ∀ z₂ ∈ closedUnitStrip,
      |stripDerivQQ u z₁.1 z₁.2 - stripDerivQQ u z₂.1 z₂.2| ≤ H * dist z₁ z₂ ^ γ ∧
        |stripDerivQP u z₁.1 z₁.2 - stripDerivQP u z₂.1 z₂.2| ≤ H * dist z₁ z₂ ^ γ ∧
        |stripDerivPP u z₁.1 z₁.2 - stripDerivPP u z₂.1 z₂.2| ≤ H * dist z₁ z₂ ^ γ) :
    MemStripC2Holder γ u := ⟨hγ₀, hγ₁, hcd, ⟨B, hB, hbdd⟩, ⟨H, hH, hhold⟩⟩

/-- Positive witness: the vertical coordinate function $(q, p) \mapsto p$ belongs to
$C^{2,\gamma}(\overline{S})$ for every $\gamma \in (0, 1)$. -/
theorem memStripC2Holder_snd {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1) :
    MemStripC2Holder γ (fun _ p ↦ p) := by
  have hQ : ∀ q p : ℝ, stripDerivQ (fun _ p ↦ p) q p = 0 := fun _ _ ↦ by simp [stripDerivQ_apply]
  have hP : ∀ q : ℝ, ∀ p ∈ Set.Icc (0 : ℝ) 1, stripDerivP (fun _ p ↦ p) q p = 1 := fun _ p hp ↦
    (hasDerivWithinAt_id p (Set.Icc (0 : ℝ) 1)).derivWithin (uniqueDiffOn_Icc zero_lt_one p hp)
  have hQQ : ∀ q p : ℝ, stripDerivQQ (fun _ p ↦ p) q p = 0 := fun _ _ ↦ by
    simp [stripDerivQQ_apply, hQ]
  have hQP : ∀ q : ℝ, ∀ p ∈ Set.Icc (0 : ℝ) 1, stripDerivQP (fun _ p ↦ p) q p = 0 :=
    fun q p hp ↦ by
      rw [stripDerivQP_apply,
        show (fun q' ↦ stripDerivP (fun _ p ↦ p) q' p) = fun _ ↦ (1 : ℝ) from
          funext fun q' ↦ hP q' p hp, deriv_const]
  have hPP : ∀ q : ℝ, ∀ p ∈ Set.Icc (0 : ℝ) 1, stripDerivPP (fun _ p ↦ p) q p = 0 :=
    fun q p hp ↦ by
      have heq : EqOn (fun p' ↦ stripDerivP (fun _ p ↦ p) q p') (fun _ ↦ (1 : ℝ))
          (Set.Icc (0 : ℝ) 1) := fun p' hp' ↦ hP q p' hp'
      rw [stripDerivPP_apply, derivWithin_congr heq (heq hp)]
      exact (hasDerivWithinAt_const p (Set.Icc (0 : ℝ) 1) (1 : ℝ)).derivWithin
        (uniqueDiffOn_Icc zero_lt_one p hp)
  refine memStripC2Holder_of_common_bounds hγ₀ hγ₁ contDiff_snd.contDiffOn zero_le_one le_rfl
    (fun z hz ↦ ?_) (fun z₁ hz₁ z₂ hz₂ ↦ ?_)
  · have hp : z.2 ∈ Set.Icc (0 : ℝ) 1 := mem_closedUnitStrip_iff.mp hz
    rw [hQ, hP z.1 z.2 hp, hQQ, hQP z.1 z.2 hp, hPP z.1 z.2 hp]
    simp [abs_of_nonneg hp.1, hp.2]
  · have hp₁ := mem_closedUnitStrip_iff.mp hz₁; have hp₂ := mem_closedUnitStrip_iff.mp hz₂
    rw [hQQ, hQQ, hQP z₁.1 z₁.2 hp₁, hQP z₂.1 z₂.2 hp₂, hPP z₁.1 z₁.2 hp₁, hPP z₂.1 z₂.2 hp₂]
    simp

/-- No function satisfies `MemStripC2Holder` when $\gamma \le 0$. -/
theorem not_memStripC2Holder_of_le_zero {γ : ℝ} (hγ : γ ≤ 0) (u : ℝ → ℝ → ℝ) :
    ¬ MemStripC2Holder γ u := fun hu ↦ not_lt_of_ge hγ hu.gamma_pos

/-- No function satisfies `MemStripC2Holder` when $1 \le \gamma$. -/
theorem not_memStripC2Holder_of_one_le {γ : ℝ} (hγ : 1 ≤ γ) (u : ℝ → ℝ → ℝ) :
    ¬ MemStripC2Holder γ u := fun hu ↦ not_lt_of_ge hγ hu.gamma_lt_one

/-- Negative witness: the unbounded horizontal coordinate $(q, p) \mapsto q$ fails
`MemStripC2Holder` for every $\gamma \in \mathbb{R}$. -/
theorem not_memStripC2Holder_fst (γ : ℝ) : ¬ MemStripC2Holder γ (fun q _ ↦ q) := by
  intro hu
  obtain ⟨B, _, hB, _, hbdd, _⟩ := hu.exists_common_bounds
  have hle := (hbdd (B + 1, 0) ⟨mem_univ _, left_mem_Icc.mpr zero_le_one⟩).1
  rw [abs_of_nonneg (by linarith)] at hle; linarith

end StripHolderSpace

/-! ### Horizontal shift, reflection, and translate limits -/

section SymmetriesAndTranslateLimits

/-- Horizontal translation $(\tau_{q_0} u)(q, p) := u(q + q_0, p)$ on the unit strip. -/
def horizShift (q₀ : ℝ) (u : ℝ → ℝ → ℝ) : ℝ → ℝ → ℝ := fun q p ↦ u (q + q₀) p

/-- Definitional function formula for `horizShift`. -/
lemma horizShift_def (q₀ : ℝ) (u : ℝ → ℝ → ℝ) : horizShift q₀ u = fun q p ↦ u (q + q₀) p := rfl

/-- Pointwise evaluation of `horizShift`. -/
@[simp, grind =] lemma horizShift_apply (q₀ : ℝ) (u : ℝ → ℝ → ℝ) (q p : ℝ) :
    horizShift q₀ u q p = u (q + q₀) p := rfl

/-- Horizontal derivative of a horizontally shifted strip function. -/
@[simp, grind =] theorem stripDerivQ_horizShift (q₀ : ℝ) (u : ℝ → ℝ → ℝ) (q p : ℝ) :
    stripDerivQ (horizShift q₀ u) q p = stripDerivQ u (q + q₀) p :=
  deriv_comp_add_const (fun q' ↦ u q' p) q₀ q

/-- Vertical derivative of a horizontally shifted strip function. -/
@[simp, grind =] theorem stripDerivP_horizShift (q₀ : ℝ) (u : ℝ → ℝ → ℝ) (q p : ℝ) :
    stripDerivP (horizShift q₀ u) q p = stripDerivP u (q + q₀) p := rfl

/-- Second horizontal derivative of a horizontally shifted strip function. -/
@[simp, grind =] theorem stripDerivQQ_horizShift (q₀ : ℝ) (u : ℝ → ℝ → ℝ) (q p : ℝ) :
    stripDerivQQ (horizShift q₀ u) q p = stripDerivQQ u (q + q₀) p := by
  rw [stripDerivQQ_apply, show (fun q' ↦ stripDerivQ (horizShift q₀ u) q' p) =
    fun q' ↦ stripDerivQ u (q' + q₀) p from funext fun q' ↦ stripDerivQ_horizShift q₀ u q' p,
    deriv_comp_add_const (fun q' ↦ stripDerivQ u q' p) q₀ q, ← stripDerivQQ_apply]

/-- Mixed second derivative of a horizontally shifted strip function. -/
@[simp, grind =] theorem stripDerivQP_horizShift (q₀ : ℝ) (u : ℝ → ℝ → ℝ) (q p : ℝ) :
    stripDerivQP (horizShift q₀ u) q p = stripDerivQP u (q + q₀) p :=
  deriv_comp_add_const (fun q' ↦ stripDerivP u q' p) q₀ q

/-- Second vertical derivative of a horizontally shifted strip function. -/
@[simp, grind =] theorem stripDerivPP_horizShift (q₀ : ℝ) (u : ℝ → ℝ → ℝ) (q p : ℝ) :
    stripDerivPP (horizShift q₀ u) q p = stripDerivPP u (q + q₀) p := rfl

/-- Full $2$-jet of a horizontally shifted strip function. -/
@[simp, grind =] theorem stripJet_horizShift (q₀ : ℝ) (u : ℝ → ℝ → ℝ) (q p : ℝ) :
    stripJet (horizShift q₀ u) q p = stripJet u (q + q₀) p := by simp [stripJet_apply]

/-- Horizontal translation invariance of $C^{2,\gamma}(\overline{S})$ membership. -/
theorem memStripC2Holder_horizShift {γ : ℝ} {u : ℝ → ℝ → ℝ} (q₀ : ℝ)
    (hu : MemStripC2Holder γ u) : MemStripC2Holder γ (horizShift q₀ u) := by
  obtain ⟨B, H, hB, hH, hbdd, hhold⟩ := hu.exists_common_bounds
  have hcd : ContDiffOn ℝ 2 (Function.uncurry (horizShift q₀ u)) closedUnitStrip :=
    hu.contDiffOn.comp ((contDiff_fst.add contDiff_const).prodMk contDiff_snd).contDiffOn
      fun _ hz ↦ ⟨mem_univ _, mem_closedUnitStrip_iff.mp hz⟩
  have hdist : ∀ z₁ z₂ : ℝ × ℝ, dist (z₁.1 + q₀, z₁.2) (z₂.1 + q₀, z₂.2) = dist z₁ z₂ :=
    fun _ _ ↦ by simp [Prod.dist_eq, Real.dist_eq]
  refine memStripC2Holder_of_common_bounds hu.gamma_pos hu.gamma_lt_one hcd hB hH
    (fun z hz ↦ ?_) (fun z₁ hz₁ z₂ hz₂ ↦ ?_)
  · simpa only [horizShift_apply, stripDerivQ_horizShift, stripDerivP_horizShift,
      stripDerivQQ_horizShift, stripDerivQP_horizShift, stripDerivPP_horizShift] using
      hbdd (z.1 + q₀, z.2) ⟨mem_univ _, mem_closedUnitStrip_iff.mp hz⟩
  · have hh := hhold (z₁.1 + q₀, z₁.2) ⟨mem_univ _, mem_closedUnitStrip_iff.mp hz₁⟩
      (z₂.1 + q₀, z₂.2) ⟨mem_univ _, mem_closedUnitStrip_iff.mp hz₂⟩
    rw [hdist] at hh
    simpa only [stripDerivQQ_horizShift, stripDerivQP_horizShift, stripDerivPP_horizShift] using hh

/-- Horizontal reflection $(R u)(q, p) := u(-q, p)$ across $q = 0$ on the unit strip. -/
def horizReflect (u : ℝ → ℝ → ℝ) : ℝ → ℝ → ℝ := fun q p ↦ u (-q) p

/-- Definitional function formula for `horizReflect`. -/
lemma horizReflect_def (u : ℝ → ℝ → ℝ) : horizReflect u = fun q p ↦ u (-q) p := rfl

/-- Pointwise evaluation of `horizReflect`. -/
@[simp, grind =] lemma horizReflect_apply (u : ℝ → ℝ → ℝ) (q p : ℝ) :
    horizReflect u q p = u (-q) p := rfl

/-- Horizontal reflection is an involution on strip functions. -/
@[simp, grind =] lemma horizReflect_horizReflect (u : ℝ → ℝ → ℝ) :
    horizReflect (horizReflect u) = u := by ext q p; simp [horizReflect]

/-- Horizontal derivative of a horizontally reflected strip function. -/
@[simp, grind =] theorem stripDerivQ_horizReflect (u : ℝ → ℝ → ℝ) (q p : ℝ) :
    stripDerivQ (horizReflect u) q p = -stripDerivQ u (-q) p :=
  deriv_comp_neg (fun q' ↦ u q' p) q

/-- Vertical derivative of a horizontally reflected strip function. -/
@[simp, grind =] theorem stripDerivP_horizReflect (u : ℝ → ℝ → ℝ) (q p : ℝ) :
    stripDerivP (horizReflect u) q p = stripDerivP u (-q) p := rfl

/-- Second horizontal derivative of a horizontally reflected strip function. -/
@[simp, grind =] theorem stripDerivQQ_horizReflect (u : ℝ → ℝ → ℝ) (q p : ℝ) :
    stripDerivQQ (horizReflect u) q p = stripDerivQQ u (-q) p := by
  rw [stripDerivQQ_apply, show (fun q' ↦ stripDerivQ (horizReflect u) q' p) =
    -(fun q' ↦ stripDerivQ u (-q') p) from funext fun q' ↦ stripDerivQ_horizReflect u q' p,
    deriv.neg, deriv_comp_neg (fun q' ↦ stripDerivQ u q' p) q, neg_neg, ← stripDerivQQ_apply]

/-- Mixed second derivative of a horizontally reflected strip function. -/
@[simp, grind =] theorem stripDerivQP_horizReflect (u : ℝ → ℝ → ℝ) (q p : ℝ) :
    stripDerivQP (horizReflect u) q p = -stripDerivQP u (-q) p :=
  deriv_comp_neg (fun q' ↦ stripDerivP u q' p) q

/-- Second vertical derivative of a horizontally reflected strip function. -/
@[simp, grind =] theorem stripDerivPP_horizReflect (u : ℝ → ℝ → ℝ) (q p : ℝ) :
    stripDerivPP (horizReflect u) q p = stripDerivPP u (-q) p := rfl

/-- Horizontal reflection invariance of $C^{2,\gamma}(\overline{S})$ membership. -/
theorem memStripC2Holder_horizReflect {γ : ℝ} {u : ℝ → ℝ → ℝ} (hu : MemStripC2Holder γ u) :
    MemStripC2Holder γ (horizReflect u) := by
  obtain ⟨B, H, hB, hH, hbdd, hhold⟩ := hu.exists_common_bounds
  have hcd : ContDiffOn ℝ 2 (Function.uncurry (horizReflect u)) closedUnitStrip :=
    hu.contDiffOn.comp (contDiff_fst.neg.prodMk contDiff_snd).contDiffOn
      fun _ hz ↦ ⟨mem_univ _, mem_closedUnitStrip_iff.mp hz⟩
  have hdist : ∀ z₁ z₂ : ℝ × ℝ, dist (-z₁.1, z₁.2) (-z₂.1, z₂.2) = dist z₁ z₂ :=
    fun _ _ ↦ by simp [Prod.dist_eq, Real.dist_eq]
  refine memStripC2Holder_of_common_bounds hu.gamma_pos hu.gamma_lt_one hcd hB hH
    (fun z hz ↦ ?_) (fun z₁ hz₁ z₂ hz₂ ↦ ?_)
  · simpa only [horizReflect_apply, stripDerivQ_horizReflect, stripDerivP_horizReflect,
      stripDerivQQ_horizReflect, stripDerivQP_horizReflect, stripDerivPP_horizReflect, abs_neg]
      using hbdd (-z.1, z.2) ⟨mem_univ _, mem_closedUnitStrip_iff.mp hz⟩
  · obtain ⟨h1, h2, h3⟩ := hhold (-z₁.1, z₁.2) ⟨mem_univ _, mem_closedUnitStrip_iff.mp hz₁⟩
      (-z₂.1, z₂.2) ⟨mem_univ _, mem_closedUnitStrip_iff.mp hz₂⟩
    rw [hdist] at h1 h2 h3
    refine ⟨by simpa only [stripDerivQQ_horizReflect] using h1, ?_,
      by simpa only [stripDerivPP_horizReflect] using h3⟩
    rw [stripDerivQP_horizReflect, stripDerivQP_horizReflect,
      show |-stripDerivQP u (-z₁.1) z₁.2 - -stripDerivQP u (-z₂.1) z₂.2| =
        |stripDerivQP u (-z₁.1) z₁.2 - stripDerivQP u (-z₂.1) z₂.2| by rw [← abs_neg]; ring_nf]
    exact h2

/-- Compact $C^{2,\gamma'}$ horizontal translate-limit relation on $\overline{S}$: there exists a
sequence of horizontal shifts $(q_n)$ such that $u_{\lim} \in C^{2,\gamma}(\overline{S})$ and
$\tau_{q_n} u \to u_{\lim}$ in $C^{2,\gamma'}(K)$ for every compact $K \subseteq \overline{S}$ and
every $\gamma' \in (0, \gamma)$. -/
def IsStripTranslateLimit (γ : ℝ) (u uLim : ℝ → ℝ → ℝ) : Prop :=
  ∃ qSeq : ℕ → ℝ, MemStripC2Holder γ uLim ∧
    ∀ K : Set (ℝ × ℝ), IsCompact K → K ⊆ closedUnitStrip →
      ∀ γ' ∈ Set.Ioo (0 : ℝ) γ, ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N,
        (∀ z ∈ K,
          |horizShift (qSeq n) u z.1 z.2 - uLim z.1 z.2| ≤ ε ∧
          |stripDerivQ (horizShift (qSeq n) u) z.1 z.2 - stripDerivQ uLim z.1 z.2| ≤ ε ∧
          |stripDerivP (horizShift (qSeq n) u) z.1 z.2 - stripDerivP uLim z.1 z.2| ≤ ε ∧
          |stripDerivQQ (horizShift (qSeq n) u) z.1 z.2 - stripDerivQQ uLim z.1 z.2| ≤ ε ∧
          |stripDerivQP (horizShift (qSeq n) u) z.1 z.2 - stripDerivQP uLim z.1 z.2| ≤ ε ∧
          |stripDerivPP (horizShift (qSeq n) u) z.1 z.2 - stripDerivPP uLim z.1 z.2| ≤ ε) ∧
        (∀ z₁ ∈ K, ∀ z₂ ∈ K,
          |(stripDerivQQ (horizShift (qSeq n) u) z₁.1 z₁.2 - stripDerivQQ uLim z₁.1 z₁.2) -
            (stripDerivQQ (horizShift (qSeq n) u) z₂.1 z₂.2 - stripDerivQQ uLim z₂.1 z₂.2)| ≤
              ε * dist z₁ z₂ ^ γ' ∧
          |(stripDerivQP (horizShift (qSeq n) u) z₁.1 z₁.2 - stripDerivQP uLim z₁.1 z₁.2) -
            (stripDerivQP (horizShift (qSeq n) u) z₂.1 z₂.2 - stripDerivQP uLim z₂.1 z₂.2)| ≤
              ε * dist z₁ z₂ ^ γ' ∧
          |(stripDerivPP (horizShift (qSeq n) u) z₁.1 z₁.2 - stripDerivPP uLim z₁.1 z₁.2) -
            (stripDerivPP (horizShift (qSeq n) u) z₂.1 z₂.2 - stripDerivPP uLim z₂.1 z₂.2)| ≤
              ε * dist z₁ z₂ ^ γ')

/-- Definitional unfolding of `IsStripTranslateLimit`. -/
@[simp, grind =] lemma isStripTranslateLimit_iff (γ : ℝ) (u uLim : ℝ → ℝ → ℝ) :
    IsStripTranslateLimit γ u uLim ↔
      ∃ qSeq : ℕ → ℝ, MemStripC2Holder γ uLim ∧
        ∀ K : Set (ℝ × ℝ), IsCompact K → K ⊆ closedUnitStrip →
          ∀ γ' ∈ Set.Ioo (0 : ℝ) γ, ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N,
            (∀ z ∈ K,
              |horizShift (qSeq n) u z.1 z.2 - uLim z.1 z.2| ≤ ε ∧
              |stripDerivQ (horizShift (qSeq n) u) z.1 z.2 - stripDerivQ uLim z.1 z.2| ≤ ε ∧
              |stripDerivP (horizShift (qSeq n) u) z.1 z.2 - stripDerivP uLim z.1 z.2| ≤ ε ∧
              |stripDerivQQ (horizShift (qSeq n) u) z.1 z.2 - stripDerivQQ uLim z.1 z.2| ≤ ε ∧
              |stripDerivQP (horizShift (qSeq n) u) z.1 z.2 - stripDerivQP uLim z.1 z.2| ≤ ε ∧
              |stripDerivPP (horizShift (qSeq n) u) z.1 z.2 - stripDerivPP uLim z.1 z.2| ≤ ε) ∧
            (∀ z₁ ∈ K, ∀ z₂ ∈ K,
              |(stripDerivQQ (horizShift (qSeq n) u) z₁.1 z₁.2 - stripDerivQQ uLim z₁.1 z₁.2) -
                (stripDerivQQ (horizShift (qSeq n) u) z₂.1 z₂.2 -
                  stripDerivQQ uLim z₂.1 z₂.2)| ≤ ε * dist z₁ z₂ ^ γ' ∧
              |(stripDerivQP (horizShift (qSeq n) u) z₁.1 z₁.2 - stripDerivQP uLim z₁.1 z₁.2) -
                (stripDerivQP (horizShift (qSeq n) u) z₂.1 z₂.2 -
                  stripDerivQP uLim z₂.1 z₂.2)| ≤ ε * dist z₁ z₂ ^ γ' ∧
              |(stripDerivPP (horizShift (qSeq n) u) z₁.1 z₁.2 - stripDerivPP uLim z₁.1 z₁.2) -
                (stripDerivPP (horizShift (qSeq n) u) z₂.1 z₂.2 -
                  stripDerivPP uLim z₂.1 z₂.2)| ≤ ε * dist z₁ z₂ ^ γ') := Iff.rfl

/-- Strip $C^{2,\gamma}(\overline{S})$ regularity of the limit extracted from
`IsStripTranslateLimit`. -/
lemma IsStripTranslateLimit.memStripC2Holder_lim {γ : ℝ} {u uLim : ℝ → ℝ → ℝ}
    (hlim : IsStripTranslateLimit γ u uLim) : MemStripC2Holder γ uLim := hlim.elim fun _ h ↦ h.1

/-- Positive witness: every $C^{2,\gamma}(\overline{S})$ function is a translate limit of itself. -/
theorem isStripTranslateLimit_self {γ : ℝ} {u : ℝ → ℝ → ℝ} (hu : MemStripC2Holder γ u) :
    IsStripTranslateLimit γ u u := by
  refine ⟨fun _ ↦ 0, hu, fun _ _ _ γ' _ ε hε ↦ ⟨0, fun _ _ ↦ ⟨fun _ _ ↦ ?_, fun z₁ _ z₂ _ ↦ ?_⟩⟩⟩
  · simp [hε.le]
  · simp [mul_nonneg hε.le (Real.rpow_nonneg dist_nonneg γ')]

/-- Negative witness: no function $u$ has $u + 1$ as a horizontal translate limit. -/
theorem not_isStripTranslateLimit_add_one (γ : ℝ) (u : ℝ → ℝ → ℝ) :
    ¬ IsStripTranslateLimit γ u (fun q p ↦ u q p + 1) := by
  rintro ⟨qSeq, huLim, hconv⟩
  obtain ⟨B, _, _, _, hbdd, _⟩ := huLim.exists_common_bounds
  let S : Set ℝ := Set.range fun q : ℝ ↦ u q 0
  have hS_bdd : BddAbove S := ⟨B, by
    rintro _ ⟨q, rfl⟩
    linarith [(abs_le.mp (hbdd (q, 0) ⟨mem_univ q, left_mem_Icc.mpr zero_le_one⟩).1).2]⟩
  obtain ⟨_, ⟨q, rfl⟩, hq_gt⟩ := exists_lt_of_lt_csSup (⟨u 0 0, 0, rfl⟩ : S.Nonempty)
    (sub_lt_self (sSup S) (by norm_num : (0 : ℝ) < 1 / 2))
  obtain ⟨N, hN⟩ := hconv {(q, 0)} isCompact_singleton
    (singleton_subset_iff.mpr ⟨mem_univ q, left_mem_Icc.mpr zero_le_one⟩) (γ / 2)
    ⟨half_pos huLim.gamma_pos, half_lt_self huLim.gamma_pos⟩ (1 / 4) (by norm_num)
  have hclose := ((hN N le_rfl).1 (q, 0) (mem_singleton _)).1
  rw [horizShift_apply] at hclose
  have hle_sup : u (q + qSeq N) 0 ≤ sSup S := le_csSup hS_bdd ⟨q + qSeq N, rfl⟩
  linarith [(abs_le.mp hclose).1]

private lemma tendsto_stripJet_of_isStripTranslateLimit {γ : ℝ} {u uLim : ℝ → ℝ → ℝ}
    (hlim : IsStripTranslateLimit γ u uLim) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (q : ℝ) :
    ∃ qSeq : ℕ → ℝ,
      Tendsto (fun n ↦ stripJet u (q + qSeq n) p) atTop (𝓝 (stripJet uLim q p)) := by
  obtain ⟨qSeq, huLim, hconv⟩ := hlim
  refine ⟨qSeq, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := hconv {(q, p)} isCompact_singleton
    (singleton_subset_iff.mpr ⟨mem_univ q, hp⟩) (γ / 2)
    ⟨half_pos huLim.gamma_pos, half_lt_self huLim.gamma_pos⟩ (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨h0, hQ, hP, hQQ, hQP, hPP⟩ := (hN n hn).1 (q, p) (mem_singleton _)
  simp only [horizShift_apply, stripDerivQ_horizShift, stripDerivP_horizShift,
    stripDerivQQ_horizShift, stripDerivQP_horizShift, stripDerivPP_horizShift]
    at h0 hQ hP hQQ hQP hPP
  simp only [stripJet_apply, Prod.dist_eq, Real.dist_eq]
  exact max_lt (by linarith) (max_lt (by linarith) (max_lt (by linarith)
    (max_lt (by linarith) (max_lt (by linarith) (by linarith)))))

/-- Persistence of vanishing continuous $2$-jet relations across `IsStripTranslateLimit`. -/
theorem jet_eq_zero_of_isStripTranslateLimit {γ : ℝ} {u uLim : ℝ → ℝ → ℝ}
    {F : (ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) → ℝ} (hlim : IsStripTranslateLimit γ u uLim)
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (hF : ∀ q' : ℝ, F (stripJet u q' p) = 0)
    (q : ℝ) (hcont : ContinuousAt F (stripJet uLim q p)) : F (stripJet uLim q p) = 0 := by
  obtain ⟨qSeq, htend⟩ := tendsto_stripJet_of_isStripTranslateLimit hlim hp q
  have hzero : (F ∘ fun n ↦ stripJet u (q + qSeq n) p) = fun _ ↦ 0 := funext fun n ↦ hF (q + qSeq n)
  exact tendsto_nhds_unique (hcont.tendsto.comp htend) (hzero ▸ tendsto_const_nhds)

/-- Persistence of nonnegativity of continuous $2$-jet relations across `IsStripTranslateLimit`. -/
theorem jet_nonneg_of_isStripTranslateLimit {γ : ℝ} {u uLim : ℝ → ℝ → ℝ}
    {F : (ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) → ℝ} (hlim : IsStripTranslateLimit γ u uLim)
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (hF : ∀ q' : ℝ, 0 ≤ F (stripJet u q' p))
    (q : ℝ) (hcont : ContinuousAt F (stripJet uLim q p)) : 0 ≤ F (stripJet uLim q p) := by
  obtain ⟨qSeq, htend⟩ := tendsto_stripJet_of_isStripTranslateLimit hlim hp q
  exact ge_of_tendsto (hcont.tendsto.comp htend) (Eventually.of_forall fun n ↦ hF (q + qSeq n))

private lemma exists_uniform_delta_on_Icc {U : Set (ℝ × ℝ × ℝ)} {Φ : ℝ → (ℝ × ℝ × ℝ) → ℝ}
    {g : ℝ → ℝ × ℝ × ℝ} (hU : IsOpen U)
    (hΦ : ContinuousOn (Function.uncurry Φ) (Set.Icc (0 : ℝ) 1 ×ˢ U))
    (hg : ContinuousOn g (Set.Icc (0 : ℝ) 1)) (hmem : ∀ p ∈ Set.Icc (0 : ℝ) 1, g p ∈ U)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ p ∈ Set.Icc (0 : ℝ) 1, ∀ w : ℝ × ℝ × ℝ,
      dist w (g p) < δ → w ∈ U ∧ |Φ p w - Φ p (g p)| ≤ ε := by
  have hloc : ∀ p ∈ Set.Icc (0 : ℝ) 1, ∃ r > 0, ∃ s > 0,
      ∀ p' ∈ Set.Icc (0 : ℝ) 1, dist p' p < s → ∀ w : ℝ × ℝ × ℝ, dist w (g p') < r →
        w ∈ U ∧ |Φ p' w - Φ p' (g p')| ≤ ε := fun p hp ↦ by
    obtain ⟨r₁, hr₁, hball₁⟩ := Metric.isOpen_iff.mp hU (g p) (hmem p hp)
    obtain ⟨r₂, hr₂, hball₂⟩ := Metric.continuousOn_iff.mp hΦ (p, g p) ⟨hp, hmem p hp⟩
      (ε / 2) (half_pos hε)
    let r : ℝ := min r₁ r₂ / 2
    have hr : 0 < r := half_pos (lt_min hr₁ hr₂)
    have hrm : r < r₂ := by dsimp [r]; linarith [min_le_right r₁ r₂]
    obtain ⟨s₀, hs₀, hgs⟩ := Metric.continuousOn_iff.mp hg p hp r hr
    refine ⟨r, hr, min s₀ r, lt_min hs₀ hr, fun p' hp' hp'_dist w hw_dist ↦ ?_⟩
    have hgp' : dist (g p') (g p) < r := hgs p' hp' (hp'_dist.trans_le (min_le_left _ _))
    have hw_gp : dist w (g p) < min r₁ r₂ :=
      (dist_triangle w (g p') (g p)).trans_lt <| (add_lt_add hw_dist hgp').trans_eq (add_halves _)
    have hw_U : w ∈ U := hball₁ (hw_gp.trans_le (min_le_left _ _))
    have hd1 : dist (p', w) (p, g p) < r₂ := Prod.dist_eq.trans_lt <|
      max_lt ((hp'_dist.trans_le (min_le_right _ _)).trans hrm) (hw_gp.trans_le (min_le_right _ _))
    have hd2 : dist (p', g p') (p, g p) < r₂ := Prod.dist_eq.trans_lt <|
      max_lt ((hp'_dist.trans_le (min_le_right _ _)).trans hrm) (hgp'.trans hrm)
    refine ⟨hw_U, ?_⟩
    rw [← Real.dist_eq]
    calc dist (Φ p' w) (Φ p' (g p'))
        ≤ dist (Φ p' w) (Φ p (g p)) + dist (Φ p' (g p')) (Φ p (g p)) := by
          rw [dist_comm (Φ p' (g p'))]; exact dist_triangle _ _ _
      _ ≤ ε / 2 + ε / 2 :=
        add_le_add (hball₂ _ ⟨hp', hw_U⟩ hd1).le (hball₂ _ ⟨hp', hmem p' hp'⟩ hd2).le
      _ = ε := add_halves ε
  choose r hr s hs hprop using fun p : Set.Icc (0 : ℝ) 1 ↦ hloc p.1 p.2
  obtain ⟨t, ht_cov⟩ := isCompact_Icc.elim_finite_subcover
    (fun p : Set.Icc (0 : ℝ) 1 ↦ Metric.ball p.1 (s p)) (fun _ ↦ Metric.isOpen_ball)
    (fun p hp ↦ Set.mem_iUnion.mpr ⟨⟨p, hp⟩, Metric.mem_ball_self (hs ⟨p, hp⟩)⟩)
  have ht_ne : t.Nonempty := by
    by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
    have h0 := ht_cov (left_mem_Icc.mpr (zero_le_one : (0 : ℝ) ≤ 1)); simp [h] at h0
  refine ⟨t.inf' ht_ne r, (Finset.lt_inf'_iff ht_ne).mpr fun p _ ↦ hr p, fun p' hp' w hw ↦ ?_⟩
  obtain ⟨p, hp_t, hp'_ball⟩ := Set.mem_iUnion₂.mp (ht_cov hp')
  exact hprop p p' hp' (Metric.mem_ball.mp hp'_ball) w (hw.trans_le (Finset.inf'_le r hp_t))

/-- Preservation of spatially constant vertical integrals $\int_0^1 \Phi(p, u, u_q, u_p) \, dp$
across `IsStripTranslateLimit` for $C^1(\overline{S})$ functions. -/
theorem intervalIntegral_eq_of_isStripTranslateLimit {γ : ℝ} {u uLim : ℝ → ℝ → ℝ}
    {U : Set (ℝ × ℝ × ℝ)} {Φ : ℝ → (ℝ × ℝ × ℝ) → ℝ} {c : ℝ} {q : ℝ}
    (hu : ContDiffOn ℝ 1 (Function.uncurry u) closedUnitStrip)
    (hlim : IsStripTranslateLimit γ u uLim) (hU : IsOpen U)
    (hΦ : ContinuousOn (Function.uncurry Φ) (Set.Icc (0 : ℝ) 1 ×ˢ U))
    (hmem : ∀ p ∈ Set.Icc (0 : ℝ) 1,
      (uLim q p, stripDerivQ uLim q p, stripDerivP uLim q p) ∈ U)
    (hconst : ∀ q' : ℝ,
      (∫ p in (0 : ℝ)..1, Φ p (u q' p, stripDerivQ u q' p, stripDerivP u q' p)) = c) :
    (∫ p in (0 : ℝ)..1, Φ p (uLim q p, stripDerivQ uLim q p, stripDerivP uLim q p)) = c := by
  obtain ⟨qSeq, huLim, hconv⟩ := hlim
  let gLim : ℝ → ℝ × ℝ × ℝ := fun p ↦ (uLim q p, stripDerivQ uLim q p, stripDerivP uLim q p)
  have hg_slice : ∀ {v : ℝ → ℝ → ℝ}, ContDiffOn ℝ 1 (Function.uncurry v) closedUnitStrip →
      ∀ q' : ℝ, ContinuousOn (fun p ↦ (v q' p, stripDerivQ v q' p, stripDerivP v q' p))
        (Set.Icc (0 : ℝ) 1) := fun hv q' ↦ by
    have hemb : ContinuousOn (fun p : ℝ ↦ (q', p)) (Set.Icc (0 : ℝ) 1) :=
      continuousOn_const.prodMk continuousOn_id
    have hm : MapsTo (fun p : ℝ ↦ (q', p)) (Set.Icc (0 : ℝ) 1) closedUnitStrip :=
      fun _ hp ↦ ⟨mem_univ q', hp⟩
    exact (hv.continuousOn.comp hemb hm).prodMk
      (((continuousOn_stripDerivQ_of_contDiffOn_one hv).comp hemb hm).prodMk
        ((continuousOn_stripDerivP_of_contDiffOn_one hv).comp hemb hm))
  have hgLim_cont := hg_slice (huLim.contDiffOn.of_le one_le_two) q
  have hΦLim_int : IntervalIntegrable (fun p ↦ Φ p (gLim p)) volume 0 1 :=
    (hΦ.comp (continuousOn_id.prodMk hgLim_cont)
      fun p hp ↦ ⟨hp, hmem p hp⟩).intervalIntegrable_of_Icc zero_le_one
  refine eq_of_forall_dist_le fun ε hε ↦ ?_
  obtain ⟨δ, hδ, hclose⟩ := exists_uniform_delta_on_Icc hU hΦ hgLim_cont hmem hε
  obtain ⟨N, hN⟩ := hconv ({q} ×ˢ Set.Icc (0 : ℝ) 1) (isCompact_singleton.prod isCompact_Icc)
    (fun z hz ↦ ⟨mem_univ z.1, hz.2⟩) (γ / 2)
    ⟨half_pos huLim.gamma_pos, half_lt_self huLim.gamma_pos⟩ (δ / 2) (half_pos hδ)
  let qN : ℝ := q + qSeq N
  let gN : ℝ → ℝ × ℝ × ℝ := fun p ↦ (u qN p, stripDerivQ u qN p, stripDerivP u qN p)
  have hgN_close : ∀ p ∈ Set.Icc (0 : ℝ) 1, gN p ∈ U ∧ |Φ p (gN p) - Φ p (gLim p)| ≤ ε :=
    fun p hp ↦ by
      obtain ⟨h0, hQ, hP, _, _, _⟩ := (hN N le_rfl).1 (q, p) ⟨mem_singleton q, hp⟩
      simp only [horizShift_apply, stripDerivQ_horizShift, stripDerivP_horizShift] at h0 hQ hP
      exact hclose p hp (gN p) (by
        simp only [gN, Prod.dist_eq, Real.dist_eq]
        exact max_lt (by linarith) (max_lt (by linarith) (by linarith)))
  have hΦN_int : IntervalIntegrable (fun p ↦ Φ p (gN p)) volume 0 1 :=
    (hΦ.comp (continuousOn_id.prodMk (hg_slice hu qN))
      fun p hp ↦ ⟨hp, (hgN_close p hp).1⟩).intervalIntegrable_of_Icc zero_le_one
  rw [Real.dist_eq, ← hconst qN, ← intervalIntegral.integral_sub hΦLim_int hΦN_int]
  calc |∫ p in (0 : ℝ)..1, (Φ p (gLim p) - Φ p (gN p))|
      ≤ ∫ p in (0 : ℝ)..1, |Φ p (gLim p) - Φ p (gN p)| :=
        intervalIntegral.abs_integral_le_integral_abs zero_le_one
    _ ≤ ∫ _ in (0 : ℝ)..1, ε :=
        intervalIntegral.integral_mono_on zero_le_one (hΦLim_int.sub hΦN_int).abs
          intervalIntegrable_const fun p hp ↦ by rw [abs_sub_comm]; exact (hgN_close p hp).2
    _ = ε := by simp

/-- Fundamental Theorem of Calculus on $[a, b]$ from a continuous within-$[a, b]$ derivative. -/
theorem integral_eq_sub_of_hasDerivWithinAt_Icc {a b : ℝ} (hab : a ≤ b) {f f' : ℝ → ℝ}
    (hd : ∀ p ∈ Set.Icc a b, HasDerivWithinAt f (f' p) (Set.Icc a b) p)
    (hf' : ContinuousOn f' (Set.Icc a b)) : ∫ p in a..b, f' p = f b - f a :=
  integral_eq_sub_of_hasDerivAt_of_le hab (fun p hp ↦ (hd p hp).continuousWithinAt)
    (fun p hp ↦ (hd p ⟨hp.1.le, hp.2.le⟩).hasDerivAt (Icc_mem_nhds hp.1 hp.2))
    (hf'.intervalIntegrable_of_Icc hab)

end SymmetriesAndTranslateLimits

end WaterWave
