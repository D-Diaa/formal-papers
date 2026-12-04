/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Support
public import PaperLib.Statistics.Nonparametric.SShapedFunction
public import TauCeti.Probability.Process.EmpiricalMeasure

/-!
# $L^2$-Projection Framework for S-Shaped Functions

This module develops the population and empirical $L^2$-projection framework for S-shaped
functions on $[0, 1]$ with respect to Borel probability measures on $[0, 1] \times \mathbb{R}$
possessing finite second moment. All results are proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `ProbabilityTheory.convexSupport`, `ProbabilityTheory.isIsolatedInSupport`: convex hull of the
  topological support of a Borel measure on $\mathbb{R}$ and isolated support points.
* `ProbabilityTheory.sShapedLpCone`: the cone in $L^2(\nu)$ of classes admitting an S-shaped
  representative at inflection point $m$.
* `ProbabilityTheory.FinSecondMomentJoint`: joint probability measures on $\mathbb{R} \times
  \mathbb{R}$ supported on $[0, 1] \times \mathbb{R}$ with $\int y^2 \, dP < \infty$.
* `ProbabilityTheory.xMarginal`, `ProbabilityTheory.sShapedRisk`,
  `ProbabilityTheory.minSShapedRiskAt`, `ProbabilityTheory.minSShapedRisk`: the $X$-marginal
  distribution $P_X$, quadratic $L^2$-risk functional, and fixed-inflection and global infimal
  S-shaped risks.
* `ProbabilityTheory.approxSShapedProjAt`, `ProbabilityTheory.sShapedProjAt`,
  `ProbabilityTheory.approxOptimalInflections`, `ProbabilityTheory.optimalInflections`,
  `ProbabilityTheory.approxSShapedProj`, `ProbabilityTheory.sShapedProj`: $\delta$-approximate and
  exact fixed-inflection projection sets, optimal inflection sets, and global S-shaped projection
  sets.

## Main results

* **Convexity of support and $L^2$-cone**: `ProbabilityTheory.subset_convexSupport`,
  `ProbabilityTheory.convex_convexSupport`, `ProbabilityTheory.convex_sShapedLpCone`.
* **Joint risk and integrability**: `ProbabilityTheory.xMarginal_toMeasure`,
  `ProbabilityTheory.xMarginal_Icc_compl_eq_zero`,
  `ProbabilityTheory.FinSecondMomentJoint.integrable_sq_sub`,
  `ProbabilityTheory.sShapedRisk_nonneg`, `ProbabilityTheory.sShapedRisk_congr_ae`,
  `ProbabilityTheory.minSShapedRiskAt_nonneg`, `ProbabilityTheory.minSShapedRiskAt_le`,
  `ProbabilityTheory.minSShapedRisk_nonneg`, `ProbabilityTheory.minSShapedRisk_le`,
  `ProbabilityTheory.minSShapedRisk_le_minSShapedRiskAt`.
* **Projection-set inclusions and nonemptiness**: `ProbabilityTheory.approxSShapedProjAt_mono`,
  `ProbabilityTheory.nonempty_approxSShapedProjAt`,
  `ProbabilityTheory.approxSShapedProjAt_zero_subset_sShapedProjAt`,
  `ProbabilityTheory.approxSShapedProj_subset_iUnion`.
* **Empirical bridge and orthogonality**:
  `ProbabilityTheory.sShapedRisk_empiricalMeasureOfFintype`,
  `ProbabilityTheory.finSecondMomentJoint_empiricalMeasureOfFintype`,
  `ProbabilityTheory.sShapedRisk_eq_add_sq_of_orth`.
* **Support and joint-class witnesses**: `ProbabilityTheory.finSecondMomentJoint_dirac_witness`,
  `ProbabilityTheory.not_finSecondMomentJoint_outside_unit_witness`.

## References

* P. Groeneboom and G. Jongbloed, *Nonparametric Estimation under Shape Constraints*,
  Cambridge University Press, 2014, doi:10.1017/cbo9781139020893.
* S. P. Boyd and L. Vandenberghe, *Convex Optimization*,
  Cambridge University Press, 2004, doi:10.1017/cbo9780511804441, ISBN 978-0-521-83378-3.

## Tags

S-shaped function, shape-constrained regression, L2 projection, convex cone, nonparametric
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace ProbabilityTheory

/-! ### Measure support, convex support, and $L^2$-cone -/

/-- The convex hull of the topological support of a Borel measure $\nu$ on $\mathbb{R}$. -/
@[expose] def convexSupport (ν : Measure ℝ) : Set ℝ := convexHull ℝ (Measure.support ν)

/-- Definitional expansion of `ProbabilityTheory.convexSupport`. -/
theorem convexSupport_def (ν : Measure ℝ) :
    convexSupport ν = convexHull ℝ (Measure.support ν) := rfl

/-- The support of a measure $\nu$ is contained in its convex support. -/
theorem subset_convexSupport (ν : Measure ℝ) : Measure.support ν ⊆ convexSupport ν :=
  subset_convexHull ℝ (Measure.support ν)

/-- The convex support of a measure $\nu$ is convex. -/
theorem convex_convexSupport (ν : Measure ℝ) : Convex ℝ (convexSupport ν) :=
  convex_convexHull ℝ (Measure.support ν)

/-- A point $x \in \mathbb{R}$ is isolated in $\mathrm{supp}(\nu)$ if $x \in \mathrm{supp}(\nu)$
and some open set $U$ satisfies $U \cap \mathrm{supp}(\nu) = \{x\}$. -/
@[expose] def isIsolatedInSupport (ν : Measure ℝ) (x : ℝ) : Prop :=
  x ∈ Measure.support ν ∧ ∃ U : Set ℝ, IsOpen U ∧ U ∩ Measure.support ν = {x}

/-- Definitional equality for `ProbabilityTheory.isIsolatedInSupport`. -/
theorem isIsolatedInSupport_def (ν : Measure ℝ) (x : ℝ) :
    isIsolatedInSupport ν x =
      (x ∈ Measure.support ν ∧ ∃ U : Set ℝ, IsOpen U ∧ U ∩ Measure.support ν = {x}) := rfl

/-- Equivalence characterization of `ProbabilityTheory.isIsolatedInSupport`. -/
theorem isIsolatedInSupport_iff (ν : Measure ℝ) (x : ℝ) :
    isIsolatedInSupport ν x ↔
      x ∈ Measure.support ν ∧ ∃ U : Set ℝ, IsOpen U ∧ U ∩ Measure.support ν = {x} := Iff.rfl

/-- The $L^2(\nu)$-cone of equivalence classes admitting an S-shaped representative at $m$. -/
@[expose] def sShapedLpCone (ν : Measure ℝ) (m : ℝ) : Set (Lp ℝ 2 ν) :=
  {g : Lp ℝ 2 ν | ∃ f ∈ sShapedClassAt m, (g : ℝ → ℝ) =ᵐ[ν] f}

/-- Definitional expansion of `ProbabilityTheory.sShapedLpCone`. -/
theorem sShapedLpCone_def (ν : Measure ℝ) (m : ℝ) :
    sShapedLpCone ν m = {g : Lp ℝ 2 ν | ∃ f ∈ sShapedClassAt m, (g : ℝ → ℝ) =ᵐ[ν] f} := rfl

/-- Membership characterization for `ProbabilityTheory.sShapedLpCone`. -/
@[simp, grind =]
theorem mem_sShapedLpCone_iff (ν : Measure ℝ) (m : ℝ) (g : Lp ℝ 2 ν) :
    g ∈ sShapedLpCone ν m ↔ ∃ f ∈ sShapedClassAt m, (g : ℝ → ℝ) =ᵐ[ν] f := Iff.rfl

/-- For every Borel measure $\nu$ on $\mathbb{R}$ and $m \in \mathbb{R}$,
`ProbabilityTheory.sShapedLpCone` is convex. -/
theorem convex_sShapedLpCone (ν : Measure ℝ) (m : ℝ) : Convex ℝ (sShapedLpCone ν m) := by
  intro g₁ hg₁ g₂ hg₂ a b ha hb hab
  obtain ⟨f₁, hf₁, hgf₁⟩ := hg₁
  obtain ⟨f₂, hf₂, hgf₂⟩ := hg₂
  refine ⟨a • f₁ + b • f₂, convex_sShapedClassAt m hf₁ hf₂ ha hb hab, ?_⟩
  filter_upwards [Lp.coeFn_add (a • g₁) (b • g₂), Lp.coeFn_smul a g₁, Lp.coeFn_smul b g₂,
    hgf₁, hgf₂] with x hx h1 h2 heq1 heq2
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx h1 h2 ⊢
  rw [hx, h1, h2, heq1, heq2]

/-! ### Joint probability class and $L^2$-risk functional -/

/-- A joint probability measure $P$ on $\mathbb{R} \times \mathbb{R}$ belongs to the
finite-second-moment class if $P(([0, 1] \times \mathbb{R})^c) = 0$ and
$\int y^2 \, dP < \infty$. -/
@[expose] def FinSecondMomentJoint (P : ProbabilityMeasure (ℝ × ℝ)) : Prop :=
  (P : Measure (ℝ × ℝ)) (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ)ᶜ = 0 ∧
    Integrable (fun p : ℝ × ℝ ↦ p.2 ^ 2) (P : Measure (ℝ × ℝ))

/-- Definitional equality for `ProbabilityTheory.FinSecondMomentJoint`. -/
theorem finSecondMomentJoint_def (P : ProbabilityMeasure (ℝ × ℝ)) :
    FinSecondMomentJoint P =
      ((P : Measure (ℝ × ℝ)) (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ)ᶜ = 0 ∧
        Integrable (fun p : ℝ × ℝ ↦ p.2 ^ 2) (P : Measure (ℝ × ℝ))) := rfl

/-- Equivalence characterization of `ProbabilityTheory.FinSecondMomentJoint`. -/
theorem finSecondMomentJoint_iff (P : ProbabilityMeasure (ℝ × ℝ)) :
    FinSecondMomentJoint P ↔
      (P : Measure (ℝ × ℝ)) (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ)ᶜ = 0 ∧
        Integrable (fun p : ℝ × ℝ ↦ p.2 ^ 2) (P : Measure (ℝ × ℝ)) := Iff.rfl

/-- The $X$-marginal of a joint probability measure $P$ on $\mathbb{R} \times \mathbb{R}$. -/
@[expose] noncomputable def xMarginal (P : ProbabilityMeasure (ℝ × ℝ)) : ProbabilityMeasure ℝ :=
  P.map Prod.fst

/-- Definitional expansion of `ProbabilityTheory.xMarginal`. -/
theorem xMarginal_def (P : ProbabilityMeasure (ℝ × ℝ)) : xMarginal P = P.map Prod.fst := rfl

/-- The underlying measure of `ProbabilityTheory.xMarginal` is the pushforward along `Prod.fst`. -/
theorem xMarginal_toMeasure (P : ProbabilityMeasure (ℝ × ℝ)) :
    (xMarginal P : Measure ℝ) = (P : Measure (ℝ × ℝ)).map Prod.fst :=
  P.toMeasure_map

/-- Under `ProbabilityTheory.FinSecondMomentJoint`, the $X$-marginal has zero mass off $[0, 1]$. -/
theorem xMarginal_Icc_compl_eq_zero {P : ProbabilityMeasure (ℝ × ℝ)}
    (hP : FinSecondMomentJoint P) : (xMarginal P : Measure ℝ) (Set.Icc (0 : ℝ) 1)ᶜ = 0 := by
  rw [xMarginal_toMeasure, Measure.map_apply measurable_fst measurableSet_Icc.compl]
  have hpre : (Prod.fst : ℝ × ℝ → ℝ) ⁻¹' (Set.Icc (0 : ℝ) 1)ᶜ =
      (Set.Icc (0 : ℝ) 1 ×ˢ (Set.univ : Set ℝ))ᶜ := by ext ⟨x, y⟩; simp
  rw [hpre, hP.1]

/-- Under `ProbabilityTheory.FinSecondMomentJoint`, $(y - f(x))^2$ is integrable for every
S-shaped function $f$ at inflection point $m$. -/
theorem FinSecondMomentJoint.integrable_sq_sub {P : ProbabilityMeasure (ℝ × ℝ)}
    (hP : FinSecondMomentJoint P) {m : ℝ} {f : ℝ → ℝ} (hf : f ∈ sShapedClassAt m) :
    Integrable (fun p : ℝ × ℝ ↦ (p.2 - f p.1) ^ 2) (P : Measure (ℝ × ℝ)) := by
  have hf' : IsSShapedOn 0 1 m f := (isSShapedAt_def m f).mp ((mem_sShapedClassAt_iff m f).mp hf)
  have hmeas_x : AEStronglyMeasurable f ((P : Measure (ℝ × ℝ)).map Prod.fst) := by
    rw [← xMarginal_toMeasure]
    exact hf'.aestronglyMeasurable_of_measure_compl_zero (xMarginal_Icc_compl_eq_zero hP)
  have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ (p.2 - f p.1) ^ 2) (P : Measure (ℝ × ℝ)) :=
    (measurable_snd.aestronglyMeasurable.sub
      (hmeas_x.comp_aemeasurable measurable_fst.aemeasurable)).pow 2
  set M : ℝ := max |f 0| |f 1|
  refine ((hP.2.const_mul 2).add (integrable_const (2 * M ^ 2))).mono' hmeas ?_
  have hae : ∀ᵐ p ∂(P : Measure (ℝ × ℝ)), p ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.univ := by
    rw [ae_iff]; exact hP.1
  filter_upwards [hae] with p hp
  have hfx : |f p.1| ≤ M := hf'.abs_le_max hp.1
  have hsq : f p.1 ^ 2 ≤ M ^ 2 := by nlinarith [sq_abs (f p.1), abs_nonneg (f p.1)]
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  change (p.2 - f p.1) ^ 2 ≤ 2 * p.2 ^ 2 + 2 * M ^ 2
  nlinarith [sq_nonneg (p.2 + f p.1)]

/-- The $L^2$-risk functional $L(f, P) = \int (y - f(x))^2 \, dP(x, y)$. -/
@[expose] noncomputable def sShapedRisk (f : ℝ → ℝ) (P : ProbabilityMeasure (ℝ × ℝ)) : ℝ :=
  ∫ p : ℝ × ℝ, (p.2 - f p.1) ^ 2 ∂(P : Measure (ℝ × ℝ))

/-- Definitional expansion of `ProbabilityTheory.sShapedRisk`. -/
theorem sShapedRisk_def (f : ℝ → ℝ) (P : ProbabilityMeasure (ℝ × ℝ)) :
    sShapedRisk f P = ∫ p : ℝ × ℝ, (p.2 - f p.1) ^ 2 ∂(P : Measure (ℝ × ℝ)) := rfl

/-- The $L^2$-risk functional is nonnegative. -/
theorem sShapedRisk_nonneg (f : ℝ → ℝ) (P : ProbabilityMeasure (ℝ × ℝ)) : 0 ≤ sShapedRisk f P :=
  integral_nonneg fun _ ↦ sq_nonneg _

/-- Functions agreeing $P_X$-almost everywhere have equal $L^2$-risk. -/
theorem sShapedRisk_congr_ae {f g : ℝ → ℝ} {P : ProbabilityMeasure (ℝ × ℝ)}
    (hfg : f =ᵐ[(xMarginal P : Measure ℝ)] g) : sShapedRisk f P = sShapedRisk g P := by
  rw [xMarginal_toMeasure] at hfg
  refine integral_congr_ae ?_
  filter_upwards [ae_of_ae_map measurable_fst.aemeasurable hfg] with p hp using by rw [hp]

/-- The infimal $L^2$-risk over S-shaped functions with fixed inflection point $m$. -/
@[expose] noncomputable def minSShapedRiskAt (m : ℝ) (P : ProbabilityMeasure (ℝ × ℝ)) : ℝ :=
  sInf ((fun f ↦ sShapedRisk f P) '' sShapedClassAt m)

/-- Definitional expansion of `ProbabilityTheory.minSShapedRiskAt`. -/
theorem minSShapedRiskAt_def (m : ℝ) (P : ProbabilityMeasure (ℝ × ℝ)) :
    minSShapedRiskAt m P = sInf ((fun f ↦ sShapedRisk f P) '' sShapedClassAt m) := rfl

/-- The infimal $L^2$-risk at fixed inflection point $m$ is nonnegative. -/
theorem minSShapedRiskAt_nonneg (m : ℝ) (P : ProbabilityMeasure (ℝ × ℝ)) :
    0 ≤ minSShapedRiskAt m P :=
  Real.sInf_nonneg fun _ ⟨f, _, hf⟩ ↦ hf ▸ sShapedRisk_nonneg f P

/-- The infimal $L^2$-risk at $m$ is at most the risk of any S-shaped function at $m$. -/
theorem minSShapedRiskAt_le {m : ℝ} {f : ℝ → ℝ} {P : ProbabilityMeasure (ℝ × ℝ)}
    (hf : f ∈ sShapedClassAt m) : minSShapedRiskAt m P ≤ sShapedRisk f P :=
  csInf_le ⟨0, fun _ ⟨g, _, hg⟩ ↦ hg ▸ sShapedRisk_nonneg g P⟩ ⟨f, hf, rfl⟩

/-- The infimal $L^2$-risk over all S-shaped functions on $[0, 1]$. -/
@[expose] noncomputable def minSShapedRisk (P : ProbabilityMeasure (ℝ × ℝ)) : ℝ :=
  sInf ((fun f ↦ sShapedRisk f P) '' sShapedClass)

/-- Definitional expansion of `ProbabilityTheory.minSShapedRisk`. -/
theorem minSShapedRisk_def (P : ProbabilityMeasure (ℝ × ℝ)) :
    minSShapedRisk P = sInf ((fun f ↦ sShapedRisk f P) '' sShapedClass) := rfl

/-- The global infimal S-shaped $L^2$-risk is nonnegative. -/
theorem minSShapedRisk_nonneg (P : ProbabilityMeasure (ℝ × ℝ)) : 0 ≤ minSShapedRisk P :=
  Real.sInf_nonneg fun _ ⟨f, _, hf⟩ ↦ hf ▸ sShapedRisk_nonneg f P

/-- The global infimal S-shaped $L^2$-risk is at most the risk of any S-shaped function. -/
theorem minSShapedRisk_le {f : ℝ → ℝ} {P : ProbabilityMeasure (ℝ × ℝ)}
    (hf : f ∈ sShapedClass) : minSShapedRisk P ≤ sShapedRisk f P :=
  csInf_le ⟨0, fun _ ⟨g, _, hg⟩ ↦ hg ▸ sShapedRisk_nonneg g P⟩ ⟨f, hf, rfl⟩

private theorem nonempty_sShapedClassAt {m : ℝ} (hm : m ∈ Set.Icc (0 : ℝ) 1) :
    (sShapedClassAt m).Nonempty :=
  ⟨fun _ ↦ 0, (mem_sShapedClassAt_iff m _).mpr ((isSShapedAt_def m _).mpr (isSShapedOn_const hm 0))⟩

/-- For $m \in [0, 1]$, the global infimal S-shaped risk is at most the infimal risk at $m$. -/
theorem minSShapedRisk_le_minSShapedRiskAt {m : ℝ} {P : ProbabilityMeasure (ℝ × ℝ)}
    (hm : m ∈ Set.Icc (0 : ℝ) 1) : minSShapedRisk P ≤ minSShapedRiskAt m P :=
  csInf_le_csInf ⟨0, fun _ ⟨g, _, hg⟩ ↦ hg ▸ sShapedRisk_nonneg g P⟩
    ((nonempty_sShapedClassAt hm).image _)
    (Set.image_mono fun f hf ↦
      (mem_sShapedClass_iff f).mpr ((isSShaped_def f).mpr ⟨m, (mem_sShapedClassAt_iff m f).mp hf⟩))

/-! ### Projection sets and optimal inflection sets -/

/-- The $\delta$-approximate $L^2$-projection set at fixed inflection point $m$. -/
@[expose] def approxSShapedProjAt (m δ : ℝ) (P : ProbabilityMeasure (ℝ × ℝ)) : Set (ℝ → ℝ) :=
  {f ∈ sShapedClassAt m | sShapedRisk f P ≤ minSShapedRiskAt m P + δ}

/-- Definitional expansion of `ProbabilityTheory.approxSShapedProjAt`. -/
theorem approxSShapedProjAt_def (m δ : ℝ) (P : ProbabilityMeasure (ℝ × ℝ)) :
    approxSShapedProjAt m δ P =
      {f ∈ sShapedClassAt m | sShapedRisk f P ≤ minSShapedRiskAt m P + δ} := rfl

/-- Membership characterization for `ProbabilityTheory.approxSShapedProjAt`. -/
@[simp, grind =]
theorem mem_approxSShapedProjAt_iff (m δ : ℝ) (P : ProbabilityMeasure (ℝ × ℝ)) (f : ℝ → ℝ) :
    f ∈ approxSShapedProjAt m δ P ↔
      f ∈ sShapedClassAt m ∧ sShapedRisk f P ≤ minSShapedRiskAt m P + δ := Iff.rfl

/-- Monotonicity of `ProbabilityTheory.approxSShapedProjAt` in the tolerance $\delta$. -/
theorem approxSShapedProjAt_mono {m δ₁ δ₂ : ℝ} {P : ProbabilityMeasure (ℝ × ℝ)} (hδ : δ₁ ≤ δ₂) :
    approxSShapedProjAt m δ₁ P ⊆ approxSShapedProjAt m δ₂ P :=
  fun _ ⟨hf, hle⟩ ↦ ⟨hf, hle.trans (by linarith)⟩

/-- For $m \in [0, 1]$ and $\delta > 0$, `ProbabilityTheory.approxSShapedProjAt` is nonempty. -/
theorem nonempty_approxSShapedProjAt {m δ : ℝ} {P : ProbabilityMeasure (ℝ × ℝ)}
    (hm : m ∈ Set.Icc (0 : ℝ) 1) (hδ : 0 < δ) : (approxSShapedProjAt m δ P).Nonempty := by
  obtain ⟨_, ⟨f, hf, rfl⟩, hlt⟩ :=
    exists_lt_of_csInf_lt ((nonempty_sShapedClassAt hm).image _) (lt_add_of_pos_right _ hδ)
  exact ⟨f, hf, hlt.le⟩

/-- The exact $L^2$-projection set at $m$, allowing limits in the $L^2(P_X)$-closure of
`ProbabilityTheory.sShapedLpCone`. -/
@[expose] def sShapedProjAt (m : ℝ) (P : ProbabilityMeasure (ℝ × ℝ)) : Set (ℝ → ℝ) :=
  {f : ℝ → ℝ |
    (∃ g ∈ closure (sShapedLpCone (xMarginal P : Measure ℝ) m),
      (g : ℝ → ℝ) =ᵐ[(xMarginal P : Measure ℝ)] f) ∧
    sShapedRisk f P = minSShapedRiskAt m P}

/-- Definitional expansion of `ProbabilityTheory.sShapedProjAt`. -/
theorem sShapedProjAt_def (m : ℝ) (P : ProbabilityMeasure (ℝ × ℝ)) :
    sShapedProjAt m P =
      {f : ℝ → ℝ |
        (∃ g ∈ closure (sShapedLpCone (xMarginal P : Measure ℝ) m),
          (g : ℝ → ℝ) =ᵐ[(xMarginal P : Measure ℝ)] f) ∧
        sShapedRisk f P = minSShapedRiskAt m P} := rfl

/-- Membership characterization for `ProbabilityTheory.sShapedProjAt`. -/
@[simp, grind =]
theorem mem_sShapedProjAt_iff (m : ℝ) (P : ProbabilityMeasure (ℝ × ℝ)) (f : ℝ → ℝ) :
    f ∈ sShapedProjAt m P ↔
      (∃ g ∈ closure (sShapedLpCone (xMarginal P : Measure ℝ) m),
        (g : ℝ → ℝ) =ᵐ[(xMarginal P : Measure ℝ)] f) ∧
      sShapedRisk f P = minSShapedRiskAt m P := Iff.rfl

/-- Under `ProbabilityTheory.FinSecondMomentJoint`, any exact minimizer in `sShapedClassAt m`
belongs to `ProbabilityTheory.sShapedProjAt`. -/
theorem approxSShapedProjAt_zero_subset_sShapedProjAt {m : ℝ} {P : ProbabilityMeasure (ℝ × ℝ)}
    (hP : FinSecondMomentJoint P) : approxSShapedProjAt m 0 P ⊆ sShapedProjAt m P := by
  intro f ⟨hf, hle⟩
  have hf' : IsSShapedOn 0 1 m f := (isSShapedAt_def m f).mp ((mem_sShapedClassAt_iff m f).mp hf)
  have hmemLp : MemLp f 2 (xMarginal P : Measure ℝ) :=
    hf'.memLp_of_measure_compl_zero (xMarginal_Icc_compl_eq_zero hP) 2
  refine ⟨⟨hmemLp.toLp f, subset_closure ⟨f, hf, hmemLp.coeFn_toLp⟩, hmemLp.coeFn_toLp⟩, ?_⟩
  exact le_antisymm (by simpa only [add_zero] using hle) (minSShapedRiskAt_le hf)

/-- The set of $\delta$-approximately optimal inflection points in $[0, 1]$. -/
@[expose] def approxOptimalInflections (δ : ℝ) (P : ProbabilityMeasure (ℝ × ℝ)) : Set ℝ :=
  {m ∈ Set.Icc (0 : ℝ) 1 | minSShapedRiskAt m P ≤ minSShapedRisk P + δ}

/-- Definitional expansion of `ProbabilityTheory.approxOptimalInflections`. -/
theorem approxOptimalInflections_def (δ : ℝ) (P : ProbabilityMeasure (ℝ × ℝ)) :
    approxOptimalInflections δ P =
      {m ∈ Set.Icc (0 : ℝ) 1 | minSShapedRiskAt m P ≤ minSShapedRisk P + δ} := rfl

/-- Membership characterization for `ProbabilityTheory.approxOptimalInflections`. -/
@[simp, grind =]
theorem mem_approxOptimalInflections_iff (δ : ℝ) (P : ProbabilityMeasure (ℝ × ℝ)) (m : ℝ) :
    m ∈ approxOptimalInflections δ P ↔
      m ∈ Set.Icc (0 : ℝ) 1 ∧ minSShapedRiskAt m P ≤ minSShapedRisk P + δ := Iff.rfl

/-- The set of exact optimal inflection points in $[0, 1]$. -/
@[expose] def optimalInflections (P : ProbabilityMeasure (ℝ × ℝ)) : Set ℝ :=
  approxOptimalInflections 0 P

/-- Definitional expansion of `ProbabilityTheory.optimalInflections`. -/
theorem optimalInflections_def (P : ProbabilityMeasure (ℝ × ℝ)) :
    optimalInflections P = approxOptimalInflections 0 P := rfl

/-- Membership characterization for `ProbabilityTheory.optimalInflections`. -/
@[simp, grind =]
theorem mem_optimalInflections_iff (P : ProbabilityMeasure (ℝ × ℝ)) (m : ℝ) :
    m ∈ optimalInflections P ↔
      m ∈ Set.Icc (0 : ℝ) 1 ∧ minSShapedRiskAt m P = minSShapedRisk P := by
  rw [optimalInflections_def, mem_approxOptimalInflections_iff, add_zero]
  exact ⟨fun ⟨hm, hle⟩ ↦ ⟨hm, le_antisymm hle (minSShapedRisk_le_minSShapedRiskAt hm)⟩,
    fun ⟨hm, heq⟩ ↦ ⟨hm, heq.le⟩⟩

/-- The global $\delta$-approximate S-shaped $L^2$-projection set. -/
@[expose] def approxSShapedProj (δ : ℝ) (P : ProbabilityMeasure (ℝ × ℝ)) : Set (ℝ → ℝ) :=
  {f ∈ sShapedClass | sShapedRisk f P ≤ minSShapedRisk P + δ}

/-- Definitional expansion of `ProbabilityTheory.approxSShapedProj`. -/
theorem approxSShapedProj_def (δ : ℝ) (P : ProbabilityMeasure (ℝ × ℝ)) :
    approxSShapedProj δ P = {f ∈ sShapedClass | sShapedRisk f P ≤ minSShapedRisk P + δ} := rfl

/-- Membership characterization for `ProbabilityTheory.approxSShapedProj`. -/
@[simp, grind =]
theorem mem_approxSShapedProj_iff (δ : ℝ) (P : ProbabilityMeasure (ℝ × ℝ)) (f : ℝ → ℝ) :
    f ∈ approxSShapedProj δ P ↔
      f ∈ sShapedClass ∧ sShapedRisk f P ≤ minSShapedRisk P + δ := Iff.rfl

/-- Every $\delta$-approximate global S-shaped projection lies in the $\delta$-approximate
fixed-inflection projection set at some $\delta$-approximately optimal inflection point. -/
theorem approxSShapedProj_subset_iUnion (δ : ℝ) (P : ProbabilityMeasure (ℝ × ℝ)) :
    approxSShapedProj δ P ⊆ ⋃ m ∈ approxOptimalInflections δ P, approxSShapedProjAt m δ P := by
  intro f ⟨hf, hrisk⟩
  obtain ⟨m, hm⟩ := (isSShaped_def f).mp ((mem_sShapedClass_iff f).mp hf)
  have hm' : IsSShapedOn 0 1 m f := (isSShapedAt_def m f).mp hm
  have hm_cls : f ∈ sShapedClassAt m := (mem_sShapedClassAt_iff m f).mpr hm
  refine Set.mem_iUnion₂.mpr ⟨m, ⟨hm'.mem_Icc, (minSShapedRiskAt_le hm_cls).trans hrisk⟩, ?_⟩
  have hle : minSShapedRisk P ≤ minSShapedRiskAt m P :=
    minSShapedRisk_le_minSShapedRiskAt hm'.mem_Icc
  exact ⟨hm_cls, hrisk.trans (by linarith)⟩

/-- The global exact S-shaped $L^2$-projection set. -/
@[expose] def sShapedProj (P : ProbabilityMeasure (ℝ × ℝ)) : Set (ℝ → ℝ) :=
  ⋃ m ∈ optimalInflections P, sShapedProjAt m P

/-- Definitional expansion of `ProbabilityTheory.sShapedProj`. -/
theorem sShapedProj_def (P : ProbabilityMeasure (ℝ × ℝ)) :
    sShapedProj P = ⋃ m ∈ optimalInflections P, sShapedProjAt m P := rfl

/-- Membership characterization for `ProbabilityTheory.sShapedProj`. -/
@[simp, grind =]
theorem mem_sShapedProj_iff (P : ProbabilityMeasure (ℝ × ℝ)) (f : ℝ → ℝ) :
    f ∈ sShapedProj P ↔ ∃ m ∈ optimalInflections P, f ∈ sShapedProjAt m P := by
  simp only [sShapedProj_def, Set.mem_iUnion, exists_prop]

/-! ### Empirical-measure bridge and orthogonality decomposition -/

/-- The $L^2$-risk with respect to the empirical measure of $n$ points $(x_i, y_i)$ equals the
empirical mean squared error $\frac{1}{n} \sum_{i=1}^n (y_i - f(x_i))^2$. -/
theorem sShapedRisk_empiricalMeasureOfFintype {n : ℕ} [NeZero n] (x y : Fin n → ℝ) (f : ℝ → ℝ) :
    sShapedRisk f (TauCeti.Probability.empiricalMeasureOfFintype (fun i : Fin n ↦ (x i, y i))) =
      (n : ℝ)⁻¹ * ∑ i : Fin n, (y i - f (x i)) ^ 2 := by
  rw [sShapedRisk_def]
  have hcoe : (TauCeti.Probability.empiricalMeasureOfFintype (fun i : Fin n ↦ (x i, y i)) :
        Measure (ℝ × ℝ)) =
      (TauCeti.Probability.empiricalFiniteMeasure (fun i : Fin n ↦ (x i, y i)) :
        Measure (ℝ × ℝ)) := by
    rw [← TauCeti.Probability.toFiniteMeasure_empiricalMeasureOfFintype]; rfl
  rw [hcoe, TauCeti.Probability.integral_empiricalFiniteMeasure_of_measurableSingletonClass]
  simp only [Fintype.card_fin, smul_eq_mul]

/-- The empirical measure of $n$ points $(x_i, y_i)$ with $x_i \in [0, 1]$ satisfies
`ProbabilityTheory.FinSecondMomentJoint`. -/
theorem finSecondMomentJoint_empiricalMeasureOfFintype {n : ℕ} [NeZero n]
    {x y : Fin n → ℝ} (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) :
    FinSecondMomentJoint
      (TauCeti.Probability.empiricalMeasureOfFintype (fun i : Fin n ↦ (x i, y i))) := by
  constructor
  · rw [TauCeti.Probability.empiricalMeasureOfFintype_apply
      (measurableSet_Icc.prod MeasurableSet.univ).compl]
    have hsum : ∑ i : Fin n,
        ((Set.Icc (0 : ℝ) 1 ×ˢ (Set.univ : Set ℝ))ᶜ).indicator (1 : ℝ × ℝ → ℝ≥0∞) (x i, y i) =
        0 := Finset.sum_eq_zero fun i _ ↦ Set.indicator_of_notMem (by simp [hx i]) _
    rw [hsum, mul_zero]
  · set M : ℝ := ∑ i : Fin n, (y i) ^ 2
    refine (integrable_const M).mono' (measurable_snd.pow_const 2).aestronglyMeasurable ?_
    rw [ae_iff]
    have hset : MeasurableSet {p : ℝ × ℝ | ¬‖p.2 ^ 2‖ ≤ M} :=
      (measurableSet_le (measurable_snd.pow_const 2).norm measurable_const).compl
    rw [TauCeti.Probability.empiricalMeasureOfFintype_apply hset]
    have hsum : ∑ i : Fin n, {p : ℝ × ℝ | ¬‖p.2 ^ 2‖ ≤ M}.indicator
        (1 : ℝ × ℝ → ℝ≥0∞) (x i, y i) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ Set.indicator_of_notMem ?_ _
      simp only [Set.mem_ofPred_eq, not_not, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (y i))]
      exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (y j)) (Finset.mem_univ i)
    rw [hsum, mul_zero]

/-- Orthogonality decomposition of the $L^2$-risk: if $f_P$ satisfies
$\int (y - f_P(x))(f_P(x) - f(x)) \, dP(x, y) = 0$, then
$L(f, P) = L(f_P, P) + \int (f_P(x) - f(x))^2 \, dP_X(x)$. -/
theorem sShapedRisk_eq_add_sq_of_orth {P : ProbabilityMeasure (ℝ × ℝ)} {fP f : ℝ → ℝ}
    (h1 : Integrable (fun p : ℝ × ℝ ↦ (p.2 - fP p.1) ^ 2) (P : Measure (ℝ × ℝ)))
    (h2 : Integrable (fun p : ℝ × ℝ ↦ (p.2 - fP p.1) * (fP p.1 - f p.1)) (P : Measure (ℝ × ℝ)))
    (h3 : Integrable (fun x : ℝ ↦ (fP x - f x) ^ 2) (xMarginal P : Measure ℝ))
    (horth : ∫ p : ℝ × ℝ, (p.2 - fP p.1) * (fP p.1 - f p.1) ∂(P : Measure (ℝ × ℝ)) = 0) :
    sShapedRisk f P = sShapedRisk fP P + ∫ x, (fP x - f x) ^ 2 ∂(xMarginal P : Measure ℝ) := by
  have h3_meas : AEStronglyMeasurable (fun x : ℝ ↦ (fP x - f x) ^ 2)
      ((P : Measure (ℝ × ℝ)).map Prod.fst) := by
    rw [← xMarginal_toMeasure]; exact h3.aestronglyMeasurable
  have h3_comp : Integrable (fun p : ℝ × ℝ ↦ (fP p.1 - f p.1) ^ 2) (P : Measure (ℝ × ℝ)) := by
    rw [xMarginal_toMeasure] at h3
    exact (integrable_map_measure h3_meas measurable_fst.aemeasurable).mp h3
  have h12 : Integrable (fun p : ℝ × ℝ ↦
      (p.2 - fP p.1) ^ 2 + 2 * ((p.2 - fP p.1) * (fP p.1 - f p.1))) (P : Measure (ℝ × ℝ)) :=
    h1.add (h2.const_mul 2)
  have hexpand : (fun p : ℝ × ℝ ↦ (p.2 - f p.1) ^ 2) = fun p : ℝ × ℝ ↦
      ((p.2 - fP p.1) ^ 2 + 2 * ((p.2 - fP p.1) * (fP p.1 - f p.1))) + (fP p.1 - f p.1) ^ 2 := by
    funext p; ring
  rw [sShapedRisk_def, hexpand, integral_add h12 h3_comp, integral_add h1 (h2.const_mul 2),
    integral_const_mul, horth, mul_zero, add_zero, xMarginal_toMeasure,
    integral_map measurable_fst.aemeasurable h3_meas]
  rfl

/-! ### Compiled positive and negative witnesses -/

/-- Positive witness: the Dirac mass at $(1/2, 1)$ satisfies
`ProbabilityTheory.FinSecondMomentJoint`, has zero $L^2$-risk at the constant $1$, and has
infimal $L^2$-risk $0$ at $m = 1/2$. -/
theorem finSecondMomentJoint_dirac_witness :
    let P : ProbabilityMeasure (ℝ × ℝ) := ⟨Measure.dirac ((1 / 2 : ℝ), 1), inferInstance⟩
    FinSecondMomentJoint P ∧ sShapedRisk (fun _ ↦ 1) P = 0 ∧
      minSShapedRiskAt (1 / 2 : ℝ) P = 0 := by
  intro P
  have hmem : ((1 / 2 : ℝ), (1 : ℝ)) ∈ Set.Icc (0 : ℝ) 1 ×ˢ (Set.univ : Set ℝ) :=
    ⟨⟨by norm_num, by norm_num⟩, trivial⟩
  have hP : FinSecondMomentJoint P := by
    refine ⟨?_, integrable_dirac (by simp)⟩
    change Measure.dirac ((1 / 2 : ℝ), (1 : ℝ)) (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ)ᶜ = 0
    rw [Measure.dirac_apply' _ (measurableSet_Icc.prod MeasurableSet.univ).compl,
      Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hmem)]
  have hrisk : sShapedRisk (fun _ ↦ 1) P = 0 := by
    rw [sShapedRisk_def]
    change ∫ p : ℝ × ℝ, (p.2 - 1) ^ 2 ∂Measure.dirac ((1 / 2 : ℝ), 1) = 0
    rw [integral_dirac]; norm_num
  have hmin : minSShapedRiskAt (1 / 2 : ℝ) P = 0 := by
    refine le_antisymm ?_ (minSShapedRiskAt_nonneg (1 / 2 : ℝ) P)
    have hconst : (fun _ : ℝ ↦ (1 : ℝ)) ∈ sShapedClassAt (1 / 2 : ℝ) :=
      (mem_sShapedClassAt_iff (1 / 2 : ℝ) _).mpr
        ((isSShapedAt_def (1 / 2 : ℝ) _).mpr (isSShapedOn_const ⟨by norm_num, by norm_num⟩ 1))
    exact (minSShapedRiskAt_le hconst).trans hrisk.le
  exact ⟨hP, hrisk, hmin⟩

/-- Negative witness: the Dirac mass at $(2, 0)$ does not belong to
`ProbabilityTheory.FinSecondMomentJoint` because its $X$-coordinate lies outside $[0, 1]$. -/
theorem not_finSecondMomentJoint_outside_unit_witness :
    ¬ FinSecondMomentJoint ⟨Measure.dirac ((2 : ℝ), 0), inferInstance⟩ := by
  intro hP
  have h0 : Measure.dirac ((2 : ℝ), (0 : ℝ)) (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ)ᶜ = 0 := hP.1
  have hmem : ((2 : ℝ), (0 : ℝ)) ∈ (Set.Icc (0 : ℝ) 1 ×ˢ (Set.univ : Set ℝ))ᶜ := by simp
  rw [Measure.dirac_apply' _ (measurableSet_Icc.prod MeasurableSet.univ).compl,
    Set.indicator_of_mem hmem] at h0
  exact one_ne_zero h0

end ProbabilityTheory
