/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.PositiveScalarCurvature.Concordance
public import TauCeti.Geometry.Manifold.Riemannian.PositiveScalarCurvature.Isotopy
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Radius

import Mathlib.Analysis.Real.Sqrt

/-!
# Isotopy Classes, Concordance Classes, and the Concordance-Implies-Isotopy Conjecture

This module organizes the comparison between isotopy classes and concordance classes of smooth
Riemannian metrics of positive scalar curvature on boundaryless smooth manifolds (following M.
Gromov and H. B. Lawson, *The classification of simply connected manifolds of positive scalar
curvature*, Ann. of Math. 111 (1980), 423–434; J. Rosenberg and S. Stolz, *Metrics of positive
scalar curvature and connections with surgery*, Surveys on Surgery Theory, Vol. 2, Ann. of Math.
Stud. 149 (2001), 353–386):

1. **Isotopy and concordance quotients**: the subtype `PscMetric I M` of smooth metrics of positive
   scalar curvature, $C^2$-isotopy `IsotopicC2` and $C^\infty$-isotopy `IsotopicCInfty` (via
   `JoinedIn` in `chartC2Topology` and `chartCInftyTopology`), their equivalence relations and
   quotient sets `PscIsotopyClassC2`, `PscIsotopyClassCInfty`, and `PscConcordanceClass`, and the
   canonical coarsening map `isotopyCInftyToC2`.
2. **Closed-manifold comparison and the Concordance-Implies-Isotopy conjecture**: on any closed
   smooth manifold without boundary, $C^\infty$-isotopy implies $C^2$-isotopy and $C^2$-isotopy
   implies concordance, inducing surjective comparison maps `isotopyC2ToConcordance` and
   `isotopyCInftyToConcordance`; canonical `Prop` formulations `ConcordanceImpliesIsotopyCInftyFor`,
   `ConcordanceImpliesIsotopyC2For`, and `ConcordanceImpliesIsotopyAt`; characterizations via
   injectivity and bijectivity of the comparison maps; and unconditional validity whenever the space
   of positive-scalar-curvature metrics has at most one path component.
3. **Round-sphere positive and dimension-sharpness witnesses**: for $d \ge 2$, round metrics of
   arbitrary positive radii $r_0, r_1 > 0$ on $S^d \subset \mathbb{R}^{d+1}$ belong to
   `PscMetric`, are $C^\infty$-isotopic, $C^2$-isotopic, and concordant along convex metric
   interpolation, whereas for $d < 2$ round metrics on $S^d$ fail to have positive scalar
   curvature.

## Main declarations

* `PositiveScalarCurvature.PscMetric`, `PositiveScalarCurvature.IsotopicC2`,
  `PositiveScalarCurvature.IsotopicCInfty`, `PositiveScalarCurvature.PscIsotopyClassC2`,
  `PositiveScalarCurvature.PscIsotopyClassCInfty`, `PositiveScalarCurvature.PscConcordanceClass`.
* `PositiveScalarCurvature.IsotopicCInfty.isotopicC2`,
  `PositiveScalarCurvature.IsotopicC2.concordant`,
  `PositiveScalarCurvature.IsotopicCInfty.concordant`,
  `PositiveScalarCurvature.isotopyCInftyToC2`,
  `PositiveScalarCurvature.isotopyC2ToConcordance`,
  `PositiveScalarCurvature.isotopyCInftyToConcordance`,
  `PositiveScalarCurvature.surjective_isotopyC2ToConcordance`,
  `PositiveScalarCurvature.surjective_isotopyCInftyToConcordance`.
* `PositiveScalarCurvature.ConcordanceImpliesIsotopyCInftyFor`,
  `PositiveScalarCurvature.ConcordanceImpliesIsotopyC2For`,
  `PositiveScalarCurvature.ConcordanceImpliesIsotopyAt`,
  `PositiveScalarCurvature.concordanceImpliesIsotopyCInftyFor_iff_injective`,
  `PositiveScalarCurvature.concordanceImpliesIsotopyCInftyFor_iff_bijective`,
  `PositiveScalarCurvature.concordanceImpliesIsotopyC2For_iff_injective`,
  `PositiveScalarCurvature.concordanceImpliesIsotopyC2For_iff_bijective`,
  `PositiveScalarCurvature.concordanceImpliesIsotopyCInftyFor_of_subsingleton`.
* `PositiveScalarCurvature.sphereRoundPscMetric`,
  `PositiveScalarCurvature.isotopicCInfty_sphereRoundPscMetric`,
  `PositiveScalarCurvature.concordant_sphereRoundPscMetric`,
  `PositiveScalarCurvature.not_hasPositiveScalarCurvature_sphereRound_of_lt_two`.
-/

public section

noncomputable section

open Bundle Function Metric Module Set
open scoped ContDiff Manifold Topology

namespace PositiveScalarCurvature

universe u

/-! ### 1. Isotopy and Concordance Quotients on Smooth Manifolds -/

section GeneralManifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The subtype $\mathrm{Riem}^+(M)$ of smooth ($C^\infty$) Riemannian metrics on $M$ with
everywhere positive scalar curvature. -/
abbrev PscMetric : Type _ :=
  {g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x) //
    g.HasPositiveScalarCurvature}

/-- Equivalence relation of concordance on `PscMetric I M`. -/
@[expose] def pscConcordanceSetoid : Setoid (PscMetric I M) where
  r g₀ g₁ := g₀.1.Concordant g₁.1
  iseqv :=
    ⟨fun g ↦ (ContMDiffRiemannianMetric.concordant_self_iff (g := g.1)).mpr g.2,
      fun h ↦ h.symm,
      fun h01 h12 ↦ h01.trans h12⟩

/-- The set $\pi_0^{\mathrm{conc}}(\mathrm{Riem}^+(M))$ of concordance classes of positive-scalar-
curvature metrics on $M$. -/
@[expose] def PscConcordanceClass : Type _ :=
  Quotient (pscConcordanceSetoid I M)

/-- Canonical projection `PscMetric I M → PscConcordanceClass I M`. -/
@[expose] def toConcordanceClass (g : PscMetric I M) : PscConcordanceClass I M :=
  Quotient.mk (pscConcordanceSetoid I M) g

@[simp, grind =]
theorem toConcordanceClass_eq_iff {g₀ g₁ : PscMetric I M} :
    toConcordanceClass I M g₀ = toConcordanceClass I M g₁ ↔ g₀.1.Concordant g₁.1 :=
  Quotient.eq

end GeneralManifold

section BoundarylessManifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Two positive-scalar-curvature metrics `g₀, g₁` are **$C^2$-isotopic** if they are joined by a
continuous path inside `{g | g.HasPositiveScalarCurvature}` with respect to `chartC2Topology`. -/
def IsotopicC2 (g₀ g₁ : PscMetric I M) : Prop :=
  @JoinedIn _ (ContMDiffRiemannianMetric.chartC2Topology (I := I) (M := M))
    {g | g.HasPositiveScalarCurvature} g₀.1 g₁.1

/-- Definitional unfolding of `PositiveScalarCurvature.IsotopicC2`. -/
theorem isotopicC2_def (g₀ g₁ : PscMetric I M) :
    IsotopicC2 g₀ g₁ =
      @JoinedIn _ (ContMDiffRiemannianMetric.chartC2Topology (I := I) (M := M))
        {g | g.HasPositiveScalarCurvature} g₀.1 g₁.1 := by rfl

/-- Two positive-scalar-curvature metrics `g₀, g₁` are **$C^\infty$-isotopic** if they are joined
by a continuous path inside `{g | g.HasPositiveScalarCurvature}` with respect to
`chartCInftyTopology`. -/
def IsotopicCInfty (g₀ g₁ : PscMetric I M) : Prop :=
  @JoinedIn _ (ContMDiffRiemannianMetric.chartCInftyTopology (I := I) (M := M))
    {g | g.HasPositiveScalarCurvature} g₀.1 g₁.1

/-- Definitional unfolding of `PositiveScalarCurvature.IsotopicCInfty`. -/
theorem isotopicCInfty_def (g₀ g₁ : PscMetric I M) :
    IsotopicCInfty g₀ g₁ =
      @JoinedIn _ (ContMDiffRiemannianMetric.chartCInftyTopology (I := I) (M := M))
        {g | g.HasPositiveScalarCurvature} g₀.1 g₁.1 := by rfl

/-- Every $C^\infty$-isotopy of positive-scalar-curvature metrics is also a $C^2$-isotopy, since
`chartCInftyTopology` is finer than `chartC2Topology`. -/
theorem IsotopicCInfty.isotopicC2 {g₀ g₁ : PscMetric I M} (h : IsotopicCInfty g₀ g₁) :
    IsotopicC2 g₀ g₁ := by
  obtain ⟨f, hf_inf, hf0, hf1, hf_mem⟩ :
      ∃ f : unitInterval →
          ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x),
        @Continuous _ _ inferInstance
          (ContMDiffRiemannianMetric.chartCInftyTopology (I := I) (M := M)) f ∧
        f 0 = g₀.1 ∧ f 1 = g₁.1 ∧ ∀ t, (f t).HasPositiveScalarCurvature := by
    rw [isotopicCInfty_def] at h
    open scoped TauCeti.MetricCInfty in
    rcases h with ⟨γ, hγ⟩
    exact ⟨γ, γ.continuous, γ.source, γ.target, hγ⟩
  have hcont_c2 :
      @Continuous unitInterval _ inferInstance
        (ContMDiffRiemannianMetric.chartC2Topology (I := I) (M := M)) f :=
    @continuous_def _ _ inferInstance
      (ContMDiffRiemannianMetric.chartC2Topology (I := I) (M := M)) f |>.mpr fun s hs ↦
      @Continuous.isOpen_preimage _ _ inferInstance
        (ContMDiffRiemannianMetric.chartCInftyTopology (I := I) (M := M)) f hf_inf s
        (@Continuous.isOpen_preimage _ _
          (ContMDiffRiemannianMetric.chartCInftyTopology (I := I) (M := M))
          (ContMDiffRiemannianMetric.chartC2Topology (I := I) (M := M)) id
          (@continuous_id_of_le _
            (ContMDiffRiemannianMetric.chartCInftyTopology (I := I) (M := M))
            (ContMDiffRiemannianMetric.chartC2Topology (I := I) (M := M))
            ContMDiffRiemannianMetric.chartCInftyTopology_le_chartC2Topology) s hs)
  rw [isotopicC2_def]
  open scoped TauCeti.MetricC2 in
  exact ⟨⟨⟨f, hcont_c2⟩, hf0, hf1⟩, hf_mem⟩

/-- Equivalence of `IsotopicC2` on `PscMetric I M`. -/
theorem equivalence_isotopicC2 : Equivalence (IsotopicC2 (I := I) (M := M)) := by
  open scoped TauCeti.MetricC2 in
  exact ⟨fun g ↦ JoinedIn.refl g.2, fun h ↦ h.symm, fun h1 h2 ↦ h1.trans h2⟩

/-- Equivalence of `IsotopicCInfty` on `PscMetric I M`. -/
theorem equivalence_isotopicCInfty : Equivalence (IsotopicCInfty (I := I) (M := M)) := by
  open scoped TauCeti.MetricCInfty in
  exact ⟨fun g ↦ JoinedIn.refl g.2, fun h ↦ h.symm, fun h1 h2 ↦ h1.trans h2⟩

variable (I M) in
/-- Setoid of $C^2$-isotopy on `PscMetric I M`. -/
@[expose] def pscIsotopyC2Setoid : Setoid (PscMetric I M) :=
  ⟨IsotopicC2, equivalence_isotopicC2⟩

variable (I M) in
/-- Setoid of $C^\infty$-isotopy on `PscMetric I M`. -/
@[expose] def pscIsotopyCInftySetoid : Setoid (PscMetric I M) :=
  ⟨IsotopicCInfty, equivalence_isotopicCInfty⟩

variable (I M) in
/-- The set $\pi_0^{C^2}(\mathrm{Riem}^+(M))$ of $C^2$-isotopy classes of positive-scalar-curvature
metrics on $M$. -/
@[expose] def PscIsotopyClassC2 : Type _ :=
  Quotient (pscIsotopyC2Setoid I M)

variable (I M) in
/-- The set $\pi_0^{C^\infty}(\mathrm{Riem}^+(M))$ of $C^\infty$-isotopy classes of positive-scalar-
curvature metrics on $M$. -/
@[expose] def PscIsotopyClassCInfty : Type _ :=
  Quotient (pscIsotopyCInftySetoid I M)

/-- Canonical projection `PscMetric I M → PscIsotopyClassC2 I M`. -/
@[expose] def toIsotopyClassC2 (g : PscMetric I M) : PscIsotopyClassC2 I M :=
  Quotient.mk (pscIsotopyC2Setoid I M) g

/-- Canonical projection `PscMetric I M → PscIsotopyClassCInfty I M`. -/
@[expose] def toIsotopyClassCInfty (g : PscMetric I M) : PscIsotopyClassCInfty I M :=
  Quotient.mk (pscIsotopyCInftySetoid I M) g

@[simp, grind =]
theorem toIsotopyClassC2_eq_iff {g₀ g₁ : PscMetric I M} :
    toIsotopyClassC2 g₀ = toIsotopyClassC2 g₁ ↔ IsotopicC2 g₀ g₁ :=
  Quotient.eq

@[simp, grind =]
theorem toIsotopyClassCInfty_eq_iff {g₀ g₁ : PscMetric I M} :
    toIsotopyClassCInfty g₀ = toIsotopyClassCInfty g₁ ↔ IsotopicCInfty g₀ g₁ :=
  Quotient.eq

variable (I M) in
/-- Canonical coarsening map $\pi_0^{C^\infty}(\mathrm{Riem}^+(M)) \to
\pi_0^{C^2}(\mathrm{Riem}^+(M))$. -/
def isotopyCInftyToC2 : PscIsotopyClassCInfty I M → PscIsotopyClassC2 I M :=
  Quotient.lift toIsotopyClassC2 fun _ _ h ↦ Quotient.sound h.isotopicC2

@[simp, grind =]
theorem isotopyCInftyToC2_mk (g : PscMetric I M) :
    isotopyCInftyToC2 I M (toIsotopyClassCInfty g) = toIsotopyClassC2 g := by rfl

/-- Surjectivity of `isotopyCInftyToC2`. -/
theorem surjective_isotopyCInftyToC2 :
    Function.Surjective (isotopyCInftyToC2 I M) :=
  Quotient.ind fun g ↦ ⟨toIsotopyClassCInfty g, rfl⟩

end BoundarylessManifold

/-! ### 2. Closed-Manifold Comparison and the Concordance-Implies-Isotopy Conjecture -/

section ClosedManifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M]

/-- On a closed smooth manifold without boundary, $C^2$-isotopic positive-scalar-curvature metrics
are concordant. -/
theorem IsotopicC2.concordant {g₀ g₁ : PscMetric I M} (h : IsotopicC2 g₀ g₁) :
    g₀.1.Concordant g₁.1 := by
  open scoped TauCeti.MetricC2 in
  exact JoinedIn.concordant h

/-- On a closed smooth manifold without boundary, $C^\infty$-isotopic positive-scalar-curvature
metrics are concordant. -/
theorem IsotopicCInfty.concordant {g₀ g₁ : PscMetric I M} (h : IsotopicCInfty g₀ g₁) :
    g₀.1.Concordant g₁.1 :=
  h.isotopicC2.concordant

variable (I M) in
/-- Canonical comparison map $\pi_0^{C^2}(\mathrm{Riem}^+(M)) \to
\pi_0^{\mathrm{conc}}(\mathrm{Riem}^+(M))$. -/
def isotopyC2ToConcordance : PscIsotopyClassC2 I M → PscConcordanceClass I M :=
  Quotient.lift (toConcordanceClass I M) fun _ _ h ↦ Quotient.sound h.concordant

variable (I M) in
/-- Canonical comparison map $\pi_0^{C^\infty}(\mathrm{Riem}^+(M)) \to
\pi_0^{\mathrm{conc}}(\mathrm{Riem}^+(M))$. -/
def isotopyCInftyToConcordance : PscIsotopyClassCInfty I M → PscConcordanceClass I M :=
  Quotient.lift (toConcordanceClass I M) fun _ _ h ↦ Quotient.sound h.concordant

@[simp, grind =]
theorem isotopyC2ToConcordance_mk (g : PscMetric I M) :
    isotopyC2ToConcordance I M (toIsotopyClassC2 g) = toConcordanceClass I M g := by rfl

@[simp, grind =]
theorem isotopyCInftyToConcordance_mk (g : PscMetric I M) :
    isotopyCInftyToConcordance I M (toIsotopyClassCInfty g) = toConcordanceClass I M g := by rfl

/-- Factorization `isotopyCInftyToConcordance = isotopyC2ToConcordance ∘ isotopyCInftyToC2`. -/
theorem isotopyCInftyToConcordance_eq_comp :
    isotopyCInftyToConcordance I M = isotopyC2ToConcordance I M ∘ isotopyCInftyToC2 I M := by
  funext q
  exact Quotient.inductionOn q fun _ ↦ rfl

/-- Surjectivity of `isotopyC2ToConcordance`. -/
theorem surjective_isotopyC2ToConcordance :
    Function.Surjective (isotopyC2ToConcordance I M) :=
  Quotient.ind fun g ↦ ⟨toIsotopyClassC2 g, rfl⟩

/-- Surjectivity of `isotopyCInftyToConcordance`. -/
theorem surjective_isotopyCInftyToConcordance :
    Function.Surjective (isotopyCInftyToConcordance I M) :=
  Quotient.ind fun g ↦ ⟨toIsotopyClassCInfty g, rfl⟩

variable (I M) in
omit [CompactSpace M] in
/-- **Concordance-Implies-Isotopy Conjecture ($C^\infty$ form on $M$)**: every pair of concordant
positive-scalar-curvature metrics on $M$ is $C^\infty$-isotopic. -/
@[expose] def ConcordanceImpliesIsotopyCInftyFor : Prop :=
  ∀ g₀ g₁ : PscMetric I M, g₀.1.Concordant g₁.1 → IsotopicCInfty g₀ g₁

omit [CompactSpace M] in
/-- Definitional unfolding of `PositiveScalarCurvature.ConcordanceImpliesIsotopyCInftyFor`. -/
theorem concordanceImpliesIsotopyCInftyFor_def :
    ConcordanceImpliesIsotopyCInftyFor I M =
      (∀ g₀ g₁ : PscMetric I M, g₀.1.Concordant g₁.1 → IsotopicCInfty g₀ g₁) := by rfl

omit [CompactSpace M] in
/-- Characterization of `ConcordanceImpliesIsotopyCInftyFor`. -/
@[simp, grind =]
theorem concordanceImpliesIsotopyCInftyFor_iff :
    ConcordanceImpliesIsotopyCInftyFor I M ↔
      ∀ g₀ g₁ : PscMetric I M, g₀.1.Concordant g₁.1 → IsotopicCInfty g₀ g₁ := by rfl

variable (I M) in
omit [CompactSpace M] in
/-- **Concordance-Implies-Isotopy Conjecture ($C^2$ form on $M$)**: every pair of concordant
positive-scalar-curvature metrics on $M$ is $C^2$-isotopic. -/
@[expose] def ConcordanceImpliesIsotopyC2For : Prop :=
  ∀ g₀ g₁ : PscMetric I M, g₀.1.Concordant g₁.1 → IsotopicC2 g₀ g₁

omit [CompactSpace M] in
/-- Definitional unfolding of `PositiveScalarCurvature.ConcordanceImpliesIsotopyC2For`. -/
theorem concordanceImpliesIsotopyC2For_def :
    ConcordanceImpliesIsotopyC2For I M =
      (∀ g₀ g₁ : PscMetric I M, g₀.1.Concordant g₁.1 → IsotopicC2 g₀ g₁) := by rfl

omit [CompactSpace M] in
/-- Characterization of `ConcordanceImpliesIsotopyC2For`. -/
@[simp, grind =]
theorem concordanceImpliesIsotopyC2For_iff :
    ConcordanceImpliesIsotopyC2For I M ↔
      ∀ g₀ g₁ : PscMetric I M, g₀.1.Concordant g₁.1 → IsotopicC2 g₀ g₁ := by rfl

omit [CompactSpace M] in
/-- `ConcordanceImpliesIsotopyCInftyFor` implies `ConcordanceImpliesIsotopyC2For`. -/
theorem ConcordanceImpliesIsotopyCInftyFor.toC2
    (h : ConcordanceImpliesIsotopyCInftyFor I M) :
    ConcordanceImpliesIsotopyC2For I M :=
  fun g₀ g₁ hconc ↦ (h g₀ g₁ hconc).isotopicC2

/-- `ConcordanceImpliesIsotopyCInftyFor I M` holds if and only if the canonical comparison map
`isotopyCInftyToConcordance I M` is injective. -/
theorem concordanceImpliesIsotopyCInftyFor_iff_injective :
    ConcordanceImpliesIsotopyCInftyFor I M ↔
      Function.Injective (isotopyCInftyToConcordance I M) := by
  constructor
  · intro h q₀ q₁ heq
    refine Quotient.inductionOn₂ q₀ q₁ (fun g₀ g₁ h_eq ↦ ?_) heq
    exact Quotient.sound (h g₀ g₁ (Quotient.exact h_eq))
  · intro hinj g₀ g₁ hconc
    exact Quotient.exact (hinj (Quotient.sound hconc))

/-- `ConcordanceImpliesIsotopyCInftyFor I M` holds if and only if the canonical comparison map
`isotopyCInftyToConcordance I M` is bijective. -/
theorem concordanceImpliesIsotopyCInftyFor_iff_bijective :
    ConcordanceImpliesIsotopyCInftyFor I M ↔
      Function.Bijective (isotopyCInftyToConcordance I M) :=
  ⟨fun h ↦ ⟨concordanceImpliesIsotopyCInftyFor_iff_injective.mp h,
      surjective_isotopyCInftyToConcordance⟩,
    fun h ↦ concordanceImpliesIsotopyCInftyFor_iff_injective.mpr h.1⟩

/-- `ConcordanceImpliesIsotopyC2For I M` holds if and only if the canonical comparison map
`isotopyC2ToConcordance I M` is injective. -/
theorem concordanceImpliesIsotopyC2For_iff_injective :
    ConcordanceImpliesIsotopyC2For I M ↔
      Function.Injective (isotopyC2ToConcordance I M) := by
  constructor
  · intro h q₀ q₁ heq
    refine Quotient.inductionOn₂ q₀ q₁ (fun g₀ g₁ h_eq ↦ ?_) heq
    exact Quotient.sound (h g₀ g₁ (Quotient.exact h_eq))
  · intro hinj g₀ g₁ hconc
    exact Quotient.exact (hinj (Quotient.sound hconc))

/-- `ConcordanceImpliesIsotopyC2For I M` holds if and only if the canonical comparison map
`isotopyC2ToConcordance I M` is bijective. -/
theorem concordanceImpliesIsotopyC2For_iff_bijective :
    ConcordanceImpliesIsotopyC2For I M ↔
      Function.Bijective (isotopyC2ToConcordance I M) :=
  ⟨fun h ↦ ⟨concordanceImpliesIsotopyC2For_iff_injective.mp h,
      surjective_isotopyC2ToConcordance⟩,
    fun h ↦ concordanceImpliesIsotopyC2For_iff_injective.mpr h.1⟩

/-- Whenever `PscIsotopyClassCInfty I M` is a subsingleton (for instance, whenever
$\mathrm{Riem}^+(M)$ is contractible or $C^\infty$-path-connected),
`ConcordanceImpliesIsotopyCInftyFor I M` holds unconditionally. -/
theorem concordanceImpliesIsotopyCInftyFor_of_subsingleton
    [Subsingleton (PscIsotopyClassCInfty I M)] :
    ConcordanceImpliesIsotopyCInftyFor I M :=
  concordanceImpliesIsotopyCInftyFor_iff_injective.mpr fun q₀ q₁ _ ↦ Subsingleton.elim q₀ q₁

end ClosedManifold

/-- **Dimension-$d$ Concordance-Implies-Isotopy Conjecture**: for every closed smooth $d$-manifold
$M$ (modeled on $\mathbb{R}^d$), concordant positive-scalar-curvature metrics on $M$ are
$C^\infty$-isotopic. -/
@[expose] def ConcordanceImpliesIsotopyAt (d : ℕ) : Prop :=
  ∀ (M : Type u) [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
    [IsManifold (𝓡 d) ∞ M] [CompactSpace M],
    ConcordanceImpliesIsotopyCInftyFor (𝓡 d) M

/-- Definitional unfolding of `PositiveScalarCurvature.ConcordanceImpliesIsotopyAt`. -/
theorem concordanceImpliesIsotopyAt_def (d : ℕ) :
    ConcordanceImpliesIsotopyAt.{u} d =
      (∀ (M : Type u) [TopologicalSpace M] [T2Space M]
        [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M] [CompactSpace M],
        ConcordanceImpliesIsotopyCInftyFor (𝓡 d) M) := by rfl

/-! ### 3. Concrete Round-Sphere Positive and Dimension-Sharpness Witnesses -/

section SphereWitnesses

private local instance instNormedAddCommGroupCLMLocal (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] : NormedAddCommGroup (E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup

private local instance instNormedSpaceCLMLocal (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] : NormedSpace ℝ (E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace

private local instance instNormedAddCommGroupCLM2Local (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup

private local instance instNormedSpaceCLM2Local (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace

/-- Straight-segment convex interpolation `t ↦ g₀.convexCombination g₁ t` is continuous in
`chartCInftyTopology` on any boundaryless finite-dimensional Hausdorff smooth manifold. -/
theorem isotopicCInfty_of_forall_convexCombination
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
    (g₀ g₁ : PscMetric I M)
    (hseg : ∀ t : unitInterval, (g₀.1.convexCombination g₁.1 t).HasPositiveScalarCurvature) :
    IsotopicCInfty g₀ g₁ := by
  rw [isotopicCInfty_def]
  open scoped TauCeti.MetricCInfty in
  have hcont : Continuous (fun t : unitInterval ↦ g₀.1.convexCombination g₁.1 t) := by
    rw [ContMDiffRiemannianMetric.continuous_chartCk_iff (k := ⊤)]
    intro x m _
    have hformula : (fun q : unitInterval × (extChartAt I x).target ↦
        iteratedFDeriv ℝ m ((g₀.1.convexCombination g₁.1 q.1).toNondegenerateMetric.chartMetric x)
          q.2) =
        (fun q : unitInterval × (extChartAt I x).target ↦
          (1 - (q.1 : ℝ)) • iteratedFDeriv ℝ m (g₀.1.toNondegenerateMetric.chartMetric x) q.2 +
          (q.1 : ℝ) • iteratedFDeriv ℝ m (g₁.1.toNondegenerateMetric.chartMetric x) q.2) := by
      funext q
      exact ContMDiffRiemannianMetric.iteratedFDeriv_chartMetric_convexCombination
        g₀.1 g₁.1 q.1 x m q.2.2
    rw [hformula]
    have hc : Continuous (fun q : unitInterval × (extChartAt I x).target ↦ (q.1 : ℝ)) :=
      continuous_subtype_val.comp continuous_fst
    have hg₀ : Continuous (fun q : unitInterval × (extChartAt I x).target ↦
        iteratedFDeriv ℝ m (g₀.1.toNondegenerateMetric.chartMetric x) q.2) :=
      ((ContinuousOn.continuousOn_iteratedFDeriv
        (g₀.1.toNondegenerateMetric.contDiffOn_chartMetric x)
        (isOpen_extChartAt_target x) (by simp)).domRestrict).comp continuous_snd
    have hg₁ : Continuous (fun q : unitInterval × (extChartAt I x).target ↦
        iteratedFDeriv ℝ m (g₁.1.toNondegenerateMetric.chartMetric x) q.2) :=
      ((ContinuousOn.continuousOn_iteratedFDeriv
        (g₁.1.toNondegenerateMetric.contDiffOn_chartMetric x)
        (isOpen_extChartAt_target x) (by simp)).domRestrict).comp continuous_snd
    exact (((continuous_const (y := (1 : ℝ))).sub hc).smul hg₀).add (hc.smul hg₁)
  exact ⟨⟨⟨fun t ↦ g₀.1.convexCombination g₁.1 t, hcont⟩,
      ContMDiffRiemannianMetric.convexCombination_zero g₀.1 g₁.1,
      ContMDiffRiemannianMetric.convexCombination_one g₀.1 g₁.1⟩,
    fun t ↦ hseg t⟩

/-- The round positive-scalar-curvature metric of radius $r > 0$ on the unit sphere
$S^d \subset \mathbb{R}^{d+1}$ for $d \ge 2$. -/
@[expose] def sphereRoundPscMetric (d : ℕ) (r : ℝ) (hr : 0 < r) (hd : 2 ≤ d) :
    PscMetric (𝓡 d) (sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :=
  let _ : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (d + 1))) = d + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  ⟨TauCeti.sphereRoundMetricOfRadius (E := EuclideanSpace ℝ (Fin (d + 1))) (n := d) r hr,
    TauCeti.hasPositiveScalarCurvature_sphereRoundMetricOfRadius
      (E := EuclideanSpace ℝ (Fin (d + 1))) (n := d) hr hd⟩

@[simp, grind =]
theorem sphereRoundPscMetric_val (d : ℕ) (r : ℝ) (hr : 0 < r) (hd : 2 ≤ d)
    [hF : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (d + 1))) = d + 1)] :
    (sphereRoundPscMetric d r hr hd).1 =
      TauCeti.sphereRoundMetricOfRadius (E := EuclideanSpace ℝ (Fin (d + 1))) (n := d) r hr := by
  have : hF = ⟨finrank_euclideanSpace_fin⟩ := Subsingleton.elim _ _
  subst this
  rfl

/-- For $d \ge 2$ and any two radii $r_0, r_1 > 0$, the round metrics of radii $r_0$ and $r_1$ on
$S^d$ are $C^\infty$-isotopic in `PscMetric`. -/
theorem isotopicCInfty_sphereRoundPscMetric {d : ℕ} (hd : 2 ≤ d) {r₀ r₁ : ℝ}
    (hr₀ : 0 < r₀) (hr₁ : 0 < r₁) :
    IsotopicCInfty (sphereRoundPscMetric d r₀ hr₀ hd) (sphereRoundPscMetric d r₁ hr₁ hd) := by
  let _ : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (d + 1))) = d + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  refine isotopicCInfty_of_forall_convexCombination _ _ fun t ↦ ?_
  have hrad_pos : 0 < (1 - (t : ℝ)) * r₀ ^ 2 + (t : ℝ) * r₁ ^ 2 := by
    rcases eq_or_lt_of_le t.2.1 with ht0 | ht_pos
    · have ht0' : (t : ℝ) = 0 := ht0.symm
      rw [ht0']
      nlinarith [pow_pos hr₀ 2]
    · have h1 : 0 ≤ (1 - (t : ℝ)) * r₀ ^ 2 :=
        mul_nonneg (sub_nonneg.mpr t.2.2) (sq_nonneg r₀)
      have h2 : 0 < (t : ℝ) * r₁ ^ 2 := mul_pos ht_pos (pow_pos hr₁ 2)
      linarith
  let R := Real.sqrt ((1 - (t : ℝ)) * r₀ ^ 2 + (t : ℝ) * r₁ ^ 2)
  have hR_pos : 0 < R := Real.sqrt_pos.mpr hrad_pos
  have heq : (sphereRoundPscMetric d r₀ hr₀ hd).1.convexCombination
      (sphereRoundPscMetric d r₁ hr₁ hd).1 t =
      TauCeti.sphereRoundMetricOfRadius
        (E := EuclideanSpace ℝ (Fin (d + 1))) (n := d) R hR_pos := by
    ext p v w
    simp only [ContMDiffRiemannianMetric.convexCombination_inner, sphereRoundPscMetric,
      TauCeti.sphereRoundMetricOfRadius_inner, R, Real.sq_sqrt hrad_pos.le]
    ring
  rw [heq]
  exact TauCeti.hasPositiveScalarCurvature_sphereRoundMetricOfRadius
    (E := EuclideanSpace ℝ (Fin (d + 1))) (n := d) hR_pos hd

/-- For $d \ge 2$ and any two radii $r_0, r_1 > 0$, the round metrics of radii $r_0$ and $r_1$ on
$S^d$ are concordant. -/
theorem concordant_sphereRoundPscMetric {d : ℕ} (hd : 2 ≤ d) {r₀ r₁ : ℝ}
    (hr₀ : 0 < r₀) (hr₁ : 0 < r₁) :
    (sphereRoundPscMetric d r₀ hr₀ hd).1.Concordant (sphereRoundPscMetric d r₁ hr₁ hd).1 :=
  (isotopicCInfty_sphereRoundPscMetric hd hr₀ hr₁).concordant

/-- **Dimension-sharpness witness**: for $d < 2$ ($d \in \{0, 1\}$), the round metric of any radius
$r > 0$ on $S^d \subset \mathbb{R}^{d+1}$ does NOT have positive scalar curvature. -/
theorem not_hasPositiveScalarCurvature_sphereRound_of_lt_two {d : ℕ} (hd : d < 2) {r : ℝ}
    (hr : 0 < r) [Fact (finrank ℝ (EuclideanSpace ℝ (Fin (d + 1))) = d + 1)] :
    ¬ (TauCeti.sphereRoundMetricOfRadius
        (E := EuclideanSpace ℝ (Fin (d + 1))) (n := d) r hr).HasPositiveScalarCurvature := by
  rw [TauCeti.hasPositiveScalarCurvature_sphereRoundMetricOfRadius_iff hr]
  omega

end SphereWitnesses

end PositiveScalarCurvature
