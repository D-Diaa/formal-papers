module

public import PaperLib.Geometry.Metric.BusemannConcave.SConcave
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import TauCeti.Topology.MetricSpace.Nonbranching

import PaperLib.Geometry.Metric.BusemannSpace
import PaperLib.Geometry.Metric.ComparisonAngle.CBBZero

/-!
# Busemann Concave Spaces, Fixed-Scale Angles, and Open-Set Dimension

This module develops Busemann concave metric spaces (`Metric.IsBusemannConcaveSpace`), canonical
models and branching counterexamples, fixed-scale comparison angles (`Metric.fixedScaleAngle`), and
Kell's constancy theorem for Hausdorff dimension and Hausdorff measure across bounded nonempty
open subsets:

- Definition and basic properties of Busemann concavity (`Metric.IsBusemannConcaveSpace`),
  isometry invariance (`Metric.IsBusemannConcaveSpace.of_isometry`,
  `Metric.IsBusemannConcaveSpace.of_isometryEquiv`), $\mathrm{CBB}(0)$ and strictly convex
  normed space models (`Metric.IsBusemannConcaveSpace.of_isCBBZeroSpace`,
  `Metric.IsBusemannConcaveSpace.of_normedSpace`,
  `Metric.isBusemannConcaveSpace_piLpFour`,
  `Metric.PiLpFour.instIsBusemannConcaveSpacePiLpFour`), and the
  negative $\ell^\infty$ plane witness (`Metric.not_isBusemannConcaveSpace_real_prod`).
- Non-branching of geodesics (`Metric.IsBusemannConcaveSpace.eqOn_of_apply_eq`,
  `Metric.isNonbranchingGeodesics_of_isBusemannConcaveSpace`) and radial antilipschitz expansion
  (`Metric.IsBusemannConcaveSpace.dist_le_div_mul_dist`).
- Fixed-scale angles (`Metric.fixedScaleAngle`): antitonicity in scale
  (`Metric.antitoneOn_comparisonAngle_mul`), symmetry, $[0, \pi]$ bounds, cutoff independence
  (`Metric.fixedScaleAngle_eq_cutoff`), positive scale invariance (`Metric.fixedScaleAngle_smul`),
  and small-scale convergence (`Metric.tendsto_comparisonAngle_fixedScaleAngle`).
- Kell's open-set dimension and measure transfer (`Metric.IsBusemannConcaveSpace.dimH_eq_of_isOpen`,
  `Metric.IsBusemannConcaveSpace.dimH_univ_eq_of_isOpen`,
  `Metric.IsBusemannConcaveSpace.hausdorffMeasure_pos_of_isOpen`,
  `Metric.IsBusemannConcaveSpace.hausdorffMeasure_lt_top_of_isOpen`).

## Main declarations

- `Metric.IsBusemannConcaveSpace`, `Metric.isBusemannConcaveSpace_iff`,
  `Metric.IsBusemannConcaveSpace.of_isometry`,
  `Metric.IsBusemannConcaveSpace.of_isometryEquiv`: Busemann concave geodesic spaces.
- `Metric.IsBusemannConcaveSpace.of_isCBBZeroSpace`, `Metric.IsBusemannConcaveSpace.of_normedSpace`,
  `Metric.instIsBusemannConcaveSpaceOfInnerProductSpace`,
  `Metric.isBusemannConcaveSpace_piLpFour`,
  `Metric.PiLpFour.instIsBusemannConcaveSpacePiLpFour`,
  `Metric.not_isBusemannConcaveSpace_real_prod`: canonical models and separation witness.
- `Metric.IsBusemannConcaveSpace.eqOn_of_apply_eq`,
  `Metric.isNonbranchingGeodesics_of_isBusemannConcaveSpace`,
  `Metric.IsBusemannConcaveSpace.dist_le_div_mul_dist`: non-branching and radial expansion.
- `Metric.fixedScaleAngle`, `Metric.antitoneOn_comparisonAngle_mul`, `Metric.fixedScaleAngle_def`,
  `Metric.fixedScaleAngle_comm`, `Metric.fixedScaleAngle_mem_Icc`, `Metric.fixedScaleAngle_smul`,
  `Metric.tendsto_comparisonAngle_fixedScaleAngle`, `Metric.fixedScaleAngle_eq_cutoff`:
  angles of fixed scales.
- `Metric.IsBusemannConcaveSpace.dimH_eq_of_isOpen`,
  `Metric.IsBusemannConcaveSpace.dimH_univ_eq_of_isOpen`,
  `Metric.IsBusemannConcaveSpace.hausdorffMeasure_pos_of_isOpen`,
  `Metric.IsBusemannConcaveSpace.hausdorffMeasure_lt_top_of_isOpen`: Kell's open-set Hausdorff
  dimension and measure transfer.
-/

@[expose] public section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology

namespace Metric

/-! ### Busemann Concave Spaces -/

/-- A geodesic pseudometric space $(X, d)$ is *Busemann concave* if for every pair of
constant-speed minimizing geodesic segments $\gamma, \eta : [0, 1] \to X$ emanating from a common
point $x$, the ratio $t \mapsto d(\gamma(t), \eta(t)) / t$ is antitone on $(0, 1]$. -/
class IsBusemannConcaveSpace (X : Type*) [PseudoMetricSpace X] : Prop extends
    TauCeti.IsGeodesicSpace X where
  /-- Antitonicity of $t \mapsto d(\gamma(t), \eta(t)) / t$ on $(0, 1]$ along minimizing
  geodesics starting at a common point. -/
  antitoneOn_dist_div : ∀ ⦃γ η : ℝ → X⦄ ⦃x y z : X⦄,
    TauCeti.IsGeodesicSegment γ x y → TauCeti.IsGeodesicSegment η x z →
      AntitoneOn (fun t : ℝ ↦ dist (γ t) (η t) / t) (Ioc 0 1)

section BusemannConcaveBasic

variable {X : Type*} [PseudoMetricSpace X]

/-- Unfolding characterization of `Metric.IsBusemannConcaveSpace`. -/
theorem isBusemannConcaveSpace_iff :
    IsBusemannConcaveSpace X ↔
      TauCeti.IsGeodesicSpace X ∧
        ∀ ⦃γ η : ℝ → X⦄ ⦃x y z : X⦄,
          TauCeti.IsGeodesicSegment γ x y → TauCeti.IsGeodesicSegment η x z →
            AntitoneOn (fun t : ℝ ↦ dist (γ t) (η t) / t) (Ioc 0 1) :=
  ⟨fun h ↦ ⟨h.toIsGeodesicSpace, h.antitoneOn_dist_div⟩, fun ⟨_, h⟩ ↦ ⟨h⟩⟩

/-- A geodesic space embedding isometrically into a Busemann concave space is Busemann concave. -/
theorem IsBusemannConcaveSpace.of_isometry {Y : Type*} [PseudoMetricSpace Y]
    [TauCeti.IsGeodesicSpace Y] [IsBusemannConcaveSpace X] {f : Y → X} (hf : Isometry f) :
    IsBusemannConcaveSpace Y where
  toIsGeodesicSpace := inferInstance
  antitoneOn_dist_div _ _ _ _ _ hγ hη := by
    simpa only [Function.comp_apply, hf.dist_eq] using
      IsBusemannConcaveSpace.antitoneOn_dist_div (hγ.comp_isometry hf) (hη.comp_isometry hf)

/-- A space isometrically equivalent to a Busemann concave space is Busemann concave. -/
theorem IsBusemannConcaveSpace.of_isometryEquiv {Y : Type*} [PseudoMetricSpace Y]
    [IsBusemannConcaveSpace X] (e : X ≃ᵢ Y) : IsBusemannConcaveSpace Y :=
  let _ := TauCeti.IsGeodesicSpace.of_isometryEquiv e
  IsBusemannConcaveSpace.of_isometry e.symm.isometry

end BusemannConcaveBasic

/-! ### Canonical Models and Negative Witness -/

/-- Every $\mathrm{CBB}(0)$ metric space is Busemann concave, proved from coordinatewise
monotonicity of the Euclidean comparison cosine and the Euclidean law of cosines. -/
theorem IsBusemannConcaveSpace.of_isCBBZeroSpace {X : Type*} [MetricSpace X]
    [TauCeti.IsCBBZeroSpace X] : IsBusemannConcaveSpace X where
  toIsGeodesicSpace := inferInstance
  antitoneOn_dist_div γ η x y z hγ hη := by
    intro s hs t ht hst
    dsimp only
    by_cases hy : y = x
    · have hds : dist (γ s) x = 0 := by
        rw [dist_comm, hγ.dist_source_apply (Ioc_subset_Icc_self hs), hy, dist_self, mul_zero]
      have hdt : dist (γ t) x = 0 := by
        rw [dist_comm, hγ.dist_source_apply (Ioc_subset_Icc_self ht), hy, dist_self, mul_zero]
      have h1 : γ s = x := dist_eq_zero.1 hds
      have h2 : γ t = x := dist_eq_zero.1 hdt
      rw [h1, h2, hη.dist_source_apply (Ioc_subset_Icc_self hs),
        hη.dist_source_apply (Ioc_subset_Icc_self ht),
        mul_div_cancel_left₀ _ hs.1.ne', mul_div_cancel_left₀ _ ht.1.ne']
    by_cases hz : z = x
    · have hds : dist (η s) x = 0 := by
        rw [dist_comm, hη.dist_source_apply (Ioc_subset_Icc_self hs), hz, dist_self, mul_zero]
      have hdt : dist (η t) x = 0 := by
        rw [dist_comm, hη.dist_source_apply (Ioc_subset_Icc_self ht), hz, dist_self, mul_zero]
      have h1 : η s = x := dist_eq_zero.1 hds
      have h2 : η t = x := dist_eq_zero.1 hdt
      rw [h1, h2, dist_comm (γ s) x, dist_comm (γ t) x,
        hγ.dist_source_apply (Ioc_subset_Icc_self hs),
        hγ.dist_source_apply (Ioc_subset_Icc_self ht),
        mul_div_cancel_left₀ _ hs.1.ne', mul_div_cancel_left₀ _ ht.1.ne']
    set a := dist x y
    set b := dist x z
    have ha : 0 < a := dist_pos.2 (Ne.symm hy)
    have hb : 0 < b := dist_pos.2 (Ne.symm hz)
    have hsq_eq : ∀ {u : ℝ}, u ∈ Ioc (0 : ℝ) 1 →
        (dist (γ u) (η u) / u) ^ 2 =
          a ^ 2 + b ^ 2 - 2 * a * b * comparisonCos x (γ u) (η u) := by
      intro u hu
      have huI : u ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self hu
      have hlaw := dist_sq_eq_of_comparisonAngle x (γ u) (η u)
      rw [cos_comparisonAngle, hγ.dist_source_apply huI, hη.dist_source_apply huI] at hlaw
      rw [div_pow, hlaw]
      have hune : u ≠ 0 := hu.1.ne'
      field_simp
      ring
    have hcos := comparisonCos_mono_of_isCBBZeroSpace hy hz hγ hη hs ht hs ht hst hst
    have hsq_le : (dist (γ t) (η t) / t) ^ 2 ≤ (dist (γ s) (η s) / s) ^ 2 := by
      rw [hsq_eq hs, hsq_eq ht]
      have h2ab : 0 < 2 * a * b := by positivity
      nlinarith
    have hs_nn : 0 ≤ dist (γ s) (η s) / s := div_nonneg dist_nonneg hs.1.le
    have ht_nn : 0 ≤ dist (γ t) (η t) / t := div_nonneg dist_nonneg ht.1.le
    nlinarith

/-- Every strictly convex real normed space is Busemann concave. -/
theorem IsBusemannConcaveSpace.of_normedSpace {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [StrictConvexSpace ℝ E] : IsBusemannConcaveSpace E where
  toIsGeodesicSpace := TauCeti.instIsGeodesicSpace
  antitoneOn_dist_div γ η x y z hγ hη := by
    intro s hs t ht _
    have hconst : ∀ {u : ℝ}, u ∈ Ioc (0 : ℝ) 1 → dist (γ u) (η u) / u = dist y z := by
      intro u hu
      have huI : u ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self hu
      rw [hγ.eq_lineMap huI, hη.eq_lineMap huI, AffineMap.lineMap_apply_module',
        AffineMap.lineMap_apply_module', dist_eq_norm,
        show (u • (y - x) + x) - (u • (z - x) + x) = u • (y - z) by module,
        norm_smul, Real.norm_of_nonneg hu.1.le, ← dist_eq_norm,
        mul_div_cancel_left₀ _ hu.1.ne']
    dsimp only
    rw [hconst hs, hconst ht]

/-- Every real inner product space is Busemann concave. -/
instance instIsBusemannConcaveSpaceOfInnerProductSpace {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] : IsBusemannConcaveSpace E :=
  IsBusemannConcaveSpace.of_normedSpace

section PiLpFourModels

open scoped Metric.PiLpFour

/-- Every finite-dimensional $\ell^4$ space `PiLp 4 (fun _ : ι ↦ ℝ)` is Busemann concave. -/
theorem isBusemannConcaveSpace_piLpFour (ι : Type*) [Fintype ι] :
    IsBusemannConcaveSpace (PiLp 4 (fun _ : ι ↦ ℝ)) :=
  let _ : StrictConvexSpace ℝ (PiLp 4 (fun _ : ι ↦ ℝ)) :=
    PiLp.strictConvexSpace (ι := ι) (E := ℝ) (p := 4) (by norm_num) (by norm_num)
  IsBusemannConcaveSpace.of_normedSpace

namespace PiLpFour

/-- Scoped Busemann-concavity instance on finite-dimensional $\ell^4$ spaces. -/
scoped instance instIsBusemannConcaveSpacePiLpFour (ι : Type*) [Fintype ι] :
    IsBusemannConcaveSpace (PiLp 4 (fun _ : ι ↦ ℝ)) :=
  isBusemannConcaveSpace_piLpFour ι

end PiLpFour

end PiLpFourModels

/-! ### Non-Branching and Radial Antilipschitz Expansion -/

/-- **Non-branching of geodesics in a Busemann concave space**: two geodesic segments starting
at the same point that agree at a time $s \in (0, 1]$ agree on $[s, 1]$. -/
theorem IsBusemannConcaveSpace.eqOn_of_apply_eq {X : Type*} [MetricSpace X]
    [IsBusemannConcaveSpace X] {γ η : ℝ → X} {x y z : X}
    (hγ : TauCeti.IsGeodesicSegment γ x y) (hη : TauCeti.IsGeodesicSegment η x z)
    {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) (h : γ s = η s) :
    EqOn γ η (Icc s 1) := by
  intro t ht
  have htI : t ∈ Ioc (0 : ℝ) 1 := ⟨hs.1.trans_le ht.1, ht.2⟩
  have hanti := IsBusemannConcaveSpace.antitoneOn_dist_div hγ hη hs htI ht.1
  dsimp only at hanti
  rw [h, dist_self, zero_div] at hanti
  have hle : dist (γ t) (η t) ≤ 0 := ((div_nonpos_iff.1 hanti).resolve_left
    (not_and.2 fun _ hle0 ↦ absurd htI.1 (not_lt.2 hle0))).1
  exact dist_eq_zero.1 (le_antisymm hle dist_nonneg)

/-- Every Busemann concave metric space has a non-branching family of geodesic paths. -/
theorem isNonbranchingGeodesics_of_isBusemannConcaveSpace {X : Type*} [MetricSpace X]
    [IsBusemannConcaveSpace X] : (TauCeti.geodesicPaths X).IsNonbranchingGeodesics := by
  refine Set.isNonbranchingGeodesics_iff.2 ⟨Subset.rfl, ?_⟩
  rintro γ₁ hγ₁ γ₂ hγ₂ ⟨t, ht, hagree⟩
  have h0 : γ₁ 0 = γ₂ 0 := hagree 0 (unitInterval.nonneg t)
  have hseg₁ := TauCeti.mem_geodesicPaths_iff_isGeodesicSegment.1 hγ₁
  have hseg₂ := TauCeti.mem_geodesicPaths_iff_isGeodesicSegment.1 hγ₂
  rw [← h0] at hseg₂
  have hteq : IccExtend zero_le_one γ₁ (t : ℝ) = IccExtend zero_le_one γ₂ (t : ℝ) := by
    simpa only [IccExtend_of_mem _ _ t.2] using hagree t le_rfl
  have htI : (t : ℝ) ∈ Ioc (0 : ℝ) 1 := ⟨ht, t.2.2⟩
  have htail := IsBusemannConcaveSpace.eqOn_of_apply_eq hseg₁ hseg₂ htI hteq
  ext s
  rcases le_total s t with hst | hts
  · exact hagree s hst
  · have hsI : (s : ℝ) ∈ Icc (t : ℝ) 1 := ⟨hts, s.2.2⟩
    simpa only [IccExtend_of_mem _ _ s.2] using htail hsI

/-- **Radial expansion**: along two geodesic segments $\gamma$ from $x$ to $y$ and $\eta$ from
$x$ to $z$ in a Busemann concave space, $d(y, z) \le t^{-1} d(\gamma(t), \eta(t))$ for all
$t \in (0, 1]$. -/
theorem IsBusemannConcaveSpace.dist_le_div_mul_dist {X : Type*} [PseudoMetricSpace X]
    [IsBusemannConcaveSpace X] {γ η : ℝ → X} {x y z : X}
    (hγ : TauCeti.IsGeodesicSegment γ x y) (hη : TauCeti.IsGeodesicSegment η x z)
    {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) :
    dist y z ≤ t⁻¹ * dist (γ t) (η t) := by
  have hanti := IsBusemannConcaveSpace.antitoneOn_dist_div hγ hη ht ⟨zero_lt_one, le_rfl⟩ ht.2
  dsimp only at hanti
  rw [hγ.target, hη.target, div_one, div_eq_inv_mul] at hanti
  exact hanti

/-- Negative witness: the plane $\mathbb{R} \times \mathbb{R}$ with its supremum metric is not
Busemann concave, because its geodesics branch. -/
theorem not_isBusemannConcaveSpace_real_prod : ¬ IsBusemannConcaveSpace (ℝ × ℝ) := by
  intro _
  have hγ : TauCeti.IsGeodesicSegment (fun t : ℝ ↦ (t, (0 : ℝ))) 0 (1, 0) :=
    ⟨rfl, rfl, fun s _ t _ ↦ by simp [Prod.dist_eq, Real.dist_eq]⟩
  have hη : TauCeti.IsGeodesicSegment (fun t : ℝ ↦ (t, max (t - 1 / 2) 0)) 0 (1, 1 / 2) := by
    refine ⟨by norm_num, by norm_num, fun s _ t _ ↦ ?_⟩
    have hle : |max (s - 1 / 2) 0 - max (t - 1 / 2) 0| ≤ |s - t| := by
      simpa using abs_max_sub_max_le_abs (s - 1 / 2) (t - 1 / 2) 0
    norm_num [Prod.dist_eq, Real.dist_eq, max_eq_left hle]
  have heq := IsBusemannConcaveSpace.eqOn_of_apply_eq hγ hη (s := 1 / 2)
    ⟨by norm_num, by norm_num⟩ (by norm_num) ⟨by norm_num, le_rfl⟩
  norm_num at heq

/-! ### Angles of Fixed Scales -/

/-- The *angle of fixed scales* $(t, s)$ at $x$ between unit-speed geodesic germs $\xi, \eta$
based at $x$, defined as $\sup_{\theta \in (0, 1],\, \theta t \le L_\xi,\, \theta s \le L_\eta}
\tilde{\angle}(x, \xi(\theta t), \eta(\theta s))$. -/
noncomputable def fixedScaleAngle {X : Type*} [PseudoMetricSpace X] (x : X)
    (ξ η : UnitGeodesicGerm X x) (t s : ℝ) : ℝ :=
  sSup ((fun θ : ℝ ↦ comparisonAngle x (ξ (θ * t)) (η (θ * s))) ''
    {θ ∈ Ioc (0 : ℝ) 1 | θ * t ≤ ξ.len ∧ θ * s ≤ η.len})

lemma fixedScaleAngle_def {X : Type*} [PseudoMetricSpace X] (x : X)
    (ξ η : UnitGeodesicGerm X x) (t s : ℝ) :
    fixedScaleAngle x ξ η t s =
      sSup ((fun θ : ℝ ↦ comparisonAngle x (ξ (θ * t)) (η (θ * s))) ''
        {θ ∈ Ioc (0 : ℝ) 1 | θ * t ≤ ξ.len ∧ θ * s ≤ η.len}) :=
  rfl

/-- Symmetry of the fixed-scale angle in $(\xi, t)$ and $(\eta, s)$. -/
lemma fixedScaleAngle_comm {X : Type*} [PseudoMetricSpace X] (x : X)
    (ξ η : UnitGeodesicGerm X x) (t s : ℝ) :
    fixedScaleAngle x ξ η t s = fixedScaleAngle x η ξ s t := by
  rw [fixedScaleAngle_def, fixedScaleAngle_def]
  congr 1
  ext y
  simp only [mem_image, mem_Ioc]
  constructor
  · rintro ⟨θ, ⟨hθ, h1, h2⟩, rfl⟩
    exact ⟨θ, ⟨hθ, h2, h1⟩, comparisonAngle_comm _ _ _⟩
  · rintro ⟨θ, ⟨hθ, h1, h2⟩, rfl⟩
    exact ⟨θ, ⟨hθ, h2, h1⟩, comparisonAngle_comm _ _ _⟩

private lemma fixedScaleAngle_domain_nonempty {X : Type*} [PseudoMetricSpace X] {x : X}
    (ξ η : UnitGeodesicGerm X x) {t s : ℝ} (ht : 0 < t) (hs : 0 < s) :
    {θ ∈ Ioc (0 : ℝ) 1 | θ * t ≤ ξ.len ∧ θ * s ≤ η.len}.Nonempty := by
  refine ⟨min 1 (min (ξ.len / t) (η.len / s)), ⟨?_, min_le_left _ _⟩, ?_, ?_⟩
  · exact lt_min zero_lt_one (lt_min (div_pos ξ.len_pos ht) (div_pos η.len_pos hs))
  · exact (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) ht.le).trans
      (div_mul_cancel₀ _ ht.ne').le
  · exact (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _)) hs.le).trans
      (div_mul_cancel₀ _ hs.ne').le

/-- For positive scales $t, s > 0$, `Metric.fixedScaleAngle x ξ η t s` lies in $[0, \pi]$. -/
lemma fixedScaleAngle_mem_Icc {X : Type*} [PseudoMetricSpace X] (x : X)
    (ξ η : UnitGeodesicGerm X x) {t s : ℝ} (ht : 0 < t) (hs : 0 < s) :
    fixedScaleAngle x ξ η t s ∈ Icc 0 Real.pi := by
  rw [fixedScaleAngle_def]
  obtain ⟨θ₀, hθ₀⟩ := fixedScaleAngle_domain_nonempty ξ η ht hs
  have hne : ((fun θ : ℝ ↦ comparisonAngle x (ξ (θ * t)) (η (θ * s))) ''
      {θ ∈ Ioc (0 : ℝ) 1 | θ * t ≤ ξ.len ∧ θ * s ≤ η.len}).Nonempty :=
    ⟨_, θ₀, hθ₀, rfl⟩
  refine ⟨?_, ?_⟩
  · exact (comparisonAngle_nonneg _ _ _).trans
      (le_csSup ⟨Real.pi, by rintro _ ⟨_, _, rfl⟩; exact comparisonAngle_le_pi _ _ _⟩
        ⟨θ₀, hθ₀, rfl⟩)
  · exact csSup_le hne (by rintro _ ⟨_, _, rfl⟩; exact comparisonAngle_le_pi _ _ _)

private lemma toIsGeodesicSegment_germ_mul {X : Type*} [PseudoMetricSpace X] {x : X}
    (γ : UnitGeodesicGerm X x) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) γ.len) :
    TauCeti.IsGeodesicSegment (fun u ↦ γ (u * r)) x (γ r) where
  source := by rw [zero_mul, γ.apply_zero]
  target := by rw [one_mul]
  dist_eq u hu v hv := by
    have huI : u * r ∈ Icc (0 : ℝ) γ.len :=
      ⟨mul_nonneg hu.1 hr.1, (mul_le_of_le_one_left hr.1 hu.2).trans hr.2⟩
    have hvI : v * r ∈ Icc (0 : ℝ) γ.len :=
      ⟨mul_nonneg hv.1 hr.1, (mul_le_of_le_one_left hr.1 hv.2).trans hr.2⟩
    rw [γ.dist_apply huI hvI, γ.dist_zero_apply hr, ← sub_mul, abs_mul, abs_of_nonneg hr.1]

/-- In a Busemann concave space, $\theta \mapsto \tilde{\angle}(x, \xi(\theta t), \eta(\theta s))$
is antitone on $\{\theta > 0 \mid \theta t \le L_\xi \land \theta s \le L_\eta\}$. -/
theorem antitoneOn_comparisonAngle_mul {X : Type*} [PseudoMetricSpace X]
    [IsBusemannConcaveSpace X] {x : X} (ξ η : UnitGeodesicGerm X x) {t s : ℝ}
    (ht : 0 < t) (hs : 0 < s) :
    AntitoneOn (fun θ : ℝ ↦ comparisonAngle x (ξ (θ * t)) (η (θ * s)))
      {θ : ℝ | 0 < θ ∧ θ * t ≤ ξ.len ∧ θ * s ≤ η.len} := by
  intro θ₁ hθ₁ θ₂ hθ₂ h12
  dsimp only
  rw [comparisonAngle_def, comparisonAngle_def]
  refine Real.arccos_le_arccos ?_
  have hθ₁_pos : 0 < θ₁ := hθ₁.1
  have hθ₂_pos : 0 < θ₂ := hθ₂.1
  have hξ2 : θ₂ * t ∈ Icc (0 : ℝ) ξ.len := ⟨mul_nonneg hθ₂_pos.le ht.le, hθ₂.2.1⟩
  have hη2 : θ₂ * s ∈ Icc (0 : ℝ) η.len := ⟨mul_nonneg hθ₂_pos.le hs.le, hθ₂.2.2⟩
  have hseg₁ := toIsGeodesicSegment_germ_mul ξ hξ2
  have hseg₂ := toIsGeodesicSegment_germ_mul η hη2
  set u := θ₁ / θ₂
  have huI : u ∈ Ioc (0 : ℝ) 1 := ⟨div_pos hθ₁_pos hθ₂_pos, (div_le_one hθ₂_pos).2 h12⟩
  have hdist := IsBusemannConcaveSpace.antitoneOn_dist_div hseg₁ hseg₂ huI
    ⟨zero_lt_one, le_rfl⟩ huI.2
  have huξ : u * (θ₂ * t) = θ₁ * t := by simp only [u]; field_simp [hθ₂_pos.ne']
  have huη : u * (θ₂ * s) = θ₁ * s := by simp only [u]; field_simp [hθ₂_pos.ne']
  dsimp only at hdist
  rw [one_mul, one_mul, div_one, huξ, huη] at hdist
  have hdiv_le : dist (ξ (θ₂ * t)) (η (θ₂ * s)) / θ₂ ≤
      dist (ξ (θ₁ * t)) (η (θ₁ * s)) / θ₁ := by
    have heq : dist (ξ (θ₁ * t)) (η (θ₁ * s)) / u =
        θ₂ * (dist (ξ (θ₁ * t)) (η (θ₁ * s)) / θ₁) := by
      simp only [u]; field_simp [hθ₁_pos.ne', hθ₂_pos.ne']
    rw [heq] at hdist
    exact (div_le_iff₀' hθ₂_pos).2 hdist
  have hsq_eq : ∀ {θ : ℝ}, 0 < θ → θ * t ≤ ξ.len → θ * s ≤ η.len →
      (dist (ξ (θ * t)) (η (θ * s)) / θ) ^ 2 =
        t ^ 2 + s ^ 2 - 2 * t * s * comparisonCos x (ξ (θ * t)) (η (θ * s)) := by
    intro θ hθ htθ hsθ
    have hlaw := dist_sq_eq_of_comparisonAngle x (ξ (θ * t)) (η (θ * s))
    rw [cos_comparisonAngle, ξ.dist_zero_apply ⟨mul_nonneg hθ.le ht.le, htθ⟩,
      η.dist_zero_apply ⟨mul_nonneg hθ.le hs.le, hsθ⟩] at hlaw
    rw [div_pow, hlaw]
    have hθne : θ ≠ 0 := hθ.ne'
    field_simp
  have hsq_le : (dist (ξ (θ₂ * t)) (η (θ₂ * s)) / θ₂) ^ 2 ≤
      (dist (ξ (θ₁ * t)) (η (θ₁ * s)) / θ₁) ^ 2 :=
    pow_le_pow_left₀ (div_nonneg dist_nonneg hθ₂_pos.le) hdiv_le 2
  rw [hsq_eq hθ₂_pos hθ₂.2.1 hθ₂.2.2, hsq_eq hθ₁_pos hθ₁.2.1 hθ₁.2.2] at hsq_le
  have h2ts : 0 < 2 * t * s := by positivity
  nlinarith

/-- **Cutoff independence** for `Metric.fixedScaleAngle`: the supremum over `(0, 1]` agrees
with the supremum over `(0, c]` for any admissible positive cutoff $c \le 1$. -/
theorem fixedScaleAngle_eq_cutoff {X : Type*} [PseudoMetricSpace X] [IsBusemannConcaveSpace X]
    {x : X} (ξ η : UnitGeodesicGerm X x) {t s c : ℝ} (ht : 0 < t) (hs : 0 < s)
    (hc : 0 < c) (hc_le : c ≤ 1) (hct : c * t ≤ ξ.len) (hcs : c * s ≤ η.len) :
    fixedScaleAngle x ξ η t s =
      sSup ((fun θ : ℝ ↦ comparisonAngle x (ξ (θ * t)) (η (θ * s))) '' Ioc (0 : ℝ) c) := by
  rw [fixedScaleAngle_def]
  set f : ℝ → ℝ := fun θ ↦ comparisonAngle x (ξ (θ * t)) (η (θ * s))
  set A : Set ℝ := {θ ∈ Ioc (0 : ℝ) 1 | θ * t ≤ ξ.len ∧ θ * s ≤ η.len}
  have hsub : Ioc (0 : ℝ) c ⊆ A := fun θ hθ ↦
    ⟨⟨hθ.1, hθ.2.trans hc_le⟩,
      (mul_le_mul_of_nonneg_right hθ.2 ht.le).trans hct,
      (mul_le_mul_of_nonneg_right hθ.2 hs.le).trans hcs⟩
  have hne_c : (f '' Ioc (0 : ℝ) c).Nonempty := ⟨f c, c, ⟨hc, le_rfl⟩, rfl⟩
  have hbdd_A : BddAbove (f '' A) :=
    ⟨Real.pi, by rintro _ ⟨_, _, rfl⟩; exact comparisonAngle_le_pi _ _ _⟩
  have hbdd_c : BddAbove (f '' Ioc (0 : ℝ) c) :=
    ⟨Real.pi, by rintro _ ⟨_, _, rfl⟩; exact comparisonAngle_le_pi _ _ _⟩
  refine le_antisymm ?_ (csSup_le_csSup hbdd_A hne_c (image_mono hsub))
  have hne_A : (f '' A).Nonempty := hne_c.mono (image_mono hsub)
  refine csSup_le hne_A ?_
  rintro _ ⟨θ, hθ, rfl⟩
  rcases le_or_gt θ c with hθc | hcθ
  · exact le_csSup hbdd_c ⟨θ, ⟨hθ.1.1, hθc⟩, rfl⟩
  · have hc_dom : c ∈ {θ : ℝ | 0 < θ ∧ θ * t ≤ ξ.len ∧ θ * s ≤ η.len} := ⟨hc, hct, hcs⟩
    have hθ_dom : θ ∈ {θ : ℝ | 0 < θ ∧ θ * t ≤ ξ.len ∧ θ * s ≤ η.len} :=
      ⟨hθ.1.1, hθ.2.1, hθ.2.2⟩
    have hle := antitoneOn_comparisonAngle_mul ξ η ht hs hc_dom hθ_dom hcθ.le
    exact hle.trans (le_csSup hbdd_c ⟨c, ⟨hc, le_rfl⟩, rfl⟩)

/-- **Positive scale invariance** of the fixed-scale angle:
$\angle_x(\xi(\lambda t), \eta(\lambda s)) = \angle_x(\xi(t), \eta(s))$ for every $\lambda > 0$. -/
theorem fixedScaleAngle_smul {X : Type*} [PseudoMetricSpace X] [IsBusemannConcaveSpace X]
    {x : X} (ξ η : UnitGeodesicGerm X x) {lam t s : ℝ} (hlam : 0 < lam)
    (ht : 0 < t) (hs : 0 < s) :
    fixedScaleAngle x ξ η (lam * t) (lam * s) = fixedScaleAngle x ξ η t s := by
  set c := min (min 1 lam⁻¹) (min (ξ.len / (lam * t)) (η.len / (lam * s)))
  have hc_pos : 0 < c :=
    lt_min (lt_min zero_lt_one (inv_pos.2 hlam))
      (lt_min (div_pos ξ.len_pos (mul_pos hlam ht)) (div_pos η.len_pos (mul_pos hlam hs)))
  have hc_le1 : c ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hc_lam_le1 : c * lam ≤ 1 := by
    have h1 : c ≤ lam⁻¹ := (min_le_left _ _).trans (min_le_right _ _)
    calc
      c * lam ≤ lam⁻¹ * lam := mul_le_mul_of_nonneg_right h1 hlam.le
      _ = 1 := inv_mul_cancel₀ hlam.ne'
  have hct1 : c * (lam * t) ≤ ξ.len := by
    have h1 : c ≤ ξ.len / (lam * t) := (min_le_right _ _).trans (min_le_left _ _)
    exact (mul_le_mul_of_nonneg_right h1 (mul_pos hlam ht).le).trans
      (div_mul_cancel₀ _ (mul_pos hlam ht).ne').le
  have hcs1 : c * (lam * s) ≤ η.len := by
    have h1 : c ≤ η.len / (lam * s) := (min_le_right _ _).trans (min_le_right _ _)
    exact (mul_le_mul_of_nonneg_right h1 (mul_pos hlam hs).le).trans
      (div_mul_cancel₀ _ (mul_pos hlam hs).ne').le
  rw [fixedScaleAngle_eq_cutoff ξ η (mul_pos hlam ht) (mul_pos hlam hs) hc_pos hc_le1 hct1 hcs1,
    fixedScaleAngle_eq_cutoff ξ η ht hs (mul_pos hc_pos hlam) hc_lam_le1
      (by rwa [mul_assoc]) (by rwa [mul_assoc])]
  congr 1
  ext y
  simp only [mem_image, mem_Ioc]
  constructor
  · rintro ⟨θ, ⟨hθ0, hθc⟩, rfl⟩
    refine ⟨θ * lam, ⟨mul_pos hθ0 hlam, mul_le_mul_of_nonneg_right hθc hlam.le⟩, ?_⟩
    rw [mul_assoc, mul_assoc]
  · rintro ⟨θ', ⟨hθ'0, hθ'c⟩, rfl⟩
    refine ⟨θ' / lam, ⟨div_pos hθ'0 hlam, (div_le_iff₀ hlam).2 hθ'c⟩, ?_⟩
    rw [← mul_assoc, div_mul_cancel₀ _ hlam.ne', ← mul_assoc, div_mul_cancel₀ _ hlam.ne']

/-- **Small-scale limit**: in a Busemann concave space,
$\tilde{\angle}(x, \xi(\theta t), \eta(\theta s)) \to \angle_x(\xi(t), \eta(s))$ as
$\theta \to 0^+$. -/
theorem tendsto_comparisonAngle_fixedScaleAngle {X : Type*} [PseudoMetricSpace X]
    [IsBusemannConcaveSpace X] {x : X} (ξ η : UnitGeodesicGerm X x) {t s : ℝ}
    (ht : 0 < t) (hs : 0 < s) :
    Tendsto (fun θ : ℝ ↦ comparisonAngle x (ξ (θ * t)) (η (θ * s))) (𝓝[>] 0)
      (𝓝 (fixedScaleAngle x ξ η t s)) := by
  set c := min 1 (min (ξ.len / t) (η.len / s))
  have hc_pos : 0 < c := lt_min zero_lt_one (lt_min (div_pos ξ.len_pos ht) (div_pos η.len_pos hs))
  have hc_le1 : c ≤ 1 := min_le_left _ _
  have hct : c * t ≤ ξ.len :=
    (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) ht.le).trans
      (div_mul_cancel₀ _ ht.ne').le
  have hcs : c * s ≤ η.len :=
    (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _)) hs.le).trans
      (div_mul_cancel₀ _ hs.ne').le
  rw [fixedScaleAngle_eq_cutoff ξ η ht hs hc_pos hc_le1 hct hcs]
  set f : ℝ → ℝ := fun θ ↦ comparisonAngle x (ξ (θ * t)) (η (θ * s))
  have hne : (f '' Ioc (0 : ℝ) c).Nonempty := ⟨f c, c, ⟨hc_pos, le_rfl⟩, rfl⟩
  have hbdd : BddAbove (f '' Ioc (0 : ℝ) c) :=
    ⟨Real.pi, by rintro _ ⟨_, _, rfl⟩; exact comparisonAngle_le_pi _ _ _⟩
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · obtain ⟨_, ⟨θ₀, hθ₀, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup hne ha
    filter_upwards [mem_of_superset (Ioo_mem_nhdsGT hθ₀.1) Ioo_subset_Ioc_self] with θ hθ
    have hθ_dom : θ ∈ {u : ℝ | 0 < u ∧ u * t ≤ ξ.len ∧ u * s ≤ η.len} :=
      ⟨hθ.1, (mul_le_mul_of_nonneg_right (hθ.2.trans hθ₀.2) ht.le).trans hct,
        (mul_le_mul_of_nonneg_right (hθ.2.trans hθ₀.2) hs.le).trans hcs⟩
    have hθ₀_dom : θ₀ ∈ {u : ℝ | 0 < u ∧ u * t ≤ ξ.len ∧ u * s ≤ η.len} :=
      ⟨hθ₀.1, (mul_le_mul_of_nonneg_right hθ₀.2 ht.le).trans hct,
        (mul_le_mul_of_nonneg_right hθ₀.2 hs.le).trans hcs⟩
    exact hlt.trans_le (antitoneOn_comparisonAngle_mul ξ η ht hs hθ_dom hθ₀_dom hθ.2)
  · filter_upwards [mem_of_superset (Ioo_mem_nhdsGT hc_pos) Ioo_subset_Ioc_self] with θ hθ
    exact (le_csSup hbdd ⟨θ, hθ, rfl⟩).trans_lt hb

/-! ### Kell Lemma 2.22: Open-Set Hausdorff Dimension and Measure Transfer -/

section KellDimension

private lemma exists_antilipschitzWith_mapsTo_of_isBounded_isOpen {X : Type*} [MetricSpace X]
    [IsBusemannConcaveSpace X] {U V : Set X} (hU_bdd : Bornology.IsBounded U)
    (hV_ne : V.Nonempty) (hV_open : IsOpen V) :
    ∃ (K : ℝ≥0) (φ : U → X), 0 < K ∧ AntilipschitzWith K φ ∧ range φ ⊆ V := by
  obtain ⟨v, hv⟩ := hV_ne
  obtain ⟨r, hr_pos, hr_sub⟩ := isOpen_iff.1 hV_open v hv
  obtain ⟨C, hC⟩ := hU_bdd.subset_closedBall v
  set R : ℝ := max C 1 + 1
  have hR_pos : 0 < R := by positivity
  set t : ℝ := min 1 (r / (2 * R))
  have ht_pos : 0 < t := lt_min zero_lt_one (div_pos hr_pos (by positivity))
  have ht_le1 : t ≤ 1 := min_le_left _ _
  have htR : t * R < r := by
    have hle : t ≤ r / (2 * R) := min_le_right _ _
    have hmul : t * R ≤ (r / (2 * R)) * R := mul_le_mul_of_nonneg_right hle hR_pos.le
    rw [show (r / (2 * R)) * R = r / 2 by field_simp [hR_pos.ne']] at hmul
    linarith
  choose γ hγ using fun u : U ↦ TauCeti.IsGeodesicSpace.exists_isGeodesicSegment v u.1
  let φ : U → X := fun u ↦ γ u t
  let K : ℝ≥0 := ⟨t⁻¹, (inv_pos.2 ht_pos).le⟩
  refine ⟨K, φ, inv_pos.2 ht_pos, ?_, ?_⟩
  · refine AntilipschitzWith.of_le_mul_dist fun u₁ u₂ ↦ ?_
    change dist u₁.1 u₂.1 ≤ t⁻¹ * dist (γ u₁ t) (γ u₂ t)
    exact IsBusemannConcaveSpace.dist_le_div_mul_dist (hγ u₁) (hγ u₂) ⟨ht_pos, ht_le1⟩
  · rintro _ ⟨u, rfl⟩
    refine hr_sub ?_
    rw [mem_ball, dist_comm, (hγ u).dist_source_apply ⟨ht_pos.le, ht_le1⟩]
    have hdist_u : dist v u.1 < R := by
      have huC : dist u.1 v ≤ C := mem_closedBall.1 (hC u.2)
      rw [dist_comm] at huC
      exact huC.trans_lt (lt_add_of_le_of_pos (le_max_left _ _) zero_lt_one)
    exact (mul_lt_mul_of_pos_left hdist_u ht_pos).trans htR

/-- **Open-set Hausdorff dimension equality**: in a Busemann concave metric space, any two bounded
nonempty open subsets have the same Hausdorff dimension. -/
theorem IsBusemannConcaveSpace.dimH_eq_of_isOpen {X : Type*} [MetricSpace X]
    [IsBusemannConcaveSpace X] {U V : Set X}
    (hU_bdd : Bornology.IsBounded U) (hU_ne : U.Nonempty) (hU_open : IsOpen U)
    (hV_bdd : Bornology.IsBounded V) (hV_ne : V.Nonempty) (hV_open : IsOpen V) :
    dimH U = dimH V := by
  have hle : ∀ {A B : Set X}, Bornology.IsBounded A → B.Nonempty → IsOpen B → dimH A ≤ dimH B := by
    intro A B hA_bdd hB_ne hB_open
    obtain ⟨K, φ, -, hφ, hrange⟩ :=
      exists_antilipschitzWith_mapsTo_of_isBounded_isOpen hA_bdd hB_ne hB_open
    calc
      dimH A = dimH (Subtype.val '' (univ : Set A)) := by simp
      _ = dimH (univ : Set A) := isometry_subtype_coe.dimH_image univ
      _ ≤ dimH (φ '' univ) := hφ.le_dimH_image univ
      _ ≤ dimH B := dimH_mono (by simpa [image_univ] using hrange)
  exact le_antisymm (hle hU_bdd hV_ne hV_open) (hle hV_bdd hU_ne hU_open)

/-- **Global Hausdorff dimension from bounded open sets**: in a separable Busemann concave metric
space, the Hausdorff dimension of the whole space equals the Hausdorff dimension of any bounded
nonempty open subset. -/
theorem IsBusemannConcaveSpace.dimH_univ_eq_of_isOpen {X : Type*} [MetricSpace X]
    [IsBusemannConcaveSpace X] [TopologicalSpace.SeparableSpace X] {U : Set X}
    (hU_bdd : Bornology.IsBounded U) (hU_ne : U.Nonempty) (hU_open : IsOpen U) :
    dimH (univ : Set X) = dimH U := by
  obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense X
  have : Nonempty X := ⟨hU_ne.some⟩
  have hD_ne : D.Nonempty := hD_dense.nonempty
  have huniv_eq : (univ : Set X) = ⋃ x ∈ D, ball x 1 := by
    refine Subset.antisymm (fun y _ ↦ ?_) (subset_univ _)
    obtain ⟨x, hxD, hxy⟩ := Metric.mem_closure_iff.1 (hD_dense y) 1 zero_lt_one
    exact mem_biUnion hxD (by simpa only [mem_ball, dist_comm] using hxy)
  rw [huniv_eq, dimH_bUnion hD_count]
  refine le_antisymm (iSup₂_le fun x _ ↦ ?_) ?_
  · exact (IsBusemannConcaveSpace.dimH_eq_of_isOpen isBounded_ball ⟨x, mem_ball_self zero_lt_one⟩
      isOpen_ball hU_bdd hU_ne hU_open).le
  · obtain ⟨x₀, hx₀⟩ := hD_ne
    exact le_iSup₂_of_le x₀ hx₀ (IsBusemannConcaveSpace.dimH_eq_of_isOpen hU_bdd hU_ne hU_open
      isBounded_ball ⟨x₀, mem_ball_self zero_lt_one⟩ isOpen_ball).le

/-- **Hausdorff measure positivity transfer**: in a Busemann concave metric space, if a bounded
set $U$ has positive $d$-dimensional Hausdorff measure ($d \ge 0$), then every nonempty open set
$V$ has positive $d$-dimensional Hausdorff measure. -/
theorem IsBusemannConcaveSpace.hausdorffMeasure_pos_of_isOpen {X : Type*} [MetricSpace X]
    [IsBusemannConcaveSpace X] [MeasurableSpace X] [BorelSpace X] {U V : Set X}
    (hU_bdd : Bornology.IsBounded U) (hV_ne : V.Nonempty) (hV_open : IsOpen V)
    {d : ℝ} (hd : 0 ≤ d) (hpos : 0 < μH[d] U) :
    0 < μH[d] V := by
  obtain ⟨K, φ, -, hφ, hrange⟩ :=
    exists_antilipschitzWith_mapsTo_of_isBounded_isOpen hU_bdd hV_ne hV_open
  have hU_eq : μH[d] U = μH[d] (univ : Set U) := by
    rw [← isometry_subtype_coe.hausdorffMeasure_image (Or.inl hd) univ]
    simp
  have hle : μH[d] U ≤ (K : ℝ≥0∞) ^ d * μH[d] V := by
    rw [hU_eq]
    calc
      μH[d] (univ : Set U) ≤ (K : ℝ≥0∞) ^ d * μH[d] (φ '' univ) :=
        hφ.le_hausdorffMeasure_image hd univ
      _ ≤ (K : ℝ≥0∞) ^ d * μH[d] V := by
        gcongr
        simpa [image_univ] using hrange
  have hne_zero : μH[d] V ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hle
    exact hpos.not_ge hle
  exact pos_iff_ne_zero.2 hne_zero

/-- Symmetric positivity equivalence for $d$-dimensional Hausdorff measure ($d \ge 0$) across
bounded nonempty open sets in a Busemann concave metric space. -/
theorem IsBusemannConcaveSpace.hausdorffMeasure_pos_iff_of_isOpen {X : Type*} [MetricSpace X]
    [IsBusemannConcaveSpace X] [MeasurableSpace X] [BorelSpace X] {U V : Set X}
    (hU_bdd : Bornology.IsBounded U) (hU_ne : U.Nonempty) (hU_open : IsOpen U)
    (hV_bdd : Bornology.IsBounded V) (hV_ne : V.Nonempty) (hV_open : IsOpen V)
    {d : ℝ} (hd : 0 ≤ d) :
    0 < μH[d] U ↔ 0 < μH[d] V :=
  ⟨IsBusemannConcaveSpace.hausdorffMeasure_pos_of_isOpen hU_bdd hV_ne hV_open hd,
    IsBusemannConcaveSpace.hausdorffMeasure_pos_of_isOpen hV_bdd hU_ne hU_open hd⟩

/-- **Hausdorff measure finiteness transfer**: in a Busemann concave metric space, if a nonempty
open set $U$ has finite $d$-dimensional Hausdorff measure ($d \ge 0$), then every bounded set $V$
has finite $d$-dimensional Hausdorff measure. -/
theorem IsBusemannConcaveSpace.hausdorffMeasure_lt_top_of_isOpen {X : Type*} [MetricSpace X]
    [IsBusemannConcaveSpace X] [MeasurableSpace X] [BorelSpace X] {U V : Set X}
    (hU_ne : U.Nonempty) (hU_open : IsOpen U) (hV_bdd : Bornology.IsBounded V)
    {d : ℝ} (hd : 0 ≤ d) (hlt : μH[d] U < ⊤) :
    μH[d] V < ⊤ := by
  obtain ⟨K, φ, -, hφ, hrange⟩ :=
    exists_antilipschitzWith_mapsTo_of_isBounded_isOpen hV_bdd hU_ne hU_open
  have hV_eq : μH[d] V = μH[d] (univ : Set V) := by
    rw [← isometry_subtype_coe.hausdorffMeasure_image (Or.inl hd) univ]
    simp
  have hle : μH[d] V ≤ (K : ℝ≥0∞) ^ d * μH[d] U := by
    rw [hV_eq]
    calc
      μH[d] (univ : Set V) ≤ (K : ℝ≥0∞) ^ d * μH[d] (φ '' univ) :=
        hφ.le_hausdorffMeasure_image hd univ
      _ ≤ (K : ℝ≥0∞) ^ d * μH[d] U := by
        gcongr
        simpa [image_univ] using hrange
  have hK_lt : (K : ℝ≥0∞) ^ d < ⊤ := ENNReal.rpow_lt_top_of_nonneg hd ENNReal.coe_ne_top
  exact hle.trans_lt (ENNReal.mul_lt_top hK_lt hlt)

/-- Symmetric finiteness equivalence for $d$-dimensional Hausdorff measure ($d \ge 0$) across
bounded nonempty open sets in a Busemann concave metric space. -/
theorem IsBusemannConcaveSpace.hausdorffMeasure_lt_top_iff_of_isOpen {X : Type*} [MetricSpace X]
    [IsBusemannConcaveSpace X] [MeasurableSpace X] [BorelSpace X] {U V : Set X}
    (hU_bdd : Bornology.IsBounded U) (hU_ne : U.Nonempty) (hU_open : IsOpen U)
    (hV_bdd : Bornology.IsBounded V) (hV_ne : V.Nonempty) (hV_open : IsOpen V)
    {d : ℝ} (hd : 0 ≤ d) :
    μH[d] U < ⊤ ↔ μH[d] V < ⊤ :=
  ⟨IsBusemannConcaveSpace.hausdorffMeasure_lt_top_of_isOpen hU_ne hU_open hV_bdd hd,
    IsBusemannConcaveSpace.hausdorffMeasure_lt_top_of_isOpen hV_ne hV_open hU_bdd hd⟩

end KellDimension

end Metric

end
