/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.GeometricFlow.WeakIMCF
public import PaperLib.Geometry.Riemannian.AsymptoticVolume
public import PaperLib.Geometry.Riemannian.FlatRigidity
public import PaperLib.Geometry.Riemannian.SurfaceWillmoreGauss
public import PaperLib.Topology.Separation.Semiregular

import PaperLib.Meta.Megatheorem
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace

/-!
# Ricci-Pinched Three-Manifolds and Weak Inverse Mean Curvature Flow

Geometric bridges, weak inverse mean curvature flow (IMCF) slice and sublevel predicates,
model-space calibrations, hypothesis-sharpness counterexamples, and canonical `megatheorem` pillars
for noncompact Riemannian `3`-manifolds with nonnegative and pinched Ricci curvature (Schoen–Yau
1982, Zhu 1994, Huisken–Ilmanen 2001, Morgan–Tian 2007, Kleiner–Lott 2008, Mondino 2010, Liu 2013,
Agostiniani–Fogagnolo–Mazzieri 2020, Fogagnolo–Mazzieri 2022, Mari–Rigoli–Setti 2022, Lott 2024,
Lee–Topping 2024/2025).

All public declarations live in `namespace PaperLib.Geometry.GeometricFlow`.

## Main definitions

- `IsRegularPrecompactDomain`: nonempty regular-open precompact domain predicate.
- `HasWeakSurfaceGaussBonnet`: weak surface Gauss–Bonnet slice Willmore and Ricci–traceless
  dissipation predicate.
- `IsWeakIMCFWithWillmoreEvolution`: proper Huisken–Ilmanen weak IMCF evolution with connected
  `C^{1, β₀}` regular-open sublevel sets, Willmore monotonicity, and slice Gauss–Bonnet
  dissipation.
- `IsWeakIMCFVolumeSpeed`: exponential area growth, coarea volume speed, and slice mean-curvature
  integrability along weak IMCF.
- `IsIMCFSublevelFakeDistance`: Mari–Rigoli–Setti sublevel fake-distance comparison predicate.

## Main results

- **Regular domains, volume growth, Willmore, and weak IMCF API (standard Lean axioms)**:
  `isRegularPrecompactDomain_def`, `isRegularPrecompactDomain_iff`,
  `IsRegularPrecompactDomain.isRegularOpen`, `IsRegularPrecompactDomain.isOpen`,
  `IsRegularPrecompactDomain.interior_closure_eq`, `IsRegularPrecompactDomain.nonempty`,
  `IsRegularPrecompactDomain.isCompact_closure`, `IsRegularPrecompactDomain.isCompact_frontier`,
  `not_isRegularPrecompactDomain_empty`, `HasPolynomialVolumeGrowth.le_two_of_isRicciNonneg`,
  `HasPolynomialVolumeGrowth.of_point`,
  `hasPolynomialVolumeGrowth_two_of_asymptoticVolumeRatio_pos`,
  `surfaceWillmoreEnergy_eq_integral_subtype`, `hasWeakSurfaceGaussBonnet_def`,
  `hasWeakSurfaceGaussBonnet_iff`, `hasWeakSurfaceGaussBonnet_empty`,
  `isWeakIMCFWithWillmoreEvolution_def`, `isWeakIMCFWithWillmoreEvolution_iff`,
  `not_isWeakIMCFWithWillmoreEvolution_empty`, `isWeakIMCFVolumeSpeed_def`,
  `isWeakIMCFVolumeSpeed_iff`, `not_isWeakIMCFVolumeSpeed_const_empty`,
  `isIMCFSublevelFakeDistance_def`, `isIMCFSublevelFakeDistance_iff`,
  `not_isIMCFSublevelFakeDistance_zero`,
  `IsIMCFSublevelFakeDistance.eventually_area_and_ball_bounds`.
- **Base-case calibrations and hypothesis-sharpness counterexamples (standard Lean axioms)**:
  `isRegularPrecompactDomain_ball_euclideanSpace_three`, `hasWeakSurfaceGaussBonnet_sphere_two`,
  `surfaceWillmoreEnergy_sphere_eq_sixteen_pi_mul_avr_euclideanSpace_three`,
  `sphere_three_ricciPos_not_diffeomorph_euclideanSpace_three`,
  `realProdUnitAddTorus_isRicciPinched_avr_eq_zero`.
- **Canonical `megatheorem` pillars**:
  `zhu_diffeomorph_euclideanSpace_three`, `agostiniani_fogagnolo_mazzieri_willmore_ge`,
  `agostiniani_fogagnolo_mazzieri_willmore_infimum`,
  `mondino_huisken_ilmanen_small_sphere_hull`.
- **Tagged `@[megatheorem_corollary]` consequences**:
  `exists_seq_willmore_tendsto_zero_of_avr_eq_zero`, `positive_avr_small_sphere_hull`.

## References

- R. Schoen and S.-T. Yau, *Complete three dimensional manifolds with positive Ricci curvature and
  scalar curvature*, *Ann. of Math. Stud.* **102** (1982), 209–228.
- S.-H. Zhu, *On open three manifolds of quasi-positive Ricci curvature*,
  *Proc. Amer. Math. Soc.* **120** (1994), no. 2, 569–572.
- G. Huisken and T. Ilmanen, *The inverse mean curvature flow and the Riemannian Penrose
  inequality*, *J. Differential Geom.* **59** (2001), no. 3, 353–437.
- J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, *Clay Math. Monogr.* **3**,
  2007.
- B. Kleiner and J. Lott, *Notes on Perelman's papers*, *Geom. Topol.* **12** (2008), no. 5,
  2587–2855.
- A. Mondino, *Some results about the existence of critical points for the Willmore functional*,
  *Math. Z.* **266** (2010), no. 3, 583–622.
- G. Liu, *3-manifolds with nonnegative Ricci curvature*, *Invent. Math.* **193** (2013), no. 2,
  367–375.
- V. Agostiniani, M. Fogagnolo, and L. Mazzieri, *Sharp geometric inequalities for closed
  hypersurfaces in manifolds with nonnegative Ricci curvature*, *Invent. Math.* **222** (2020),
  no. 3, 1033–1101.
- M. Fogagnolo and L. Mazzieri, *Minimising hulls, $p$-capacity and isoperimetric inequality on
  complete Riemannian manifolds*, *J. Funct. Anal.* **283** (2022), no. 9, 109638.
- L. Mari, M. Rigoli, and A. G. Setti, *On the $1/H$-flow by $p$-Laplace approximation: new
  estimates via fake distances under Ricci lower bounds*, *Amer. J. Math.* **144** (2022), no. 3,
  779–849.
- J. Lott, *On 3-manifolds with pointwise pinched nonnegative Ricci curvature*, *Math. Ann.*
  **388** (2024), no. 3, 2787–2806.
- M.-C. Lee and P. M. Topping, *Three-manifolds with non-negatively pinched Ricci curvature*,
  *J. Differential Geom.* **128** (2024), no. 3, 1167–1189 (and *J. Differential Geom.* **131**
  (2025), 633–651).
-/

public section

open Bundle CovariantDerivative Filter Function InnerProductSpace Manifold MeasureTheory Metric
  Module _root_.Riemannian.Tensor Set TauCeti TauCeti.Manifold TopologicalSpace Topology
open scoped Bundle ContDiff ENNReal EuclideanSpace InnerProductSpace Manifold MeasureTheory NNReal
  RealInnerProductSpace TauCeti Topology

namespace PaperLib.Geometry.GeometricFlow

open PaperLib.Geometry.Riemannian

/-! ### 1. Regular precompact domains, polynomial volume growth, and Willmore helpers -/

section RegularPrecompactDomain

/-- A subset `E_s` of a topological space `M` is a **regular precompact domain** if it is
nonempty, regular open (`TopologicalSpace.IsRegularOpen E_s`, i.e. `interior (closure E_s) = E_s`),
and precompact (`IsCompact (closure E_s)`). -/
def IsRegularPrecompactDomain {M : Type*} [TopologicalSpace M] (E_s : Set M) : Prop :=
  TopologicalSpace.IsRegularOpen E_s ∧ E_s.Nonempty ∧ IsCompact (closure E_s)

/-- Definitional unfolding of `IsRegularPrecompactDomain`. -/
theorem isRegularPrecompactDomain_def {M : Type*} [TopologicalSpace M] (E_s : Set M) :
    IsRegularPrecompactDomain E_s =
      (TopologicalSpace.IsRegularOpen E_s ∧ E_s.Nonempty ∧ IsCompact (closure E_s)) := by
  rfl

/-- Characterization of `IsRegularPrecompactDomain`. -/
@[grind =]
theorem isRegularPrecompactDomain_iff {M : Type*} [TopologicalSpace M] (E_s : Set M) :
    IsRegularPrecompactDomain E_s ↔
      IsOpen E_s ∧ E_s.Nonempty ∧ IsCompact (closure E_s) ∧ interior (closure E_s) = E_s := by
  constructor
  · rintro ⟨hreg, hne, hcomp⟩
    exact ⟨hreg.isOpen, hne, hcomp, hreg.interior_closure⟩
  · rintro ⟨_, hne, hcomp, hreg⟩
    exact ⟨TopologicalSpace.isRegularOpen_iff.mpr hreg, hne, hcomp⟩

/-- Every regular precompact domain is regular open (`TopologicalSpace.IsRegularOpen`). -/
theorem IsRegularPrecompactDomain.isRegularOpen {M : Type*} [TopologicalSpace M] {E_s : Set M}
    (h : IsRegularPrecompactDomain E_s) : TopologicalSpace.IsRegularOpen E_s :=
  h.1

/-- Every regular precompact domain is open. -/
theorem IsRegularPrecompactDomain.isOpen {M : Type*} [TopologicalSpace M] {E_s : Set M}
    (h : IsRegularPrecompactDomain E_s) : IsOpen E_s :=
  h.1.isOpen

/-- Every regular precompact domain satisfies `interior (closure E_s) = E_s`. -/
theorem IsRegularPrecompactDomain.interior_closure_eq {M : Type*} [TopologicalSpace M] {E_s : Set M}
    (h : IsRegularPrecompactDomain E_s) : interior (closure E_s) = E_s :=
  h.1.interior_closure

/-- Every regular precompact domain is nonempty. -/
theorem IsRegularPrecompactDomain.nonempty {M : Type*} [TopologicalSpace M] {E_s : Set M}
    (h : IsRegularPrecompactDomain E_s) : E_s.Nonempty :=
  h.2.1

/-- The closure of a regular precompact domain is compact. -/
theorem IsRegularPrecompactDomain.isCompact_closure {M : Type*} [TopologicalSpace M] {E_s : Set M}
    (h : IsRegularPrecompactDomain E_s) : IsCompact (closure E_s) :=
  h.2.2

/-- The topological frontier of a regular precompact domain is compact. -/
theorem IsRegularPrecompactDomain.isCompact_frontier {M : Type*} [TopologicalSpace M] {E_s : Set M}
    (h : IsRegularPrecompactDomain E_s) : IsCompact (frontier E_s) :=
  h.2.2.of_isClosed_subset isClosed_frontier frontier_subset_closure

/-- The empty set is never a regular precompact domain. -/
@[simp]
theorem not_isRegularPrecompactDomain_empty {M : Type*} [TopologicalSpace M] :
    ¬ IsRegularPrecompactDomain (∅ : Set M) :=
  fun h ↦ Set.not_nonempty_empty h.2.1

end RegularPrecompactDomain

section Helpers

/-- On a complete boundaryless smooth Riemannian `3`-manifold with `IsRicciNonneg`, polynomial
volume growth of order `1 + α` forces `α ≤ 2`. -/
theorem HasPolynomialVolumeGrowth.le_two_of_isRicciNonneg
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M] [CompleteSpace M]
    (hdim : Module.finrank ℝ E = 3) (hRic : IsRicciNonneg I M)
    {p : M} {α L : ℝ} (hgrowth : HasPolynomialVolumeGrowth I M p α L) :
    α ≤ 2 :=
  hgrowth.le_two hdim (fun x w ↦ (isRicciNonneg_iff.mp hRic) x w)

/-- **Basepoint invariance of polynomial volume growth**: on a complete boundaryless smooth
Riemannian manifold, if `Vol_g(B_r(p)) / r ^ (1 + α) → L > 0` as `r → ∞` for some `p : M`, then the
same asymptotic limit holds with the same exponent `1 + α` and constant `L` around every point
`q : M`. -/
theorem HasPolynomialVolumeGrowth.of_point
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M] [CompleteSpace M]
    {p : M} {α L : ℝ} (hgrowth : HasPolynomialVolumeGrowth I M p α L) (q : M) :
    HasPolynomialVolumeGrowth I M q α L := by
  have _ : ProperSpace M := properSpace_of_completeSpace I
  set D : ℝ := dist p q
  have hD_nn : 0 ≤ D := dist_nonneg
  refine (hasPolynomialVolumeGrowth_iff I M q α L).mpr ⟨hgrowth.pos, ?_⟩
  have hshift_sub : Tendsto (fun r : ℝ ↦ r - D) atTop atTop :=
    tendsto_atTop_add_const_right atTop (-D) tendsto_id
  have hshift_add : Tendsto (fun r : ℝ ↦ r + D) atTop atTop :=
    tendsto_atTop_add_const_right atTop D tendsto_id
  have hrat_sub : Tendsto (fun r : ℝ ↦ ((r - D) / r) ^ (1 + α)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun r : ℝ ↦ 1 - D / r) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_id)
    have h2 : Tendsto (fun r : ℝ ↦ (r - D) / r) atTop (𝓝 1) := by
      refine (sub_zero (1 : ℝ) ▸ h1).congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
      rw [sub_div, div_self hr.ne']
    simpa only [Function.comp_def, Real.one_rpow] using
      (Real.continuousAt_rpow_const 1 (1 + α) (Or.inl one_ne_zero)).tendsto.comp h2
  have hrat_add : Tendsto (fun r : ℝ ↦ ((r + D) / r) ^ (1 + α)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun r : ℝ ↦ 1 + D / r) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)
    have h2 : Tendsto (fun r : ℝ ↦ (r + D) / r) atTop (𝓝 1) := by
      refine (add_zero (1 : ℝ) ▸ h1).congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
      rw [add_div, div_self hr.ne']
    simpa only [Function.comp_def, Real.one_rpow] using
      (Real.continuousAt_rpow_const 1 (1 + α) (Or.inl one_ne_zero)).tendsto.comp h2
  have hlo : Tendsto (fun r : ℝ ↦
      ((TauCeti.riemannianVolume I M (Metric.ball p (r - D))).toReal / (r - D) ^ (1 + α)) *
        ((r - D) / r) ^ (1 + α)) atTop (𝓝 L) := by
    simpa only [Function.comp_def, mul_one] using (hgrowth.tendsto.comp hshift_sub).mul hrat_sub
  have hhi : Tendsto (fun r : ℝ ↦
      ((TauCeti.riemannianVolume I M (Metric.ball p (r + D))).toReal / (r + D) ^ (1 + α)) *
        ((r + D) / r) ^ (1 + α)) atTop (𝓝 L) := by
    simpa only [Function.comp_def, mul_one] using (hgrowth.tendsto.comp hshift_add).mul hrat_add
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [eventually_gt_atTop D] with r hr
    have hrD : 0 < r - D := sub_pos.mpr hr
    have hr0 : 0 < r := hD_nn.trans_lt hr
    have hsub : Metric.ball p (r - D) ⊆ Metric.ball q r := fun x hx ↦ by
      rw [Metric.mem_ball] at hx ⊢
      linarith [dist_triangle x p q]
    have hvol : (TauCeti.riemannianVolume I M (Metric.ball p (r - D))).toReal ≤
        (TauCeti.riemannianVolume I M (Metric.ball q r)).toReal :=
      ENNReal.toReal_mono measure_ball_lt_top.ne (measure_mono hsub)
    have hpow_pos : 0 < (r - D) ^ (1 + α) := Real.rpow_pos_of_pos hrD (1 + α)
    have hrpow_pos : 0 < r ^ (1 + α) := Real.rpow_pos_of_pos hr0 (1 + α)
    rw [Real.div_rpow hrD.le hr0.le, div_mul_div_cancel₀ hpow_pos.ne']
    exact div_le_div_of_nonneg_right hvol hrpow_pos.le
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr0
    have hrD : 0 < r + D := by linarith
    have hsub : Metric.ball q r ⊆ Metric.ball p (r + D) := fun x hx ↦ by
      rw [Metric.mem_ball] at hx ⊢
      have htri : dist x p ≤ dist x q + dist q p := dist_triangle x q p
      rw [dist_comm q p] at htri
      linarith
    have hvol : (TauCeti.riemannianVolume I M (Metric.ball q r)).toReal ≤
        (TauCeti.riemannianVolume I M (Metric.ball p (r + D))).toReal :=
      ENNReal.toReal_mono measure_ball_lt_top.ne (measure_mono hsub)
    have hpow_pos : 0 < (r + D) ^ (1 + α) := Real.rpow_pos_of_pos hrD (1 + α)
    have hrpow_pos : 0 < r ^ (1 + α) := Real.rpow_pos_of_pos hr0 (1 + α)
    rw [Real.div_rpow hrD.le hr0.le, div_mul_div_cancel₀ hpow_pos.ne']
    exact div_le_div_of_nonneg_right hvol hrpow_pos.le

/-- **Positive asymptotic volume ratio implies cubic polynomial volume growth (`α = 2`)**: on a
complete boundaryless smooth Riemannian `3`-manifold with `IsRicciNonneg I M` and
`asymptoticVolumeRatio I M ≠ 0` (equivalently `0 < asymptoticVolumeRatio I M`), geodesic balls
around any `p : M` satisfy
`HasPolynomialVolumeGrowth I M p 2 (4 * Real.pi / 3 * asymptoticVolumeRatio I M)`. -/
theorem hasPolynomialVolumeGrowth_two_of_asymptoticVolumeRatio_pos
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M] [CompleteSpace M] [Nonempty M]
    (hdim : Module.finrank ℝ E = 3) (hRic : IsRicciNonneg I M)
    (havr : asymptoticVolumeRatio I M ≠ 0) (p : M) :
    HasPolynomialVolumeGrowth I M p 2 (4 * Real.pi / 3 * asymptoticVolumeRatio I M) := by
  have havr_pos : 0 < asymptoticVolumeRatio I M :=
    lt_of_le_of_ne' (asymptoticVolumeRatio_nonneg I M) havr
  refine (hasPolynomialVolumeGrowth_iff I M p 2
    (4 * Real.pi / 3 * asymptoticVolumeRatio I M)).mpr ⟨by positivity, ?_⟩
  have ht := tendsto_three_div_four_pi_mul_ballVolume_div_cube hdim
    (fun x w ↦ (isRicciNonneg_iff.mp hRic) x w) p
  refine (ht.const_mul (4 * Real.pi / 3)).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  have hpow : r ^ (1 + (2 : ℝ)) = r ^ 3 := by
    rw [show (1 : ℝ) + 2 = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [hpow]
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hr3 : r ^ 3 ≠ 0 := pow_ne_zero 3 hr.ne'
  field_simp [hpi, hr3]

/-- Intrinsic Willmore energy of a measurable set `S` expressed as an integral over the subtype
`↑S` with respect to the comapped Riemannian surface measure. -/
theorem surfaceWillmoreEnergy_eq_integral_subtype
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [T3Space M] [PreconnectedSpace M]
    [IsManifold I 1 M] [MeasurableSpace M] [BorelSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {S : Set M} (hS : MeasurableSet S) (Hvec : ∀ x : M, TangentSpace I x) :
    surfaceWillmoreEnergy I M S Hvec =
      ∫ x : ↑S, ‖Hvec x.1‖ ^ 2 ∂((riemannianSurfaceMeasure I M).comap Subtype.val) := by
  rw [surfaceWillmoreEnergy_def, MeasureTheory.integral_subtype_comap hS (fun x ↦ ‖Hvec x‖ ^ 2)]

end Helpers

/-! ### 2. Weak IMCF slice, evolution, volume-speed, and fake-distance predicates -/

section WeakIMCFSliceAndEvolution

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [T3Space M] [PreconnectedSpace M]
  [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- Weak surface Gauss–Bonnet slice identity along a connected $W^{2,2} \cap C^{1,\beta}$ closed
hypersurface `S ⊆ M` with weak mean curvature `Hvec`, Willmore energy `W_val`, and dissipation
bound `D_val`: there exist a unit vector field `ν_s`, nonnegative traceless second fundamental form
density `tr_s`, and genus `g_s : ℕ` satisfying the integrated Willmore–Gauss–Bonnet formula and the
monotonicity-rate inequality `2 ∫ (Ric(ν_s, ν_s) + tr_s) ≤ D_val`. -/
def HasWeakSurfaceGaussBonnet (S : Set M) (Hvec : ∀ x : M, TangentSpace I x)
    (W_val D_val : ℝ) : Prop :=
  let μ_s : Measure ↑S := (riemannianSurfaceMeasure I M).comap Subtype.val
  ∃ (ν_s : ∀ x : ↑S, TangentSpace I x.1) (tr_s : ↑S → ℝ) (g_s : ℕ),
    (∀ x, ‖ν_s x‖ = 1) ∧
    Integrable (fun x ↦ (leviCivitaConnection I M).ricciTensor x.1 (ν_s x) (ν_s x)) μ_s ∧
    Integrable tr_s μ_s ∧
    Integrable (fun x ↦ (leviCivitaConnection I M).scalarCurvature x.1) μ_s ∧
    (∀ x, 0 ≤ tr_s x) ∧
    W_val = ∫ x : ↑S, ‖Hvec x.1‖ ^ 2 ∂μ_s ∧
    2 * ∫ x, ((leviCivitaConnection I M).ricciTensor x.1 (ν_s x) (ν_s x) + tr_s x) ∂μ_s ≤ D_val ∧
    ∫ x : ↑S, ‖Hvec x.1‖ ^ 2 ∂μ_s =
      8 * Real.pi * (2 - 2 * (g_s : ℝ)) + 2 * ∫ x, tr_s x ∂μ_s +
        ∫ x, (4 * (leviCivitaConnection I M).ricciTensor x.1 (ν_s x) (ν_s x) -
          2 * (leviCivitaConnection I M).scalarCurvature x.1) ∂μ_s

/-- Definitional unfolding of `HasWeakSurfaceGaussBonnet`. -/
theorem hasWeakSurfaceGaussBonnet_def (S : Set M) (Hvec : ∀ x : M, TangentSpace I x)
    (W_val D_val : ℝ) :
    HasWeakSurfaceGaussBonnet I M S Hvec W_val D_val =
      (let μ_s : Measure ↑S := (riemannianSurfaceMeasure I M).comap Subtype.val
       ∃ (ν_s : ∀ x : ↑S, TangentSpace I x.1) (tr_s : ↑S → ℝ) (g_s : ℕ),
         (∀ x, ‖ν_s x‖ = 1) ∧
         Integrable (fun x ↦ (leviCivitaConnection I M).ricciTensor x.1 (ν_s x) (ν_s x)) μ_s ∧
         Integrable tr_s μ_s ∧
         Integrable (fun x ↦ (leviCivitaConnection I M).scalarCurvature x.1) μ_s ∧
         (∀ x, 0 ≤ tr_s x) ∧
         W_val = ∫ x : ↑S, ‖Hvec x.1‖ ^ 2 ∂μ_s ∧
         2 * ∫ x, ((leviCivitaConnection I M).ricciTensor x.1 (ν_s x) (ν_s x) + tr_s x) ∂μ_s ≤
           D_val ∧
         ∫ x : ↑S, ‖Hvec x.1‖ ^ 2 ∂μ_s =
           8 * Real.pi * (2 - 2 * (g_s : ℝ)) + 2 * ∫ x, tr_s x ∂μ_s +
             ∫ x, (4 * (leviCivitaConnection I M).ricciTensor x.1 (ν_s x) (ν_s x) -
               2 * (leviCivitaConnection I M).scalarCurvature x.1) ∂μ_s) := by
  rfl

/-- Characterization of `HasWeakSurfaceGaussBonnet`. -/
@[grind =]
theorem hasWeakSurfaceGaussBonnet_iff (S : Set M) (Hvec : ∀ x : M, TangentSpace I x)
    (W_val D_val : ℝ) :
    HasWeakSurfaceGaussBonnet I M S Hvec W_val D_val ↔
      let μ_s : Measure ↑S := (riemannianSurfaceMeasure I M).comap Subtype.val
      ∃ (ν_s : ∀ x : ↑S, TangentSpace I x.1) (tr_s : ↑S → ℝ) (g_s : ℕ),
        (∀ x, ‖ν_s x‖ = 1) ∧
        Integrable (fun x ↦ (leviCivitaConnection I M).ricciTensor x.1 (ν_s x) (ν_s x)) μ_s ∧
        Integrable tr_s μ_s ∧
        Integrable (fun x ↦ (leviCivitaConnection I M).scalarCurvature x.1) μ_s ∧
        (∀ x, 0 ≤ tr_s x) ∧
        W_val = ∫ x : ↑S, ‖Hvec x.1‖ ^ 2 ∂μ_s ∧
        2 * ∫ x, ((leviCivitaConnection I M).ricciTensor x.1 (ν_s x) (ν_s x) + tr_s x) ∂μ_s ≤
          D_val ∧
        ∫ x : ↑S, ‖Hvec x.1‖ ^ 2 ∂μ_s =
          8 * Real.pi * (2 - 2 * (g_s : ℝ)) + 2 * ∫ x, tr_s x ∂μ_s +
            ∫ x, (4 * (leviCivitaConnection I M).ricciTensor x.1 (ν_s x) (ν_s x) -
              2 * (leviCivitaConnection I M).scalarCurvature x.1) ∂μ_s :=
  Iff.rfl

/-- Characterization of `HasWeakSurfaceGaussBonnet` on the empty set `∅`. -/
@[simp]
theorem hasWeakSurfaceGaussBonnet_empty (Hvec : ∀ x : M, TangentSpace I x)
    (W_val D_val : ℝ) :
    HasWeakSurfaceGaussBonnet I M ∅ Hvec W_val D_val ↔ W_val = 0 ∧ 0 ≤ D_val := by
  have hμ : ((riemannianSurfaceMeasure I M).comap Subtype.val : Measure ↑(∅ : Set M)) = 0 :=
    Measure.eq_zero_of_isEmpty _
  rw [hasWeakSurfaceGaussBonnet_iff, hμ]
  constructor
  · rintro ⟨_, _, _, _, _, _, _, _, hW, hD, _⟩
    refine ⟨?_, ?_⟩
    · simp only [integral_zero_measure] at hW; exact hW
    · simp only [integral_zero_measure, mul_zero] at hD; exact hD
  · rintro ⟨rfl, hD⟩
    refine ⟨fun x ↦ False.elim x.2, fun _ ↦ 0, 1, fun x ↦ False.elim x.2,
      integrable_zero_measure, integrable_zero_measure, integrable_zero_measure,
      fun _ ↦ le_rfl, by simp, by simpa using hD, ?_⟩
    simp

section Evolution

variable [LindelofSpace M]

/-- Proper Huisken–Ilmanen weak IMCF evolution `(u, E_t, Hvec_t, W, D)` starting from `E₀` with
connected `C^{1, β₀}` regular-open sublevel sets `E_t t = {x | u x < t}`, Willmore monotonicity,
and slice Gauss–Bonnet dissipation. -/
def IsWeakIMCFWithWillmoreEvolution (β₀ : ℝ) (E₀ : Set M) (Hvec₀ : ∀ x : M, TangentSpace I x)
    (u : M → ℝ) (E_t : ℝ → Set M) (Hvec_t : ℝ → ∀ x : M, TangentSpace I x)
    (W D : ℝ → ℝ) : Prop :=
  IsWeakIMCFSolution I M E₀ u ∧
  Tendsto u (cocompact M) atTop ∧
  (∀ t ≥ 0, E_t t = {x : M | u x < t}) ∧
  (∀ t ≥ 0, (E_t t).Nonempty) ∧
  (∀ t ≥ 0, interior (closure (E_t t)) = E_t t) ∧
  (∀ t ≥ 0, 0 < riemannianSurfaceArea I M (frontier (E_t t))) ∧
  (∀ t ≥ 0, IsOutwardMinimizingSet I M (E_t t)) ∧
  (∀ t ≥ 0, MeasurableSet (E_t t)) ∧
  (∀ t ≥ 0, IsConnected (frontier (E_t t))) ∧
  (∀ t ≥ 0, IsCompactC1AlphaHypersurface I β₀ (frontier (E_t t))) ∧
  (∀ t ≥ 0, HasWeakMeanCurvatureVector I M (frontier (E_t t)) (Hvec_t t)) ∧
  (∀ t ≥ 0, W t = surfaceWillmoreEnergy I M (frontier (E_t t)) (Hvec_t t)) ∧
  AntitoneOn W (Set.Ici 0) ∧
  W 0 ≤ surfaceWillmoreEnergy I M (frontier E₀) Hvec₀ ∧
  (∀ t ≥ 0, IntervalIntegrable D volume 0 t) ∧
  (∀ t₁ t₂, 0 ≤ t₁ → t₁ ≤ t₂ → W t₂ + ∫ s in t₁..t₂, D s ≤ W t₁) ∧
  (∀ s ≥ 0, HasWeakSurfaceGaussBonnet I M (frontier (E_t s)) (Hvec_t s) (W s) (D s))

/-- Definitional unfolding of `IsWeakIMCFWithWillmoreEvolution`. -/
theorem isWeakIMCFWithWillmoreEvolution_def (β₀ : ℝ) (E₀ : Set M)
    (Hvec₀ : ∀ x : M, TangentSpace I x) (u : M → ℝ) (E_t : ℝ → Set M)
    (Hvec_t : ℝ → ∀ x : M, TangentSpace I x) (W D : ℝ → ℝ) :
    IsWeakIMCFWithWillmoreEvolution I M β₀ E₀ Hvec₀ u E_t Hvec_t W D =
      (IsWeakIMCFSolution I M E₀ u ∧
       Tendsto u (cocompact M) atTop ∧
       (∀ t ≥ 0, E_t t = {x : M | u x < t}) ∧
       (∀ t ≥ 0, (E_t t).Nonempty) ∧
       (∀ t ≥ 0, interior (closure (E_t t)) = E_t t) ∧
       (∀ t ≥ 0, 0 < riemannianSurfaceArea I M (frontier (E_t t))) ∧
       (∀ t ≥ 0, IsOutwardMinimizingSet I M (E_t t)) ∧
       (∀ t ≥ 0, MeasurableSet (E_t t)) ∧
       (∀ t ≥ 0, IsConnected (frontier (E_t t))) ∧
       (∀ t ≥ 0, IsCompactC1AlphaHypersurface I β₀ (frontier (E_t t))) ∧
       (∀ t ≥ 0, HasWeakMeanCurvatureVector I M (frontier (E_t t)) (Hvec_t t)) ∧
       (∀ t ≥ 0, W t = surfaceWillmoreEnergy I M (frontier (E_t t)) (Hvec_t t)) ∧
       AntitoneOn W (Set.Ici 0) ∧
       W 0 ≤ surfaceWillmoreEnergy I M (frontier E₀) Hvec₀ ∧
       (∀ t ≥ 0, IntervalIntegrable D volume 0 t) ∧
       (∀ t₁ t₂, 0 ≤ t₁ → t₁ ≤ t₂ → W t₂ + ∫ s in t₁..t₂, D s ≤ W t₁) ∧
       (∀ s ≥ 0, HasWeakSurfaceGaussBonnet I M (frontier (E_t s)) (Hvec_t s) (W s) (D s))) := by
  rfl

/-- Characterization of `IsWeakIMCFWithWillmoreEvolution`. -/
@[grind =]
theorem isWeakIMCFWithWillmoreEvolution_iff (β₀ : ℝ) (E₀ : Set M)
    (Hvec₀ : ∀ x : M, TangentSpace I x) (u : M → ℝ) (E_t : ℝ → Set M)
    (Hvec_t : ℝ → ∀ x : M, TangentSpace I x) (W D : ℝ → ℝ) :
    IsWeakIMCFWithWillmoreEvolution I M β₀ E₀ Hvec₀ u E_t Hvec_t W D ↔
      IsWeakIMCFSolution I M E₀ u ∧
      Tendsto u (cocompact M) atTop ∧
      (∀ t ≥ 0, E_t t = {x : M | u x < t}) ∧
      (∀ t ≥ 0, (E_t t).Nonempty) ∧
      (∀ t ≥ 0, interior (closure (E_t t)) = E_t t) ∧
      (∀ t ≥ 0, 0 < riemannianSurfaceArea I M (frontier (E_t t))) ∧
      (∀ t ≥ 0, IsOutwardMinimizingSet I M (E_t t)) ∧
      (∀ t ≥ 0, MeasurableSet (E_t t)) ∧
      (∀ t ≥ 0, IsConnected (frontier (E_t t))) ∧
      (∀ t ≥ 0, IsCompactC1AlphaHypersurface I β₀ (frontier (E_t t))) ∧
      (∀ t ≥ 0, HasWeakMeanCurvatureVector I M (frontier (E_t t)) (Hvec_t t)) ∧
      (∀ t ≥ 0, W t = surfaceWillmoreEnergy I M (frontier (E_t t)) (Hvec_t t)) ∧
      AntitoneOn W (Set.Ici 0) ∧
      W 0 ≤ surfaceWillmoreEnergy I M (frontier E₀) Hvec₀ ∧
      (∀ t ≥ 0, IntervalIntegrable D volume 0 t) ∧
      (∀ t₁ t₂, 0 ≤ t₁ → t₁ ≤ t₂ → W t₂ + ∫ s in t₁..t₂, D s ≤ W t₁) ∧
      (∀ s ≥ 0, HasWeakSurfaceGaussBonnet I M (frontier (E_t s)) (Hvec_t s) (W s) (D s)) :=
  Iff.rfl

/-- No weak IMCF Willmore evolution starts from the empty initial domain `E₀ = ∅`. -/
@[simp]
theorem not_isWeakIMCFWithWillmoreEvolution_empty (β₀ : ℝ)
    (Hvec₀ : ∀ x : M, TangentSpace I x) (u : M → ℝ) (E_t : ℝ → Set M)
    (Hvec_t : ℝ → ∀ x : M, TangentSpace I x) (W D : ℝ → ℝ) :
    ¬ IsWeakIMCFWithWillmoreEvolution I M β₀ ∅ Hvec₀ u E_t Hvec_t W D := by
  rintro ⟨hu_sol, -, hEt_eq, hEt_ne, -⟩
  have hu0 : {x : M | u x < 0} = ∅ := ((isWeakIMCFSolution_iff I M ∅ u).mp hu_sol).2.1
  obtain ⟨x, hx⟩ := hEt_ne 0 le_rfl
  rw [hEt_eq 0 le_rfl, hu0] at hx
  exact hx

end Evolution

end WeakIMCFSliceAndEvolution

section WeakIMCFVolumeSpeedSection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [T3Space M] [PreconnectedSpace M]
  [IsManifold I 1 M] [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- Exponential area growth, coarea volume speed, and slice mean-curvature integrability along a
weak IMCF evolution `(E_t, Hvec_t, W, B)`. -/
def IsWeakIMCFVolumeSpeed (E_t : ℝ → Set M) (Hvec_t : ℝ → ∀ x : M, TangentSpace I x)
    (W B : ℝ → ℝ) : Prop :=
  0 < riemannianSurfaceArea I M (frontier (E_t 0)) ∧
  (∀ t ≥ 0, riemannianSurfaceArea I M (frontier (E_t t)) =
    riemannianSurfaceArea I M (frontier (E_t 0)) * Real.exp t) ∧
  (∀ t ≥ 0, riemannianSurfaceArea I M (frontier (E_t t)) = riemannianPerimeter I M (E_t t)) ∧
  (∀ t ≥ 0, IntervalIntegrable B volume 0 t) ∧
  (∀ t ≥ 0, (TauCeti.riemannianVolume I M (E_t 0)).toReal + ∫ s in (0 : ℝ)..t, B s ≤
    (TauCeti.riemannianVolume I M (E_t t)).toReal) ∧
  (∀ᵐ t ∂volume, 0 ≤ t →
    let μ_t : Measure ↑(frontier (E_t t)) := (riemannianSurfaceMeasure I M).comap Subtype.val
    IsFiniteMeasure μ_t ∧
    (μ_t Set.univ).toReal = riemannianSurfaceArea I M (frontier (E_t t)) ∧
    (∀ᵐ x ∂μ_t, 0 < ‖Hvec_t t x.1‖) ∧
    Integrable (fun x : ↑(frontier (E_t t)) ↦ ‖Hvec_t t x.1‖⁻¹) μ_t ∧
    Integrable (fun x : ↑(frontier (E_t t)) ↦ ‖Hvec_t t x.1‖ ^ 2) μ_t ∧
    ∫ x : ↑(frontier (E_t t)), ‖Hvec_t t x.1‖ ^ 2 ∂μ_t ≤ W t ∧
    ∫ x : ↑(frontier (E_t t)), ‖Hvec_t t x.1‖⁻¹ ∂μ_t ≤ B t)

/-- Definitional unfolding of `IsWeakIMCFVolumeSpeed`. -/
theorem isWeakIMCFVolumeSpeed_def (E_t : ℝ → Set M)
    (Hvec_t : ℝ → ∀ x : M, TangentSpace I x) (W B : ℝ → ℝ) :
    IsWeakIMCFVolumeSpeed I M E_t Hvec_t W B =
      (0 < riemannianSurfaceArea I M (frontier (E_t 0)) ∧
       (∀ t ≥ 0, riemannianSurfaceArea I M (frontier (E_t t)) =
         riemannianSurfaceArea I M (frontier (E_t 0)) * Real.exp t) ∧
       (∀ t ≥ 0, riemannianSurfaceArea I M (frontier (E_t t)) = riemannianPerimeter I M (E_t t)) ∧
       (∀ t ≥ 0, IntervalIntegrable B volume 0 t) ∧
       (∀ t ≥ 0, (TauCeti.riemannianVolume I M (E_t 0)).toReal + ∫ s in (0 : ℝ)..t, B s ≤
         (TauCeti.riemannianVolume I M (E_t t)).toReal) ∧
       (∀ᵐ t ∂volume, 0 ≤ t →
         let μ_t : Measure ↑(frontier (E_t t)) := (riemannianSurfaceMeasure I M).comap Subtype.val
         IsFiniteMeasure μ_t ∧
         (μ_t Set.univ).toReal = riemannianSurfaceArea I M (frontier (E_t t)) ∧
         (∀ᵐ x ∂μ_t, 0 < ‖Hvec_t t x.1‖) ∧
         Integrable (fun x : ↑(frontier (E_t t)) ↦ ‖Hvec_t t x.1‖⁻¹) μ_t ∧
         Integrable (fun x : ↑(frontier (E_t t)) ↦ ‖Hvec_t t x.1‖ ^ 2) μ_t ∧
         ∫ x : ↑(frontier (E_t t)), ‖Hvec_t t x.1‖ ^ 2 ∂μ_t ≤ W t ∧
         ∫ x : ↑(frontier (E_t t)), ‖Hvec_t t x.1‖⁻¹ ∂μ_t ≤ B t)) := by
  rfl

/-- Characterization of `IsWeakIMCFVolumeSpeed`. -/
@[grind =]
theorem isWeakIMCFVolumeSpeed_iff (E_t : ℝ → Set M)
    (Hvec_t : ℝ → ∀ x : M, TangentSpace I x) (W B : ℝ → ℝ) :
    IsWeakIMCFVolumeSpeed I M E_t Hvec_t W B ↔
      0 < riemannianSurfaceArea I M (frontier (E_t 0)) ∧
      (∀ t ≥ 0, riemannianSurfaceArea I M (frontier (E_t t)) =
        riemannianSurfaceArea I M (frontier (E_t 0)) * Real.exp t) ∧
      (∀ t ≥ 0, riemannianSurfaceArea I M (frontier (E_t t)) = riemannianPerimeter I M (E_t t)) ∧
      (∀ t ≥ 0, IntervalIntegrable B volume 0 t) ∧
      (∀ t ≥ 0, (TauCeti.riemannianVolume I M (E_t 0)).toReal + ∫ s in (0 : ℝ)..t, B s ≤
        (TauCeti.riemannianVolume I M (E_t t)).toReal) ∧
      (∀ᵐ t ∂volume, 0 ≤ t →
        let μ_t : Measure ↑(frontier (E_t t)) := (riemannianSurfaceMeasure I M).comap Subtype.val
        IsFiniteMeasure μ_t ∧
        (μ_t Set.univ).toReal = riemannianSurfaceArea I M (frontier (E_t t)) ∧
        (∀ᵐ x ∂μ_t, 0 < ‖Hvec_t t x.1‖) ∧
        Integrable (fun x : ↑(frontier (E_t t)) ↦ ‖Hvec_t t x.1‖⁻¹) μ_t ∧
        Integrable (fun x : ↑(frontier (E_t t)) ↦ ‖Hvec_t t x.1‖ ^ 2) μ_t ∧
        ∫ x : ↑(frontier (E_t t)), ‖Hvec_t t x.1‖ ^ 2 ∂μ_t ≤ W t ∧
        ∫ x : ↑(frontier (E_t t)), ‖Hvec_t t x.1‖⁻¹ ∂μ_t ≤ B t) :=
  Iff.rfl

/-- Constant empty level sets `fun _ ↦ ∅` cannot satisfy `IsWeakIMCFVolumeSpeed`. -/
@[simp]
theorem not_isWeakIMCFVolumeSpeed_const_empty (Hvec_t : ℝ → ∀ x : M, TangentSpace I x)
    (W B : ℝ → ℝ) :
    ¬ IsWeakIMCFVolumeSpeed I M (fun _ ↦ ∅) Hvec_t W B := by
  rintro ⟨hpos, -⟩
  simp only [frontier_empty, riemannianSurfaceArea_empty] at hpos
  exact lt_irrefl 0 hpos

end WeakIMCFVolumeSpeedSection

section FakeDistance

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [MetricSpace M] [ChartedSpace H M] [PreconnectedSpace M]
  [IsManifold I 1 M] [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- **Mari–Rigoli–Setti sublevel fake-distance comparison** `(ρ, δ)` centered at `p ∈ M` for a
family of IMCF sublevel domains `E_t` under polynomial volume growth of order `1 + α`: `δ > 0`, `ρ`
is continuous, `{ρ < δ e^{t/2}} ⊆ E_t t ⊆ {ρ ≤ δ⁻¹ e^{t/2}}` for `t ≥ 0`,
`B_r(p) ⊆ {ρ ≤ r} ⊆ B_{δ⁻¹ r^{2/α}}(p)` for `r ≥ 1`, every closed sublevel `{ρ ≤ r}` (`r > 0`) is
outward-minimizing, and `riemannianPerimeter {ρ ≤ r} = 4π r²` for `r ≥ 0`. -/
def IsIMCFSublevelFakeDistance (p : M) (α : ℝ) (E_t : ℝ → Set M) (ρ : M → ℝ) (δ : ℝ) : Prop :=
  0 < δ ∧ Continuous ρ ∧
  (∀ t ≥ 0, {x : M | ρ x < δ * Real.exp (t / 2)} ⊆ E_t t) ∧
  (∀ t ≥ 0, E_t t ⊆ {x : M | ρ x ≤ δ⁻¹ * Real.exp (t / 2)}) ∧
  (∀ r ≥ 1, Metric.ball p r ⊆ {x : M | ρ x ≤ r} ∧
    {x : M | ρ x ≤ r} ⊆ Metric.ball p (δ⁻¹ * r ^ (2 / α))) ∧
  (∀ r > 0, IsCompact (closure {x : M | ρ x ≤ r}) ∧
    (let _ : MetricSpace M := TauCeti.MetricSpace.ofRiemannianMetric I M
     riemannianSurfaceMeasure I M
       (TauCeti.essentialBoundary (TauCeti.riemannianVolume I M) {x : M | ρ x ≤ r}) < ⊤) ∧
    (∀ F : Set M, MeasurableSet F → IsCompact (closure F) →
      (let _ : MetricSpace M := TauCeti.MetricSpace.ofRiemannianMetric I M
       riemannianSurfaceMeasure I M
         (TauCeti.essentialBoundary (TauCeti.riemannianVolume I M) F) < ⊤) →
      {x : M | ρ x ≤ r} ⊆ F →
      riemannianPerimeter I M {x : M | ρ x ≤ r} ≤ riemannianPerimeter I M F)) ∧
  (∀ r ≥ 0, riemannianPerimeter I M {x : M | ρ x ≤ r} = 4 * Real.pi * r ^ 2)

/-- Definitional unfolding of `IsIMCFSublevelFakeDistance`. -/
theorem isIMCFSublevelFakeDistance_def (p : M) (α : ℝ) (E_t : ℝ → Set M) (ρ : M → ℝ) (δ : ℝ) :
    IsIMCFSublevelFakeDistance I M p α E_t ρ δ =
      (0 < δ ∧ Continuous ρ ∧
       (∀ t ≥ 0, {x : M | ρ x < δ * Real.exp (t / 2)} ⊆ E_t t) ∧
       (∀ t ≥ 0, E_t t ⊆ {x : M | ρ x ≤ δ⁻¹ * Real.exp (t / 2)}) ∧
       (∀ r ≥ 1, Metric.ball p r ⊆ {x : M | ρ x ≤ r} ∧
         {x : M | ρ x ≤ r} ⊆ Metric.ball p (δ⁻¹ * r ^ (2 / α))) ∧
       (∀ r > 0, IsCompact (closure {x : M | ρ x ≤ r}) ∧
         (let _ : MetricSpace M := TauCeti.MetricSpace.ofRiemannianMetric I M
          riemannianSurfaceMeasure I M
            (TauCeti.essentialBoundary (TauCeti.riemannianVolume I M) {x : M | ρ x ≤ r}) < ⊤) ∧
         (∀ F : Set M, MeasurableSet F → IsCompact (closure F) →
           (let _ : MetricSpace M := TauCeti.MetricSpace.ofRiemannianMetric I M
            riemannianSurfaceMeasure I M
              (TauCeti.essentialBoundary (TauCeti.riemannianVolume I M) F) < ⊤) →
           {x : M | ρ x ≤ r} ⊆ F →
           riemannianPerimeter I M {x : M | ρ x ≤ r} ≤ riemannianPerimeter I M F)) ∧
       (∀ r ≥ 0, riemannianPerimeter I M {x : M | ρ x ≤ r} = 4 * Real.pi * r ^ 2)) := by
  rfl

/-- Characterization of `IsIMCFSublevelFakeDistance`. -/
@[grind =]
theorem isIMCFSublevelFakeDistance_iff (p : M) (α : ℝ) (E_t : ℝ → Set M) (ρ : M → ℝ) (δ : ℝ) :
    IsIMCFSublevelFakeDistance I M p α E_t ρ δ ↔
      0 < δ ∧ Continuous ρ ∧
      (∀ t ≥ 0, {x : M | ρ x < δ * Real.exp (t / 2)} ⊆ E_t t) ∧
      (∀ t ≥ 0, E_t t ⊆ {x : M | ρ x ≤ δ⁻¹ * Real.exp (t / 2)}) ∧
      (∀ r ≥ 1, Metric.ball p r ⊆ {x : M | ρ x ≤ r} ∧
        {x : M | ρ x ≤ r} ⊆ Metric.ball p (δ⁻¹ * r ^ (2 / α))) ∧
      (∀ r > 0, IsCompact (closure {x : M | ρ x ≤ r}) ∧
        (let _ : MetricSpace M := TauCeti.MetricSpace.ofRiemannianMetric I M
         riemannianSurfaceMeasure I M
           (TauCeti.essentialBoundary (TauCeti.riemannianVolume I M) {x : M | ρ x ≤ r}) < ⊤) ∧
        (∀ F : Set M, MeasurableSet F → IsCompact (closure F) →
          (let _ : MetricSpace M := TauCeti.MetricSpace.ofRiemannianMetric I M
           riemannianSurfaceMeasure I M
             (TauCeti.essentialBoundary (TauCeti.riemannianVolume I M) F) < ⊤) →
          {x : M | ρ x ≤ r} ⊆ F →
          riemannianPerimeter I M {x : M | ρ x ≤ r} ≤ riemannianPerimeter I M F)) ∧
      (∀ r ≥ 0, riemannianPerimeter I M {x : M | ρ x ≤ r} = 4 * Real.pi * r ^ 2) :=
  Iff.rfl

/-- No sublevel fake-distance comparison holds with threshold parameter `δ = 0`. -/
@[simp]
theorem not_isIMCFSublevelFakeDistance_zero (p : M) (α : ℝ) (E_t : ℝ → Set M) (ρ : M → ℝ) :
    ¬ IsIMCFSublevelFakeDistance I M p α E_t ρ 0 :=
  fun h ↦ lt_irrefl 0 ((isIMCFSublevelFakeDistance_iff I M p α E_t ρ 0).mp h).1

variable {I M}

/-- Consequence of `IsIMCFSublevelFakeDistance`: on a proper Riemannian manifold, any
outward-minimizing measurable IMCF family `E_t` whose topological boundary area agrees with its
essential perimeter satisfies `4π δ² e^t ≤ |∂ E_t|` for all `t ≥ 0` and eventually
`Vol_g(E_t) ≤ Vol_g(B(p, δ^{-1 - 2/α} e^{t/α}))`. -/
theorem IsIMCFSublevelFakeDistance.eventually_area_and_ball_bounds
    [ProperSpace M]
    {p : M} {α : ℝ} (hα : 0 < α) {E_t : ℝ → Set M} {ρ : M → ℝ} {δ : ℝ}
    (hfake : IsIMCFSublevelFakeDistance I M p α E_t ρ δ)
    (hEt_out : ∀ t ≥ 0, IsOutwardMinimizingSet I M (E_t t))
    (hEt_meas : ∀ t ≥ 0, MeasurableSet (E_t t))
    (hEt_perim : ∀ t ≥ 0,
      riemannianSurfaceArea I M (frontier (E_t t)) = riemannianPerimeter I M (E_t t)) :
    (∀ t ≥ 0, 4 * Real.pi * δ ^ 2 * Real.exp t ≤ riemannianSurfaceArea I M (frontier (E_t t))) ∧
      (∀ᶠ t in atTop,
        (TauCeti.riemannianVolume I M (E_t t)).toReal ≤
          (TauCeti.riemannianVolume I M
            (Metric.ball p (δ ^ (-1 - 2 / α) * Real.exp (t / α)))).toReal) := by
  obtain ⟨hδ, -, hsub_lt, hsub_le, hball, hout_ρ, hperim_ρ⟩ :=
    (isIMCFSublevelFakeDistance_iff I M p α E_t ρ δ).mp hfake
  refine ⟨fun t ht ↦ ?_, ?_⟩
  · let r' : ℕ → ℝ := fun n ↦ (1 - 1 / ((n : ℝ) + 2)) * (δ * Real.exp (t / 2))
    have hcomp_Et : IsCompact (closure (E_t t)) :=
      ((isOutwardMinimizingSet_iff I M (E_t t)).mp (hEt_out t ht)).2.1
    have hfin_Et :
        (let _ : MetricSpace M := TauCeti.MetricSpace.ofRiemannianMetric I M
         riemannianSurfaceMeasure I M
           (TauCeti.essentialBoundary (TauCeti.riemannianVolume I M) (E_t t)) < ⊤) :=
      ((isOutwardMinimizingSet_iff I M (E_t t)).mp (hEt_out t ht)).2.2.1
    have hle_seq : ∀ n : ℕ, 4 * Real.pi * r' n ^ 2 ≤
        riemannianSurfaceArea I M (frontier (E_t t)) := fun n ↦ by
      have hfac_pos : 0 < 1 - 1 / ((n : ℝ) + 2) := by
        have hn2 : (1 : ℝ) < (n : ℝ) + 2 := by linarith
        rw [sub_pos, div_lt_one (by linarith)]
        exact hn2
      have hfac_lt : 1 - 1 / ((n : ℝ) + 2) < 1 := by
        rw [sub_lt_self_iff]
        positivity
      have hr'_pos : 0 < r' n := mul_pos hfac_pos (mul_pos hδ (Real.exp_pos _))
      have hr'_lt : r' n < δ * Real.exp (t / 2) :=
        mul_lt_of_lt_one_left (mul_pos hδ (Real.exp_pos _)) hfac_lt
      have hsub_n : {x : M | ρ x ≤ r' n} ⊆ E_t t := fun x hx ↦
        hsub_lt t ht (lt_of_le_of_lt hx hr'_lt)
      have hle_perim := (hout_ρ (r' n) hr'_pos).2.2 (E_t t) (hEt_meas t ht) hcomp_Et hfin_Et hsub_n
      rw [hperim_ρ (r' n) hr'_pos.le, ← hEt_perim t ht] at hle_perim
      exact hle_perim
    have hfac_tend : Tendsto (fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 2)) atTop (𝓝 1) := by
      have h0' : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using tendsto_const_nhds.sub h0'
    have hr'_tend : Tendsto r' atTop (𝓝 (δ * Real.exp (t / 2))) := by
      simpa [r'] using hfac_tend.mul_const (δ * Real.exp (t / 2))
    have harea_tend : Tendsto (fun n : ℕ ↦ 4 * Real.pi * r' n ^ 2) atTop
        (𝓝 (4 * Real.pi * δ ^ 2 * Real.exp t)) := by
      have hexp : (δ * Real.exp (t / 2)) ^ 2 = δ ^ 2 * Real.exp t := by
        rw [mul_pow, sq, sq, ← Real.exp_add]
        ring_nf
      have hlim : 4 * Real.pi * (δ * Real.exp (t / 2)) ^ 2 =
          4 * Real.pi * δ ^ 2 * Real.exp t := by
        rw [hexp]; ring
      rw [← hlim]
      exact tendsto_const_nhds.mul (hr'_tend.pow 2)
    exact le_of_tendsto harea_tend (Eventually.of_forall hle_seq)
  · filter_upwards [eventually_ge_atTop (max 0 (2 * Real.log δ))] with t ht
    have ht0 : 0 ≤ t := (le_max_left _ _).trans ht
    have htlog : 2 * Real.log δ ≤ t := (le_max_right _ _).trans ht
    set R_t : ℝ := δ⁻¹ * Real.exp (t / 2)
    have hR_ge : 1 ≤ R_t := by
      have hlog : Real.log δ ≤ t / 2 := by linarith
      have hexp : δ ≤ Real.exp (t / 2) := by
        rw [← Real.exp_log hδ]
        exact Real.exp_le_exp.mpr hlog
      calc (1 : ℝ) = δ⁻¹ * δ := (inv_mul_cancel₀ hδ.ne').symm
        _ ≤ δ⁻¹ * Real.exp (t / 2) := mul_le_mul_of_nonneg_left hexp (inv_nonneg.mpr hδ.le)
    have hEt_ball : E_t t ⊆ Metric.ball p (δ⁻¹ * R_t ^ (2 / α)) :=
      fun x hx ↦ (hball R_t hR_ge).2 (hsub_le t ht0 hx)
    have hrad_eq : δ⁻¹ * R_t ^ (2 / α) = δ ^ (-1 - 2 / α) * Real.exp (t / α) := by
      have hδinv : δ⁻¹ = δ ^ (-1 : ℝ) := (Real.rpow_neg_one δ).symm
      have hexp_pos : 0 < Real.exp (t / 2) := Real.exp_pos _
      rw [show R_t = δ⁻¹ * Real.exp (t / 2) from rfl,
        Real.mul_rpow (inv_nonneg.mpr hδ.le) hexp_pos.le,
        hδinv, ← Real.rpow_mul hδ.le, ← mul_assoc, ← Real.rpow_add hδ,
        ← Real.exp_mul, show t / 2 * (2 / α) = t / α by field_simp [hα.ne']]
      ring_nf
    rw [← hrad_eq]
    exact ENNReal.toReal_mono measure_ball_lt_top.ne (measure_mono hEt_ball)

end FakeDistance

/-! ### 3. Base-case calibrations and hypothesis-sharpness counterexamples -/

section WitnessesAndSharpness

/-- **Base case for `IsRegularPrecompactDomain`**: every Euclidean open ball `B(0, r) ⊂ ℝ³`
(`r > 0`) is nonempty, regular open, and precompact (`closure (B(0, r)) = closedBall 0 r`). -/
theorem isRegularPrecompactDomain_ball_euclideanSpace_three {r : ℝ} (hr : 0 < r) :
    IsRegularPrecompactDomain (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) r) := by
  have hne : (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) r).Nonempty := ⟨0, Metric.mem_ball_self hr⟩
  have hreg : interior (closure (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) r)) =
      Metric.ball 0 r := by
    have hconv := convex_ball (0 : EuclideanSpace ℝ (Fin 3)) r
    simpa [isOpen_ball.interior_eq] using
      hconv.interior_closure_eq_interior_of_nonempty_interior
        (by simpa [isOpen_ball.interior_eq] using hne)
  have hcomp : IsCompact (closure (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) r)) := by
    rw [closure_ball (0 : EuclideanSpace ℝ (Fin 3)) hr.ne']
    exact isCompact_closedBall 0 r
  exact ⟨TopologicalSpace.isRegularOpen_iff.mpr hreg, hne, hcomp⟩

/-- **Base case for `HasWeakSurfaceGaussBonnet`**: on the unit round `2`-sphere
`S² ⊂ ℝ³`, the slice Gauss–Bonnet Willmore identity holds with `W_val = 16π`, `D_val = 0`,
`g_s = 0`, and `tr_s = 0`. -/
theorem hasWeakSurfaceGaussBonnet_sphere_two :
    let S : Set (EuclideanSpace ℝ (Fin 3)) := Metric.sphere 0 1
    let Hvec : ∀ x : EuclideanSpace ℝ (Fin 3), TangentSpace (𝓡 3) x :=
      fun x ↦ (NormedSpace.fromTangentSpace x).symm (euclideanSphereMeanCurvatureVec 1 x)
    HasWeakSurfaceGaussBonnet (𝓡 3) (EuclideanSpace ℝ (Fin 3)) S Hvec (16 * Real.pi) 0 := by
  dsimp only
  let S : Set (EuclideanSpace ℝ (Fin 3)) := Metric.sphere 0 1
  let Hvec : ∀ x : EuclideanSpace ℝ (Fin 3), TangentSpace (𝓡 3) x :=
    fun x ↦ (NormedSpace.fromTangentSpace x).symm (euclideanSphereMeanCurvatureVec 1 x)
  let ν_s : ∀ x : ↑S, TangentSpace (𝓡 3) x.1 :=
    fun x ↦ (NormedSpace.fromTangentSpace x.1).symm x.1
  let μ_s : Measure ↑S :=
    (riemannianSurfaceMeasure (𝓡 3) (EuclideanSpace ℝ (Fin 3))).comap Subtype.val
  have hν_norm : ∀ x : ↑S, ‖ν_s x‖ = 1 := fun x ↦ by
    have hx : x.1 ∈ S := x.2
    have hx1 : ‖x.1‖ = 1 := mem_sphere_zero_iff_norm.mp hx
    have hsq : ‖ν_s x‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq]
      change inner ℝ x.1 x.1 = 1
      rw [real_inner_self_eq_norm_sq, hx1, one_pow]
    nlinarith [norm_nonneg (ν_s x)]
  have hric : ∀ x : ↑S,
      (leviCivitaConnection (𝓡 3) (EuclideanSpace ℝ (Fin 3))).ricciTensor
        x.1 (ν_s x) (ν_s x) = 0 := fun x ↦ by
    have h := (leviCivitaConnection (𝓡 3)
      (EuclideanSpace ℝ (Fin 3))).ricciTensor_eq_zero_of_curvatureTensor_eq_zero x.1
      (curvatureTensor_leviCivitaConnection_model_space x.1)
    rw [h]; simp
  have hsc : ∀ x : ↑S,
      (leviCivitaConnection (𝓡 3) (EuclideanSpace ℝ (Fin 3))).scalarCurvature x.1 = 0 := fun x ↦
    (leviCivitaConnection (𝓡 3)
      (EuclideanSpace ℝ (Fin 3))).scalarCurvature_eq_zero_of_curvatureTensor_eq_zero x.1
      (curvatureTensor_leviCivitaConnection_model_space x.1)
  have hW : (16 * Real.pi : ℝ) = ∫ x : ↑S, ‖Hvec x.1‖ ^ 2 ∂μ_s := by
    have hw := (euclideanExpandingIMCF_properties (r₀ := 1) one_pos).2.1 0 le_rfl
    have hwill := hw.2.2.2.2.1
    simp only [zero_div, Real.exp_zero, mul_one] at hwill
    rw [← hwill]
    exact surfaceWillmoreEnergy_eq_integral_subtype (𝓡 3) (EuclideanSpace ℝ (Fin 3))
      isClosed_sphere.measurableSet Hvec
  refine ⟨ν_s, fun _ ↦ 0, 0, hν_norm, ?_, integrable_zero _ _ _, ?_, fun _ ↦ le_rfl, hW, ?_, ?_⟩
  · have hfn : (fun x : ↑S ↦ (leviCivitaConnection (𝓡 3) (EuclideanSpace ℝ (Fin 3))).ricciTensor
        x.1 (ν_s x) (ν_s x)) = fun _ ↦ 0 := funext hric
    rw [hfn]
    exact integrable_zero _ _ _
  · have hfn : (fun x : ↑S ↦ (leviCivitaConnection (𝓡 3)
        (EuclideanSpace ℝ (Fin 3))).scalarCurvature x.1) = fun _ ↦ 0 := funext hsc
    rw [hfn]
    exact integrable_zero _ _ _
  · simp
  · simp only [hric, hsc, mul_zero, sub_zero, add_zero, integral_zero, Nat.cast_zero]
    rw [← hW]; ring

/-- **Euclidean base case saturating Agostiniani–Fogagnolo–Mazzieri's inequality**: for
every radius `r > 0`, the round sphere `S(0, r) ⊂ ℝ³` has Riemannian surface area `4π r²` and
classical mean curvature vector `euclideanSphereMeanCurvatureVec r` satisfying the exact equality
`surfaceWillmoreEnergy = 16π · AVR(ℝ³) = 16π`. -/
theorem surfaceWillmoreEnergy_sphere_eq_sixteen_pi_mul_avr_euclideanSpace_three {r : ℝ}
    (hr : 0 < r) :
    let Hvec : ∀ x : EuclideanSpace ℝ (Fin 3), TangentSpace (𝓡 3) x :=
      fun x ↦ (NormedSpace.fromTangentSpace x).symm (euclideanSphereMeanCurvatureVec r x)
    riemannianSurfaceArea (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (Metric.sphere 0 r) =
        4 * Real.pi * r ^ 2 ∧
      surfaceWillmoreEnergy (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (Metric.sphere 0 r) Hvec =
        16 * Real.pi * asymptoticVolumeRatio (𝓡 3) (EuclideanSpace ℝ (Fin 3)) := by
  dsimp only
  have hw := (euclideanExpandingIMCF_properties (r₀ := r) hr).2.1 0 le_rfl
  simp only [zero_div, Real.exp_zero, mul_one] at hw
  refine ⟨hw.2.2.1, ?_⟩
  rw [hw.2.2.2.2.1, asymptoticVolumeRatio_euclideanSpace (by decide : 2 ≤ 3), mul_one]

/-- **Sharpness counterexample for noncompactness in `zhu_diffeomorph_euclideanSpace_three`**: the
round unit `3`-sphere `S³ ⊂ ℝ⁴` is compact, connected, complete, boundaryless, has `Ric ≥ 0` and
everywhere strictly positive Ricci curvature, yet is not diffeomorphic to `ℝ³`. -/
theorem sphere_three_ricciPos_not_diffeomorph_euclideanSpace_three :
    CompactSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∧
    ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∧
    IsRicciNonneg (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∧
    (∀ (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
        (v : TangentSpace (𝓡 3) p), v ≠ 0 →
      0 < (leviCivitaConnection (𝓡 3)
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)).ricciTensor p v v) ∧
    ¬ Nonempty (Diffeomorph (𝓡 3) (𝓡 3)
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (EuclideanSpace ℝ (Fin 3)) ∞) := by
  have hfact : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have hcomp : CompactSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
  have hconn : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    TauCeti.connectedSpace_sphere 3
  have hRic_nn : IsRicciNonneg (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    isRicciNonneg_iff.mpr fun p v ↦ by
      rw [TauCeti.ricciTensor_sphere (E := EuclideanSpace ℝ (Fin 4)) (n := 3) p v v,
        real_inner_self_eq_norm_sq]
      positivity
  have hRic_pos : ∀ (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (v : TangentSpace (𝓡 3) p), v ≠ 0 →
      0 < (leviCivitaConnection (𝓡 3)
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)).ricciTensor p v v := by
    intro p v hv
    rw [TauCeti.ricciTensor_sphere (E := EuclideanSpace ℝ (Fin 4)) (n := 3) p v v,
      real_inner_self_eq_norm_sq]
    exact mul_pos (by norm_num) (sq_pos_of_pos (norm_pos_iff.mpr hv))
  refine ⟨hcomp, hconn, hRic_nn, hRic_pos, ?_⟩
  rintro ⟨φ⟩
  have hcompE : CompactSpace (EuclideanSpace ℝ (Fin 3)) := φ.toHomeomorph.compactSpace
  obtain ⟨R, hR⟩ := hcompE.isCompact_univ.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin 3))
  let x : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 (|R| + 1)
  have hx := hR (mem_univ x)
  rw [Metric.mem_closedBall, dist_zero_right] at hx
  have hnx : ‖x‖ = |R| + 1 := by
    have h1 : ‖EuclideanSpace.single (0 : Fin 3) (|R| + 1)‖ = ‖|R| + 1‖ :=
      PiLp.norm_single 2 (fun _ : Fin 3 ↦ ℝ) 0 (|R| + 1)
    rw [show x = EuclideanSpace.single (0 : Fin 3) (|R| + 1) from rfl, h1, Real.norm_eq_abs,
      abs_of_pos (by positivity)]
  linarith [le_abs_self R]

/-- **Flat Ricci-pinched noncompact 3-manifold with zero asymptotic volume ratio**: the flat
cylinder-torus `ℝ × UnitAddTorus (Fin 2)` is complete, connected, noncompact, boundaryless,
`3`-dimensional, and satisfies `IsRicciPinched`, yet has `asymptoticVolumeRatio = 0` because its
Riemann curvature tensor vanishes identically. -/
theorem realProdUnitAddTorus_isRicciPinched_avr_eq_zero :
    let I_cyl := (𝓘(ℝ, ℝ)).prod (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ))
    let M_cyl := TauCeti.WithMetric realProdUnitAddTorusMetric
    CompleteSpace M_cyl ∧
    ConnectedSpace M_cyl ∧
    ¬ CompactSpace M_cyl ∧
    IsRicciPinched I_cyl M_cyl ∧
    asymptoticVolumeRatio I_cyl M_cyl = 0 := by
  intro I_cyl M_cyl
  obtain ⟨hcomp, hconn, hnc, hcurv, havr⟩ := asymptoticVolumeRatio_real_prod_unitAddTorus_eq_zero
  refine ⟨hcomp, hconn, hnc, ?_, havr⟩
  refine isRicciPinched_iff.mpr ⟨1 / 3, isRicciPinchedWith_iff.mpr ?_⟩
  refine ⟨by norm_num, isRicciNonneg_iff.mpr fun x v ↦ ?_, fun x v ↦ ?_⟩
  · rw [ricciTensor_eq_zero_of_curvatureTensor_eq_zero _ x (hcurv x)]
    simp
  · have hric := ricciTensor_eq_zero_of_curvatureTensor_eq_zero _ x (hcurv x)
    have hsc := (leviCivitaConnection I_cyl M_cyl).scalarCurvature_eq_zero_of_ricciTensor_eq_zero
      x hric
    rw [hric, hsc]
    simp

end WitnessesAndSharpness

/-! ### 4. Canonical `megatheorem` pillars for noncompact `Ric ≥ 0` and Ricci-pinched 3-manifolds -/

section ZhuDiffeomorph

/-- **Schoen–Yau–Zhu–Liu diffeomorphism theorem for open `Ric ≥ 0` 3-manifolds**
(Schoen–Yau 1982, *Ann. of Math. Stud.* 102, 209–228; Zhu 1994, *Proc. Amer. Math. Soc.* 120(2),
569–572; Morgan–Tian 2007, *Clay Math. Monogr.* 3; Kleiner–Lott 2008, *Geom. Topol.* 12(5),
2587–2855; Liu 2013, *Invent. Math.* 193(2), 367–375): every complete, connected, noncompact,
smooth boundaryless Riemannian `3`-manifold `(M, g)` with `IsRicciNonneg I M` and strictly positive
Ricci curvature at some point is smoothly diffeomorphic to `ℝ³`. -/
megatheorem zhu_diffeomorph_euclideanSpace_three
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [ConnectedSpace M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M] [CompleteSpace M]
    (hdim : Module.finrank ℝ E = 3)
    (hnc : ¬ CompactSpace M)
    (hRic : IsRicciNonneg I M)
    (hpos : ∃ p : M, ∀ v : TangentSpace I p, v ≠ 0 →
      0 < (leviCivitaConnection I M).ricciTensor p v v) :
    Nonempty (Diffeomorph I (𝓡 3) M (EuclideanSpace ℝ (Fin 3)) ∞)

end ZhuDiffeomorph

section AFMWilmoreGe

/-- **Agostiniani–Fogagnolo–Mazzieri sharp Willmore lower bound**
(Agostiniani–Fogagnolo–Mazzieri 2020, *Invent. Math.* 222(3), 1033–1101, Thm. 1.1 & Rem. 1.3;
Fogagnolo–Mazzieri 2022, *J. Funct. Anal.* 283(9), 109638): on a complete, connected, noncompact,
smooth boundaryless Riemannian `3`-manifold `(M, g)` with `IsRicciNonneg I M`, every compact
embedded `C^{1, β}` hypersurface `S = frontier E_s` bounding a regular precompact domain `E_s`
with positive area and weak mean curvature vector `Hvec` satisfies
`16π · AVR(M, g) ≤ surfaceWillmoreEnergy I M S Hvec`. -/
megatheorem agostiniani_fogagnolo_mazzieri_willmore_ge
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [ConnectedSpace M] [IsManifold I ∞ M]
    [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M] [CompleteSpace M]
    (hdim : Module.finrank ℝ E = 3)
    (hnc : ¬ CompactSpace M)
    (hRic : IsRicciNonneg I M)
    {β : ℝ} {E_s S : Set M} {Hvec : ∀ x : M, TangentSpace I x}
    (hreg : IsRegularPrecompactDomain E_s)
    (hfront : S = frontier E_s)
    (hc1a : IsCompactC1AlphaHypersurface I β S)
    (hSA : 0 < riemannianSurfaceArea I M S)
    (hH : HasWeakMeanCurvatureVector I M S Hvec) :
    16 * Real.pi * asymptoticVolumeRatio I M ≤ surfaceWillmoreEnergy I M S Hvec

end AFMWilmoreGe

section AFMWilmoreInfimum

/-- **Agostiniani–Fogagnolo–Mazzieri sharp Willmore infimum**
(Agostiniani–Fogagnolo–Mazzieri 2020, *Invent. Math.* 222(3), 1033–1101, Thm. 1.1 & Rem. 1.3;
Fogagnolo–Mazzieri 2022, *J. Funct. Anal.* 283(9), 109638): on a complete, connected, noncompact,
smooth boundaryless Riemannian `3`-manifold `(M, g)` with `IsRicciNonneg I M`, for every
`η > 16π · AVR(M, g)` there exists a regular precompact domain `E_s` with smooth (and `C^{1, 1/2}`)
compact boundary `frontier E_s` of positive area attaining
`surfaceWillmoreEnergy I M (frontier E_s) Hvec < η`. -/
megatheorem agostiniani_fogagnolo_mazzieri_willmore_infimum
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [ConnectedSpace M] [IsManifold I ∞ M]
    [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M] [CompleteSpace M]
    (hdim : Module.finrank ℝ E = 3)
    (hnc : ¬ CompactSpace M)
    (hRic : IsRicciNonneg I M) :
    ∀ η : ℝ, 16 * Real.pi * asymptoticVolumeRatio I M < η →
      ∃ (E_s : Set M) (Hvec : ∀ x : M, TangentSpace I x),
        IsRegularPrecompactDomain E_s ∧
        IsCompactSmoothHypersurface I M (frontier E_s) ∧
        IsCompactC1AlphaHypersurface I (1 / 2) (frontier E_s) ∧
        0 < riemannianSurfaceArea I M (frontier E_s) ∧
        HasWeakMeanCurvatureVector I M (frontier E_s) Hvec ∧
        surfaceWillmoreEnergy I M (frontier E_s) Hvec < η

end AFMWilmoreInfimum

section MondinoHull

/-- **Mondino–Huisken–Ilmanen small-sphere outward-minimizing Willmore hull**
(Mondino 2010, *Math. Z.* 266(3), 583–622; Huisken–Ilmanen 2001, *J. Differential Geom.* 59(3),
353–437; Mari–Rigoli–Setti 2022, *Amer. J. Math.* 144(3), 779–849): on a complete, connected,
noncompact, smooth boundaryless Riemannian `3`-manifold `(M, g)` diffeomorphic to `ℝ³` with
`IsRicciNonneg I M` and superlinear polynomial volume growth (`0 < α`), any point `q : M` with
strictly positive scalar curvature admits a regular precompact outward-minimizing hull `E'` with
connected `C^{1, 1/2}` boundary `frontier E'`, positive surface area, and weak mean curvature
vector `Hvec'` satisfying `surfaceWillmoreEnergy I M (frontier E') Hvec' < 16π`. -/
megatheorem mondino_huisken_ilmanen_small_sphere_hull
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [ConnectedSpace M] [IsManifold I ∞ M]
    [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M] [CompleteSpace M]
    (hdim : Module.finrank ℝ E = 3)
    (hnc : ¬ CompactSpace M)
    (hRic : IsRicciNonneg I M)
    (hdiff : Nonempty (Diffeomorph (𝓡 3) I (EuclideanSpace ℝ (Fin 3)) M ∞))
    {p₀ : M} {α L : ℝ} (hgrowth : HasPolynomialVolumeGrowth I M p₀ α L) (hα : 0 < α)
    {q : M} (hsc : 0 < (leviCivitaConnection I M).scalarCurvature q) :
    ∃ (E' : Set M) (Hvec' : ∀ x : M, TangentSpace I x),
      IsRegularPrecompactDomain E' ∧
      0 < riemannianSurfaceArea I M (frontier E') ∧
      IsOutwardMinimizingSet I M E' ∧
      IsConnected (frontier E') ∧
      IsCompactC1AlphaHypersurface I (1 / 2) (frontier E') ∧
      HasWeakMeanCurvatureVector I M (frontier E') Hvec' ∧
      surfaceWillmoreEnergy I M (frontier E') Hvec' < 16 * Real.pi

end MondinoHull


/-! ### 5. Tagged `@[megatheorem_corollary]` consequences -/

section Corollaries

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [ConnectedSpace M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]

/-- When `asymptoticVolumeRatio I M = 0`, `agostiniani_fogagnolo_mazzieri_willmore_infimum` yields
a sequence of compact nonempty `C^{1, 1/2}` boundaries `(S_seq i)` of regular precompact domains
whose Willmore energies converge to `0`. -/
@[megatheorem_corollary]
theorem exists_seq_willmore_tendsto_zero_of_avr_eq_zero
    (hdim : Module.finrank ℝ E = 3) (hnc : ¬ CompactSpace M) (hRic : IsRicciNonneg I M)
    (havr : asymptoticVolumeRatio I M = 0) :
    ∃ (S_seq : ℕ → Set M) (Hvec_seq : ℕ → ∀ x : M, TangentSpace I x),
      (∀ i : ℕ, (S_seq i).Nonempty ∧ IsCompactC1AlphaHypersurface I (1 / 2) (S_seq i) ∧
        0 < riemannianSurfaceArea I M (S_seq i) ∧
        HasWeakMeanCurvatureVector I M (S_seq i) (Hvec_seq i) ∧
        ∃ E_i : Set M, IsOpen E_i ∧ E_i.Nonempty ∧ IsCompact (closure E_i) ∧
          interior (closure E_i) = E_i ∧ S_seq i = frontier E_i) ∧
      Tendsto (fun i ↦ surfaceWillmoreEnergy I M (S_seq i) (Hvec_seq i)) atTop (𝓝 0) := by
  have hinf := agostiniani_fogagnolo_mazzieri_willmore_infimum hdim hnc hRic
  have hchoose : ∀ i : ℕ, ∃ (E_i : Set M) (Hvec_i : ∀ x : M, TangentSpace I x),
      IsRegularPrecompactDomain E_i ∧
      IsCompactSmoothHypersurface I M (frontier E_i) ∧
      IsCompactC1AlphaHypersurface I (1 / 2) (frontier E_i) ∧
      0 < riemannianSurfaceArea I M (frontier E_i) ∧
      HasWeakMeanCurvatureVector I M (frontier E_i) Hvec_i ∧
      surfaceWillmoreEnergy I M (frontier E_i) Hvec_i < 1 / ((i : ℝ) + 1) := fun i ↦ by
    apply hinf
    rw [havr, mul_zero]
    positivity
  choose E_seq Hvec_seq hprop using hchoose
  refine ⟨fun i ↦ frontier (E_seq i), Hvec_seq, fun i ↦ ?_, ?_⟩
  · obtain ⟨hdom, _, hc1a, harea, hH, _⟩ := hprop i
    have hSne : (frontier (E_seq i)).Nonempty :=
      Set.nonempty_iff_ne_empty.mpr fun hemp ↦ by
        rw [hemp, riemannianSurfaceArea_empty] at harea
        exact lt_irrefl 0 harea
    exact ⟨hSne, hc1a, harea, hH,
      ⟨E_seq i, hdom.isOpen, hdom.nonempty, hdom.isCompact_closure,
        hdom.interior_closure_eq, rfl⟩⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat
      (fun i ↦ surfaceWillmoreEnergy_nonneg I M (frontier (E_seq i)) (Hvec_seq i))
      (fun i ↦ (hprop i).2.2.2.2.2.le)

/-- Specialization of `mondino_huisken_ilmanen_small_sphere_hull` to manifolds with positive
asymptotic volume ratio (`α = 2`). -/
@[megatheorem_corollary]
theorem positive_avr_small_sphere_hull
    (hdim : Module.finrank ℝ E = 3) (hnc : ¬ CompactSpace M) (hRic : IsRicciNonneg I M)
    (havr : asymptoticVolumeRatio I M ≠ 0)
    (hdiff : Nonempty (Diffeomorph (𝓡 3) I (EuclideanSpace ℝ (Fin 3)) M ∞))
    {q : M} (hsc : 0 < (leviCivitaConnection I M).scalarCurvature q) :
    ∃ (E' : Set M) (Hvec' : ∀ x : M, TangentSpace I x),
      E'.Nonempty ∧ interior (closure E') = E' ∧
      0 < riemannianSurfaceArea I M (frontier E') ∧
      IsOutwardMinimizingSet I M E' ∧
      IsConnected (frontier E') ∧
      IsCompactC1AlphaHypersurface I (1 / 2) (frontier E') ∧
      HasWeakMeanCurvatureVector I M (frontier E') Hvec' ∧
      surfaceWillmoreEnergy I M (frontier E') Hvec' < 16 * Real.pi := by
  obtain ⟨E', Hvec', hdom, harea, hout, hconn, hc1a, hHvec, hlt⟩ :=
    mondino_huisken_ilmanen_small_sphere_hull hdim hnc hRic hdiff
      (hasPolynomialVolumeGrowth_two_of_asymptoticVolumeRatio_pos hdim hRic havr q) zero_lt_two hsc
  exact ⟨E', Hvec', hdom.nonempty, hdom.interior_closure_eq, harea, hout, hconn, hc1a, hHvec, hlt⟩


end Corollaries

end PaperLib.Geometry.GeometricFlow

end
