module

public import PaperLib.NumericalAnalysis.WeakGalerkin.LocalPoly
public import PaperLib.NumericalAnalysis.WeakGalerkin.Mesh
public import Mathlib.Basic.Real.Basic
public import TauCeti.Analysis.Sobolev.Wkp.Basic

import PaperLib.Analysis.ConvexPolyhedronSobolev.FacetGaussGreen
import PaperLib.Analysis.ConvexPolyhedronSobolev.FacetTrace
import PaperLib.NumericalAnalysis.WeakGalerkin.PartitionTrace
import TauCeti.Analysis.Sobolev.Poincare.Wirtinger.W1p
import TauCeti.Analysis.Sobolev.W1p.Restriction
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv

/-!
# Cellwise Poincaré--Wirtinger Inequality on Polytopal Partitions

Establishes the uniform cellwise Poincaré--Wirtinger inequality
(`WeakGalerkin.exists_cell_poincare_wirtinger_const`) on shape-regular $d$-dimensional Weak
Galerkin polytopal partitions (`WeakGalerkin.PolytopalPartition`): on any potentially non-convex
element $K$ of a shape-regular polytopal partition,
$\|u - \overline{u}_K\|_{L^2(K)} \le C_P h_K \|\nabla u\|_{L^2(K)}$ for all $u \in W^{1,2}(K)$,
proved by combining convex sub-polyhedron Poincaré--Wirtinger estimates, a radial Gauss--Green
facet trace bound, interior trace continuity across shared sub-facets, and graph reachability
across the sub-cell adjacency graph.

## Main declarations

* `WeakGalerkin.exists_cell_poincare_wirtinger_const`

## Formalization notes

None.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Module Set TauCeti TopologicalSpace
open scoped Distributions ENNReal NNReal RealInnerProductSpace Topology

namespace WeakGalerkin

/-! ### 1. Cellwise Poincaré--Wirtinger Inequality on Polytopal Partitions -/

section CellPoincareWirtinger

private abbrev subPolyLe {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (T : PolytopalPartition d Ω) (K : T.Cell) (j : T.SubCell K) :
    T.subPolyOpens K j ≤ T.cell K :=
  SetLike.coe_subset_coe.mp (T.subPoly_subset K j)

private lemma two_ne_top : (2 : ℝ≥0∞) ≠ ∞ := by norm_num

private lemma nontrivial_euclideanSpace {d : ℕ} (hd : 0 < d) :
    Nontrivial (EuclideanSpace ℝ (Fin d)) :=
  ⟨⟨0, EuclideanSpace.single ⟨0, hd⟩ 1, fun h ↦ by
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v ⟨0, hd⟩) h⟩⟩

private instance isFiniteMeasure_subPoly {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (T : PolytopalPartition d Ω) (K : T.Cell) (j : T.SubCell K) :
    IsFiniteMeasure (volume.restrict (T.subPoly K j)) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact (T.isBounded_subPoly K j).measure_lt_top⟩

private instance isFiniteMeasure_subPolyOpens {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (T : PolytopalPartition d Ω) (K : T.Cell) (j : T.SubCell K) :
    IsFiniteMeasure (volume.restrict (T.subPolyOpens K j : Set (EuclideanSpace ℝ (Fin d)))) :=
  ⟨by rw [Measure.restrict_apply_univ, T.coe_subPolyOpens]
      exact (T.isBounded_subPoly K j).measure_lt_top⟩

private instance isFiniteMeasure_cell {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (T : PolytopalPartition d Ω) (K : T.Cell) :
    IsFiniteMeasure (volume.restrict (T.cell K : Set (EuclideanSpace ℝ (Fin d)))) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact (T.cell_isBounded K).measure_lt_top⟩

private instance isFiniteMeasure_subFacet {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (T : PolytopalPartition d Ω) (K : T.Cell) (j : T.SubCell K) (i : T.SubFacetIdx K j) :
    IsFiniteMeasure ((μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict
      (T.subFacet K j i)) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact T.subFacet_hausdorff_lt_top K j i⟩

private lemma unitBall_volume_real_pos (d : ℕ) :
    0 < volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) :=
  ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 zero_lt_one).ne'
    Metric.isBounded_ball.measure_lt_top.ne

private lemma cell_volume_real_le {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (T : PolytopalPartition d Ω) (K : T.Cell) :
    volume.real (T.cell K : Set (EuclideanSpace ℝ (Fin d))) ≤
      volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) * (T.cellDiam K) ^ d := by
  let E := EuclideanSpace ℝ (Fin d)
  obtain ⟨x₀, hx₀⟩ := T.cell_nonempty K
  have hsub : (T.cell K : Set E) ⊆ Metric.closedBall x₀ (T.cellDiam K) := fun x hx ↦ by
    rw [Metric.mem_closedBall]; exact Metric.dist_le_diam_of_mem (T.cell_isBounded K) hx hx₀
  have hball : volume (Metric.closedBall x₀ (T.cellDiam K)) =
      ENNReal.ofReal ((T.cellDiam K) ^ d) * volume (Metric.ball (0 : E) 1) := by
    rw [Measure.addHaar_closedBall volume x₀ (T.cellDiam_pos K).le, finrank_euclideanSpace_fin]
  have hfin : ENNReal.ofReal ((T.cellDiam K) ^ d) * volume (Metric.ball (0 : E) 1) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top Metric.isBounded_ball.measure_lt_top.ne
  have hreal := ENNReal.toReal_mono hfin ((measure_mono hsub).trans_eq hball)
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg (T.cellDiam_pos K).le d),
    mul_comm] at hreal

private lemma subPoly_poincare_wirtinger {d N_sub : ℕ} {ρ₀ : ℝ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} (T : PolytopalPartition d Ω)
    (hreg : T.IsShapeRegular N_sub ρ₀) (K : T.Cell) (j : T.SubCell K)
    (u : W1p volume (T.cell K) 2) :
    ‖W1p.value (W1p.restrictL (subPolyLe T K j) u) -
        Lp.const 2 (volume.restrict (T.subPolyOpens K j : Set (EuclideanSpace ℝ (Fin d))))
          (⨍ y in T.subPoly K j, W1p.value u y)‖ ≤
      ρ₀⁻¹ ^ d * T.cellDiam K * ‖W1p.gradient u‖ := by
  let E := EuclideanSpace ℝ (Fin d)
  have hρ₀ : 0 < ρ₀ := hreg.1; have hhK : 0 < T.cellDiam K := T.cellDiam_pos K
  have hr : 0 < ρ₀ * T.cellDiam K := mul_pos hρ₀ hhK
  obtain ⟨x₀, hball⟩ := hreg.2.2.2.2.2.1 K j
  have hball_vol : volume (Metric.ball x₀ (ρ₀ * T.cellDiam K)) =
      ENNReal.ofReal ((ρ₀ * T.cellDiam K) ^ d) * volume (Metric.ball (0 : E) 1) := by
    rw [Measure.addHaar_ball_of_pos volume x₀ hr, finrank_euclideanSpace_fin]
  have hS_ne : volume (T.subPoly K j) ≠ 0 := fun h0 ↦ by
    have hb0 := measure_mono_null hball h0
    rw [hball_vol, mul_eq_zero, ENNReal.ofReal_eq_zero] at hb0
    rcases hb0 with h1 | h2
    · exact not_le.2 (pow_pos hr d) h1
    · exact (Metric.measure_ball_pos volume (0 : E) zero_lt_one).ne' h2
  have hS_fin : volume (T.subPoly K j) ≠ ⊤ := (T.isBounded_subPoly K j).measure_lt_top.ne
  have hS_real_ge : (ρ₀ * T.cellDiam K) ^ d * volume.real (Metric.ball (0 : E) 1) ≤
      volume.real (T.subPoly K j) := by
    have hle := ENNReal.toReal_mono hS_fin (measure_mono hball)
    rwa [hball_vol, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr.le d)] at hle
  have hS_real_pos : 0 < volume.real (T.subPoly K j) :=
    lt_of_lt_of_le (mul_pos (pow_pos hr d) (unitBall_volume_real_pos d)) hS_real_ge
  let uj := W1p.restrictL (subPolyLe T K j) u
  have havg_eq : ⨍ y in (T.subPolyOpens K j : Set E), W1p.value uj y =
      ⨍ y in T.subPoly K j, W1p.value u y := by
    rw [setAverage_eq, setAverage_eq]
    have hint1 : ∫ y in (T.subPolyOpens K j : Set E), W1p.value uj y =
        ∫ y in (T.subPolyOpens K j : Set E), W1p.value u y :=
      setIntegral_congr_ae (T.subPolyOpens K j).isOpen.measurableSet
        ((ae_restrict_iff' (T.subPolyOpens K j).isOpen.measurableSet).1
          (W1p.value_restrictL_ae (subPolyLe T K j) u))
    rw [hint1]; simp only [T.coe_subPolyOpens]; dsimp only [E]
  have hpw := TauCeti.W1p.eLpNorm_value_sub_setAverage_le_of_convex
    (Omega := T.subPolyOpens K j) two_ne_top (T.convex_subPoly K j)
    (T.isBounded_subPoly K j) (T.isOpen_subPoly K j).nullMeasurableSet subset_rfl hS_ne uj
  conv_lhs at hpw => arg 3; rw [T.coe_subPolyOpens]
  conv_rhs at hpw => arg 1; rw [T.coe_subPolyOpens, finrank_euclideanSpace_fin]
  conv_lhs at havg_eq => arg 1; rw [T.coe_subPolyOpens]
  have hpw' : eLpNorm (fun x ↦ W1p.value uj x - ⨍ y in T.subPoly K j, W1p.value u y) 2
      (volume.restrict (T.subPolyOpens K j : Set E)) ≤
      ENNReal.ofReal (volume.real (Metric.ball (0 : E) 1) *
        Metric.diam (T.subPoly K j) ^ (d + 1) / volume.real (T.subPoly K j)) *
        ‖W1p.gradient uj‖ₑ := by
    refine (le_of_eq ?_).trans hpw; congr 1; ext x; rw [havg_eq]
  have hdiam_le : Metric.diam (T.subPoly K j) ≤ T.cellDiam K :=
    Metric.diam_mono (T.subPoly_subset K j) (T.cell_isBounded K)
  have hconst_le : volume.real (Metric.ball (0 : E) 1) *
      Metric.diam (T.subPoly K j) ^ (d + 1) / volume.real (T.subPoly K j) ≤
      ρ₀⁻¹ ^ d * T.cellDiam K := by
    have hnum : volume.real (Metric.ball (0 : E) 1) * Metric.diam (T.subPoly K j) ^ (d + 1) ≤
        volume.real (Metric.ball (0 : E) 1) * (T.cellDiam K) ^ (d + 1) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ Metric.diam_nonneg hdiam_le (d + 1))
        (unitBall_volume_real_pos d).le
    calc volume.real (Metric.ball (0 : E) 1) * Metric.diam (T.subPoly K j) ^ (d + 1) /
          volume.real (T.subPoly K j)
        ≤ volume.real (Metric.ball (0 : E) 1) * (T.cellDiam K) ^ (d + 1) /
            volume.real (T.subPoly K j) := div_le_div_of_nonneg_right hnum hS_real_pos.le
      _ ≤ volume.real (Metric.ball (0 : E) 1) * (T.cellDiam K) ^ (d + 1) /
            ((ρ₀ * T.cellDiam K) ^ d * volume.real (Metric.ball (0 : E) 1)) :=
          div_le_div_of_nonneg_left (by positivity)
            (mul_pos (pow_pos hr d) (unitBall_volume_real_pos d)) hS_real_ge
      _ = ρ₀⁻¹ ^ d * T.cellDiam K := by
          rw [mul_pow, pow_succ, inv_pow]
          field_simp [(unitBall_volume_real_pos d).ne', hρ₀.ne', hhK.ne']
  have hgrad_le : ‖W1p.gradient uj‖ ≤ ‖W1p.gradient u‖ := by
    have hm := W1p.toReal_eLpNorm_gradient_mono u (T.subPoly_subset K j) le_rfl
    have hge : ⇑(W1p.gradient uj) =ᵐ[volume.restrict (T.subPolyOpens K j : Set E)]
        ⇑(W1p.gradient u) := W1p.gradient_restrictL_ae (subPolyLe T K j) u
    rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae hge, T.coe_subPolyOpens]; exact hm
  have hnorm_eq : ‖W1p.value uj - Lp.const 2 (volume.restrict (T.subPolyOpens K j : Set E))
      (⨍ y in T.subPoly K j, W1p.value u y)‖ =
      (eLpNorm (fun x ↦ W1p.value uj x - ⨍ y in T.subPoly K j, W1p.value u y) 2
        (volume.restrict (T.subPolyOpens K j : Set E))).toReal := by
    rw [Lp.norm_def]; congr 1; refine eLpNorm_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (W1p.value uj)
        (Lp.const 2 (volume.restrict (T.subPolyOpens K j : Set E))
          (⨍ y in T.subPoly K j, W1p.value u y)),
      Lp.coeFn_const 2 (volume.restrict (T.subPolyOpens K j : Set E))
        (⨍ y in T.subPoly K j, W1p.value u y)] with x hx1 hx2
    rw [hx1, Pi.sub_apply, hx2]; rfl
  rw [hnorm_eq]
  have htoReal := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top eNorm_ne_top) hpw'
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), toReal_eNorm] at htoReal
  exact htoReal.trans (mul_le_mul hconst_le hgrad_le (norm_nonneg _) (by positivity))

private lemma polyhedron_coord_fderiv_integral {d : ℕ} {ι : Type*} [Fintype ι]
    {ν : ι → EuclideanSpace ℝ (Fin d)} (hν : ∀ l, ‖ν l‖ = 1)
    (hdist : Pairwise fun l₁ l₂ ↦ ν l₁ ≠ ν l₂) {c : ι → ℝ}
    (hbdd : IsBounded (TauCeti.openPolyhedron ν c))
    (x₀ : EuclideanSpace ℝ (Fin d)) {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg_cd : ContDiff ℝ 1 g) (m : Fin d) :
    ∫ x in TauCeti.openPolyhedron ν c,
      (g x + (x m - x₀ m) * fderiv ℝ g x (EuclideanSpace.single m 1)) =
      ∑ l : ι, (ν l m) * ∫ x in TauCeti.polyhedronFacet ν c l,
        (x m - x₀ m) * g x ∂μHE[d - 1] := by
  have hcoord_cd : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin d) ↦ x m - x₀ m) :=
    ((EuclideanSpace.proj m).contDiff.sub
      (contDiff_const : ContDiff ℝ ⊤ (fun _ : EuclideanSpace ℝ (Fin d) ↦ x₀ m))).of_le
        (le_top : (1 : WithTop ℕ∞) ≤ ⊤)
  have hgg := TauCeti.setIntegral_openPolyhedron_fderiv_apply hν hdist c hbdd
    (hcoord_cd.mul hg_cd) (EuclideanSpace.single m 1)
  have hlhs : ∫ x in TauCeti.openPolyhedron ν c,
      fderiv ℝ (fun y ↦ (y m - x₀ m) * g y) x (EuclideanSpace.single m 1) =
      ∫ x in TauCeti.openPolyhedron ν c,
        (g x + (x m - x₀ m) * fderiv ℝ g x (EuclideanSpace.single m 1)) := by
    refine setIntegral_congr_fun (TauCeti.isOpen_openPolyhedron ν c).measurableSet fun x _ ↦ ?_
    have hd1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ y m - x₀ m)
        (EuclideanSpace.proj (𝕜 := ℝ) m) x :=
      ((EuclideanSpace.proj (𝕜 := ℝ) m).hasFDerivAt).sub_const (x₀ m)
    have hd_prod : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ (y m - x₀ m) * g y)
        ((x m - x₀ m) • fderiv ℝ g x + g x • EuclideanSpace.proj (𝕜 := ℝ) m) x :=
      hd1.mul ((hg_cd.differentiable one_ne_zero x).hasFDerivAt)
    rw [hd_prod.fderiv, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      PiLp.proj_apply, show (EuclideanSpace.single m (1 : ℝ) : EuclideanSpace ℝ (Fin d)) m =
        1 by simp]
    ring
  rw [← hlhs, hgg, finrank_euclideanSpace_fin]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [EuclideanSpace.inner_single_left, starRingEnd_apply, star_one, one_mul]

private lemma integrableOn_polyhedronFacet_of_continuous {d : ℕ} {ι : Type*}
    {ν : ι → EuclideanSpace ℝ (Fin d)} (hν : ∀ l, ‖ν l‖ = 1) {c : ι → ℝ}
    (hbdd : IsBounded (TauCeti.openPolyhedron ν c))
    {x₀ : EuclideanSpace ℝ (Fin d)} {hK : ℝ}
    (hsub : TauCeti.openPolyhedron ν c ⊆ Metric.closedBall x₀ hK)
    (l : ι) {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Continuous f) :
    IntegrableOn f (TauCeti.polyhedronFacet ν c l) μHE[d - 1] := by
  have hcomp : IsCompact (TauCeti.polyhedronFacet ν c l) :=
    Metric.isCompact_of_isClosed_isBounded (TauCeti.isClosed_polyhedronFacet ν c l)
      ((Metric.isBounded_closedBall (x := x₀) (r := hK)).subset fun _ hx ↦
        Metric.isClosed_closedBall.closure_subset_iff.2 hsub (frontier_subset_closure hx.1))
  obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn hf.continuousOn
  have hlt : (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d)))
      (TauCeti.polyhedronFacet ν c l) < ⊤ := by
    have hdim : finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1 = d - 1 := by simp
    rw [← hdim]; exact TauCeti.euclideanHausdorffMeasure_polyhedronFacet_lt_top hν c hbdd l
  exact Measure.integrableOn_of_bounded hlt.ne hf.aestronglyMeasurable (M := C)
    (ae_restrict_of_forall_mem (TauCeti.measurableSet_polyhedronFacet ν c l) hC)

private lemma integral_finset_sum_meas {α ι : Type*} [MeasurableSpace α]
    (μ : Measure α) (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ m ∈ s, Integrable (f m) μ) :
    Integrable (fun x ↦ ∑ m ∈ s, f m x) μ ∧
      ∫ x, ∑ m ∈ s, f m x ∂μ = ∑ m ∈ s, ∫ x, f m x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    obtain ⟨ih_int, ih_eq⟩ := ih fun m hm ↦ hf m (Finset.mem_insert_of_mem hm)
    have hfa := hf a (Finset.mem_insert_self a s)
    have hsum : (fun x ↦ ∑ m ∈ insert a s, f m x) = fun x ↦ f a x + ∑ m ∈ s, f m x := by
      ext x; exact Finset.sum_insert ha
    exact ⟨hsum ▸ hfa.add ih_int, by rw [hsum, integral_add hfa ih_int, Finset.sum_insert ha,
      ih_eq]⟩

private lemma integrableOn_of_continuousOn_closure {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    (hbdd : IsBounded S) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContinuousOn f (closure S)) : IntegrableOn f S volume :=
  (hf.integrableOn_compact hbdd.isCompact_closure).mono_set subset_closure

private lemma polyhedron_radial_gauss_green {d : ℕ} {ι : Type*} [Fintype ι]
    {ν : ι → EuclideanSpace ℝ (Fin d)} (hν : ∀ l, ‖ν l‖ = 1)
    (hdist : Pairwise fun l₁ l₂ ↦ ν l₁ ≠ ν l₂) {c : ι → ℝ}
    (hbdd : IsBounded (TauCeti.openPolyhedron ν c))
    (x₀ : EuclideanSpace ℝ (Fin d)) {hK : ℝ}
    (hsub : TauCeti.openPolyhedron ν c ⊆ Metric.closedBall x₀ hK)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg_cd : ContDiff ℝ 1 g) :
    (d : ℝ) * (∫ x in TauCeti.openPolyhedron ν c, g x) +
      ∫ x in TauCeti.openPolyhedron ν c, ⟪x - x₀, gradient g x⟫ =
      ∑ l : ι, (c l - ⟪x₀, ν l⟫) *
        ∫ x in TauCeti.polyhedronFacet ν c l, g x ∂μHE[d - 1] := by
  let P := TauCeti.openPolyhedron ν c
  have hint_g : IntegrableOn g P volume :=
    integrableOn_of_continuousOn_closure hbdd hg_cd.continuous.continuousOn
  have hint_term : ∀ m : Fin d,
      IntegrableOn (fun x ↦ g x + (x m - x₀ m) * fderiv ℝ g x (EuclideanSpace.single m 1))
        P volume := fun m ↦ hint_g.add (integrableOn_of_continuousOn_closure hbdd
    (((EuclideanSpace.proj (𝕜 := ℝ) m).continuous.sub continuous_const).mul
      ((hg_cd.continuous_fderiv one_ne_zero).clm_apply continuous_const)).continuousOn)
  have hsum_eq : ∫ x in P,
      ∑ m : Fin d, (g x + (x m - x₀ m) * fderiv ℝ g x (EuclideanSpace.single m 1)) =
      ∑ m : Fin d, ∑ l : ι, (ν l m) *
        ∫ x in TauCeti.polyhedronFacet ν c l, (x m - x₀ m) * g x ∂μHE[d - 1] := by
    rw [(integral_finset_sum_meas _ Finset.univ _ fun m _ ↦ hint_term m).2]
    exact Finset.sum_congr rfl fun m _ ↦ polyhedron_coord_fderiv_integral hν hdist hbdd x₀ hg_cd m
  have hlhs_pt : ∀ x,
      (∑ m : Fin d, (g x + (x m - x₀ m) * fderiv ℝ g x (EuclideanSpace.single m 1))) =
        (d : ℝ) * g x + ⟪x - x₀, gradient g x⟫ := fun x ↦ by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    congr 1
    have hdecomp : x - x₀ = ∑ m : Fin d, (x m - x₀ m) • EuclideanSpace.single m (1 : ℝ) := by
      ext k; simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hdecomp, sum_inner]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hgrad_m : fderiv ℝ g x (EuclideanSpace.single m 1) =
        ⟪EuclideanSpace.single m (1 : ℝ), gradient g x⟫ := by
      rw [real_inner_comm, gradient, InnerProductSpace.toDual_symm_apply]
    rw [real_inner_smul_left, ← hgrad_m]
  simp_rw [hlhs_pt] at hsum_eq
  have hint_inn : IntegrableOn (fun x ↦ ⟪x - x₀, gradient g x⟫) P volume :=
    integrableOn_of_continuousOn_closure hbdd ((continuous_id.sub continuous_const).inner
      ((InnerProductSpace.toDual ℝ _).symm.continuous.comp
        (hg_cd.continuous_fderiv one_ne_zero))).continuousOn
  rw [integral_add (hint_g.const_mul (d : ℝ)) hint_inn, integral_const_mul,
    Finset.sum_comm] at hsum_eq
  rw [hsum_eq]; refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hint_fl : ∀ m : Fin d, IntegrableOn (fun x ↦ (ν l m) * ((x m - x₀ m) * g x))
      (TauCeti.polyhedronFacet ν c l) μHE[d - 1] := fun m ↦
    integrableOn_polyhedronFacet_of_continuous hν hbdd hsub l (continuous_const.mul
      (((EuclideanSpace.proj m).continuous.sub continuous_const).mul hg_cd.continuous))
  simp_rw [← integral_const_mul]
  rw [← (integral_finset_sum_meas _ Finset.univ _ fun m _ ↦ hint_fl m).2]
  refine setIntegral_congr_fun (TauCeti.measurableSet_polyhedronFacet ν c l) fun x hx ↦ ?_
  have hinner_l : ∑ m : Fin d, ν l m * (x m - x₀ m) = c l - ⟪x₀, ν l⟫ := by
    have h1 : ⟪x, ν l⟫ = ∑ m : Fin d, x m * ν l m := by simp [PiLp.inner_apply, mul_comm]
    have h2 : ⟪x₀, ν l⟫ = ∑ m : Fin d, x₀ m * ν l m := by simp [PiLp.inner_apply, mul_comm]
    rw [← hx.2, h1, h2, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun m _ ↦ by ring
  calc ∑ m : Fin d, ν l m * ((x m - x₀ m) * g x)
      = (∑ m : Fin d, ν l m * (x m - x₀ m)) * g x := by rw [Finset.sum_mul]; simp [mul_assoc]
    _ = (c l - ⟪x₀, ν l⟫) * g x := by rw [hinner_l]

private lemma smooth_abs_approx_props {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ 1 f) {ε : ℝ} (hε : 0 < ε) :
    let g : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ Real.sqrt (f x ^ 2 + ε ^ 2) - ε
    ContDiff ℝ 1 g ∧ (∀ x, 0 ≤ g x) ∧ (∀ x, g x ≤ |f x|) ∧ (∀ x, |f x| ≤ g x + ε) ∧
      (∀ x, ‖gradient g x‖ ≤ ‖gradient f x‖) := by
  intro g
  have hpos : ∀ x, 0 < f x ^ 2 + ε ^ 2 := fun x ↦ by positivity
  refine ⟨(((hf.pow 2).add contDiff_const).sqrt fun x ↦ (hpos x).ne').sub contDiff_const,
    fun x ↦ by
      have : ε ≤ Real.sqrt (f x ^ 2 + ε ^ 2) := by
        conv_lhs => rw [← Real.sqrt_sq hε.le]
        exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (f x)])
      dsimp [g]; linarith,
    fun x ↦ by
      have : Real.sqrt (f x ^ 2 + ε ^ 2) ≤ |f x| + ε := by
        conv_rhs => rw [← Real.sqrt_sq (by positivity : 0 ≤ |f x| + ε)]
        refine Real.sqrt_le_sqrt ?_; have hsq : |f x| ^ 2 = f x ^ 2 := sq_abs _
        nlinarith [abs_nonneg (f x)]
      dsimp [g]; linarith,
    fun x ↦ by
      have : |f x| ≤ Real.sqrt (f x ^ 2 + ε ^ 2) := by
        conv_lhs => rw [← Real.sqrt_sq (abs_nonneg _), sq_abs]
        exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ε])
      dsimp [g]; linarith,
    fun x ↦ ?_⟩
  rw [gradient, gradient, LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
  have hf_d := (hf.differentiable one_ne_zero x).hasFDerivAt
  have h1 : HasFDerivAt (fun y ↦ f y ^ 2 + ε ^ 2) ((2 * f x) • fderiv ℝ f x) x := by
    simpa [two_mul, add_smul] using (hf_d.pow 2).add_const (ε ^ 2)
  have h2 := (h1.sqrt (hpos x).ne').sub_const ε
  rw [h2.fderiv, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, Real.norm_eq_abs]
  have hfd : 1 / (2 * Real.sqrt (f x ^ 2 + ε ^ 2)) * (2 * f x * fderiv ℝ f x v) =
      (f x / Real.sqrt (f x ^ 2 + ε ^ 2)) * fderiv ℝ f x v := by field_simp [(hpos x).ne']
  rw [hfd, abs_mul, abs_div, abs_of_pos (Real.sqrt_pos.2 (hpos x))]
  have hratio : |f x| / Real.sqrt (f x ^ 2 + ε ^ 2) ≤ 1 := by
    rw [div_le_one (Real.sqrt_pos.2 (hpos x))]
    conv_lhs => rw [← Real.sqrt_sq (abs_nonneg _), sq_abs]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ε])
  calc |f x| / Real.sqrt (f x ^ 2 + ε ^ 2) * |fderiv ℝ f x v|
      ≤ 1 * |fderiv ℝ f x v| := mul_le_mul_of_nonneg_right hratio (abs_nonneg _)
    _ ≤ ‖fderiv ℝ f x‖ * ‖v‖ := by
      rw [one_mul, ← Real.norm_eq_abs]; exact ContinuousLinearMap.le_opNorm _ v

private lemma smooth_radial_gauss_green_abs_le {d : ℕ} {ι : Type*} [Finite ι]
    {ν : ι → EuclideanSpace ℝ (Fin d)} (hν : ∀ l, ‖ν l‖ = 1)
    (hdist : Pairwise fun l₁ l₂ ↦ ν l₁ ≠ ν l₂) {c : ι → ℝ}
    (hbdd : IsBounded (TauCeti.openPolyhedron ν c))
    {x₀ : EuclideanSpace ℝ (Fin d)} {r₀ hK : ℝ} (hr₀ : 0 < r₀) (hhK : 0 < hK)
    (hball : Metric.ball x₀ r₀ ⊆ TauCeti.openPolyhedron ν c)
    (hsub : TauCeti.openPolyhedron ν c ⊆ Metric.closedBall x₀ hK)
    (i : ι) (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ)) :
    r₀ * ∫ x in TauCeti.polyhedronFacet ν c i, |(φ : EuclideanSpace ℝ (Fin d) → ℝ) x|
        ∂μHE[d - 1] ≤
      (d : ℝ) * (∫ x in TauCeti.openPolyhedron ν c, |(φ : EuclideanSpace ℝ (Fin d) → ℝ) x|) +
        hK * (∫ x in TauCeti.openPolyhedron ν c,
          ‖gradient (φ : EuclideanSpace ℝ (Fin d) → ℝ) x‖) := by
  have := Fintype.ofFinite ι
  let P := TauCeti.openPolyhedron ν c
  have hfacet_lt_top : ∀ l : ι, (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d)))
      (TauCeti.polyhedronFacet ν c l) < ⊤ := fun l ↦ by
    have hdim : finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1 = d - 1 := by simp
    rw [← hdim]; exact TauCeti.euclideanHausdorffMeasure_polyhedronFacet_lt_top hν c hbdd l
  have hdelta : ∀ l : ι, r₀ ≤ c l - ⟪x₀, ν l⟫ := fun l ↦ by
    refine le_of_forall_lt fun t ht ↦ ?_
    rcases le_or_gt t 0 with ht0 | htpos
    · linarith [(hball (Metric.mem_ball_self hr₀)) l]
    · have hmem : x₀ + t • ν l ∈ Metric.ball x₀ r₀ := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg htpos.le, hν l, mul_one]; exact ht
      have hlt : ⟪x₀ + t • ν l, ν l⟫ < c l := (hball hmem) l
      rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hν l] at hlt; linarith
  let f : EuclideanSpace ℝ (Fin d) → ℝ := φ
  have hf_cd : ContDiff ℝ 1 f := φ.contDiff.of_le (WithTop.coe_le_coe.2 le_top)
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  let M_f := r₀ * (μHE[d - 1]).real (TauCeti.polyhedronFacet ν c i) + 1
  let ε := δ / M_f
  have hε : 0 < ε := div_pos hδ (by positivity)
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ Real.sqrt (f x ^ 2 + ε ^ 2) - ε
  obtain ⟨hg_cd, hg_nn, hg_le, habs_le, hg_grad⟩ := smooth_abs_approx_props hf_cd hε
  have hsum_coord := polyhedron_radial_gauss_green hν hdist hbdd x₀ hsub hg_cd
  have hsingle : r₀ * ∫ x in TauCeti.polyhedronFacet ν c i, g x ∂μHE[d - 1] ≤
      (d : ℝ) * (∫ x in P, g x) + ∫ x in P, ⟪x - x₀, gradient g x⟫ := by
    have hterm_nn : ∀ l ∈ (Finset.univ : Finset ι),
        0 ≤ (c l - ⟪x₀, ν l⟫) * ∫ x in TauCeti.polyhedronFacet ν c l, g x ∂μHE[d - 1] :=
      fun l _ ↦ mul_nonneg (hr₀.le.trans (hdelta l))
        (setIntegral_nonneg (TauCeti.measurableSet_polyhedronFacet ν c l) fun x _ ↦ hg_nn x)
    calc r₀ * ∫ x in TauCeti.polyhedronFacet ν c i, g x ∂μHE[d - 1]
        ≤ (c i - ⟪x₀, ν i⟫) * ∫ x in TauCeti.polyhedronFacet ν c i, g x ∂μHE[d - 1] :=
          mul_le_mul_of_nonneg_right (hdelta i)
            (setIntegral_nonneg (TauCeti.measurableSet_polyhedronFacet ν c i) fun x _ ↦ hg_nn x)
      _ ≤ ∑ l : ι, (c l - ⟪x₀, ν l⟫) *
            ∫ x in TauCeti.polyhedronFacet ν c l, g x ∂μHE[d - 1] :=
          Finset.single_le_sum hterm_nn (Finset.mem_univ i)
      _ = _ := hsum_coord.symm
  have hfacet_meas := TauCeti.measurableSet_polyhedronFacet ν c i
  have hopen_meas := (TauCeti.isOpen_openPolyhedron ν c).measurableSet
  have hg_int_i := integrableOn_polyhedronFacet_of_continuous hν hbdd hsub i hg_cd.continuous
  have hf_int_i := integrableOn_polyhedronFacet_of_continuous hν hbdd hsub i hf_cd.continuous.norm
  have hlhs_bound : r₀ * ∫ x in TauCeti.polyhedronFacet ν c i, |f x| ∂μHE[d - 1] ≤
      r₀ * ∫ x in TauCeti.polyhedronFacet ν c i, g x ∂μHE[d - 1] + δ := by
    have h1 : ∫ x in TauCeti.polyhedronFacet ν c i, |f x| ∂μHE[d - 1] ≤
        ∫ x in TauCeti.polyhedronFacet ν c i, (g x + ε) ∂μHE[d - 1] :=
      setIntegral_mono_on hf_int_i
        (hg_int_i.add (integrableOn_const (hs := (hfacet_lt_top i).ne)))
        hfacet_meas fun x _ ↦ habs_le x
    rw [integral_add hg_int_i (integrableOn_const (hs := (hfacet_lt_top i).ne)),
      setIntegral_const, smul_eq_mul, mul_comm _ ε] at h1
    have h2 : r₀ * ε * (μHE[d - 1]).real (TauCeti.polyhedronFacet ν c i) ≤ δ := by
      calc r₀ * (δ / M_f) * (μHE[d - 1]).real (TauCeti.polyhedronFacet ν c i)
          = δ * (r₀ * (μHE[d - 1]).real (TauCeti.polyhedronFacet ν c i) / M_f) := by ring
        _ ≤ δ * 1 := mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).2 (by linarith)) hδ.le
        _ = δ := mul_one δ
    nlinarith
  have hrhs_1 : (d : ℝ) * (∫ x in P, g x) ≤ (d : ℝ) * (∫ x in P, |f x|) :=
    mul_le_mul_of_nonneg_left (setIntegral_mono_on
      (integrableOn_of_continuousOn_closure hbdd hg_cd.continuous.continuousOn)
      (integrableOn_of_continuousOn_closure hbdd hf_cd.continuous.norm.continuousOn)
      hopen_meas fun x _ ↦ hg_le x) (Nat.cast_nonneg d)
  have hrhs_2 : ∫ x in P, ⟪x - x₀, gradient g x⟫ ≤ hK * (∫ x in P, ‖gradient f x‖) := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on
      (integrableOn_of_continuousOn_closure hbdd ((continuous_id.sub continuous_const).inner
        ((InnerProductSpace.toDual ℝ _).symm.continuous.comp
          (hg_cd.continuous_fderiv one_ne_zero))).continuousOn)
      (integrableOn_of_continuousOn_closure hbdd (continuous_const.mul (Continuous.norm
        ((InnerProductSpace.toDual ℝ _).symm.continuous.comp
          (hf_cd.continuous_fderiv one_ne_zero)))).continuousOn)
      hopen_meas fun x hx ↦ ?_
    have hx_dist : ‖x - x₀‖ ≤ hK := by
      have hm := hsub hx; rwa [Metric.mem_closedBall, dist_eq_norm] at hm
    exact (real_inner_le_norm _ _).trans (mul_le_mul hx_dist (hg_grad x) (norm_nonneg _) hhK.le)
  dsimp only [f] at hlhs_bound hrhs_1 hrhs_2; linarith

private lemma integral_norm_le_norm_mul_sqrt_measure {α F : Type*} [MeasurableSpace α]
    [NormedAddCommGroup F] (μ : Measure α) [IsFiniteMeasure μ] (f : Lp F 2 μ) :
    ∫ x, ‖f x‖ ∂μ ≤ ‖f‖ * Real.sqrt (μ.real Set.univ) := by
  have hg_mem : MemLp (fun x ↦ ‖f x‖) 2 μ := (Lp.memLp f).norm
  let g : Lp ℝ 2 μ := hg_mem.toLp (fun x ↦ ‖f x‖)
  have hg_ae : (g : α → ℝ) =ᵐ[μ] fun x ↦ ‖f x‖ := MemLp.coeFn_toLp hg_mem
  have hg_norm : ‖g‖ = ‖f‖ := by
    rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae hg_ae]
    congr 1; exact eLpNorm_norm (f := (f : α → F)) (Lp.aestronglyMeasurable f)
  have hint1 : Integrable (fun x ↦ ‖f x‖) μ :=
    ((Lp.memLp f).mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2)).integrable (by norm_num) |>.norm
  have hint2 : Integrable (fun x ↦ ‖f x‖ ^ 2) μ := (Lp.memLp f).norm.integrable_sq
  have hsq_eq : ∫ x, ‖f x‖ ^ 2 ∂μ = ‖f‖ ^ 2 := by
    rw [← hg_norm, ← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hg_ae] with x hx; rw [real_inner_self_eq_norm_sq, hx, Real.norm_eq_abs, sq_abs]
  let M : ℝ := μ.real Set.univ
  let I : ℝ := ∫ x, ‖f x‖ ∂μ
  have hM_nn : 0 ≤ M := ENNReal.toReal_nonneg
  have hI_nn : 0 ≤ I := integral_nonneg fun _ ↦ norm_nonneg _
  rcases hM_nn.eq_or_lt with hM0 | hMpos
  · have hμ0 : μ = 0 := by
      rw [← Measure.measure_univ_eq_zero]; dsimp only [M] at hM0; rw [eq_comm,
        measureReal_def] at hM0
      exact (ENNReal.toReal_eq_zero_iff _).1 hM0 |>.resolve_right (measure_ne_top μ Set.univ)
    subst hμ0; have hI0 : I = 0 := by simp [I]
    change I ≤ ‖f‖ * Real.sqrt M; rw [hI0]; positivity
  · let c : ℝ := I / M
    have hquad : 0 ≤ ∫ x, (‖f x‖ - c) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
    have hfun : (fun x ↦ (‖f x‖ - c) ^ 2) = fun x ↦ (‖f x‖ ^ 2 - 2 * c * ‖f x‖) + c ^ 2 := by
      ext x; ring
    rw [hfun] at hquad
    have h1 : Integrable (fun x ↦ 2 * c * ‖f x‖) μ := by
      simpa [mul_assoc] using hint1.const_mul (2 * c)
    have hint12 : Integrable (fun x ↦ ‖f x‖ ^ 2 - 2 * c * ‖f x‖) μ := hint2.sub h1
    rw [integral_add hint12 (integrable_const (c ^ 2)),
      integral_sub hint2 h1, integral_const_mul,
      integral_const, smul_eq_mul, hsq_eq] at hquad
    have hc_id : 2 * c * I - M * c ^ 2 = I ^ 2 / M := by
      dsimp only [c]; field_simp [hMpos.ne']; ring
    have h2 : I ^ 2 ≤ ‖f‖ ^ 2 * M := (div_le_iff₀ hMpos).1 (by linarith)
    rw [← Real.sq_sqrt hM_nn, ← mul_pow] at h2
    exact (sq_le_sq₀ hI_nn (by positivity)).1 h2

private lemma continuous_integral_norm_lp2 {α F : Type*} [MeasurableSpace α]
    [NormedAddCommGroup F] (μ : Measure α) [IsFiniteMeasure μ] :
    Continuous fun f : Lp F 2 μ ↦ ∫ x, ‖f x‖ ∂μ := by
  refine continuous_iff_continuousAt.2 fun f ↦ Metric.continuousAt_iff.2 fun ε hε ↦ ?_
  let C : ℝ := Real.sqrt (μ.real Set.univ)
  have hC_nn : 0 ≤ C := Real.sqrt_nonneg _
  refine ⟨ε / (C + 1), div_pos hε (by linarith), fun {g} hg ↦ ?_⟩
  have hf_int : Integrable (fun x ↦ ‖f x‖) μ :=
    ((Lp.memLp f).mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2)).integrable (by norm_num) |>.norm
  have hg_int : Integrable (fun x ↦ ‖g x‖) μ :=
    ((Lp.memLp g).mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2)).integrable (by norm_num) |>.norm
  have hsub_ae : (fun x ↦ ‖g x - f x‖) =ᵐ[μ] fun x ↦ ‖(g - f) x‖ := by
    filter_upwards [Lp.coeFn_sub g f] with x hx; rw [hx, Pi.sub_apply]
  have hdiff_int : Integrable (fun x ↦ ‖g x - f x‖) μ :=
    (((Lp.memLp (g - f)).mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2)).integrable
      (by norm_num) |>.norm).congr hsub_ae.symm
  have habs : |(∫ x, ‖g x‖ ∂μ) - (∫ x, ‖f x‖ ∂μ)| ≤ ∫ x, ‖g x - f x‖ ∂μ := by
    rw [← integral_sub hg_int hf_int]
    refine (norm_integral_le_integral_norm _).trans (integral_mono_ae (hg_int.sub hf_int).norm
      hdiff_int (Eventually.of_forall fun x ↦ ?_))
    dsimp only [Pi.sub_apply]; rw [Real.norm_eq_abs]; exact abs_norm_sub_norm_le _ _
  rw [Real.dist_eq]; rw [dist_eq_norm] at hg
  calc |(∫ x, ‖g x‖ ∂μ) - (∫ x, ‖f x‖ ∂μ)|
      ≤ ‖g - f‖ * C := habs.trans ((integral_congr_ae hsub_ae).trans_le
        (integral_norm_le_norm_mul_sqrt_measure μ (g - f)))
    _ ≤ (ε / (C + 1)) * C := mul_le_mul_of_nonneg_right hg.le hC_nn
    _ < ε := by rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]; nlinarith

private def subPolyTrace {d : ℕ} (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (T : PolytopalPartition d Ω) (K : T.Cell) (j : T.SubCell K) (i : T.SubFacetIdx K j) :
    W1p volume (T.subPolyOpens K j) 2 →L[ℝ]
      Lp ℝ 2 ((μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict (T.subFacet K j i)) :=
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclideanSpace hd
  let castLp : Lp ℝ 2 ((μHE[finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1] :
      Measure (EuclideanSpace ℝ (Fin d))).restrict
        (TauCeti.polyhedronFacet (T.subNormal K j) (T.subOffset K j) i)) →L[ℝ]
      Lp ℝ 2 ((μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict (T.subFacet K j i)) :=
    Lp.LpToLpOfMeasureLeSMul (c := 1) ENNReal.one_ne_top
      (by rw [one_smul, finrank_euclideanSpace_fin, T.subFacet_def])
  castLp.comp (W1p.polyhedronFacetTrace two_ne_top (T.isBounded_subPoly K j) i)

private lemma subPolyTrace_ae_eq_of_continuousOn {d : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} (T : PolytopalPartition d Ω) (K : T.Cell)
    (j : T.SubCell K) (i : T.SubFacetIdx K j) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContinuousOn f (closure (T.subPoly K j))) {w : W1p volume (T.subPolyOpens K j) 2}
    (hw : (W1p.value w : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict (T.subPoly K j)] f) :
    (subPolyTrace hd T K j i w : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
      (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict (T.subFacet K j i)] f := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclideanSpace hd
  have hmeas :
      (μHE[finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict
        (TauCeti.polyhedronFacet (T.subNormal K j) (T.subOffset K j) i) =
      (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict (T.subFacet K j i) := by
    rw [finrank_euclideanSpace_fin, ← T.subFacet_def]
  have htr : (W1p.polyhedronFacetTrace two_ne_top (T.isBounded_subPoly K j) i w :
      EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
      (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict (T.subFacet K j i)] f := by
    convert W1p.polyhedronFacetTrace_ae_eq_of_continuousOn two_ne_top
      (T.isBounded_subPoly K j) i hf hw using 2
    exact hmeas.symm
  dsimp only [subPolyTrace, ContinuousLinearMap.comp_apply]
  filter_upwards [Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.one_ne_top
    (by rw [one_smul, finrank_euclideanSpace_fin, T.subFacet_def])
    (W1p.polyhedronFacetTrace two_ne_top (T.isBounded_subPoly K j) i w), htr] with x hx1 hx2
  exact hx1.trans hx2

private lemma subPolyTrace_l1_le {d : ℕ} (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (T : PolytopalPartition d Ω) (K : T.Cell) (j : T.SubCell K) (i : T.SubFacetIdx K j)
    {x₀ : EuclideanSpace ℝ (Fin d)} {r₀ hK : ℝ} (hr₀ : 0 < r₀) (hhK : 0 < hK)
    (hball : Metric.ball x₀ r₀ ⊆ T.subPoly K j)
    (hsub : T.subPoly K j ⊆ Metric.closedBall x₀ hK)
    (w : W1p volume (T.subPolyOpens K j) 2) :
    r₀ * ∫ x in T.subFacet K j i, |subPolyTrace hd T K j i w x| ∂μHE[d - 1] ≤
      (d : ℝ) * (∫ x in T.subPoly K j, |W1p.value w x|) +
        hK * (∫ x in T.subPoly K j, ‖W1p.gradient w x‖) := by
  let E := EuclideanSpace ℝ (Fin d)
  have : Nontrivial E := nontrivial_euclideanSpace hd
  have hdense := W1p.denseRange_restrictL_ofTestFunctionₗ_openPolyhedron (p := 2)
    two_ne_top (T.isBounded_subPoly K j)
  let f_lhs : W1p volume (T.subPolyOpens K j) 2 → ℝ := fun u ↦
    r₀ * ∫ x in T.subFacet K j i, ‖subPolyTrace hd T K j i u x‖ ∂μHE[d - 1]
  let f_rhs1 : W1p volume (T.subPolyOpens K j) 2 → ℝ := fun u ↦
    (d : ℝ) * ∫ x in (T.subPolyOpens K j : Set E), ‖W1p.value u x‖
  let f_rhs2 : W1p volume (T.subPolyOpens K j) 2 → ℝ := fun u ↦
    hK * ∫ x in (T.subPolyOpens K j : Set E), ‖W1p.gradient u x‖
  have hlhs_cont : Continuous f_lhs := continuous_const.mul
    ((continuous_integral_norm_lp2 _).comp (subPolyTrace hd T K j i).continuous)
  have hrhs_cont : Continuous (f_rhs1 + f_rhs2) := by
    have hc1 : Continuous f_rhs1 := by
      have heq : f_rhs1 = fun u ↦ (d : ℝ) * ∫ x in (T.subPolyOpens K j : Set E),
          ‖(W1p.valueL (mu := volume) (Omega := T.subPolyOpens K j) (p := 2) u) x‖ := by
        ext u; dsimp only [f_rhs1]; rw [← W1p.valueL_apply]
      rw [heq]; exact continuous_const.mul ((continuous_integral_norm_lp2 _).comp
        (W1p.valueL (mu := volume) (Omega := T.subPolyOpens K j) (p := 2)).continuous)
    have hc2 : Continuous f_rhs2 := by
      have heq : f_rhs2 = fun u ↦ hK * ∫ x in (T.subPolyOpens K j : Set E),
          ‖(W1p.gradientL (mu := volume) (Omega := T.subPolyOpens K j) (p := 2) u) x‖ := by
        ext u; dsimp only [f_rhs2]; rw [← W1p.gradientL_apply]
      rw [heq]; exact continuous_const.mul ((continuous_integral_norm_lp2 _).comp
        (W1p.gradientL (mu := volume) (Omega := T.subPolyOpens K j) (p := 2)).continuous)
    exact hc1.add hc2
  have hdense_le : f_lhs w ≤ (f_rhs1 + f_rhs2) w := by
    refine DenseRange.induction_on hdense w (isClosed_le hlhs_cont hrhs_cont) fun φ ↦ ?_
    set wφ := W1p.restrictL (le_top : T.subPolyOpens K j ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ 2 φ)
    have hval_open : (W1p.value wφ : E → ℝ) =ᵐ[volume.restrict (T.subPolyOpens K j : Set E)]
        (φ : E → ℝ) :=
      W1p.value_restrictL_ofTestFunctionₗ_ae (mu := volume) (p := 2)
        (le_top : T.subPolyOpens K j ≤ ⊤) φ
    have hval_φ : (W1p.value wφ : E → ℝ) =ᵐ[volume.restrict (T.subPoly K j)] (φ : E → ℝ) := by
      rw [← T.coe_subPolyOpens]; exact hval_open
    have hgrad_open : (W1p.gradient wφ : E → E) =ᵐ[volume.restrict (T.subPolyOpens K j : Set E)]
        gradient (φ : E → ℝ) := by
      refine (W1p.gradient_restrictL_ae (le_top : T.subPolyOpens K j ≤ ⊤)
        (W1p.ofTestFunctionₗ volume ⊤ 2 φ)).trans ?_
      refine ae_restrict_of_ae_restrict_of_subset (subset_univ _) ?_
      rw [W1p.gradient_ofTestFunctionₗ]; exact gradientTestFunctionLp_apply_ae (mu := volume) 2 φ
    have htr_φ := subPolyTrace_ae_eq_of_continuousOn hd T K j i φ.continuous.continuousOn hval_φ
    have h1 : ∫ x in T.subFacet K j i, ‖subPolyTrace hd T K j i wφ x‖ ∂μHE[d - 1] =
        ∫ x in T.subFacet K j i, |(φ : E → ℝ) x| ∂μHE[d - 1] := by
      refine integral_congr_ae ?_; filter_upwards [htr_φ] with x hx; rw [hx, Real.norm_eq_abs]
    have h2 : ∫ x in (T.subPolyOpens K j : Set E), ‖W1p.value wφ x‖ =
        ∫ x in T.subPoly K j, |(φ : E → ℝ) x| := by
      rw [← T.coe_subPolyOpens]; refine integral_congr_ae ?_
      filter_upwards [hval_open] with x hx; rw [hx, Real.norm_eq_abs]
    have h3 : ∫ x in (T.subPolyOpens K j : Set E), ‖W1p.gradient wφ x‖ =
        ∫ x in T.subPoly K j, ‖gradient (φ : E → ℝ) x‖ := by
      rw [← T.coe_subPolyOpens]; refine integral_congr_ae ?_
      filter_upwards [hgrad_open] with x hx; rw [hx]
    change f_lhs wφ ≤ f_rhs1 wφ + f_rhs2 wφ
    dsimp only [f_lhs, f_rhs1, f_rhs2]; rw [h1, h2, h3, T.subFacet_def, T.subPoly_def]
    exact smooth_radial_gauss_green_abs_le (T.subNormal_norm K j) (T.subNormal_pairwise_ne K j)
      (T.isBounded_subPoly K j) hr₀ hhK hball hsub i φ
  have hrhs_rew : (f_rhs1 + f_rhs2) w = (d : ℝ) * (∫ x in T.subPoly K j, |W1p.value w x|) +
      hK * (∫ x in T.subPoly K j, ‖W1p.gradient w x‖) := by
    dsimp only [Pi.add_apply, f_rhs1, f_rhs2, E]; simp only [Real.norm_eq_abs, T.coe_subPolyOpens]
  simpa only [f_lhs, Real.norm_eq_abs, hrhs_rew] using hdense_le

private lemma internalSubFacet_trace_ae_eq {d : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (T : PolytopalPartition d Ω) (K : T.Cell)
    (p : Σ j : T.SubCell K, T.SubFacetIdx K j) (hp : p ∈ T.internalSubFacets K)
    (u : W1p volume (T.cell K) 2) :
    subPolyTrace hd T K p.1 p.2 (W1p.restrictL (subPolyLe T K p.1) u) =ᵐ[
      (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict (T.subFacet K p.1 p.2)]
      subPolyTrace hd T K (T.internalPartner K p hp).1 (T.internalPartner K p hp).2
        (W1p.restrictL (subPolyLe T K (T.internalPartner K p hp).1) u) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclideanSpace hd
  let p' := T.internalPartner K p hp
  have hFp_eq : T.subFacet K p'.1 p'.2 = T.subFacet K p.1 p.2 := by
    rw [T.subFacet_def, T.subFacet_def]; exact T.internalPartner_facet_eq K p hp
  have hmid := internalSubFacet_facetTrace_ae_eq T K p hp u
  have h1 : (subPolyTrace hd T K p.1 p.2 (W1p.restrictL (subPolyLe T K p.1) u) :
      EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
      (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict (T.subFacet K p.1 p.2)]
      (W1p.polyhedronFacetTrace two_ne_top (T.isBounded_subPoly K p.1) p.2
        (W1p.restrictL (subPolyLe T K p.1) u) : EuclideanSpace ℝ (Fin d) → ℝ) :=
    Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.one_ne_top
      (by rw [one_smul, finrank_euclideanSpace_fin, T.subFacet_def]) _
  have h2 : (subPolyTrace hd T K p'.1 p'.2 (W1p.restrictL (subPolyLe T K p'.1) u) :
      EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
      (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict (T.subFacet K p'.1 p'.2)]
      (W1p.polyhedronFacetTrace two_ne_top (T.isBounded_subPoly K p'.1) p'.2
        (W1p.restrictL (subPolyLe T K p'.1) u) : EuclideanSpace ℝ (Fin d) → ℝ) :=
    Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.one_ne_top
      (by rw [one_smul, finrank_euclideanSpace_fin, T.subFacet_def]) _
  have h2' : (subPolyTrace hd T K p'.1 p'.2 (W1p.restrictL (subPolyLe T K p'.1) u) :
      EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
      (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict (T.subFacet K p.1 p.2)]
      (have : NeZero d := ⟨T.dim_pos.ne'⟩; W1p.polyhedronFacetTrace (by simp)
        (T.isBounded_subPoly K p'.1) p'.2 (W1p.restrictL (T.subPoly_subset K p'.1) u)) := by
    rw [← hFp_eq]; exact h2
  filter_upwards [h1, hmid, h2'] with x hx1 hx2 hx3
  exact hx1.trans (hx2.trans hx3.symm)

private def ReachableIn {α : Type*} (R : α → α → Prop) : ℕ → α → α → Prop
  | 0, a, b => a = b
  | n + 1, a, b => ReachableIn R n a b ∨ ∃ c, R a c ∧ ReachableIn R n c b

private lemma reachableIn_tail {α : Type*} {R : α → α → Prop} {k : ℕ} {a b c : α}
    (hab : ReachableIn R k a b) (hbc : R b c) : ReachableIn R (k + 1) a c := by
  induction k generalizing a with
  | zero => exact Or.inr ⟨c, hab ▸ hbc, rfl⟩
  | succ k ihk =>
    rcases hab with h1 | ⟨w, haw, hwb⟩
    · exact Or.inl (ihk h1)
    · exact Or.inr ⟨w, haw, ihk hwb⟩

private lemma reachableIn_trans {α : Type*} {R : α → α → Prop} {m₁ m₂ : ℕ} {x y z : α}
    (hxy : ReachableIn R m₁ x y) (hyz : ReachableIn R m₂ y z) :
    ReachableIn R (m₁ + m₂) x z := by
  induction m₁ generalizing x with
  | zero => rw [zero_add]; exact hxy ▸ hyz
  | succ m₁ ihm =>
    rw [Nat.succ_add]
    rcases hxy with h1 | ⟨w, hxw, hwy⟩
    · exact Or.inl (ihm h1)
    · exact Or.inr ⟨w, hxw, ihm hwy⟩

private lemma reachableIn_le_card_of_reflTransGen {α : Type*} [Fintype α] {R : α → α → Prop}
    {a b : α} (h : Relation.ReflTransGen R a b) :
    ∃ n ≤ Fintype.card α, ReachableIn R n a b := by
  have hpath : ∀ n (a b : α), ReachableIn R n a b → ∃ m ≤ Fintype.card α, ReachableIn R m a b := by
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro a b hnab
      by_cases hle : n ≤ Fintype.card α
      · exact ⟨n, hle, hnab⟩
      · push Not at hle
        have hex_seq : ∀ k (x y : α), ReachableIn R k x y →
            ∃ f : Fin (k + 1) → α, f 0 = x ∧ f (Fin.last k) = y ∧
              ∀ i : Fin k, f i.castSucc = f i.succ ∨ R (f i.castSucc) (f i.succ) := by
          intro k; induction k with
          | zero => intro x y hxy; exact ⟨fun _ ↦ x, rfl, hxy, fun i ↦ Fin.elim0 i⟩
          | succ k ihk =>
            intro x y hxy; rcases hxy with hsame | ⟨c, hxc, hcy⟩
            · obtain ⟨f, hf0, hfl, hstep⟩ := ihk x y hsame
              refine ⟨Fin.cons x f, rfl, by simpa using hfl, fun i ↦ ?_⟩
              exact Fin.cases (Or.inl (by simp [hf0])) (fun j ↦ by simpa using hstep j) i
            · obtain ⟨f, hf0, hfl, hstep⟩ := ihk c y hcy
              refine ⟨Fin.cons x f, rfl, by simpa using hfl, fun i ↦ ?_⟩
              exact Fin.cases (Or.inr (by simpa [hf0] using hxc)) (fun j ↦ by simpa using hstep j) i
        obtain ⟨f, hf0, hfl, hstep⟩ := hex_seq n a b hnab
        have hnot_inj : ¬ Function.Injective f := fun hinj ↦ by
          have hc := Fintype.card_le_of_injective f hinj; rw [Fintype.card_fin] at hc; omega
        obtain ⟨i, j, hfij, hij_ne⟩ := Function.not_injective_iff.1 hnot_inj
        have hdrop : ∀ (p q : Fin (n + 1)), p ≤ q → ReachableIn R (q.1 - p.1) (f p) (f q) := by
          intro p q hpq; obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hpq
          induction d generalizing q with
          | zero => have hpq_eq : p = q := Fin.ext (by omega); subst hpq_eq; simp [ReachableIn]
          | succ d ihd =>
            let q' : Fin (n + 1) := ⟨p.1 + d, by omega⟩
            have hrec := ihd q' (Fin.le_def.2 (by simp [q'])) (by simp [q'])
            rw [show q'.1 - p.1 = d by simp [q']] at hrec; rw [show q.1 - p.1 = d + 1 by omega]
            let idx : Fin n := ⟨p.1 + d, by omega⟩
            have hs1 : idx.castSucc = q' := Fin.ext (by simp [idx, q'])
            have hs2 : idx.succ = q := Fin.ext (by simp [idx]; omega)
            rcases hstep idx with heq | hrel
            · rw [hs1, hs2] at heq; left; rwa [← heq]
            · rw [hs1, hs2] at hrel; exact reachableIn_tail hrec hrel
        wlog hlt : i < j generalizing i j
        · exact this j i hfij.symm hij_ne.symm (lt_of_le_of_ne (le_of_not_gt hlt) hij_ne.symm)
        have h1 := hdrop 0 i (Fin.zero_le i); have h2 := hdrop j (Fin.last n) (Fin.le_last j)
        rw [hf0, hfij] at h1; rw [hfl] at h2
        exact ih _ (by simp; omega) a b (reachableIn_trans h1 h2)
  have hraw : ∃ n, ReachableIn R n a b := by
    induction h with
    | refl => exact ⟨0, rfl⟩
    | tail _ hbc ih => obtain ⟨n, hn⟩ := ih; exact ⟨n + 1, reachableIn_tail hn hbc⟩
  obtain ⟨n, hn⟩ := hraw; exact hpath n a b hn

private lemma cell_poincare_from_subCell_means {d N_sub : ℕ} {ρ₀ : ℝ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} (T : PolytopalPartition d Ω)
    (hreg : T.IsShapeRegular N_sub ρ₀) (K : T.Cell) (u : W1p volume (T.cell K) 2)
    {C_sub C_step C_P : ℝ}
    (hCP_sq : 2 * (N_sub : ℝ) * C_sub ^ 2 + 2 * (N_sub : ℝ) ^ 2 * C_step ^ 2 ≤ C_P ^ 2)
    (hCP_nn : 0 ≤ C_P)
    (hsub_l2 : ∀ j : T.SubCell K,
      ∫ x in T.subPoly K j, (W1p.value u x - ⨍ y in T.subPoly K j, W1p.value u y) ^ 2 ≤
        (C_sub * T.cellDiam K * ‖W1p.gradient u‖) ^ 2)
    (hpair_diff : ∀ j₁ j₂ : T.SubCell K,
      Real.sqrt (volume.real (T.cell K : Set (EuclideanSpace ℝ (Fin d)))) *
        |(⨍ y in T.subPoly K j₂, W1p.value u y) - (⨍ y in T.subPoly K j₁, W1p.value u y)| ≤
        (N_sub : ℝ) * C_step * T.cellDiam K * ‖W1p.gradient u‖) :
    ‖W1p.value u - polyToCellLp (T.cell K) (T.cell_isBounded K) 0
      ⟨fun _ ↦ ⨍ x in (T.cell K : Set _), W1p.value u x,
       mem_polyFunSubmodule_zero_iff.2 ⟨_, rfl⟩⟩‖ ≤
      C_P * T.cellDiam K * ‖W1p.gradient u‖ := by
  let E := EuclideanSpace ℝ (Fin d)
  let hK : ℝ := T.cellDiam K
  let vK : ℝ := volume.real (T.cell K : Set E)
  have hhK : 0 < hK := T.cellDiam_pos K
  have hcell_fin : volume (T.cell K : Set E) ≠ ⊤ := (T.cell_isBounded K).measure_lt_top.ne
  have hvK : 0 < vK := ENNReal.toReal_pos
    (Measure.measure_pos_of_nonempty_interior volume
      (by rw [(T.cell K).isOpen.interior_eq]; exact T.cell_nonempty K)).ne' hcell_fin
  have : IsFiniteMeasure (volume.restrict (T.cell K : Set E)) := isFiniteMeasure_cell T K
  let m : T.SubCell K → ℝ := fun j ↦ ⨍ x in T.subPoly K j, W1p.value u x
  let mK : ℝ := ⨍ x in (T.cell K : Set E), W1p.value u x
  have hint_u : IntegrableOn (W1p.value u) (T.cell K : Set E) volume :=
    ((Lp.memLp (W1p.value u)).mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2)).integrable (by norm_num)
  have hvol_decomp : vK = ∑ j : T.SubCell K, volume.real (T.subPoly K j) := by
    simpa [vK, setIntegral_const, smul_eq_mul] using
      T.sum_setIntegral_subPoly_eq K (integrableOn_const (C := (1 : ℝ)) (hs := hcell_fin))
  have hmK_decomp : vK * mK = ∑ j : T.SubCell K, volume.real (T.subPoly K j) * m j := by
    have h1 := T.sum_setIntegral_subPoly_eq K hint_u
    have hlhs : ∫ x in (T.cell K : Set E), W1p.value u x = vK * mK := by
      have hvK' : 0 < volume.real (T.cell K : Set E) := hvK
      dsimp only [vK, mK]; rw [setAverage_eq, smul_eq_mul]; field_simp [hvK'.ne']
    have hrhs : ∀ j : T.SubCell K, ∫ x in T.subPoly K j, W1p.value u x =
        volume.real (T.subPoly K j) * m j := fun j ↦ by
      dsimp only [m]; rw [setAverage_eq, smul_eq_mul]
      by_cases h0 : volume.real (T.subPoly K j) = 0
      · have hmeas0 : volume (T.subPoly K j) = 0 := by
          rw [measureReal_def] at h0
          exact ((ENNReal.toReal_eq_zero_iff _).1 h0).resolve_right
            (T.isBounded_subPoly K j).measure_lt_top.ne
        rw [h0, zero_mul, Measure.restrict_eq_zero.2 hmeas0, integral_zero_measure]
      · field_simp [h0]
    rw [hlhs] at h1; simp_rw [hrhs] at h1; exact h1
  have hm_cell_diff : ∀ j₁ : T.SubCell K,
      Real.sqrt vK * |m j₁ - mK| ≤ (N_sub : ℝ) * C_step * hK * ‖W1p.gradient u‖ := fun j₁ ↦ by
    have hmul_id : vK * (m j₁ - mK) =
        ∑ j₂ : T.SubCell K, volume.real (T.subPoly K j₂) * (m j₁ - m j₂) := by
      rw [mul_sub, hmK_decomp, hvol_decomp, Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j₂ _ ↦ by ring
    have habs_id : vK * |m j₁ - mK| ≤
        ∑ j₂ : T.SubCell K, volume.real (T.subPoly K j₂) * |m j₁ - m j₂| := by
      rw [← abs_of_pos hvK, ← abs_mul, hmul_id]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j₂ _ ↦ ?_)
      rw [abs_mul, abs_of_nonneg measureReal_nonneg]
    have hsum_le : Real.sqrt vK * (vK * |m j₁ - mK|) ≤
        vK * ((N_sub : ℝ) * C_step * hK * ‖W1p.gradient u‖) := by
      calc Real.sqrt vK * (vK * |m j₁ - mK|)
          ≤ Real.sqrt vK * ∑ j₂ : T.SubCell K, volume.real (T.subPoly K j₂) * |m j₁ - m j₂| :=
            mul_le_mul_of_nonneg_left habs_id (Real.sqrt_nonneg _)
        _ = ∑ j₂ : T.SubCell K, volume.real (T.subPoly K j₂) * (Real.sqrt vK * |m j₁ - m j₂|) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ ≤ ∑ j₂ : T.SubCell K, volume.real (T.subPoly K j₂) *
              ((N_sub : ℝ) * C_step * hK * ‖W1p.gradient u‖) :=
            Finset.sum_le_sum fun j₂ _ ↦
              mul_le_mul_of_nonneg_left (hpair_diff j₂ j₁) measureReal_nonneg
        _ = vK * ((N_sub : ℝ) * C_step * hK * ‖W1p.gradient u‖) := by
          rw [← Finset.sum_mul, ← hvol_decomp]
    nlinarith [Real.sqrt_nonneg vK, hvK]
  let qK : Module.polyFunSubmodule E 0 := ⟨fun _ ↦ mK, mem_polyFunSubmodule_zero_iff.2 ⟨mK, rfl⟩⟩
  have hnorm_sq : ‖W1p.value u - polyToCellLp (T.cell K) (T.cell_isBounded K) 0 qK‖ ^ 2 =
      ∫ x in (T.cell K : Set E), (W1p.value u x - mK) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (W1p.value u) (polyToCellLp (T.cell K) (T.cell_isBounded K) 0 qK),
      coeFn_polyToCellLp_ae (T.cell K) (T.cell_isBounded K) 0 qK] with x hx1 hx2
    rw [real_inner_self_eq_norm_sq, hx1, Pi.sub_apply, hx2, Real.norm_eq_abs, sq_abs]
  have hint_sq : IntegrableOn (fun x ↦ (W1p.value u x - mK) ^ 2) (T.cell K : Set E) volume := by
    refine (Lp.memLp ((W1p.value u) - polyToCellLp (T.cell K) (T.cell_isBounded K) 0 qK)
      ).norm.integrable_sq.congr ?_
    filter_upwards [Lp.coeFn_sub (W1p.value u) (polyToCellLp (T.cell K) (T.cell_isBounded K) 0 qK),
      coeFn_polyToCellLp_ae (T.cell K) (T.cell_isBounded K) 0 qK] with x hx1 hx2
    rw [hx1, Pi.sub_apply, hx2, Real.norm_eq_abs, sq_abs]
  have hsub_tot : ∀ j : T.SubCell K, ∫ x in T.subPoly K j, (W1p.value u x - mK) ^ 2 ≤
      2 * (C_sub * hK * ‖W1p.gradient u‖) ^ 2 +
        2 * volume.real (T.subPoly K j) * (m j - mK) ^ 2 := by
    intro j
    have hint1 : IntegrableOn (fun x ↦ 2 * (W1p.value u x - m j) ^ 2) (T.subPoly K j) volume := by
      let qj : Module.polyFunSubmodule E 0 :=
        ⟨fun _ ↦ m j, mem_polyFunSubmodule_zero_iff.2 ⟨m j, rfl⟩⟩
      let hdiff := (W1p.value u) - polyToCellLp (T.cell K) (T.cell_isBounded K) 0 qj
      refine ((IntegrableOn.mono_set (f := fun x ↦ ‖hdiff x‖ ^ 2)
        (Lp.memLp hdiff).norm.integrable_sq (T.subPoly_subset K j)).congr ?_).const_mul 2
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (T.subPoly_subset K j)
          (Lp.coeFn_sub (W1p.value u) (polyToCellLp (T.cell K) (T.cell_isBounded K) 0 qj)),
        ae_restrict_of_ae_restrict_of_subset (T.subPoly_subset K j)
          (coeFn_polyToCellLp_ae (T.cell K) (T.cell_isBounded K) 0 qj)] with x hx1 hx2
      rw [hx1, Pi.sub_apply, hx2, Real.norm_eq_abs, sq_abs]
    have hint2 : IntegrableOn (fun _ : E ↦ 2 * (m j - mK) ^ 2) (T.subPoly K j) volume :=
      integrableOn_const (C := 2 * (m j - mK) ^ 2) (hs :=
        (T.isBounded_subPoly K j).measure_lt_top.ne)
    have h_step1 : ∫ x in T.subPoly K j, (W1p.value u x - mK) ^ 2 ≤
        ∫ x in T.subPoly K j, (2 * (W1p.value u x - m j) ^ 2 + 2 * (m j - mK) ^ 2) :=
      setIntegral_mono_on (hint_sq.mono_set (T.subPoly_subset K j)) (hint1.add hint2)
        (T.isOpen_subPoly K j).measurableSet fun x _ ↦ by
          have h1 : W1p.value u x - mK = (W1p.value u x - m j) + (m j - mK) := by ring
          rw [h1]; nlinarith [sq_nonneg ((W1p.value u x - m j) - (m j - mK))]
    rw [integral_add hint1 hint2, integral_const_mul (2 : ℝ) (fun x ↦ (W1p.value u x - m j) ^ 2),
      setIntegral_const, smul_eq_mul] at h_step1
    have h_step2 := mul_le_mul_of_nonneg_left (hsub_l2 j) zero_le_two
    dsimp only [hK, m] at h_step1 h_step2 ⊢; linarith
  have hcard : (Fintype.card (T.SubCell K) : ℝ) ≤ N_sub := Nat.cast_le.2 (hreg.2.2.1 K)
  have hmean_sum : ∑ j : T.SubCell K, 2 * volume.real (T.subPoly K j) * (m j - mK) ^ 2 ≤
      2 * ((N_sub : ℝ) * C_step * hK * ‖W1p.gradient u‖) ^ 2 := by
    have hterm : ∀ j : T.SubCell K, 2 * volume.real (T.subPoly K j) * (m j - mK) ^ 2 ≤
        2 * ((N_sub : ℝ) * C_step * hK * ‖W1p.gradient u‖) ^ 2 *
          (volume.real (T.subPoly K j) / vK) := fun j ↦ by
      have hs := mul_self_le_mul_self (by positivity) (hm_cell_diff j)
      have hsqK : Real.sqrt vK * Real.sqrt vK = vK := Real.mul_self_sqrt hvK.le
      have hsq_mj : vK * (m j - mK) ^ 2 ≤ ((N_sub : ℝ) * C_step * hK * ‖W1p.gradient u‖) ^ 2 := by
        have habs_sq : |m j - mK| * |m j - mK| = (m j - mK) ^ 2 := by rw [← sq, sq_abs]
        nlinarith [sq_nonneg (m j - mK)]
      have hdiv := (le_div_iff₀' hvK).2 hsq_mj
      calc 2 * volume.real (T.subPoly K j) * (m j - mK) ^ 2
          ≤ 2 * volume.real (T.subPoly K j) *
              (((N_sub : ℝ) * C_step * hK * ‖W1p.gradient u‖) ^ 2 / vK) :=
            mul_le_mul_of_nonneg_left hdiv (by positivity)
        _ = 2 * ((N_sub : ℝ) * C_step * hK * ‖W1p.gradient u‖) ^ 2 *
              (volume.real (T.subPoly K j) / vK) := by ring
    calc ∑ j : T.SubCell K, 2 * volume.real (T.subPoly K j) * (m j - mK) ^ 2
        ≤ ∑ j : T.SubCell K, 2 * ((N_sub : ℝ) * C_step * hK * ‖W1p.gradient u‖) ^ 2 *
            (volume.real (T.subPoly K j) / vK) := Finset.sum_le_sum fun j _ ↦ hterm j
      _ = 2 * ((N_sub : ℝ) * C_step * hK * ‖W1p.gradient u‖) ^ 2 *
            ((∑ j : T.SubCell K, volume.real (T.subPoly K j)) / vK) := by
          rw [← Finset.mul_sum, ← Finset.sum_div]
      _ = 2 * ((N_sub : ℝ) * C_step * hK * ‖W1p.gradient u‖) ^ 2 := by
          rw [← hvol_decomp, div_self hvK.ne']; ring
  have hsum_bound : ∫ x in (T.cell K : Set E), (W1p.value u x - mK) ^ 2 ≤
      (C_P * hK * ‖W1p.gradient u‖) ^ 2 := by
    calc ∫ x in (T.cell K : Set E), (W1p.value u x - mK) ^ 2
        = ∑ j : T.SubCell K, ∫ x in T.subPoly K j, (W1p.value u x - mK) ^ 2 :=
          T.sum_setIntegral_subPoly_eq K hint_sq
      _ ≤ ∑ j : T.SubCell K, (2 * (C_sub * hK * ‖W1p.gradient u‖) ^ 2 +
            2 * volume.real (T.subPoly K j) * (m j - mK) ^ 2) :=
              Finset.sum_le_sum fun j _ ↦ hsub_tot j
      _ = (Fintype.card (T.SubCell K) : ℝ) * (2 * (C_sub * hK * ‖W1p.gradient u‖) ^ 2) +
            ∑ j : T.SubCell K, 2 * volume.real (T.subPoly K j) * (m j - mK) ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ (N_sub : ℝ) * (2 * (C_sub * hK * ‖W1p.gradient u‖) ^ 2) +
            2 * ((N_sub : ℝ) * C_step * hK * ‖W1p.gradient u‖) ^ 2 :=
          add_le_add (mul_le_mul_of_nonneg_right hcard (by positivity)) hmean_sum
      _ = (2 * (N_sub : ℝ) * C_sub ^ 2 + 2 * (N_sub : ℝ) ^ 2 * C_step ^ 2) *
            (hK * ‖W1p.gradient u‖) ^ 2 := by ring
      _ ≤ C_P ^ 2 * (hK * ‖W1p.gradient u‖) ^ 2 := mul_le_mul_of_nonneg_right hCP_sq (sq_nonneg _)
      _ = (C_P * hK * ‖W1p.gradient u‖) ^ 2 := by ring
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 (hnorm_sq.trans_le hsum_bound)

private lemma subCell_mean_step_le {d N_sub : ℕ} {ρ₀ : ℝ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} (T : PolytopalPartition d Ω)
    (hreg : T.IsShapeRegular N_sub ρ₀) (K : T.Cell) (u : W1p volume (T.cell K) 2)
    (hbound_side : ∀ (j : T.SubCell K) (i : T.SubFacetIdx K j),
      (ρ₀ * T.cellDiam K) * ∫ x in T.subFacet K j i,
        |subPolyTrace hd T K j i (W1p.restrictL (subPolyLe T K j) u -
          W1p.const (⨍ y in T.subPoly K j, W1p.value u y)) x| ∂μHE[d - 1] ≤
      Real.sqrt (volume.real (T.cell K : Set (EuclideanSpace ℝ (Fin d)))) *
        ((d : ℝ) * ρ₀⁻¹ ^ d + 1) * T.cellDiam K * ‖W1p.gradient u‖)
    (p : Σ j : T.SubCell K, T.SubFacetIdx K j) (hp : p ∈ T.internalSubFacets K)
    (hfacet_area : (ρ₀ * T.cellDiam K) ^ (d - 1) ≤ (μHE[d - 1]).real (T.subFacet K p.1 p.2)) :
    Real.sqrt (volume.real (T.cell K : Set (EuclideanSpace ℝ (Fin d)))) *
      |(⨍ x in T.subPoly K (T.internalPartner K p hp).1, W1p.value u x) -
       (⨍ x in T.subPoly K p.1, W1p.value u x)| ≤
    (2 * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) * ρ₀⁻¹ ^ d *
      ((d : ℝ) * ρ₀⁻¹ ^ d + 1)) * T.cellDiam K * ‖W1p.gradient u‖ := by
  let E := EuclideanSpace ℝ (Fin d)
  let hK : ℝ := T.cellDiam K; let vK : ℝ := volume.real (T.cell K : Set E)
  have hhK : 0 < hK := T.cellDiam_pos K; have hρ₀ : 0 < ρ₀ := hreg.1
  have hvK : 0 < vK := ENNReal.toReal_pos
    (Measure.measure_pos_of_nonempty_interior volume
      (by rw [(T.cell K).isOpen.interior_eq]; exact T.cell_nonempty K)).ne'
    (T.cell_isBounded K).measure_lt_top.ne
  have : IsFiniteMeasure (volume.restrict (T.subPolyOpens K p.1 : Set E)) :=
    isFiniteMeasure_subPolyOpens T K p.1
  let p' := T.internalPartner K p hp
  have : IsFiniteMeasure (volume.restrict (T.subPolyOpens K p'.1 : Set E)) :=
    isFiniteMeasure_subPolyOpens T K p'.1
  let Fp := T.subFacet K p.1 p.2
  have hFp_eq : T.subFacet K p'.1 p'.2 = Fp := by
    dsimp only [Fp]; rw [T.subFacet_def, T.subFacet_def]; exact T.internalPartner_facet_eq K p hp
  have : IsFiniteMeasure ((μHE[d - 1] : Measure E).restrict Fp) :=
    isFiniteMeasure_subFacet T K p.1 p.2
  let μF := (μHE[d - 1] : Measure E).restrict Fp
  let m : T.SubCell K → ℝ := fun j ↦ ⨍ x in T.subPoly K j, W1p.value u x
  let u₁ := W1p.restrictL (subPolyLe T K p.1) u; let u₂ := W1p.restrictL (subPolyLe T K p'.1) u
  let w₁ := u₁ - W1p.const (m p.1); let w₂ := u₂ - W1p.const (m p'.1)
  let castFp : Lp ℝ 2 ((μHE[d -
    1] : Measure E).restrict (T.subFacet K p'.1 p'.2)) →L[ℝ] Lp ℝ 2 μF :=
    Lp.LpToLpOfMeasureLeSMul (c := 1) ENNReal.one_ne_top (by rw [one_smul, hFp_eq])
  let T₁ := subPolyTrace hd T K p.1 p.2; let T₂ := subPolyTrace hd T K p'.1 p'.2
  let T₂' := castFp.comp T₂
  have hT₂'_ae : ∀ v, (T₂' v : E → ℝ) =ᵐ[μF] (T₂ v : E → ℝ) := fun v ↦
    Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.one_ne_top (by rw [one_smul, hFp_eq]) (T₂ v)
  have htr_const₁ : (T₁ (W1p.const (m p.1)) : E → ℝ) =ᵐ[μF] fun _ ↦ m p.1 :=
    subPolyTrace_ae_eq_of_continuousOn hd T K p.1 p.2 continuousOn_const
      (by rw [← T.coe_subPolyOpens]
          filter_upwards [Lp.coeFn_const 2 (volume.restrict (T.subPolyOpens K p.1 : Set E)) (m p.1)]
            with x hx; rw [W1p.value_const, hx]; rfl)
  have htr_const₂ : (T₂' (W1p.const (m p'.1)) : E → ℝ) =ᵐ[μF] fun _ ↦ m p'.1 :=
    (hT₂'_ae _).trans (by
      dsimp only [μF]; rw [← hFp_eq]
      exact subPolyTrace_ae_eq_of_continuousOn hd T K p'.1 p'.2 continuousOn_const
        (by rw [← T.coe_subPolyOpens]
            filter_upwards [Lp.coeFn_const 2
              (volume.restrict (T.subPolyOpens K p'.1 : Set E)) (m p'.1)]
              with x hx; rw [W1p.value_const, hx]; rfl))
  have htr_jump : (μHE[d - 1]).real Fp * |m p'.1 - m p.1| ≤
      (∫ x in Fp, |T₁ w₁ x| ∂μHE[d - 1]) +
        (∫ x in T.subFacet K p'.1 p'.2, |T₂ w₂ x| ∂μHE[d - 1]) := by
    have hjump_ae : (T₁ u₁ : E → ℝ) =ᵐ[μF] (T₂' u₂ : E → ℝ) :=
      (internalSubFacet_trace_ae_eq hd T K p hp u).trans (hT₂'_ae u₂).symm
    have hdiff_ae : ∀ᵐ x ∂μF, |m p'.1 - m p.1| ≤ |T₁ w₁ x| + |T₂' w₂ x| := by
      filter_upwards [hjump_ae,
        EventuallyEq.of_eq (congrArg (⇑) (map_sub T₁ u₁ (W1p.const (m p.1)))),
        Lp.coeFn_sub (T₁ u₁) (T₁ (W1p.const (m p.1))),
        EventuallyEq.of_eq (congrArg (⇑) (map_sub T₂' u₂ (W1p.const (m p'.1)))),
        Lp.coeFn_sub (T₂' u₂) (T₂' (W1p.const (m p'.1))), htr_const₁, htr_const₂] with
        x hjump hsub1 hsub1' hsub2 hsub2' hc1 hc2
      rw [hsub1, hsub1', Pi.sub_apply, hc1, hsub2, hsub2', Pi.sub_apply, hc2, hjump]
      calc |m p'.1 - m p.1| = |(T₂' u₂ x - m p.1) - (T₂' u₂ x - m p'.1)| := by ring_nf
        _ ≤ |T₂' u₂ x - m p.1| + |T₂' u₂ x - m p'.1| := abs_sub _ _
    have hint_w1 : Integrable (fun x ↦ |T₁ w₁ x|) μF :=
      ((Lp.memLp (T₁ w₁)).mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤
        2)).integrable (by norm_num) |>.norm
    have hint_w2 : Integrable (fun x ↦ |T₂' w₂ x|) μF :=
      ((Lp.memLp (T₂' w₂)).mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤
        2)).integrable (by norm_num) |>.norm
    have hmono := integral_mono_ae (integrable_const _) (hint_w1.add hint_w2) hdiff_ae
    simp only [Pi.add_apply] at hmono
    have hconst_lhs : ∫ _ : E in Fp, |m p'.1 - m p.1| ∂μHE[d - 1] =
        (μHE[d - 1]).real Fp * |m p'.1 - m p.1| := by rw [setIntegral_const, smul_eq_mul]
    have hadd_rhs : ∫ x in Fp, (|T₁ w₁ x| + |T₂' w₂ x|) ∂μHE[d - 1] =
        (∫ x in Fp, |T₁ w₁ x| ∂μHE[d - 1]) +
          (∫ x in T.subFacet K p'.1 p'.2, |T₂ w₂ x| ∂μHE[d - 1]) := by
      rw [integral_add hint_w1 hint_w2]; congr 1
      have h1 : ∫ x in Fp, |T₂' w₂ x| ∂μHE[d - 1] = ∫ x in Fp, |T₂ w₂ x| ∂μHE[d - 1] := by
        refine integral_congr_ae ?_; filter_upwards [hT₂'_ae w₂] with x hx; rw [hx]
      rw [h1, ← hFp_eq]
    rwa [hconst_lhs, hadd_rhs] at hmono
  have hpow_d : (ρ₀ * hK) ^ d ≤ (ρ₀ * hK) * (μHE[d - 1]).real Fp := by
    cases d with
    | zero => omega
    | succ d' => simp only [Nat.add_sub_cancel,
      pow_succ']; exact mul_le_mul_of_nonneg_left hfacet_area (by positivity)
  have hcomb : (ρ₀ * hK) ^ d * |m p'.1 - m p.1| ≤
      2 * Real.sqrt vK * ((d : ℝ) * ρ₀⁻¹ ^ d + 1) * hK * ‖W1p.gradient u‖ := by
    have hb1 := hbound_side p.1 p.2; have hb2 := hbound_side p'.1 p'.2
    calc (ρ₀ * hK) ^ d * |m p'.1 - m p.1|
        ≤ ((ρ₀ * hK) * (μHE[d - 1]).real Fp) * |m p'.1 - m p.1| :=
          mul_le_mul_of_nonneg_right hpow_d (abs_nonneg _)
      _ = (ρ₀ * hK) * ((μHE[d - 1]).real Fp * |m p'.1 - m p.1|) := by ring
      _ ≤ (ρ₀ * hK) * ((∫ x in Fp, |T₁ w₁ x| ∂μHE[d - 1]) +
            (∫ x in T.subFacet K p'.1 p'.2, |T₂ w₂ x| ∂μHE[d - 1])) :=
          mul_le_mul_of_nonneg_left htr_jump (by positivity)
      _ ≤ 2 * Real.sqrt vK * ((d : ℝ) * ρ₀⁻¹ ^ d + 1) * hK * ‖W1p.gradient u‖ := by
          dsimp only [T₁, T₂, w₁, w₂, u₁, u₂, p', hK, vK, m] at htr_jump hb1 hb2 ⊢; linarith
  have hK_over_hd : vK / hK ^ d ≤ volume.real (Metric.ball (0 : E) 1) :=
    (div_le_iff₀ (pow_pos hhK d)).2 (cell_volume_real_le T K)
  have hden_pos : 0 < (ρ₀ * hK) ^ d := pow_pos (mul_pos hρ₀ hhK) d
  calc Real.sqrt vK * |m p'.1 - m p.1|
      = (Real.sqrt vK / (ρ₀ * hK) ^ d) * ((ρ₀ * hK) ^ d * |m p'.1 - m p.1|) := by
        field_simp [hden_pos.ne']
    _ ≤ (Real.sqrt vK / (ρ₀ * hK) ^ d) *
          (2 * Real.sqrt vK * ((d : ℝ) * ρ₀⁻¹ ^ d + 1) * hK * ‖W1p.gradient u‖) :=
        mul_le_mul_of_nonneg_left hcomb (by positivity)
    _ = 2 * (vK / hK ^ d) * ρ₀⁻¹ ^ d * ((d : ℝ) * ρ₀⁻¹ ^ d + 1) * hK * ‖W1p.gradient u‖ := by
        have hsq_K : Real.sqrt vK * Real.sqrt vK = vK := Real.mul_self_sqrt hvK.le
        rw [mul_pow]; calc (Real.sqrt vK / (ρ₀ ^ d * hK ^ d)) *
              (2 * Real.sqrt vK * ((d : ℝ) * ρ₀⁻¹ ^ d + 1) * hK * ‖W1p.gradient u‖)
            = 2 * ((Real.sqrt vK * Real.sqrt vK) / hK ^ d) * (ρ₀ ^ d)⁻¹ *
                ((d : ℝ) * ρ₀⁻¹ ^ d + 1) * hK * ‖W1p.gradient u‖ := by ring
          _ = 2 * (vK / hK ^ d) * ρ₀⁻¹ ^ d * ((d : ℝ) * ρ₀⁻¹ ^ d + 1) * hK * ‖W1p.gradient u‖ := by
              rw [hsq_K, inv_pow]
    _ ≤ (2 * volume.real (Metric.ball (0 : E) 1) * ρ₀⁻¹ ^ d * ((d : ℝ) * ρ₀⁻¹ ^ d + 1)) * hK *
          ‖W1p.gradient u‖ := by gcongr

/-- **Cellwise Poincaré--Wirtinger inequality on `PolytopalPartition`.** For every spatial
dimension `d ≥ 1`, combinatorial bound `N_sub`, and shape-regularity parameter `ρ₀ > 0`, there
exists a constant `C_P > 0` depending only on `(d, N_sub, ρ₀)` such that every cell `K` of a
shape-regular polytopal partition satisfies
`‖u - ū_K‖_{L²(K)} ≤ C_P * h_K * ‖∇u‖_{L²(K)}` for all `u ∈ W^{1,2}(K)`. -/
theorem exists_cell_poincare_wirtinger_const (d N_sub : ℕ) (ρ₀ : ℝ) (hd : 0 < d) (hρ₀ : 0 < ρ₀) :
    ∃ C_P > 0, ∀ {Ω : Opens (EuclideanSpace ℝ (Fin d))} (T : PolytopalPartition d Ω),
      T.IsShapeRegular N_sub ρ₀ → ∀ (K : T.Cell) (u : W1p volume (T.cell K) 2),
        ‖W1p.value u - polyToCellLp (T.cell K) (T.cell_isBounded K) 0
          ⟨fun _ ↦ ⨍ x in (T.cell K : Set _), W1p.value u x,
           mem_polyFunSubmodule_zero_iff.2 ⟨_, rfl⟩⟩‖ ≤
          C_P * T.cellDiam K * ‖W1p.gradient u‖ := by
  let E := EuclideanSpace ℝ (Fin d)
  let V_ball : ℝ := volume.real (Metric.ball (0 : E) 1)
  have hVb : 0 < V_ball := unitBall_volume_real_pos d
  let C_sub : ℝ := ρ₀⁻¹ ^ d
  let C_step : ℝ := 2 * V_ball * ρ₀⁻¹ ^ d * ((d : ℝ) * C_sub + 1)
  let C_P : ℝ := Real.sqrt (2 * (N_sub : ℝ) * C_sub ^ 2 + 2 * (N_sub : ℝ) ^ 2 * C_step ^ 2) + 1
  refine ⟨C_P, by positivity, fun {Ω} T hreg K u ↦ ?_⟩
  let hK : ℝ := T.cellDiam K; let vK : ℝ := volume.real (T.cell K : Set E)
  have hhK : 0 < hK := T.cellDiam_pos K
  have hcell_fin : volume (T.cell K : Set E) ≠ ⊤ := (T.cell_isBounded K).measure_lt_top.ne
  let m : T.SubCell K → ℝ := fun j ↦ ⨍ x in T.subPoly K j, W1p.value u x
  have hsqrt_sub_le : ∀ j : T.SubCell K,
      Real.sqrt ((volume.restrict (T.subPolyOpens K j : Set E)).real Set.univ) ≤ Real.sqrt vK :=
    fun j ↦ Real.sqrt_le_sqrt (by
      rw [measureReal_def, Measure.restrict_apply_univ, T.coe_subPolyOpens]
      exact ENNReal.toReal_mono hcell_fin (measure_mono (T.subPoly_subset K j)))
  have hsub_l2 : ∀ j : T.SubCell K,
      ∫ x in T.subPoly K j, (W1p.value u x - m j) ^ 2 ≤ (C_sub * hK * ‖W1p.gradient u‖) ^ 2 := by
    intro j
    have : IsFiniteMeasure (volume.restrict (T.subPoly K j)) := isFiniteMeasure_subPoly T K j
    have : IsFiniteMeasure (volume.restrict (T.subPolyOpens K j : Set E)) :=
      isFiniteMeasure_subPolyOpens T K j
    let uj := W1p.restrictL (subPolyLe T K j) u
    let diffj := W1p.value uj - Lp.const 2 (volume.restrict (T.subPolyOpens K j : Set E)) (m j)
    have hsq : ‖diffj‖ ^ 2 ≤ (C_sub * hK * ‖W1p.gradient u‖) ^ 2 := by
      rw [sq, sq]; exact mul_self_le_mul_self (norm_nonneg _)
        (subPoly_poincare_wirtinger T hreg K j u)
    have hval_sq : ∫ x in T.subPoly K j, (W1p.value u x - m j) ^ 2 = ‖diffj‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def, ← T.coe_subPolyOpens]
      refine integral_congr_ae ?_
      filter_upwards [W1p.value_restrictL_ae (subPolyLe T K j) u,
        Lp.coeFn_sub (W1p.value uj)
          (Lp.const 2 (volume.restrict (T.subPolyOpens K j : Set E)) (m j)),
        Lp.coeFn_const 2 (volume.restrict (T.subPolyOpens K j : Set E)) (m j)] with x hx1 hx2 hx3
      change (W1p.value u x - m j) ^ 2 = ⟪diffj x, diffj x⟫
      rw [hx2, Pi.sub_apply, hx1, hx3, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]; rfl
    linarith
  have hbound_side : ∀ (j : T.SubCell K) (i : T.SubFacetIdx K j),
      (ρ₀ * hK) * ∫ x in T.subFacet K j i,
        |subPolyTrace hd T K j i (W1p.restrictL (subPolyLe T K j) u - W1p.const (m j)) x| ∂μHE[d -
          1] ≤
      Real.sqrt vK * ((d : ℝ) * C_sub + 1) * hK * ‖W1p.gradient u‖ := fun j i ↦ by
    obtain ⟨x₀, hball₀⟩ := hreg.2.2.2.2.2.1 K j
    have hsub₀ : T.subPoly K j ⊆ Metric.closedBall x₀ hK := fun x hx ↦ by
      rw [Metric.mem_closedBall]
      exact Metric.dist_le_diam_of_mem (T.cell_isBounded K) (T.subPoly_subset K j hx)
        (T.subPoly_subset K j (hball₀ (Metric.mem_ball_self (mul_pos hρ₀ hhK))))
    let uj := W1p.restrictL (subPolyLe T K j) u; let wj := uj - W1p.const (m j)
    let diffj := W1p.value uj - Lp.const 2 (volume.restrict (T.subPolyOpens K j : Set E)) (m j)
    have hsub_l1 : ∫ x in T.subPoly K j, |W1p.value u x - m j| ≤
        Real.sqrt vK * (C_sub * hK * ‖W1p.gradient u‖) := by
      have hint_eq : ∫ x in T.subPoly K j, |W1p.value u x - m j| =
          ∫ x in (T.subPolyOpens K j : Set E), ‖diffj x‖ := by
        rw [← T.coe_subPolyOpens]; refine integral_congr_ae ?_
        filter_upwards [W1p.value_restrictL_ae (subPolyLe T K j) u,
          Lp.coeFn_sub (W1p.value uj)
            (Lp.const 2 (volume.restrict (T.subPolyOpens K j : Set E)) (m j)),
          Lp.coeFn_const 2 (volume.restrict (T.subPolyOpens K j : Set E)) (m j)] with x hx1 hx2 hx3
        rw [hx2, Pi.sub_apply, hx1, hx3, Real.norm_eq_abs]; rfl
      rw [hint_eq]
      exact (integral_norm_le_norm_mul_sqrt_measure
          (volume.restrict (T.subPolyOpens K j : Set E)) diffj).trans
        ((mul_le_mul (subPoly_poincare_wirtinger T hreg K j u) (hsqrt_sub_le j)
          (Real.sqrt_nonneg _) (by positivity)).trans_eq (mul_comm _ _))
    have hgrad_l1 : ∫ x in T.subPoly K j, ‖W1p.gradient u x‖ ≤ Real.sqrt vK * ‖W1p.gradient u‖ := by
      have hint_eq : ∫ x in T.subPoly K j, ‖W1p.gradient u x‖ =
          ∫ x in (T.subPolyOpens K j : Set E), ‖W1p.gradient uj x‖ := by
        rw [← T.coe_subPolyOpens]; refine integral_congr_ae ?_
        filter_upwards [W1p.gradient_restrictL_ae (subPolyLe T K j) u] with x hx; rw [hx]
      have hgrad_le : ‖W1p.gradient uj‖ ≤ ‖W1p.gradient u‖ := by
        have hsubU : (T.subPolyOpens K j : Set E) ⊆ (T.cell K : Set E) := by
          rw [T.coe_subPolyOpens]; exact T.subPoly_subset K j
        have hm := W1p.toReal_eLpNorm_gradient_mono u hsubU le_rfl
        have hge : ⇑(W1p.gradient uj) =ᵐ[volume.restrict (T.subPolyOpens K j : Set E)]
            ⇑(W1p.gradient u) := W1p.gradient_restrictL_ae (subPolyLe T K j) u
        rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae hge]; exact hm
      rw [hint_eq]
      exact (integral_norm_le_norm_mul_sqrt_measure
          (volume.restrict (T.subPolyOpens K j : Set E)) (W1p.gradient uj)).trans
        ((mul_le_mul hgrad_le (hsqrt_sub_le j) (Real.sqrt_nonneg _) (norm_nonneg _)).trans_eq
          (mul_comm _ _))
    have htr := subPolyTrace_l1_le hd T K j i (mul_pos hρ₀ hhK) hhK hball₀ hsub₀ wj
    have hv_eq : ∫ x in T.subPoly K j, |W1p.value wj x| =
      ∫ x in T.subPoly K j, |W1p.value u x - m j| := by
      rw [← T.coe_subPolyOpens]; refine integral_congr_ae ?_
      filter_upwards [W1p.value_sub_ae uj (W1p.const (m j)),
        W1p.value_restrictL_ae (subPolyLe T K j) u,
        Lp.coeFn_const 2 (volume.restrict (T.subPolyOpens K j : Set E)) (m j)] with x h1 h2 h3
      rw [h1, Pi.sub_apply, h2, W1p.value_const, h3]; rfl
    have hg_eq : ∫ x in T.subPoly K j, ‖W1p.gradient wj x‖ =
      ∫ x in T.subPoly K j, ‖W1p.gradient u x‖ := by
      rw [← T.coe_subPolyOpens]; refine integral_congr_ae ?_
      filter_upwards [EventuallyEq.of_eq (congrArg (⇑) (W1p.gradient_sub uj (W1p.const (m j)))),
        Lp.coeFn_sub (W1p.gradient uj) (W1p.gradient (W1p.const (m j))),
        W1p.gradient_restrictL_ae (subPolyLe T K j) u,
        EventuallyEq.of_eq (congrArg (⇑) (W1p.gradient_const (mu := volume) (Omega :=
          T.subPolyOpens K j) (p := 2) (m j))),
        Lp.coeFn_zero E 2 (volume.restrict (T.subPolyOpens K j : Set E))] with x h1 h1' h2 h3 h4
      rw [h1, h1', Pi.sub_apply, h2, h3, h4, Pi.zero_apply, sub_zero]
    have h3' := htr.trans (add_le_add
      (mul_le_mul_of_nonneg_left (hv_eq.le.trans hsub_l1) (Nat.cast_nonneg d))
      (mul_le_mul_of_nonneg_left (hg_eq.le.trans hgrad_l1) hhK.le))
    linarith [show (d : ℝ) * (Real.sqrt vK * (C_sub * hK * ‖W1p.gradient u‖)) +
      hK * (Real.sqrt vK * ‖W1p.gradient u‖) =
        Real.sqrt vK * ((d : ℝ) * C_sub + 1) * hK * ‖W1p.gradient u‖ by ring]
  let R : T.SubCell K → T.SubCell K → Prop := fun a b ↦
    ∃ p, ∃ hp : p ∈ T.internalSubFacets K, p.1 = a ∧
      (T.internalPartner K p hp).1 = b ∧
        (ρ₀ * hK) ^ (d - 1) ≤ (μHE[d - 1]).real (T.subFacet K p.1 p.2)
  have hpair_diff : ∀ j₁ j₂ : T.SubCell K,
      Real.sqrt vK * |m j₂ - m j₁| ≤ (N_sub : ℝ) * C_step * hK * ‖W1p.gradient u‖ := by
    intro j₁ j₂
    obtain ⟨n, hn_card, hreach⟩ := reachableIn_le_card_of_reflTransGen (hreg.2.2.2.2.2.2 K j₁ j₂)
    have hn_le : (n : ℝ) ≤ N_sub := Nat.cast_le.2 (hn_card.trans (hreg.2.2.1 K))
    have hreach_bound : ∀ k (a b : T.SubCell K), ReachableIn R k a b →
        Real.sqrt vK * |m b - m a| ≤ (k : ℝ) * C_step * hK * ‖W1p.gradient u‖ := by
      intro k; induction k with
      | zero => intro a b hab; rw [hab, sub_self, abs_zero, mul_zero]; simp
      | succ k ihk =>
        intro a b hab; rcases hab with h1 | ⟨c, hac, hcb⟩
        · have hprev := ihk a b h1
          have hstep_nn : 0 ≤ C_step * hK * ‖W1p.gradient u‖ := by positivity
          calc Real.sqrt vK * |m b - m a| ≤ (k : ℝ) * C_step * hK * ‖W1p.gradient u‖ := hprev
            _ ≤ ((k + 1 : ℕ) : ℝ) * C_step * hK * ‖W1p.gradient u‖ := by push_cast; nlinarith
        · obtain ⟨p, hp, rfl, rfl, hfacet⟩ := hac
          have h1 := subCell_mean_step_le hd T hreg K u hbound_side p hp hfacet
          have h2 := ihk _ b hcb
          have htri : |m b - m p.1| ≤ |m (T.internalPartner K p hp).1 - m p.1| +
              |m b - m (T.internalPartner K p hp).1| := by
            simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using
              abs_add_le (m (T.internalPartner K p hp).1 - m p.1) (m b -
                m (T.internalPartner K p hp).1)
          calc Real.sqrt vK * |m b - m p.1|
              ≤ Real.sqrt vK * (|m (T.internalPartner K p hp).1 - m p.1| +
                  |m b - m (T.internalPartner K p hp).1|) :=
                mul_le_mul_of_nonneg_left htri (Real.sqrt_nonneg vK)
            _ = Real.sqrt vK * |m (T.internalPartner K p hp).1 - m p.1| +
                  Real.sqrt vK * |m b - m (T.internalPartner K p hp).1| := mul_add _ _ _
            _ ≤ C_step * hK * ‖W1p.gradient u‖ +
                  (k : ℝ) * C_step * hK * ‖W1p.gradient u‖ := add_le_add h1 h2
            _ = ((k + 1 : ℕ) : ℝ) * C_step * hK * ‖W1p.gradient u‖ := by push_cast; ring
    calc Real.sqrt vK * |m j₂ - m j₁| ≤ (n : ℝ) * C_step * hK * ‖W1p.gradient u‖ :=
      hreach_bound n j₁ j₂ hreach
      _ ≤ (N_sub : ℝ) * C_step * hK * ‖W1p.gradient u‖ := by gcongr
  have hCP_sq : 2 * (N_sub : ℝ) * C_sub ^ 2 + 2 * (N_sub : ℝ) ^ 2 * C_step ^ 2 ≤ C_P ^ 2 := by
    dsimp only [C_P]
    have harg_nn : 0 ≤ 2 * (N_sub : ℝ) * C_sub ^ 2 + 2 * (N_sub : ℝ) ^ 2 * C_step ^ 2 := by
      positivity
    nlinarith [Real.sq_sqrt harg_nn, Real.sqrt_nonneg (2 * (N_sub : ℝ) * C_sub ^ 2 +
      2 * (N_sub : ℝ) ^ 2 * C_step ^ 2)]
  exact cell_poincare_from_subCell_means T hreg K u hCP_sq (by positivity) hsub_l2 hpair_diff

end CellPoincareWirtinger

end WeakGalerkin
end
