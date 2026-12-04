module

public import PaperLib.Analysis.EllipticBoundarySystems.DomainRegularity
public import PaperLib.Geometry.Convex.Epigraph.Inradius
public import PaperLib.Geometry.ConvexBoundary.ProductPerimeter

import PaperLib.Analysis.PolyhedralSteklovRegularity.ConvexExhaustion
import Mathlib.Analysis.Convex.Measure
import TauCeti.Analysis.BoundedVariation.Ball
import TauCeti.Analysis.BoundedVariation.Convex
import TauCeti.Analysis.BoundedVariation.Isoperimetric
import TauCeti.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Lipschitz Regularity, Inradius–Perimeter Inequalities, and Cone Bounds for Convex Domains

This module establishes three foundational geometric inequalities for convex domains in
`EuclideanSpace ℝ (Fin n)` (`n ≥ 2`):

1. **Bounded open convex domains are Lipschitz domains**: every nonempty bounded open convex set
   `Ω ⊆ EuclideanSpace ℝ (Fin n)` satisfies `Ω.IsLipschitzDomain (EuclideanSpace ℝ (Fin (n - 1)))`,
   and its image under `TauCeti.PDE.euclideanSplitEquiv` satisfies `Set.IsLipschitzDomainWith L`
   for some uniform Lipschitz constant `L : ℝ≥0`.
2. **Cheeger-type inradius–volume–perimeter inequality**: every nonempty bounded open convex set
   `Ω ⊆ EuclideanSpace ℝ (Fin n)` has strictly positive boundary `(n - 1)`-dimensional Euclidean
   Hausdorff measure and satisfies
   `inradius Ω * (μHE[n - 1] (frontier Ω)).toReal ≤ n * volume.real Ω`, equivalently
   `inradius Ω ≤ n * volume.real Ω / (μHE[n - 1] (frontier Ω)).toReal`.
3. **Cone volume lower bound and uniform boundedness**: if a convex set `K` of finite volume
   contains `closedBall 0 r` (`r > 0`) and `x ∈ K`, then
   `(ω_{n - 1} * r ^ (n - 1) / n) * ‖x‖ ≤ volume.real K`, where `ω_{n - 1}` is the volume of the
   unit ball in `EuclideanSpace ℝ (Fin (n - 1))`. Consequently, convex domains containing a fixed
   ball with uniformly bounded volume or uniformly bounded boundary Hausdorff measure lie in a
   fixed closed ball, and diverging diameters force boundary Hausdorff measure to diverge to `+∞`.
4. **Concrete non-vacuity witnesses** on the open unit disk `Metric.ball 0 1` in
   `EuclideanSpace ℝ (Fin 2)` confirming Lipschitz regularity, `inradius = 1`, exact attainment of
   the Cheeger-type inequality, and the cone volume bound.

## Main declarations

- `Convex.isLipschitzDomain_of_isOpen_isBounded`
- `Convex.exists_isLipschitzDomainWith_image_euclideanSplitEquiv`
- `Convex.euclideanHausdorffMeasure_frontier_pos_of_isOpen_isBounded`
- `Convex.inradius_mul_euclideanHausdorffMeasure_frontier_le`
- `Convex.inradius_le_finrank_mul_volumeReal_div_euclideanHausdorffMeasure_frontier`
- `Convex.cone_volumeReal_le`
- `Convex.subset_closedBall_of_closedBall_subset_of_volumeReal_le`
- `Convex.subset_closedBall_of_closedBall_subset_of_euclideanHausdorffMeasure_frontier_le`
- `Convex.tendsto_euclideanHausdorffMeasure_frontier_atTop_of_tendsto_diam_atTop`
- `Convex.unitBall_euclideanFinTwo_witness`
-/

public section

noncomputable section

open Filter MeasureTheory Metric Module Set TopologicalSpace
open scoped ENNReal NNReal Pointwise Topology

namespace Convex

/-! ### 1. Bounded Open Convex Domains Are Lipschitz Domains -/

section LipschitzDomain

/-- Translating a nonempty bounded open convex set `Ω ⊆ ℝⁿ` (`n ≥ 2`) to contain `0` and mapping
it into `WithLp 2 (ℝ × ℝⁿ⁻¹)` via `euclideanSplitEquiv` produces an open convex domain sandwiched
between `ball 0 r` and `ball 0 R` (`0 < r ≤ R`), hence a Lipschitz domain with a uniform constant.
-/
private lemma exists_isLipschitzDomainWith_split_vadd {n : ℕ} (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω)
    (hconv : Convex ℝ Ω) {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ Ω) :
    ∃ L : ℝ≥0,
      ((TauCeti.PDE.euclideanSplitEquiv (by omega : 0 < n)) '' ((-x₀) +ᵥ Ω)).IsLipschitzDomainWith
        L := by
  let hn0 : 0 < n := by omega
  let e := TauCeti.PDE.euclideanSplitEquiv hn0
  let Ω' : Set (EuclideanSpace ℝ (Fin n)) := (-x₀) +ᵥ Ω
  let Uset : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1)))) := e '' Ω'
  have hΩ'_open : IsOpen Ω' := hopen.vadd (-x₀)
  have hU_open : IsOpen Uset := e.toHomeomorph.isOpenMap _ hΩ'_open
  let U : Opens (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1)))) := ⟨Uset, hU_open⟩
  have hU_conv : Convex ℝ (U : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1))))) :=
    (hconv.translate (-x₀)).linear_image e.toLinearMap
  have h0U : (0 : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1)))) ∈ Uset := by
    refine ⟨0, ⟨x₀, hx₀, by simp⟩, by simp⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 U.isOpen 0 h0U
  have hU_bdd : Bornology.IsBounded Uset :=
    e.isometry.lipschitzWith.isBounded_image (hbdd.vadd (-x₀))
  obtain ⟨R, hR_lt, hsub⟩ := hU_bdd.subset_ball_lt r 0
  have hR : r ≤ R := hR_lt.le
  obtain ⟨ex⟩ := TauCeti.exists_smoothConvexExhaustion (Ω := U) hU_conv hr hR hball hsub
  have hLip : Uset.IsLipschitzDomain (EuclideanSpace ℝ (Fin (n - 1))) := by
    rw [Set.isLipschitzDomain_iff_forall_exists_isLipschitzDomainAtWith]
    intro z hz
    obtain ⟨C⟩ := ex.exists_simultaneousChart hU_conv hr hR hball hsub hz
    exact ⟨C.lipConst, (Set.isLipschitzDomainAtWith_iff ..).2
      ⟨C.iso, C.graph, C.height, C.radius, C.isoCenter, C.chart⟩⟩
  have hcomp : IsCompact (frontier Uset) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_frontier
      (hU_bdd.closure.subset frontier_subset_closure)
  exact hLip.exists_isLipschitzDomainWith hcomp

/-- Every nonempty bounded open convex set `Ω ⊆ EuclideanSpace ℝ (Fin n)` (`n ≥ 2`) maps under
`TauCeti.PDE.euclideanSplitEquiv` to a `TauCeti` Lipschitz domain with a uniform Lipschitz
constant `L : ℝ≥0`. -/
theorem exists_isLipschitzDomainWith_image_euclideanSplitEquiv {n : ℕ} (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω)
    (hconv : Convex ℝ Ω) (hne : Ω.Nonempty) :
    ∃ L : ℝ≥0,
      (TauCeti.PDE.euclideanSplitEquiv (by omega : 0 < n) '' Ω).IsLipschitzDomainWith L := by
  let hn0 : 0 < n := by omega
  let e := TauCeti.PDE.euclideanSplitEquiv hn0
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨L, hL⟩ := exists_isLipschitzDomainWith_split_vadd hn hopen hbdd hconv hx₀
  let T : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1))) ≃ᵃⁱ[ℝ]
      WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1))) :=
    AffineIsometryEquiv.constVAdd ℝ _ (e x₀)
  refine ⟨L, ?_⟩
  have heq : T '' (e '' ((-x₀) +ᵥ Ω)) = e '' Ω := by
    ext z
    constructor
    · rintro ⟨w, ⟨y, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
      refine ⟨x, hx, ?_⟩
      change e x = e x₀ + e (-x₀ + x)
      rw [← map_add, add_neg_cancel_left]
    · rintro ⟨x, hx, rfl⟩
      refine ⟨e (-x₀ + x), ⟨-x₀ + x, ⟨x, hx, rfl⟩, rfl⟩, ?_⟩
      change e x₀ + e (-x₀ + x) = e x
      rw [← map_add, add_neg_cancel_left]
  rw [← heq]
  exact hL.image_affineIsometryEquiv T

/-- Every nonempty bounded open convex set `Ω ⊆ EuclideanSpace ℝ (Fin n)` (`n ≥ 2`) is a
Lipschitz domain modelled on `EuclideanSpace ℝ (Fin (n - 1))`. -/
theorem isLipschitzDomain_of_isOpen_isBounded {n : ℕ} (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω)
    (hconv : Convex ℝ Ω) (hne : Ω.Nonempty) :
    Ω.IsLipschitzDomain (EuclideanSpace ℝ (Fin (n - 1))) := by
  let hn0 : 0 < n := by omega
  let e := TauCeti.PDE.euclideanSplitEquiv hn0
  obtain ⟨L, hL⟩ := exists_isLipschitzDomainWith_image_euclideanSplitEquiv hn hopen hbdd hconv hne
  have hLipImg : (e.toAffineIsometryEquiv '' Ω).IsLipschitzDomain
      (EuclideanSpace ℝ (Fin (n - 1))) := hL.isLipschitzDomain
  exact (Set.isLipschitzDomain_image_iff e.toAffineIsometryEquiv).1 hLipImg

end LipschitzDomain

/-! ### 2. Cheeger-Type Inradius–Volume–Perimeter Inequality -/

section InradiusPerimeter

/-- The frontier of a nonempty bounded open convex set `Ω ⊆ EuclideanSpace ℝ (Fin n)` (`n ≥ 2`)
has strictly positive `(n - 1)`-dimensional Euclidean Hausdorff measure. -/
theorem euclideanHausdorffMeasure_frontier_pos_of_isOpen_isBounded {n : ℕ} (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω)
    (hconv : Convex ℝ Ω) (hne : Ω.Nonempty) :
    0 < (μHE[n - 1] (frontier Ω)).toReal := by
  have hV_pos : 0 < volume Ω := hopen.measure_pos volume hne
  have hV_fin : volume Ω ≠ ∞ := hbdd.measure_lt_top.ne
  have hV_real_pos : 0 < volume.real Ω := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos hV_pos.ne' hV_fin
  have hP_eq : TauCeti.perimeter volume ⊤ Ω = μHE[n - 1] (frontier Ω) := by
    simpa [finrank_euclideanSpace_fin] using
      hconv.perimeter_eq_euclideanHausdorffMeasure_frontier hopen
  have hP_fin : TauCeti.perimeter volume ⊤ Ω ≠ ∞ := (hconv.perimeter_lt_top hbdd).ne
  have hiso := hopen.measurableSet.nullMeasurableSet.mul_volume_real_rpow_mul_le_perimeter_toReal
    hV_fin hV_pos.ne' hP_fin
  rw [hP_eq, finrank_euclideanSpace_fin] at hiso
  have hω_pos : 0 < volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos (measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne
  have hlhs_pos : 0 < (n : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) ^ (n : ℝ)⁻¹ *
      volume.real Ω ^ (1 - (n : ℝ)⁻¹) := by
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    exact mul_pos (mul_pos hn_pos (Real.rpow_pos_of_pos hω_pos _))
      (Real.rpow_pos_of_pos hV_real_pos _)
  exact lt_of_lt_of_le hlhs_pos hiso

/-- **Cheeger-type inradius–volume–perimeter inequality (multiplicative form).** For every nonempty
bounded open convex set `Ω ⊆ EuclideanSpace ℝ (Fin n)` (`n ≥ 2`),
`inradius Ω * (μHE[n - 1] (frontier Ω)).toReal ≤ n * volume.real Ω`. -/
theorem inradius_mul_euclideanHausdorffMeasure_frontier_le {n : ℕ} (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω)
    (hconv : Convex ℝ Ω) (hne : Ω.Nonempty) :
    inradius Ω * (μHE[n - 1] (frontier Ω)).toReal ≤ (n : ℝ) * volume.real Ω := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := by
    have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    infer_instance
  obtain ⟨x₀, -, hball⟩ := exists_ball_subset_inradius hopen hne hbdd
  set r : ℝ := inradius Ω
  have hr : 0 < r := inradius_pos_of_isOpen hopen hne hbdd
  let Ω' : Set (EuclideanSpace ℝ (Fin n)) := (-x₀) +ᵥ Ω
  let K : Set (EuclideanSpace ℝ (Fin n)) := closure Ω'
  have hΩ'_open : IsOpen Ω' := hopen.vadd (-x₀)
  have hΩ'_conv : Convex ℝ Ω' := hconv.translate (-x₀)
  have hΩ'_bdd : Bornology.IsBounded Ω' := hbdd.vadd (-x₀)
  have hK_conv : Convex ℝ K := hΩ'_conv.closure
  have hK_comp : IsCompact K :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure hΩ'_bdd.closure
  have hball0 : ball (0 : EuclideanSpace ℝ (Fin n)) r ⊆ Ω' := by
    intro y hy
    refine ⟨x₀ + y, hball ?_, by simp⟩
    simpa [mem_ball, dist_eq_norm] using hy
  have hsmul_ball : r • closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ⊆ K := by
    rintro _ ⟨y, hy, rfl⟩
    have hmem : r • y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) r := by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hr.le]
      have hy' : ‖y‖ ≤ 1 := by simpa [mem_closedBall_zero_iff] using hy
      nlinarith
    rw [← closure_ball (0 : EuclideanSpace ℝ (Fin n)) hr.ne'] at hmem
    exact closure_mono hball0 hmem
  have hratio := hK_conv.euclideanHausdorffMeasure_frontier_div_volumeReal_le_of_closedBall_subset
    hK_comp hr hsmul_ball
  rw [finrank_euclideanSpace_fin] at hratio
  have hK_int : interior K = Ω' := by
    refine Subset.antisymm ?_ (interior_maximal subset_closure hΩ'_open)
    intro z hz
    obtain ⟨δ, hδ, hδ_ball⟩ := Metric.isOpen_iff.1 isOpen_interior z hz
    have hne_ball : (0 : EuclideanSpace ℝ (Fin n)) ∈ Ω' := hball0 (mem_ball_self hr)
    by_cases hz0 : z = 0
    · exact hz0 ▸ hne_ball
    · have hz_norm : 0 < ‖z‖ := norm_pos_iff.2 hz0
      set ε : ℝ := min (1 / 2) (δ / (2 * ‖z‖))
      have hε_pos : 0 < ε := lt_min (by norm_num) (by positivity)
      let w : EuclideanSpace ℝ (Fin n) := (1 + ε) • z
      have hw_cl : w ∈ closure Ω' := interior_subset <| hδ_ball <| by
        rw [mem_ball, dist_eq_norm, show w - z = ε • z by dsimp [w]; module,
          norm_smul, Real.norm_of_nonneg hε_pos.le]
        have hle : ε ≤ δ / (2 * ‖z‖) := min_le_right _ _
        have hmul : ε * ‖z‖ ≤ δ / 2 := by
          calc ε * ‖z‖ ≤ (δ / (2 * ‖z‖)) * ‖z‖ := mul_le_mul_of_nonneg_right hle hz_norm.le
            _ = δ / 2 := by field_simp [hz_norm.ne']
        linarith
      have h1e : 0 < 1 + ε := by linarith
      have hz_eq : z = (1 / (1 + ε)) • w + (ε / (1 + ε)) • (0 : EuclideanSpace ℝ (Fin n)) := by
        dsimp [w]
        rw [smul_zero, add_zero, smul_smul, one_div, inv_mul_cancel₀ h1e.ne', one_smul]
      rw [hz_eq]
      have hmem_int := hΩ'_conv.combo_closure_interior_mem_interior hw_cl
        (by rw [hΩ'_open.interior_eq]; exact hne_ball)
        (a := 1 / (1 + ε)) (b := ε / (1 + ε))
        (by positivity) (by positivity) (by field_simp [h1e.ne'])
      exact interior_subset hmem_int
  have hfront_K : frontier K = frontier Ω' := by
    rw [frontier, frontier, closure_closure, hK_int, hΩ'_open.interior_eq]
  have hfront_vadd : frontier Ω' = (-x₀) +ᵥ frontier Ω := by
    have hmap : ((-x₀) + · : EuclideanSpace ℝ (Fin n) → _) '' frontier Ω =
        frontier (((-x₀) + ·) '' Ω) :=
      (Homeomorph.addLeft (-x₀)).image_frontier Ω
    simpa only [Ω', ← image_vadd, vadd_eq_add] using hmap.symm
  have hμ_eq : μHE[n - 1] (frontier K) = μHE[n - 1] (frontier Ω) := by
    rw [hfront_K, hfront_vadd]
    change μHE[n - 1] (((-x₀) + ·) '' frontier Ω) = μHE[n - 1] (frontier Ω)
    exact (isometry_add_left (-x₀)).euclideanHausdorffMeasure_image (frontier Ω)
  have hV_K_eq : volume.real K = volume.real Ω := by
    have hK_ae : K =ᵐ[volume] Ω' := by
      refine ae_eq_set.2 ⟨?_, by rw [sdiff_eq_empty.2 subset_closure, measure_empty]⟩
      have hdiff : K \ Ω' = frontier Ω' := by
        rw [frontier, hΩ'_open.interior_eq]
      rw [hdiff]
      exact hΩ'_conv.addHaar_frontier volume
    rw [measureReal_def, measureReal_def, measure_congr hK_ae]
    simp [Ω']
  rw [hμ_eq, hV_K_eq] at hratio
  have hV_pos : 0 < volume.real Ω := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos (hopen.measure_pos volume hne).ne' hbdd.measure_lt_top.ne
  rw [div_le_div_iff₀ hV_pos hr] at hratio
  linarith

/-- **Cheeger-type inradius–volume–perimeter inequality (ratio form).** For every nonempty bounded
open convex set `Ω ⊆ EuclideanSpace ℝ (Fin n)` (`n ≥ 2`),
`inradius Ω ≤ n * volume.real Ω / (μHE[n - 1] (frontier Ω)).toReal`. -/
theorem inradius_le_finrank_mul_volumeReal_div_euclideanHausdorffMeasure_frontier {n : ℕ}
    (hn : 2 ≤ n) {Ω : Set (EuclideanSpace ℝ (Fin n))} (hopen : IsOpen Ω)
    (hbdd : Bornology.IsBounded Ω) (hconv : Convex ℝ Ω) (hne : Ω.Nonempty) :
    inradius Ω ≤ (n : ℝ) * volume.real Ω / (μHE[n - 1] (frontier Ω)).toReal := by
  have hP_pos := euclideanHausdorffMeasure_frontier_pos_of_isOpen_isBounded hn hopen hbdd hconv hne
  exact (le_div_iff₀ hP_pos).2
    (inradius_mul_euclideanHausdorffMeasure_frontier_le hn hopen hbdd hconv hne)

end InradiusPerimeter

/-! ### 3. Cone Volume Lower Bound and Uniform Boundedness -/

section ConeVolume

/-- **Cone volume lower bound for convex sets.** If `K ⊆ EuclideanSpace ℝ (Fin n)` (`n ≥ 2`) is
convex, has finite volume, contains `closedBall 0 r` (`r > 0`), and contains `x`, then
`(ω_{n - 1} * r ^ (n - 1) / n) * ‖x‖ ≤ volume.real K`. -/
theorem cone_volumeReal_le {n : ℕ} (hn : 2 ≤ n) {K : Set (EuclideanSpace ℝ (Fin n))}
    (hconv : Convex ℝ K) {r : ℝ} (hr : 0 < r)
    (hball : closedBall (0 : EuclideanSpace ℝ (Fin n)) r ⊆ K)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ K) (hfin : volume K ≠ ⊤) :
    (volume.real (ball (0 : EuclideanSpace ℝ (Fin (n - 1))) 1) * r ^ (n - 1) / (n : ℝ)) * ‖x‖ ≤
      volume.real K := by
  by_cases hx0 : x = 0
  · subst hx0; simp [measureReal_nonneg]
  set d : ℝ := ‖x‖
  have hd : 0 < d := norm_pos_iff.2 hx0
  let hn0 : 0 < n := by omega
  let e_sp := TauCeti.PDE.euclideanSplitEquiv hn0
  let E := EuclideanSpace ℝ (Fin (n - 1))
  let X := WithLp 2 (ℝ × E)
  let u : X := d⁻¹ • e_sp x
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, e_sp.norm_map, Real.norm_of_nonneg (inv_nonneg.2 hd.le), inv_mul_cancel₀ hd.ne']
  let e₁ : X := WithLp.toLp 2 ((1 : ℝ), (0 : E))
  have he₁ : ‖e₁‖ = 1 := by rw [WithLp.prod_norm_eq_of_L2]; simp [e₁]
  let Rlin : X ≃ₗᵢ[ℝ] X := Submodule.reflection (ℝ ∙ (u - e₁))ᗮ
  have hRu : Rlin u = e₁ := Submodule.reflection_sub (by rw [hu, he₁])
  let e : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] X := e_sp.trans Rlin
  have hex : e x = WithLp.toLp 2 (d, (0 : E)) := by
    change Rlin (e_sp x) = _
    have hx_eq : e_sp x = d • u := by
      dsimp [u]
      rw [smul_smul, mul_inv_cancel₀ hd.ne', one_smul]
    rw [hx_eq, map_smul, hRu]
    apply WithLp.ofLp_injective; apply Prod.ext
    · change d * 1 = d; ring
    · change d • (0 : E) = 0; simp
  -- Define the open circular cone `C` in `ℝ × E` and its image `C_X` in `WithLp 2 (ℝ × E)`.
  let Cprod : Set (ℝ × E) := {p | 0 < p.1 ∧ p.1 < d ∧ ‖p.2‖ < (1 - p.1 / d) * r}
  let C_X : Set X := WithLp.toLp 2 '' Cprod
  have hC_sub : C_X ⊆ e '' K := by
    rintro _ ⟨⟨t, y⟩, ⟨ht0, htd, hy⟩, rfl⟩
    have hθ_pos : 0 < 1 - t / d := sub_pos.2 ((div_lt_one hd).2 htd)
    let y' : E := (1 - t / d)⁻¹ • y
    have hy'_norm : ‖y'‖ ≤ r := by
      dsimp [y']
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hθ_pos.le), inv_mul_le_iff₀ hθ_pos]
      linarith
    have hy'_mem :
        e.symm (WithLp.toLp 2 ((0 : ℝ), y')) ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) r := by
      rw [mem_closedBall_zero_iff, e.symm.norm_map, WithLp.norm_toLp_snd]
      exact hy'_norm
    have hp1 : WithLp.toLp 2 (d, (0 : E)) ∈ e '' K := ⟨x, hx, hex⟩
    have hp2 : WithLp.toLp 2 ((0 : ℝ), y') ∈ e '' K :=
      ⟨e.symm (WithLp.toLp 2 (0, y')), hball hy'_mem, e.apply_symm_apply _⟩
    have heK_conv : Convex ℝ (e '' K) := hconv.linear_image e.toLinearMap
    have hcomb : WithLp.toLp 2 (t, y) =
        (t / d) • WithLp.toLp 2 (d, (0 : E)) + (1 - t / d) • WithLp.toLp 2 ((0 : ℝ), y') := by
      apply WithLp.ofLp_injective; apply Prod.ext
      · change t = (t / d) * d + (1 - t / d) * 0
        rw [div_mul_cancel₀ t hd.ne', mul_zero, add_zero]
      · change y = (t / d) • (0 : E) + (1 - t / d) • y'
        dsimp [y']
        rw [smul_zero, zero_add, smul_smul, mul_inv_cancel₀ hθ_pos.ne', one_smul]
    rw [hcomb]
    exact heK_conv hp1 hp2 (div_nonneg ht0.le hd.le) hθ_pos.le (by ring)
  have hCprod_open : IsOpen Cprod :=
    (isOpen_lt continuous_const continuous_fst).inter <|
      (isOpen_lt continuous_fst continuous_const).inter <|
        isOpen_lt continuous_snd.norm
          ((continuous_const.sub (continuous_fst.div_const d)).mul continuous_const)
  have hvol_C : volume C_X =
      ENNReal.ofReal ((volume.real (ball (0 : E) 1) * r ^ (n - 1) / (n : ℝ)) * d) := by
    have hmp_toLp : MeasurePreserving (WithLp.toLp 2 : ℝ × E → X) (volume.prod volume) volume :=
      WithLp.volume_preserving_toLp ℝ E
    have hpre : (WithLp.toLp 2 : ℝ × E → X) ⁻¹' C_X = Cprod :=
      preimage_image_eq _ (WithLp.equiv 2 (ℝ × E)).symm.injective
    have hC_meas : MeasurableSet C_X :=
      (MeasurableEquiv.toLp 2 (ℝ × E)).measurableEmbedding.measurableSet_image.2
        hCprod_open.measurableSet
    rw [← hmp_toLp.measure_preimage hC_meas.nullMeasurableSet, hpre,
      Measure.prod_apply hCprod_open.measurableSet]
    -- Compute the slice integral over `t ∈ Ioo 0 d`.
    have hslice : ∀ t : ℝ,
        volume (Prod.mk t ⁻¹' Cprod) =
          (Ioo 0 d).indicator
            (fun s ↦ ENNReal.ofReal (volume.real (ball (0 : E) 1) * r ^ (n - 1) *
              (1 - s / d) ^ (n - 1))) t := fun t ↦ by
      by_cases ht : t ∈ Ioo 0 d
      · rw [indicator_of_mem ht]
        have hrad_pos : 0 < (1 - t / d) * r :=
          mul_pos (sub_pos.2 ((div_lt_one hd).2 ht.2)) hr
        have hset : Prod.mk t ⁻¹' Cprod = ball (0 : E) ((1 - t / d) * r) := by
          ext y; simp [Cprod, ht.1, ht.2, mem_ball, dist_zero_right]
        rw [hset, Measure.addHaar_ball_of_pos volume (0 : E) hrad_pos, finrank_euclideanSpace_fin,
          ← ofReal_measureReal measure_ball_lt_top.ne, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [mul_pow]
        ring
      · rw [indicator_of_notMem ht]
        have hempty : Prod.mk t ⁻¹' Cprod = ∅ := by
          ext y; simp only [mem_preimage, Cprod, mem_ofPred_eq, mem_empty_iff_false, iff_false]
          rintro ⟨h1, h2, -⟩; exact ht ⟨h1, h2⟩
        rw [hempty, measure_empty]
    simp_rw [hslice]
    rw [lintegral_indicator measurableSet_Ioo]
    have hcont : Continuous (fun s : ℝ ↦
        volume.real (ball (0 : E) 1) * r ^ (n - 1) * (1 - s / d) ^ (n - 1)) := by fun_prop
    have hint : IntegrableOn (fun s : ℝ ↦
        volume.real (ball (0 : E) 1) * r ^ (n - 1) * (1 - s / d) ^ (n - 1)) (Ioo 0 d) volume :=
      (hcont.integrableOn_Icc).mono_set Ioo_subset_Icc_self
    have hnn : 0 ≤ᵐ[volume.restrict (Ioo 0 d)] fun s : ℝ ↦
        volume.real (ball (0 : E) 1) * r ^ (n - 1) * (1 - s / d) ^ (n - 1) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have h1 : 0 ≤ 1 - s / d := sub_nonneg.2 ((div_le_one hd).2 hs.2.le)
      have hω : 0 ≤ volume.real (ball (0 : E) 1) := measureReal_nonneg
      positivity
    rw [← ofReal_integral_eq_lintegral_ofReal hint hnn]
    congr 1
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hd.le,
      intervalIntegral.integral_const_mul]
    have hpow_int : ∫ s in (0 : ℝ)..d, (1 - s / d) ^ (n - 1) = d / (n : ℝ) := by
      have hderiv : ∀ s ∈ uIcc (0 : ℝ) d,
          HasDerivAt (fun t ↦ -(d / (n : ℝ)) * (1 - t / d) ^ n) ((1 - s / d) ^ (n - 1)) s := by
        intro s _
        have hlin : HasDerivAt (fun t : ℝ ↦ 1 - t / d) (-(1 / d)) s :=
          by simpa using ((hasDerivAt_id s).div_const d).const_sub (1 : ℝ)
        have hpow := (hlin.pow n).const_mul (-(d / (n : ℝ)))
        convert hpow using 1
        have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
        field_simp [hd.ne', hn_ne]
      have hcont_pow : Continuous (fun s : ℝ ↦ (1 - s / d) ^ (n - 1)) := by fun_prop
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont_pow.intervalIntegrable _ _)]
      rw [div_self hd.ne', sub_self, zero_pow (by omega : n ≠ 0), mul_zero,
        zero_div, sub_zero, one_pow, mul_one, zero_sub, neg_neg]
    rw [hpow_int]
    ring
  have heK_fin : volume (e '' K) ≠ ∞ := by
    have he_eq : volume (e '' K) = volume K := by
      have hmp := e.symm.measurePreserving
      have hpre : e.symm ⁻¹' K = e '' K := (e.toEquiv.image_eq_preimage_symm K).symm
      rw [← hpre]
      exact hmp.measure_preimage_emb e.symm.toHomeomorph.measurableEmbedding K
    rwa [he_eq]
  have hmono : volume C_X ≤ volume (e '' K) := measure_mono hC_sub
  have heK_vol : volume (e '' K) = volume K := by
    have hmp := e.symm.measurePreserving
    have hpre : e.symm ⁻¹' K = e '' K := (e.toEquiv.image_eq_preimage_symm K).symm
    rw [← hpre]
    exact hmp.measure_preimage_emb e.symm.toHomeomorph.measurableEmbedding K
  rw [hvol_C, heK_vol] at hmono
  exact (ENNReal.ofReal_le_iff_le_toReal hfin).1 hmono

/-- **Uniform boundedness under a fixed inscribed ball and volume bound.** If `K ⊆ ℝⁿ` (`n ≥ 2`) is
convex, has finite volume at most `V`, and contains `closedBall 0 r` (`r > 0`), then
`K ⊆ closedBall 0 (n * V / (ω_{n - 1} * r ^ (n - 1)))`. -/
theorem subset_closedBall_of_closedBall_subset_of_volumeReal_le {n : ℕ} (hn : 2 ≤ n)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hconv : Convex ℝ K) {r V : ℝ} (hr : 0 < r)
    (hball : closedBall (0 : EuclideanSpace ℝ (Fin n)) r ⊆ K) (hfin : volume K ≠ ⊤)
    (hV : volume.real K ≤ V) :
    K ⊆ closedBall (0 : EuclideanSpace ℝ (Fin n))
      ((n : ℝ) * V /
        (volume.real (ball (0 : EuclideanSpace ℝ (Fin (n - 1))) 1) * r ^ (n - 1))) := by
  intro x hx
  rw [mem_closedBall_zero_iff]
  have hω : 0 < volume.real (ball (0 : EuclideanSpace ℝ (Fin (n - 1))) 1) := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos (measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hcone := (cone_volumeReal_le hn hconv hr hball hx hfin).trans hV
  have hden : 0 < volume.real (ball (0 : EuclideanSpace ℝ (Fin (n - 1))) 1) * r ^ (n - 1) :=
    by positivity
  rw [le_div_iff₀ hden]
  have hmul := (div_le_iff₀ hn_pos).1 (by
    calc (volume.real (ball (0 : EuclideanSpace ℝ (Fin (n - 1))) 1) * r ^ (n - 1) * ‖x‖) / (n : ℝ)
        = (volume.real (ball (0 : EuclideanSpace ℝ (Fin (n - 1))) 1) * r ^ (n - 1) / (n : ℝ)) *
            ‖x‖ := by ring
      _ ≤ V := hcone)
  linarith

/-- **Uniform boundedness under a fixed inscribed ball and perimeter bound.** If `Ω ⊆ ℝⁿ` (`n ≥ 2`)
is open, bounded, and convex with `ball 0 r ⊆ Ω` (`r > 0`) and
`(μHE[n - 1] (frontier Ω)).toReal ≤ κ`, then `Ω` lies in the explicit closed ball of radius
`n * (κ / (n * ω_n ^ (1 / n))) ^ (n / (n - 1)) / (ω_{n - 1} * r ^ (n - 1))`. -/
theorem subset_closedBall_of_closedBall_subset_of_euclideanHausdorffMeasure_frontier_le {n : ℕ}
    (hn : 2 ≤ n) {Ω : Set (EuclideanSpace ℝ (Fin n))} (hopen : IsOpen Ω)
    (hbdd : Bornology.IsBounded Ω) (hconv : Convex ℝ Ω) {r κ : ℝ} (hr : 0 < r)
    (hball : ball (0 : EuclideanSpace ℝ (Fin n)) r ⊆ Ω)
    (hκ : (μHE[n - 1] (frontier Ω)).toReal ≤ κ) :
    Ω ⊆ closedBall (0 : EuclideanSpace ℝ (Fin n))
      ((n : ℝ) *
        ((κ / ((n : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) ^ (n : ℝ)⁻¹)) ^
          ((n : ℝ) / ((n : ℝ) - 1))) /
        (volume.real (ball (0 : EuclideanSpace ℝ (Fin (n - 1))) 1) * r ^ (n - 1))) := by
  have hne : Ω.Nonempty := ⟨0, hball (mem_ball_self hr)⟩
  have hV_pos : 0 < volume Ω := hopen.measure_pos volume hne
  have hV_fin : volume Ω ≠ ∞ := hbdd.measure_lt_top.ne
  have hP_eq : TauCeti.perimeter volume ⊤ Ω = μHE[n - 1] (frontier Ω) := by
    simpa [finrank_euclideanSpace_fin] using
      hconv.perimeter_eq_euclideanHausdorffMeasure_frontier hopen
  have hP_fin : TauCeti.perimeter volume ⊤ Ω ≠ ∞ := (hconv.perimeter_lt_top hbdd).ne
  have hiso := hopen.measurableSet.nullMeasurableSet.mul_volume_real_rpow_mul_le_perimeter_toReal
    hV_fin hV_pos.ne' hP_fin
  rw [hP_eq, finrank_euclideanSpace_fin] at hiso
  set c_n : ℝ := (n : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) ^ (n : ℝ)⁻¹
  have hω_n : 0 < volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos (measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hcn_pos : 0 < c_n := mul_pos hn_pos (Real.rpow_pos_of_pos hω_n _)
  have hexp_pos : 0 < 1 - (n : ℝ)⁻¹ := by
    have hn1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
    rw [sub_pos, inv_lt_one_iff₀]
    exact Or.inr hn1
  have hinv_exp : (1 - (n : ℝ)⁻¹)⁻¹ = (n : ℝ) / ((n : ℝ) - 1) := by
    have hn1 : (n : ℝ) - 1 ≠ 0 := by
      have : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
      linarith
    field_simp [hn_pos.ne', hn1]
  have hV_rpow_le : volume.real Ω ^ (1 - (n : ℝ)⁻¹) ≤ κ / c_n :=
    (le_div_iff₀ hcn_pos).2 (by rw [mul_comm]; exact hiso.trans hκ)
  have hV_le : volume.real Ω ≤ (κ / c_n) ^ ((n : ℝ) / ((n : ℝ) - 1)) := by
    have hV_nn : 0 ≤ volume.real Ω := measureReal_nonneg
    have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hV_nn _) hV_rpow_le
      (inv_nonneg.2 hexp_pos.le)
    rw [← Real.rpow_mul hV_nn, mul_inv_cancel₀ hexp_pos.ne', Real.rpow_one, hinv_exp] at h1
    exact h1
  -- Pass to `closure Ω` to apply `subset_closedBall_of_closedBall_subset_of_volumeReal_le`.
  have hcl_ball : closedBall (0 : EuclideanSpace ℝ (Fin n)) r ⊆ closure Ω := by
    rw [← closure_ball (0 : EuclideanSpace ℝ (Fin n)) hr.ne']
    exact closure_mono hball
  have hcl_ae : closure Ω =ᵐ[volume] Ω := by
    refine ae_eq_set.2 ⟨?_, by rw [sdiff_eq_empty.2 subset_closure, measure_empty]⟩
    have hdiff : closure Ω \ Ω = frontier Ω := by rw [frontier, hopen.interior_eq]
    rw [hdiff]
    exact hconv.addHaar_frontier volume
  have hcl_fin : volume (closure Ω) ≠ ∞ := by rwa [measure_congr hcl_ae]
  have hcl_vol : volume.real (closure Ω) ≤ (κ / c_n) ^ ((n : ℝ) / ((n : ℝ) - 1)) := by
    rwa [measureReal_def, measure_congr hcl_ae, ← measureReal_def]
  exact subset_closure.trans <|
    subset_closedBall_of_closedBall_subset_of_volumeReal_le hn hconv.closure hr hcl_ball
      hcl_fin hcl_vol

/-- **Diverging diameters force diverging boundary Hausdorff measure.** If `(Ω_k)` is a sequence
of bounded open convex subsets of `EuclideanSpace ℝ (Fin n)` (`n ≥ 2`) all containing a common ball
`ball 0 r` (`r > 0`) and satisfying `Metric.diam (Ω_k) → +∞`, then
`(μHE[n - 1] (frontier (Ω_k))).toReal → +∞`. -/
theorem tendsto_euclideanHausdorffMeasure_frontier_atTop_of_tendsto_diam_atTop {n : ℕ}
    (hn : 2 ≤ n) {Ω : ℕ → Set (EuclideanSpace ℝ (Fin n))}
    (hopen : ∀ k, IsOpen (Ω k)) (hbdd : ∀ k, Bornology.IsBounded (Ω k))
    (hconv : ∀ k, Convex ℝ (Ω k)) {r : ℝ} (hr : 0 < r)
    (hball : ∀ k, ball (0 : EuclideanSpace ℝ (Fin n)) r ⊆ Ω k)
    (hdiam : Tendsto (fun k ↦ Metric.diam (Ω k)) atTop atTop) :
    Tendsto (fun k ↦ (μHE[n - 1] (frontier (Ω k))).toReal) atTop atTop := by
  rw [Filter.tendsto_atTop]
  intro M
  set κ : ℝ := max M 1
  set R : ℝ := (n : ℝ) *
      ((κ / ((n : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) ^ (n : ℝ)⁻¹)) ^
        ((n : ℝ) / ((n : ℝ) - 1))) /
      (volume.real (ball (0 : EuclideanSpace ℝ (Fin (n - 1))) 1) * r ^ (n - 1))
  have hR_nn : 0 ≤ R := by
    have hω_n : 0 ≤ volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) := measureReal_nonneg
    have hω_n1 : 0 ≤ volume.real (ball (0 : EuclideanSpace ℝ (Fin (n - 1))) 1) := measureReal_nonneg
    have hκ_nn : 0 ≤ κ := le_trans zero_le_one (le_max_right M 1)
    dsimp [R]
    positivity
  filter_upwards [hdiam.eventually (eventually_gt_atTop (2 * R))] with k hk
  by_contra hlt
  push Not at hlt
  have hle_κ : (μHE[n - 1] (frontier (Ω k))).toReal ≤ κ :=
    hlt.le.trans (le_max_left M 1)
  have hsub := subset_closedBall_of_closedBall_subset_of_euclideanHausdorffMeasure_frontier_le hn
    (hopen k) (hbdd k) (hconv k) hr (hball k) hle_κ
  have hdiam_le : Metric.diam (Ω k) ≤ 2 * R :=
    (Metric.diam_mono hsub isBounded_closedBall).trans (Metric.diam_closedBall hR_nn)
  linarith

end ConeVolume

/-! ### 4. Concrete Non-Vacuity Witnesses -/

section Witnesses

/-- Concrete non-vacuity witness on the planar open unit ball `ball (0 : ℝ²) 1`:
1. `ball 0 1` is a Lipschitz domain modelled on `EuclideanSpace ℝ (Fin 1)`;
2. its inradius equals `1`;
3. it attains exact equality in the Cheeger-type inequality:
   `inradius (ball 0 1) * (μHE[1] (frontier (ball 0 1))).toReal = 2 * volume.real (ball 0 1)`
   `= 2 * π`;
4. for `x = EuclideanSpace.single 0 (1 / 2) ∈ closedBall 0 1`, the cone volume lower bound gives
   `(volume.real (ball (0 : ℝ¹) 1) * 1 ^ 1 / 2) * ‖x‖ = 1 / 2` and
   `(volume.real (ball (0 : ℝ¹) 1) * 1 ^ 1 / 2) * ‖x‖ ≤ volume.real (closedBall 0 1) = π`.
-/
theorem unitBall_euclideanFinTwo_witness :
    let B : Set (EuclideanSpace ℝ (Fin 2)) := ball 0 1
    let K : Set (EuclideanSpace ℝ (Fin 2)) := closedBall 0 1
    let x : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 / 2)
    B.IsLipschitzDomain (EuclideanSpace ℝ (Fin 1)) ∧
      inradius B = 1 ∧
      inradius B * (μHE[1] (frontier B)).toReal = 2 * volume.real B ∧
      2 * volume.real B = 2 * Real.pi ∧
      (volume.real (ball (0 : EuclideanSpace ℝ (Fin 1)) 1) * (1 : ℝ) ^ 1 / 2) * ‖x‖ = 1 / 2 ∧
      (volume.real (ball (0 : EuclideanSpace ℝ (Fin 1)) 1) * (1 : ℝ) ^ 1 / 2) * ‖x‖ ≤
        volume.real K ∧
      volume.real K = Real.pi := by
  intro B K x
  have hopen : IsOpen B := isOpen_ball
  have hbdd : Bornology.IsBounded B := isBounded_ball
  have hconv : Convex ℝ B := convex_ball 0 1
  have hne : B.Nonempty := ⟨0, mem_ball_self one_pos⟩
  have hLip : B.IsLipschitzDomain (EuclideanSpace ℝ (Fin 1)) :=
    isLipschitzDomain_of_isOpen_isBounded (n := 2) le_rfl hopen hbdd hconv hne
  have hinr : inradius B = 1 := by
    refine le_antisymm ?_ ?_
    · have h2 : 2 * inradius B ≤ Metric.diam B := two_mul_inradius_le_diam hbdd
      have hd : Metric.diam B ≤ 2 := by
        simpa using (Metric.diam_ball (x := (0 : EuclideanSpace ℝ (Fin 2))) zero_le_one)
      linarith
    · have hbddA : BddAbove {r : ℝ | 0 < r ∧ ∃ y ∈ B, ball y r ⊆ B} :=
        ⟨Metric.diam B / 2, fun s ⟨_, _, _, hs⟩ ↦ by
          linarith [two_mul_le_diam_of_ball_subset hbdd hs]⟩
      exact le_csSup hbddA ⟨one_pos, 0, mem_ball_self one_pos, Subset.rfl⟩
  have hvol : volume.real B = Real.pi := by
    rw [TauCeti.volume_real_unitBall, finrank_euclideanSpace_fin]
    norm_num
  have hvolK : volume.real K = Real.pi := by
    rw [measureReal_def, Measure.addHaar_closedBall_eq_addHaar_ball, ← measureReal_def, hvol]
  have hper : (μHE[1] (frontier B)).toReal = 2 * Real.pi := by
    have hpeq := perimeter_eq_euclideanHausdorffMeasure_frontier_ball_euclideanFinTwo.2.1
    rw [hpeq, ENNReal.toReal_ofReal (by positivity)]
  have hx_norm : ‖x‖ = 1 / 2 := by
    change ‖EuclideanSpace.single (0 : Fin 2) (1 / 2 : ℝ)‖ = 1 / 2
    rw [PiLp.norm_single]
    norm_num
  have hx_mem : x ∈ K := by
    rw [mem_closedBall_zero_iff, hx_norm]
    norm_num
  have hω1 : volume.real (ball (0 : EuclideanSpace ℝ (Fin 1)) 1) = 2 := by
    rw [measureReal_def, ← Measure.addHaar_closedBall_eq_addHaar_ball, ← measureReal_def,
      TauCeti.volume_real_closedBall_of_finrank_eq_one (by simp) 0 zero_le_one]
    norm_num
  have hcone_val :
      (volume.real (ball (0 : EuclideanSpace ℝ (Fin 1)) 1) * (1 : ℝ) ^ 1 / 2) * ‖x‖ = 1 / 2 := by
    rw [hω1, hx_norm]
    norm_num
  have hcone : (volume.real (ball (0 : EuclideanSpace ℝ (Fin 1)) 1) * (1 : ℝ) ^ 1 / 2) * ‖x‖ ≤
      volume.real K := by
    simpa using cone_volumeReal_le (n := 2) le_rfl (convex_closedBall 0 1) one_pos Subset.rfl
      hx_mem measure_closedBall_lt_top.ne
  refine ⟨hLip, hinr, ?_, ?_, hcone_val, hcone, hvolK⟩
  · rw [hinr, hper, hvol]; ring
  · rw [hvol]

end Witnesses

end Convex

end

end
