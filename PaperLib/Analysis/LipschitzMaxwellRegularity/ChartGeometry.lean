module

public import PaperLib.Analysis.LipschitzMaxwellRegularity.Defs.VectorCalculus
public import PaperLib.Analysis.LipschitzMaxwellRegularity.DomainGeometry.Slobodeckij
public import TauCeti.Analysis.Calculus.GraphFlattening
public import TauCeti.Analysis.Normed.Lp.GraphDomain
public import TauCeti.Analysis.Sobolev.W1p.Basic
public import TauCeti.Analysis.Sobolev.W1p.Zero

import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Sobolev.Trace.IntegrationByParts
import TauCeti.Analysis.Sobolev.W1p.Density
import TauCeti.Analysis.Sobolev.W1p.MeasurePreserving
import TauCeti.Geometry.Euclidean.Volume.Measure
import TauCeti.MeasureTheory.Function.AreaFormula.Graph
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Chart Geometry, Interior Annihilation, and Surface Area Formulae on $\mathbb{R}^3$

This module collects the geometric, measure-theoretic, and Gauss--Green integration-by-parts
helpers used to construct the $H^{1/2}(\partial U_1)$ flux trace on $C^{1,1}$ boundary charts.

## Main declarations

* `MeasureTheory.split3`: linear isometry equivalence
  $\mathbb{R}^3 \simeq_{\ell^2} \mathbb{R} \times \mathbb{R}^2$.
* `MeasureTheory.chartAffEquiv`: affine isometry equivalence associated to a
  `BoundaryGraphChart 3`.
* `MeasureTheory.setIntegral_interior_cutoff_eq_zero`: annihilation of bulk pairing against
  cutoffs supported away from $\partial U_1$.
* `MeasureTheory.singleChart_bulk_eq_plane_of_testFunction`: flattened single-chart
  Gauss--Green formula on smooth compactly supported test functions.
* `MeasureTheory.frontierSurfaceMeasure_restrict_le_map_graph`,
  `MeasureTheory.singleChart_patch_eq_image`, `MeasureTheory.singleChart_far_dist_lower`,
  `MeasureTheory.singleChart_surface_integral_eq_plane`: boundary Hausdorff measure comparison,
  far-field separation, and area-formula reduction to $\mathbb{R}^2$.
-/

public section

noncomputable section

namespace MeasureTheory

open Filter Metric Set TauCeti TopologicalSpace Topology
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal
open scoped RealInnerProductSpace

private abbrev Plane2 := EuclideanSpace ℝ (Fin 2)

/-! ### Rigid coordinate isometries for `BoundaryGraphChart 3` -/

/-- Linear isometry equivalence `Euclid3 ≃ₗᵢ[ℝ] WithLp 2 (ℝ × Plane2)` sending `x` to
`(verticalCoord x, tangentialCoord x)`. -/
@[expose] def split3 : Euclid3 ≃ₗᵢ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)) :=
  { toFun := fun x ↦ WithLp.toLp 2 (verticalCoord x, tangentialCoord x)
    invFun := fun p ↦ @euclideanSplitJoin 3 p.snd p.fst
    left_inv := fun x ↦ euclideanSplitJoin_tangentialCoord_verticalCoord x
    right_inv := fun p ↦ by
      apply (WithLp.ext_iff 2).2
      apply Prod.ext
      · exact verticalCoord_euclideanSplitJoin (by omega : 0 < 3) p.snd p.fst
      · exact @tangentialCoord_euclideanSplitJoin 3 p.snd p.fst
    map_add' := fun x y ↦ by
      apply (WithLp.ext_iff 2).2
      apply Prod.ext
      · exact verticalCoord_add x y
      · ext i; simp [tangentialCoord_apply]
    map_smul' := fun c x ↦ by
      apply (WithLp.ext_iff 2).2
      apply Prod.ext
      · simp
      · ext i; simp [tangentialCoord_apply]
    norm_map' := fun x ↦ by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]
      have hsq := norm_sq_euclideanSplitJoin (by omega : 0 < 3)
        (tangentialCoord x) (verticalCoord x)
      rw [euclideanSplitJoin_tangentialCoord_verticalCoord] at hsq
      change ‖verticalCoord x‖ ^ 2 + ‖tangentialCoord x‖ ^ 2 = ‖x‖ ^ 2
      rw [Real.norm_eq_abs, sq_abs]
      linarith }

@[simp] theorem split3_apply (x : Euclid3) :
    split3 x = WithLp.toLp 2 (verticalCoord x, tangentialCoord x) := rfl

@[simp] theorem split3_fst (x : Euclid3) : (split3 x).fst = verticalCoord x := rfl

@[simp] theorem split3_snd (x : Euclid3) : (split3 x).snd = tangentialCoord x := rfl

@[simp] theorem split3_symm_apply (p : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2))) :
    split3.symm p = @euclideanSplitJoin 3 p.snd p.fst := rfl

/-- Affine isometry equivalence `Euclid3 ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × Plane2)` for a local boundary
graph chart `C : BoundaryGraphChart 3`. -/
@[expose] def chartAffEquiv (C : BoundaryGraphChart 3) :
    Euclid3 ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)) :=
  ((AffineIsometryEquiv.constVAdd ℝ Euclid3 (-C.center)).trans
    C.rotation.toAffineIsometryEquiv).trans split3.toAffineIsometryEquiv

@[simp] theorem chartAffEquiv_apply (C : BoundaryGraphChart 3) (x : Euclid3) :
    chartAffEquiv C x = split3 (C.toCoord x) := by
  simp only [chartAffEquiv, AffineIsometryEquiv.coe_trans, Function.comp_apply,
    AffineIsometryEquiv.coe_constVAdd, LinearIsometryEquiv.coe_toAffineIsometryEquiv,
    BoundaryGraphChart.toCoord_apply, vadd_eq_add, neg_add_eq_sub]

@[simp] theorem chartAffEquiv_symm_apply (C : BoundaryGraphChart 3)
    (p : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2))) :
    (chartAffEquiv C).symm p = C.fromCoord (split3.symm p) := by
  rw [AffineIsometryEquiv.symm_apply_eq, chartAffEquiv_apply, C.toCoord_fromCoord,
    LinearIsometryEquiv.apply_symm_apply]

theorem chartAffEquiv_center (C : BoundaryGraphChart 3) :
    chartAffEquiv C C.center = 0 := by
  rw [chartAffEquiv_apply, BoundaryGraphChart.toCoord_apply, sub_self, map_zero, map_zero]

/-! ### Elementary Gagliardo, Sobolev density, and pairing helpers -/

/-- Squared $H^{1/2}$ Gagliardo seminorm in dimension $2$ written as a double `lintegral`. -/
lemma gagliardoSeminorm_half_two_sq {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] (μ : Measure E) (u : E → ℝ) :
    gagliardoSeminorm 2 (1 / 2) 2 univ μ u ^ (2 : ℝ) =
      ∫⁻ z : E × E,
        ENNReal.ofReal (|u z.1 - u z.2| ^ 2 / ‖z.1 - z.2‖ ^ 3) ∂(μ.prod μ) := by
  rw [gagliardoSeminorm_apply, Measure.restrict_univ, eLpNorm'_eq_lintegral_eNorm,
    ← ENNReal.rpow_mul, one_div_mul_cancel (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one]
  refine lintegral_congr fun z ↦ ?_
  rw [gagliardoDiffQuotient_apply, Real.eNorm_eq_ofReal_abs,
    ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)]
  congr 1
  rw [show (((2 : ℕ) : ℝ) + 1 / 2 * 2) / 2 = 3 / 2 by norm_num, abs_div,
    abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), Real.rpow_two, div_pow,
    ← Real.rpow_natCast (‖z.1 - z.2‖ ^ (3 / 2 : ℝ)) 2,
    ← Real.rpow_mul (norm_nonneg _)]
  norm_num

/-- Zero belongs to `MemBoundarySlobodeckij s 2 Ω`. -/
lemma memBoundarySlobodeckij_two_zero (s : ℝ) (Ω : Set Euclid3) :
    MemBoundarySlobodeckij s 2 Ω (fun _ ↦ 0) := by
  rw [memBoundarySlobodeckij_iff, memSlobodeckij_iff, Measure.restrict_univ,
    gagliardoSeminorm_const 2 s zero_lt_two]
  exact ⟨MemLp.zero, ENNReal.zero_lt_top⟩

/-- `MemBoundarySlobodeckij s 2 Ω` is closed under addition. -/
lemma memBoundarySlobodeckij_two_add {s : ℝ} {Ω : Set Euclid3} {u v : Euclid3 → ℝ}
    (hu : MemBoundarySlobodeckij s 2 Ω u) (hv : MemBoundarySlobodeckij s 2 Ω v) :
    MemBoundarySlobodeckij s 2 Ω (u + v) := by
  rw [memBoundarySlobodeckij_iff, memSlobodeckij_iff] at hu hv ⊢
  refine ⟨hu.1.add hv.1, ?_⟩
  exact (gagliardoSeminorm_two_add_le 2 s univ (frontierSurfaceMeasure Ω)
    hu.1.aemeasurable hv.1.aemeasurable).trans_lt (ENNReal.add_lt_top.mpr ⟨hu.2, hv.2⟩)

/-- `MemBoundarySlobodeckij s 2 Ω` is closed under finite sums. -/
lemma memBoundarySlobodeckij_two_sum {ι : Type*} {s : ℝ} {Ω : Set Euclid3}
    (t : Finset ι) {f : ι → Euclid3 → ℝ}
    (hf : ∀ i ∈ t, MemBoundarySlobodeckij s 2 Ω (f i)) :
    MemBoundarySlobodeckij s 2 Ω (fun x ↦ ∑ i ∈ t, f i x) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using memBoundarySlobodeckij_two_zero s Ω
  | @insert a t ha ih =>
    have hsum : (fun x ↦ ∑ i ∈ insert a t, f i x) = f a + fun x ↦ ∑ i ∈ t, f i x := by
      ext x; simp [Finset.sum_insert ha]
    rw [hsum]
    exact memBoundarySlobodeckij_two_add (hf a (Finset.mem_insert_self a t))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Triangle inequality for finite sums in `boundarySlobodeckijNorm s 2 Ω`. -/
lemma boundarySlobodeckijNorm_two_sum_le {ι : Type*} {s : ℝ} {Ω : Set Euclid3}
    (t : Finset ι) {f : ι → Euclid3 → ℝ}
    (hf : ∀ i ∈ t, MemBoundarySlobodeckij s 2 Ω (f i)) :
    boundarySlobodeckijNorm s 2 Ω (fun x ↦ ∑ i ∈ t, f i x) ≤
      ∑ i ∈ t, boundarySlobodeckijNorm s 2 Ω (f i) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simp [boundarySlobodeckijNorm_two_zero]
  | @insert a t ha ih =>
    have hsum : (fun x ↦ ∑ i ∈ insert a t, f i x) = f a + fun x ↦ ∑ i ∈ t, f i x := by
      ext x; simp [Finset.sum_insert ha]
    rw [hsum, Finset.sum_insert ha]
    have hmem_t := memBoundarySlobodeckij_two_sum t fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    exact (boundarySlobodeckijNorm_two_add_le (hf a (Finset.mem_insert_self a t)) hmem_t).trans
      (add_le_add le_rfl (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

/-- Two continuous real functionals on $W^{1,2}(E)$ agreeing on test functions are equal. -/
lemma eq_of_dense_testFunction_top
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {F G : W1p (volume : Measure E) ⊤ 2 → ℝ}
    (hF : Continuous F) (hG : Continuous G)
    (h : ∀ φ : 𝓓((⊤ : Opens E), ℝ),
      F (W1p.ofTestFunctionₗ volume ⊤ 2 φ) = G (W1p.ofTestFunctionₗ volume ⊤ 2 φ))
    (u : W1p (volume : Measure E) ⊤ 2) :
    F u = G u :=
  (W1p.denseRange_ofTestFunctionₗ_top (mu := volume) (p := 2) ENNReal.ofNat_ne_top).induction_on u
    (isClosed_eq hF hG) h

/-- A bounded linear map $W^{1,2}(E_1) \to L^2(E_2)$ whose outputs vanish a.e. outside $S$ on
test functions has outputs vanishing a.e. outside $S$ on all of $W^{1,2}(E_1)$. -/
lemma ae_zero_outside_of_dense_testFunction_top
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [FiniteDimensional ℝ E₁] [MeasurableSpace E₁] [BorelSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    [FiniteDimensional ℝ E₂] [MeasurableSpace E₂] [BorelSpace E₂]
    (T : W1p (volume : Measure E₁) ⊤ 2 →L[ℝ] Lp ℝ 2 (volume : Measure E₂))
    (S : Set E₂)
    (h : ∀ φ : 𝓓((⊤ : Opens E₁), ℝ),
      ∀ᵐ y ∂(volume : Measure E₂),
        y ∉ S → T (W1p.ofTestFunctionₗ volume ⊤ 2 φ) y = 0)
    (u : W1p (volume : Measure E₁) ⊤ 2) :
    ∀ᵐ y ∂(volume : Measure E₂), y ∉ S → T u y = 0 := by
  have hu_mem : u ∈ closure (Set.range (W1p.ofTestFunctionₗ (volume : Measure E₁) ⊤ 2)) :=
    (W1p.denseRange_ofTestFunctionₗ_top (mu := volume) (p := 2) ENNReal.ofNat_ne_top) u
  obtain ⟨w, hw_mem, hw_tend⟩ := mem_closure_iff_seq_limit.mp hu_mem
  choose φ hφ using hw_mem
  have hφ_tend : Tendsto (fun n ↦ W1p.ofTestFunctionₗ (volume : Measure E₁) ⊤ 2 (φ n))
      atTop (𝓝 u) := hw_tend.congr fun n ↦ (hφ n).symm
  have hT_tend : Tendsto (fun n ↦ T (W1p.ofTestFunctionₗ (volume : Measure E₁) ⊤ 2 (φ n)))
      atTop (𝓝 (T u)) := (T.continuous.tendsto u).comp hφ_tend
  have htm : TendstoInMeasure (volume : Measure E₂)
      (fun n ↦ (T (W1p.ofTestFunctionₗ (volume : Measure E₁) ⊤ 2 (φ n)) : E₂ → ℝ))
      atTop (T u : E₂ → ℝ) :=
    tendstoInMeasure_of_tendsto_Lp hT_tend
  obtain ⟨ns, _, hns_ae⟩ := htm.exists_seq_tendsto_ae
  filter_upwards [hns_ae, ae_all_iff.mpr fun k ↦ h (φ (ns k))] with y hy hzero hyS
  exact tendsto_nhds_unique (hy.congr fun k ↦ hzero k hyS) tendsto_const_nhds

/-- Continuity of the bulk integration-by-parts pairing on $W^{1,2}(\mathbb{R}^3)$ over an open
set $U_1$. -/
lemma continuous_bulkPairing_euclid3
    {U₁ : Set Euclid3} (hU₁ : IsOpen U₁) (j : Fin 3)
    {f : Euclid3 → ℝ} (hf_cd : ContDiff ℝ 1 f) (hf_cs : HasCompactSupport f) :
    Continuous fun u : W1p (volume : Measure Euclid3) ⊤ 2 ↦
      ∫ x in U₁, (W1p.value u x * partialDerivReal j f x +
        ⟪EuclideanSpace.single j (1 : ℝ), W1p.gradient u x⟫_ℝ * f x) := by
  let μ₀ : Measure Euclid3 := volume.restrict ((⊤ : Opens Euclid3) : Set Euclid3)
  have hμ₀ : μ₀ = volume := by simp [μ₀]
  have hp_mem : MemLp (U₁.indicator (partialDerivReal j f)) 2 μ₀ := by
    rw [hμ₀]
    have hcont : Continuous (partialDerivReal j f) := by
      rw [funext (partialDerivReal_apply j f)]
      exact (hf_cd.continuous_fderiv one_ne_zero).clm_apply continuous_const
    exact (hcont.memLp_of_hasCompactSupport
      (hasCompactSupport_partialDerivReal j hf_cs)).indicator hU₁.measurableSet.nullMeasurableSet
  have hq_mem :
      MemLp (U₁.indicator (fun x ↦ f x • EuclideanSpace.single j (1 : ℝ))) 2 μ₀ := by
    rw [hμ₀]
    exact ((hf_cd.continuous.smul continuous_const).memLp_of_hasCompactSupport
      hf_cs.smul_right).indicator hU₁.measurableSet.nullMeasurableSet
  let pLp : Lp ℝ 2 μ₀ := hp_mem.toLp _
  let qLp : Lp Euclid3 2 μ₀ := hq_mem.toLp _
  have heq : ∀ u : W1p (volume : Measure Euclid3) ⊤ 2,
      (∫ x in U₁, (W1p.value u x * partialDerivReal j f x +
        ⟪EuclideanSpace.single j (1 : ℝ), W1p.gradient u x⟫_ℝ * f x)) =
      ⟪pLp, W1p.valueL u⟫_ℝ + ⟪qLp, W1p.gradientL u⟫_ℝ := by
    intro u
    rw [L2.inner_def, L2.inner_def, ← integral_add
      (L2.integrable_inner pLp (W1p.valueL u)) (L2.integrable_inner qLp (W1p.gradientL u)),
      ← integral_indicator hU₁.measurableSet]
    have hvol :
        (∫ a, (⟪pLp a, (W1p.valueL u) a⟫_ℝ +
          ⟪qLp a, (W1p.gradientL u) a⟫_ℝ) ∂μ₀) =
        ∫ a, (⟪pLp a, (W1p.valueL u) a⟫_ℝ + ⟪qLp a, (W1p.gradientL u) a⟫_ℝ) :=
      congrArg (integral · _) hμ₀
    rw [hvol]
    refine integral_congr_ae ?_
    have hp_ae : pLp =ᵐ[volume] U₁.indicator (partialDerivReal j f) := by
      simpa only [hμ₀] using hp_mem.coeFn_toLp
    have hq_ae :
        qLp =ᵐ[volume] U₁.indicator (fun x ↦ f x • EuclideanSpace.single j (1 : ℝ)) := by
      simpa only [hμ₀] using hq_mem.coeFn_toLp
    filter_upwards [hp_ae, hq_ae] with x hpx hqx
    rw [hpx, hqx, W1p.valueL_apply, W1p.gradientL_apply, RCLike.inner_apply, conj_trivial]
    by_cases hxU : x ∈ U₁
    · simp only [indicator_of_mem hxU, real_inner_smul_left]
      ring
    · simp [indicator_of_notMem hxU]
  simp_rw [heq]
  exact (continuous_const.inner (W1p.valueL (p := 2)).continuous).add
    (continuous_const.inner (W1p.gradientL (p := 2)).continuous)

/-- Integrability of the bulk pairing integrand on $U_1$ for smooth compactly supported $f$. -/
lemma integrableOn_bulk_term
    {U₁ : Set Euclid3} (j : Fin 3) {f : Euclid3 → ℝ}
    (hf_cd : ContDiff ℝ ∞ f) (hf_cs : HasCompactSupport f)
    (u : W1p (volume : Measure Euclid3) ⊤ 2) :
    IntegrableOn (fun x ↦ W1p.value u x * partialDerivReal j f x +
      ⟪EuclideanSpace.single j (1 : ℝ), W1p.gradient u x⟫_ℝ * f x) U₁ volume := by
  have hv : MemLp (W1p.value u) 2 volume := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using Lp.memLp (W1p.value u)
  have hd : MemLp (partialDerivReal j f) 2 volume :=
    (contDiff_partialDerivReal j hf_cd).continuous.memLp_of_hasCompactSupport
      (hasCompactSupport_partialDerivReal j hf_cs)
  have hg :
      MemLp (fun x ↦ ⟪EuclideanSpace.single j (1 : ℝ), W1p.gradient u x⟫_ℝ) 2 volume := by
    have hg' : MemLp (W1p.gradient u) 2 volume := by
      simpa only [Opens.coe_top, Measure.restrict_univ] using Lp.memLp (W1p.gradient u)
    exact (innerSL ℝ (EuclideanSpace.single j (1 : ℝ))).comp_memLp' hg'
  have hf_lp : MemLp f 2 volume := hf_cd.continuous.memLp_of_hasCompactSupport hf_cs
  exact ((hv.integrable_mul hd).add (hg.integrable_mul hf_lp)).integrableOn

/-! ### Interior cutoff annihilation -/

/-- If a smooth cutoff $\eta$ has support disjoint from $\partial U_1$, then the bulk pairing on
$U_1$ against $\eta \psi$ vanishes identically for every $u \in W^{1,2}(\mathbb{R}^3)$. -/
lemma setIntegral_interior_cutoff_eq_zero
    {U₁ : Set Euclid3} (hU₁ : IsOpen U₁) {j : Fin 3}
    {η ψ : Euclid3 → ℝ} (hη_cd : ContDiff ℝ ∞ η)
    (hη_sub : tsupport η ⊆ (frontier U₁)ᶜ)
    (hψ_cd : ContDiff ℝ ∞ ψ) (hψ_cs : HasCompactSupport ψ)
    (u : W1p (volume : Measure Euclid3) ⊤ 2) :
    ∫ x in U₁, (W1p.value u x * partialDerivReal j (fun y ↦ η y * ψ y) x +
        ⟪EuclideanSpace.single j (1 : ℝ), W1p.gradient u x⟫_ℝ * (η x * ψ x)) = 0 := by
  let θ : Euclid3 → ℝ := fun x ↦ η x * ψ x
  have hθ_cd : ContDiff ℝ ∞ θ := hη_cd.mul hψ_cd
  have hθ_cs : HasCompactSupport θ := hψ_cs.mul_left
  have hθ_sub : tsupport θ ⊆ (frontier U₁)ᶜ :=
    (tsupport_mul_subset_left (f := η) (g := ψ)).trans hη_sub
  let θ₁ : Euclid3 → ℝ := U₁.indicator θ
  have hθ₁_loc : ∀ x : Euclid3,
      (x ∈ U₁ ∧ θ₁ =ᶠ[𝓝 x] θ) ∨ (x ∉ U₁ ∧ θ₁ =ᶠ[𝓝 x] 0) := by
    intro x
    by_cases hxU : x ∈ U₁
    · refine Or.inl ⟨hxU, ?_⟩
      filter_upwards [hU₁.mem_nhds hxU] with y hy
      exact indicator_of_mem hy θ
    · refine Or.inr ⟨hxU, ?_⟩
      by_cases hxcl : x ∈ closure U₁
      · have hxfr : x ∈ frontier U₁ := by
          rw [hU₁.frontier_eq]; exact ⟨hxcl, hxU⟩
        have hnot : x ∉ tsupport θ := fun hm ↦ hθ_sub hm hxfr
        filter_upwards [(isClosed_tsupport θ).isOpen_compl.mem_nhds hnot] with y hy
        by_cases hyU : y ∈ U₁
        · simp [θ₁, hyU, image_eq_zero_of_notMem_tsupport hy]
        · simp [θ₁, hyU]
      · filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hxcl] with y hy
        have hyU : y ∉ U₁ := fun hm ↦ hy (subset_closure hm)
        simp [θ₁, hyU]
  have hθ₁_cd : ContDiff ℝ ∞ θ₁ := by
    rw [contDiff_iff_contDiffAt]
    intro x
    rcases hθ₁_loc x with ⟨_, heq⟩ | ⟨_, heq⟩
    · exact hθ_cd.contDiffAt.congr_of_eventuallyEq heq
    · exact contDiffAt_const.congr_of_eventuallyEq heq
  have hθ₁_cs : HasCompactSupport θ₁ :=
    HasCompactSupport.of_support_subset_isCompact hθ_cs.isCompact fun x hx ↦
      subset_tsupport θ (by
        rw [Function.mem_support] at hx ⊢
        intro h0; exact hx (by simp [θ₁, h0]))
  let Φ₁ : 𝓓((⊤ : Opens Euclid3), ℝ) :=
    TestFunction.mk θ₁ hθ₁_cd hθ₁_cs (subset_univ _)
  have hweak := ((W1p.hasWeakFDerivOn u).hasWeakLineDerivOn
    (EuclideanSpace.single j (1 : ℝ))).integral_lineDeriv_smul_eq_neg_integral_smul Φ₁
  have hfd : ∀ x : Euclid3,
      lineDeriv ℝ (Φ₁ : Euclid3 → ℝ) x (EuclideanSpace.single j (1 : ℝ)) =
        U₁.indicator (partialDerivReal j θ) x := by
    intro x
    have hdiff : DifferentiableAt ℝ (Φ₁ : Euclid3 → ℝ) x :=
      (hθ₁_cd.differentiable (by simp)) x
    rw [hdiff.lineDeriv_eq_fderiv]
    change fderiv ℝ θ₁ x (EuclideanSpace.single j (1 : ℝ)) =
      U₁.indicator (partialDerivReal j θ) x
    rcases hθ₁_loc x with ⟨hxU, heq⟩ | ⟨hxU, heq⟩
    · rw [heq.fderiv_eq, indicator_of_mem hxU, partialDerivReal_apply]
    · rw [heq.fderiv_eq, indicator_of_notMem hxU]; simp
  have h1 : (∫ x in U₁, W1p.value u x * partialDerivReal j θ x) =
      ∫ x, lineDeriv ℝ (Φ₁ : Euclid3 → ℝ) x (EuclideanSpace.single j (1 : ℝ)) •
        W1p.value u x := by
    rw [← integral_indicator hU₁.measurableSet]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [hfd x, smul_eq_mul]
    by_cases hxU : x ∈ U₁ <;> simp [hxU, mul_comm]
  have h2 : (∫ x in U₁, ⟪EuclideanSpace.single j (1 : ℝ), W1p.gradient u x⟫_ℝ * θ x) =
      ∫ x, (Φ₁ : Euclid3 → ℝ) x •
        ⟪EuclideanSpace.single j (1 : ℝ), W1p.gradient u x⟫_ℝ := by
    rw [← integral_indicator hU₁.measurableSet]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    change U₁.indicator
        (fun y ↦ ⟪EuclideanSpace.single j (1 : ℝ), W1p.gradient u y⟫_ℝ * θ y) x =
      θ₁ x * ⟪EuclideanSpace.single j (1 : ℝ), W1p.gradient u x⟫_ℝ
    by_cases hxU : x ∈ U₁ <;> simp [θ₁, hxU, mul_comm]
  have hint1 : IntegrableOn (fun x ↦ W1p.value u x * partialDerivReal j θ x) U₁ volume := by
    have hv : MemLp (W1p.value u) 2 volume := by
      simpa only [Opens.coe_top, Measure.restrict_univ] using Lp.memLp (W1p.value u)
    have hd : MemLp (partialDerivReal j θ) 2 volume :=
      (contDiff_partialDerivReal j hθ_cd).continuous.memLp_of_hasCompactSupport
        (hasCompactSupport_partialDerivReal j hθ_cs)
    exact (hv.integrable_mul hd).integrableOn
  have hint2 : IntegrableOn
      (fun x ↦ ⟪EuclideanSpace.single j (1 : ℝ), W1p.gradient u x⟫_ℝ * θ x)
      U₁ volume := by
    have hg : MemLp
        (fun x ↦ ⟪EuclideanSpace.single j (1 : ℝ), W1p.gradient u x⟫_ℝ) 2 volume := by
      have hg' : MemLp (W1p.gradient u) 2 volume := by
        simpa only [Opens.coe_top, Measure.restrict_univ] using Lp.memLp (W1p.gradient u)
      exact (innerSL ℝ (EuclideanSpace.single j (1 : ℝ))).comp_memLp' hg'
    have hθ_lp : MemLp θ 2 volume := hθ_cd.continuous.memLp_of_hasCompactSupport hθ_cs
    exact (hg.integrable_mul hθ_lp).integrableOn
  rw [integral_add hint1 hint2, h1, h2]
  have hweak' :
      (∫ x, lineDeriv ℝ (Φ₁ : Euclid3 → ℝ) x (EuclideanSpace.single j (1 : ℝ)) •
        W1p.value u x) =
      -∫ x, (Φ₁ : Euclid3 → ℝ) x •
        ⟪EuclideanSpace.single j (1 : ℝ), W1p.gradient u x⟫_ℝ := by
    simpa only [innerSL_apply_apply, real_inner_comm] using hweak
  linarith

/-! ### Single-chart Gauss--Green identity on test functions -/

private lemma integral_Ioi_fderiv_fst_eq_neg
    {H : WithLp 2 (ℝ × Plane2) → ℝ} (hH_cd : ContDiff ℝ 1 H) (hH_cs : HasCompactSupport H)
    (y' : Plane2) :
    ∫ s in Ioi (0 : ℝ), fderiv ℝ H (WithLp.toLp 2 (s, y')) (WithLp.toLp 2 (1, (0 : Plane2))) =
      -H (WithLp.toLp 2 (0, y')) := by
  let path : ℝ → WithLp 2 (ℝ × Plane2) := fun s ↦ WithLp.toLp 2 (s, y')
  have hpath_cont : Continuous path :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ Plane2).symm.continuous.comp
      (continuous_id.prodMk continuous_const)
  let f : ℝ → ℝ := fun s ↦ H (path s)
  let f' : ℝ → ℝ := fun s ↦ fderiv ℝ H (path s) (WithLp.toLp 2 (1, (0 : Plane2)))
  have hf_cont : Continuous f := hH_cd.continuous.comp hpath_cont
  have hf_deriv : ∀ s : ℝ, HasDerivAt f (f' s) s := fun s ↦ by
    have hp : HasDerivAt path (WithLp.toLp 2 (1, (0 : Plane2))) s :=
      ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ Plane2).symm.hasFDerivAt).comp_hasDerivAt s
        ((hasDerivAt_id s).prodMk (hasDerivAt_const s y'))
    exact (hH_cd.differentiable one_ne_zero (path s)).hasFDerivAt.comp_hasDerivAt s hp
  obtain ⟨R, hR⟩ := hH_cs.isCompact.isBounded.subset_closedBall (0 : WithLp 2 (ℝ × Plane2))
  have hzero_f : ∀ s : ℝ, max R 0 + 1 ≤ s → f s = 0 := fun s hs ↦ by
    refine image_eq_zero_of_notMem_tsupport (f := H) fun hm ↦ ?_
    have hb := mem_closedBall_zero_iff.mp (hR hm)
    have hle : s ≤ ‖path s‖ := by
      have habs : |s| ≤ ‖path s‖ := by simpa [path] using WithLp.norm_fst_le (x := path s)
      exact (le_abs_self s).trans habs
    linarith [le_max_left R 0]
  have hzero_f' : ∀ s : ℝ, max R 0 + 1 < s → f' s = 0 := fun s hs ↦ by
    have hnot : path s ∉ tsupport H := fun hm ↦ by
      have hb := mem_closedBall_zero_iff.mp (hR hm)
      have hle : s ≤ ‖path s‖ := by
        have habs : |s| ≤ ‖path s‖ := by simpa [path] using WithLp.norm_fst_le (x := path s)
        exact (le_abs_self s).trans habs
      linarith [le_max_left R 0]
    simp [f', fderiv_of_notMem_tsupport ℝ hnot]
  have hf'_cont : Continuous f' :=
    ((hH_cd.continuous_fderiv one_ne_zero).comp hpath_cont).clm_apply continuous_const
  have hf'_cs : HasCompactSupport f' := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc (a := -(max R 0 + 2)) (b := max R 0 + 2)) fun s hs ↦ ?_
    rw [Function.mem_support] at hs
    refine ⟨?_, ?_⟩
    · by_contra! hlt
      have hnot : path s ∉ tsupport H := fun hm ↦ by
        have hb := mem_closedBall_zero_iff.mp (hR hm)
        have hle : -s ≤ ‖path s‖ := by
          have habs : |s| ≤ ‖path s‖ := by simpa [path] using WithLp.norm_fst_le (x := path s)
          exact (neg_le_abs s).trans habs
        linarith [le_max_left R 0]
      exact hs (by simp [f', fderiv_of_notMem_tsupport ℝ hnot])
    · by_contra! hgt
      exact hs (hzero_f' s (by linarith))
  have hf'_int : IntegrableOn f' (Ioi (0 : ℝ)) volume :=
    (hf'_cont.integrable_of_hasCompactSupport hf'_cs).integrableOn
  have hf_lim : Tendsto f atTop (𝓝 0) :=
    tendsto_const_nhds.congr' ((eventually_ge_atTop (max R 0 + 1)).mono fun s hs ↦
      (hzero_f s hs).symm)
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto (a := 0) (m := 0)
    hf_cont.continuousWithinAt (fun s _ ↦ hf_deriv s) hf'_int hf_lim
  simpa [f, f', path] using hftc

/-- Single-chart Gauss--Green identity on $U_1$ for smooth compactly supported test functions
$\xi \in C_c^\infty(\mathbb{R}^3)$, reducing the bulk integral to an integral over
$\mathbb{R}^2$. -/
lemma singleChart_bulk_eq_plane_of_testFunction
    {U₁ : Set Euclid3} (hU₁ : IsOpen U₁) {r₀ M : ℝ} (hr₀ : 0 < r₀) (hM : 0 < M)
    (C : BoundaryGraphChart 3) (hC_cd : ContDiff ℝ 1 C.profile)
    (hC_match : C.MatchesCylinder r₀ M U₁)
    {η ψ : Euclid3 → ℝ} (hη_cd : ContDiff ℝ ∞ η)
    (hη_sub : tsupport η ⊆ ball C.center (r₀ / (4 * (M + 1))))
    (hψ_cd : ContDiff ℝ ∞ ψ) (j : Fin 3) (ξ : 𝓓((⊤ : Opens Euclid3), ℝ)) :
    let e := chartAffEquiv C
    let v : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)) :=
      e.linearIsometryEquiv (EuclideanSpace.single j (1 : ℝ))
    let Φ : EuclideanSpace ℝ (Fin 2) → Euclid3 :=
      fun y' ↦ e.symm (normalGraphEmbedding C.profile y')
    ∫ x in U₁, (ξ x * partialDerivReal j (fun y ↦ η y * ψ y) x +
        ⟪EuclideanSpace.single j (1 : ℝ), ∇ (ξ : Euclid3 → ℝ) x⟫_ℝ * (η x * ψ x)) =
      ∫ y' : EuclideanSpace ℝ (Fin 2), (fderiv ℝ C.profile y' v.snd - v.fst) *
        (η (Φ y') * ξ (Φ y')) * ψ (Φ y') := by
  intro e v Φ
  let rStar : ℝ := r₀ / (4 * (M + 1))
  have hrStar_lt : rStar < r₀ := by
    dsimp only [rStar]
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 4 * (M + 1))]
    nlinarith
  let G : Euclid3 → ℝ := fun x ↦ (ξ : Euclid3 → ℝ) x * (η x * ψ x)
  have hG_cd : ContDiff ℝ ∞ G := ξ.contDiff.mul (hη_cd.mul hψ_cd)
  have hG_cs : HasCompactSupport G := ξ.hasCompactSupport.mul_right
  have hG_sub : tsupport G ⊆ ball C.center rStar :=
    (tsupport_mul_subset_right (f := (ξ : Euclid3 → ℝ)) (g := fun y ↦ η y * ψ y)).trans
      ((tsupport_mul_subset_left (f := η) (g := ψ)).trans hη_sub)
  have hfd_G : ∀ x : Euclid3,
      (ξ x * partialDerivReal j (fun y ↦ η y * ψ y) x +
        ⟪EuclideanSpace.single j (1 : ℝ), ∇ (ξ : Euclid3 → ℝ) x⟫_ℝ * (η x * ψ x)) =
      fderiv ℝ G x (EuclideanSpace.single j (1 : ℝ)) := fun x ↦ by
    have hξd : DifferentiableAt ℝ (ξ : Euclid3 → ℝ) x :=
      (ξ.contDiff.differentiable (by simp)) x
    have hηψd : DifferentiableAt ℝ (fun y ↦ η y * ψ y) x :=
      ((hη_cd.mul hψ_cd).differentiable (by simp)) x
    rw [show G = fun y ↦ (ξ : Euclid3 → ℝ) y * (η y * ψ y) from rfl,
      fderiv_fun_mul hξd hηψd, add_apply, smul_apply, smul_apply,
      smul_eq_mul, smul_eq_mul, partialDerivReal_apply, real_inner_comm, inner_gradient_left]
    ring
  simp_rw [hfd_G]
  let F := graphFlattening C.profile hC_cd.continuous
  let Ψmap : WithLp 2 (ℝ × Plane2) ≃ₜ Euclid3 := F.symm.trans e.symm.toHomeomorph
  have hΨ_mp : MeasurePreserving Ψmap volume volume :=
    e.symm.measurePreserving.comp
      (measurePreserving_graphFlattening_symm C.profile hC_cd.continuous)
  have hmem_iff : ∀ x ∈ ball C.center rStar,
      x ∈ U₁ ↔
        F (e x) ∈ (normalHalfSpace (E := Plane2) 0 : Set (WithLp 2 (ℝ × Plane2))) := by
    intro x hx
    have hxb : x ∈ ball C.center r₀ := ball_subset_ball hrStar_lt.le hx
    have hcyl : C.toCoord x ∈ boundaryCylinder 3 r₀ M :=
      C.toCoord_mem_boundaryCylinder_of_mem_ball hr₀ hM.le hxb
    have hmatch1 := congrArg (fun S : Set Euclid3 ↦ C.toCoord x ∈ S)
      (BoundaryGraphChart.matchesCylinder_iff.mp hC_match).1
    simp only [mem_inter_iff, C.mem_image_toCoord, C.fromCoord_toCoord, hcyl, and_true,
      mem_ofPred_eq, true_and] at hmatch1
    rw [hmatch1, SetLike.mem_coe, mem_normalHalfSpace]
    simp only [F, e, graphFlattening_apply, chartAffEquiv_apply, WithLp.toLp_fst, sub_pos]
    exact Iff.rfl
  have hind_eq : ∀ q : WithLp 2 (ℝ × Plane2),
      (Ψmap ⁻¹' U₁).indicator
        (fun q ↦ fderiv ℝ G (Ψmap q) (EuclideanSpace.single j (1 : ℝ))) q =
      (normalHalfSpace (E := Plane2) 0 : Set (WithLp 2 (ℝ × Plane2))).indicator
        (fun q ↦ fderiv ℝ G (Ψmap q) (EuclideanSpace.single j (1 : ℝ))) q := by
    intro q
    by_cases hq : Ψmap q ∈ ball C.center rStar
    · have hiff : Ψmap q ∈ U₁ ↔ q ∈ (normalHalfSpace (E := Plane2) 0 : Set _) := by
        simpa [Ψmap, Homeomorph.trans_apply, F] using hmem_iff (Ψmap q) hq
      by_cases h1 : Ψmap q ∈ U₁
      · rw [indicator_of_mem (show q ∈ Ψmap ⁻¹' U₁ from h1), indicator_of_mem (hiff.mp h1)]
      · rw [indicator_of_notMem (show q ∉ Ψmap ⁻¹' U₁ from h1),
          indicator_of_notMem (fun h2 ↦ h1 (hiff.mpr h2))]
    · have hnot : Ψmap q ∉ tsupport G := fun hm ↦ hq (hG_sub hm)
      have hz : fderiv ℝ G (Ψmap q) (EuclideanSpace.single j (1 : ℝ)) = 0 := by
        simp [fderiv_of_notMem_tsupport ℝ hnot]
      by_cases h1 : q ∈ Ψmap ⁻¹' U₁ <;>
        by_cases h2 : q ∈ (normalHalfSpace (E := Plane2) 0 : Set _) <;>
        simp [h1, h2, hz]
  have hchg : (∫ x in U₁, fderiv ℝ G x (EuclideanSpace.single j (1 : ℝ))) =
      ∫ q in normalHalfSpace (E := Plane2) 0,
        fderiv ℝ G (Ψmap q) (EuclideanSpace.single j (1 : ℝ)) := by
    rw [← hΨ_mp.setIntegral_preimage_emb Ψmap.measurableEmbedding
      (fun x ↦ fderiv ℝ G x (EuclideanSpace.single j (1 : ℝ))) U₁,
      ← integral_indicator (hU₁.measurableSet.preimage Ψmap.continuous.measurable),
      ← integral_indicator (normalHalfSpace (E := Plane2) 0).isOpen.measurableSet]
    exact integral_congr_ae (Eventually.of_forall hind_eq)
  rw [hchg]
  let H : WithLp 2 (ℝ × Plane2) → ℝ := fun q ↦ G (Ψmap q)
  have he_symm_cd : ContDiff ℝ 1 e.symm := by
    have he_fun : ⇑e.symm = fun q ↦ e.symm.linearIsometryEquiv q + e.symm 0 :=
      funext fun q ↦ by simpa using e.symm.map_vadd 0 q
    rw [he_fun]
    exact (e.symm.linearIsometryEquiv :
      WithLp 2 (ℝ × Plane2) →L[ℝ] Euclid3).contDiff.add contDiff_const
  have hH_cd : ContDiff ℝ 1 H :=
    (hG_cd.of_le (by simp)).comp (he_symm_cd.comp (contDiff_graphFlattening_symm hC_cd))
  have hH_cs : HasCompactSupport H := hG_cs.comp_homeomorph Ψmap
  have hchain : ∀ q : WithLp 2 (ℝ × Plane2),
      fderiv ℝ G (Ψmap q) (EuclideanSpace.single j (1 : ℝ)) =
        (v.fst - fderiv ℝ C.profile q.snd v.snd) *
          fderiv ℝ H q (WithLp.toLp 2 (1, (0 : Plane2))) +
        fderiv ℝ H q (WithLp.toLp 2 ((0 : ℝ), v.snd)) := by
    intro q
    set x : Euclid3 := Ψmap q
    have hGeq : G = fun y ↦ H (F (e y)) := funext fun y ↦ by
      simp only [H, Ψmap, Homeomorph.trans_apply, AffineIsometryEquiv.coe_toHomeomorph,
        Homeomorph.symm_apply_apply, AffineIsometryEquiv.symm_apply_apply]
    have he_fd :
        HasFDerivAt e (e.linearIsometryEquiv : Euclid3 →L[ℝ] WithLp 2 (ℝ × Plane2)) x := by
      have he_fun : ⇑e = fun y ↦ e.linearIsometryEquiv y + e 0 := funext fun y ↦ by
        simpa using e.map_vadd 0 y
      rw [he_fun]
      exact (e.linearIsometryEquiv :
        Euclid3 →L[ℝ] WithLp 2 (ℝ × Plane2)).hasFDerivAt.add_const _
    have hex_snd : (e x).snd = q.snd := by
      simp [x, Ψmap, Homeomorph.trans_apply, F]
    have hF_ex : F (e x) = q := by
      simp only [x, Ψmap, Homeomorph.trans_apply, AffineIsometryEquiv.coe_toHomeomorph,
        AffineIsometryEquiv.apply_symm_apply, Homeomorph.apply_symm_apply]
    have hF_fd : HasFDerivAt F
        (graphFlatteningL (fderiv ℝ C.profile q.snd)).toContinuousLinearMap (e x) := by
      rw [← hex_snd]
      exact hasFDerivAt_graphFlattening hC_cd.continuous
        (hC_cd.differentiable one_ne_zero (e x).snd).hasFDerivAt
    have hH_fd : HasFDerivAt H (fderiv ℝ H q) (F (e x)) := by
      rw [hF_ex]; exact (hH_cd.differentiable one_ne_zero q).hasFDerivAt
    have hcomp := (hH_fd.comp x (hF_fd.comp x he_fd))
    have hfd_eq : fderiv ℝ G x =
        (fderiv ℝ H q).comp
          ((graphFlatteningL (fderiv ℝ C.profile q.snd)).toContinuousLinearMap.comp
            (e.linearIsometryEquiv : Euclid3 →L[ℝ] WithLp 2 (ℝ × Plane2))) := by
      rw [hGeq]; exact hcomp.fderiv
    rw [hfd_eq]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_coe, graphFlatteningL_apply]
    have hvec : WithLp.toLp 2 (v.fst - fderiv ℝ C.profile q.snd v.snd, v.snd) =
        (v.fst - fderiv ℝ C.profile q.snd v.snd) • WithLp.toLp 2 (1, (0 : Plane2)) +
        WithLp.toLp 2 ((0 : ℝ), v.snd) := by
      apply (WithLp.ext_iff 2).2
      apply Prod.ext <;> simp
    change fderiv ℝ H q (WithLp.toLp 2 (v.fst - fderiv ℝ C.profile q.snd v.snd, v.snd)) = _
    rw [hvec, map_add, map_smul, smul_eq_mul]
  simp_rw [hchain]
  have hterm1_int : IntegrableOn
      (fun q : WithLp 2 (ℝ × Plane2) ↦ (v.fst - fderiv ℝ C.profile q.snd v.snd) *
        fderiv ℝ H q (WithLp.toLp 2 (1, (0 : Plane2))))
      (normalHalfSpace (E := Plane2) 0) volume := by
    have hcont : Continuous fun q : WithLp 2 (ℝ × Plane2) ↦
        (v.fst - fderiv ℝ C.profile q.snd v.snd) *
          fderiv ℝ H q (WithLp.toLp 2 (1, (0 : Plane2))) :=
      (continuous_const.sub
        (((hC_cd.continuous_fderiv one_ne_zero).comp
          (WithLp.sndL 2 ℝ ℝ Plane2).continuous).clm_apply continuous_const)).mul
        ((hH_cd.continuous_fderiv one_ne_zero).clm_apply continuous_const)
    have hcs : HasCompactSupport fun q : WithLp 2 (ℝ × Plane2) ↦
        (v.fst - fderiv ℝ C.profile q.snd v.snd) *
          fderiv ℝ H q (WithLp.toLp 2 (1, (0 : Plane2))) :=
      (hH_cs.fderiv_apply (𝕜 := ℝ) (WithLp.toLp 2 (1, (0 : Plane2)))).mul_left
    exact (hcont.integrable_of_hasCompactSupport hcs).integrableOn
  have hterm2_int : IntegrableOn
      (fun q : WithLp 2 (ℝ × Plane2) ↦ fderiv ℝ H q (WithLp.toLp 2 ((0 : ℝ), v.snd)))
      (normalHalfSpace (E := Plane2) 0) volume :=
    (((hH_cd.continuous_fderiv one_ne_zero).clm_apply continuous_const)
      |>.integrable_of_hasCompactSupport
      (hH_cs.fderiv_apply (𝕜 := ℝ) (WithLp.toLp 2 ((0 : ℝ), v.snd)))).integrableOn
  rw [integral_add hterm1_int hterm2_int]
  have hterm2_zero : (∫ q in normalHalfSpace (E := Plane2) 0,
      fderiv ℝ H q (WithLp.toLp 2 ((0 : ℝ), v.snd))) = 0 := by
    rw [setIntegral_normalHalfSpace_fderiv_apply hH_cd hH_cs 0 (WithLp.toLp 2 ((0 : ℝ), v.snd))]
    simp
  rw [hterm2_zero, add_zero]
  have hcoord : (∫ q in normalHalfSpace (E := Plane2) 0,
        (v.fst - fderiv ℝ C.profile q.snd v.snd) *
          fderiv ℝ H q (WithLp.toLp 2 (1, (0 : Plane2)))) =
      ∫ p : ℝ × Plane2, (v.fst - fderiv ℝ C.profile p.2 v.snd) *
          fderiv ℝ H (WithLp.toLp 2 p) (WithLp.toLp 2 (1, (0 : Plane2)))
        ∂((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
    have hHset : (normalHalfSpace (E := Plane2) 0 : Set (WithLp 2 (ℝ × Plane2))) =
        {q | 0 < (WithLp.ofLp q).1} := Set.ext fun q ↦ by simp
    rw [Measure.restrict_prod_eq_prod_univ, Set.prod_univ, hHset]
    simpa only [Measure.volume_eq_prod, Set.preimage_ofPred_eq, WithLp.ofLp_toLp,
      WithLp.toLp_snd, Set.Ioi] using
      ((WithLp.volume_preserving_toLp ℝ Plane2).setIntegral_preimage_emb
        (MeasurableEquiv.toLp 2 (ℝ × Plane2)).measurableEmbedding
        (fun q ↦ (v.fst - fderiv ℝ C.profile q.snd v.snd) *
          fderiv ℝ H q (WithLp.toLp 2 (1, (0 : Plane2))))
        {q | 0 < (WithLp.ofLp q).1}).symm
  have hprod_int : Integrable
      (fun p : ℝ × Plane2 ↦ (v.fst - fderiv ℝ C.profile p.2 v.snd) *
        fderiv ℝ H (WithLp.toLp 2 p) (WithLp.toLp 2 (1, (0 : Plane2))))
      ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
    have hle : (volume.restrict (Ioi (0 : ℝ))).prod (volume : Measure Plane2) ≤
        (volume : Measure ℝ).prod volume :=
      Measure.prod_mono Measure.restrict_le_self le_rfl
    have hcont : Continuous fun p : ℝ × Plane2 ↦
        (v.fst - fderiv ℝ C.profile p.2 v.snd) *
          fderiv ℝ H (WithLp.toLp 2 p) (WithLp.toLp 2 (1, (0 : Plane2))) :=
      (continuous_const.sub
        (((hC_cd.continuous_fderiv one_ne_zero).comp continuous_snd).clm_apply
          continuous_const)).mul
        (((hH_cd.continuous_fderiv one_ne_zero).comp
          (WithLp.homeomorphProd 2 ℝ Plane2).symm.continuous).clm_apply continuous_const)
    have hcs : HasCompactSupport fun p : ℝ × Plane2 ↦
        (v.fst - fderiv ℝ C.profile p.2 v.snd) *
          fderiv ℝ H (WithLp.toLp 2 p) (WithLp.toLp 2 (1, (0 : Plane2))) :=
      ((hH_cs.fderiv_apply (𝕜 := ℝ) (WithLp.toLp 2 (1, (0 : Plane2)))).comp_homeomorph
        (WithLp.homeomorphProd 2 ℝ Plane2).symm).mul_left
    exact (hcont.integrable_of_hasCompactSupport hcs).mono_measure hle
  rw [hcoord, integral_prod_symm _ hprod_int]
  refine integral_congr_ae (Eventually.of_forall fun y' ↦ ?_)
  dsimp only
  rw [integral_const_mul, integral_Ioi_fderiv_fst_eq_neg hH_cd hH_cs y']
  have hH0 : H (WithLp.toLp 2 (0, y')) = ξ (Φ y') * (η (Φ y') * ψ (Φ y')) := by
    have hF0 : F.symm (WithLp.toLp 2 (0, y')) = normalGraphEmbedding C.profile y' := by
      apply (WithLp.ext_iff 2).2
      apply Prod.ext
      · simp [F]
      · simp [F]
    simp [H, G, Φ, Ψmap, Homeomorph.trans_apply, hF0]
  rw [hH0]
  ring

/-! ### Measure comparison, far-field separation, and surface area formula -/

/-- Normalization ratio between 2D Euclidean Hausdorff measure and Mathlib's `μH[2]`. -/
def planeBallNormConst : ℝ≥0∞ :=
  volume (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) / 2 ^ 2

lemma planeBallNormConst_ne_zero : planeBallNormConst ≠ 0 :=
  EuclideanSpace.volume_ball_div_two_pow_ne_zero 2

lemma planeBallNormConst_ne_top : planeBallNormConst ≠ ⊤ :=
  EuclideanSpace.volume_ball_div_two_pow_ne_top 2

lemma planeBallNormConst_toReal_pos : 0 < planeBallNormConst.toReal :=
  ENNReal.toReal_pos planeBallNormConst_ne_zero planeBallNormConst_ne_top

private lemma hausdorffMeasure_two_eq_smul_euclidean :
    (μH[(2 : ℕ)] : Measure Euclid3) =
      planeBallNormConst⁻¹ • (μHE[(2 : ℕ)] : Measure Euclid3) := by
  have h := TauCeti.euclideanHausdorffMeasure_eq_smul_hausdorffMeasure (X := Euclid3) 2
  change (μHE[(2 : ℕ)] : Measure Euclid3) = planeBallNormConst • μH[(2 : ℕ)] at h
  rw [h, smul_smul, ENNReal.inv_mul_cancel planeBallNormConst_ne_zero planeBallNormConst_ne_top,
    one_smul]

private lemma measurePreserving_euclideanHausdorff_chartAffEquiv_symm (C : BoundaryGraphChart 3) :
    MeasurePreserving (chartAffEquiv C).symm (μHE[(2 : ℕ)] : Measure (WithLp 2 (ℝ × Plane2)))
      (μHE[(2 : ℕ)] : Measure Euclid3) := by
  refine ⟨(chartAffEquiv C).symm.continuous.measurable, ?_⟩
  rw [(chartAffEquiv C).symm.isometry.map_euclideanHausdorffMeasure,
    (chartAffEquiv C).symm.surjective.range_eq, Measure.restrict_univ]

/-- Domination of the restricted boundary surface measure on a chart patch by the pushforward
of 2D Lebesgue measure under the graph map. -/
lemma frontierSurfaceMeasure_restrict_le_map_graph
    {U₁ : Set Euclid3} (C : BoundaryGraphChart 3) {M : ℝ}
    (hφ_lip : LipschitzWith M.toNNReal C.profile)
    {A : Set Euclid3}
    (hA_sub : A ⊆ Set.range fun y' : EuclideanSpace ℝ (Fin 2) ↦
      (chartAffEquiv C).symm (normalGraphEmbedding C.profile y')) :
    (frontierSurfaceMeasure U₁).restrict A ≤
      (planeBallNormConst⁻¹ * ((M.toNNReal + 1 : ℝ≥0) : ℝ≥0∞) ^ 2) •
        Measure.map (fun y' : EuclideanSpace ℝ (Fin 2) ↦
          (chartAffEquiv C).symm (normalGraphEmbedding C.profile y')) volume := by
  let e := chartAffEquiv C
  let Φ : Plane2 → Euclid3 := fun y' ↦ e.symm (normalGraphEmbedding C.profile y')
  have hΦ_meas : Measurable Φ := e.symm.continuous.measurable.comp
    hφ_lip.normalGraphEmbedding.continuous.measurable
  have hrange_eq : Set.range Φ = {x : Euclid3 | (e x).fst = C.profile (e x).snd} := by
    ext x
    constructor
    · rintro ⟨y', rfl⟩
      simp [Φ, normalGraphEmbedding_fst, normalGraphEmbedding_snd]
    · intro hx
      refine ⟨(e x).snd, ?_⟩
      have heq : normalGraphEmbedding C.profile (e x).snd = e x := by
        apply (WithLp.ext_iff 2).2
        apply Prod.ext
        · simpa [normalGraphEmbedding_fst] using hx.symm
        · simp
      simp [Φ, heq]
  have hrange_meas : MeasurableSet (Set.range Φ) := by
    rw [hrange_eq]
    exact (isClosed_eq ((WithLp.fstL 2 ℝ ℝ Plane2).continuous.comp e.continuous)
      (hφ_lip.continuous.comp ((WithLp.sndL 2 ℝ ℝ Plane2).continuous.comp
        e.continuous))).measurableSet
  refine Measure.le_iff.2 fun T hT ↦ ?_
  rw [Measure.restrict_apply hT, _root_.smul_apply, smul_eq_mul, Measure.map_apply hΦ_meas hT]
  have hmp := measurePreserving_euclideanHausdorff_chartAffEquiv_symm C
  have hsurf := hφ_lip.surfaceMeasure_le_smul_map_volume_normalGraphEmbedding
  have hfin : Module.finrank ℝ Plane2 = 2 := by simp [Plane2]
  rw [hfin] at hsurf
  have hstep1 : μHE[(2 : ℕ)] (T ∩ A) ≤
      ((M.toNNReal + 1 : ℝ≥0) : ℝ≥0∞) ^ 2 * volume (Φ ⁻¹' T) := by
    have hpre_sub : e.symm ⁻¹' (T ∩ Set.range Φ) ⊆
        (e.symm ⁻¹' T) ∩ Set.range (normalGraphEmbedding C.profile) := by
      rintro q ⟨hqT, ⟨y', hy'⟩⟩
      exact ⟨hqT, ⟨y', by simpa [Φ] using congrArg e hy'⟩⟩
    calc μHE[(2 : ℕ)] (T ∩ A)
        ≤ μHE[(2 : ℕ)] (T ∩ Set.range Φ) := measure_mono (inter_subset_inter_right T hA_sub)
      _ = μHE[(2 : ℕ)] (e.symm ⁻¹' (T ∩ Set.range Φ)) := by
            rw [← hmp.map_eq,
              Measure.map_apply e.symm.continuous.measurable (hT.inter hrange_meas)]
      _ ≤ ((μHE[(2 : ℕ)]).restrict (Set.range (normalGraphEmbedding C.profile)))
            (e.symm ⁻¹' T) := by
            rw [Measure.restrict_apply (hT.preimage e.symm.continuous.measurable)]
            exact measure_mono hpre_sub
      _ ≤ (((M.toNNReal + 1 : ℝ≥0) : ℝ≥0∞) ^ 2 •
            Measure.map (normalGraphEmbedding C.profile) volume) (e.symm ⁻¹' T) := hsurf _
      _ = ((M.toNNReal + 1 : ℝ≥0) : ℝ≥0∞) ^ 2 * volume (Φ ⁻¹' T) := by
            rw [_root_.smul_apply, smul_eq_mul,
              Measure.map_apply hφ_lip.normalGraphEmbedding.continuous.measurable
                (hT.preimage e.symm.continuous.measurable)]
            rfl
  calc frontierSurfaceMeasure U₁ (T ∩ A)
      ≤ μH[(2 : ℕ)] (T ∩ A) := by
        rw [frontierSurfaceMeasure_def]
        exact Measure.restrict_le_self _
    _ = planeBallNormConst⁻¹ * μHE[(2 : ℕ)] (T ∩ A) := by
        rw [hausdorffMeasure_two_eq_smul_euclidean, _root_.smul_apply, smul_eq_mul]
    _ ≤ planeBallNormConst⁻¹ *
          (((M.toNNReal + 1 : ℝ≥0) : ℝ≥0∞) ^ 2 * volume (Φ ⁻¹' T)) := by
        gcongr
    _ = (planeBallNormConst⁻¹ * ((M.toNNReal + 1 : ℝ≥0) : ℝ≥0∞) ^ 2) *
          volume (Φ ⁻¹' T) := by
        ring

/-- Identification of a tangential boundary cylinder patch with the graph image of a 2D ball. -/
lemma singleChart_patch_eq_image
    {U₁ : Set Euclid3} {r₀ M ρ : ℝ} (hr₀ : 0 < r₀) (hM : 0 < M)
    (C : BoundaryGraphChart 3) (h0 : C.profile 0 = 0)
    (hclip : ∀ a b : EuclideanSpace ℝ (Fin 2), |C.profile a - C.profile b| ≤ M * ‖a - b‖)
    (hC_match : C.MatchesCylinder r₀ M U₁)
    (hρ_lt : (M + 1) * ρ ≤ r₀ / 2) :
    let e := chartAffEquiv C
    let Φ : EuclideanSpace ℝ (Fin 2) → Euclid3 :=
      fun y' ↦ e.symm (normalGraphEmbedding C.profile y')
    frontier U₁ ∩ (ball C.center r₀ ∩ {x | ‖(e x).snd‖ < ρ}) = Φ '' ball 0 ρ := by
  intro e Φ
  have hρ_lt_r₀ : ρ < r₀ := by nlinarith
  ext x
  constructor
  · rintro ⟨hxfr, hxb, hxsnd⟩
    have hball_eq := C.inter_ball_frontier_eq hC_match hr₀ hM.le
    have hmem : x ∈ ball C.center r₀ ∩ frontier U₁ := ⟨hxb, hxfr⟩
    rw [hball_eq, mem_ofPred_eq] at hmem
    refine ⟨(e x).snd, by simpa [mem_ball_zero_iff] using hxsnd, ?_⟩
    have heq : normalGraphEmbedding C.profile (e x).snd = e x := by
      apply (WithLp.ext_iff 2).2
      apply Prod.ext
      · simpa [normalGraphEmbedding_fst, e, chartAffEquiv_apply] using hmem.2.symm
      · simp
    simp [Φ, heq]
  · rintro ⟨y', hy', rfl⟩
    rw [mem_ball_zero_iff] at hy'
    have hfr : Φ y' ∈ frontier U₁ := by
      have hfg : Φ y' = C.fromCoord (@euclideanSplitJoin 3 y' (C.profile y')) := by
        simp [Φ, e, normalGraphEmbedding_fst, normalGraphEmbedding_snd]
      rw [hfg]
      exact C.graphPoint_mem_frontier (by omega) hr₀ hM.le h0 hclip hC_match
        (hy'.trans hρ_lt_r₀)
    have hdist : dist (Φ y') C.center < r₀ := by
      have hd : dist (Φ y') C.center = ‖normalGraphEmbedding C.profile y'‖ :=
        calc dist (Φ y') C.center
            = dist (e (Φ y')) (e C.center) := (e.isometry.dist_eq _ _).symm
          _ = dist (normalGraphEmbedding C.profile y') 0 := by
              rw [show e (Φ y') = normalGraphEmbedding C.profile y' from e.apply_symm_apply _,
                chartAffEquiv_center]
          _ = ‖normalGraphEmbedding C.profile y'‖ := dist_zero_right _
      rw [hd]
      have hprof : |C.profile y'| ≤ M * ‖y'‖ := by simpa [h0] using hclip y' 0
      have hnorm : ‖normalGraphEmbedding C.profile y'‖ ≤ |C.profile y'| + ‖y'‖ := by
        have hsq : ‖normalGraphEmbedding C.profile y'‖ ^ 2 =
            |C.profile y'| ^ 2 + ‖y'‖ ^ 2 := by
          rw [WithLp.prod_norm_sq_eq_of_L2]
          simp [normalGraphEmbedding_fst, normalGraphEmbedding_snd]
        nlinarith [norm_nonneg (normalGraphEmbedding C.profile y'), abs_nonneg (C.profile y'),
          norm_nonneg y']
      nlinarith
    exact ⟨hfr, mem_ball.mpr hdist, by simpa [Φ, normalGraphEmbedding_snd] using hy'⟩

/-- Far-field distance separation between the inner support patch $S_1$ and the complement of the
doubled chart patch $\Gamma_{\mathrm{in}}$. -/
lemma singleChart_far_dist_lower
    {U₁ : Set Euclid3} {r₀ M : ℝ} (hr₀ : 0 < r₀) (hM : 0 < M)
    (C : BoundaryGraphChart 3) (h0 : C.profile 0 = 0)
    (hclip : ∀ a b : EuclideanSpace ℝ (Fin 2), |C.profile a - C.profile b| ≤ M * ‖a - b‖)
    (hC_match : C.MatchesCylinder r₀ M U₁) :
    let e := chartAffEquiv C
    let rStar : ℝ := r₀ / (4 * (M + 1))
    let S₁ : Set Euclid3 :=
      frontier U₁ ∩ (ball C.center r₀ ∩ {x | ‖(e x).snd‖ < rStar})
    let Γin : Set Euclid3 :=
      frontier U₁ ∩ (ball C.center r₀ ∩ {x | ‖(e x).snd‖ < 2 * rStar})
    let K : ℝ := (‖C.center‖ + r₀ / 4 + 1) / rStar + 1
    ∀ x ∈ S₁, ∀ y ∈ frontier U₁ \ Γin,
      rStar ≤ ‖x - y‖ ∧ 1 + ‖y‖ ≤ K * ‖x - y‖ := by
  intro e rStar S₁ Γin K x hx y hy
  have hrStar_pos : 0 < rStar := div_pos hr₀ (by positivity)
  have hrStar_mul : (M + 1) * rStar = r₀ / 4 := by
    dsimp only [rStar]; field_simp [show (M + 1 : ℝ) ≠ 0 by positivity]
  have hx_img :
      x ∈ (fun y' : Plane2 ↦ e.symm (normalGraphEmbedding C.profile y')) '' ball 0 rStar := by
    rw [← singleChart_patch_eq_image (ρ := rStar) hr₀ hM C h0 hclip hC_match (by linarith)]
    exact hx
  rcases hx_img with ⟨y', hy', rfl⟩
  rw [mem_ball_zero_iff] at hy'
  have hx_dist : dist (e.symm (normalGraphEmbedding C.profile y')) C.center < r₀ / 4 := by
    have hd : dist (e.symm (normalGraphEmbedding C.profile y')) C.center =
        ‖normalGraphEmbedding C.profile y'‖ :=
      calc dist (e.symm (normalGraphEmbedding C.profile y')) C.center
          = dist (e (e.symm (normalGraphEmbedding C.profile y'))) (e C.center) :=
              (e.isometry.dist_eq _ _).symm
        _ = dist (normalGraphEmbedding C.profile y') 0 := by
              rw [e.apply_symm_apply, chartAffEquiv_center]
        _ = ‖normalGraphEmbedding C.profile y'‖ := dist_zero_right _
    rw [hd]
    have hprof : |C.profile y'| ≤ M * ‖y'‖ := by simpa [h0] using hclip y' 0
    have hnorm : ‖normalGraphEmbedding C.profile y'‖ ≤ |C.profile y'| + ‖y'‖ := by
      have hsq : ‖normalGraphEmbedding C.profile y'‖ ^ 2 =
          |C.profile y'| ^ 2 + ‖y'‖ ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2]
        simp [normalGraphEmbedding_fst, normalGraphEmbedding_snd]
      nlinarith [norm_nonneg (normalGraphEmbedding C.profile y'), abs_nonneg (C.profile y'),
        norm_nonneg y']
    nlinarith
  have hxy_ge : rStar ≤ ‖e.symm (normalGraphEmbedding C.profile y') - y‖ := by
    by_cases hyb : y ∈ ball C.center r₀
    · have hysnd : 2 * rStar ≤ ‖(e y).snd‖ := by
        by_contra! hlt
        exact hy.2 ⟨hy.1, hyb, hlt⟩
      have h1 : ‖(e y).snd - y'‖ ≤ ‖e y - normalGraphEmbedding C.profile y'‖ := by
        have hsub : (e y - normalGraphEmbedding C.profile y').snd = (e y).snd - y' := by
          simp [normalGraphEmbedding_snd]
        rw [← hsub]
        exact WithLp.norm_snd_le (x := e y - normalGraphEmbedding C.profile y')
      have h2 : ‖e y - normalGraphEmbedding C.profile y'‖ =
          ‖e.symm (normalGraphEmbedding C.profile y') - y‖ := by
        rw [← dist_eq_norm, ← dist_eq_norm, dist_comm, ← e.isometry.dist_eq]
        simp
      have h3 : ‖(e y).snd‖ - ‖y'‖ ≤ ‖(e y).snd - y'‖ := norm_sub_norm_le _ _
      linarith
    · rw [mem_ball, not_lt] at hyb
      have htri : dist y C.center ≤
          dist (e.symm (normalGraphEmbedding C.profile y')) y +
            dist (e.symm (normalGraphEmbedding C.profile y')) C.center := by
        rw [dist_comm (e.symm (normalGraphEmbedding C.profile y')) y]
        exact dist_triangle y (e.symm (normalGraphEmbedding C.profile y')) C.center
      have hrStar_le : rStar ≤ 3 / 4 * r₀ := by nlinarith
      rw [← dist_eq_norm]
      linarith
  refine ⟨hxy_ge, ?_⟩
  have hx_norm :
      ‖e.symm (normalGraphEmbedding C.profile y')‖ ≤ ‖C.center‖ + r₀ / 4 := by
    have htri : ‖e.symm (normalGraphEmbedding C.profile y')‖ - ‖C.center‖ ≤
        ‖e.symm (normalGraphEmbedding C.profile y') - C.center‖ := norm_sub_norm_le _ _
    rw [← dist_eq_norm] at htri
    linarith
  have hy_norm : ‖y‖ ≤ ‖e.symm (normalGraphEmbedding C.profile y')‖ +
      ‖e.symm (normalGraphEmbedding C.profile y') - y‖ := by
    have htri : ‖y‖ - ‖e.symm (normalGraphEmbedding C.profile y')‖ ≤
        ‖y - e.symm (normalGraphEmbedding C.profile y')‖ := norm_sub_norm_le _ _
    rw [norm_sub_rev] at htri
    linarith
  have hB_nn : 0 ≤ ‖C.center‖ + r₀ / 4 + 1 := by positivity
  have hB_le : ‖C.center‖ + r₀ / 4 + 1 ≤
      ((‖C.center‖ + r₀ / 4 + 1) / rStar) *
        ‖e.symm (normalGraphEmbedding C.profile y') - y‖ := by
    calc ‖C.center‖ + r₀ / 4 + 1
        = ((‖C.center‖ + r₀ / 4 + 1) / rStar) * rStar := by field_simp [hrStar_pos.ne']
      _ ≤ ((‖C.center‖ + r₀ / 4 + 1) / rStar) *
            ‖e.symm (normalGraphEmbedding C.profile y') - y‖ :=
          mul_le_mul_of_nonneg_left hxy_ge (by positivity)
  dsimp only [K]
  linarith

/-- Surface area-formula reduction of the single-chart boundary pairing to a 2D ball integral. -/
lemma singleChart_surface_integral_eq_plane
    {U₁ : Set Euclid3} {r₀ M : ℝ} (hr₀ : 0 < r₀) (hM : 0 < M)
    (C : BoundaryGraphChart 3) (h0 : C.profile 0 = 0) (hC_cd : ContDiff ℝ 1 C.profile)
    (hclip : ∀ a b : EuclideanSpace ℝ (Fin 2), |C.profile a - C.profile b| ≤ M * ‖a - b‖)
    (hC_match : C.MatchesCylinder r₀ M U₁)
    (j : Fin 3) {h_m : EuclideanSpace ℝ (Fin 2) → ℝ} (ψ : Euclid3 → ℝ) :
    let e := chartAffEquiv C
    let v : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)) :=
      e.linearIsometryEquiv (EuclideanSpace.single j (1 : ℝ))
    let Φ : EuclideanSpace ℝ (Fin 2) → Euclid3 :=
      fun y' ↦ e.symm (normalGraphEmbedding C.profile y')
    let rStar : ℝ := r₀ / (4 * (M + 1))
    let S₁ : Set Euclid3 :=
      frontier U₁ ∩ (ball C.center r₀ ∩ {x | ‖(e x).snd‖ < rStar})
    let a : EuclideanSpace ℝ (Fin 2) → ℝ := fun y' ↦
      (fderiv ℝ C.profile y' v.snd - v.fst) / Real.sqrt (1 + ‖fderiv ℝ C.profile y'‖ ^ 2)
    let g : Euclid3 → ℝ :=
      S₁.indicator fun x ↦ planeBallNormConst.toReal * a (e x).snd * h_m (e x).snd
    (∫ x, g x * ψ x ∂(frontierSurfaceMeasure U₁)) =
      ∫ y' in ball (0 : EuclideanSpace ℝ (Fin 2)) rStar,
        (fderiv ℝ C.profile y' v.snd - v.fst) * h_m y' * ψ (Φ y') := by
  intro e v Φ rStar S₁ a g
  have hS₁_sub_fr : S₁ ⊆ frontier U₁ := inter_subset_left
  have hS₁_eq : S₁ = Φ '' ball (0 : Plane2) rStar :=
    singleChart_patch_eq_image hr₀ hM C h0 hclip hC_match (by
      dsimp only [rStar]; field_simp [show (M + 1 : ℝ) ≠ 0 by positivity]; linarith)
  have hzero : ∀ x ∉ S₁, g x * ψ x = 0 := fun x hx ↦ by simp [g, indicator_of_notMem hx]
  have h1 : (∫ x, g x * ψ x ∂(frontierSurfaceMeasure U₁)) =
      ∫ x in S₁, g x * ψ x ∂(frontierSurfaceMeasure U₁) :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero hzero).symm
  rw [h1, frontierSurfaceMeasure_def, Measure.restrict_restrict_of_subset hS₁_sub_fr,
    hausdorffMeasure_two_eq_smul_euclidean, Measure.restrict_smul, integral_smul_measure,
    smul_eq_mul, ← integral_const_mul]
  have hS₁_img :
      S₁ = e.symm '' (normalGraphEmbedding C.profile '' ball (0 : Plane2) rStar) := by
    rw [hS₁_eq, ← Set.image_comp]; rfl
  rw [hS₁_img]
  have hmp := measurePreserving_euclideanHausdorff_chartAffEquiv_symm C
  rw [hmp.setIntegral_image_emb e.symm.toHomeomorph.measurableEmbedding]
  have hfin : Module.finrank ℝ Plane2 = 2 := by simp [Plane2]
  have harea :=
    TauCeti.integral_normalGraphEmbedding_image_eq_integral_sqrt_one_add_norm_fderiv_sq_smul
      (E := Plane2) (φ := C.profile) (s := ball (0 : Plane2) rStar) isOpen_ball.measurableSet
      (fun y' _ ↦ hC_cd.differentiable one_ne_zero y')
      (fun q ↦ planeBallNormConst⁻¹.toReal * (g (e.symm q) * ψ (e.symm q)))
  rw [hfin] at harea
  rw [harea]
  refine setIntegral_congr_fun isOpen_ball.measurableSet fun y' hy' ↦ ?_
  have hΦ_mem : Φ y' ∈ S₁ := by rw [hS₁_eq]; exact mem_image_of_mem Φ hy'
  have hinv_cancel : planeBallNormConst⁻¹.toReal * planeBallNormConst.toReal = 1 := by
    rw [ENNReal.toReal_inv, inv_mul_cancel₀ planeBallNormConst_toReal_pos.ne']
  have hsqrt_pos : 0 < Real.sqrt (1 + ‖fderiv ℝ C.profile y'‖ ^ 2) :=
    Real.sqrt_pos.mpr (by positivity)
  dsimp only [smul_eq_mul]
  change Real.sqrt (1 + ‖fderiv ℝ C.profile y'‖ ^ 2) *
      (planeBallNormConst⁻¹.toReal * (g (Φ y') * ψ (Φ y'))) = _
  simp only [g, indicator_of_mem hΦ_mem, Φ, AffineIsometryEquiv.apply_symm_apply,
    normalGraphEmbedding_snd, a]
  calc Real.sqrt (1 + ‖fderiv ℝ C.profile y'‖ ^ 2) *
        (planeBallNormConst⁻¹.toReal *
          (planeBallNormConst.toReal *
            ((fderiv ℝ C.profile y' v.snd - v.fst) /
              Real.sqrt (1 + ‖fderiv ℝ C.profile y'‖ ^ 2)) *
            h_m y' * ψ (e.symm (normalGraphEmbedding C.profile y'))))
      = (planeBallNormConst⁻¹.toReal * planeBallNormConst.toReal) *
          (Real.sqrt (1 + ‖fderiv ℝ C.profile y'‖ ^ 2) *
            ((fderiv ℝ C.profile y' v.snd - v.fst) /
              Real.sqrt (1 + ‖fderiv ℝ C.profile y'‖ ^ 2))) *
          h_m y' * ψ (e.symm (normalGraphEmbedding C.profile y')) := by ring
    _ = (fderiv ℝ C.profile y' v.snd - v.fst) * h_m y' *
          ψ (e.symm (normalGraphEmbedding C.profile y')) := by
        rw [hinv_cancel, one_mul, mul_div_cancel₀ _ hsqrt_pos.ne']

end MeasureTheory

end
