module

public import PaperLib.Geometry.Convex.Schmuckenschlager.InnerBall
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Positive
public import TauCeti.MeasureTheory.Constructions.HaarToSphere

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Geometry.Euclidean.Volume.Measure
import Mathlib.MeasureTheory.Integral.Layercake
import TauCeti.Analysis.Convex.Alexandrov
import TauCeti.Analysis.Convex.Differentiability
import TauCeti.Analysis.Convex.SubgradientImage
import TauCeti.MeasureTheory.Measure.Haar.Lipschitz
import TauCeti.MeasureTheory.Measure.Lebesgue.OrthogonalSlices

/-!
# Radial Function, Convex-Graph Charts, and $S^{n-1}$ Inner-Ball Tail Bound

This module develops the radial function API for convex bodies containing a ball around the origin,
constructs local Lipschitz convex-graph charts (`Convex.chartFn`) over hyperplanes
$(\mathbb{R} u_0)^\perp$ with global Lipschitz convex extensions, transfers spherical measure along
the radial projection via `TauCeti.orthogonalLineEquiv`, proves Schütt–Werner's spherical
inner-ball radius tail bound `Convex.toSphere_real_innerBallRadius_lt_le` together with
integrability of $r_{\mathrm{in}}^{-(n-1)/(n+1)}$ on $S^{n-1}$, and derives almost-everywhere
second-order Alexandrov chart expansions and asymptotic section membership on $S^{n-1}$.

## Main declarations

- **Radial function API**: `Convex.radialRadius_bounds`, `Convex.radialRadius_smul_mem`,
  `Convex.smul_mem_interior_of_lt_radialRadius`, `Convex.radialRadius_smul_notMem_interior`,
  `Convex.continuousOn_radialRadius`.
- **Convex-graph charts**: `Convex.chartFn`, `Convex.chartFn_def`, `Convex.chartFn_le_of_mem`,
  `Convex.chartFn_bounds_and_mem`, `Convex.chartFn_convexOn`, `Convex.chartFn_eq_neg_inner`,
  `Convex.exists_chartExt`, `Convex.chart_cone_transfer`.
- **Spherical inner-ball tail bound & second-order chart expansions**:
  `Convex.toSphere_real_innerBallRadius_lt_le`, `Convex.integrable_innerBallRadius_rpow`,
  `Convex.ae_chart_expansion_on_sphere`, `Convex.good_dir_c_pos`,
  `Convex.mem_chartSection_eventually_iff`.
-/

@[expose] public section

open MeasureTheory Metric Module Set Filter
open scoped ENNReal NNReal Pointwise RealInnerProductSpace Topology

namespace Convex

/-! ### Radial function, convex-graph charts, and `S^{n-1}` inner-ball tail bound -/

section ChartAndSphereTail

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
private lemma bddAbove_radialSet {K : Set E} {R₀ : ℝ} (hK_bdd : K ⊆ closedBall (0 : E) R₀)
    {u : E} (hu : u ∈ sphere (0 : E) 1) : BddAbove {r : ℝ | 0 ≤ r ∧ r • u ∈ K} :=
  ⟨R₀, fun r ⟨hr0, hru⟩ ↦ by
    have := mem_closedBall_zero_iff.mp (hK_bdd hru)
    rwa [norm_smul, mem_sphere_zero_iff_norm.mp hu, mul_one, Real.norm_of_nonneg hr0] at this⟩

omit [FiniteDimensional ℝ E] in
/-- For a set `K` with `ball 0 r₀ ⊆ K ⊆ closedBall 0 R₀` (`0 < r₀`), `radialRadius K u` lies in
`[r₀, R₀]` for every unit vector `u`. -/
theorem radialRadius_bounds {K : Set E} {r₀ R₀ : ℝ} (hr₀ : 0 < r₀)
    (hball : ball (0 : E) r₀ ⊆ K) (hK_bdd : K ⊆ closedBall (0 : E) R₀)
    {u : E} (hu : u ∈ sphere (0 : E) 1) :
    r₀ ≤ radialRadius K u ∧ radialRadius K u ≤ R₀ := by
  rw [radialRadius_def]
  have hu_norm : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu
  have hS_ne : {r : ℝ | 0 ≤ r ∧ r • u ∈ K}.Nonempty :=
    ⟨0, le_rfl, by simpa using hball (mem_ball_self hr₀)⟩
  have hS_bdd := bddAbove_radialSet hK_bdd hu
  refine ⟨le_of_forall_lt_imp_le_of_dense fun r hr ↦ ?_, csSup_le hS_ne fun r ⟨hr0, hru⟩ ↦ by
    have := mem_closedBall_zero_iff.mp (hK_bdd hru)
    rwa [norm_smul, hu_norm, mul_one, Real.norm_of_nonneg hr0] at this⟩
  rcases lt_or_ge r 0 with hr_neg | hr0'
  · exact hr_neg.le.trans (le_csSup hS_bdd ⟨le_rfl, by simpa using hball (mem_ball_self hr₀)⟩)
  · refine le_csSup hS_bdd ⟨hr0', hball ?_⟩
    rw [mem_ball_zero_iff, norm_smul, hu_norm, mul_one, Real.norm_of_nonneg hr0']; exact hr

omit [FiniteDimensional ℝ E] in
/-- For a closed bounded set `K` containing `ball 0 r₀` (`0 < r₀`), the radial boundary point
`radialRadius K u • u` belongs to `K`. -/
theorem radialRadius_smul_mem {K : Set E} (hK_closed : IsClosed K) {r₀ R₀ : ℝ}
    (hr₀ : 0 < r₀) (hball : ball (0 : E) r₀ ⊆ K) (hK_bdd : K ⊆ closedBall (0 : E) R₀)
    {u : E} (hu : u ∈ sphere (0 : E) 1) : radialRadius K u • u ∈ K := by
  rw [radialRadius_def]
  exact ((isClosed_Ici.inter (hK_closed.preimage (continuous_id.smul continuous_const))).csSup_mem
    ⟨0, le_rfl, by simpa using hball (mem_ball_self hr₀)⟩ (bddAbove_radialSet hK_bdd hu)).2

omit [FiniteDimensional ℝ E] in
/-- Any point `r • u` with `0 ≤ r < radialRadius K u` lies in `interior K`. -/
theorem smul_mem_interior_of_lt_radialRadius {K : Set E} (hK_conv : Convex ℝ K)
    {r₀ R₀ : ℝ} (hr₀ : 0 < r₀) (hball : ball (0 : E) r₀ ⊆ K)
    (hK_bdd : K ⊆ closedBall (0 : E) R₀) (hK_closed : IsClosed K)
    {u : E} (hu : u ∈ sphere (0 : E) 1) {r : ℝ} (hr0 : 0 ≤ r) (hr : r < radialRadius K u) :
    r • u ∈ interior K := by
  have hρ_pos : 0 < radialRadius K u :=
    lt_of_lt_of_le hr₀ (radialRadius_bounds hr₀ hball hK_bdd hu).1
  have hmem := hK_conv.combo_interior_closure_mem_interior
    (interior_maximal hball isOpen_ball (mem_ball_self hr₀))
    (subset_closure (radialRadius_smul_mem hK_closed hr₀ hball hK_bdd hu))
    (sub_pos.mpr ((div_lt_one hρ_pos).mpr hr)) (div_nonneg hr0 hρ_pos.le)
    (sub_add_cancel 1 (r / radialRadius K u))
  convert hmem using 1; rw [smul_zero, zero_add, smul_smul, div_mul_cancel₀ _ hρ_pos.ne']

omit [FiniteDimensional ℝ E] in
/-- The radial boundary point `radialRadius K u • u` does not lie in `interior K`. -/
theorem radialRadius_smul_notMem_interior {K : Set E} {r₀ R₀ : ℝ} (hr₀ : 0 < r₀)
    (hball : ball (0 : E) r₀ ⊆ K) (hK_bdd : K ⊆ closedBall (0 : E) R₀)
    {u : E} (hu : u ∈ sphere (0 : E) 1) : radialRadius K u • u ∉ interior K := by
  intro hint; have hu_norm : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu
  obtain ⟨ε, hε, hε_ball⟩ := Metric.isOpen_iff.mp isOpen_interior _ hint
  have hmem : (radialRadius K u + ε / 2) • u ∈ K := interior_subset <| hε_ball <| by
    rw [mem_ball, dist_eq_norm, show (radialRadius K u + ε / 2) • u - radialRadius K u • u =
        (ε / 2) • u by module, norm_smul, hu_norm, mul_one, Real.norm_of_nonneg (by positivity)]
    linarith
  have hρ_le := (radialRadius_bounds hr₀ hball hK_bdd hu).1
  rw [radialRadius_def] at hρ_le hmem
  have hle := le_csSup (bddAbove_radialSet hK_bdd hu) ⟨by linarith, hmem⟩
  linarith

omit [FiniteDimensional ℝ E] in
/-- The radial function `radialRadius K` is continuous (in fact Lipschitz) on `sphere (0 : E) 1`. -/
theorem continuousOn_radialRadius {K : Set E} (hK_conv : Convex ℝ K)
    (hK_closed : IsClosed K) {r₀ R₀ : ℝ} (hr₀ : 0 < r₀)
    (hball : ball (0 : E) r₀ ⊆ K) (hK_bdd : K ⊆ closedBall (0 : E) R₀) :
    ContinuousOn (radialRadius K) (sphere (0 : E) 1) := by
  let r' : ℝ := r₀ / 2; let L : ℝ := R₀ ^ 2 / r'
  have h_lip (u v : E) (hu : u ∈ sphere (0 : E) 1) (hv : v ∈ sphere (0 : E) 1) :
      radialRadius K u - radialRadius K v ≤ L * ‖u - v‖ := by
    by_cases huv : u = v; · simp [huv]
    have hR₀ : 0 < R₀ := hr₀.trans_le ((radialRadius_bounds hr₀ hball hK_bdd hu).1.trans
      (radialRadius_bounds hr₀ hball hK_bdd hu).2)
    have huv_pos : 0 < ‖u - v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr huv)
    set ρu := radialRadius K u
    have hρu_le : ρu ≤ R₀ := (radialRadius_bounds hr₀ hball hK_bdd hu).2
    have hρu_pos : 0 ≤ ρu := by linarith [(radialRadius_bounds hr₀ hball hK_bdd hu).1]
    let θ : ℝ := r' / (r' + R₀ * ‖u - v‖)
    have hden : 0 < r' + R₀ * ‖u - v‖ := by positivity
    let w : E := (ρu * r' / (R₀ * ‖u - v‖)) • (v - u)
    have hw_mem : w ∈ ball (0 : E) r₀ := by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity), norm_sub_rev v u]
      calc (ρu * r' / (R₀ * ‖u - v‖)) * ‖u - v‖ = (ρu / R₀) * r' := by
            field_simp [hR₀.ne', huv_pos.ne']
        _ ≤ 1 * r' := mul_le_mul_of_nonneg_right ((div_le_one hR₀).mpr hρu_le) (by positivity)
        _ < r₀ := by dsimp [r']; linarith
    have hcomb : (θ * ρu) • v = θ • (ρu • u) + (1 - θ) • w := by
      have h1θ : 1 - θ = (R₀ * ‖u - v‖) / (r' + R₀ * ‖u - v‖) := by
        dsimp [θ]; field_simp [hden.ne']; ring
      have hcoeff : ((R₀ * ‖u - v‖) / (r' + R₀ * ‖u - v‖)) * (ρu * r' / (R₀ * ‖u - v‖)) =
          θ * ρu := by dsimp [θ]; field_simp [hden.ne', hR₀.ne', huv_pos.ne']
      rw [h1θ, smul_smul]; dsimp [w]; rw [smul_smul, hcoeff, smul_sub]; module
    have hmem_v : (θ * ρu) • v ∈ K := hcomb ▸
      hK_conv (radialRadius_smul_mem hK_closed hr₀ hball hK_bdd hu) (hball hw_mem)
        (by positivity) (by rw [sub_nonneg, div_le_one hden]; linarith [mul_pos hR₀ huv_pos])
        (add_sub_cancel θ 1)
    have hle_ρv : θ * ρu ≤ radialRadius K v := by
      rw [radialRadius_def]; exact le_csSup (bddAbove_radialSet hK_bdd hv) ⟨by positivity, hmem_v⟩
    calc ρu - radialRadius K v ≤ (1 - θ) * ρu := by linarith
      _ = ((R₀ * ‖u - v‖) / (r' + R₀ * ‖u - v‖)) * ρu := by
          dsimp [θ]; field_simp [hden.ne']; ring
      _ ≤ ((R₀ * ‖u - v‖) / r') * R₀ := by gcongr; linarith [mul_pos hR₀ huv_pos]
      _ = L * ‖u - v‖ := by dsimp [L]; ring
  rw [Metric.continuousOn_iff]; intro u hu ε hε
  refine ⟨ε / (L + 1), div_pos hε (by positivity), fun v hv huv ↦ ?_⟩
  rw [Real.dist_eq, abs_lt]; rw [dist_comm, dist_eq_norm] at huv
  have h1 := h_lip u v hu hv; have h2 := h_lip v u hv hu; rw [norm_sub_rev] at h2
  have h3 : L * ‖u - v‖ < ε := calc
    L * ‖u - v‖ ≤ (L + 1) * ‖u - v‖ := by nlinarith [norm_nonneg (u - v)]
    _ < (L + 1) * (ε / (L + 1)) := mul_lt_mul_of_pos_left huv (by positivity)
    _ = ε := mul_div_cancel₀ _ (by positivity)
  exact ⟨by linarith, by linarith⟩

omit [FiniteDimensional ℝ E] in
private lemma continuous_radial_bdry {K : Set E} (hK_conv : Convex ℝ K) (hK_closed : IsClosed K)
    {r₀ R₀ : ℝ} (hr₀ : 0 < r₀) (hball : ball (0 : E) r₀ ⊆ K) (hK_bdd : K ⊆ closedBall (0 : E) R₀) :
    Continuous (fun u : sphere (0 : E) 1 ↦ radialRadius K u • (u : E)) :=
  (continuousOn_iff_continuous_domRestrict.mp
    (continuousOn_radialRadius hK_conv hK_closed hr₀ hball hK_bdd)).smul continuous_subtype_val

/-- Upper-graph chart function $f(x) = \inf \{s \in \mathbb{R} \mid x - s u_0 \in K\}$ on the
hyperplane $(\mathbb{R} u_0)^\perp$. -/
noncomputable def chartFn (K : Set E) (u₀ : E) (x : (ℝ ∙ u₀)ᗮ) : ℝ :=
  sInf {s : ℝ | (x : E) - s • u₀ ∈ K}

omit [FiniteDimensional ℝ E] in
theorem chartFn_def (K : Set E) (u₀ : E) (x : (ℝ ∙ u₀)ᗮ) :
    chartFn K u₀ x = sInf {s : ℝ | (x : E) - s • u₀ ∈ K} := rfl

omit [FiniteDimensional ℝ E] in
private lemma norm_coe_sub_smul_sq {u₀ : E} (hu₀ : ‖u₀‖ = 1) (x : (ℝ ∙ u₀)ᗮ) (s : ℝ) :
    ‖(x : E) - s • u₀‖ ^ 2 = ‖x‖ ^ 2 + s ^ 2 := by
  simpa [neg_smul, sub_eq_add_neg, neg_sq] using TauCeti.norm_add_smul_sq u₀ hu₀ x (-s)

omit [FiniteDimensional ℝ E] in
private lemma bddBelow_chartSet {K : Set E} {R₀ : ℝ} (hK_bdd : K ⊆ closedBall (0 : E) R₀)
    {u₀ : E} (hu₀ : ‖u₀‖ = 1) (x : (ℝ ∙ u₀)ᗮ) :
    ∀ s ∈ {s : ℝ | (x : E) - s • u₀ ∈ K}, -R₀ ≤ s := fun s hs ↦ by
  have hle : ‖(x : E) - s • u₀‖ ≤ R₀ := mem_closedBall_zero_iff.mp (hK_bdd hs)
  have hsq : s ^ 2 ≤ R₀ ^ 2 := by
    have := norm_coe_sub_smul_sq hu₀ x s
    nlinarith [sq_nonneg ‖x‖, pow_le_pow_left₀ (norm_nonneg _) hle 2]
  exact (abs_le.mp (le_of_sq_le_sq (by simpa [sq_abs] using hsq) ((norm_nonneg _).trans hle))).1

omit [FiniteDimensional ℝ E] in
/-- If `(x : E) - s • u₀ ∈ K`, then `chartFn K u₀ x ≤ s`. -/
theorem chartFn_le_of_mem {K : Set E} {R₀ : ℝ} (hK_bdd : K ⊆ closedBall (0 : E) R₀)
    {u₀ : E} (hu₀ : ‖u₀‖ = 1) {x : (ℝ ∙ u₀)ᗮ} {s : ℝ} (hs : (x : E) - s • u₀ ∈ K) :
    chartFn K u₀ x ≤ s :=
  csInf_le ⟨-R₀, bddBelow_chartSet hK_bdd hu₀ x⟩ hs

omit [FiniteDimensional ℝ E] in
private lemma proj_coe_add_smul {u₀ : E} (x : (ℝ ∙ u₀)ᗮ) (s : ℝ) :
    (ℝ ∙ u₀)ᗮ.orthogonalProjectionOnto ((x : E) + s • u₀) = x := by
  rw [map_add, map_smul, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self,
    Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr
      (Submodule.le_orthogonal_orthogonal _ (Submodule.subset_span (mem_singleton u₀))),
    smul_zero, add_zero]

omit [FiniteDimensional ℝ E] in
private lemma inner_coe_add_smul {u₀ : E} (hu₀ : ‖u₀‖ = 1) (x : (ℝ ∙ u₀)ᗮ) (s : ℝ) :
    ⟪u₀, (x : E) + s • u₀⟫ = s := by
  rw [inner_add_right, Submodule.mem_orthogonal_singleton_iff_inner_right.mp x.2, zero_add,
    inner_smul_right, real_inner_self_eq_norm_sq, hu₀, one_pow, mul_one]

omit [FiniteDimensional ℝ E] in
private lemma decomp_orthogonal_span_singleton {u₀ : E} (hu₀ : ‖u₀‖ = 1) (z : E) :
    z = (((ℝ ∙ u₀)ᗮ.orthogonalProjectionOnto z : (ℝ ∙ u₀)ᗮ) : E) + ⟪u₀, z⟫ • u₀ := by
  have hmem : z - ((ℝ ∙ u₀)ᗮ.orthogonalProjectionOnto z : E) ∈ (ℝ ∙ u₀)ᗮᗮ := by
    simpa only [Submodule.coe_orthogonalProjectionOnto_apply] using
      Submodule.sub_starProjection_mem_orthogonal z
  rw [Submodule.orthogonal_orthogonal, Submodule.mem_span_singleton] at hmem
  obtain ⟨c, hc⟩ := hmem
  have hc_eq : c = ⟪u₀, z⟫ := by
    have hi := congrArg (fun w ↦ ⟪u₀, w⟫) hc
    have h0 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp
      ((ℝ ∙ u₀)ᗮ.orthogonalProjectionOnto z).2
    rwa [inner_smul_right, real_inner_self_eq_norm_sq, hu₀, one_pow, mul_one,
      inner_sub_right, h0, sub_zero] at hi
  rw [← hc_eq, hc]; abel

omit [FiniteDimensional ℝ E] in
theorem chartFn_bounds_and_mem {K : Set E} (hK_conv : Convex ℝ K) (hK_closed : IsClosed K)
    {r₀ R₀ : ℝ} (hr₀ : 0 < r₀) (hball : ball (0 : E) r₀ ⊆ K)
    (hK_bdd : K ⊆ closedBall (0 : E) R₀) {u₀ : E} (hu₀ : ‖u₀‖ = 1)
    {x : (ℝ ∙ u₀)ᗮ} (hx : x ∈ ball (0 : (ℝ ∙ u₀)ᗮ) (3 * r₀ / 4)) :
    (-R₀ ≤ chartFn K u₀ x ∧ chartFn K u₀ x ≤ -(r₀ / 2)) ∧
      (x : E) - chartFn K u₀ x • u₀ ∈ K ∧
      (x : E) - chartFn K u₀ x • u₀ ∉ interior K ∧
      ∀ s ∈ Icc (chartFn K u₀ x) (r₀ / 2), (x : E) - s • u₀ ∈ K := by
  have hx_norm : ‖x‖ < 3 * r₀ / 4 := mem_ball_zero_iff.mp hx
  have h_in_ball {s : ℝ} (hs : |s| ≤ r₀ / 2) : (x : E) - s • u₀ ∈ ball (0 : E) r₀ := by
    rw [mem_ball_zero_iff]; refine lt_of_pow_lt_pow_left₀ 2 hr₀.le ?_
    rw [norm_coe_sub_smul_sq hu₀ x s]
    have hs2 : s ^ 2 ≤ (r₀ / 2) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg s]
    nlinarith [norm_nonneg x]
  set S : Set ℝ := {s : ℝ | (x : E) - s • u₀ ∈ K}
  have hS_neg : -(r₀ / 2) ∈ S := hball (h_in_ball (by rw [abs_neg, abs_of_pos (by positivity)]))
  have hS_pos : r₀ / 2 ∈ S := hball (h_in_ball (by rw [abs_of_pos (by positivity)]))
  have hS_le : ∀ s ∈ S, -R₀ ≤ s := bddBelow_chartSet hK_bdd hu₀ x
  have hS_bdd : BddBelow S := ⟨-R₀, hS_le⟩
  have hf_mem : chartFn K u₀ x ∈ S :=
    (hK_closed.preimage (continuous_const.sub (continuous_id.smul continuous_const))).csInf_mem
      ⟨_, hS_neg⟩ hS_bdd
  have hf_hi : chartFn K u₀ x ≤ -(r₀ / 2) := csInf_le hS_bdd hS_neg
  refine ⟨⟨le_csInf ⟨_, hS_neg⟩ hS_le, hf_hi⟩, hf_mem, ?_, fun s hs ↦ ?_⟩
  · intro hint; obtain ⟨ε, hε, hε_ball⟩ := Metric.isOpen_iff.mp isOpen_interior _ hint
    have hmem : (x : E) - (chartFn K u₀ x - ε / 2) • u₀ ∈ K := interior_subset <| hε_ball <| by
      rw [mem_ball, dist_eq_norm, show ((x : E) - (chartFn K u₀ x - ε / 2) • u₀) -
          ((x : E) - chartFn K u₀ x • u₀) = (ε / 2) • u₀ by module,
        norm_smul, hu₀, mul_one, Real.norm_of_nonneg (by positivity)]
      linarith
    have hle : chartFn K u₀ x ≤ chartFn K u₀ x - ε / 2 := csInf_le hS_bdd hmem
    linarith
  · set a := chartFn K u₀ x; set b := r₀ / 2
    have hfa : a ≤ -b := hf_hi; have hab : 0 < b - a := by dsimp [a, b] at hfa ⊢; linarith
    set θ : ℝ := (s - a) / (b - a)
    have hθs : (1 - θ) * a + θ * b = s := by dsimp [θ]; field_simp [hab.ne']; ring
    rw [show (x : E) - s • u₀ = (1 - θ) • ((x : E) - a • u₀) + θ • ((x : E) - b • u₀) by
      rw [← hθs, smul_sub, smul_sub, smul_smul, smul_smul]; module]
    exact hK_conv hf_mem hS_pos (by rw [sub_nonneg, div_le_one hab]; linarith [hs.2])
      (div_nonneg (sub_nonneg.mpr hs.1) hab.le) (sub_add_cancel 1 θ)

omit [FiniteDimensional ℝ E] in
theorem chartFn_convexOn {K : Set E} (hK_conv : Convex ℝ K) (hK_closed : IsClosed K)
    {r₀ R₀ : ℝ} (hr₀ : 0 < r₀) (hball : ball (0 : E) r₀ ⊆ K)
    (hK_bdd : K ⊆ closedBall (0 : E) R₀) {u₀ : E} (hu₀ : ‖u₀‖ = 1) :
    ConvexOn ℝ (ball (0 : (ℝ ∙ u₀)ᗮ) (3 * r₀ / 4)) (chartFn K u₀) := by
  refine ⟨convex_ball _ _, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hmem : ((a • x + b • y : (ℝ ∙ u₀)ᗮ) : E) -
      (a * chartFn K u₀ x + b * chartFn K u₀ y) • u₀ ∈ K := by
    rw [show ((a • x + b • y : (ℝ ∙ u₀)ᗮ) : E) -
        (a * chartFn K u₀ x + b * chartFn K u₀ y) • u₀ =
        a • ((x : E) - chartFn K u₀ x • u₀) + b • ((y : E) - chartFn K u₀ y • u₀) by
      simp only [Submodule.coe_add, Submodule.coe_smul]; module]
    exact hK_conv (chartFn_bounds_and_mem hK_conv hK_closed hr₀ hball hK_bdd hu₀ hx).2.1
      (chartFn_bounds_and_mem hK_conv hK_closed hr₀ hball hK_bdd hu₀ hy).2.1 ha hb hab
  exact csInf_le ⟨-R₀, bddBelow_chartSet hK_bdd hu₀ (a • x + b • y)⟩ hmem

omit [FiniteDimensional ℝ E] in
theorem chartFn_eq_neg_inner {K : Set E} (hK_conv : Convex ℝ K) (hK_closed : IsClosed K)
    {r₀ R₀ : ℝ} (hr₀ : 0 < r₀) (hball : ball (0 : E) r₀ ⊆ K)
    (hK_bdd : K ⊆ closedBall (0 : E) R₀) {u₀ : E} (hu₀ : ‖u₀‖ = 1)
    {u : E} (hu : u ∈ sphere (0 : E) 1) (hu_dot : 1 / 2 < ⟪u₀, u⟫)
    (hu_proj : ‖(ℝ ∙ u₀)ᗮ.orthogonalProjectionOnto u‖ < r₀ / (4 * R₀)) :
    let p := radialRadius K u • u
    let x := (ℝ ∙ u₀)ᗮ.orthogonalProjectionOnto p
    x ∈ ball (0 : (ℝ ∙ u₀)ᗮ) (r₀ / 4) ∧
      chartFn K u₀ x = -⟪u₀, p⟫ ∧ (x : E) - chartFn K u₀ x • u₀ = p := by
  intro p x; have hρ_b := radialRadius_bounds hr₀ hball hK_bdd hu
  have hR₀ : 0 < R₀ := hr₀.trans_le (hρ_b.1.trans hρ_b.2)
  have hx_norm : ‖x‖ < r₀ / 4 := by
    dsimp [x, p]; rw [map_smul, norm_smul, Real.norm_of_nonneg (by linarith)]
    calc radialRadius K u * ‖(ℝ ∙ u₀)ᗮ.orthogonalProjectionOnto u‖
        < R₀ * (r₀ / (4 * R₀)) := by
          rcases eq_or_lt_of_le hρ_b.2 with hρ | hρ
          · rw [hρ]; exact mul_lt_mul_of_pos_left hu_proj hR₀
          · exact mul_lt_mul' hρ_b.2 hu_proj (norm_nonneg _) hR₀
      _ = r₀ / 4 := by field_simp [hR₀.ne']
  have hx_mem : x ∈ ball (0 : (ℝ ∙ u₀)ᗮ) (3 * r₀ / 4) := mem_ball_zero_iff.mpr (by linarith)
  have hp_dec : p = (x : E) - (-⟪u₀, p⟫) • u₀ := by
    dsimp [x]; rw [neg_smul, sub_neg_eq_add]; exact decomp_orthogonal_span_singleton hu₀ p
  have hp_mem : p ∈ K := radialRadius_smul_mem hK_closed hr₀ hball hK_bdd hu
  have hp_nint : p ∉ interior K := radialRadius_smul_notMem_interior hr₀ hball hK_bdd hu
  have hchart_le : chartFn K u₀ x ≤ -⟪u₀, p⟫ :=
    csInf_le ⟨-R₀, bddBelow_chartSet hK_bdd hu₀ x⟩ (by rw [mem_ofPred_eq, ← hp_dec]; exact hp_mem)
  have hdot_pos : r₀ / 2 < ⟪u₀, p⟫ := by dsimp [p]; rw [inner_smul_right]; nlinarith [hρ_b.1]
  have hf_eq : chartFn K u₀ x = -⟪u₀, p⟫ := by
    by_contra hne; have hlt : chartFn K u₀ x < -⟪u₀, p⟫ := lt_of_le_of_ne hchart_le hne
    have htop := (chartFn_bounds_and_mem hK_conv hK_closed hr₀ hball hK_bdd hu₀ hx_mem).2.1
    have hbot : (x : E) + (r₀ / 2) • u₀ ∈ interior K :=
      interior_maximal hball isOpen_ball <| mem_ball_zero_iff.mpr <|
        lt_of_pow_lt_pow_left₀ 2 hr₀.le (by
          rw [show (x : E) + (r₀ / 2) • u₀ = (x : E) - (-(r₀ / 2)) • u₀ by
            rw [neg_smul, sub_neg_eq_add], norm_coe_sub_smul_sq hu₀ x (-(r₀ / 2))]
          nlinarith [norm_nonneg x])
    set a := chartFn K u₀ x; set b := -⟪u₀, p⟫; set c := -(r₀ / 2)
    have hac : 0 < c - a := by dsimp [a, b, c]; linarith
    set θ : ℝ := (b - a) / (c - a)
    have hθ1_pos : 0 < 1 - θ := by rw [sub_pos, div_lt_one hac]; dsimp [a, b, c]; linarith
    have hp_comb : p = (1 - θ) • ((x : E) - a • u₀) + θ • ((x : E) + (r₀ / 2) • u₀) := by
      have hb_eq : (1 - θ) * a + θ * c = b := by dsimp [θ]; field_simp [hac.ne']; ring
      rw [hp_dec, show (x : E) - b • u₀ = (x : E) - ((1 - θ) * a + θ * c) • u₀ by rw [hb_eq]]
      dsimp [c]; rw [smul_add, smul_sub, smul_smul, smul_smul]; module
    exact hp_nint (hp_comb ▸ hK_conv.combo_closure_interior_mem_interior (subset_closure htop) hbot
      hθ1_pos.le (div_pos (sub_pos.mpr hlt) hac) (sub_add_cancel 1 θ))
  exact ⟨mem_ball_zero_iff.mpr hx_norm, hf_eq, by rw [hf_eq, ← hp_dec]⟩

/-- Global Lipschitz convex extension of `chartFn K u₀` from `ball 0 (r₀ / 2)` to `(ℝ ∙ u₀)ᗮ`. -/
theorem exists_chartExt {K : Set E} (hK_conv : Convex ℝ K) (hK_closed : IsClosed K)
    {r₀ R₀ : ℝ} (hr₀ : 0 < r₀) (hball : ball (0 : E) r₀ ⊆ K)
    (hK_bdd : K ⊆ closedBall (0 : E) R₀) {u₀ : E} (hu₀ : ‖u₀‖ = 1) :
    ∃ F : (ℝ ∙ u₀)ᗮ → ℝ, ConvexOn ℝ univ F ∧
      (∀ x y : (ℝ ∙ u₀)ᗮ, |F x - F y| ≤ (8 * R₀ / r₀) * ‖x - y‖) ∧
      EqOn F (chartFn K u₀) (ball (0 : (ℝ ∙ u₀)ᗮ) (r₀ / 2)) := by
  classical
  have hR₀ : 0 < R₀ := by
    have hρ := radialRadius_bounds hr₀ hball hK_bdd (mem_sphere_zero_iff_norm.mpr hu₀)
    linarith [hρ.1, hρ.2]
  let B : Set (ℝ ∙ u₀)ᗮ := ball 0 (3 * r₀ / 4); let U₀ : Set (ℝ ∙ u₀)ᗮ := ball 0 (r₀ / 2)
  let M : ℝ := 8 * R₀ / r₀; have hM0 : 0 ≤ M := by positivity
  have hconv := chartFn_convexOn hK_conv hK_closed hr₀ hball hK_bdd hu₀
  have hsubg (z : (ℝ ∙ u₀)ᗮ) (hz : z ∈ U₀) :
      ∃ y : (ℝ ∙ u₀)ᗮ, (∀ w ∈ U₀, chartFn K u₀ z + ⟪y, w - z⟫ ≤ chartFn K u₀ w) ∧ ‖y‖ ≤ M := by
    have hz_norm : ‖z‖ < r₀ / 2 := mem_ball_zero_iff.mp hz
    obtain ⟨y, hy⟩ :=
      hconv.exists_forall_add_inner_le isOpen_ball (mem_ball_zero_iff.mpr (by linarith) : z ∈ B)
    have hcb : closedBall z (r₀ / 4) ⊆ B := fun w hw ↦ mem_ball_zero_iff.mpr <| by
      have hwz : ‖w - z‖ ≤ r₀ / 4 := mem_closedBall_iff_norm.mp hw
      calc ‖w‖ = ‖(w - z) + z‖ := by abel_nf
        _ ≤ ‖w - z‖ + ‖z‖ := norm_add_le _ _
        _ < 3 * r₀ / 4 := by linarith
    have hnorm := TauCeti.mul_norm_le_of_forall_add_inner_le (by positivity : 0 ≤ r₀ / 4) hcb
      (fun w hw ↦ abs_le.mpr ⟨(chartFn_bounds_and_mem hK_conv hK_closed hr₀ hball hK_bdd hu₀
        (hcb hw)).1.1, by linarith [(chartFn_bounds_and_mem hK_conv hK_closed hr₀ hball hK_bdd hu₀
          (hcb hw)).1.2]⟩) hy
    refine ⟨y, fun w hw ↦ by simpa only [real_inner_comm] using hy w (mem_ball_zero_iff.mpr
      (by linarith [mem_ball_zero_iff.mp hw])), ?_⟩
    dsimp [M]; rw [le_div_iff₀ hr₀]
    calc ‖y‖ * r₀ = 4 * (r₀ / 4 * ‖y‖) := by ring
      _ ≤ 4 * (2 * R₀) := by gcongr
      _ = 8 * R₀ := by ring
  let S_aff (x : (ℝ ∙ u₀)ᗮ) : Set ℝ :=
    {v | ∃ z ∈ U₀, ∃ y : (ℝ ∙ u₀)ᗮ,
      (∀ w ∈ U₀, chartFn K u₀ z + ⟪y, w - z⟫ ≤ chartFn K u₀ w) ∧ ‖y‖ ≤ M ∧
      v = chartFn K u₀ z + ⟪y, x - z⟫}
  let F : (ℝ ∙ u₀)ᗮ → ℝ := fun x ↦ sSup (S_aff x)
  have hS_ne (x : (ℝ ∙ u₀)ᗮ) : (S_aff x).Nonempty :=
    let ⟨y, hy, hyM⟩ := hsubg 0 (mem_ball_self (by positivity))
    ⟨_, 0, mem_ball_self (by positivity), y, hy, hyM, rfl⟩
  have hS_bdd (x : (ℝ ∙ u₀)ᗮ) : BddAbove (S_aff x) := ⟨R₀ + M * (‖x‖ + r₀ / 2), by
    rintro v ⟨z, hz, y, _, hyM, rfl⟩
    have hz_norm : ‖z‖ < r₀ / 2 := mem_ball_zero_iff.mp hz
    have hz_b := (chartFn_bounds_and_mem hK_conv hK_closed hr₀ hball hK_bdd hu₀
      (mem_ball_zero_iff.mpr (by linarith) : z ∈ B)).1
    have h1 : ⟪y, x - z⟫ ≤ M * (‖x‖ + r₀ / 2) := (real_inner_le_norm _ _).trans
      ((mul_le_mul hyM (norm_sub_le _ _) (norm_nonneg _) hM0).trans (by gcongr))
    linarith⟩
  refine ⟨F, ⟨convex_univ, fun x₁ _ x₂ _ a b ha hb hab ↦ ?_⟩, fun x₁ x₂ ↦ ?_, fun x hx ↦ ?_⟩
  · refine csSup_le (hS_ne _) ?_
    rintro v ⟨z, hz, y, hy, hyM, rfl⟩
    have hvec : (a • x₁ + b • x₂) - z = a • (x₁ - z) + b • (x₂ - z) := by
      calc (a • x₁ + b • x₂) - z
          = (a • x₁ + b • x₂) - (a + b) • z := by rw [hab, one_smul]
        _ = a • (x₁ - z) + b • (x₂ - z) := by module
    have h_inner : chartFn K u₀ z + ⟪y, (a • x₁ + b • x₂) - z⟫ =
        a * (chartFn K u₀ z + ⟪y, x₁ - z⟫) + b * (chartFn K u₀ z + ⟪y, x₂ - z⟫) := by
      calc chartFn K u₀ z + ⟪y, (a • x₁ + b • x₂) - z⟫
          = (a + b) * chartFn K u₀ z + (a * ⟪y, x₁ - z⟫ + b * ⟪y, x₂ - z⟫) := by
            rw [hab, one_mul, hvec, inner_add_right, inner_smul_right, inner_smul_right]
        _ = a * (chartFn K u₀ z + ⟪y, x₁ - z⟫) + b * (chartFn K u₀ z + ⟪y, x₂ - z⟫) := by ring
    rw [h_inner]
    exact add_le_add
      (mul_le_mul_of_nonneg_left (le_csSup (hS_bdd x₁) ⟨z, hz, y, hy, hyM, rfl⟩) ha)
      (mul_le_mul_of_nonneg_left (le_csSup (hS_bdd x₂) ⟨z, hz, y, hy, hyM, rfl⟩) hb)
  · have h_one (p q : (ℝ ∙ u₀)ᗮ) : F p - F q ≤ M * ‖p - q‖ := by
      rw [sub_le_iff_le_add]; refine csSup_le (hS_ne p) ?_
      rintro v ⟨z, hz, y, hy, hyM, rfl⟩
      have hle_q := le_csSup (hS_bdd q) ⟨z, hz, y, hy, hyM, rfl⟩
      have hdiff : ⟪y, p - z⟫ - ⟪y, q - z⟫ = ⟪y, p - q⟫ := by
        rw [← inner_sub_right, sub_sub_sub_cancel_right]
      linarith [(real_inner_le_norm y (p - q)).trans
        (mul_le_mul_of_nonneg_right hyM (norm_nonneg _))]
    rw [abs_le]; exact ⟨by rw [norm_sub_rev]; linarith [h_one x₂ x₁], h_one x₁ x₂⟩
  · refine le_antisymm (csSup_le (hS_ne x) fun v ⟨_, _, y, hy, _, hv⟩ ↦ hv ▸ hy x hx) ?_
    obtain ⟨y, hy, hyM⟩ := hsubg x hx; exact le_csSup (hS_bdd x) ⟨x, hx, y, hy, hyM, by simp⟩

private lemma chartExt_innerBallRadius_lt_subgrad [Nontrivial E] {K : Set E}
    (hK_conv : Convex ℝ K) (hK_closed : IsClosed K) {r₀ R₀ : ℝ} (hr₀ : 0 < r₀)
    (hball : ball (0 : E) r₀ ⊆ K) (hK_bdd : K ⊆ closedBall (0 : E) R₀)
    {u₀ : E} (hu₀ : ‖u₀‖ = 1) {F : (ℝ ∙ u₀)ᗮ → ℝ}
    (hF_eq : EqOn F (chartFn K u₀) (ball (0 : (ℝ ∙ u₀)ᗮ) (r₀ / 2)))
    (hF_conv : ConvexOn ℝ univ F) :
    ∀ {t : ℝ}, 0 < t → 4 * t ≤ r₀ / 4 →
      ∀ {x₀ : (ℝ ∙ u₀)ᗮ}, x₀ ∈ ball (0 : (ℝ ∙ u₀)ᗮ) (r₀ / 4) →
      innerBallRadius K ((x₀ : E) - F x₀ • u₀) < t →
      ∃ x₁ y₀ y₁ : (ℝ ∙ u₀)ᗮ,
        (∀ z, F x₀ + ⟪y₀, z - x₀⟫ ≤ F z) ∧ (∀ z, F x₁ + ⟪y₁, z - x₁⟫ ≤ F z) ∧
        0 < ‖x₁ - x₀‖ ∧ ‖x₁ - x₀‖ < 2 * t ∧ (1 / (2 * t)) * ‖x₁ - x₀‖ ^ 2 ≤ ⟪y₁ - y₀, x₁ - x₀⟫ := by
  intro t ht h4t x₀ hx₀ hrad_lt
  have hx₀_norm : ‖x₀‖ < r₀ / 4 := mem_ball_zero_iff.mp hx₀
  have hx₀_U₀ : x₀ ∈ ball (0 : (ℝ ∙ u₀)ᗮ) (r₀ / 2) := mem_ball_zero_iff.mpr (by linarith)
  have hFx₀ : F x₀ = chartFn K u₀ x₀ := hF_eq hx₀_U₀
  set p₀ : E := (x₀ : E) - F x₀ • u₀
  have hp₀_b := chartFn_bounds_and_mem hK_conv hK_closed hr₀ hball hK_bdd hu₀
    (mem_ball_zero_iff.mpr (by linarith) : x₀ ∈ ball 0 (3 * r₀ / 4))
  have hp₀_K : p₀ ∈ K := by dsimp [p₀]; rw [hFx₀]; exact hp₀_b.2.1
  obtain ⟨y₀, hy₀_raw⟩ := hF_conv.exists_forall_add_inner_le isOpen_univ (mem_univ x₀)
  have hy₀ (z : (ℝ ∙ u₀)ᗮ) : F x₀ + ⟪y₀, z - x₀⟫ ≤ F z := by
    simpa only [real_inner_comm] using hy₀_raw z (mem_univ z)
  let v₀ : E := (y₀ : E) + u₀
  have hv₀_sq : ‖v₀‖ ^ 2 = ‖y₀‖ ^ 2 + 1 := by
    simpa [v₀] using TauCeti.norm_add_smul_sq u₀ hu₀ y₀ 1
  have hv₀_ge1 : 1 ≤ ‖v₀‖ := le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _)
    (by rw [one_pow, hv₀_sq]; linarith [sq_nonneg ‖y₀‖])
  let ν₀ : E := ‖v₀‖⁻¹ • v₀
  have hν₀ : ‖ν₀‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (by linarith)]
  have hnot_sub : ¬ closedBall (p₀ - t • ν₀) t ⊆ K := fun hsub ↦ hrad_lt.not_ge <|
    le_innerBallRadius_of_closedBall_subset (isBounded_closedBall.subset hK_bdd) ht.le hsub <| by
      rw [mem_closedBall, dist_eq_norm, show p₀ - (p₀ - t • ν₀) = t • ν₀ by abel,
        norm_smul, Real.norm_of_nonneg ht.le, hν₀, mul_one]
  obtain ⟨q, hq_ball, hq_nK⟩ := Set.not_subset.mp hnot_sub
  let x₁ : (ℝ ∙ u₀)ᗮ := (ℝ ∙ u₀)ᗮ.orthogonalProjectionOnto q; set s₁ : ℝ := -⟪u₀, q⟫
  have hq_eq : q = (x₁ : E) - s₁ • u₀ := by
    dsimp [x₁, s₁]; rw [neg_smul, sub_neg_eq_add]; exact decomp_orthogonal_span_singleton hu₀ q
  have hqp_norm : ‖q - p₀‖ ≤ 2 * t := calc
    ‖q - p₀‖ = ‖(q - (p₀ - t • ν₀)) - t • ν₀‖ := by abel_nf
    _ ≤ ‖q - (p₀ - t • ν₀)‖ + ‖t • ν₀‖ := norm_sub_le _ _
    _ ≤ 2 * t := by
        rw [norm_smul, hν₀, mul_one, Real.norm_of_nonneg ht.le]
        linarith [mem_closedBall_iff_norm.mp hq_ball]
  have hqp_pos : 0 < ‖q - p₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ hq_nK (h ▸ hp₀_K))
  have hqp_dec : q - p₀ = ((x₁ - x₀ : (ℝ ∙ u₀)ᗮ) : E) - (s₁ - F x₀) • u₀ := by
    dsimp [p₀]; rw [hq_eq]; module
  have hqp_sq : ‖q - p₀‖ ^ 2 = ‖x₁ - x₀‖ ^ 2 + (s₁ - F x₀) ^ 2 := by
    rw [hqp_dec, norm_coe_sub_smul_sq hu₀ (x₁ - x₀) (s₁ - F x₀)]
  have hx₁x₀_le : ‖x₁ - x₀‖ ≤ 2 * t := le_of_pow_le_pow_left₀ two_ne_zero (by positivity)
    (by nlinarith [sq_nonneg (s₁ - F x₀), hqp_sq, pow_le_pow_left₀ (norm_nonneg _) hqp_norm 2])
  have hx₁_U₀ : x₁ ∈ ball (0 : (ℝ ∙ u₀)ᗮ) (r₀ / 2) := mem_ball_zero_iff.mpr <| by
    calc ‖x₁‖ = ‖(x₁ - x₀) + x₀‖ := by abel_nf
      _ ≤ ‖x₁ - x₀‖ + ‖x₀‖ := norm_add_le _ _
      _ < r₀ / 2 := by linarith
  have hs₁_lt_r : s₁ ≤ r₀ / 2 := by
    have hsq : (s₁ - F x₀) ^ 2 ≤ (2 * t) ^ 2 := by
      nlinarith [sq_nonneg ‖x₁ - x₀‖, hqp_sq, pow_le_pow_left₀ (norm_nonneg _) hqp_norm 2]
    have habs : |s₁ - F x₀| ≤ 2 * t := le_of_sq_le_sq (by simpa [sq_abs] using hsq) (by positivity)
    have hFx_hi : F x₀ ≤ -(r₀ / 2) := by rw [hFx₀]; exact hp₀_b.1.2
    linarith [(abs_le.mp habs).2]
  have hs₁_lt_F : s₁ < F x₁ := by
    by_contra hle; push Not at hle
    exact hq_nK <| hq_eq ▸ (chartFn_bounds_and_mem hK_conv hK_closed hr₀ hball hK_bdd hu₀
      (mem_ball_zero_iff.mpr (by linarith [mem_ball_zero_iff.mp hx₁_U₀]))).2.2.2 s₁
      ⟨by rw [← hF_eq hx₁_U₀]; exact hle, hs₁_lt_r⟩
  have hball_ineq : ‖q - p₀‖ ^ 2 ≤ 2 * t * ⟪p₀ - q, ν₀⟫ := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) (mem_closedBall_iff_norm.mp hq_ball) 2
    have h2 : ‖q - (p₀ - t • ν₀)‖ ^ 2 = ‖q - p₀‖ ^ 2 - 2 * t * ⟪p₀ - q, ν₀⟫ + t ^ 2 := by
      rw [show q - (p₀ - t • ν₀) = t • ν₀ - (p₀ - q) by abel, @norm_sub_sq_real, norm_smul,
        hν₀, mul_one, Real.norm_of_nonneg ht.le, norm_sub_rev, inner_smul_left,
        RCLike.conj_to_real, real_inner_comm ν₀]
      ring
    linarith
  have hinner_pq : ⟪p₀ - q, v₀⟫ = (s₁ - F x₀) - ⟪y₀, x₁ - x₀⟫ := by
    have hneg : p₀ - q = -(((x₁ - x₀ : (ℝ ∙ u₀)ᗮ) : E)) + (s₁ - F x₀) • u₀ := by
      rw [← neg_sub q p₀, hqp_dec]; abel
    have hyu : ⟪u₀, (y₀ : E)⟫ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp y₀.2
    have hxu : ⟪((x₁ - x₀ : (ℝ ∙ u₀)ᗮ) : E), u₀⟫ = 0 := by
      rw [real_inner_comm]
      exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp (x₁ - x₀).2
    have hcomm : ⟪((x₁ - x₀ : (ℝ ∙ u₀)ᗮ) : E), (y₀ : E)⟫ = ⟪y₀, x₁ - x₀⟫ :=
      real_inner_comm _ _
    rw [hneg, show v₀ = (y₀ : E) + u₀ from rfl, inner_add_left, inner_neg_left, inner_add_right,
      inner_add_right, inner_smul_left, inner_smul_left, hxu, hyu, real_inner_self_eq_norm_sq,
      hu₀, hcomm, RCLike.conj_to_real]
    ring
  have hinner_pos : 0 < ⟪p₀ - q, ν₀⟫ := by nlinarith [sq_pos_of_pos hqp_pos]
  have hx₁_ne : x₁ ≠ x₀ := by
    rintro rfl; rw [sub_self, inner_zero_right, sub_zero] at hinner_pq
    have h1 : 0 < ⟪p₀ - q, v₀⟫ := by
      have : ⟪p₀ - q, ν₀⟫ = ‖v₀‖⁻¹ * ⟪p₀ - q, v₀⟫ := by dsimp [ν₀]; rw [inner_smul_right]
      exact pos_of_mul_pos_right (this ▸ hinner_pos) (inv_nonneg.mpr (by linarith))
    linarith
  have hx₁_lt : ‖x₁ - x₀‖ < 2 * t := by
    rcases eq_or_lt_of_le hx₁x₀_le with heq | hlt
    · exfalso
      have hs_eq : s₁ - F x₀ = 0 := by
        have hsq : ‖x₁ - x₀‖ ^ 2 + (s₁ - F x₀) ^ 2 ≤ (2 * t) ^ 2 := by
          rw [← hqp_sq]; exact pow_le_pow_left₀ (norm_nonneg _) hqp_norm 2
        rw [heq] at hsq; exact sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (s₁ - F x₀)])
      have hqp_eq : ‖q - p₀‖ = 2 * t := by
        rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), hqp_sq, heq, hs_eq]; ring
      have hcs : ⟪p₀ - q, ν₀⟫ ≤ ‖p₀ - q‖ := by
        simpa [hν₀] using real_inner_le_norm (p₀ - q) ν₀
      have hcs_eq : ⟪p₀ - q, ν₀⟫ = 2 * t := by
        rw [norm_sub_rev] at hqp_eq; exact le_antisymm (hcs.trans hqp_eq.le) (by nlinarith [hqp_eq])
      have h_orth_sq : ‖(p₀ - q) - (2 * t) • ν₀‖ ^ 2 = 0 := by
        rw [@norm_sub_sq_real, norm_sub_rev, hqp_eq, norm_smul, Real.norm_of_nonneg (by positivity),
          hν₀, mul_one, inner_smul_right, hcs_eq]; ring
      have hvec : p₀ - q = (2 * t) • ν₀ :=
        sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h_orth_sq))
      have h1 : ⟪u₀, p₀ - q⟫ = 0 := by
        rw [← neg_sub q p₀, hqp_dec, hs_eq, zero_smul, sub_zero, inner_neg_right,
          Submodule.mem_orthogonal_singleton_iff_inner_right.mp (x₁ - x₀).2, neg_zero]
      have h2 : 0 < ⟪u₀, (2 * t) • ν₀⟫ := by
        dsimp [ν₀, v₀]
        rw [inner_smul_right, inner_smul_right, inner_add_right,
          Submodule.mem_orthogonal_singleton_iff_inner_right.mp y₀.2, zero_add,
          real_inner_self_eq_norm_sq, hu₀, one_pow, mul_one]
        exact mul_pos (by positivity) (inv_pos.mpr (by linarith))
      linarith [hvec ▸ h1]
    · exact hlt
  obtain ⟨y₁, hy₁_raw⟩ := hF_conv.exists_forall_add_inner_le isOpen_univ (mem_univ x₁)
  have hy₁ (z : (ℝ ∙ u₀)ᗮ) : F x₁ + ⟪y₁, z - x₁⟫ ≤ F z := by
    simpa only [real_inner_comm] using hy₁_raw z (mem_univ z)
  have hmono : (1 / (2 * t)) * ‖x₁ - x₀‖ ^ 2 ≤ ⟪y₁ - y₀, x₁ - x₀⟫ := by
    have hF_sub : F x₁ - F x₀ ≤ ⟪y₁, x₁ - x₀⟫ := by
      have := hy₁ x₀; rw [← neg_sub x₁ x₀, inner_neg_right] at this; linarith
    have h_inner_le : ⟪p₀ - q, ν₀⟫ ≤ F x₁ - F x₀ - ⟪y₀, x₁ - x₀⟫ := by
      have h1 : ⟪p₀ - q, ν₀⟫ = ‖v₀‖⁻¹ * ⟪p₀ - q, v₀⟫ := by dsimp [ν₀]; rw [inner_smul_right]
      have h2 : 0 ≤ ⟪p₀ - q, v₀⟫ := by
        have hpos_v : 0 ≤ ‖v₀‖ * ⟪p₀ - q, ν₀⟫ := mul_nonneg (by linarith) hinner_pos.le
        rwa [h1, ← mul_assoc, mul_inv_cancel₀ (by linarith), one_mul] at hpos_v
      have h3 : ‖v₀‖⁻¹ * ⟪p₀ - q, v₀⟫ ≤ ⟪p₀ - q, v₀⟫ := by
        nth_rw 2 [← one_mul ⟪p₀ - q, v₀⟫]
        exact mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hv₀_ge1) h2
      linarith [h1, h3, hinner_pq]
    have hkey : ‖x₁ - x₀‖ ^ 2 ≤ 2 * t * ⟪y₁ - y₀, x₁ - x₀⟫ := by
      rw [inner_sub_left]
      calc ‖x₁ - x₀‖ ^ 2 ≤ ‖q - p₀‖ ^ 2 := by rw [hqp_sq]; linarith [sq_nonneg (s₁ - F x₀)]
        _ ≤ 2 * t * ⟪p₀ - q, ν₀⟫ := hball_ineq
        _ ≤ 2 * t * (F x₁ - F x₀ - ⟪y₀, x₁ - x₀⟫) :=
            mul_le_mul_of_nonneg_left h_inner_le (by positivity)
        _ ≤ 2 * t * (⟪y₁, x₁ - x₀⟫ - ⟪y₀, x₁ - x₀⟫) := by gcongr
    rw [one_div, inv_mul_le_iff₀ (by positivity)]; linarith
  exact ⟨x₁, y₀, y₁, hy₀, hy₁, norm_pos_iff.mpr (sub_ne_zero.mpr hx₁_ne), hx₁_lt, hmono⟩

/-- Lipschitz cone transfer from the hyperplane chart `(ℝ ∙ u₀)ᗮ` to the unit sphere
`sphere (0 : E) 1`. -/
theorem chart_cone_transfer [MeasurableSpace E] [BorelSpace E] {K : Set E}
    (hK_conv : Convex ℝ K) (hK_closed : IsClosed K) {r₀ R₀ : ℝ} (hr₀ : 0 < r₀)
    (hball : ball (0 : E) r₀ ⊆ K) (hK_bdd : K ⊆ closedBall (0 : E) R₀)
    {u₀ : E} (hu₀ : ‖u₀‖ = 1) {F : (ℝ ∙ u₀)ᗮ → ℝ}
    (hF_lip : ∀ x y : (ℝ ∙ u₀)ᗮ, |F x - F y| ≤ (8 * R₀ / r₀) * ‖x - y‖)
    (hF_eq : EqOn F (chartFn K u₀) (ball (0 : (ℝ ∙ u₀)ᗮ) (r₀ / 2))) :
    ∃ L > 0, ∀ (S_sph : Set (sphere (0 : E) 1)) (W : Set (ℝ ∙ u₀)ᗮ),
      MeasurableSet S_sph → MeasurableSet W → W ⊆ ball (0 : (ℝ ∙ u₀)ᗮ) (r₀ / 4) →
      S_sph ⊆ {u : sphere (0 : E) 1 |
        1 / 2 < ⟪u₀, (u : E)⟫ ∧ ‖(ℝ ∙ u₀)ᗮ.orthogonalProjectionOnto (u : E)‖ < r₀ / (4 * R₀)} →
      (∀ u ∈ S_sph, (ℝ ∙ u₀)ᗮ.orthogonalProjectionOnto (radialRadius K u • (u : E)) ∈ W) →
      volume.toSphere.real S_sph ≤ L * volume.real W := by
  have : Nontrivial E := ⟨⟨u₀, 0, fun h ↦ by simp [h] at hu₀⟩⟩
  have hR₀ : 0 < R₀ := by
    have hρ := radialRadius_bounds hr₀ hball hK_bdd (mem_sphere_zero_iff_norm.mpr hu₀)
    linarith [hρ.1, hρ.2]
  set n : ℕ := finrank ℝ E; have hn_pos : 0 < n := Module.finrank_pos
  let M : ℝ := 8 * R₀ / r₀; let g_E : (ℝ ∙ u₀)ᗮ → E := fun x ↦ (x : E) - F x • u₀
  let u_E : (ℝ ∙ u₀)ᗮ → E := fun x ↦ ‖g_E x‖⁻¹ • g_E x
  let Ψ : E → E := fun z ↦ ⟪u₀, z⟫ • u_E ((ℝ ∙ u₀)ᗮ.orthogonalProjectionOnto z)
  let L_u : ℝ := (4 / r₀) * (1 + M); have hL_u0 : 0 ≤ L_u := by dsimp [L_u, M]; positivity
  let K_lip : ℝ≥0 := ⟨1 + L_u, by linarith⟩
  have hg_lip (x y : (ℝ ∙ u₀)ᗮ) : ‖g_E x - g_E y‖ ≤ (1 + M) * ‖x - y‖ := calc
    ‖g_E x - g_E y‖ = ‖((x - y : (ℝ ∙ u₀)ᗮ) : E) - (F x - F y) • u₀‖ := by
      dsimp [g_E]; congr 1; module
    _ ≤ ‖((x - y : (ℝ ∙ u₀)ᗮ) : E)‖ + ‖(F x - F y) • u₀‖ := norm_sub_le _ _
    _ = ‖x - y‖ + |F x - F y| := by
      rw [Submodule.norm_coe, norm_smul, hu₀, mul_one, Real.norm_eq_abs]
    _ ≤ (1 + M) * ‖x - y‖ := by linarith [hF_lip x y]
  have hg_norm {x : (ℝ ∙ u₀)ᗮ} (hx : x ∈ ball (0 : (ℝ ∙ u₀)ᗮ) (r₀ / 4)) : r₀ / 2 ≤ ‖g_E x‖ := by
    have hx_norm := mem_ball_zero_iff.mp hx
    have hFx : F x ≤ -(r₀ / 2) := by
      rw [hF_eq (mem_ball_zero_iff.mpr (by linarith))]
      exact (chartFn_bounds_and_mem hK_conv hK_closed hr₀ hball hK_bdd hu₀
        (mem_ball_zero_iff.mpr (by linarith))).1.2
    exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) <| by
      dsimp [g_E]; rw [norm_coe_sub_smul_sq hu₀ x (F x)]; nlinarith [sq_nonneg ‖x‖]
  have hu_lip {x y : (ℝ ∙ u₀)ᗮ} (hx : x ∈ ball (0 : (ℝ ∙ u₀)ᗮ) (r₀ / 4))
      (hy : y ∈ ball (0 : (ℝ ∙ u₀)ᗮ) (r₀ / 4)) : ‖u_E x - u_E y‖ ≤ L_u * ‖x - y‖ := by
    have hgx : 0 < ‖g_E x‖ := lt_of_lt_of_le (by positivity) (hg_norm hx)
    have hgy : 0 < ‖g_E y‖ := lt_of_lt_of_le (by positivity) (hg_norm hy)
    have hdiff : u_E x - u_E y =
        ‖g_E x‖⁻¹ • (g_E x - g_E y) + (‖g_E x‖⁻¹ - ‖g_E y‖⁻¹) • g_E y := by dsimp [u_E]; module
    have h1 : ‖‖g_E x‖⁻¹ • (g_E x - g_E y)‖ ≤ (2 / r₀) * ‖g_E x - g_E y‖ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hgx.le)]
      exact mul_le_mul_of_nonneg_right
        ((inv_le_comm₀ hgx (by positivity)).mpr (by rw [inv_div]; exact hg_norm hx)) (norm_nonneg _)
    have h2 : ‖(‖g_E x‖⁻¹ - ‖g_E y‖⁻¹) • g_E y‖ ≤ (2 / r₀) * ‖g_E x - g_E y‖ := by
      rw [norm_smul, Real.norm_eq_abs, show (|‖g_E x‖⁻¹ - ‖g_E y‖⁻¹| : ℝ) * ‖g_E y‖ =
          |‖g_E y‖ - ‖g_E x‖| / ‖g_E x‖ by
        rw [show ‖g_E x‖⁻¹ - ‖g_E y‖⁻¹ = (‖g_E y‖ - ‖g_E x‖) / (‖g_E x‖ * ‖g_E y‖) by
            field_simp [hgx.ne', hgy.ne'], abs_div, abs_of_pos (mul_pos hgx hgy)]
        field_simp [hgx.ne', hgy.ne']]
      calc |‖g_E y‖ - ‖g_E x‖| / ‖g_E x‖ ≤ ‖g_E y - g_E x‖ / (r₀ / 2) :=
            div_le_div₀ (norm_nonneg _) (abs_norm_sub_norm_le _ _) (by positivity) (hg_norm hx)
        _ = (2 / r₀) * ‖g_E x - g_E y‖ := by rw [norm_sub_rev]; ring
    calc ‖u_E x - u_E y‖ ≤ _ := hdiff ▸ norm_add_le _ _
      _ ≤ (2 / r₀) * ‖g_E x - g_E y‖ + (2 / r₀) * ‖g_E x - g_E y‖ := add_le_add h1 h2
      _ = (4 / r₀) * ‖g_E x - g_E y‖ := by ring
      _ ≤ L_u * ‖x - y‖ := by
          dsimp [L_u]; rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hg_lip x y) (by positivity)
  have hΨ_lip : LipschitzOnWith K_lip Ψ
      {z | (ℝ ∙ u₀)ᗮ.orthogonalProjectionOnto z ∈ ball 0 (r₀ / 4) ∧ ⟪u₀, z⟫ ∈ Ioo 0 1} :=
    LipschitzOnWith.of_dist_le_mul fun z₁ hz₁ z₂ hz₂ ↦ by
    rw [dist_eq_norm, dist_eq_norm]
    have hdiff : Ψ z₁ - Ψ z₂ =
        (⟪u₀, z₁⟫ - ⟪u₀, z₂⟫) • u_E ((ℝ ∙ u₀)ᗮ.orthogonalProjectionOnto z₁) +
          ⟪u₀, z₂⟫ • (u_E ((ℝ ∙ u₀)ᗮ.orthogonalProjectionOnto z₁) -
            u_E ((ℝ ∙ u₀)ᗮ.orthogonalProjectionOnto z₂)) := by dsimp [Ψ]; module
    have hu1 : ‖u_E ((ℝ ∙ u₀)ᗮ.orthogonalProjectionOnto z₁)‖ = 1 := by
      have hg1 := lt_of_lt_of_le (by positivity) (hg_norm hz₁.1)
      dsimp [u_E]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hg1.le),
        inv_mul_cancel₀ hg1.ne']
    have hinn : |⟪u₀, z₁⟫ - ⟪u₀, z₂⟫| ≤ ‖z₁ - z₂‖ := by
      rw [← inner_sub_right]
      exact (abs_real_inner_le_norm u₀ (z₁ - z₂)).trans_eq (by rw [hu₀, one_mul])
    have hproj : ‖(ℝ ∙ u₀)ᗮ.orthogonalProjectionOnto z₁ - (ℝ ∙ u₀)ᗮ.orthogonalProjectionOnto z₂‖ ≤
        ‖z₁ - z₂‖ := by
      rw [← map_sub, ← Submodule.norm_coe, Submodule.coe_orthogonalProjectionOnto_apply]
      exact (ℝ ∙ u₀)ᗮ.norm_starProjection_apply_le (z₁ - z₂)
    calc ‖Ψ z₁ - Ψ z₂‖ ≤ _ := hdiff ▸ norm_add_le _ _
      _ ≤ ‖z₁ - z₂‖ + L_u * ‖z₁ - z₂‖ := by
          refine add_le_add (by rw [norm_smul, hu1, mul_one, Real.norm_eq_abs]; exact hinn) ?_
          rw [norm_smul, Real.norm_of_nonneg hz₂.2.1.le]
          calc ⟪u₀, z₂⟫ * ‖u_E _ - u_E _‖ ≤ 1 * (L_u * ‖_ - _‖) :=
                mul_le_mul hz₂.2.2.le (hu_lip hz₁.1 hz₂.1) (norm_nonneg _) zero_le_one
            _ ≤ L_u * ‖z₁ - z₂‖ := by rw [one_mul]; exact mul_le_mul_of_nonneg_left hproj hL_u0
      _ = (K_lip : ℝ) * ‖z₁ - z₂‖ := by change _ = (1 + L_u) * _; ring
  refine ⟨(n : ℝ) * (K_lip : ℝ) ^ n,
    mul_pos (Nat.cast_pos.mpr hn_pos) (pow_pos (by change 0 < 1 + L_u; linarith) _),
    fun S_sph W hS_meas hW_meas hW_sub hS_sub hS_map ↦ ?_⟩
  let A_W : Set E := {z | (ℝ ∙ u₀)ᗮ.orthogonalProjectionOnto z ∈ W ∧ ⟪u₀, z⟫ ∈ Ioo 0 1}
  have hcone_sub : Ioo (0 : ℝ) 1 • ((↑) '' S_sph : Set E) ⊆ Ψ '' A_W := by
    rintro y ⟨t, ht, _, ⟨u, huS, rfl⟩, rfl⟩
    have huV := hS_sub huS
    have hch := chartFn_eq_neg_inner hK_conv hK_closed hr₀ hball hK_bdd hu₀ u.2 huV.1 huV.2
    set x := (ℝ ∙ u₀)ᗮ.orthogonalProjectionOnto (radialRadius K (u : E) • (u : E))
    have hg_eq : g_E x = radialRadius K (u : E) • (u : E) := by
      dsimp [g_E]; rw [hF_eq (mem_ball_zero_iff.mpr (by linarith [mem_ball_zero_iff.mp hch.1]))]
      exact hch.2.2
    have hu_eq : u_E x = (u : E) := by
      have hρ_pos := lt_of_lt_of_le hr₀ (radialRadius_bounds hr₀ hball hK_bdd u.2).1
      dsimp [u_E]; rw [hg_eq, norm_smul, norm_eq_of_mem_sphere u, mul_one,
        Real.norm_of_nonneg hρ_pos.le, smul_smul, inv_mul_cancel₀ hρ_pos.ne', one_smul]
    refine ⟨(x : E) + t • u₀, ⟨(proj_coe_add_smul x t).symm ▸ hS_map u huS,
      (inner_coe_add_smul hu₀ x t).symm ▸ ht⟩, ?_⟩
    dsimp [Ψ]; rw [proj_coe_add_smul, inner_coe_add_smul hu₀, hu_eq]
  have hAW_vol : volume A_W = volume W := by
    have hAW_meas : MeasurableSet A_W :=
      (hW_meas.preimage (ℝ ∙ u₀)ᗮ.orthogonalProjectionOnto.continuous.measurable).inter
        (measurableSet_Ioo.preimage (continuous_const.inner continuous_id).measurable)
    rw [← (TauCeti.measurePreserving_orthogonalLineEquiv u₀ hu₀).measure_preimage
      hAW_meas.nullMeasurableSet,
      show TauCeti.orthogonalLineEquiv u₀ hu₀ ⁻¹' A_W = W ×ˢ Ioo (0 : ℝ) 1 by
        ext ⟨x, t⟩; simp [A_W, proj_coe_add_smul, inner_coe_add_smul hu₀],
      Measure.prod_prod, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one, mul_one]
  have hW_fin : volume W ≠ ⊤ := ne_top_of_le_ne_top measure_ball_ne_top (measure_mono hW_sub)
  have h_enn :
      volume (Ioo (0 : ℝ) 1 • ((↑) '' S_sph : Set E)) ≤ ((K_lip : ℝ≥0∞) ^ n) * volume W :=
    calc volume (Ioo (0 : ℝ) 1 • ((↑) '' S_sph : Set E)) ≤ volume (Ψ '' A_W) :=
          measure_mono hcone_sub
      _ = μHE[n] (Ψ '' A_W) := by
          rw [show n = finrank ℝ E from rfl, InnerProductSpace.euclideanHausdorffMeasure_eq_volume]
      _ ≤ (K_lip : ℝ≥0∞) ^ n * μHE[n] A_W :=
          (hΨ_lip.mono fun z (hz : z ∈ A_W) ↦
            ⟨hW_sub hz.1, hz.2⟩).euclideanHausdorffMeasure_image_le n
      _ = (K_lip : ℝ≥0∞) ^ n * volume W := by
          rw [show n = finrank ℝ E from rfl, InnerProductSpace.euclideanHausdorffMeasure_eq_volume,
            hAW_vol]
  rw [measureReal_def, Measure.toSphere_apply' volume hS_meas, measureReal_def]
  change ((n : ℝ≥0∞) * volume (Ioo (0 : ℝ) 1 • ((↑) '' S_sph : Set E))).toReal ≤ _
  have hfin : (n : ℝ≥0∞) * ((K_lip : ℝ≥0∞) ^ n * volume W) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top n)
      (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.coe_ne_top) hW_fin)
  calc ((n : ℝ≥0∞) * volume (Ioo (0 : ℝ) 1 • ((↑) '' S_sph : Set E))).toReal
      ≤ ((n : ℝ≥0∞) * ((K_lip : ℝ≥0∞) ^ n * volume W)).toReal :=
        ENNReal.toReal_mono hfin (mul_le_mul_right h_enn (n : ℝ≥0∞))
    _ = ((n : ℝ) * (K_lip : ℝ) ^ n) * (volume W).toReal := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast,
          ENNReal.toReal_pow, ENNReal.coe_toReal, mul_assoc]

private def chartOpen (r₀ R₀ : ℝ) (u₀ : E) : Set (sphere (0 : E) 1) :=
  {u | 1 / 2 < ⟪u₀, (u : E)⟫} ∩
    {u | ‖(ℝ ∙ u₀)ᗮ.orthogonalProjectionOnto (u : E)‖ < r₀ / (4 * R₀)}

omit [FiniteDimensional ℝ E] in
private lemma isOpen_chartOpen (r₀ R₀ : ℝ) (u₀ : E) : IsOpen (chartOpen r₀ R₀ u₀) :=
  (isOpen_lt continuous_const (continuous_const.inner continuous_subtype_val)).inter
    (isOpen_lt ((ℝ ∙ u₀)ᗮ.orthogonalProjectionOnto.continuous.comp continuous_subtype_val).norm
      continuous_const)

private lemma exists_chart_cover (hdim : 2 ≤ Module.finrank ℝ E) {K : Set E} {r₀ R₀ : ℝ}
    (hr₀ : 0 < r₀) (hball : ball (0 : E) r₀ ⊆ K) (hK_bdd : K ⊆ closedBall (0 : E) R₀) :
    ∃ J : Set E, J ⊆ sphere (0 : E) 1 ∧ J.Finite ∧
      (univ : Set (sphere (0 : E) 1)) ⊆ ⋃ u₀ ∈ J, chartOpen r₀ R₀ u₀ := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (Nat.lt_of_lt_of_le (by norm_num) hdim)
  obtain ⟨u₁, hu₁⟩ := (NormedSpace.sphere_nonempty (x := (0 : E)) (r := (1 : ℝ))).mpr zero_le_one
  have hR₀ : 0 < R₀ := hr₀.trans_le <|
    (radialRadius_bounds hr₀ hball hK_bdd hu₁).1.trans (radialRadius_bounds hr₀ hball hK_bdd hu₁).2
  have hV_cov : (univ : Set (sphere (0 : E) 1)) ⊆ ⋃ u₀ ∈ sphere (0 : E) 1, chartOpen r₀ R₀ u₀ := by
    rintro u -; refine mem_biUnion u.2 ⟨?_, ?_⟩
    · rw [mem_ofPred_eq, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere u, one_pow]; norm_num
    · rw [mem_ofPred_eq, Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr
        (Submodule.le_orthogonal_orthogonal _ (Submodule.subset_span (mem_singleton (u : E)))),
        norm_zero]; positivity
  exact (isCompact_iff_isCompact_univ.mp (isCompact_sphere (0 : E) 1)).elim_finite_subcover_image
    (fun u₀ _ ↦ isOpen_chartOpen r₀ R₀ u₀) hV_cov

/-- **Schütt–Werner inner-ball radius tail bound on the unit sphere**: for a compact convex body
`K` containing `ball 0 r₀` and contained in `closedBall 0 R₀` (`0 < r₀`) in dimension `≥ 2`, the
spherical measure of boundary directions with inner-ball radius `< t` is `O(t)`. -/
theorem toSphere_real_innerBallRadius_lt_le [MeasurableSpace E] [BorelSpace E]
    (hdim : 2 ≤ Module.finrank ℝ E) {K : Set E} (hK_conv : Convex ℝ K) (hK_closed : IsClosed K)
    {r₀ R₀ : ℝ} (hr₀ : 0 < r₀) (hball : ball (0 : E) r₀ ⊆ K) (hK_bdd : K ⊆ closedBall (0 : E) R₀) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∀ t : ℝ, 0 < t → t ≤ δ →
      volume.toSphere.real
          {u : sphere (0 : E) 1 | innerBallRadius K (radialRadius K u • (u : E)) < t} ≤ C * t := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (Nat.lt_of_lt_of_le (by norm_num) hdim)
  obtain ⟨J, hJ_sub, hJ_fin, hJ_cov⟩ := exists_chart_cover hdim hr₀ hball hK_bdd
  have : Fintype J := hJ_fin.fintype
  have h_each (u₀ : E) (hu₀ : u₀ ∈ sphere (0 : E) 1) :
      ∃ C₀ > 0, ∀ {t : ℝ}, 0 < t → 4 * t ≤ r₀ / 4 →
        volume.toSphere.real (chartOpen r₀ R₀ u₀ ∩
          {u : sphere (0 : E) 1 | innerBallRadius K (radialRadius K u • (u : E)) < t}) ≤
          C₀ * t := by
    have hu₀_norm : ‖u₀‖ = 1 := mem_sphere_zero_iff_norm.mp hu₀
    have hH_nontriv : Nontrivial (ℝ ∙ u₀)ᗮ := by
      have hadd := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ u₀)
      rw [finrank_span_singleton (fun h ↦ by simp [h] at hu₀_norm)] at hadd
      exact Module.nontrivial_of_finrank_pos (by linarith)
    obtain ⟨F, hF_conv, hF_lip, hF_eq⟩ :=
      exists_chartExt hK_conv hK_closed hr₀ hball hK_bdd hu₀_norm
    obtain ⟨C_sw, hC_sw_pos, hSW⟩ :=
      schutt_werner_convex_tail_bound hF_conv hF_lip (by positivity : 0 < r₀ / 4)
    obtain ⟨L_tr, hL_tr_pos, hTr⟩ :=
      chart_cone_transfer hK_conv hK_closed hr₀ hball hK_bdd hu₀_norm hF_lip hF_eq
    refine ⟨L_tr * C_sw, mul_pos hL_tr_pos hC_sw_pos, fun {t} ht h4t ↦ ?_⟩
    let S_sph : Set (sphere (0 : E) 1) :=
      chartOpen r₀ R₀ u₀ ∩ {u | innerBallRadius K (radialRadius K u • (u : E)) < t}
    have hS_sph_meas : MeasurableSet S_sph := (isOpen_chartOpen r₀ R₀ u₀).measurableSet.inter <| by
      have hK_comp := isCompact_of_isClosed_isBounded hK_closed (isBounded_closedBall.subset hK_bdd)
      have h_eq : {u : sphere (0 : E) 1 | innerBallRadius K (radialRadius K u • (u : E)) < t} =
          ((fun u : sphere (0 : E) 1 ↦ radialRadius K u • (u : E)) ⁻¹'
            {x : E | t ≤ innerBallRadius K x})ᶜ := by ext u; simp [not_le]
      rw [h_eq]
      exact ((isClosed_setOf_le_innerBallRadius hK_comp t).preimage
        (continuous_radial_bdry hK_conv hK_closed hr₀ hball hK_bdd)).measurableSet.compl
    let proj : sphere (0 : E) 1 → (ℝ ∙ u₀)ᗮ := fun u ↦
      (ℝ ∙ u₀)ᗮ.orthogonalProjectionOnto (radialRadius K u • (u : E))
    let S_H : Set (ℝ ∙ u₀)ᗮ := proj '' S_sph
    have hS_H_sub : S_H ⊆ ball 0 (r₀ / 4) := by
      rintro x ⟨u, hu, rfl⟩
      exact (chartFn_eq_neg_inner hK_conv hK_closed hr₀ hball hK_bdd hu₀_norm u.2 hu.1.1 hu.1.2).1
    have hS_H_hyp : ∀ x₀ ∈ S_H, ∃ x₁ y₀ y₁ : (ℝ ∙ u₀)ᗮ,
        (∀ z, F x₀ + ⟪y₀, z - x₀⟫ ≤ F z) ∧ (∀ z, F x₁ + ⟪y₁, z - x₁⟫ ≤ F z) ∧
        0 < ‖x₁ - x₀‖ ∧ ‖x₁ - x₀‖ < 2 * t ∧ (1 / (2 * t)) * ‖x₁ - x₀‖ ^ 2 ≤ ⟪y₁ - y₀, x₁ - x₀⟫ := by
      rintro x₀ ⟨u, hu, rfl⟩
      have hch := chartFn_eq_neg_inner hK_conv hK_closed hr₀ hball hK_bdd hu₀_norm u.2 hu.1.1 hu.1.2
      have hF_x₀ : F (proj u) = chartFn K u₀ (proj u) :=
        hF_eq (mem_ball_zero_iff.mpr (by linarith [mem_ball_zero_iff.mp hch.1]))
      have hp_eq : ((proj u : (ℝ ∙ u₀)ᗮ) : E) - F (proj u) • u₀ = radialRadius K u • (u : E) := by
        rw [hF_x₀]; exact hch.2.2
      exact chartExt_innerBallRadius_lt_subgrad hK_conv hK_closed hr₀ hball hK_bdd hu₀_norm
        hF_eq hF_conv ht h4t hch.1 (hp_eq.symm ▸ hu.2)
    obtain ⟨W, hW_meas, hW_sup, hW_fin, hW_vol⟩ := hSW ht h4t S_H hS_H_sub hS_H_hyp
    have h_tr := hTr S_sph (W ∩ ball 0 (r₀ / 4)) hS_sph_meas (hW_meas.inter measurableSet_ball)
      inter_subset_right (fun u hu ↦ ⟨hu.1.1, hu.1.2⟩)
      (fun u hu ↦ ⟨hW_sup ⟨u, hu, rfl⟩, hS_H_sub ⟨u, hu, rfl⟩⟩)
    calc volume.toSphere.real S_sph ≤ L_tr * volume.real (W ∩ ball 0 (r₀ / 4)) := h_tr
      _ ≤ L_tr * volume.real W :=
          mul_le_mul_of_nonneg_left (measureReal_mono inter_subset_left hW_fin) hL_tr_pos.le
      _ ≤ (L_tr * C_sw) * t := by nlinarith [hL_tr_pos]
  choose C_fn hC_pos hC_bound using fun u₀ : J ↦ h_each u₀.1 (hJ_sub u₀.2)
  have hsum_nn : 0 ≤ ∑ u₀ : J, C_fn u₀ := Finset.sum_nonneg fun u₀ _ ↦ (hC_pos u₀).le
  refine ⟨1 + ∑ u₀ : J, C_fn u₀, r₀ / 16, by linarith, by positivity, fun t ht ht_le ↦ ?_⟩
  let S_all : Set (sphere (0 : E) 1) := {u | innerBallRadius K (radialRadius K u • (u : E)) < t}
  have hS_sub_cov : S_all ⊆ ⋃ u₀ : J, (chartOpen r₀ R₀ u₀.1 ∩ S_all) := fun u hu ↦ by
    obtain ⟨u₀, hu₀J, huV⟩ := mem_iUnion₂.mp (hJ_cov (mem_univ u))
    exact mem_iUnion.mpr ⟨⟨u₀, hu₀J⟩, huV, hu⟩
  calc volume.toSphere.real S_all
      ≤ volume.toSphere.real (⋃ u₀ : J, (chartOpen r₀ R₀ u₀.1 ∩ S_all)) :=
        measureReal_mono hS_sub_cov (measure_ne_top volume.toSphere _)
    _ ≤ ∑ u₀ : J, volume.toSphere.real (chartOpen r₀ R₀ u₀.1 ∩ S_all) :=
        measureReal_iUnion_fintype_le _
    _ ≤ ∑ u₀ : J, C_fn u₀ * t := Finset.sum_le_sum fun u₀ _ ↦ hC_bound u₀ ht (by linarith)
    _ = (∑ u₀ : J, C_fn u₀) * t := (Finset.sum_mul _ _ _).symm
    _ ≤ (1 + ∑ u₀ : J, C_fn u₀) * t := by gcongr; linarith

/-- Almost-everywhere positivity and spherical integrability of
`innerBallRadius K (radialRadius K u • u) ^ (-((n - 1) / (n + 1)))` on `sphere (0 : E) 1`. -/
theorem integrable_innerBallRadius_rpow [MeasurableSpace E] [BorelSpace E]
    (hdim : 2 ≤ Module.finrank ℝ E) {K : Set E} (hK_conv : Convex ℝ K) (hK_closed : IsClosed K)
    {r₀ R₀ : ℝ} (hr₀ : 0 < r₀) (hball : ball (0 : E) r₀ ⊆ K) (hK_bdd : K ⊆ closedBall (0 : E) R₀) :
    (∀ᵐ u : sphere (0 : E) 1 ∂volume.toSphere,
        0 < innerBallRadius K (radialRadius K u • (u : E))) ∧
      Integrable (fun u : sphere (0 : E) 1 ↦
        (innerBallRadius K (radialRadius K u • (u : E))) ^
          (-(((Module.finrank ℝ E : ℝ) - 1) / ((Module.finrank ℝ E : ℝ) + 1))))
        volume.toSphere := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (Nat.lt_of_lt_of_le (by norm_num) hdim)
  obtain ⟨C, δ, hC_pos, hδ_pos, htail⟩ :=
    toSphere_real_innerBallRadius_lt_le hdim hK_conv hK_closed hr₀ hball hK_bdd
  have hK_comp := isCompact_of_isClosed_isBounded hK_closed (isBounded_closedBall.subset hK_bdd)
  have hr_meas : Measurable (fun u : sphere (0 : E) 1 ↦
      innerBallRadius K (radialRadius K u • (u : E))) := measurable_of_Ici fun t ↦
    ((isClosed_setOf_le_innerBallRadius hK_comp t).preimage
      (continuous_radial_bdry hK_conv hK_closed hr₀ hball hK_bdd)).measurableSet
  have hae_pos : ∀ᵐ u : sphere (0 : E) 1 ∂volume.toSphere,
      0 < innerBallRadius K (radialRadius K u • (u : E)) := by
    have h0 : volume.toSphere {u : sphere (0 : E) 1 |
        innerBallRadius K (radialRadius K u • (u : E)) = 0} = 0 := by
      rw [← measureReal_eq_zero_iff (measure_ne_top volume.toSphere _)]
      refine le_antisymm ?_ measureReal_nonneg
      have hlim : Tendsto (fun k : ℕ ↦ C * (δ / ((k : ℝ) + 1))) atTop (𝓝 0) := by
        simpa only [mul_zero, zero_div] using tendsto_const_nhds.mul (tendsto_const_nhds.div_atTop
          ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds))
      exact le_of_tendsto_of_tendsto' tendsto_const_nhds hlim fun k ↦ by
        have hsub : {u : sphere (0 : E) 1 | innerBallRadius K (radialRadius K u • (u : E)) = 0} ⊆
            {u : sphere (0 : E) 1 |
              innerBallRadius K (radialRadius K u • (u : E)) < δ / ((k : ℝ) + 1)} :=
          fun u hu ↦ by rw [mem_ofPred_eq] at hu ⊢; rw [hu]; positivity
        exact (measureReal_mono hsub (measure_ne_top volume.toSphere _)).trans
          (htail (δ / ((k : ℝ) + 1)) (by positivity) (div_le_self hδ_pos.le (by linarith)))
    exact ae_iff.mpr <| measure_mono_null (fun u hu ↦
      le_antisymm (not_lt.mp hu) (innerBallRadius_nonneg _ _)) h0
  let n : ℕ := Module.finrank ℝ E; let p : ℝ := ((n : ℝ) - 1) / ((n : ℝ) + 1)
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hdim
  have hp_pos : 0 < p := div_pos (by linarith) (by linarith)
  let f : sphere (0 : E) 1 → ℝ := fun u ↦ (innerBallRadius K (radialRadius K u • (u : E)))⁻¹
  have hlayer := lintegral_rpow_eq_lintegral_meas_lt_mul volume.toSphere
    (Eventually.of_forall fun _ ↦ inv_nonneg.mpr (innerBallRadius_nonneg _ _))
    hr_meas.inv.aemeasurable hp_pos
  have hlt_top : ∫⁻ u, ENNReal.ofReal (f u ^ p) ∂volume.toSphere < ⊤ := by
    rw [hlayer]; refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
    let c₀ : ℝ := δ⁻¹; have hc₀_pos : 0 < c₀ := by positivity
    have hsplit : Ioi (0 : ℝ) ⊆ Ioo 0 c₀ ∪ Ici c₀ :=
      fun t ht ↦ (lt_or_ge t c₀).imp (fun h ↦ ⟨ht, h⟩) id
    refine lt_of_le_of_lt ((lintegral_mono_set hsplit).trans (lintegral_union_le _ _ _))
      (ENNReal.add_lt_top.mpr ⟨?_, ?_⟩)
    · let M_sph : ℝ := (volume : Measure E).toSphere.real (univ : Set (sphere (0 : E) 1))
      have hint1 : IntegrableOn (fun t : ℝ ↦ M_sph * t ^ (p - 1)) (Ioo 0 c₀) volume :=
        ((intervalIntegral.integrableOn_Ioo_rpow_iff hc₀_pos).mpr (by linarith)).const_mul M_sph
      refine lt_of_le_of_lt (setLIntegral_mono' measurableSet_Ioo fun t ht ↦ ?_)
        hint1.hasFiniteIntegral
      rw [Real.eNorm_eq_ofReal (mul_nonneg measureReal_nonneg
        (Real.rpow_nonneg (Set.mem_Ioo.mp ht).1.le _)), ENNReal.ofReal_mul measureReal_nonneg]
      gcongr; rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
      exact measure_mono (subset_univ _)
    · rw [Measure.restrict_congr_set Ioi_ae_eq_Ici.symm]
      have hp_lt1 : p < 1 := by dsimp [p]; rw [div_lt_one (by linarith)]; linarith
      have hint2 : IntegrableOn (fun t : ℝ ↦ C * t ^ (p - 2)) (Ioi c₀) volume :=
        (integrableOn_Ioi_rpow_of_lt (by linarith) hc₀_pos).const_mul C
      refine lt_of_le_of_lt (setLIntegral_mono' measurableSet_Ioi fun t ht ↦ ?_)
        hint2.hasFiniteIntegral
      have ht_pos : 0 < t := hc₀_pos.trans ht
      have hsub : {u : sphere (0 : E) 1 | t < f u} ⊆
          {u | innerBallRadius K (radialRadius K u • (u : E)) < t⁻¹} := fun u hu ↦ by
        rw [mem_ofPred_eq] at hu ⊢
        have hr_pos : 0 < innerBallRadius K (radialRadius K u • (u : E)) := by
          by_contra hle; push Not at hle
          have hr0 := le_antisymm hle (innerBallRadius_nonneg _ _)
          dsimp [f] at hu; rw [hr0, inv_zero] at hu; linarith
        exact (lt_inv_comm₀ ht_pos hr_pos).mp hu
      have h1 : volume.toSphere {u | t < f u} ≤ ENNReal.ofReal (C * t⁻¹) := by
        rw [← ENNReal.ofReal_toReal (measure_ne_top volume.toSphere _)]
        exact ENNReal.ofReal_le_ofReal ((measureReal_mono hsub (measure_ne_top _ _)).trans
          (htail t⁻¹ (inv_pos.mpr ht_pos) ((inv_le_comm₀ ht_pos hδ_pos).mpr (mem_Ioi.mp ht).le)))
      rw [Real.eNorm_eq_ofReal (mul_nonneg hC_pos.le (Real.rpow_nonneg ht_pos.le _))]
      calc volume.toSphere {u | t < f u} * ENNReal.ofReal (t ^ (p - 1))
          ≤ ENNReal.ofReal (C * t⁻¹) * ENNReal.ofReal (t ^ (p - 1)) := by gcongr
        _ = ENNReal.ofReal (C * t⁻¹ * t ^ (p - 1)) :=
            (ENNReal.ofReal_mul (mul_nonneg hC_pos.le (inv_nonneg.mpr ht_pos.le))).symm
        _ = ENNReal.ofReal (C * t ^ (p - 2)) := by
            congr 1; rw [mul_assoc, ← Real.rpow_neg_one, ← Real.rpow_add ht_pos]; ring_nf
  refine ⟨hae_pos, (hr_meas.pow_const (-p)).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]; convert hlt_top using 1
  refine lintegral_congr_ae ?_; filter_upwards [hae_pos] with u hu
  rw [Real.eNorm_eq_ofReal (Real.rpow_nonneg (innerBallRadius_nonneg _ _) _),
    Real.rpow_neg hu.le, ← Real.inv_rpow hu.le]

/-- Almost every unit direction admits a local convex-graph chart extension whose graph point
`x_u` is twice Alexandrov-differentiable with a positive-semidefinite Hessian operator `A_u`. -/
theorem ae_chart_expansion_on_sphere [MeasurableSpace E] [BorelSpace E]
    (hdim : 2 ≤ Module.finrank ℝ E) {K : Set E} (hK_conv : Convex ℝ K) (hK_closed : IsClosed K)
    {r₀ R₀ : ℝ} (hr₀ : 0 < r₀) (hball : ball (0 : E) r₀ ⊆ K) (hK_bdd : K ⊆ closedBall (0 : E) R₀) :
    ∀ᵐ u : sphere (0 : E) 1 ∂volume.toSphere,
      ∃ (u₀ : E) (_hu₀ : ‖u₀‖ = 1) (F : (ℝ ∙ u₀)ᗮ → ℝ) (g_u : (ℝ ∙ u₀)ᗮ)
        (A_u : (ℝ ∙ u₀)ᗮ →L[ℝ] (ℝ ∙ u₀)ᗮ),
        1 / 2 < ⟪u₀, (u : E)⟫ ∧
        ‖(ℝ ∙ u₀)ᗮ.orthogonalProjectionOnto (u : E)‖ < r₀ / (4 * R₀) ∧
        (let x_u := (ℝ ∙ u₀)ᗮ.orthogonalProjectionOnto (radialRadius K u • (u : E))
         x_u ∈ ball (0 : (ℝ ∙ u₀)ᗮ) (r₀ / 4) ∧
         F x_u = -⟪u₀, radialRadius K u • (u : E)⟫ ∧
         radialRadius K u • (u : E) = (x_u : E) - F x_u • u₀ ∧
         ConvexOn ℝ univ F ∧ EqOn F (chartFn K u₀) (ball (0 : (ℝ ∙ u₀)ᗮ) (r₀ / 2)) ∧
         DifferentiableAt ℝ F x_u ∧ gradient F x_u = g_u ∧ A_u.IsPositive ∧
         (fun x' ↦ F x' - F x_u - ⟪g_u, x' - x_u⟫ -
           ⟪A_u (x' - x_u), x' - x_u⟫ / 2) =o[𝓝 x_u] fun x' ↦ ‖x' - x_u‖ ^ 2) := by
  obtain ⟨J, hJ_sub, hJ_fin, hJ_cov⟩ := exists_chart_cover hdim hr₀ hball hK_bdd
  have : Fintype J := hJ_fin.fintype
  have h_each (u₀ : J) :
      ∃ (F : (ℝ ∙ (u₀ : E))ᗮ → ℝ), ConvexOn ℝ univ F ∧
        EqOn F (chartFn K u₀) (ball (0 : (ℝ ∙ (u₀ : E))ᗮ) (r₀ / 2)) ∧
        ∀ᵐ u : sphere (0 : E) 1 ∂volume.toSphere, u ∈ chartOpen r₀ R₀ (u₀ : E) →
          let x_u := (ℝ ∙ (u₀ : E))ᗮ.orthogonalProjectionOnto (radialRadius K u • (u : E))
          DifferentiableAt ℝ F x_u ∧ ∃ A_u : (ℝ ∙ (u₀ : E))ᗮ →L[ℝ] (ℝ ∙ (u₀ : E))ᗮ,
            A_u.IsPositive ∧
            (fun x' ↦ F x' - F x_u - ⟪gradient F x_u, x' - x_u⟫ -
              ⟪A_u (x' - x_u), x' - x_u⟫ / 2) =o[𝓝 x_u] fun x' ↦ ‖x' - x_u‖ ^ 2 := by
    have hu₀ : ‖(u₀ : E)‖ = 1 := mem_sphere_zero_iff_norm.mp (hJ_sub u₀.2)
    obtain ⟨F, hF_conv, hF_lip, hF_eq⟩ := exists_chartExt hK_conv hK_closed hr₀ hball hK_bdd hu₀
    obtain ⟨L_tr, _, hTr⟩ := chart_cone_transfer hK_conv hK_closed hr₀ hball hK_bdd hu₀ hF_lip hF_eq
    have hae :=
      hF_conv.ae_existsUnique_isPositive_isLittleO (μ := (volume : Measure (ℝ ∙ (u₀ : E))ᗮ))
    let N : Set (ℝ ∙ (u₀ : E))ᗮ := {x | ¬ (DifferentiableAt ℝ F x ∧
      ∃! A : (ℝ ∙ (u₀ : E))ᗮ →L[ℝ] (ℝ ∙ (u₀ : E))ᗮ, A.IsPositive ∧
        (fun x' ↦ F x' - F x - ⟪gradient F x, x' - x⟫ - ⟪A (x' - x), x' - x⟫ / 2)
          =o[𝓝 x] fun x' ↦ ‖x' - x‖ ^ 2)}
    have hN0 : volume N = 0 :=
      measure_eq_zero_iff_ae_notMem.mpr (hae.mono fun x hx hnot ↦ hnot (hx (mem_univ x)))
    let W : Set (ℝ ∙ (u₀ : E))ᗮ := toMeasurable volume N ∩ ball 0 (r₀ / 4)
    have hW0 : volume.real W = 0 := by
      rw [measureReal_def, measure_mono_null inter_subset_left
        (by rw [measure_toMeasurable]; exact hN0), ENNReal.toReal_zero]
    let proj : sphere (0 : E) 1 → (ℝ ∙ (u₀ : E))ᗮ :=
      fun u ↦ (ℝ ∙ (u₀ : E))ᗮ.orthogonalProjectionOnto (radialRadius K u • (u : E))
    let S_sph : Set (sphere (0 : E) 1) :=
      chartOpen r₀ R₀ (u₀ : E) ∩ proj ⁻¹' toMeasurable volume N
    have hS_meas : MeasurableSet S_sph := (isOpen_chartOpen r₀ R₀ (u₀ : E)).measurableSet.inter
      ((measurableSet_toMeasurable volume N).preimage
        ((ℝ ∙ (u₀ : E))ᗮ.orthogonalProjectionOnto.continuous.comp
          (continuous_radial_bdry hK_conv hK_closed hr₀ hball hK_bdd)).measurable)
    have hS_vol := hTr S_sph W hS_meas
      ((measurableSet_toMeasurable volume N).inter measurableSet_ball)
      inter_subset_right (fun u hu ↦ ⟨hu.1.1, hu.1.2⟩) fun u hu ↦
        ⟨hu.2, (chartFn_eq_neg_inner hK_conv hK_closed hr₀ hball hK_bdd hu₀ u.2 hu.1.1 hu.1.2).1⟩
    rw [hW0, mul_zero] at hS_vol
    have hS0 : volume.toSphere S_sph = 0 := by
      rw [← measureReal_eq_zero_iff (measure_ne_top volume.toSphere _)]
      exact le_antisymm hS_vol measureReal_nonneg
    refine ⟨F, hF_conv, hF_eq, ?_⟩
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hS0] with u hu huV
    have hnot : proj u ∉ N := fun hmem ↦ hu ⟨huV, subset_toMeasurable volume N hmem⟩
    dsimp [N] at hnot; push Not at hnot; obtain ⟨hd, ⟨A, hA, -⟩⟩ := hnot; exact ⟨hd, A, hA⟩
  choose F hF_conv hF_eq hF_ae using h_each
  filter_upwards [(ae_all_iff.mpr hF_ae)] with u hu
  obtain ⟨u₀, hu₀J, huV⟩ := mem_iUnion₂.mp (hJ_cov (mem_univ u))
  let j : J := ⟨u₀, hu₀J⟩
  have hu₀ : ‖(j : E)‖ = 1 := mem_sphere_zero_iff_norm.mp (hJ_sub hu₀J)
  obtain ⟨hd, A_u, hA_pos, hlo⟩ := hu j huV
  have hch := chartFn_eq_neg_inner hK_conv hK_closed hr₀ hball hK_bdd hu₀ u.2 huV.1 huV.2
  set x_u := (ℝ ∙ (j : E))ᗮ.orthogonalProjectionOnto (radialRadius K u • (u : E))
  have hx_u' : x_u ∈ ball (0 : (ℝ ∙ (j : E))ᗮ) (r₀ / 2) :=
    mem_ball_zero_iff.mpr (by linarith [mem_ball_zero_iff.mp hch.1])
  have hF_x : F j x_u = chartFn K (j : E) x_u := hF_eq j hx_u'
  refine ⟨(j : E), hu₀, F j, gradient (F j) x_u, A_u, huV.1, huV.2,
    hch.1, hF_x.trans hch.2.1, ?_, hF_conv j, hF_eq j, hd, rfl, hA_pos, hlo⟩
  rw [hF_x]; exact hch.2.2.symm

/-- Positivity of the radial directional derivative parameter
$c_u = \langle u_0, u \rangle + \langle \nabla F(x_u), \pi_{(\mathbb{R} u_0)^\perp}(u) \rangle$
at a differentiable chart point. -/
theorem good_dir_c_pos {K : Set E} (hK_conv : Convex ℝ K) (hK_closed : IsClosed K)
    {r₀ R₀ : ℝ} (hr₀ : 0 < r₀) (hball : ball (0 : E) r₀ ⊆ K) (hK_bdd : K ⊆ closedBall (0 : E) R₀)
    {u₀ : E} (hu₀ : ‖u₀‖ = 1) {F : (ℝ ∙ u₀)ᗮ → ℝ} (hF_conv : ConvexOn ℝ univ F)
    (hF_eq : EqOn F (chartFn K u₀) (ball (0 : (ℝ ∙ u₀)ᗮ) (r₀ / 2))) {u : sphere (0 : E) 1}
    (hF_x : F ((ℝ ∙ u₀)ᗮ.orthogonalProjectionOnto (radialRadius K u • (u : E))) =
      -⟪u₀, radialRadius K u • (u : E)⟫)
    (hd : DifferentiableAt ℝ F
      ((ℝ ∙ u₀)ᗮ.orthogonalProjectionOnto (radialRadius K u • (u : E)))) :
    0 < ⟪u₀, (u : E)⟫ +
      ⟪gradient F ((ℝ ∙ u₀)ᗮ.orthogonalProjectionOnto (radialRadius K u • (u : E))),
        (ℝ ∙ u₀)ᗮ.orthogonalProjectionOnto (u : E)⟫ := by
  set ρ := radialRadius K u
  have hρ_pos : 0 < ρ := lt_of_lt_of_le hr₀ (radialRadius_bounds hr₀ hball hK_bdd u.2).1
  set x_u := (ℝ ∙ u₀)ᗮ.orthogonalProjectionOnto (ρ • (u : E))
  have hx_eq : x_u = ρ • (ℝ ∙ u₀)ᗮ.orthogonalProjectionOnto (u : E) := by dsimp [x_u]; rw [map_smul]
  have hsub := hF_conv.inner_gradient_sub_le hd 0
  have hF0 : F 0 ≤ -(r₀ / 2) := by
    rw [hF_eq (mem_ball_self (by positivity))]
    exact (chartFn_bounds_and_mem hK_conv hK_closed hr₀ hball hK_bdd hu₀
      (mem_ball_self (by positivity))).1.2
  rw [zero_sub, inner_neg_right, hF_x, inner_smul_right] at hsub
  have hx2 : ⟪gradient F x_u, x_u⟫ =
      ρ * ⟪gradient F x_u, (ℝ ∙ u₀)ᗮ.orthogonalProjectionOnto (u : E)⟫ := by
    rw [hx_eq, inner_smul_right]
  exact pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) (by linarith : r₀ / 2 ≤ _)) hρ_pos.le

private lemma tendsto_chart_remainder_div_sigma {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {F : H → ℝ} {x_u g_u : H} {A_u : H →L[ℝ] H}
    (hlo : (fun x' ↦ F x' - F x_u - ⟪g_u, x' - x_u⟫ - ⟪A_u (x' - x_u), x' - x_u⟫ / 2)
      =o[𝓝 x_u] fun x' ↦ ‖x' - x_u‖ ^ 2) (u_H v : H) :
    Tendsto (fun σ : ℝ ↦
      (F (x_u + (√σ • v - σ • u_H)) - F x_u - ⟪g_u, √σ • v - σ • u_H⟫) / σ)
      (𝓝[>] 0) (𝓝 (⟪A_u v, v⟫ / 2)) := by
  let h (σ : ℝ) : H := √σ • v - σ • u_H
  have hsqrt : Tendsto Real.sqrt (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using
      (Real.continuous_sqrt.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have hid : Tendsto (fun σ : ℝ ↦ σ) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    (continuous_id.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have hxh_lim : Tendsto (fun σ : ℝ ↦ x_u + h σ) (𝓝[>] 0) (𝓝 x_u) := by
    simpa [h] using ((by fun_prop : Continuous fun σ : ℝ ↦
      x_u + h σ).continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have h_quad : Tendsto (fun σ : ℝ ↦ ⟪A_u (h σ), h σ⟫ / (2 * σ)) (𝓝[>] 0) (𝓝 (⟪A_u v, v⟫ / 2)) := by
    refine Tendsto.congr' (EventuallyEq.symm ?_) (by
      simpa using (tendsto_const_nhds.sub (hsqrt.mul
        (tendsto_const_nhds (x := (⟪A_u v, u_H⟫ + ⟪A_u u_H, v⟫) / 2)))).add
        (hid.mul (tendsto_const_nhds (x := ⟪A_u u_H, u_H⟫ / 2))))
    filter_upwards [self_mem_nhdsWithin] with σ (hσ : 0 < σ)
    dsimp [h]; simp only [map_sub, map_smul, inner_sub_left, inner_sub_right, inner_smul_left,
      inner_smul_right, RCLike.conj_to_real]
    field_simp [hσ.ne']; ring_nf; rw [Real.sq_sqrt hσ.le]; ring
  have h_norm : Tendsto (fun σ : ℝ ↦ ‖h σ‖ ^ 2 / σ) (𝓝[>] 0) (𝓝 (‖v‖ ^ 2)) := by
    refine Tendsto.congr' (EventuallyEq.symm ?_) (by
      simpa using (tendsto_const_nhds.sub ((tendsto_const_nhds (x := 2 * ⟪v, u_H⟫)).mul hsqrt)).add
        (hid.mul (tendsto_const_nhds (x := ‖u_H‖ ^ 2))))
    filter_upwards [self_mem_nhdsWithin] with σ (hσ : 0 < σ)
    dsimp [h]; rw [@norm_sub_sq_real, norm_smul, norm_smul,
      Real.norm_of_nonneg (Real.sqrt_nonneg σ), Real.norm_of_nonneg hσ.le,
      inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    field_simp [hσ.ne']; ring_nf; rw [Real.sq_sqrt hσ.le]; ring
  have h_err : Tendsto (fun σ : ℝ ↦
      (F (x_u + h σ) - F x_u - ⟪g_u, h σ⟫ - ⟪A_u (h σ), h σ⟫ / 2) / σ) (𝓝[>] 0) (𝓝 0) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    have hb := hxh_lim.eventually (hlo.bound (div_pos hε (by positivity : 0 < ‖v‖ ^ 2 + 1)))
    have hn := h_norm.eventually (gt_mem_nhds (by linarith : ‖v‖ ^ 2 < ‖v‖ ^ 2 + 1))
    filter_upwards [self_mem_nhdsWithin, hb, hn] with σ (hσ : 0 < σ) hbσ hnσ
    simp only [add_sub_cancel_left, Real.norm_eq_abs, Real.dist_eq, sub_zero, abs_div,
      abs_of_pos hσ, abs_pow, sq_abs] at hbσ hnσ ⊢
    rw [div_lt_iff₀ hσ]
    calc |F (x_u + h σ) - F x_u - ⟪g_u, h σ⟫ - ⟪A_u (h σ), h σ⟫ / 2|
        ≤ (ε / (‖v‖ ^ 2 + 1)) * ‖h σ‖ ^ 2 := hbσ
      _ < (ε / (‖v‖ ^ 2 + 1)) * ((‖v‖ ^ 2 + 1) * σ) := by gcongr; rwa [← div_lt_iff₀ hσ]
      _ = ε * σ := by field_simp [(by positivity : ‖v‖ ^ 2 + 1 ≠ 0)]
  refine Tendsto.congr' (EventuallyEq.symm ?_) (by simpa using h_err.add h_quad)
  filter_upwards [self_mem_nhdsWithin] with σ (hσ : 0 < σ); field_simp [hσ.ne']; ring

omit [FiniteDimensional ℝ E] in
/-- Pointwise asymptotic membership characterization for the parabolically rescaled overlap
section as $\sigma \to 0^+$ at a second-order Alexandrov-differentiable boundary point. -/
theorem mem_chartSection_eventually_iff {K : Set E} (hK_conv : Convex ℝ K) (hK_closed : IsClosed K)
    {r₀ R₀ : ℝ} (hr₀ : 0 < r₀) (hball : ball (0 : E) r₀ ⊆ K) (hK_bdd : K ⊆ closedBall (0 : E) R₀)
    {u₀ : E} (hu₀ : ‖u₀‖ = 1) {F : (ℝ ∙ u₀)ᗮ → ℝ}
    (hF_eq : EqOn F (chartFn K u₀) (ball (0 : (ℝ ∙ u₀)ᗮ) (r₀ / 2)))
    {u : sphere (0 : E) 1} {g_u : (ℝ ∙ u₀)ᗮ} {A_u : (ℝ ∙ u₀)ᗮ →L[ℝ] (ℝ ∙ u₀)ᗮ}
    (hx_u : (ℝ ∙ u₀)ᗮ.orthogonalProjectionOnto (radialRadius K u • (u : E)) ∈
      ball (0 : (ℝ ∙ u₀)ᗮ) (r₀ / 4))
    (hp_dec : radialRadius K u • (u : E) =
      ((ℝ ∙ u₀)ᗮ.orthogonalProjectionOnto (radialRadius K u • (u : E)) : E) -
        F ((ℝ ∙ u₀)ᗮ.orthogonalProjectionOnto (radialRadius K u • (u : E))) • u₀)
    (hlo_o : (fun x' ↦ F x' -
        F ((ℝ ∙ u₀)ᗮ.orthogonalProjectionOnto (radialRadius K u • (u : E))) -
        ⟪g_u, x' - (ℝ ∙ u₀)ᗮ.orthogonalProjectionOnto (radialRadius K u • (u : E))⟫ -
        ⟪A_u (x' - (ℝ ∙ u₀)ᗮ.orthogonalProjectionOnto (radialRadius K u • (u : E))),
          x' - (ℝ ∙ u₀)ᗮ.orthogonalProjectionOnto (radialRadius K u • (u : E))⟫ / 2)
      =o[𝓝 ((ℝ ∙ u₀)ᗮ.orthogonalProjectionOnto (radialRadius K u • (u : E)))]
      fun x' ↦ ‖x' - (ℝ ∙ u₀)ᗮ.orthogonalProjectionOnto (radialRadius K u • (u : E))‖ ^ 2)
    (v : (ℝ ∙ u₀)ᗮ) (τ : ℝ) :
    let u_H := (ℝ ∙ u₀)ᗮ.orthogonalProjectionOnto (u : E)
    let c_u := ⟪u₀, (u : E)⟫ + ⟪g_u, u_H⟫
    let Q := ⟪A_u v, v⟫ / 2
    let E_σ := fun σ : ℝ ↦ {p : (ℝ ∙ u₀)ᗮ × ℝ |
      (radialRadius K u - σ) • (u : E) +
        (((√σ • p.1 : (ℝ ∙ u₀)ᗮ) : E) + (σ * p.2 - ⟪g_u, √σ • p.1⟫) • u₀) ∈ K ∧
      (radialRadius K u - σ) • (u : E) -
        (((√σ • p.1 : (ℝ ∙ u₀)ᗮ) : E) + (σ * p.2 - ⟪g_u, √σ • p.1⟫) • u₀) ∈ K}
    (|τ| < c_u - Q → ∀ᶠ σ in 𝓝[>] 0, (v, τ) ∈ E_σ σ) ∧
      (c_u - Q < |τ| → ∀ᶠ σ in 𝓝[>] 0, (v, τ) ∉ E_σ σ) := by
  intro u_H c_u Q E_σ
  set ρ := radialRadius K u; set x_u := (ℝ ∙ u₀)ᗮ.orthogonalProjectionOnto (ρ • (u : E))
  have hu_dec : (u : E) = (u_H : E) + ⟪u₀, (u : E)⟫ • u₀ := decomp_orthogonal_span_singleton hu₀ u
  have hF_x_le : F x_u ≤ -(r₀ / 2) := by
    rw [hF_eq (mem_ball_zero_iff.mpr (by linarith [mem_ball_zero_iff.mp hx_u]))]
    exact (chartFn_bounds_and_mem hK_conv hK_closed hr₀ hball hK_bdd hu₀
      (mem_ball_zero_iff.mpr (by linarith [mem_ball_zero_iff.mp hx_u]))).1.2
  have h_decomp (s σ : ℝ) :
      (ρ - σ) • (u : E) + s • (((√σ • v : (ℝ ∙ u₀)ᗮ) : E) + (σ * τ - ⟪g_u, √σ • v⟫) • u₀) =
      ((x_u + (√σ • (s • v) - σ • u_H) : (ℝ ∙ u₀)ᗮ) : E) -
        (F x_u + σ * ⟪u₀, (u : E)⟫ - s * (σ * τ - ⟪g_u, √σ • v⟫)) • u₀ := by
    rw [sub_smul, hp_dec]; conv_lhs => left; rhs; rw [hu_dec]
    simp only [Submodule.coe_add, Submodule.coe_sub, Submodule.coe_smul, smul_add, smul_smul]
    module
  have h_branch (s : ℝ) (hs2 : s ^ 2 = 1) :
      (∀ᶠ σ in 𝓝[>] (0 : ℝ), x_u + (√σ • (s • v) - σ • u_H) ∈ ball (0 : (ℝ ∙ u₀)ᗮ) (r₀ / 2) ∧
        F x_u + σ * ⟪u₀, (u : E)⟫ - s * (σ * τ - ⟪g_u, √σ • v⟫) ≤ r₀ / 2) ∧
      Tendsto (fun σ : ℝ ↦ (F (x_u + (√σ • (s • v) - σ • u_H)) - F x_u -
        ⟪g_u, √σ • (s • v) - σ • u_H⟫) / σ) (𝓝[>] 0) (𝓝 Q) := by
    have hlim_z : Tendsto (fun σ : ℝ ↦ √σ • (s • v) - σ • u_H) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((by fun_prop : Continuous fun σ : ℝ ↦
        √σ • (s • v) - σ • u_H).continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    have hlim_c : Tendsto (fun σ : ℝ ↦
        F x_u + σ * ⟪u₀, (u : E)⟫ - s * (σ * τ - ⟪g_u, √σ • v⟫)) (𝓝[>] 0) (𝓝 (F x_u)) := by
      simpa using ((by fun_prop : Continuous fun σ : ℝ ↦ F x_u + σ * ⟪u₀, (u : E)⟫ -
        s * (σ * τ - ⟪g_u, √σ • v⟫)).continuousAt (x := (0 : ℝ))).tendsto.mono_left
          nhdsWithin_le_nhds
    refine ⟨?_, ?_⟩
    · filter_upwards [hlim_z.eventually (ball_mem_nhds 0 (by positivity : 0 < r₀ / 4)),
        hlim_c.eventually (Iic_mem_nhds (by linarith : F x_u < r₀ / 2))] with σ h1 h2
      refine ⟨mem_ball_zero_iff.mpr ?_, h2⟩
      calc ‖x_u + (√σ • (s • v) - σ • u_H)‖ ≤ ‖x_u‖ + ‖√σ • (s • v) - σ • u_H‖ := norm_add_le _ _
        _ < r₀ / 4 + r₀ / 4 := add_lt_add (mem_ball_zero_iff.mp hx_u) (mem_ball_zero_iff.mp h1)
        _ = r₀ / 2 := by ring
    · have hQ : ⟪A_u (s • v), s • v⟫ / 2 = Q := by
        rw [map_smul, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
        calc s * (s * ⟪A_u v, v⟫) / 2 = s ^ 2 * (⟪A_u v, v⟫ / 2) := by ring
          _ = Q := by rw [hs2, one_mul]
      exact hQ ▸ tendsto_chart_remainder_div_sigma hlo_o u_H (s • v)
  have hneg_eq (σ : ℝ) : (radialRadius K u - σ) • (u : E) -
      (((√σ • v : (ℝ ∙ u₀)ᗮ) : E) + (σ * τ - ⟪g_u, √σ • v⟫) • u₀) =
      (ρ - σ) • (u : E) +
        (-1 : ℝ) • (((√σ • v : (ℝ ∙ u₀)ᗮ) : E) + (σ * τ - ⟪g_u, √σ • v⟫) • u₀) := by
    dsimp only [ρ]; module
  constructor
  · intro hlt
    have h_in (s : ℝ) (hs2 : s ^ 2 = 1) (hlt_s : Q < c_u - s * τ) :
        ∀ᶠ σ in 𝓝[>] 0, (ρ - σ) • (u : E) +
          s • (((√σ • v : (ℝ ∙ u₀)ᗮ) : E) + (σ * τ - ⟪g_u, √σ • v⟫) • u₀) ∈ K := by
      have hb := h_branch s hs2
      filter_upwards [self_mem_nhdsWithin, hb.1, hb.2.eventually (Iio_mem_nhds hlt_s)] with
        σ (hσ : 0 < σ) hsm hq
      have hF_le : F (x_u + (√σ • (s • v) - σ • u_H)) ≤
          F x_u + σ * ⟪u₀, (u : E)⟫ - s * (σ * τ - ⟪g_u, √σ • v⟫) := by
        have hdiv := (div_lt_iff₀ hσ).mp hq
        simp only [inner_sub_right, inner_smul_right, Submodule.coe_inner] at hdiv ⊢
        dsimp [c_u] at hdiv; linarith
      have hsm3 : x_u + (√σ • (s • v) - σ • u_H) ∈ ball (0 : (ℝ ∙ u₀)ᗮ) (3 * r₀ / 4) :=
        mem_ball_zero_iff.mpr (by linarith [mem_ball_zero_iff.mp hsm.1])
      rw [h_decomp s σ]
      exact (chartFn_bounds_and_mem hK_conv hK_closed hr₀ hball hK_bdd hu₀ hsm3).2.2.2 _
        ⟨(hF_eq hsm.1).symm.trans_le hF_le, hsm.2⟩
    filter_upwards [h_in 1 (by norm_num) (by linarith [(abs_lt.mp hlt).2]),
      h_in (-1) (by norm_num) (by linarith [(abs_lt.mp hlt).1])] with σ hσ1 hσ2
    exact ⟨by simpa using hσ1, (hneg_eq σ).symm ▸ hσ2⟩
  · intro hgt
    let s : ℝ := if 0 ≤ τ then 1 else -1
    have hs2 : s ^ 2 = 1 := by dsimp [s]; split_ifs <;> norm_num
    have hst : s * τ = |τ| := by
      by_cases h : 0 ≤ τ
      · simp [s, h, abs_of_nonneg h]
      · simp [s, h, abs_of_neg (not_le.mp h)]
    have hb := h_branch s hs2
    filter_upwards [self_mem_nhdsWithin, hb.1,
      hb.2.eventually (Ioi_mem_nhds (by linarith : c_u - s * τ < Q))] with
      σ (hσ : 0 < σ) hsm hq hmem
    have hmem_s : (ρ - σ) • (u : E) +
        s • (((√σ • v : (ℝ ∙ u₀)ᗮ) : E) + (σ * τ - ⟪g_u, √σ • v⟫) • u₀) ∈ K := by
      dsimp [s]; split_ifs
      · simpa [ρ] using hmem.1
      · exact (hneg_eq σ) ▸ hmem.2
    rw [h_decomp s σ] at hmem_s
    have hle : F (x_u + (√σ • (s • v) - σ • u_H)) ≤
        F x_u + σ * ⟪u₀, (u : E)⟫ - s * (σ * τ - ⟪g_u, √σ • v⟫) := by
      rw [hF_eq hsm.1]; exact chartFn_le_of_mem hK_bdd hu₀ hmem_s
    have hdiv := (lt_div_iff₀ hσ).mp hq
    simp only [inner_sub_right, inner_smul_right, Submodule.coe_inner] at hdiv hle
    dsimp [c_u] at hdiv; linarith

end ChartAndSphereTail

end Convex
