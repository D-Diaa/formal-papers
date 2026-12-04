module

public import PaperLib.Combinatorics.Tiling.Lozenge.KasteleynCorrelation
public import PaperLib.Combinatorics.Tiling.Lozenge.SurfaceTension
public import PaperLib.Meta.Megatheorem
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import PaperLib.Combinatorics.Tiling.Lozenge.VariationalPrinciple
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrability.Log
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lozenge Variational Principle, Kenyon–Okounkov Regularity, and Polygonal Arctic Pillars

This module provides the continuum polygon domain carrier `LozengePolygon`, unmarked theorems
proved under standard Lean axioms (strict positivity of liquid surface tension, the frozen-plane
base case, and the full Cohn–Kenyon–Propp / De Silva–Savin unique variational entropy maximizer
theorem), and the remaining atomic peer-reviewed megatheorem pillars for lozenge-tiling limit
shapes:

1. **Standard-Lean-axioms theorems**:
   - `lozengeSurfaceTension_barycenter_pos`: proves `0 < lozengeSurfaceTension (2 / 3, -1 / 3)` via
     the exact first-derivative monotonicity along `s ↦ (s, -1 / 3)` on `[1 / 3, 2 / 3]`.
   - `unique_admissible_and_maximizer_unitSquare_typeI`: proves that on the open unit square
     `(0, 1) ×ˢ (0, 1)` with type-I frozen affine boundary data `u ↦ u.1 + c`, every admissible
     extension agrees identically with `u ↦ u.1 + c` on `[0, 1] ×ˢ [0, 1]` and is the unique
     maximizer of `lozengeEntropy` (with zero entropy and empty liquid region).
   - `cohn_kenyon_propp_unique_entropy_maximizer` (Cohn–Kenyon–Propp 2001 *J. Amer. Math. Soc.*
     Sec. 2; De Silva–Savin 2010 *Duke Math. J.* Prop. 4.5): proved under standard Lean axioms via
     `PaperLib.Combinatorics.Tiling.Lozenge.exists_unique_entropy_maximizer`.
2. **Polygonal domain carrier (`LozengePolygon`), natural boundary slopes, and mesh convergence**:
   - `HasCyclicLozengeEdgeSlope`: simply connected bounded open polygon formed by `3 * d`
     (`1 ≤ d`) counterclockwise segments cycling through slopes `0`, `1`, and `∞`.
   - `HasPolygonEdgeBoundarySlope`: natural frozen (extremal-slope) boundary-height condition along
     the `3 * d` boundary segments (`h u - h v = u.1 - v.1` on horizontal edges and `h u = h v` on
     unit-slope and vertical edges).
   - `ConvergesToContinuumDomain`: discrete domain and boundary-height convergence (`n⁻¹ R_n ⊆ R`,
     `Hausdorff/infDist → 0`, `n⁻¹ h_n(n v_n) → h(v)`).
3. **Published megatheorem pillars** (each atomic with `< 8` top-level `∧` clauses) and deductive
   `@[megatheorem_corollary]`:
   - `kenyon_okounkov_liquid_analytic_euler_lagrange` (Kenyon–Okounkov 2007 *Acta Math.* Thm. 1 &
     Cor. 1; De Silva–Savin 2010 *Duke Math. J.* Thm. 1.2) + deductive `@[megatheorem_corollary]`
     `kenyon_okounkov_complex_burgers` proved via `hasComplexBurgers_iff_eulerLagrange` and
     `characteristicMap_injOn`.
   - `astala_duse_prause_zhong_polygonal_arctic_and_obstacles` (Astala–Duse–Prause–Zhong 2026
     *Comm. Pure Appl. Math.* Thms. 6.13, 7.5 & 8.2; Kenyon–Okounkov 2007 *Acta Math.* Thm. 2)
     under `HasPolygonEdgeBoundarySlope`.

## Main declarations

- `PaperLib.Combinatorics.LozengeTiling.LozengePolygon`,
  `PaperLib.Combinatorics.LozengeTiling.HasPolygonEdgeBoundarySlope`,
  `PaperLib.Combinatorics.LozengeTiling.ConvergesToContinuumDomain`,
  `PaperLib.Combinatorics.LozengeTiling.liquidRegionOf`,
  `PaperLib.Combinatorics.LozengeTiling.HasLozengeEulerLagrange`,
  `PaperLib.Combinatorics.LozengeTiling.variationalMaximizer`: polygonal domains, natural frozen
  boundary slopes, discrete-to-continuum domain convergence, liquid region, Euler–Lagrange
  criticality, and canonical variational maximizer.

- `PaperLib.Combinatorics.LozengeTiling.lozengeSurfaceTension_barycenter_pos`,
  `PaperLib.Combinatorics.LozengeTiling.unique_admissible_and_maximizer_unitSquare_typeI`,
  `PaperLib.Combinatorics.LozengeTiling.cohn_kenyon_propp_unique_entropy_maximizer`: unmarked
  theorems under standard Lean axioms.
- `PaperLib.Combinatorics.LozengeTiling.kenyon_okounkov_liquid_analytic_euler_lagrange`,
  `PaperLib.Combinatorics.LozengeTiling.kenyon_okounkov_complex_burgers`,
  `PaperLib.Combinatorics.LozengeTiling.astala_duse_prause_zhong_polygonal_arctic_and_obstacles`:
  published complex-Burgers and polygonal arctic-boundary pillars.

## References

- H. Cohn, R. Kenyon, and J. Propp, *A variational principle for domino tilings*, J. Amer. Math.
  Soc. 14 (2001), no. 2, 297–346, Section 2.
- D. De Silva and O. Savin, *Minimizers of certain integrals of functions with bounded gradient*,
  Duke Math. J. 151 (2010), no. 3, 487–532, Proposition 4.5 and Theorem 1.2.
- R. Kenyon and A. Okounkov, *Limit shapes and the complex Burgers equation*, Acta Math. 199
  (2007), no. 2, 263–302, Theorems 1–2 and Corollary 1.
- K. Astala, E. Duse, I. Prause, and X. Zhong, *Dimer models and conformal structures*, Comm. Pure
  Appl. Math. 79 (2026), Theorems 6.13, 7.5, and 8.2.
-/

public section

namespace PaperLib.Combinatorics.LozengeTiling

open _root_.Combinatorics.LozengeTiling Filter HyperbolicSurface MeasureTheory Real Set Topology

/-! ### 1. Standard-Lean-Axioms Positivity and Frozen Variational Base Case -/

/-- Liquid region `{u ∈ R | DifferentiableAt ℝ H u ∧ gradientPair H u ∈ liquidSlopeTriangle}`
associated with a continuum height function `H` on `R`. -/
@[expose] def liquidRegionOf (R : Set (ℝ × ℝ)) (H : (ℝ × ℝ) → ℝ) : Set (ℝ × ℝ) :=
  {u ∈ R | DifferentiableAt ℝ H u ∧ gradientPair H u ∈ liquidSlopeTriangle}

@[simp, grind =]
theorem mem_liquidRegionOf {R : Set (ℝ × ℝ)} {H : (ℝ × ℝ) → ℝ} {u : ℝ × ℝ} :
    u ∈ liquidRegionOf R H ↔
      u ∈ R ∧ DifferentiableAt ℝ H u ∧ gradientPair H u ∈ liquidSlopeTriangle := Iff.rfl

private lemma continuous_lobachevsky : Continuous lobachevsky := by
  have hint : ∀ a b : ℝ,
      IntervalIntegrable (fun t ↦ Real.log |2 * Real.sin t|) volume a b := by
    intro a b
    rw [show (fun t ↦ Real.log |2 * Real.sin t|) = fun t ↦ Real.log (2 * Real.sin t) from
      funext fun _ ↦ Real.log_abs _]
    exact (AnalyticOnNhd.mul (analyticOnNhd_const (v := (2 : ℝ)))
      Real.analyticOnNhd_sin).meromorphicOn.intervalIntegrable_log
  rw [show lobachevsky = fun θ : ℝ ↦ -∫ t in (0 : ℝ)..θ, Real.log |2 * Real.sin t| from
    funext lobachevsky_def]
  exact (intervalIntegral.continuous_primitive hint 0).neg

/-- **Strict positivity of `lozengeSurfaceTension` at the liquid barycenter `(2 / 3, -1 / 3)`**:
proved under standard Lean axioms by differentiating `s ↦ lozengeSurfaceTension (s, -1 / 3)` on
`(1 / 3, 2 / 3)` from the boundary zero at `s = 1 / 3`. -/
theorem lozengeSurfaceTension_barycenter_pos :
    ((2 / 3 : ℝ), (-1 / 3 : ℝ)) ∈ liquidSlopeTriangle ∧
      0 < lozengeSurfaceTension (2 / 3, -1 / 3) := by
  have hmem : ((2 / 3 : ℝ), (-1 / 3 : ℝ)) ∈ liquidSlopeTriangle := by
    rw [mem_liquidSlopeTriangle]
    norm_num
  refine ⟨hmem, ?_⟩
  let g : ℝ → ℝ := fun s ↦
    (Real.pi)⁻¹ *
      (lobachevsky (Real.pi * (1 - s)) + lobachevsky (-Real.pi * (-1 / 3)) +
        lobachevsky (Real.pi * (s + (-1 / 3))))
  have hg_cont : ContinuousOn g (Icc (1 / 3 : ℝ) (2 / 3)) := by
    refine Continuous.continuousOn ?_
    exact continuous_const.mul
      (((continuous_lobachevsky.comp (continuous_const.mul
          (continuous_const.sub continuous_id))).add continuous_const).add
        (continuous_lobachevsky.comp (continuous_const.mul
          (continuous_id.add continuous_const))))
  have hg_eq : ∀ s ∈ Icc (1 / 3 : ℝ) (2 / 3), lozengeSurfaceTension (s, -1 / 3) = g s := by
    intro s hs
    exact lozengeSurfaceTension_of_mem
      ⟨by linarith [hs.1], by linarith [hs.2], by norm_num, by norm_num, by linarith [hs.1]⟩
  have hg_zero : g (1 / 3) = 0 := by
    rw [← hg_eq (1 / 3) ⟨le_rfl, by norm_num⟩]
    refine lozengeSurfaceTension_eq_zero_of_boundary ⟨?_, ?_⟩
    · rw [mem_closedSlopeTriangle]; norm_num
    · rw [mem_liquidSlopeTriangle]; norm_num
  have hg_mono : StrictMonoOn g (Icc (1 / 3 : ℝ) (2 / 3)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) hg_cont fun s hs ↦ ?_
    rw [interior_Icc] at hs
    have hp_liq : (s, (-1 / 3 : ℝ)) ∈ liquidSlopeTriangle :=
      ⟨by linarith [hs.1], by linarith [hs.2], by norm_num, by norm_num, by linarith [hs.1]⟩
    have hev : (fun r : ℝ ↦ lozengeSurfaceTension (r, -1 / 3)) =ᶠ[𝓝 s] g := by
      have hnhd : Ioo (1 / 3 : ℝ) (2 / 3) ∈ 𝓝 s := isOpen_Ioo.mem_nhds hs
      filter_upwards [hnhd] with r hr
      exact hg_eq r ⟨hr.1.le, hr.2.le⟩
    have hderiv :=
      ((hasDerivAt_lozengeSurfaceTension_fst hp_liq).congr_of_eventuallyEq hev.symm).deriv
    rw [hderiv]
    have hpi : 0 < Real.pi := Real.pi_pos
    have hsin_den : 0 < Real.sin (Real.pi * (s + -1 / 3)) :=
      Real.sin_pos_of_pos_of_lt_pi (by nlinarith [hs.1]) (by nlinarith [hs.2])
    have hsin_diff : 0 < Real.sin (Real.pi * (1 - s)) - Real.sin (Real.pi * (s + -1 / 3)) := by
      have htrig := Real.sin_sub_sin (Real.pi * (1 - s)) (Real.pi * (s + -1 / 3))
      have harg1 : (Real.pi * (1 - s) - Real.pi * (s + -1 / 3)) / 2 =
          Real.pi * (2 / 3 - s) := by ring
      have harg2 : (Real.pi * (1 - s) + Real.pi * (s + -1 / 3)) / 2 =
          Real.pi / 3 := by ring
      rw [htrig, harg1, harg2]
      have hs1 : 0 < Real.sin (Real.pi * (2 / 3 - s)) :=
        Real.sin_pos_of_pos_of_lt_pi (by nlinarith [hs.2]) (by nlinarith [hs.1])
      have hc2 : 0 < Real.cos (Real.pi / 3) := by
        rw [Real.cos_pi_div_three]; norm_num
      positivity
    exact Real.log_pos ((one_lt_div hsin_den).mpr (by linarith))
  have hpos : g (1 / 3) < g (2 / 3) :=
    hg_mono ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩ (by norm_num)
  rw [hg_eq (2 / 3) ⟨by norm_num, le_rfl⟩]
  linarith [hg_zero, hpos]

/-- **Frozen base case of the Cohn–Kenyon–Propp variational principle** (proved under standard Lean
axioms): on the open unit square `R = (0, 1) ×ˢ (0, 1)` with type-I frozen affine boundary height
`h(u) = u.1 + c`, `h` itself belongs to `admissibleExtensions R h`, every `H ∈ admissibleExtensions
R h` agrees identically with `h` on `closure R = [0, 1] ×ˢ [0, 1]`, `h` is the unique maximizer of
`lozengeEntropy R` (`= 0`), and `liquidRegionOf R h = ∅`. -/
theorem unique_admissible_and_maximizer_unitSquare_typeI (c : ℝ) :
    let R : Set (ℝ × ℝ) := Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1
    let h : (ℝ × ℝ) → ℝ := fun u ↦ u.1 + c
    h ∈ admissibleExtensions R h ∧
      (∀ H ∈ admissibleExtensions R h, Set.EqOn H h (closure R)) ∧
      lozengeEntropy R h = 0 ∧
      liquidRegionOf R h = ∅ := by
  intro R h
  have hcl : closure R = Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
    dsimp only [R]
    rw [closure_prod_eq, closure_Ioo zero_ne_one]
  have hint : interior R = R := (isOpen_Ioo.prod isOpen_Ioo).interior_eq
  have hmem_h : h ∈ admissibleExtensions R h := by
    refine ⟨isAdmissibleHeight_of_asymmetricSlopeGauge R fun u v ↦ ?_, fun _ _ ↦ rfl⟩
    dsimp only [h]
    rw [asymmetricSlopeGauge_def, Prod.fst_sub, Prod.snd_sub]
    have hle : u.1 - v.1 ≤ max (u.1 - v.1) ((u.1 - v.1) - (u.2 - v.2)) := le_max_left _ _
    have hle2 : max (u.1 - v.1) ((u.1 - v.1) - (u.2 - v.2)) ≤
        max 0 (max (u.1 - v.1) ((u.1 - v.1) - (u.2 - v.2))) := le_max_right 0 _
    linarith
  have heq_all : ∀ H ∈ admissibleExtensions R h, Set.EqOn H h (closure R) := by
    intro H ⟨hAdm, hbd⟩ ⟨x, s⟩ hxs
    rw [hcl] at hxs
    rcases hxs with ⟨⟨hx0, hx1⟩, hs⟩
    have hwL_cl : ((0 : ℝ), s) ∈ closure R := by rw [hcl]; exact ⟨⟨le_rfl, zero_le_one⟩, hs⟩
    have hwR_cl : ((1 : ℝ), s) ∈ closure R := by rw [hcl]; exact ⟨⟨zero_le_one, le_rfl⟩, hs⟩
    have hwL_fr : ((0 : ℝ), s) ∈ frontier R := by
      refine ⟨hwL_cl, ?_⟩
      rw [hint]
      intro hm; exact lt_irrefl (0 : ℝ) hm.1.1
    have hwR_fr : ((1 : ℝ), s) ∈ frontier R := by
      refine ⟨hwR_cl, ?_⟩
      rw [hint]
      intro hm; exact lt_irrefl (1 : ℝ) hm.1.2
    have hxs_cl : (x, s) ∈ closure R := by rw [hcl]; exact ⟨⟨hx0, hx1⟩, hs⟩
    have hL := (abs_le.mp (hAdm.1 (x, s) hxs_cl (0, s) hwL_cl)).2
    have hR := (abs_le.mp (hAdm.1 (1, s) hwR_cl (x, s) hxs_cl)).2
    rw [hbd (0, s) hwL_fr] at hL
    rw [hbd (1, s) hwR_fr] at hR
    have hnL : triangularRealNorm ((x, s) - (0, s)) = x := by
      change triangularRealNorm (x - 0, s - s) = x
      rw [sub_zero, sub_self, triangularRealNorm_mk, abs_zero, sub_zero, abs_of_nonneg hx0,
        max_eq_left hx0, max_self]
    have hnR : triangularRealNorm ((1, s) - (x, s)) = 1 - x := by
      change triangularRealNorm (1 - x, s - s) = 1 - x
      have h1x : 0 ≤ 1 - x := by linarith
      rw [sub_self, triangularRealNorm_mk, abs_zero, sub_zero, abs_of_nonneg h1x,
        max_eq_left h1x, max_self]
    rw [hnL] at hL
    rw [hnR] at hR
    dsimp only [h] at hL hR ⊢
    linarith
  have hgrad_h : ∀ u : ℝ × ℝ, gradientPair h u = (1, 0) := by
    intro u
    have hfd : HasFDerivAt h (ContinuousLinearMap.fst ℝ ℝ ℝ) u :=
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := u)).add_const c
    rw [gradientPair_def, hfd.fderiv]
    rfl
  have hent0 : lozengeEntropy R h = 0 := by
    rw [lozengeEntropy_def]
    have h0 : lozengeSurfaceTension (1, 0) = 0 := by
      refine lozengeSurfaceTension_eq_zero_of_boundary ⟨?_, ?_⟩
      · rw [mem_closedSlopeTriangle]; norm_num
      · rw [mem_liquidSlopeTriangle]; norm_num
    simp [hgrad_h, h0]
  have hliq0 : liquidRegionOf R h = ∅ := by
    ext u
    simp [liquidRegionOf, hgrad_h, mem_liquidSlopeTriangle]
  exact ⟨hmem_h, heq_all, hent0, hliq0⟩

/-! ### 2. Polygonal Domains and Discrete-to-Continuum Mesh Convergence -/

/-- Counterclockwise axis-slope condition for edge `i` (`0`: horizontal `(±c, 0)`, `1`: unit-slope
`(±c, ±c)`, `2`: vertical `(0, ±c)` with `c ≠ 0`). -/
@[expose] def HasCyclicLozengeEdgeSlope {m : ℕ} (hm : 0 < m) (V : Fin m → ℝ × ℝ) : Prop :=
  ∀ i : Fin m,
    let d := V ⟨(i.1 + 1) % m, Nat.mod_lt _ hm⟩ - V i
    d ≠ 0 ∧
      ((i.1 % 3 = 0 → d.2 = 0) ∧
       (i.1 % 3 = 1 → d.1 = d.2) ∧
       (i.1 % 3 = 2 → d.1 = 0))

/-- A **simply connected lozenge polygon** `𝔓 ⊂ ℝ × ℝ` formed by `3 * halfSides` (`2 ≤ 3 * d`,
i.e. `1 ≤ halfSides`) counterclockwise boundary segments cycling through slopes `0`, `1`, `∞`. -/
structure LozengePolygon where
  /-- Number of slope triples `d ≥ 1` (so the polygon has `3 * halfSides` sides). -/
  halfSides : ℕ
  /-- Non-degeneracy `1 ≤ halfSides` (`3 * halfSides ≥ 3`). -/
  one_le_halfSides : 1 ≤ halfSides
  /-- Open interior region `𝔓 ⊂ ℝ × ℝ`. -/
  region : Set (ℝ × ℝ)
  /-- Openness of `region`. -/
  isOpen_region : IsOpen region
  /-- Boundedness of `region`. -/
  isBounded_region : Bornology.IsBounded region
  /-- Nonemptiness of `region`. -/
  nonempty_region : region.Nonempty
  /-- Topological simple connectivity of `region`. -/
  simplyConnected_region : SimplyConnectedSpace region
  /-- Nonemptiness of `frontier region`. -/
  nonempty_frontier : (frontier region).Nonempty
  /-- Counterclockwise corner vertices `V_0, ..., V_{3d - 1}` on `frontier region`. -/
  vertices : Fin (3 * halfSides) → ℝ × ℝ
  /-- Every corner vertex lies on `frontier region`. -/
  vertices_mem_frontier : ∀ i, vertices i ∈ frontier region
  /-- Consecutive edges cycle through nonzero segments of slopes `0`, `1`, and `∞`. -/
  cyclic_edge_slopes : HasCyclicLozengeEdgeSlope (by omega) vertices
  /-- `frontier region` equals the union of the `3 * halfSides` boundary segments. -/
  frontier_eq_union_segments :
    frontier region = ⋃ i : Fin (3 * halfSides),
      segment ℝ (vertices i) (vertices ⟨(i.1 + 1) % (3 * halfSides), Nat.mod_lt _ (by omega)⟩)

/-- Natural frozen (extremal-slope) boundary-height condition on a `LozengePolygon` `P`
(Kenyon–Okounkov 2007 Section 1.4; Astala–Duse–Prause–Zhong 2026 Section 6): `h` increases with
unit horizontal slope (`h u - h v = u.1 - v.1`) along horizontal (`0`-slope, `i % 3 = 0`) boundary
segments and is constant (`h u = h v`) along unit-slope (`i % 3 = 1`) and vertical (`∞`-slope,
`i % 3 = 2`) boundary segments. -/
@[expose] def HasPolygonEdgeBoundarySlope (P : LozengePolygon) (h : (ℝ × ℝ) → ℝ) : Prop :=
  ∀ (i : Fin (3 * P.halfSides)) (u v : ℝ × ℝ),
    let j : Fin (3 * P.halfSides) := ⟨(i.1 + 1) % (3 * P.halfSides),
      Nat.mod_lt _ (by have := P.one_le_halfSides; omega)⟩
    u ∈ segment ℝ (P.vertices i) (P.vertices j) →
    v ∈ segment ℝ (P.vertices i) (P.vertices j) →
    (i.1 % 3 = 0 → h u - h v = u.1 - v.1) ∧
    (i.1 % 3 = 1 → h u = h v) ∧
    (i.1 % 3 = 2 → h u = h v)

@[grind =]
theorem hasPolygonEdgeBoundarySlope_iff {P : LozengePolygon} {h : (ℝ × ℝ) → ℝ} :
    HasPolygonEdgeBoundarySlope P h ↔
      ∀ (i : Fin (3 * P.halfSides)) (u v : ℝ × ℝ),
        let j : Fin (3 * P.halfSides) := ⟨(i.1 + 1) % (3 * P.halfSides),
          Nat.mod_lt _ (by have := P.one_le_halfSides; omega)⟩
        u ∈ segment ℝ (P.vertices i) (P.vertices j) →
        v ∈ segment ℝ (P.vertices i) (P.vertices j) →
        (i.1 % 3 = 0 → h u - h v = u.1 - v.1) ∧
        (i.1 % 3 = 1 → h u = h v) ∧
        (i.1 % 3 = 2 → h u = h v) := Iff.rfl

/-- Discrete-to-continuum convergence of a sequence of tileable, boundary-height coherent lozenge
domains `(D n)` and compatible boundary height functions `(h_disc n)` along a filter `l` on `ℕ` to
a continuum pair `(R, h)`:
1. `(n : ℝ)⁻¹ • toShiftedReal v ∈ closure R` for all `v ∈ (D n).vertices` eventually;
2. Hausdorff boundary convergence `HausdorffDist (n⁻¹ ∂V(D_n)) (frontier R) → 0`;
3. `n⁻¹ h_disc n v_n → h v` whenever `v_n ∈ (D n).boundaryVertices` with
   `n⁻¹ toShiftedReal v_n → v ∈ frontier R`. -/
@[expose] def ConvergesToContinuumDomain (l : Filter ℕ) (D : ℕ → LozengeDomain)
    (h_disc : ℕ → (ℤ × ℤ) → ℤ) (R : Set (ℝ × ℝ)) (h : (ℝ × ℝ) → ℝ) : Prop :=
  (∀ᶠ n in l, 1 ≤ n ∧ (D n).IsTileable ∧ (D n).IsBoundaryHeightCoherent ∧
    (∀ M : DimerCovering (D n), ∃ H : (ℤ × ℤ) → ℤ,
      (D n).IsHeightCompatible M H ∧ ∀ v ∈ (D n).boundaryVertices, H v = h_disc n v) ∧
    ∀ v ∈ (D n).vertices, ((n : ℝ)⁻¹ • toShiftedReal v) ∈ closure R) ∧
  Tendsto (fun n : ℕ ↦ Metric.hausdorffDist
      ((fun v : ℤ × ℤ ↦ (n : ℝ)⁻¹ • toShiftedReal v) '' ((D n).boundaryVertices : Set (ℤ × ℤ)))
      (frontier R)) l (𝓝 0) ∧
  ∀ (v : ℝ × ℝ), v ∈ frontier R → ∀ (v_seq : ℕ → ℤ × ℤ),
    (∀ᶠ n in l, v_seq n ∈ (D n).boundaryVertices) →
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • toShiftedReal (v_seq n)) l (𝓝 v) →
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * (h_disc n (v_seq n) : ℝ)) l (𝓝 (h v))

/-- Euler–Lagrange + curl-free PDE criticality of a smooth height function `H` on an open liquid
set `L ⊆ ℝ × ℝ`. -/
@[expose] def HasLozengeEulerLagrange (H : (ℝ × ℝ) → ℝ) (L : Set (ℝ × ℝ)) : Prop :=
  ∀ u ∈ L, DifferentiableAt ℝ (gradientPair H) u ∧
    gradientPair H u ∈ liquidSlopeTriangle ∧
    fderiv ℝ (Prod.fst ∘ gradientPair H) u (0, 1) =
      fderiv ℝ (Prod.snd ∘ gradientPair H) u (1, 0) ∧
    fderiv ℝ (fun v ↦ deriv (fun s ↦ lozengeSurfaceTension (s, (gradientPair H v).2))
        (gradientPair H v).1) u (1, 0) +
      fderiv ℝ (fun v ↦ deriv (fun t ↦ lozengeSurfaceTension ((gradientPair H v).1, t))
        (gradientPair H v).2) u (0, 1) = 0

/-! ### 3. Published Peer-Reviewed Megatheorem Pillars and Deductive Corollaries -/

/-- **Cohn–Kenyon–Propp / De Silva–Savin Unique Variational Entropy Maximizer Theorem**
(H. Cohn, R. Kenyon, and J. Propp, *A variational principle for domino tilings*, J. Amer. Math.
Soc. 14 (2001), no. 2, 297–346, Section 2; D. De Silva and O. Savin, *Minimizers of certain
integrals of functions with bounded gradient*, Duke Math. J. 151 (2010), no. 3, 487–532,
Proposition 4.5):
for any nonempty bounded simply connected open domain `R ⊆ ℝ × ℝ` and boundary function
`h : (ℝ × ℝ) → ℝ` admitting at least one admissible extension, `lozengeEntropy R` attains its
maximum on `admissibleExtensions R h` at an extension `H_star` that is unique on `closure R`. -/
theorem cohn_kenyon_propp_unique_entropy_maximizer
    (R : Set (ℝ × ℝ)) (h : (ℝ × ℝ) → ℝ)
    (hopen : IsOpen R) (hbdd : Bornology.IsBounded R) (hne_R : R.Nonempty)
    (hsc : SimplyConnectedSpace R) (hne_adm : (admissibleExtensions R h).Nonempty) :
    ∃ H_star ∈ admissibleExtensions R h,
      (∀ H ∈ admissibleExtensions R h, lozengeEntropy R H ≤ lozengeEntropy R H_star) ∧
      (∀ H ∈ admissibleExtensions R h, lozengeEntropy R H_star ≤ lozengeEntropy R H →
        Set.EqOn H H_star (closure R)) := by
  have _ := hsc
  exact PaperLib.Combinatorics.Tiling.Lozenge.exists_unique_entropy_maximizer
    R h hopen hbdd hne_R hne_adm

/-- Canonical variational entropy maximizer `H^*` on `(R, h)` when an admissible entropy maximizer
exists (`0` otherwise), defined purely under standard Lean axioms. -/
@[expose] noncomputable def variationalMaximizer
    (R : Set (ℝ × ℝ)) (h : (ℝ × ℝ) → ℝ) : (ℝ × ℝ) → ℝ := by
  classical
  exact if hmax : ∃ H_star ∈ admissibleExtensions R h,
      ∀ H ∈ admissibleExtensions R h, lozengeEntropy R H ≤ lozengeEntropy R H_star then
    hmax.choose
  else fun _ ↦ 0

/-- **Kenyon–Okounkov Real-Analyticity, Euler–Lagrange Criticality, and Local Characteristic
Relation** (R. Kenyon and A. Okounkov, *Limit shapes and the complex Burgers equation*, Acta Math.
199 (2007), no. 2, 263–302, Theorem 1 and Corollary 1; D. De Silva and O. Savin, *Minimizers of
certain integrals of functions with bounded gradient*, Duke Math. J. 151 (2010), no. 3, 487–532,
Theorem 1.2):
for the variational maximizer `H_star = variationalMaximizer R h`, its liquid region
`L = liquidRegionOf R H_star` is open, `H_star` and `f = complexSlopeOfGradient ∘ gradientPair
H_star` are real-analytic on `L` and satisfy `HasLozengeEulerLagrange H_star L`, and near every
point `u0 ∈ L` there exists a complex-analytic function `Q : ℂ × ℂ → ℂ` at
`characteristicMap f u0` with nonvanishing complex derivative `fderiv ℂ Q (characteristicMap f u0)
≠ 0` vanishing on `characteristicMap f u` for all `u` near `u0`. -/
megatheorem kenyon_okounkov_liquid_analytic_euler_lagrange
    (R : Set (ℝ × ℝ)) (h : (ℝ × ℝ) → ℝ)
    (hopen : IsOpen R) (hbdd : Bornology.IsBounded R) (hne_R : R.Nonempty)
    (hsc : SimplyConnectedSpace R) (hne_adm : (admissibleExtensions R h).Nonempty) :
    let H_star := variationalMaximizer R h
    let L := liquidRegionOf R H_star
    let f := complexSlopeOfGradient ∘ gradientPair H_star
    IsOpen L ∧
      AnalyticOnNhd ℝ H_star L ∧
      AnalyticOnNhd ℝ f L ∧
      HasLozengeEulerLagrange H_star L ∧
      ∀ u0 ∈ L, ∃ Q : ℂ × ℂ → ℂ,
        AnalyticAt ℂ Q (characteristicMap f u0) ∧
        fderiv ℂ Q (characteristicMap f u0) ≠ 0 ∧
        ∀ᶠ u in 𝓝 u0, Q (characteristicMap f u) = 0

/-- **Kenyon–Okounkov Complex Burgers Equation Corollary**: on the liquid region `L` of
`variationalMaximizer R h`, the complex slope `f = complexSlopeOfGradient ∘ gradientPair H_star`
is real-analytic, satisfies `HasComplexBurgers f L` (`∂_s f + ∂_x f * (f / (f + 1)) = 0` with
`Im f < 0`), is injective under `characteristicMap f`, and solves a local nonsingular
complex-analytic relation `Q(f(x, s), x - s * f(x, s) / (f(x, s) + 1)) = 0` near every `u0 ∈ L`.
Proved deductively from `kenyon_okounkov_liquid_analytic_euler_lagrange` via
`hasComplexBurgers_iff_eulerLagrange` and `characteristicMap_injOn`. -/
@[megatheorem_corollary]
theorem kenyon_okounkov_complex_burgers
    (R : Set (ℝ × ℝ)) (h : (ℝ × ℝ) → ℝ)
    (hopen : IsOpen R) (hbdd : Bornology.IsBounded R) (hne_R : R.Nonempty)
    (hsc : SimplyConnectedSpace R) (hne_adm : (admissibleExtensions R h).Nonempty) :
    let H_star := variationalMaximizer R h
    let L := liquidRegionOf R H_star
    let f := complexSlopeOfGradient ∘ gradientPair H_star
    IsOpen L ∧ AnalyticOnNhd ℝ f L ∧ HasComplexBurgers f L ∧
      Set.InjOn (characteristicMap f) L ∧
      ∀ u0 ∈ L, ∃ Q : ℂ × ℂ → ℂ,
        AnalyticAt ℂ Q (characteristicMap f u0) ∧
        fderiv ℂ Q (characteristicMap f u0) ≠ 0 ∧
        ∀ᶠ u in 𝓝 u0, Q (characteristicMap f u) = 0 := by
  obtain ⟨hL_open, _, hf_ana, hEL, hQ⟩ :=
    kenyon_okounkov_liquid_analytic_euler_lagrange R h hopen hbdd hne_R hsc hne_adm
  have hinj : Set.InjOn (characteristicMap
      (complexSlopeOfGradient ∘ gradientPair (variationalMaximizer R h)))
      (liquidRegionOf R (variationalMaximizer R h)) :=
    characteristicMap_injOn fun _ hu ↦ (complexSlopeOfGradient_im_neg hu.2.2).1
  refine ⟨hL_open, hf_ana, ?_, hinj, hQ⟩
  intro u hu
  obtain ⟨hp_diff, hp_mem, hcurl, hdiv⟩ := hEL u hu
  obtain ⟨hf_diff, hburg_iff⟩ := hasComplexBurgers_iff_eulerLagrange hp_mem hp_diff
  have him : (complexSlopeOfGradient (gradientPair (variationalMaximizer R h) u)).im < 0 :=
    (complexSlopeOfGradient_im_neg hp_mem).1
  refine ⟨him, hf_diff, hburg_iff.mpr ⟨?_, hcurl⟩⟩
  have hnhd : {v : ℝ × ℝ | gradientPair (variationalMaximizer R h) v ∈ liquidSlopeTriangle} ∈
      𝓝 u := hp_diff.continuousAt (isOpen_liquidSlopeTriangle.mem_nhds hp_mem)
  have hev1 : (fun v ↦
      Real.log (Real.sin (Real.pi * (1 - (gradientPair (variationalMaximizer R h) v).1)) /
        Real.sin (Real.pi * ((gradientPair (variationalMaximizer R h) v).1 +
          (gradientPair (variationalMaximizer R h) v).2)))) =ᶠ[𝓝 u]
      fun v ↦ deriv (fun s ↦ lozengeSurfaceTension
        (s, (gradientPair (variationalMaximizer R h) v).2))
        (gradientPair (variationalMaximizer R h) v).1 := by
    filter_upwards [hnhd] with v hv
    exact (hasDerivAt_lozengeSurfaceTension_fst hv).deriv.symm
  have hev2 : (fun v ↦
      Real.log (Real.sin (-Real.pi * (gradientPair (variationalMaximizer R h) v).2) /
        Real.sin (Real.pi * ((gradientPair (variationalMaximizer R h) v).1 +
          (gradientPair (variationalMaximizer R h) v).2)))) =ᶠ[𝓝 u]
      fun v ↦ deriv (fun t ↦ lozengeSurfaceTension
        ((gradientPair (variationalMaximizer R h) v).1, t))
        (gradientPair (variationalMaximizer R h) v).2 := by
    filter_upwards [hnhd] with v hv
    exact (hasDerivAt_lozengeSurfaceTension_snd hv).deriv.symm
  rw [hev1.fderiv_eq, hev2.fderiv_eq]
  exact hdiv

/-- **Astala–Duse–Prause–Zhong / Kenyon–Okounkov Polygonal Obstacles and Arctic Boundary Theorem**
(K. Astala, E. Duse, I. Prause, and X. Zhong, *Dimer models and conformal structures*, Comm. Pure
Appl. Math. 79 (2026), Theorems 6.13, 7.5, and 8.2; R. Kenyon and A. Okounkov, *Limit shapes and
the complex Burgers equation*, Acta Math. 199 (2007), no. 2, 263–302, Theorem 2):
for any lozenge polygon `P : LozengePolygon` with at least `6` sides (`2 ≤ P.halfSides`) and
natural frozen polygonal boundary height `h` (`HasPolygonEdgeBoundarySlope P h`) admitting an
admissible extension:
1. both `lowerObstacle P.region h` and `upperObstacle P.region h` belong to
   `admissibleExtensions P.region h`, with gradients in `frozenSlopeVertices` a.e. on `P.region`;
2. the arctic boundary `frontier L` is frozen (`dist(∇H^*(u_k), ∂𝒯) → 0` for every sequence in `L`
   approaching `ζ ∈ frontier L`);
3. in the genus-`0` hexagonal case `P.halfSides = 2`, every connected component of `L` is simply
   connected (`SimplyConnectedSpace`). -/
megatheorem astala_duse_prause_zhong_polygonal_arctic_and_obstacles
    (P : LozengePolygon) (h6 : 2 ≤ P.halfSides) (h : (ℝ × ℝ) → ℝ)
    (hslope : HasPolygonEdgeBoundarySlope P h)
    (hne_adm : (admissibleExtensions P.region h).Nonempty) :
    let H_star := variationalMaximizer P.region h
    let L := liquidRegionOf P.region H_star
    lowerObstacle P.region h ∈ admissibleExtensions P.region h ∧
      upperObstacle P.region h ∈ admissibleExtensions P.region h ∧
      (∀ᵐ u ∂(volume.restrict P.region),
        gradientPair (lowerObstacle P.region h) u ∈ frozenSlopeVertices ∧
          gradientPair (upperObstacle P.region h) u ∈ frozenSlopeVertices) ∧
      (∀ ζ ∈ frontier L, ∀ u : ℕ → ℝ × ℝ, (∀ k, u k ∈ L) → Tendsto u atTop (𝓝 ζ) →
        Tendsto (fun k ↦ Metric.infDist (gradientPair H_star (u k))
          (closedSlopeTriangle \ liquidSlopeTriangle)) atTop (𝓝 0)) ∧
      (P.halfSides = 2 → ∀ z ∈ L, SimplyConnectedSpace (connectedComponentIn L z))

end PaperLib.Combinatorics.LozengeTiling
