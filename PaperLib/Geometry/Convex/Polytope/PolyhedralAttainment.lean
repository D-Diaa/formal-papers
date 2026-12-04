/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Topology.Algebra.Module.LocallyConvex
public import TauCeti.Analysis.Convex.Polyhedron.Extreme
public import TauCeti.Topology.PL.Map

import PaperLib.Topology.PL.Interval
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Convex.Strict.Extreme

/-!
# Polyhedral Extreme-Point Attainment and Piecewise-Linear Lower Envelopes

Extreme-point finiteness and concave attainment on compact convex polyhedra, the concave chord
lower bound on compact intervals, and finite pointwise minima of affine functions on `ℝ`. All
results are proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

- **Polyhedron extreme-point finiteness and concave attainment**:
  for any finite family of linear functionals `f : ι → Module.Dual ℝ E` and thresholds `c : ι → ℝ`,
  the active-constraint map `TauCeti.activeSet f c` separates extreme points of
  `TauCeti.polyhedron f c`, forcing `(TauCeti.polyhedron f c).extremePoints ℝ` to be finite
  (`Convex.polyhedron_extremePoints_finite`); when `TauCeti.polyhedron f c` is compact in a
  locally convex Hausdorff topological vector space, Krein–Milman yields the exact convex-hull
  representation without closure (`Convex.eq_convexHull_extremePoints_of_isCompact_polyhedron`), and
  every function concave on a nonempty compact polyhedron attains its global minimum at an extreme
  point (`Convex.exists_mem_extremePoints_le_of_concaveOn_polyhedron`). Corresponding forms hold for
  continuous affine inequality systems `{x | ∀ i, g i x ≤ 0}` and `TauCeti.IsConvexPolyhedron`.
- **Concave chord lower bound** (`Convex.chord_le_of_concaveOn_Icc`):
  for `a < b` and `f : ℝ → ℝ` concave on `[a, b]`, the secant chord from `(a, f a)` to `(b, f b)`
  lies below `f` on `[a, b]`.
- **Finite lower affine envelopes (`Convex.minAffineFun`)**:
  pointwise minimum `t ↦ Finset.univ.inf' Finset.univ_nonempty (fun v ↦ a v + b v * t)` of a
  finite nonempty family of affine functions on `ℝ`, with continuity
  (`Convex.continuous_minAffineFun`), global concavity (`Convex.concaveOn_minAffineFun`),
  monotonicity for nonnegative slopes (`Convex.monotone_minAffineFun`), strict breakpoint
  decomposition on `[0, ∞)` (`Convex.exists_strictMono_breakpoints_minAffineFun`), and global
  piecewise affineness and piecewise linearity on `[0, ∞)`
  (`Convex.isPiecewiseAffineOn_Ici_minAffineFun`, `Convex.isPLOn_Ici_minAffineFun`).
- **Non-vacuity and sharpness witnesses**:
  non-singleton polyhedral concave attainment
  (`Convex.exists_nontrivial_concave_polyhedral_attainment`) and failure of extreme-point attainment
  for the strictly convex quadratic `x ↦ (x 0 - 1 / 2) ^ 2` on `[0, 1]`
  (`Convex.exists_not_attained_nonconcave_polyhedron`).

## Main definitions

- `Convex.minAffineFun`: finite pointwise minimum of affine functions `t ↦ a v + b v * t` on `ℝ`.

## Main results

- `Convex.polyhedron_extremePoints_finite`,
  `Convex.eq_convexHull_extremePoints_of_isCompact_polyhedron`,
  `Convex.exists_mem_extremePoints_le_of_concaveOn_polyhedron`,
  `Convex.setOf_continuousAffineMap_le_eq_polyhedron`,
  `Convex.exists_mem_extremePoints_le_of_concaveOn_affinePolyhedron`,
  `Convex.exists_mem_extremePoints_le_of_concaveOn_of_isConvexPolyhedron`
- `Convex.chord_le_of_concaveOn_Icc`
- `Convex.minAffineFun_def`, `Convex.minAffineFun_apply`,
  `Convex.minAffineFun_le`, `Convex.le_minAffineFun_iff`, `Convex.exists_minAffineFun_eq`,
  `Convex.continuous_minAffineFun`, `Convex.concaveOn_minAffineFun`,
  `Convex.monotone_minAffineFun`, `Convex.exists_strictMono_breakpoints_minAffineFun`,
  `Convex.isPiecewiseAffineOn_Ici_minAffineFun`, `Convex.isPLOn_Ici_minAffineFun`
- `Convex.exists_nontrivial_concave_polyhedral_attainment`,
  `Convex.exists_not_attained_nonconcave_polyhedron`

## References

- R. T. Rockafellar, *Convex Analysis*, Princeton Mathematical Series 28, Princeton University
  Press, 1970, Sections 18 and 32, doi:10.1515/9781400873173, ISBN 978-0-691-01586-6.
- G. M. Ziegler, *Lectures on Polytopes*, Graduate Texts in Mathematics 152, Springer, 1995,
  Chapters 1–2, doi:10.1007/978-1-4613-8431-1, ISBN 0-387-94365-X.
- R. Schneider, *Convex Bodies: The Brunn–Minkowski Theory*, 2nd ed., Encyclopedia of Mathematics
  and its Applications 151, Cambridge University Press, 2014, Sections 1.4 and 1.5,
  doi:10.1017/cbo9781139003858, ISBN 978-1-107-60101-7.

## Tags

convex polyhedron, extreme point, Krein-Milman theorem, concave attainment, piecewise linear,
lower affine envelope
-/

public section

open Set Topology

namespace Convex

/-! ### 1. Polyhedron extreme-point finiteness and concave attainment -/

section PolyhedronAttainment

/-- Every polyhedron cut out by finitely many linear functionals has only finitely many extreme
points, because distinct extreme points have distinct active constraint sets. -/
theorem polyhedron_extremePoints_finite {E ι : Type*} [AddCommGroup E] [Module ℝ E] [Finite ι]
    (f : ι → Module.Dual ℝ E) (c : ι → ℝ) :
    ((TauCeti.polyhedron f c).extremePoints ℝ).Finite := by
  have hinj : ((TauCeti.polyhedron f c).extremePoints ℝ).InjOn (TauCeti.activeSet f c) := by
    intro x hx y hy hxy
    have hker : ∀ j ∈ TauCeti.activeSet f c x, f j (x - y) = 0 := by
      intro j hjx
      have hjy : j ∈ TauCeti.activeSet f c y := hxy ▸ hjx
      rw [TauCeti.mem_activeSet] at hjx hjy
      rw [map_sub, hjx, hjy, sub_self]
    exact sub_eq_zero.mp ((TauCeti.mem_extremePoints_polyhedron_iff.mp hx).2 (x - y) hker)
  exact Set.Finite.of_finite_image ((Set.finite_univ (α := Set ι)).subset (Set.subset_univ _)) hinj

/-- In a locally convex Hausdorff real topological vector space, every compact polyhedron cut out by
finitely many linear functionals equals the convex hull of its extreme points. -/
theorem eq_convexHull_extremePoints_of_isCompact_polyhedron {E ι : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [T2Space E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]
    [Finite ι] {f : ι → Module.Dual ℝ E} {c : ι → ℝ}
    (hcpt : IsCompact (TauCeti.polyhedron f c)) :
    TauCeti.polyhedron f c = convexHull ℝ ((TauCeti.polyhedron f c).extremePoints ℝ) := by
  have hcl : IsClosed (convexHull ℝ ((TauCeti.polyhedron f c).extremePoints ℝ)) :=
    (polyhedron_extremePoints_finite f c).isClosed_convexHull ℝ
  rw [← hcl.closure_eq]
  exact (closure_convexHull_extremePoints hcpt TauCeti.convex_polyhedron).symm

/-- Every function concave on a nonempty compact polyhedron cut out by finitely many linear
functionals attains its global minimum on the polyhedron at an extreme point. -/
theorem exists_mem_extremePoints_le_of_concaveOn_polyhedron {E ι : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [T2Space E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]
    [Finite ι] {f : ι → Module.Dual ℝ E} {c : ι → ℝ}
    (hcpt : IsCompact (TauCeti.polyhedron f c))
    (hne : (TauCeti.polyhedron f c).Nonempty)
    {g : E → ℝ} (hg : ConcaveOn ℝ (TauCeti.polyhedron f c) g) :
    ∃ v ∈ (TauCeti.polyhedron f c).extremePoints ℝ,
      ∀ x ∈ TauCeti.polyhedron f c, g v ≤ g x := by
  classical
  have hfin : ((TauCeti.polyhedron f c).extremePoints ℝ).Finite :=
    polyhedron_extremePoints_finite f c
  have hext_ne : ((TauCeti.polyhedron f c).extremePoints ℝ).Nonempty :=
    hcpt.extremePoints_nonempty hne
  let V : Finset E := hfin.toFinset
  have hV_coe : (V : Set E) = (TauCeti.polyhedron f c).extremePoints ℝ := hfin.coe_toFinset
  have hV_ne : V.Nonempty := by rwa [← Finset.coe_nonempty, hV_coe]
  obtain ⟨v₀, hv₀_V, hv₀_min⟩ := V.exists_min_image g hV_ne
  refine ⟨v₀, hV_coe ▸ Finset.mem_coe.mpr hv₀_V, fun x hx ↦ ?_⟩
  have hx_conv : x ∈ convexHull ℝ (V : Set E) := by
    rw [hV_coe, ← eq_convexHull_extremePoints_of_isCompact_polyhedron hcpt]
    exact hx
  obtain ⟨w, hw₀, hw₁, hx_eq⟩ := Finset.mem_convexHull'.mp hx_conv
  have hV_sub : ∀ v ∈ V, v ∈ TauCeti.polyhedron f c := fun v hv ↦
    extremePoints_subset (hV_coe ▸ Finset.mem_coe.mpr hv)
  have hjensen := hg.le_map_sum hw₀ hw₁ hV_sub
  rw [hx_eq] at hjensen
  calc g v₀ = ∑ v ∈ V, w v • g v₀ := by
        simp only [smul_eq_mul, ← Finset.sum_mul, hw₁, one_mul]
    _ ≤ ∑ v ∈ V, w v • g v := by
        refine Finset.sum_le_sum fun v hv ↦ ?_
        simp only [smul_eq_mul]
        exact mul_le_mul_of_nonneg_left (hv₀_min v hv) (hw₀ v hv)
    _ ≤ g x := hjensen

/-- Any solution set `{x | ∀ i, g i x ≤ 0}` of continuous affine inequalities is a
`TauCeti.polyhedron` with linear parts `-(g i).toAffineMap.linear` and thresholds `g i 0`. -/
theorem setOf_continuousAffineMap_le_eq_polyhedron {E ι : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] (g : ι → (E →ᴬ[ℝ] ℝ)) :
    {x : E | ∀ i, g i x ≤ 0} =
      TauCeti.polyhedron (fun i ↦ -(g i).toAffineMap.linear) (fun i ↦ g i 0) := by
  ext x
  simp only [Set.mem_ofPred_eq, TauCeti.mem_polyhedron, LinearMap.neg_apply]
  refine forall_congr' fun i ↦ ?_
  have hdecomp : g i x = (g i).toAffineMap.linear x + g i 0 := by
    simpa only [vadd_eq_add, add_zero, ContinuousAffineMap.coe_toAffineMap] using
      (g i).toAffineMap.map_vadd 0 x
  rw [hdecomp]
  constructor <;> intro h <;> linarith

/-- Every function concave on a nonempty compact solution set `{x | ∀ i, g i x ≤ 0}` of finitely
many continuous affine inequalities attains its global minimum at an extreme point. -/
theorem exists_mem_extremePoints_le_of_concaveOn_affinePolyhedron {E ι : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [T2Space E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]
    [Finite ι] {g : ι → (E →ᴬ[ℝ] ℝ)}
    (hcpt : IsCompact {x : E | ∀ i, g i x ≤ 0})
    (hne : ({x : E | ∀ i, g i x ≤ 0}).Nonempty)
    {φ : E → ℝ} (hφ : ConcaveOn ℝ {x : E | ∀ i, g i x ≤ 0} φ) :
    ∃ v ∈ ({x : E | ∀ i, g i x ≤ 0}).extremePoints ℝ,
      ∀ x ∈ ({x : E | ∀ i, g i x ≤ 0}), φ v ≤ φ x := by
  rw [setOf_continuousAffineMap_le_eq_polyhedron g] at hcpt hne hφ ⊢
  exact exists_mem_extremePoints_le_of_concaveOn_polyhedron hcpt hne hφ

/-- Every `TauCeti.IsConvexPolyhedron` has only finitely many extreme points. -/
private theorem finite_extremePoints_of_isConvexPolyhedron {E : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    {P : Set E} (hP : TauCeti.IsConvexPolyhedron P) :
    (P.extremePoints ℝ).Finite := by
  obtain ⟨_, g, rfl⟩ := TauCeti.isConvexPolyhedron_iff.mp hP
  rw [setOf_continuousAffineMap_le_eq_polyhedron g]
  exact polyhedron_extremePoints_finite _ _

/-- Every function concave on a nonempty compact `TauCeti.IsConvexPolyhedron` attains its global
minimum on the polyhedron at an extreme point. -/
theorem exists_mem_extremePoints_le_of_concaveOn_of_isConvexPolyhedron {E : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [T2Space E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]
    {P : Set E} (hP : TauCeti.IsConvexPolyhedron P) (hcpt : IsCompact P) (hne : P.Nonempty)
    {φ : E → ℝ} (hφ : ConcaveOn ℝ P φ) :
    ∃ v ∈ P.extremePoints ℝ, ∀ x ∈ P, φ v ≤ φ x := by
  obtain ⟨_, g, rfl⟩ := TauCeti.isConvexPolyhedron_iff.mp hP
  exact exists_mem_extremePoints_le_of_concaveOn_affinePolyhedron hcpt hne hφ

end PolyhedronAttainment

/-! ### 2. Concave chord lower bound -/

section ConcaveChord

/-- **Concave chord lower bound**: if `f : ℝ → ℝ` is concave on `[a, b]` with `a < b`, then for
every `t ∈ [a, b]`, the affine chord interpolating `(a, f a)` and `(b, f b)` bounds `f t` from
below. -/
theorem chord_le_of_concaveOn_Icc {f : ℝ → ℝ} {a b t : ℝ} (hab : a < b)
    (hf : ConcaveOn ℝ (Set.Icc a b) f) (ht : t ∈ Set.Icc a b) :
    ((b - t) / (b - a)) * f a + ((t - a) / (b - a)) * f b ≤ f t := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hα : 0 ≤ (b - t) / (b - a) := div_nonneg (sub_nonneg.mpr ht.2) hba.le
  have hβ : 0 ≤ (t - a) / (b - a) := div_nonneg (sub_nonneg.mpr ht.1) hba.le
  have hsum : (b - t) / (b - a) + (t - a) / (b - a) = 1 := by
    rw [← add_div, sub_add_sub_cancel, div_self hba.ne']
  have hpt : ((b - t) / (b - a)) • a + ((t - a) / (b - a)) • b = t := by
    simp only [smul_eq_mul]
    field_simp
    ring
  have hineq := hf.2 ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ hα hβ hsum
  rw [hpt] at hineq
  simpa only [smul_eq_mul] using hineq

end ConcaveChord

/-! ### 3. Finite pointwise minimum of affine functions on `ℝ` -/

section MinAffineFun

/-- Pointwise minimum `t ↦ Finset.univ.inf' Finset.univ_nonempty (fun v ↦ a v + b v * t)` of a
finite nonempty family of affine functions on `ℝ`. -/
@[expose]
noncomputable def minAffineFun {V : Type*} [Fintype V] [Nonempty V] (a b : V → ℝ) (t : ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun v ↦ a v + b v * t)

/-- Definitional expansion of `Convex.minAffineFun`. -/
theorem minAffineFun_def {V : Type*} [Fintype V] [Nonempty V] (a b : V → ℝ) :
    minAffineFun a b = fun t ↦ Finset.univ.inf' Finset.univ_nonempty (fun v ↦ a v + b v * t) :=
  rfl

/-- Pointwise evaluation formula for `Convex.minAffineFun`. -/
@[simp, grind =]
theorem minAffineFun_apply {V : Type*} [Fintype V] [Nonempty V] (a b : V → ℝ) (t : ℝ) :
    minAffineFun a b t = Finset.univ.inf' Finset.univ_nonempty (fun v ↦ a v + b v * t) :=
  rfl

/-- Every branch `t ↦ a v + b v * t` bounds `minAffineFun a b t` from above. -/
theorem minAffineFun_le {V : Type*} [Fintype V] [Nonempty V] (a b : V → ℝ) (t : ℝ) (v : V) :
    minAffineFun a b t ≤ a v + b v * t :=
  Finset.inf'_le _ (Finset.mem_univ v)

/-- A scalar `c` bounds `minAffineFun a b t` from below iff it bounds every branch from below. -/
theorem le_minAffineFun_iff {V : Type*} [Fintype V] [Nonempty V] {a b : V → ℝ} {t c : ℝ} :
    c ≤ minAffineFun a b t ↔ ∀ v : V, c ≤ a v + b v * t := by
  simp [Finset.le_inf'_iff]

/-- At every `t : ℝ`, `minAffineFun a b t` is attained by at least one index `v : V`. -/
theorem exists_minAffineFun_eq {V : Type*} [Fintype V] [Nonempty V] (a b : V → ℝ) (t : ℝ) :
    ∃ v : V, minAffineFun a b t = a v + b v * t := by
  simpa using Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun v ↦ a v + b v * t)

/-- `Convex.minAffineFun` is continuous on `ℝ`. -/
@[continuity, fun_prop]
theorem continuous_minAffineFun {V : Type*} [Fintype V] [Nonempty V] (a b : V → ℝ) :
    Continuous (minAffineFun a b) := by
  rw [minAffineFun_def]
  exact Continuous.finset_inf'_apply Finset.univ_nonempty fun v _ ↦ by fun_prop

/-- `Convex.minAffineFun` is globally concave on `ℝ`. -/
theorem concaveOn_minAffineFun {V : Type*} [Fintype V] [Nonempty V] (a b : V → ℝ) :
    ConcaveOn ℝ Set.univ (minAffineFun a b) := by
  refine ⟨convex_univ, fun x _ y _ p q hp hq hpq ↦ ?_⟩
  rw [le_minAffineFun_iff]
  intro v
  have hx := minAffineFun_le a b x v
  have hy := minAffineFun_le a b y v
  have hlin : p * (a v + b v * x) + q * (a v + b v * y) = a v + b v * (p * x + q * y) := by
    calc p * (a v + b v * x) + q * (a v + b v * y)
        = (p + q) * a v + b v * (p * x + q * y) := by ring
      _ = a v + b v * (p * x + q * y) := by rw [hpq, one_mul]
  calc p • minAffineFun a b x + q • minAffineFun a b y
      = p * minAffineFun a b x + q * minAffineFun a b y := by simp [smul_eq_mul]
    _ ≤ p * (a v + b v * x) + q * (a v + b v * y) := by gcongr
    _ = a v + b v * (p • x + q • y) := by simpa [smul_eq_mul] using hlin

/-- If all slopes `b v` are nonnegative, then `Convex.minAffineFun a b` is monotone on `ℝ`. -/
theorem monotone_minAffineFun {V : Type*} [Fintype V] [Nonempty V] {a b : V → ℝ}
    (hb : ∀ v : V, 0 ≤ b v) : Monotone (minAffineFun a b) := by
  intro t₁ t₂ ht
  rw [le_minAffineFun_iff]
  intro v
  exact (minAffineFun_le a b t₁ v).trans (by gcongr; exact hb v)

private lemma exists_eq_affine_on_closure_of_disjoint_crossings
    {V : Type*} [Fintype V] [Nonempty V] (a b : V → ℝ)
    {B : Finset ℝ}
    (hcross : ∀ u v : V, b u ≠ b v →
      0 < (a u - a v) / (b v - b u) → (a u - a v) / (b v - b u) ∈ B)
    {I : Set ℝ} (hI_ord : I.OrdConnected) (hI_pos : ∀ t ∈ I, 0 < t)
    (hI_ne : I.Nonempty) (hI_disj : ∀ x ∈ B, x ∉ I) :
    ∃ v : V, ∀ t ∈ closure I, minAffineFun a b t = a v + b v * t := by
  obtain ⟨t₀, ht₀_I⟩ := hI_ne
  obtain ⟨v, hv₀⟩ := exists_minAffineFun_eq a b t₀
  have hle₀ : ∀ w : V, a v + b v * t₀ ≤ a w + b w * t₀ := fun w ↦
    hv₀ ▸ minAffineFun_le a b t₀ w
  have heq_I : Set.EqOn (minAffineFun a b) (fun t ↦ a v + b v * t) I := by
    intro t ht_I
    refine le_antisymm (minAffineFun_le a b t v) (le_minAffineFun_iff.mpr fun w ↦ ?_)
    by_contra! hlt
    have hbw_ne : b v ≠ b w := by
      intro hbw
      have := hle₀ w
      linarith [show b v * t₀ = b w * t₀ from by rw [hbw],
        show b v * t = b w * t from by rw [hbw]]
    let tStar : ℝ := (a v - a w) / (b w - b v)
    have hbw_sub_ne : b w - b v ≠ 0 := sub_ne_zero.mpr hbw_ne.symm
    have hmul₀ : 0 ≤ (b w - b v) * (t₀ - tStar) := by
      have hsub : (b w - b v) * (t₀ - tStar) = (a w + b w * t₀) - (a v + b v * t₀) := by
        dsimp [tStar]; field_simp; ring
      linarith [hle₀ w]
    have hmul : (b w - b v) * (t - tStar) < 0 := by
      have hsub : (b w - b v) * (t - tStar) = (a w + b w * t) - (a v + b v * t) := by
        dsimp [tStar]; field_simp; ring
      linarith
    have htStar_uIcc : tStar ∈ Set.uIcc t t₀ := by
      rcases lt_or_gt_of_ne hbw_sub_ne with hneg | hpos
      · have h1 : t₀ ≤ tStar := by
          have : t₀ - tStar ≤ 0 := nonpos_of_mul_nonneg_right hmul₀ hneg
          linarith
        have h2 : tStar < t := by
          have : 0 < t - tStar := pos_of_mul_neg_right hmul hneg.le
          linarith
        exact ⟨le_trans (min_le_right t t₀) h1, le_trans h2.le (le_max_left t t₀)⟩
      · have h1 : tStar ≤ t₀ := by
          have : 0 ≤ t₀ - tStar := nonneg_of_mul_nonneg_right hmul₀ hpos
          linarith
        have h2 : t < tStar := by
          have : t - tStar < 0 := neg_of_mul_neg_right hmul hpos.le
          linarith
        exact ⟨le_trans (min_le_left t t₀) h2.le, le_trans h1 (le_max_right t t₀)⟩
    have htStar_I : tStar ∈ I := hI_ord.uIcc_subset ht_I ht₀_I htStar_uIcc
    exact hI_disj tStar (hcross v w hbw_ne (hI_pos tStar htStar_I)) htStar_I
  refine ⟨v, fun t ht ↦ ?_⟩
  exact heq_I.closure (continuous_minAffineFun a b) (by fun_prop) ht

/-- **Finite breakpoint decomposition on `[0, ∞)`**: for any finite nonempty family of affine
functions `t ↦ a v + b v * t`, the ray `[0, ∞)` is partitioned by strictly increasing breakpoints
`0 = c 0 < c 1 < ... < c K` such that `Convex.minAffineFun a b` agrees with a single affine
branch on each closed bounded segment `[c k.castSucc, c k.succ]` and on the terminal half-line
`[c (Fin.last K), ∞)`. -/
theorem exists_strictMono_breakpoints_minAffineFun {V : Type*} [Fintype V] [Nonempty V]
    (a b : V → ℝ) :
    ∃ (K : ℕ) (c : Fin (K + 1) → ℝ) (vSeg : Fin K → V) (vTop : V),
      c 0 = 0 ∧ StrictMono c ∧
        (∀ k : Fin K, ∀ t ∈ Set.Icc (c k.castSucc) (c k.succ),
          minAffineFun a b t = a (vSeg k) + b (vSeg k) * t) ∧
        ∀ t ∈ Set.Ici (c (Fin.last K)), minAffineFun a b t = a vTop + b vTop * t := by
  classical
  let raw : Finset ℝ :=
    (Finset.univ : Finset (V × V)).image fun p ↦ (a p.1 - a p.2) / (b p.2 - b p.1)
  let B : Finset ℝ := insert 0 (raw.filter (0 < ·))
  have h0B : (0 : ℝ) ∈ B := Finset.mem_insert_self 0 _
  have hB_ne : B.Nonempty := ⟨0, h0B⟩
  have hB_nn : ∀ x ∈ B, 0 ≤ x := fun x hx ↦ by
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact le_rfl
    · exact (Finset.mem_filter.mp hx').2.le
  have hcross : ∀ u v : V, b u ≠ b v →
      0 < (a u - a v) / (b v - b u) → (a u - a v) / (b v - b u) ∈ B := by
    intro u v _ hpos
    refine Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨?_, hpos⟩)
    exact Finset.mem_image.mpr ⟨(u, v), Finset.mem_univ _, rfl⟩
  let K : ℕ := B.card - 1
  have hcard : B.card = K + 1 := (Nat.sub_add_cancel hB_ne.card_pos).symm
  let c : Fin (K + 1) → ℝ := B.orderEmbOfFin hcard
  have hc0 : c 0 = 0 := by
    have h0_eq : (0 : Fin (K + 1)) = ⟨0, Nat.succ_pos K⟩ := rfl
    rw [h0_eq]
    change B.orderEmbOfFin hcard ⟨0, Nat.succ_pos K⟩ = 0
    rw [Finset.orderEmbOfFin_zero hcard (Nat.succ_pos K)]
    exact le_antisymm (B.min'_le 0 h0B) (B.le_min' hB_ne 0 hB_nn)
  have hc_mono : StrictMono c := (B.orderEmbOfFin hcard).strictMono
  have hseg_aux : ∀ k : Fin K, ∃ v : V,
      ∀ t ∈ Set.Icc (c k.castSucc) (c k.succ),
        minAffineFun a b t = a v + b v * t := by
    intro k
    have hlt : c k.castSucc < c k.succ := hc_mono k.castSucc_lt_succ
    have hpos : ∀ t ∈ Set.Ioo (c k.castSucc) (c k.succ), 0 < t := fun t ht ↦
      lt_of_le_of_lt (hc0 ▸ hc_mono.monotone (Fin.zero_le _)) ht.1
    have hne : (Set.Ioo (c k.castSucc) (c k.succ)).Nonempty :=
      ⟨(c k.castSucc + c k.succ) / 2, left_lt_add_div_two.mpr hlt, add_div_two_lt_right.mpr hlt⟩
    have hdisj : ∀ x ∈ B, x ∉ Set.Ioo (c k.castSucc) (c k.succ) := by
      intro x hxB hxI
      have hx_range : x ∈ Set.range c := by
        change x ∈ Set.range (B.orderEmbOfFin hcard)
        rw [Finset.range_orderEmbOfFin]
        exact hxB
      obtain ⟨j, rfl⟩ := hx_range
      have h1 : k.castSucc < j := hc_mono.lt_iff_lt.mp hxI.1
      have h2 : j < k.succ := hc_mono.lt_iff_lt.mp hxI.2
      rw [Fin.lt_def] at h1 h2
      simp only [Fin.val_castSucc, Fin.val_succ] at h1 h2
      omega
    obtain ⟨v, hv⟩ := exists_eq_affine_on_closure_of_disjoint_crossings a b hcross
      Set.ordConnected_Ioo hpos hne hdisj
    rw [closure_Ioo hlt.ne] at hv
    exact ⟨v, hv⟩
  choose vSeg hvSeg using hseg_aux
  have htop_aux : ∃ vTop : V,
      ∀ t ∈ Set.Ici (c (Fin.last K)), minAffineFun a b t = a vTop + b vTop * t := by
    have hpos : ∀ t ∈ Set.Ioi (c (Fin.last K)), 0 < t := fun t ht ↦
      lt_of_le_of_lt (hc0 ▸ hc_mono.monotone (Fin.zero_le _)) ht
    have hne : (Set.Ioi (c (Fin.last K))).Nonempty :=
      ⟨c (Fin.last K) + 1, Set.mem_Ioi.mpr (lt_add_one _)⟩
    have hdisj : ∀ x ∈ B, x ∉ Set.Ioi (c (Fin.last K)) := by
      intro x hxB hxI
      have hx_range : x ∈ Set.range c := by
        change x ∈ Set.range (B.orderEmbOfFin hcard)
        rw [Finset.range_orderEmbOfFin]
        exact hxB
      obtain ⟨j, rfl⟩ := hx_range
      have hlt : Fin.last K < j := hc_mono.lt_iff_lt.mp hxI
      exact absurd hlt (not_lt_of_ge (Fin.le_last j))
    obtain ⟨vTop, hvTop⟩ := exists_eq_affine_on_closure_of_disjoint_crossings a b hcross
      Set.ordConnected_Ioi hpos hne hdisj
    rw [closure_Ioi] at hvTop
    exact ⟨vTop, hvTop⟩
  obtain ⟨vTop, hvTop⟩ := htop_aux
  exact ⟨K, c, vSeg, vTop, hc0, hc_mono, hvSeg, hvTop⟩

/-- `Convex.minAffineFun a b` is piecewise affine on `[0, ∞)` (`TauCeti.IsPiecewiseAffineOn`). -/
theorem isPiecewiseAffineOn_Ici_minAffineFun {V : Type*} [Fintype V] [Nonempty V] (a b : V → ℝ) :
    TauCeti.IsPiecewiseAffineOn (minAffineFun a b) (Set.Ici (0 : ℝ)) := by
  obtain ⟨K, c, vSeg, vTop, hc0, hc_mono, hSeg, hTop⟩ :=
    exists_strictMono_breakpoints_minAffineFun a b
  let aff : V → (ℝ →ᴬ[ℝ] ℝ) := fun v ↦
    ContinuousAffineMap.const ℝ ℝ (a v) + b v • ContinuousAffineMap.id ℝ ℝ
  have haff (v : V) (t : ℝ) : aff v t = a v + b v * t := by
    simp [aff, smul_eq_mul]
  let C : Fin K ⊕ Unit → Set ℝ := Sum.elim
    (fun k ↦ Set.Icc (c k.castSucc) (c k.succ))
    (fun _ ↦ Set.Ici (c (Fin.last K)))
  let A : Fin K ⊕ Unit → (ℝ →ᴬ[ℝ] ℝ) := Sum.elim (fun k ↦ aff (vSeg k)) (fun _ ↦ aff vTop)
  refine TauCeti.isPiecewiseAffineOn_of_finite (C := C) (A := A) ?_ ?_ ?_
  · rintro (k | _)
    · exact TauCeti.isConvexPolyhedron_Icc _ _
    · exact TauCeti.isConvexPolyhedron_Ici _
  · intro t ht0
    rcases le_or_gt (c (Fin.last K)) t with htop | hlt
    · exact Set.mem_iUnion.mpr ⟨Sum.inr (), htop⟩
    · have hK_pos : 0 < K := by
        by_contra! hK0
        obtain rfl : K = 0 := Nat.eq_zero_of_le_zero hK0
        have : t < 0 := by simpa [hc0] using hlt
        exact (not_lt_of_ge (Set.mem_Ici.mp ht0)) this
      have hsub : Order.IsStrictIntervalSubdivision c 0 (c (Fin.last K)) :=
        Order.isStrictIntervalSubdivision_iff.mpr ⟨hc_mono, hc0, rfl⟩
      have ht_Icc : t ∈ Set.Icc 0 (c (Fin.last K)) := ⟨ht0, hlt.le⟩
      rw [← hsub.isIntervalSubdivision.iUnion_Icc_castSucc_succ hK_pos] at ht_Icc
      obtain ⟨k, hk⟩ := Set.mem_iUnion.mp ht_Icc
      exact Set.mem_iUnion.mpr ⟨Sum.inl k, hk⟩
  · rintro (k | _) t ⟨_, htC⟩
    · simp only [A, Sum.elim_inl]
      rw [hSeg k t htC, haff]
    · simp only [A, Sum.elim_inr]
      rw [hTop t htC, haff]

/-- `Convex.minAffineFun a b` is piecewise linear on `[0, ∞)` (`TauCeti.IsPLOn`). -/
theorem isPLOn_Ici_minAffineFun {V : Type*} [Fintype V] [Nonempty V] (a b : V → ℝ) :
    TauCeti.IsPLOn (minAffineFun a b) (Set.Ici (0 : ℝ)) :=
  (isPiecewiseAffineOn_Ici_minAffineFun a b).isPLOn

end MinAffineFun

/-! ### 4. Non-vacuity and sharpness witnesses -/

section Witnesses

private def unitSquarePolyF (p : Fin 2 × Bool) : Module.Dual ℝ (Fin 2 → ℝ) :=
  cond p.2 (LinearMap.proj p.1) (-LinearMap.proj p.1)

private def unitSquarePolyC (p : Fin 2 × Bool) : ℝ := cond p.2 0 (-1)

private def tentCoefA (b : Bool) : ℝ := cond b 0 1

private def tentCoefB (b : Bool) : ℝ := cond b 1 (-1)

private lemma minAffineFun_tent (t : ℝ) : minAffineFun tentCoefA tentCoefB t = min t (1 - t) := by
  refine le_antisymm (le_min ?_ ?_) (le_minAffineFun_iff.mpr ?_)
  · simp [tentCoefA, tentCoefB]
  · have h := minAffineFun_le tentCoefA tentCoefB t false
    simpa [tentCoefA, tentCoefB, sub_eq_add_neg] using h
  · rw [Bool.forall_bool]
    refine ⟨?_, ?_⟩
    · simp only [tentCoefA, tentCoefB, Bool.cond_false, neg_mul, one_mul]
      linarith [min_le_right t (1 - t)]
    · simp [tentCoefA, tentCoefB]

private noncomputable def tentGridFun (x : Fin 2 → ℝ) : ℝ :=
  minAffineFun tentCoefA tentCoefB (x 0)

private lemma polyhedron_unitSquare_eq :
    TauCeti.polyhedron unitSquarePolyF unitSquarePolyC =
      Set.univ.pi (fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1) := by
  ext x
  simp only [TauCeti.mem_polyhedron, Prod.forall, Bool.forall_bool, Set.mem_univ_pi,
    Set.mem_Icc, unitSquarePolyF, unitSquarePolyC, Bool.cond_true, Bool.cond_false,
    LinearMap.proj_apply, LinearMap.neg_apply, neg_le_neg_iff]
  exact ⟨fun h i ↦ ⟨(h i).2, (h i).1⟩, fun h i ↦ ⟨(h i).2, (h i).1⟩⟩

private lemma concaveOn_tentGridFun_unitSquare :
    ConcaveOn ℝ (TauCeti.polyhedron unitSquarePolyF unitSquarePolyC) tentGridFun := by
  let L : (Fin 2 → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0
  have h1 : ConcaveOn ℝ Set.univ (minAffineFun tentCoefA tentCoefB ∘ L) := by
    simpa only [Set.preimage_univ] using
      (concaveOn_minAffineFun tentCoefA tentCoefB).comp_linearMap L
  exact h1.subset (Set.subset_univ _) TauCeti.convex_polyhedron

private lemma not_affine_tentGridFun_unitSquare :
    ¬ ∃ A : (Fin 2 → ℝ) →ᴬ[ℝ] ℝ,
      ∀ x ∈ TauCeti.polyhedron unitSquarePolyF unitSquarePolyC, tentGridFun x = A x := by
  rintro ⟨A, hA⟩
  let e₀ : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
  let m : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 / 2 else 0
  have h0_mem : (0 : Fin 2 → ℝ) ∈ TauCeti.polyhedron unitSquarePolyF unitSquarePolyC := by
    rw [polyhedron_unitSquare_eq]; intro _ _; exact ⟨le_rfl, zero_le_one⟩
  have he₀_mem : e₀ ∈ TauCeti.polyhedron unitSquarePolyF unitSquarePolyC := by
    rw [polyhedron_unitSquare_eq]; intro i _; fin_cases i <;> simp [e₀]
  have hm_mem : m ∈ TauCeti.polyhedron unitSquarePolyF unitSquarePolyC := by
    rw [polyhedron_unitSquare_eq]; intro i _; fin_cases i <;> norm_num [m]
  have hm_eq : m = (2⁻¹ : ℝ) • (0 : Fin 2 → ℝ) + (2⁻¹ : ℝ) • e₀ := by
    ext i; fin_cases i <;> norm_num [m, e₀]
  have hAm : A m = (2⁻¹ : ℝ) * A 0 + (2⁻¹ : ℝ) * A e₀ := by
    rw [hm_eq]
    have hconv := (A : (Fin 2 → ℝ) →ᵃ[ℝ] ℝ).apply_lineMap (0 : Fin 2 → ℝ) e₀ (2⁻¹ : ℝ)
    simp only [AffineMap.lineMap_apply_module, smul_eq_mul, smul_zero,
      ContinuousAffineMap.coe_toAffineMap] at hconv ⊢
    linarith
  have hg0 : tentGridFun 0 = 0 := by
    change minAffineFun tentCoefA tentCoefB ((0 : Fin 2 → ℝ) 0) = 0
    rw [minAffineFun_tent]; simp
  have hge₀ : tentGridFun e₀ = 0 := by
    change minAffineFun tentCoefA tentCoefB (e₀ 0) = 0
    rw [minAffineFun_tent]; simp [e₀]
  have hgm : tentGridFun m = 1 / 2 := by
    change minAffineFun tentCoefA tentCoefB (m 0) = 1 / 2
    rw [minAffineFun_tent]; norm_num [m]
  rw [← hA m hm_mem, ← hA 0 h0_mem, ← hA e₀ he₀_mem, hg0, hge₀, hgm] at hAm
  norm_num at hAm

private def unitIntervalPolyF (b : Bool) : Module.Dual ℝ (Fin 1 → ℝ) :=
  cond b (LinearMap.proj 0) (-LinearMap.proj 0)

private def unitIntervalPolyC (b : Bool) : ℝ := cond b 0 (-1)

/-- Non-vacuity witness on the unit square `[0, 1]^2 ⊂ Fin 2 → ℝ`: the non-affine concave
tent-type function `x ↦ minAffineFun tentCoefA tentCoefB (x 0)` attains its global minimum on the
non-singleton compact polyhedron `[0, 1]^2` at an extreme point. -/
theorem exists_nontrivial_concave_polyhedral_attainment :
    ∃ (ι : Type) (_ : Finite ι) (f : ι → Module.Dual ℝ (Fin 2 → ℝ)) (c : ι → ℝ)
      (g : (Fin 2 → ℝ) → ℝ),
      IsCompact (TauCeti.polyhedron f c) ∧
      (TauCeti.polyhedron f c).Nontrivial ∧
      ConcaveOn ℝ (TauCeti.polyhedron f c) g ∧
      (¬ ∃ A : (Fin 2 → ℝ) →ᴬ[ℝ] ℝ, ∀ x ∈ TauCeti.polyhedron f c, g x = A x) ∧
      (∃ v ∈ (TauCeti.polyhedron f c).extremePoints ℝ,
        ∀ x ∈ TauCeti.polyhedron f c, g v ≤ g x) := by
  have hP_cpt : IsCompact (TauCeti.polyhedron unitSquarePolyF unitSquarePolyC) := by
    rw [polyhedron_unitSquare_eq]
    exact isCompact_univ_pi fun _ ↦ isCompact_Icc
  have h0_mem : (0 : Fin 2 → ℝ) ∈ TauCeti.polyhedron unitSquarePolyF unitSquarePolyC := by
    rw [polyhedron_unitSquare_eq]; intro _ _; exact ⟨le_rfl, zero_le_one⟩
  let e₀ : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
  have he₀_mem : e₀ ∈ TauCeti.polyhedron unitSquarePolyF unitSquarePolyC := by
    rw [polyhedron_unitSquare_eq]; intro i _; fin_cases i <;> simp [e₀]
  have he₀_ne : e₀ ≠ 0 := fun h ↦ by
    have h0 := congrFun h 0
    simp [e₀] at h0
  have hP_nontriv : (TauCeti.polyhedron unitSquarePolyF unitSquarePolyC).Nontrivial :=
    ⟨e₀, he₀_mem, 0, h0_mem, he₀_ne⟩
  have hmin := exists_mem_extremePoints_le_of_concaveOn_polyhedron hP_cpt ⟨0, h0_mem⟩
    concaveOn_tentGridFun_unitSquare
  exact ⟨Fin 2 × Bool, inferInstance, unitSquarePolyF, unitSquarePolyC, tentGridFun, hP_cpt,
    hP_nontriv, concaveOn_tentGridFun_unitSquare, not_affine_tentGridFun_unitSquare, hmin⟩

/-- Sharpness witness on `[0, 1] ⊂ Fin 1 → ℝ`: the strictly convex quadratic
`x ↦ (x 0 - 1 / 2) ^ 2` is not concave on `[0, 1]` and fails to attain its minimum on `[0, 1]` at
any extreme point, showing concavity cannot be omitted from
`Convex.exists_mem_extremePoints_le_of_concaveOn_polyhedron`. -/
theorem exists_not_attained_nonconcave_polyhedron :
    ∃ (ι : Type) (_ : Finite ι) (f : ι → Module.Dual ℝ (Fin 1 → ℝ)) (c : ι → ℝ)
      (g : (Fin 1 → ℝ) → ℝ),
      IsCompact (TauCeti.polyhedron f c) ∧
      (TauCeti.polyhedron f c).Nonempty ∧
      (∀ x, g x = (x 0 - 1 / 2) ^ 2) ∧
      ¬ ConcaveOn ℝ (TauCeti.polyhedron f c) g ∧
      ¬ ∃ v ∈ (TauCeti.polyhedron f c).extremePoints ℝ,
        ∀ x ∈ TauCeti.polyhedron f c, g v ≤ g x := by
  refine ⟨Bool, inferInstance, unitIntervalPolyF, unitIntervalPolyC, fun x ↦ (x 0 - 1 / 2) ^ 2,
    ?_⟩
  have hP_eq : TauCeti.polyhedron unitIntervalPolyF unitIntervalPolyC =
      Set.univ.pi (fun _ : Fin 1 ↦ Set.Icc (0 : ℝ) 1) := by
    ext x
    simp only [TauCeti.mem_polyhedron, Bool.forall_bool, Set.mem_univ_pi, Set.mem_Icc,
      Fin.forall_fin_one, unitIntervalPolyF, unitIntervalPolyC, Bool.cond_true, Bool.cond_false,
      LinearMap.proj_apply, LinearMap.neg_apply, neg_le_neg_iff]
    exact ⟨fun ⟨h1, h0⟩ ↦ ⟨h0, h1⟩, fun ⟨h0, h1⟩ ↦ ⟨h1, h0⟩⟩
  have hP_cpt : IsCompact (TauCeti.polyhedron unitIntervalPolyF unitIntervalPolyC) := by
    rw [hP_eq]
    exact isCompact_univ_pi fun _ ↦ isCompact_Icc
  have h0_mem : (0 : Fin 1 → ℝ) ∈ TauCeti.polyhedron unitIntervalPolyF unitIntervalPolyC := by
    rw [hP_eq]
    intro _ _
    exact ⟨le_rfl, zero_le_one⟩
  let g : (Fin 1 → ℝ) → ℝ := fun x ↦ (x 0 - 1 / 2) ^ 2
  have hnot_att : ¬ ∃ v ∈ (TauCeti.polyhedron unitIntervalPolyF unitIntervalPolyC).extremePoints ℝ,
      ∀ x ∈ TauCeti.polyhedron unitIntervalPolyF unitIntervalPolyC, g v ≤ g x := by
    rintro ⟨v, hv_ext, hv_min⟩
    rw [hP_eq, extremePoints_pi, Set.extremePoints_Icc zero_le_one] at hv_ext
    have hv0 : v 0 = 0 ∨ v 0 = 1 := by simpa using hv_ext 0 (Set.mem_univ 0)
    have hgv : g v = 1 / 4 := by
      rcases hv0 with hv0 | hv0 <;> norm_num [g, hv0]
    let p : Fin 1 → ℝ := fun _ ↦ 1 / 2
    have hp_mem : p ∈ TauCeti.polyhedron unitIntervalPolyF unitIntervalPolyC := by
      rw [hP_eq]
      intro _ _
      norm_num [p]
    have hle := hv_min p hp_mem
    have hgp : g p = 0 := by norm_num [g, p]
    linarith
  have hnot_conc : ¬ ConcaveOn ℝ (TauCeti.polyhedron unitIntervalPolyF unitIntervalPolyC) g :=
    fun hg ↦ hnot_att (exists_mem_extremePoints_le_of_concaveOn_polyhedron hP_cpt ⟨0, h0_mem⟩ hg)
  exact ⟨hP_cpt, ⟨0, h0_mem⟩, fun _ ↦ rfl, hnot_conc, hnot_att⟩

end Witnesses

end Convex
