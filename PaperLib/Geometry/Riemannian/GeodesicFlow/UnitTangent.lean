/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.List.TFAE
public import Mathlib.Dynamics.Flow
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Exponential
public import TauCeti.Geometry.Manifold.Riemannian.Jacobi.Convexity
public import TauCeti.Geometry.Manifold.Riemannian.Jacobi.Space
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.LinearAlgebra.Dimension.Finrank
import TauCeti.Analysis.Calculus.MeanValue
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Compact
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.ConstantSpeed
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Euclidean
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Flow.Basic
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Reparametrization
import TauCeti.Geometry.Manifold.Riemannian.Jacobi.Reparametrization
import TauCeti.Geometry.Manifold.Riemannian.Jacobi.Tangential
import TauCeti.Geometry.Manifold.Riemannian.Jacobi.TwoDim
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Metric
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Polarization
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.Scalar

/-!
# Unit Tangent Bundle, Global Geodesic Flow, and Higher-Rank Geometry

Intrinsic foundations of geodesic flows on complete and compact Riemannian manifolds of nonpositive
sectional curvature: bounded convex functions on `ℝ`, the unit tangent bundle `SM` and flip
involution, global geodesic flows (`completeGeodesicFlow`, `unitGeodesicFlow`, bundled `Flow`s),
stable/unstable/parallel Jacobi fields, the parallel characterization theorem, curvature vanishing,
vector rank decomposition, flow/flip invariance of the regular/higher-rank partition, and Euclidean
witnesses, formalized under standard Lean axioms.

## Main definitions

* `PaperLib.Geometry.Riemannian.UnitTangentBundle`, `PaperLib.Geometry.Riemannian.flipUnitTangent`
* `PaperLib.Geometry.Riemannian.completeGeodesicFlow`,
  `PaperLib.Geometry.Riemannian.unitGeodesicFlow`,
  `PaperLib.Geometry.Riemannian.unitTangentGeodesicFlow`
* `PaperLib.Geometry.Riemannian.HasNonposSectionalCurvature`,
  `PaperLib.Geometry.Riemannian.IsStableJacobiField`,
  `PaperLib.Geometry.Riemannian.IsUnstableJacobiField`,
  `PaperLib.Geometry.Riemannian.IsParallelField`
* `PaperLib.Geometry.Riemannian.vectorRank`, `PaperLib.Geometry.Riemannian.regularSet`,
  `PaperLib.Geometry.Riemannian.higherRankSet`, `PaperLib.Geometry.Riemannian.IsRankOneManifold`

## Main results

* `PaperLib.ConvexOn.antitone_of_bddAbove_Ici`, `PaperLib.ConvexOn.monotone_of_bddAbove_Iic`,
  `PaperLib.ConvexOn.eq_const_of_bddAbove_univ`
* `PaperLib.Geometry.Riemannian.compactSpace_unitTangentBundle`,
  `PaperLib.Geometry.Riemannian.unitGeodesicFlow_add`,
  `PaperLib.Geometry.Riemannian.unitGeodesicFlow_flip`
* `PaperLib.Geometry.Riemannian.IsJacobiFieldOn.bddAbove_norm_tfae`,
  `PaperLib.Geometry.Riemannian.IsJacobiFieldOn.stable_and_unstable_iff_parallel`
* `PaperLib.Geometry.Riemannian.vectorRank_eq_one_add`,
  `PaperLib.Geometry.Riemannian.vectorRank_flipUnitTangent`,
  `PaperLib.Geometry.Riemannian.vectorRank_unitGeodesicFlow`

## References

* Werner Ballmann, Misha Brin, and Patrick Eberlein (1985), *Structure of Manifolds of Nonpositive
  Curvature. I*, Annals of Mathematics, doi:10.2307/1971373.
* Patrick Eberlein and Barrett O'Neill (1973), *Visibility manifolds*, Pacific Journal of
  Mathematics, doi:10.2140/pjm.1973.46.45.
* Gerhard Knieper (1998), *The Uniqueness of the Measure of Maximal Entropy for Geodesic Flows on
  Rank 1 Manifolds*, Annals of Mathematics, doi:10.2307/120995.
* Werner Ballmann (1995), *Lectures on Spaces of Nonpositive Curvature*, Birkhäuser,
  doi:10.1007/978-3-0348-9240-7.
* Gabriel P. Paternain (1999), *Geodesic Flows*, Birkhäuser, doi:10.1007/978-1-4612-1600-1.
* Isaac Chavel (2006), *Riemannian Geometry*, Cambridge University Press,
  doi:10.1017/cbo9780511616822.
-/

public section

open Bundle CovariantDerivative Function Manifold Set
open scoped ContDiff InnerProductSpace Manifold Topology

/-! ### Bounded convex functions on the real line -/

namespace PaperLib.ConvexOn

/-- A convex function on `ℝ` bounded above on `[c, ∞)` is antitone on all of `ℝ`. -/
theorem antitone_of_bddAbove_Ici {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f) {c : ℝ}
    (hbdd : BddAbove (f '' Ici c)) : Antitone f := by
  obtain ⟨M, hM⟩ := hbdd
  intro s t hst
  rcases eq_or_lt_of_le hst with rfl | hlt; · exact le_rfl
  by_contra hgt; push Not at hgt
  have hδ : 0 < f t - f s := sub_pos.mpr hgt
  let u : ℝ := max (max (t + 1) c) (s + (t - s) * (|M - f s| + 1) / (f t - f s))
  have hut : t < u := lt_of_lt_of_le (lt_add_one t) ((le_max_left _ _).trans (le_max_left _ _))
  have hus : 0 < u - s := sub_pos.mpr (hlt.trans hut)
  have hfu : f u ≤ M := hM ⟨u, (le_max_right _ _).trans (le_max_left _ _), rfl⟩
  let a : ℝ := (u - t) / (u - s); let b : ℝ := (t - s) / (u - s)
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr hut.le) hus.le
  have hb : 0 ≤ b := div_nonneg (sub_nonneg.mpr hlt.le) hus.le
  have hab : a + b = 1 := by dsimp only [a, b]; field_simp [hus.ne']; ring
  have hcomb : a * s + b * u = t := by dsimp only [a, b]; field_simp [hus.ne']; ring
  have hconv := hf.2 (mem_univ s) (mem_univ u) ha hb hab
  simp only [smul_eq_mul, hcomb] at hconv
  have hmul : (u - s) * f t ≤ (u - t) * f s + (t - s) * M :=
    (mul_le_mul_of_nonneg_left
      (hconv.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hfu hb))) hus.le).trans_eq
      (by dsimp only [a, b]; field_simp [hus.ne'])
  have hbig : s + (t - s) * (|M - f s| + 1) / (f t - f s) ≤ u := le_max_right _ _
  have hbig' : (t - s) * (|M - f s| + 1) ≤ (u - s) * (f t - f s) :=
    (div_le_iff₀ hδ).mp (by linarith)
  nlinarith [le_abs_self (M - f s), sub_pos.mpr hlt]

/-- A convex function on `ℝ` bounded above on `(-∞, c]` is monotone on all of `ℝ`. -/
theorem monotone_of_bddAbove_Iic {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f) {c : ℝ}
    (hbdd : BddAbove (f '' Iic c)) : Monotone f := by
  let g : ℝ → ℝ := fun x ↦ f (-x)
  have hg : ConvexOn ℝ Set.univ g := ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ by
    simpa only [g, smul_eq_mul, neg_add, mul_neg] using
      hf.2 (mem_univ (-x)) (mem_univ (-y)) ha hb hab⟩
  obtain ⟨M, hM⟩ := hbdd
  have hgbdd : BddAbove (g '' Ici (-c)) :=
    ⟨M, by rintro _ ⟨x, hx, rfl⟩; exact hM ⟨-x, neg_le.mp hx, rfl⟩⟩
  intro s t hst
  simpa only [g, neg_neg] using
    PaperLib.ConvexOn.antitone_of_bddAbove_Ici hg hgbdd (neg_le_neg hst)

/-- A convex function on `ℝ` bounded above on all of `ℝ` is constant. -/
theorem eq_const_of_bddAbove_univ {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f)
    (hbdd : BddAbove (range f)) (s t : ℝ) : f s = f t := by
  have hanti :=
    PaperLib.ConvexOn.antitone_of_bddAbove_Ici hf (hbdd.mono (image_subset_range f (Ici 0)))
  have hmono :=
    PaperLib.ConvexOn.monotone_of_bddAbove_Iic hf (hbdd.mono (image_subset_range f (Iic 0)))
  exact (le_total s t).elim (fun h ↦ le_antisymm (hmono h) (hanti h))
    (fun h ↦ le_antisymm (hanti h) (hmono h))

end PaperLib.ConvexOn

noncomputable section

namespace PaperLib.Geometry.Riemannian

open TauCeti.Manifold

section SharedManifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-! ### Unit tangent bundle and flip involution -/

/-- The **unit tangent set** of a Riemannian manifold, `{z ∈ TM | ‖z.2‖ = 1}`. -/
def unitTangentSet : Set (TangentBundle I M) := {z | ‖z.2‖ = 1}

theorem unitTangentSet_def : unitTangentSet I M = {z : TangentBundle I M | ‖z.2‖ = 1} := by rfl

@[simp, grind =] theorem mem_unitTangentSet_iff {z : TangentBundle I M} :
    z ∈ unitTangentSet I M ↔ ‖z.2‖ = 1 := by rfl

/-- The **unit tangent bundle** `SM` as the subtype `unitTangentSet I M`. -/
abbrev UnitTangentBundle : Type _ := unitTangentSet I M

/-- The unit tangent set is closed in `TangentBundle I M` for any continuous Riemannian metric. -/
theorem isClosed_unitTangentSet [IsManifold I 1 M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] :
    IsClosed (unitTangentSet I M) :=
  isClosed_eq (TauCeti.continuous_norm_bundle E (fun x : M ↦ TangentSpace I x)) continuous_const

/-- The unit tangent set is compact over any compact finite-dimensional Riemannian manifold. -/
theorem isCompact_unitTangentSet [FiniteDimensional ℝ E] [IsManifold I 1 M] [CompactSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] :
    IsCompact (unitTangentSet I M) :=
  (isCompact_univ.norm_le_bundle (F := E) (E := fun x : M ↦ TangentSpace I x) 1).of_isClosed_subset
    (isClosed_unitTangentSet I M) fun _ hz ↦ ⟨mem_univ _, ((mem_unitTangentSet_iff I M).mp hz).le⟩

/-- The unit tangent bundle of a compact finite-dimensional Riemannian manifold is compact. -/
theorem compactSpace_unitTangentBundle [FiniteDimensional ℝ E] [IsManifold I 1 M] [CompactSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] :
    CompactSpace (UnitTangentBundle I M) :=
  isCompact_iff_compactSpace.mp (isCompact_unitTangentSet I M)

/-- The **flip involution** `(p, v) ↦ (p, -v)` on the unit tangent bundle. -/
def flipUnitTangent (v : UnitTangentBundle I M) : UnitTangentBundle I M :=
  ⟨TotalSpace.mk' E v.1.proj (-v.1.2), by simpa only [mem_unitTangentSet_iff, norm_neg] using v.2⟩

section FlipProps
variable {I M}
@[simp, grind =] theorem flipUnitTangent_val (v : UnitTangentBundle I M) :
    (flipUnitTangent I M v).1 = TotalSpace.mk' E v.1.proj (-v.1.2) := by rfl

@[simp, grind =] theorem flipUnitTangent_flipUnitTangent (v : UnitTangentBundle I M) :
    flipUnitTangent I M (flipUnitTangent I M v) = v := by
  apply Subtype.ext; rw [flipUnitTangent_val, flipUnitTangent_val]
  exact TotalSpace.ext rfl (by simp)

/-- The flip involution is continuous on the unit tangent bundle. -/
theorem continuous_flipUnitTangent [IsManifold I ∞ M] : Continuous (flipUnitTangent I M) := by
  have hneg : ContMDiff I.tangent I.tangent ∞
      (fun z : TangentBundle I M ↦ TotalSpace.mk' E z.proj (-z.2)) :=
    ((contMDiff_const (I := I.tangent) (I' := 𝓘(ℝ, ℝ)) (n := ∞) (c := (-1 : ℝ))).smul_totalSpace
      (contMDiff_id (I := I.tangent) (M := TangentBundle I M))).congr fun _ ↦
        TotalSpace.ext rfl (by simp)
  exact Continuous.subtype_mk (hneg.continuous.comp continuous_subtype_val) _

/-- The flip involution as a self-homeomorphism of `UnitTangentBundle I M`. -/
def flipUnitTangentHomeomorph [IsManifold I ∞ M] :
    UnitTangentBundle I M ≃ₜ UnitTangentBundle I M :=
  { toFun := flipUnitTangent I M, invFun := flipUnitTangent I M,
    left_inv := flipUnitTangent_flipUnitTangent, right_inv := flipUnitTangent_flipUnitTangent,
    continuous_toFun := continuous_flipUnitTangent,
    continuous_invFun := continuous_flipUnitTangent }

@[simp, grind =] theorem flipUnitTangentHomeomorph_apply [IsManifold I ∞ M]
    (v : UnitTangentBundle I M) : flipUnitTangentHomeomorph v = flipUnitTangent I M v := by rfl

@[simp, grind =] theorem flipUnitTangentHomeomorph_symm_apply [IsManifold I ∞ M]
    (v : UnitTangentBundle I M) :
    flipUnitTangentHomeomorph.symm v = flipUnitTangent I M v := by rfl
end FlipProps

/-! ### Global geodesic flow on complete and compact Riemannian manifolds -/

section GeodesicFlow
variable [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- The **geodesic flow** on `TM` via maximal integral curves of the geodesic spray. -/
def completeGeodesicFlow (t : ℝ) (z : TangentBundle I M) : TangentBundle I M :=
  maximalIntegralCurve (geodesicSpray I M) z t

theorem completeGeodesicFlow_def (t : ℝ) (z : TangentBundle I M) :
    completeGeodesicFlow I M t z = maximalIntegralCurve (geodesicSpray I M) z t := by rfl

variable {I M}
@[simp, grind =] theorem completeGeodesicFlow_zero (z : TangentBundle I M) :
    completeGeodesicFlow I M 0 z = z := maximalIntegralCurve_zero

@[simp, grind =] theorem completeGeodesicFlow_proj (t : ℝ) (z : TangentBundle I M) :
    (completeGeodesicFlow I M t z).proj = maximalGeodesic I M z.proj z.2 t := by
  cases z; rw [completeGeodesicFlow_def, maximalGeodesic_def]

variable [I.Boundaryless]

private theorem geodesicInterval_eq_univ_of_complete
    (hcomp : ∀ p : M, IsGeodesicallyCompleteAt I M p) (p : M) (v : TangentSpace I p) :
    geodesicInterval I M p v = univ := by
  rw [geodesicInterval_eq_preimage_expDomain, expDomain_eq_univ_iff.2 (hcomp p), preimage_univ]

variable [T2Space M]

/-- Negating the initial velocity reverses the maximal geodesic globally on `ℝ`. -/
theorem maximalGeodesic_neg (p : M) (v : TangentSpace I p) :
    maximalGeodesic I M p (-v) = maximalGeodesic I M p v ∘ fun r : ℝ ↦ -r := by
  funext r
  have hpre : r ∈ geodesicInterval I M p (-v) ↔ -r ∈ geodesicInterval I M p v := by
    simpa only [neg_one_smul, neg_one_mul] using mem_geodesicInterval_smul_iff
      (I := I) (M := M) (p := p) (v := v) (a := -1) (t := r) (by norm_num)
  by_cases hr : r ∈ geodesicInterval I M p (-v)
  · simpa only [neg_one_smul, neg_one_mul, Function.comp_apply] using maximalGeodesic_smul
      (I := I) (M := M) (p := p) (v := v) (a := -1) (t := r) (by simpa only [neg_one_smul] using hr)
  · rw [maximalGeodesic_eq_of_not_mem hr, Function.comp_apply,
      maximalGeodesic_eq_of_not_mem (hpre.not.mp hr)]

/-- Inside the maximal interval, `completeGeodesicFlow t z` lifts `maximalGeodesic`. -/
theorem completeGeodesicFlow_eq_mk_curveVelocity {z : TangentBundle I M} {t : ℝ}
    (ht : t ∈ geodesicInterval I M z.proj z.2) :
    completeGeodesicFlow I M t z = TotalSpace.mk' E (maximalGeodesic I M z.proj z.2 t)
      (curveVelocity I (maximalGeodesic I M z.proj z.2) t) := by
  rw [completeGeodesicFlow_def]; conv_lhs => rw [← TotalSpace.eta z]
  rw [maximalIntegralCurve_geodesicSpray ht,
    curveVelocityWithin_of_mem_nhds (isOpen_geodesicInterval.mem_nhds ht)]

/-- The geodesic flow preserves fiber norms unconditionally. -/
@[simp, grind =] theorem completeGeodesicFlow_norm_snd (t : ℝ) (z : TangentBundle I M) :
    ‖(completeGeodesicFlow I M t z).2‖ = ‖z.2‖ := by
  by_cases ht : t ∈ geodesicInterval I M z.proj z.2
  · rw [completeGeodesicFlow_eq_mk_curveVelocity ht, norm_eq_sqrt_real_inner,
      norm_eq_sqrt_real_inner, inner_curveVelocity_maximalGeodesic_self (I := I) (M := M) ht]
  · have ht' : t ∉ maximalIntegralCurveInterval (geodesicSpray I M) z := by
      rwa [show z = TotalSpace.mk' E z.proj z.2 from (TotalSpace.eta z).symm,
        maximalIntegralCurveInterval_geodesicSpray]
    rw [completeGeodesicFlow_def, maximalIntegralCurve_eq_of_not_mem ht']

/-- Local group law for `completeGeodesicFlow` inside the maximal geodesic interval. -/
theorem completeGeodesicFlow_add_of_mem {z : TangentBundle I M} {s t : ℝ}
    (ht : t ∈ geodesicInterval I M z.proj z.2) (hst : s + t ∈ geodesicInterval I M z.proj z.2) :
    completeGeodesicFlow I M (s + t) z =
      completeGeodesicFlow I M s (completeGeodesicFlow I M t z) := by
  have hmem (u : ℝ) (hu : u ∈ geodesicInterval I M z.proj z.2) :
      u ∈ maximalIntegralCurveInterval (geodesicSpray I M) z := by
    rwa [show z = TotalSpace.mk' E z.proj z.2 from (TotalSpace.eta z).symm,
      maximalIntegralCurveInterval_geodesicSpray]
  rw [completeGeodesicFlow_def, completeGeodesicFlow_def, completeGeodesicFlow_def, add_comm s t]
  exact TauCeti.maximalIntegralCurve_add (contMDiff_one_geodesicSpray (I := I) (M := M))
    (hmem t ht) (hmem (t + s) (add_comm s t ▸ hst))

/-- Global group law for `completeGeodesicFlow` on a geodesically complete manifold. -/
theorem completeGeodesicFlow_add
    (hcomp : ∀ p : M, IsGeodesicallyCompleteAt I M p) (s t : ℝ) (z : TangentBundle I M) :
    completeGeodesicFlow I M (s + t) z =
      completeGeodesicFlow I M s (completeGeodesicFlow I M t z) :=
  completeGeodesicFlow_add_of_mem (geodesicInterval_eq_univ_of_complete hcomp _ _ ▸ mem_univ t)
    (geodesicInterval_eq_univ_of_complete hcomp _ _ ▸ mem_univ (s + t))

/-- Time-reversal identity on `TangentBundle I M`: flipping the velocity reverses the flow. -/
theorem completeGeodesicFlow_neg_flip {z : TangentBundle I M} {t : ℝ}
    (ht : t ∈ geodesicInterval I M z.proj z.2) :
    completeGeodesicFlow I M (-t) (TotalSpace.mk' E z.proj (-z.2)) =
      TotalSpace.mk' E (completeGeodesicFlow I M t z).proj (-(completeGeodesicFlow I M t z).2) := by
  have hneg_mem : -t ∈ geodesicInterval I M z.proj (-z.2) := by
    simpa only [neg_one_smul] using (mem_geodesicInterval_smul_iff (I := I) (M := M) (p := z.proj)
      (v := z.2) (a := -1) (t := -t) (by norm_num)).mpr
      (by simpa only [neg_one_mul, neg_neg] using ht)
  rw [completeGeodesicFlow_eq_mk_curveVelocity hneg_mem,
    completeGeodesicFlow_eq_mk_curveVelocity ht, maximalGeodesic_neg]
  have hmd : MDifferentiableAt 𝓘(ℝ, ℝ) I (maximalGeodesic I M z.proj z.2) (-(-t)) := by
    rw [neg_neg]
    exact ((isGeodesicCurveOnFrom_maximalGeodesic z.proj z.2).isGeodesicCurveOn.contMDiffOn
      |>.contMDiffAt (isOpen_geodesicInterval.mem_nhds ht)).mdifferentiableAt two_ne_zero
  have hvel := curveVelocity_comp (hasDerivAt_neg (-t)) hmd
  simp only [neg_one_smul] at hvel
  change TotalSpace.mk' E (maximalGeodesic I M z.proj z.2 (-(-t)))
      (curveVelocity I (maximalGeodesic I M z.proj z.2 ∘ fun r : ℝ ↦ -r) (-t)) = _
  rw [hvel]; exact congrArg (fun r : ℝ ↦ TotalSpace.mk' E (maximalGeodesic I M z.proj z.2 r)
    (-curveVelocity I (maximalGeodesic I M z.proj z.2) r)) (neg_neg t)

/-- On a geodesically complete manifold, `completeGeodesicFlow` is jointly smooth on `ℝ × TM`. -/
theorem contMDiff_completeGeodesicFlow (hcomp : ∀ p : M, IsGeodesicallyCompleteAt I M p) :
    ContMDiff (𝓘(ℝ, ℝ).prod I.tangent) I.tangent ∞ (uncurry (completeGeodesicFlow I M)) := by
  have hdom : {q : TangentBundle I M × ℝ | q.2 ∈ geodesicInterval I M q.1.proj q.1.2} = univ := by
    ext ⟨z, t⟩; simp [geodesicInterval_eq_univ_of_complete hcomp]
  have hsm := contMDiffOn_maximalIntegralCurve_geodesicSpray (I := I) (M := M)
  rw [hdom, contMDiffOn_univ] at hsm; exact hsm.comp (contMDiff_snd.prodMk contMDiff_fst)

/-- On a geodesically complete manifold, `completeGeodesicFlow` is jointly continuous. -/
theorem continuous_completeGeodesicFlow (hcomp : ∀ p : M, IsGeodesicallyCompleteAt I M p) :
    Continuous (uncurry (completeGeodesicFlow I M)) :=
  (contMDiff_completeGeodesicFlow hcomp).continuous

variable (I M) in
/-- The **geodesic flow** on the tangent bundle as a Mathlib `Flow ℝ (TangentBundle I M)`. -/
def geodesicFlow (hcomp : ∀ p : M, IsGeodesicallyCompleteAt I M p) :
    Flow ℝ (TangentBundle I M) :=
  { toFun := completeGeodesicFlow I M, cont' := continuous_completeGeodesicFlow hcomp,
    map_add' := completeGeodesicFlow_add hcomp, map_zero' := completeGeodesicFlow_zero }

@[simp, grind =] theorem geodesicFlow_apply (hcomp : ∀ p : M, IsGeodesicallyCompleteAt I M p)
    (t : ℝ) (z : TangentBundle I M) :
    geodesicFlow I M hcomp t z = completeGeodesicFlow I M t z := by rfl

variable (I M) in
/-- The **unit-speed geodesic flow** on `UnitTangentBundle I M`. -/
def unitGeodesicFlow (t : ℝ) (v : UnitTangentBundle I M) : UnitTangentBundle I M :=
  ⟨completeGeodesicFlow I M t v.1, by
    rw [mem_unitTangentSet_iff, completeGeodesicFlow_norm_snd]
    exact (mem_unitTangentSet_iff I M).mp v.2⟩

@[simp, grind =] theorem unitGeodesicFlow_val (t : ℝ) (v : UnitTangentBundle I M) :
    (unitGeodesicFlow I M t v).1 = completeGeodesicFlow I M t v.1 := by rfl

@[simp, grind =] theorem unitGeodesicFlow_zero (v : UnitTangentBundle I M) :
    unitGeodesicFlow I M 0 v = v := Subtype.ext (completeGeodesicFlow_zero v.1)

/-- Group law for `unitGeodesicFlow` on a geodesically complete Riemannian manifold. -/
theorem unitGeodesicFlow_add (hcomp : ∀ p : M, IsGeodesicallyCompleteAt I M p)
    (s t : ℝ) (v : UnitTangentBundle I M) :
    unitGeodesicFlow I M (s + t) v = unitGeodesicFlow I M s (unitGeodesicFlow I M t v) :=
  Subtype.ext (completeGeodesicFlow_add hcomp s t v.1)

/-- Group law for `unitGeodesicFlow` on a compact Riemannian manifold. -/
theorem unitGeodesicFlow_add_of_compactSpace [CompactSpace M]
    (s t : ℝ) (v : UnitTangentBundle I M) :
    unitGeodesicFlow I M (s + t) v = unitGeodesicFlow I M s (unitGeodesicFlow I M t v) :=
  unitGeodesicFlow_add (isGeodesicallyCompleteAt_of_compactSpace (I := I) (M := M)) s t v

/-- Local time-reversal symmetry (`flip ∘ φ_t = φ_{-t} ∘ flip`) for `unitGeodesicFlow`. -/
theorem unitGeodesicFlow_flip_of_mem {t : ℝ} {v : UnitTangentBundle I M}
    (ht : t ∈ geodesicInterval I M v.1.proj v.1.2) :
    unitGeodesicFlow I M (-t) (flipUnitTangent I M v) =
      flipUnitTangent I M (unitGeodesicFlow I M t v) :=
  Subtype.ext (completeGeodesicFlow_neg_flip ht)

/-- Global time-reversal symmetry on a geodesically complete Riemannian manifold. -/
theorem unitGeodesicFlow_flip (hcomp : ∀ p : M, IsGeodesicallyCompleteAt I M p)
    (t : ℝ) (v : UnitTangentBundle I M) :
    unitGeodesicFlow I M (-t) (flipUnitTangent I M v) =
      flipUnitTangent I M (unitGeodesicFlow I M t v) :=
  unitGeodesicFlow_flip_of_mem (geodesicInterval_eq_univ_of_complete hcomp _ _ ▸ mem_univ t)

/-- Joint continuity of `unitGeodesicFlow` on `ℝ × SM` for a geodesically complete manifold. -/
theorem continuous_unitGeodesicFlow (hcomp : ∀ p : M, IsGeodesicallyCompleteAt I M p) :
    Continuous (uncurry (unitGeodesicFlow I M)) :=
  Continuous.subtype_mk ((continuous_completeGeodesicFlow hcomp).comp
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))) _

variable (I M) in
/-- The **unit-tangent geodesic flow** as a Mathlib `Flow ℝ (UnitTangentBundle I M)`. -/
def unitTangentGeodesicFlow (hcomp : ∀ p : M, IsGeodesicallyCompleteAt I M p) :
    Flow ℝ (UnitTangentBundle I M) :=
  { toFun := unitGeodesicFlow I M, cont' := continuous_unitGeodesicFlow hcomp,
    map_add' := unitGeodesicFlow_add hcomp, map_zero' := unitGeodesicFlow_zero }

@[simp, grind =] theorem unitTangentGeodesicFlow_apply
    (hcomp : ∀ p : M, IsGeodesicallyCompleteAt I M p) (t : ℝ) (v : UnitTangentBundle I M) :
    unitTangentGeodesicFlow I M hcomp t v = unitGeodesicFlow I M t v := by rfl
end GeodesicFlow

/-! ### Nonpositive sectional curvature and Jacobi fields -/

section FieldPredicates
variable {M}

/-- A tangent field along `γ : ℝ → M` is **orthogonal** if it is orthogonal to `γ'` everywhere. -/
def IsOrthogonalField (γ : ℝ → M) (J : ∀ t : ℝ, TangentSpace I (γ t)) : Prop :=
  ∀ t : ℝ, ⟪J t, curveVelocity I γ t⟫_ℝ = 0

@[grind =] theorem isOrthogonalField_iff (γ : ℝ → M) (J : ∀ t : ℝ, TangentSpace I (γ t)) :
    IsOrthogonalField I γ J ↔ ∀ t : ℝ, ⟪J t, curveVelocity I γ t⟫_ℝ = 0 := by rfl

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- A tangent field along `γ : ℝ → M` is **parallel** if its covariant derivative vanishes. -/
def IsParallelField (γ : ℝ → M) (J : ∀ t : ℝ, TangentSpace I (γ t)) : Prop :=
  ∀ t : ℝ, alongCurve (leviCivitaConnection I M) γ J t = 0

@[grind =] theorem isParallelField_iff (γ : ℝ → M) (J : ∀ t : ℝ, TangentSpace I (γ t)) :
    IsParallelField I γ J ↔ ∀ t : ℝ, alongCurve (leviCivitaConnection I M) γ J t = 0 := by rfl
end FieldPredicates

section NonposCurvature
variable [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- A Riemannian manifold has **nonpositive sectional curvature** if every 2-plane has `K ≤ 0`. -/
def HasNonposSectionalCurvature : Prop :=
  ∀ (x : M) (u v : TangentSpace I x), LinearIndependent ℝ ![u, v] →
    (leviCivitaConnection I M).sectionalCurvature
      (isMetricCompatible_leviCivitaConnection I) x u v ≤ 0

@[grind =] theorem hasNonposSectionalCurvature_iff :
    HasNonposSectionalCurvature I M ↔
      ∀ (x : M) (u v : TangentSpace I x), LinearIndependent ℝ ![u, v] →
        (leviCivitaConnection I M).sectionalCurvature
          (isMetricCompatible_leviCivitaConnection I) x u v ≤ 0 := by rfl

/-- A flat Riemannian manifold has nonpositive sectional curvature. -/
theorem hasNonposSectionalCurvature_of_curvatureTensor_eq_zero
    (hflat : ∀ x : M, (leviCivitaConnection I M).curvatureTensor x = 0) :
    HasNonposSectionalCurvature I M := fun x _ _ _ ↦ by
  rw [sectionalCurvature_apply, hflat x]; simp

variable {M}

/-- A **stable Jacobi field** along `γ` is orthogonal with norm bounded above on `[0, ∞)`. -/
def IsStableJacobiField (γ : ℝ → M) (J : ∀ t : ℝ, TangentSpace I (γ t)) : Prop :=
  IsJacobiFieldOn I γ J univ ∧ IsOrthogonalField I γ J ∧ BddAbove ((fun t : ℝ ↦ ‖J t‖) '' Ici 0)

@[grind =] theorem isStableJacobiField_iff (γ : ℝ → M) (J : ∀ t : ℝ, TangentSpace I (γ t)) :
    IsStableJacobiField I γ J ↔ IsJacobiFieldOn I γ J univ ∧ IsOrthogonalField I γ J ∧
      BddAbove ((fun t : ℝ ↦ ‖J t‖) '' Ici 0) := by rfl

/-- An **unstable Jacobi field** along `γ` is orthogonal with norm bounded above on `(-∞, 0]`. -/
def IsUnstableJacobiField (γ : ℝ → M) (J : ∀ t : ℝ, TangentSpace I (γ t)) : Prop :=
  IsJacobiFieldOn I γ J univ ∧ IsOrthogonalField I γ J ∧ BddAbove ((fun t : ℝ ↦ ‖J t‖) '' Iic 0)

@[grind =] theorem isUnstableJacobiField_iff (γ : ℝ → M) (J : ∀ t : ℝ, TangentSpace I (γ t)) :
    IsUnstableJacobiField I γ J ↔ IsJacobiFieldOn I γ J univ ∧ IsOrthogonalField I γ J ∧
      BddAbove ((fun t : ℝ ↦ ‖J t‖) '' Iic 0) := by rfl

variable {I} {γ : ℝ → M} {J : ∀ t : ℝ, TangentSpace I (γ t)}

/-- Under nonpositive sectional curvature, `‖J‖²` is convex on `ℝ`. -/
theorem IsJacobiFieldOn.convexOn_norm_sq_univ (hJ : IsJacobiFieldOn I γ J univ)
    (hK : HasNonposSectionalCurvature I M) : ConvexOn ℝ univ (fun t : ℝ ↦ ‖J t‖ ^ 2) :=
  hJ.convexOn_norm_sq_of_sectionalCurvature_nonpos isPreconnected_univ fun r _ ↦ hK (γ r)

/-- Under nonpositive sectional curvature, `‖J‖` is convex on `ℝ`. -/
theorem IsJacobiFieldOn.convexOn_norm_univ (hJ : IsJacobiFieldOn I γ J univ)
    (hK : HasNonposSectionalCurvature I M) : ConvexOn ℝ univ (fun t : ℝ ↦ ‖J t‖) :=
  hJ.convexOn_norm_of_sectionalCurvature_nonpos isPreconnected_univ fun r _ ↦ hK (γ r)

/-- Under nonpositive sectional curvature, every stable Jacobi field has antitone norm on `ℝ`. -/
theorem IsStableJacobiField.antitone_norm (hJ : IsStableJacobiField I γ J)
    (hK : HasNonposSectionalCurvature I M) : Antitone (fun t : ℝ ↦ ‖J t‖) :=
  PaperLib.ConvexOn.antitone_of_bddAbove_Ici (IsJacobiFieldOn.convexOn_norm_univ hJ.1 hK) hJ.2.2

/-- Under nonpositive sectional curvature, every unstable Jacobi field has monotone norm on `ℝ`. -/
theorem IsUnstableJacobiField.monotone_norm (hJ : IsUnstableJacobiField I γ J)
    (hK : HasNonposSectionalCurvature I M) : Monotone (fun t : ℝ ↦ ‖J t‖) :=
  PaperLib.ConvexOn.monotone_of_bddAbove_Iic (IsJacobiFieldOn.convexOn_norm_univ hJ.1 hK) hJ.2.2

/-- A parallel Jacobi field along an all-time geodesic has constant norm. -/
theorem IsJacobiFieldOn.norm_const_of_isParallelField (hJ : IsJacobiFieldOn I γ J univ)
    (hpar : IsParallelField I γ J) (s t : ℝ) : ‖J s‖ = ‖J t‖ :=
  (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp <|
    IsPreconnected.eq_of_hasDerivWithinAt_zero isPreconnected_univ (fun r _ ↦ by
      have hd := hJ.hasDerivWithinAt_norm_sq (mem_univ r)
      rwa [alongCurveWithin_univ, hpar r, inner_zero_left, mul_zero] at hd)
      (mem_univ s) (mem_univ t)

/-- **Parallel Characterization Theorem**: in `K ≤ 0`, `‖J‖` bounded iff constant iff parallel. -/
theorem IsJacobiFieldOn.bddAbove_norm_tfae (hJ : IsJacobiFieldOn I γ J univ)
    (hK : HasNonposSectionalCurvature I M) :
    List.TFAE [BddAbove (range (fun t : ℝ ↦ ‖J t‖)), ∀ s t : ℝ, ‖J s‖ = ‖J t‖,
      IsParallelField I γ J] := by
  tfae_have 1 → 2 := fun hbdd s t ↦
    PaperLib.ConvexOn.eq_const_of_bddAbove_univ (IsJacobiFieldOn.convexOn_norm_univ hJ hK) hbdd s t
  tfae_have 2 → 3 := fun hconst t ↦ by
    have hinner (r : ℝ) : ⟪alongCurveWithin (leviCivitaConnection I M) γ J univ r, J r⟫_ℝ = 0 := by
      have hsq : HasDerivWithinAt (fun u : ℝ ↦ ‖J u‖ ^ 2) 0 univ r :=
        (hasDerivWithinAt_const r univ (‖J 0‖ ^ 2)).congr_of_mem
          (fun u _ ↦ by rw [hconst u 0]) (mem_univ r)
      linarith [(uniqueDiffOn_univ r (mem_univ r)).eq_deriv _
        (hJ.hasDerivWithinAt_norm_sq (mem_univ r)) hsq]
    have h2 := (uniqueDiffOn_univ t (mem_univ t)).eq_deriv _
      (hJ.hasDerivWithinAt_inner_alongCurveWithin_self (mem_univ t))
      ((hasDerivWithinAt_const t univ (0 : ℝ)).congr_of_mem (fun r _ ↦ hinner r) (mem_univ t))
    have hc := ((leviCivitaConnection I M).forall_sectionalCurvature_le_iff
      (isMetricCompatible_leviCivitaConnection I) (γ t) 0).1 (hK (γ t))
      (J t) (curveVelocityWithin I γ univ t)
    simp only [zero_mul] at hc; rw [← alongCurveWithin_univ]
    exact norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp
      (le_antisymm (by linarith) (sq_nonneg _)))
  tfae_have 3 → 2 := fun hpar s t ↦
    IsJacobiFieldOn.norm_const_of_isParallelField hJ hpar s t
  tfae_have 2 → 1 := fun hconst ↦ ⟨‖J 0‖, by rintro _ ⟨t, rfl⟩; dsimp only; rw [hconst t 0]⟩
  tfae_finish

/-- In `K ≤ 0`, an orthogonal Jacobi field is both stable and unstable iff it is parallel. -/
theorem IsJacobiFieldOn.stable_and_unstable_iff_parallel (hJ : IsJacobiFieldOn I γ J univ)
    (horth : IsOrthogonalField I γ J) (hK : HasNonposSectionalCurvature I M) :
    (IsStableJacobiField I γ J ∧ IsUnstableJacobiField I γ J) ↔ IsParallelField I γ J := by
  have hbdd_iff : BddAbove (range (fun t : ℝ ↦ ‖J t‖)) ↔
      BddAbove ((fun t : ℝ ↦ ‖J t‖) '' Ici 0) ∧ BddAbove ((fun t : ℝ ↦ ‖J t‖) '' Iic 0) :=
    ⟨fun h ↦ ⟨h.mono (image_subset_range _ _), h.mono (image_subset_range _ _)⟩,
      fun ⟨⟨M₁, hM₁⟩, ⟨M₂, hM₂⟩⟩ ↦ ⟨max M₁ M₂, by
        rintro _ ⟨t, rfl⟩
        exact (le_total 0 t).elim (fun ht ↦ (hM₁ ⟨t, ht, rfl⟩).trans (le_max_left _ _))
          (fun ht ↦ (hM₂ ⟨t, ht, rfl⟩).trans (le_max_right _ _))⟩⟩
  have hpar := (IsJacobiFieldOn.bddAbove_norm_tfae hJ hK).out 1 3
  rw [← hpar, hbdd_iff, isStableJacobiField_iff, isUnstableJacobiField_iff]
  simp only [hJ, horth, true_and]

/-- Along any geodesic, a parallel Jacobi field satisfies `R(J(t), γ'(t))γ'(t) = 0` everywhere. -/
theorem IsJacobiFieldOn.curvatureTensor_eq_zero_of_isParallelField
    (hJ : IsJacobiFieldOn I γ J univ) (hpar : IsParallelField I γ J) (t : ℝ) :
    (leviCivitaConnection I M).curvatureTensor (γ t) (J t)
      (curveVelocity I γ t) (curveVelocity I γ t) = 0 := by
  have heq := hJ.equation t (mem_univ t)
  have hzero : alongCurveWithin (leviCivitaConnection I M) γ J univ = fun _ ↦ 0 :=
    funext fun r ↦ by rw [alongCurveWithin_univ]; exact hpar r
  rwa [hzero, alongCurveWithin_zero, zero_add, curveVelocityWithin_univ] at heq

/-- Along any geodesic, `K(J(t), γ'(t)) = 0` for a parallel Jacobi field `J`. -/
theorem IsJacobiFieldOn.sectionalCurvature_eq_zero_of_isParallelField
    (hJ : IsJacobiFieldOn I γ J univ) (hpar : IsParallelField I γ J) (t : ℝ) :
    (leviCivitaConnection I M).sectionalCurvature
      (isMetricCompatible_leviCivitaConnection I) (γ t) (J t) (curveVelocity I γ t) = 0 := by
  rw [sectionalCurvature_apply,
    IsJacobiFieldOn.curvatureTensor_eq_zero_of_isParallelField hJ hpar t,
    inner_zero_left, zero_div]

/-- On a surface, a nonzero parallel orthogonal Jacobi field forces `scalarCurvature = 0`. -/
theorem IsJacobiFieldOn.scalarCurvature_eq_zero_of_isParallelField_finrank_two
    (hJ : IsJacobiFieldOn I γ J univ) (horth : IsOrthogonalField I γ J)
    (hpar : IsParallelField I γ J) {t₀ : ℝ} (hJ0 : J t₀ ≠ 0) (hunit : ‖curveVelocity I γ t₀‖ = 1)
    (hdim : ∀ t : ℝ, Module.finrank ℝ (TangentSpace I (γ t)) = 2) (t : ℝ) :
    (leviCivitaConnection I M).scalarCurvature (γ t) = 0 := by
  have hJt : J t ≠ 0 := fun hz ↦ hJ0 (norm_eq_zero.mp (by
    have hc := IsJacobiFieldOn.norm_const_of_isParallelField hJ hpar t₀ t
    rwa [hz, norm_zero] at hc))
  have hunit_t : ‖curveVelocity I γ t‖ = 1 :=
    ((isGeodesicCurveOn_univ.mp hJ.isGeodesicCurveOn).norm_curveVelocity_eq t t₀).trans hunit
  have heq := hJ.deriv_deriv_norm_add_scalarCurvature_div_two_mul isOpen_univ (mem_univ t) hJt
    (hdim t) (by simpa only [curveVelocityWithin_univ] using hunit_t)
    (by simpa only [curveVelocityWithin_univ] using horth t)
    (by rw [alongCurveWithin_univ, hpar t, inner_zero_left])
  rw [show (fun r : ℝ ↦ ‖J r‖) = fun _ ↦ ‖J t₀‖ from
    funext fun r ↦ IsJacobiFieldOn.norm_const_of_isParallelField hJ hpar r t₀] at heq
  simp only [deriv_const', zero_add, mul_eq_zero] at heq
  exact heq.elim (fun h ↦ by linarith) fun hz ↦ absurd (norm_eq_zero.mp hz) hJt

/-- On a surface, a nonzero parallel orthogonal Jacobi field forces `K = 0` everywhere along `γ`. -/
theorem IsJacobiFieldOn.sectionalCurvature_eq_zero_everywhere_of_finrank_two
    (hJ : IsJacobiFieldOn I γ J univ) (horth : IsOrthogonalField I γ J)
    (hpar : IsParallelField I γ J) {t₀ : ℝ} (hJ0 : J t₀ ≠ 0) (hunit : ‖curveVelocity I γ t₀‖ = 1)
    (hdim : ∀ t : ℝ, Module.finrank ℝ (TangentSpace I (γ t)) = 2)
    (t : ℝ) (u w : TangentSpace I (γ t)) (hli : LinearIndependent ℝ ![u, w]) :
    (leviCivitaConnection I M).sectionalCurvature
      (isMetricCompatible_leviCivitaConnection I) (γ t) u w = 0 := by
  have hK := ((leviCivitaConnection I M).hasSectionalCurvatureAt_scalarCurvature_div_two
    (isMetricCompatible_leviCivitaConnection I) (hdim t)).sectionalCurvature_eq u w hli
  rw [hK, IsJacobiFieldOn.scalarCurvature_eq_zero_of_isParallelField_finrank_two
    hJ horth hpar hJ0 hunit hdim t, zero_div]
end NonposCurvature

/-! ### Rank of a unit vector, regular set, higher-rank set, and rank-one manifolds -/

section VectorRank

variable [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

section GeneralGeodesic
variable {I M}

/-- The subspace of **parallel Jacobi fields** along a geodesic `γ` on a parameter set `s`. -/
def parallelJacobiSubspaceOn {γ : ℝ → M} {s : Set ℝ} (hγ : IsGeodesicCurveOn I γ s) :
    Submodule ℝ (jacobiFieldSpace hγ) where
  carrier := {V | ∀ t ∈ s, alongCurveWithin (leviCivitaConnection I M) γ V.val s t = 0}
  zero_mem' _ _ := alongCurveWithin_zero (leviCivitaConnection I M) γ s _
  add_mem' {V W} hV hW t ht := by
    change alongCurveWithin (leviCivitaConnection I M) γ (fun r ↦ V.val r + W.val r) s t = 0
    rw [alongCurveWithin_add _ γ V.val W.val s
      ((isJacobiFieldOn_of_mem_jacobiFieldSpace V).differentiableWithinAt_sectionCoord ht)
      ((isJacobiFieldOn_of_mem_jacobiFieldSpace W).differentiableWithinAt_sectionCoord ht),
      hV t ht, hW t ht, add_zero]
  smul_mem' c {V} hV t ht := by
    change alongCurveWithin (leviCivitaConnection I M) γ (fun r ↦ c • V.val r) s t = 0
    rw [alongCurveWithin_const_smul, hV t ht, smul_zero]

@[simp, grind =] theorem mem_parallelJacobiSubspaceOn {γ : ℝ → M} {s : Set ℝ}
    {hγ : IsGeodesicCurveOn I γ s} {V : jacobiFieldSpace hγ} :
    V ∈ parallelJacobiSubspaceOn hγ ↔
      ∀ t ∈ s, alongCurveWithin (leviCivitaConnection I M) γ V.val s t = 0 := by rfl

/-- The subspace of **parallel orthogonal Jacobi fields** along a geodesic `γ` on `s`. -/
def parallelOrthogonalJacobiSubspaceOn {γ : ℝ → M} {s : Set ℝ} (hγ : IsGeodesicCurveOn I γ s) :
    Submodule ℝ (jacobiFieldSpace hγ) :=
  parallelJacobiSubspaceOn hγ ⊓
    { carrier := {V | ∀ t ∈ s, ⟪V.val t, curveVelocityWithin I γ s t⟫_ℝ = 0}
      zero_mem' := fun _ _ ↦ inner_zero_left _
      add_mem' := fun {V W} hV hW t ht ↦ by
        change ⟪V.val t + W.val t, curveVelocityWithin I γ s t⟫_ℝ = 0
        rw [inner_add_left, hV t ht, hW t ht, add_zero]
      smul_mem' := fun c {V} hV t ht ↦ by
        change ⟪c • V.val t, curveVelocityWithin I γ s t⟫_ℝ = 0
        rw [real_inner_smul_left, hV t ht, mul_zero] }

@[simp, grind =] theorem mem_parallelOrthogonalJacobiSubspaceOn {γ : ℝ → M} {s : Set ℝ}
    {hγ : IsGeodesicCurveOn I γ s} {V : jacobiFieldSpace hγ} :
    V ∈ parallelOrthogonalJacobiSubspaceOn hγ ↔
      (∀ t ∈ s, alongCurveWithin (leviCivitaConnection I M) γ V.val s t = 0) ∧
      (∀ t ∈ s, ⟪V.val t, curveVelocityWithin I γ s t⟫_ℝ = 0) := by rfl

/-- Evaluation of a parallel Jacobi field at `a` as a linear map into `TangentSpace I (γ a)`. -/
def parallelJacobiEvalAt {γ : ℝ → M} {s : Set ℝ} (hγ : IsGeodesicCurveOn I γ s) (a : ℝ) :
    parallelJacobiSubspaceOn hγ →ₗ[ℝ] TangentSpace I (γ a) :=
  { toFun := fun V ↦ V.val.val a, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

@[simp, grind =] theorem parallelJacobiEvalAt_apply {γ : ℝ → M} {s : Set ℝ}
    (hγ : IsGeodesicCurveOn I γ s) (a : ℝ) (V : parallelJacobiSubspaceOn hγ) :
    parallelJacobiEvalAt hγ a V = V.val.val a := by rfl

/-- On a preconnected set, a parallel Jacobi field is uniquely determined by its value at `a`. -/
theorem parallelJacobiEvalAt_injective {γ : ℝ → M} {s : Set ℝ} (hγ : IsGeodesicCurveOn I γ s)
    (hs : IsPreconnected s) {a : ℝ} (ha : a ∈ s) : Injective (parallelJacobiEvalAt hγ a) := by
  intro V W hVW
  apply Subtype.ext; apply jacobiInitialData_injective hγ hs ha
  rw [jacobiInitialData_apply, jacobiInitialData_apply]
  exact Prod.ext (by simpa only [parallelJacobiEvalAt_apply] using hVW)
    (by rw [(mem_parallelJacobiSubspaceOn.mp V.property) a ha,
      (mem_parallelJacobiSubspaceOn.mp W.property) a ha])

/-- The space of parallel Jacobi fields is finite-dimensional on any nonempty preconnected set. -/
theorem finiteDimensional_parallelJacobiSubspaceOn {γ : ℝ → M} {s : Set ℝ}
    (hγ : IsGeodesicCurveOn I γ s) (hs : IsPreconnected s) {a : ℝ} (ha : a ∈ s) :
    FiniteDimensional ℝ (parallelJacobiSubspaceOn hγ) :=
  FiniteDimensional.of_injective _ (parallelJacobiEvalAt_injective hγ hs ha)

/-- The dimension of the parallel Jacobi subspace is at most the manifold dimension. -/
theorem finrank_parallelJacobiSubspaceOn_le {γ : ℝ → M} {s : Set ℝ}
    (hγ : IsGeodesicCurveOn I γ s) (hs : IsPreconnected s) {a : ℝ} (ha : a ∈ s) :
    Module.finrank ℝ (parallelJacobiSubspaceOn hγ) ≤ Module.finrank ℝ E := by
  have := finiteDimensional_parallelJacobiSubspaceOn hγ hs ha
  simpa only [TauCeti.finrank_tangentSpace] using
    LinearMap.finrank_le_finrank_of_injective (parallelJacobiEvalAt_injective hγ hs ha)

private theorem finrank_parallelJacobiSubspaceOn_congr
    {γ₁ γ₂ : ℝ → M} (hγeq : γ₁ = γ₂) {s₁ s₂ : Set ℝ} (hseq : s₁ = s₂)
    (hγ₁ : IsGeodesicCurveOn I γ₁ s₁) (hγ₂ : IsGeodesicCurveOn I γ₂ s₂) :
    Module.finrank ℝ (parallelJacobiSubspaceOn hγ₁) =
      Module.finrank ℝ (parallelJacobiSubspaceOn hγ₂) := by subst hγeq; subst hseq; rfl

private theorem finrank_parallelJacobiSubspaceOn_le_of_affine
    {γ : ℝ → M} {s u : Set ℝ} (hγ : IsGeodesicCurveOn I γ s)
    (a b : ℝ) (ha : a ≠ 0) (hu_pre : u = (fun r : ℝ ↦ a * r + b) ⁻¹' s)
    (hu_diff : UniqueDiffOn ℝ u) (hu_conn : IsPreconnected u) {t₀ : ℝ} (ht₀ : t₀ ∈ u) :
    Module.finrank ℝ (parallelJacobiSubspaceOn hγ) ≤
      Module.finrank ℝ (parallelJacobiSubspaceOn
        (hγ.comp_affine a b hu_diff (by rw [hu_pre]; exact fun _ h ↦ h))) := by
  have hmaps : MapsTo (fun r : ℝ ↦ a * r + b) u s := by rw [hu_pre]; exact fun _ h ↦ h
  set hγ' := hγ.comp_affine a b hu_diff hmaps
  have := finiteDimensional_parallelJacobiSubspaceOn hγ' hu_conn ht₀
  let pull (V : jacobiFieldSpace hγ) : jacobiFieldSpace hγ' :=
    ((isJacobiFieldOn_of_mem_jacobiFieldSpace V).comp_affine a b hu_diff hmaps).toJacobiFieldSpace
  have hpull (V : jacobiFieldSpace hγ) {t : ℝ} (ht : t ∈ u) :
      (pull V).val t = V.val (a * t + b) := IsJacobiFieldOn.toJacobiFieldSpace_apply _ ht
  let φ : parallelJacobiSubspaceOn hγ →ₗ[ℝ] parallelJacobiSubspaceOn hγ' :=
    { toFun := fun V ↦ ⟨pull V.val, fun t ht ↦ by
        rw [IsJacobiFieldOn.alongCurveWithin_toJacobiFieldSpace _ ht,
          (isJacobiFieldOn_of_mem_jacobiFieldSpace V.val).alongCurveWithin_comp_affine
            a b hu_diff hmaps ht,
          (mem_parallelJacobiSubspaceOn.mp V.property) (a * t + b) (hmaps ht), smul_zero]⟩,
      map_add' := fun V W ↦ Subtype.ext (jacobiFieldSpace_ext fun t ht ↦ by
        change (pull (V.val + W.val)).val t = (pull V.val).val t + (pull W.val).val t
        rw [hpull (V.val + W.val) ht, hpull V.val ht, hpull W.val ht]; rfl),
      map_smul' := fun c V ↦ Subtype.ext (jacobiFieldSpace_ext fun t ht ↦ by
        change (pull (c • V.val)).val t = c • (pull V.val).val t
        rw [hpull (c • V.val) ht, hpull V.val ht]; rfl) }
  refine LinearMap.finrank_le_finrank_of_injective (f := φ) fun V W hVW ↦
    Subtype.ext (jacobiFieldSpace_ext fun r hr ↦ ?_)
  let t : ℝ := (r - b) / a
  have htr : a * t + b = r := by dsimp only [t]; field_simp [ha]; ring
  have htu : t ∈ u := by rw [hu_pre, mem_preimage, htr]; exact hr
  have hev : (pull V.val).val t = (pull W.val).val t :=
    congrArg (fun X : parallelJacobiSubspaceOn hγ' ↦ X.val.val t) hVW
  rwa [hpull V.val htu, hpull W.val htu, htr] at hev

/-- Where `γ'(a) ≠ 0`, parallel Jacobi fields split as the velocity line plus orthogonal ones. -/
theorem finrank_parallelJacobiSubspaceOn_eq_one_add [I.Boundaryless] {γ : ℝ → M} {s : Set ℝ}
    (hγ : IsGeodesicCurveOn I γ s) (hs : IsPreconnected s) {a : ℝ} (ha : a ∈ s)
    (hv : curveVelocityWithin I γ s a ≠ 0) :
    Module.finrank ℝ (parallelJacobiSubspaceOn hγ) =
      1 + Module.finrank ℝ (parallelOrthogonalJacobiSubspaceOn hγ) := by
  have := finiteDimensional_parallelJacobiSubspaceOn hγ hs ha
  let velJ := (hγ.isJacobiFieldOn_affine_smul_curveVelocityWithin 1 0).toJacobiFieldSpace
  have hvel : velJ ∈ parallelJacobiSubspaceOn hγ := fun t ht ↦ by
    rw [IsJacobiFieldOn.alongCurveWithin_toJacobiFieldSpace _ ht,
      show (fun r ↦ ((1 : ℝ) + 0 * r) • curveVelocityWithin I γ s r) =
        curveVelocityWithin I γ s from funext fun _ ↦ by simp, ← accelerationWithin_def]
    exact hγ.accelerationWithin_eq_zero t ht
  let ψ : parallelJacobiSubspaceOn hγ →ₗ[ℝ] ℝ :=
    { toFun := fun V ↦ ⟪V.val.val a, curveVelocityWithin I γ s a⟫_ℝ,
      map_add' := fun _ _ ↦ inner_add_left _ _ _,
      map_smul' := fun _ _ ↦ real_inner_smul_left _ _ _ }
  have hψ_vel : ψ ⟨velJ, hvel⟩ = ‖curveVelocityWithin I γ s a‖ ^ 2 := by
    change ⟪velJ.val a, curveVelocityWithin I γ s a⟫_ℝ = _
    rw [show velJ.val a = curveVelocityWithin I γ s a by
      simpa only [zero_mul, add_zero, one_smul] using IsJacobiFieldOn.toJacobiFieldSpace_apply
        (hγ.isJacobiFieldOn_affine_smul_curveVelocityWithin 1 0) ha, real_inner_self_eq_norm_sq]
  have hsurj : LinearMap.range ψ = ⊤ := eq_top_iff.mpr fun r _ ↦
    ⟨(r / ‖curveVelocityWithin I γ s a‖ ^ 2) • ⟨velJ, hvel⟩, by
      rw [map_smul, smul_eq_mul, hψ_vel,
        div_mul_cancel₀ r (pow_ne_zero 2 (norm_ne_zero_iff.mpr hv))]⟩
  let e : LinearMap.ker ψ ≃ₗ[ℝ] parallelOrthogonalJacobiSubspaceOn hγ :=
    { toFun := fun ⟨V, hV⟩ ↦ ⟨V.val, mem_parallelOrthogonalJacobiSubspaceOn.mpr
        ⟨mem_parallelJacobiSubspaceOn.mp V.property,
          ((isJacobiFieldOn_of_mem_jacobiFieldSpace V.val)
            |>.forall_inner_curveVelocityWithin_eq_zero_iff hs ha).mpr
            ⟨hV, by rw [(mem_parallelJacobiSubspaceOn.mp V.property) a ha, inner_zero_left]⟩⟩⟩,
      invFun := fun ⟨V, hV⟩ ↦ let ⟨hVp, hVo⟩ := mem_parallelOrthogonalJacobiSubspaceOn.mp hV
        ⟨⟨V, mem_parallelJacobiSubspaceOn.mpr hVp⟩, hVo a ha⟩,
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl, right_inv := fun ⟨_, _⟩ ↦ rfl,
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hrn := LinearMap.finrank_range_add_finrank_ker
    (K := ℝ) (V := ↥(parallelJacobiSubspaceOn hγ)) (V₂ := ℝ) ψ
  rw [hsurj, finrank_top, Module.finrank_self, e.finrank_eq] at hrn; exact hrn.symm
end GeneralGeodesic

variable [I.Boundaryless]

/-- The **parallel Jacobi subspace** along the maximal geodesic of a unit tangent vector `v`. -/
def parallelJacobiSubspace (v : UnitTangentBundle I M) :
    Submodule ℝ (jacobiFieldSpace
      (isGeodesicCurveOnFrom_maximalGeodesic (I := I) (M := M) v.1.proj v.1.2).isGeodesicCurveOn) :=
  parallelJacobiSubspaceOn
    (isGeodesicCurveOnFrom_maximalGeodesic (I := I) (M := M) v.1.proj v.1.2).isGeodesicCurveOn

theorem parallelJacobiSubspace_def (v : UnitTangentBundle I M) :
    parallelJacobiSubspace I M v = parallelJacobiSubspaceOn
      (isGeodesicCurveOnFrom_maximalGeodesic (I := I) (M := M) v.1.proj v.1.2).isGeodesicCurveOn :=
  by rfl

@[simp, grind =] theorem mem_parallelJacobiSubspace_iff {v : UnitTangentBundle I M}
    {V : jacobiFieldSpace (isGeodesicCurveOnFrom_maximalGeodesic
      (I := I) (M := M) v.1.proj v.1.2).isGeodesicCurveOn} :
    V ∈ parallelJacobiSubspace I M v ↔
      V ∈ parallelJacobiSubspaceOn (isGeodesicCurveOnFrom_maximalGeodesic
        (I := I) (M := M) v.1.proj v.1.2).isGeodesicCurveOn := by rfl

/-- The **parallel orthogonal Jacobi subspace** along the maximal geodesic of `v`. -/
def parallelOrthogonalJacobiSubspace (v : UnitTangentBundle I M) :
    Submodule ℝ (jacobiFieldSpace
      (isGeodesicCurveOnFrom_maximalGeodesic (I := I) (M := M) v.1.proj v.1.2).isGeodesicCurveOn) :=
  parallelOrthogonalJacobiSubspaceOn
    (isGeodesicCurveOnFrom_maximalGeodesic (I := I) (M := M) v.1.proj v.1.2).isGeodesicCurveOn

theorem parallelOrthogonalJacobiSubspace_def (v : UnitTangentBundle I M) :
    parallelOrthogonalJacobiSubspace I M v = parallelOrthogonalJacobiSubspaceOn
      (isGeodesicCurveOnFrom_maximalGeodesic (I := I) (M := M) v.1.proj v.1.2).isGeodesicCurveOn :=
  by rfl

@[simp, grind =] theorem mem_parallelOrthogonalJacobiSubspace_iff {v : UnitTangentBundle I M}
    {V : jacobiFieldSpace (isGeodesicCurveOnFrom_maximalGeodesic
      (I := I) (M := M) v.1.proj v.1.2).isGeodesicCurveOn} :
    V ∈ parallelOrthogonalJacobiSubspace I M v ↔
      V ∈ parallelOrthogonalJacobiSubspaceOn (isGeodesicCurveOnFrom_maximalGeodesic
        (I := I) (M := M) v.1.proj v.1.2).isGeodesicCurveOn := by rfl

/-- The **rank** of a unit tangent vector `v`, i.e. the dimension of its parallel Jacobi space. -/
def vectorRank (v : UnitTangentBundle I M) : ℕ := Module.finrank ℝ (parallelJacobiSubspace I M v)

theorem vectorRank_def (v : UnitTangentBundle I M) :
    vectorRank I M v = Module.finrank ℝ (parallelJacobiSubspace I M v) := by rfl

/-- The **regular set** `ℛ` of unit tangent vectors of rank one. -/
def regularSet : Set (UnitTangentBundle I M) := {v | vectorRank I M v = 1}

theorem regularSet_def :
    regularSet I M = {v : UnitTangentBundle I M | vectorRank I M v = 1} := by rfl

@[simp, grind =] theorem mem_regularSet_iff {v : UnitTangentBundle I M} :
    v ∈ regularSet I M ↔ vectorRank I M v = 1 := by rfl

/-- The **higher-rank (singular) set** `ℋ` of unit tangent vectors of rank `> 1`. -/
def higherRankSet : Set (UnitTangentBundle I M) := {v | 1 < vectorRank I M v}

theorem higherRankSet_def :
    higherRankSet I M = {v : UnitTangentBundle I M | 1 < vectorRank I M v} := by rfl

@[simp, grind =] theorem mem_higherRankSet_iff {v : UnitTangentBundle I M} :
    v ∈ higherRankSet I M ↔ 1 < vectorRank I M v := by rfl

/-- A Riemannian manifold is **rank-one** if `regularSet I M` is nonempty. -/
def IsRankOneManifold : Prop := (regularSet I M).Nonempty

@[grind =] theorem isRankOneManifold_iff :
    IsRankOneManifold I M ↔ ∃ v : UnitTangentBundle I M, vectorRank I M v = 1 := by rfl

variable {I M}

/-- **Algebraic rank decomposition**: `vectorRank = 1 + finrank` of orthogonal parallel fields. -/
theorem vectorRank_eq_one_add (v : UnitTangentBundle I M) :
    vectorRank I M v = 1 + Module.finrank ℝ (parallelOrthogonalJacobiSubspace I M v) := by
  have hgeo := isGeodesicCurveOnFrom_maximalGeodesic (I := I) (M := M) v.1.proj v.1.2
  have hv_ne : curveVelocityWithin I (maximalGeodesic I M v.1.proj v.1.2)
      (geodesicInterval I M v.1.proj v.1.2) 0 ≠ 0 := fun hz ↦ by
    have h0 := congrArg (fun z : TangentBundle I M ↦ ‖z.2‖) hgeo.initial_eq
    rw [(mem_unitTangentSet_iff I M).mp v.2, hz, norm_zero] at h0; norm_num at h0
  exact finrank_parallelJacobiSubspaceOn_eq_one_add hgeo.isGeodesicCurveOn
    isPreconnected_geodesicInterval zero_mem_geodesicInterval hv_ne

/-- Every unit tangent vector has rank at least `1`. -/
theorem one_le_vectorRank (v : UnitTangentBundle I M) : 1 ≤ vectorRank I M v := by
  rw [vectorRank_eq_one_add]; exact Nat.le_add_right 1 _

/-- Every unit tangent vector has rank at most the dimension of the manifold. -/
theorem vectorRank_le_finrank (v : UnitTangentBundle I M) :
    vectorRank I M v ≤ Module.finrank ℝ E :=
  finrank_parallelJacobiSubspaceOn_le
    (isGeodesicCurveOnFrom_maximalGeodesic v.1.proj v.1.2).isGeodesicCurveOn
    isPreconnected_geodesicInterval zero_mem_geodesicInterval

/-- A unit vector has rank `1` iff its orthogonal parallel Jacobi subspace is trivial. -/
theorem vectorRank_eq_one_iff (v : UnitTangentBundle I M) :
    vectorRank I M v = 1 ↔ parallelOrthogonalJacobiSubspace I M v = ⊥ := by
  have hgeo := isGeodesicCurveOnFrom_maximalGeodesic (I := I) (M := M) v.1.proj v.1.2
  have := finiteDimensional_jacobiFieldSpace hgeo.isGeodesicCurveOn
    isPreconnected_geodesicInterval zero_mem_geodesicInterval
  rw [vectorRank_eq_one_add]
  exact ⟨fun h ↦ Submodule.finrank_eq_zero.mp (by omega), fun h ↦ by rw [h, finrank_bot, add_zero]⟩

/-- A unit vector has rank `> 1` iff it admits a nonzero parallel orthogonal Jacobi field. -/
theorem one_lt_vectorRank_iff (v : UnitTangentBundle I M) :
    1 < vectorRank I M v ↔ ∃ J : parallelOrthogonalJacobiSubspace I M v, J ≠ 0 := by
  refine ⟨fun h ↦ ?_, fun ⟨J, hJ⟩ ↦ ?_⟩
  · obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot fun hbot ↦ by
      have := (vectorRank_eq_one_iff v).mpr hbot; omega
    exact ⟨⟨x, hx⟩, fun hz ↦ hx0 (congrArg Subtype.val hz)⟩
  · by_contra hle
    have hbot := (vectorRank_eq_one_iff v).mp
      (le_antisymm (Nat.le_of_not_lt hle) (one_le_vectorRank v))
    exact hJ (Subtype.ext ((Submodule.mem_bot ℝ).mp (hbot ▸ J.property)))

/-- `regularSet` and `higherRankSet` are disjoint. -/
theorem disjoint_regularSet_higherRankSet : Disjoint (regularSet I M) (higherRankSet I M) := by
  rw [Set.disjoint_iff]
  intro v ⟨h1, h2⟩; rw [mem_regularSet_iff] at h1; rw [mem_higherRankSet_iff] at h2; omega

@[simp] theorem regularSet_inter_higherRankSet : regularSet I M ∩ higherRankSet I M = ∅ :=
  disjoint_regularSet_higherRankSet.inter_eq

@[simp] theorem regularSet_union_higherRankSet : regularSet I M ∪ higherRankSet I M = univ := by
  ext v; simp only [mem_union, mem_regularSet_iff, mem_higherRankSet_iff, mem_univ, iff_true]
  exact (eq_or_lt_of_le (one_le_vectorRank v)).imp Eq.symm id

@[simp] theorem compl_regularSet : (regularSet I M)ᶜ = higherRankSet I M := by
  ext v; simp only [mem_compl_iff, mem_regularSet_iff, mem_higherRankSet_iff]
  have := one_le_vectorRank v; omega

@[simp] theorem compl_higherRankSet : (higherRankSet I M)ᶜ = regularSet I M := by
  ext v; simp only [mem_compl_iff, mem_higherRankSet_iff, mem_regularSet_iff]
  have := one_le_vectorRank v; omega

/-- **Flip invariance of vector rank**: reversing a unit vector preserves its rank. -/
@[simp] theorem vectorRank_flipUnitTangent (v : UnitTangentBundle I M) :
    vectorRank I M (flipUnitTangent I M v) = vectorRank I M v := by
  have hle (w : UnitTangentBundle I M) :
      vectorRank I M w ≤ vectorRank I M (flipUnitTangent I M w) := by
    have hpre : geodesicInterval I M w.1.proj (-w.1.2) =
        (fun r : ℝ ↦ (-1 : ℝ) * r + 0) ⁻¹' geodesicInterval I M w.1.proj w.1.2 := by
      ext r; simpa only [neg_one_smul, add_zero, mem_preimage] using mem_geodesicInterval_smul_iff
        (I := I) (M := M) (p := w.1.proj) (v := w.1.2) (a := -1) (t := r) (by norm_num)
    have hcurve : maximalGeodesic I M w.1.proj (-w.1.2) =
        maximalGeodesic I M w.1.proj w.1.2 ∘ fun r : ℝ ↦ (-1 : ℝ) * r + 0 := by
      simpa only [neg_one_mul, add_zero] using maximalGeodesic_neg w.1.proj w.1.2
    exact (finrank_parallelJacobiSubspaceOn_le_of_affine
      (isGeodesicCurveOnFrom_maximalGeodesic w.1.proj w.1.2).isGeodesicCurveOn
      (-1) 0 (by norm_num) hpre isOpen_geodesicInterval.uniqueDiffOn
      isPreconnected_geodesicInterval zero_mem_geodesicInterval).trans_eq
      (finrank_parallelJacobiSubspaceOn_congr hcurve.symm rfl _ _)
  have hback : vectorRank I M (flipUnitTangent I M v) ≤ vectorRank I M v := by
    simpa only [flipUnitTangent_flipUnitTangent] using hle (flipUnitTangent I M v)
  exact le_antisymm hback (hle v)

/-- **Flow invariance of vector rank** on a geodesically complete Riemannian manifold. -/
theorem vectorRank_unitGeodesicFlow (hcomp : ∀ p : M, IsGeodesicallyCompleteAt I M p)
    (t : ℝ) (v : UnitTangentBundle I M) :
    vectorRank I M (unitGeodesicFlow I M t v) = vectorRank I M v := by
  have hle (s : ℝ) (w : UnitTangentBundle I M) :
      vectorRank I M w ≤ vectorRank I M (unitGeodesicFlow I M s w) := by
    let w' := unitGeodesicFlow I M s w
    have hIw := geodesicInterval_eq_univ_of_complete hcomp w.1.proj w.1.2
    have hIw' := geodesicInterval_eq_univ_of_complete hcomp w'.1.proj w'.1.2
    have hcurve : maximalGeodesic I M w'.1.proj w'.1.2 =
        maximalGeodesic I M w.1.proj w.1.2 ∘ fun r : ℝ ↦ (1 : ℝ) * r + s := by
      funext r
      have hw' : w'.1 = TotalSpace.mk' E (maximalGeodesic I M w.1.proj w.1.2 s)
          (curveVelocity I (maximalGeodesic I M w.1.proj w.1.2) s) := by
        simpa only [w', unitGeodesicFlow_val] using completeGeodesicFlow_eq_mk_curveVelocity
          (I := I) (M := M) (z := w.1) (t := s) (hIw ▸ mem_univ s)
      have hadd := maximalGeodesic_add (I := I) (M := M) (p := w.1.proj) (v := w.1.2)
        (t := s) (s := r) (hIw ▸ mem_univ s) (hIw ▸ mem_univ (s + r))
      rw [hIw, curveVelocityWithin_univ] at hadd
      have hmk : ∀ z : TangentBundle I M, z = w'.1 →
          maximalGeodesic I M z.proj z.2 r = maximalGeodesic I M w'.1.proj w'.1.2 r := by
        rintro z rfl; rfl
      rw [(hmk _ hw'.symm).symm, ← hadd, Function.comp_apply, one_mul, add_comm]
    have hpre : geodesicInterval I M w'.1.proj w'.1.2 =
        (fun r : ℝ ↦ (1 : ℝ) * r + s) ⁻¹' geodesicInterval I M w.1.proj w.1.2 := by
      rw [hIw, hIw', preimage_univ]
    exact (finrank_parallelJacobiSubspaceOn_le_of_affine
      (isGeodesicCurveOnFrom_maximalGeodesic w.1.proj w.1.2).isGeodesicCurveOn
      1 s one_ne_zero hpre isOpen_geodesicInterval.uniqueDiffOn
      isPreconnected_geodesicInterval zero_mem_geodesicInterval).trans_eq
      (finrank_parallelJacobiSubspaceOn_congr hcurve.symm rfl _ _)
  have hback := hle (-t) (unitGeodesicFlow I M t v)
  rw [← unitGeodesicFlow_add hcomp, neg_add_cancel, unitGeodesicFlow_zero] at hback
  exact le_antisymm hback (hle t v)

/-- `regularSet` is invariant under `unitGeodesicFlow t` on a complete manifold. -/
theorem mapsTo_unitGeodesicFlow_regularSet (hcomp : ∀ p : M, IsGeodesicallyCompleteAt I M p)
    (t : ℝ) : MapsTo (unitGeodesicFlow I M t) (regularSet I M) (regularSet I M) :=
  fun v hv ↦ by rw [mem_regularSet_iff, vectorRank_unitGeodesicFlow hcomp t v]; exact hv

/-- `higherRankSet` is invariant under `unitGeodesicFlow t` on a complete manifold. -/
theorem mapsTo_unitGeodesicFlow_higherRankSet (hcomp : ∀ p : M, IsGeodesicallyCompleteAt I M p)
    (t : ℝ) : MapsTo (unitGeodesicFlow I M t) (higherRankSet I M) (higherRankSet I M) :=
  fun v hv ↦ by rw [mem_higherRankSet_iff, vectorRank_unitGeodesicFlow hcomp t v]; exact hv

/-- `regularSet` is invariant under `flipUnitTangent`. -/
theorem mapsTo_flipUnitTangent_regularSet :
    MapsTo (flipUnitTangent I M) (regularSet I M) (regularSet I M) :=
  fun _ hv ↦ by rw [mem_regularSet_iff, vectorRank_flipUnitTangent]; exact hv

/-- `higherRankSet` is invariant under `flipUnitTangent`. -/
theorem mapsTo_flipUnitTangent_higherRankSet :
    MapsTo (flipUnitTangent I M) (higherRankSet I M) (higherRankSet I M) :=
  fun _ hv ↦ by rw [mem_higherRankSet_iff, vectorRank_flipUnitTangent]; exact hv
end VectorRank
end SharedManifold

/-! ### Concrete Euclidean witnesses -/

section EuclideanWitnesses
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- Every finite-dimensional real inner-product space has nonpositive sectional curvature. -/
theorem hasNonposSectionalCurvature_model_space : HasNonposSectionalCurvature 𝓘(ℝ, F) F :=
  hasNonposSectionalCurvature_of_curvatureTensor_eq_zero 𝓘(ℝ, F) F
    curvatureTensor_leviCivitaConnection_model_space

private theorem alongCurveWithin_const_model_space (γ : ℝ → F) (w : F) (t : ℝ) :
    alongCurveWithin (leviCivitaConnection 𝓘(ℝ, F) F) γ
      (fun r : ℝ ↦ (tangentSpaceCastModel 𝓘(ℝ, F) (γ r)).symm w) univ t = 0 := by
  let V : ∀ r : ℝ, TangentSpace 𝓘(ℝ, F) (γ r) :=
    fun r ↦ (tangentSpaceCastModel 𝓘(ℝ, F) (γ r)).symm w
  change alongCurveWithin (leviCivitaConnection 𝓘(ℝ, F) F) γ V univ t = 0
  rw [alongCurveWithin_apply, alongCurveInChartWithin_apply, christoffelMap_leviCivita_model_space]
  have hsc : sectionCoord ℝ (F := F) γ V (γ t) = fun _ ↦ w := funext fun _ ↦ by
    rw [sectionCoord_apply]; simp only [V, TangentBundle.continuousLinearMapAt_model_space]; rfl
  rw [hsc, derivWithin_univ, deriv_const']; simp only [zero_apply, add_zero, map_zero]

private theorem isJacobiFieldOn_const_model_space (p : F) (v : TangentSpace 𝓘(ℝ, F) p) (w : F) :
    IsJacobiFieldOn 𝓘(ℝ, F) (maximalGeodesic 𝓘(ℝ, F) F p v)
      (fun r : ℝ ↦ (tangentSpaceCastModel 𝓘(ℝ, F) (maximalGeodesic 𝓘(ℝ, F) F p v r)).symm w)
      univ := by
  let γ := maximalGeodesic 𝓘(ℝ, F) F p v
  let X : ∀ y : F, TangentSpace 𝓘(ℝ, F) y := fun y ↦ (tangentSpaceCastModel 𝓘(ℝ, F) y).symm w
  have hγ : IsGeodesicCurveOn 𝓘(ℝ, F) γ univ :=
    geodesicInterval_model_space p v ▸ (isGeodesicCurveOnFrom_maximalGeodesic p v).isGeodesicCurveOn
  refine ⟨hγ, ?_, fun _ _ ↦ ?_⟩
  · exact (((contMDiff_vectorSpace_iff_contDiff (n := ∞)).2 contDiff_const).of_le
      (by simp)).comp_contMDiffOn hγ.contMDiffOn
  · rw [show alongCurveWithin (leviCivitaConnection 𝓘(ℝ, F) F) γ (fun r ↦ X (γ r)) univ =
        fun _ ↦ 0 from funext (alongCurveWithin_const_model_space γ w),
      alongCurveWithin_zero, curvatureTensor_leviCivitaConnection_model_space]
    simp only [LinearMap.zero_apply, zero_add]

/-- On a finite-dimensional inner-product space `F`, every unit vector has rank `finrank ℝ F`. -/
@[simp] theorem vectorRank_model_space (v : UnitTangentBundle 𝓘(ℝ, F) F) :
    vectorRank 𝓘(ℝ, F) F v = Module.finrank ℝ F := by
  have hInt := geodesicInterval_model_space v.1.proj v.1.2
  have hgeo := (isGeodesicCurveOnFrom_maximalGeodesic (I := 𝓘(ℝ, F)) (M := F)
    v.1.proj v.1.2).isGeodesicCurveOn
  refine le_antisymm (vectorRank_le_finrank v) ?_
  have hγu : IsGeodesicCurveOn 𝓘(ℝ, F) (maximalGeodesic 𝓘(ℝ, F) F v.1.proj v.1.2) univ :=
    hInt ▸ hgeo
  have := finiteDimensional_parallelJacobiSubspaceOn hγu isPreconnected_univ (mem_univ 0)
  have heq : vectorRank 𝓘(ℝ, F) F v = Module.finrank ℝ (parallelJacobiSubspaceOn hγu) :=
    finrank_parallelJacobiSubspaceOn_congr rfl hInt hgeo hγu
  rw [heq]
  have hsurj : Surjective (parallelJacobiEvalAt hγu 0) := fun w ↦ by
    let wF : F := tangentSpaceCastModel 𝓘(ℝ, F) (maximalGeodesic 𝓘(ℝ, F) F v.1.proj v.1.2 0) w
    have hJ := isJacobiFieldOn_const_model_space v.1.proj v.1.2 wF
    refine ⟨⟨hJ.toJacobiFieldSpace, fun t _ ↦ ?_⟩, ?_⟩
    · rw [hJ.alongCurveWithin_toJacobiFieldSpace (mem_univ t)]
      exact alongCurveWithin_const_model_space _ wF t
    · rw [parallelJacobiEvalAt_apply, hJ.toJacobiFieldSpace_apply (mem_univ 0)]
      exact (tangentSpaceCastModel 𝓘(ℝ, F) _).symm_apply_apply w
  simpa only [TauCeti.finrank_tangentSpace] using LinearMap.finrank_le_finrank_of_surjective hsurj

/-- Every unit tangent vector in the Euclidean plane `ℝ²` has rank `2`. -/
theorem vectorRank_euclidean2 (v : UnitTangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
    (EuclideanSpace ℝ (Fin 2))) :
    vectorRank 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) v = 2 := by
  rw [vectorRank_model_space, finrank_euclideanSpace_fin]

/-- In the Euclidean plane `ℝ²`, the regular set is empty. -/
theorem regularSet_euclidean2 :
    regularSet 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) = ∅ := by ext v; simp

/-- In the Euclidean plane `ℝ²`, the higher-rank set is the entire unit tangent bundle. -/
theorem higherRankSet_euclidean2 :
    higherRankSet 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) = univ := by ext v; simp

/-- Non-vacuity witness: the higher-rank set of `ℝ²` is nonempty. -/
theorem nonempty_higherRankSet_euclidean2 :
    (higherRankSet 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))).Nonempty := by
  let V := EuclideanSpace ℝ (Fin 2); let b := EuclideanSpace.basisFun (Fin 2) ℝ
  let e₀ : TangentSpace 𝓘(ℝ, V) (0 : V) := (NormedSpace.fromTangentSpace (0 : V)).symm (b 0)
  have he₀ : ‖e₀‖ = 1 := by
    rw [norm_tangentSpace_vectorSpace]
    simpa only [e₀, ContinuousLinearEquiv.apply_symm_apply] using b.orthonormal.1 0
  exact ⟨⟨TotalSpace.mk' V (0 : V) e₀, (mem_unitTangentSet_iff _ _).mpr he₀⟩,
    by rw [higherRankSet_euclidean2]; exact mem_univ _⟩

/-- Non-tautology witness: the Euclidean plane `ℝ²` is NOT a rank-one manifold. -/
theorem not_isRankOneManifold_euclidean2 :
    ¬ IsRankOneManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) := by
  rw [isRankOneManifold_iff]; simp

/-- Positive non-vacuity witness: the real line `ℝ` IS a rank-one manifold. -/
theorem isRankOneManifold_real : IsRankOneManifold 𝓘(ℝ, ℝ) ℝ := by
  let u : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ) := (NormedSpace.fromTangentSpace (0 : ℝ)).symm 1
  have hu : ‖u‖ = 1 := by rw [norm_tangentSpace_vectorSpace]; simp [u]
  refine ⟨⟨TotalSpace.mk' ℝ (0 : ℝ) u, (mem_unitTangentSet_iff _ _).mpr hu⟩, ?_⟩
  rw [mem_regularSet_iff, vectorRank_model_space, Module.finrank_self]
end EuclideanWitnesses
end PaperLib.Geometry.Riemannian
end
