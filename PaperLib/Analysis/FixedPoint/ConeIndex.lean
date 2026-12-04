/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.FixedPoint.KrasnoselskiiCone
public import PaperLib.Dynamics.FixedPoints.ANRIndex

import PaperLib.Topology.InfiniteDimensionalManifolds.AbsoluteRetract

/-!
# Fixed-Point Index on Proper Closed Convex Cones

This module develops the relative fixed-point index on open balls in a proper closed convex cone
$K$ of a real normed vector space $E$ via `Dynamics.anrFixedPointIndex` and the metrizable
absolute retract property of nonempty convex subsets
(`TopologicalSpace.isAbsoluteRetractForMetrizable_of_convex`), and proves the Guo--Lakshmikantham
norm-le-sphere fixed-point-index normalization and fixed-point existence theorems on truncated
cone balls `coneTruncatedBall K r`. All results are proved unconditionally under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `PaperLib.FixedPoint.coneOpenBall`: relative open ball $\{x \in K \mid \|x\| < r\}$ in a
  cone $K$.
- `PaperLib.FixedPoint.coneInducedMap`: canonical self-map on the subtype $\uparrow K$ induced by
  a cone-preserving operator $T : E \to E$.
- `PaperLib.FixedPoint.coneFixedPointIndex`: relative cone fixed-point index on
  `PaperLib.FixedPoint.coneOpenBall K r`.

## Main results

- `PaperLib.FixedPoint.isOpen_coneOpenBall`, `PaperLib.FixedPoint.zero_mem_coneOpenBall`,
  `PaperLib.FixedPoint.closure_coneOpenBall_subset`,
  `PaperLib.FixedPoint.frontier_coneOpenBall_subset`: openness, origin membership, closure, and
  frontier bounds for relative cone open balls.
- `PaperLib.FixedPoint.coneInducedMap_apply_of_mem`,
  `PaperLib.FixedPoint.coneInducedMap_eq_mk_of_mem`,
  `PaperLib.FixedPoint.coneInducedMap_apply_of_notMem`,
  `PaperLib.FixedPoint.coneInducedMap_eq_self_iff_of_mem`,
  `PaperLib.FixedPoint.continuousOn_coneInducedMap`: evaluation, fixed-point correspondence, and
  continuity of `PaperLib.FixedPoint.coneInducedMap`.
- `PaperLib.FixedPoint.isAbsoluteNeighborhoodRetractForMetrizable_of_isProperConvexCone`: every
  proper closed convex cone in a real normed space is a metrizable ANR.
- `PaperLib.FixedPoint.coneFixedPointIndex_eq_one_of_norm_le_sphere`,
  `PaperLib.FixedPoint.exists_fixedPoint_coneTruncatedBall_of_norm_le_sphere`: the
  Guo--Lakshmikantham sphere-compression index and fixed-point theorems on `coneTruncatedBall K r`.
- `PaperLib.FixedPoint.coneFixedPointIndex_const_Ici`,
  `PaperLib.FixedPoint.coneFixedPointIndex_const_Ici_of_gt`,
  `PaperLib.FixedPoint.exists_fixedPoint_coneTruncatedBall_Ici_of_norm_le`,
  `PaperLib.FixedPoint.not_exists_fixedPoint_coneTruncatedBall_Ici_of_gt`: one-dimensional
  base-case and sharpness results on $[0, \infty) \subseteq \mathbb{R}$.

## References

- Dajun Guo and V. Lakshmikantham, *Nonlinear Problems in Abstract Cones*, Academic Press,
  1988, Chapter 2 (Fixed-point index in cones), ISBN 978-0-12-293475-9,
  `doi:10.1016/c2013-0-10750-7`.
- Andrzej Granas and James Dugundji, *Fixed Point Theory*, Springer, 2003,
  `doi:10.1007/978-0-387-21593-8`.
- Jean Leray and Jules Schauder, *Topologie et équations fonctionnelles*, Ann. Sci. École Norm.
  Sup. 51 (1934), 45–78, `doi:10.24033/asens.836`.
-/

public section

namespace PaperLib.FixedPoint

section ConeOpenBallAndInducedMap

open Metric Set Topology

/-- The relative open ball $\{x \in K \mid \|x\| < r\}$ of radius $r$ in the subtype $\uparrow K$
of a subset $K$ of a seminormed additive commutative group $E$. -/
@[expose]
def coneOpenBall {E : Type*} [SeminormedAddCommGroup E] (K : Set E) (r : ℝ) : Set ↥K :=
  {x : ↥K | ‖x.1‖ < r}

/-- Definitional equality expanding `coneOpenBall K r` as
$\{x \in \uparrow K \mid \|x\| < r\}$. -/
lemma coneOpenBall_def {E : Type*} [SeminormedAddCommGroup E] (K : Set E) (r : ℝ) :
    coneOpenBall K r = {x : ↥K | ‖x.1‖ < r} := rfl

/-- Membership characterization for the relative cone open ball `coneOpenBall K r`. -/
@[simp, grind =]
lemma mem_coneOpenBall_iff {E : Type*} [SeminormedAddCommGroup E] {K : Set E} {r : ℝ} {x : ↥K} :
    x ∈ coneOpenBall K r ↔ ‖x.1‖ < r := Iff.rfl

/-- `coneOpenBall K r` is an open subset of $\uparrow K$. -/
lemma isOpen_coneOpenBall {E : Type*} [SeminormedAddCommGroup E] (K : Set E) (r : ℝ) :
    IsOpen (coneOpenBall K r) :=
  isOpen_lt (continuous_norm.comp continuous_subtype_val) continuous_const

/-- For a proper closed convex cone $K$ and $r > 0$, the origin belongs to `coneOpenBall K r`. -/
lemma zero_mem_coneOpenBall {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} (hK : IsProperConvexCone K) {r : ℝ} (hr : 0 < r) :
    (⟨0, hK.zero_mem⟩ : ↥K) ∈ coneOpenBall K r := by
  simpa using hr

/-- The closure of `coneOpenBall K r` in $\uparrow K$ is contained in $\{x \in \uparrow K \mid
\|x\| \le r\}$. -/
lemma closure_coneOpenBall_subset {E : Type*} [SeminormedAddCommGroup E] (K : Set E) (r : ℝ) :
    closure (coneOpenBall K r) ⊆ {x : ↥K | ‖x.1‖ ≤ r} :=
  closure_minimal (fun _ hx ↦ (mem_coneOpenBall_iff.mp hx).le)
    (isClosed_le (continuous_norm.comp continuous_subtype_val) continuous_const)

/-- The topological frontier of `coneOpenBall K r` in $\uparrow K$ is contained in the sphere
$\{x \in \uparrow K \mid \|x\| = r\}$. -/
lemma frontier_coneOpenBall_subset {E : Type*} [SeminormedAddCommGroup E] (K : Set E) (r : ℝ) :
    frontier (coneOpenBall K r) ⊆ {x : ↥K | ‖x.1‖ = r} := by
  intro x hx
  have hle : ‖x.1‖ ≤ r := closure_coneOpenBall_subset K r hx.1
  have hnot_lt : ¬ ‖x.1‖ < r := by
    have hmem : x ∉ coneOpenBall K r := by
      simpa only [(isOpen_coneOpenBall K r).interior_eq] using hx.2
    exact hmem
  exact le_antisymm hle (not_lt.mp hnot_lt)

/-- The self-map on $\uparrow K$ induced by $T : E \to E$, mapping $x \in K$ to $T x$ whenever
$T x \in K$ and defaulting to $x$ otherwise. -/
@[expose]
noncomputable def coneInducedMap {E : Type*} (K : Set E) (T : E → E) (x : ↥K) : ↥K := by
  classical exact if h : T x.1 ∈ K then ⟨T x.1, h⟩ else x

/-- Definitional equality for `coneInducedMap K T`. -/
lemma coneInducedMap_def {E : Type*} (K : Set E) (T : E → E) :
    coneInducedMap K T = fun x : ↥K ↦ by
      classical exact if h : T x.1 ∈ K then ⟨T x.1, h⟩ else x := rfl

/-- When $T x \in K$, the ambient value of `coneInducedMap K T x` equals $T x$. -/
@[simp, grind =]
lemma coneInducedMap_apply_of_mem {E : Type*} {K : Set E} {T : E → E} {x : ↥K}
    (h : T x.1 ∈ K) : (coneInducedMap K T x).1 = T x.1 := by
  classical simp [coneInducedMap, h]

/-- When $T x \in K$, `coneInducedMap K T x` equals the subtype element `⟨T x.1, h⟩`. -/
lemma coneInducedMap_eq_mk_of_mem {E : Type*} {K : Set E} {T : E → E} {x : ↥K}
    (h : T x.1 ∈ K) : coneInducedMap K T x = ⟨T x.1, h⟩ :=
  Subtype.ext (coneInducedMap_apply_of_mem h)

/-- When $T x \notin K$, `coneInducedMap K T x` acts as the identity on $x$. -/
lemma coneInducedMap_apply_of_notMem {E : Type*} {K : Set E} {T : E → E} {x : ↥K}
    (h : T x.1 ∉ K) : coneInducedMap K T x = x := by
  classical simp [coneInducedMap, h]

/-- When $T x \in K$, `x` is a fixed point of `coneInducedMap K T` if and only if $T x = x$. -/
lemma coneInducedMap_eq_self_iff_of_mem {E : Type*} {K : Set E} {T : E → E} {x : ↥K}
    (h : T x.1 ∈ K) : coneInducedMap K T x = x ↔ T x.1 = x.1 :=
  ⟨fun hfix ↦ (coneInducedMap_apply_of_mem h).symm.trans (congrArg Subtype.val hfix),
    fun hfix ↦ Subtype.ext ((coneInducedMap_apply_of_mem h).trans hfix)⟩

/-- If $T$ is continuous on `Subtype.val '' U` and maps `U` into $K$, then `coneInducedMap K T` is
continuous on `U`. -/
lemma continuousOn_coneInducedMap {E : Type*} [TopologicalSpace E] {K : Set E} {T : E → E}
    {U : Set ↥K} (hcont : ContinuousOn T (Subtype.val '' U)) (hmaps : ∀ x ∈ U, T x.1 ∈ K) :
    ContinuousOn (coneInducedMap K T) U := by
  rw [continuousOn_iff_continuous_domRestrict, Topology.IsInducing.subtypeVal.continuous_iff]
  have hbase : Continuous fun u : U ↦ T u.1.1 :=
    hcont.comp_continuous (continuous_subtype_val.comp continuous_subtype_val)
      fun u ↦ ⟨u.1, u.2, rfl⟩
  exact hbase.congr fun u ↦ (coneInducedMap_apply_of_mem (hmaps u.1 u.2)).symm

end ConeOpenBallAndInducedMap

section ConeFixedPointIndex

open Metric Set Topology TopologicalSpace

/-- The relative fixed-point index $i_K(T, K \cap B_r(0))$ of an operator $T : E \to E$ on the
relative cone open ball `coneOpenBall K r`, defined via `Dynamics.anrFixedPointIndex` on the
subtype $\uparrow K$. -/
@[expose]
noncomputable def coneFixedPointIndex {E : Type*} [SeminormedAddCommGroup E]
    (K : Set E) (T : E → E) (r : ℝ) : ℤ :=
  Dynamics.anrFixedPointIndex (coneInducedMap K T) (coneOpenBall K r)

/-- Definitional equality expanding `coneFixedPointIndex K T r`. -/
lemma coneFixedPointIndex_def {E : Type*} [SeminormedAddCommGroup E]
    (K : Set E) (T : E → E) (r : ℝ) :
    coneFixedPointIndex K T r =
      Dynamics.anrFixedPointIndex (coneInducedMap K T) (coneOpenBall K r) := rfl

/-- Every proper closed convex cone $K$ in a real normed space is a metrizable ANR
($\mathrm{ANR}(\mathfrak{M})$). -/
lemma isAbsoluteNeighborhoodRetractForMetrizable_of_isProperConvexCone
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E}
    (hK : IsProperConvexCone K) :
    IsAbsoluteNeighborhoodRetractForMetrizable ↥K :=
  (isAbsoluteRetractForMetrizable_of_convex ⟨(0 : E), hK.zero_mem⟩
    hK.convex).isAbsoluteNeighborhoodRetractForMetrizable

private noncomputable def coneRadialHomotopy {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {K : Set E} (hK : IsProperConvexCone K) (T : E → E)
    (t : ℝ) (x : ↥K) : ↥K :=
  ⟨(1 - max 0 (min 1 t)) • (coneInducedMap K T x).1,
    hK.smul_mem (sub_nonneg.mpr (max_le zero_le_one (min_le_left 1 t)))
      (coneInducedMap K T x).2⟩

private lemma coneRadialHomotopy_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} (hK : IsProperConvexCone K) (T : E → E) :
    coneRadialHomotopy hK T 0 = coneInducedMap K T := by
  ext x
  simp [coneRadialHomotopy]

private lemma coneRadialHomotopy_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} (hK : IsProperConvexCone K) (T : E → E) :
    coneRadialHomotopy hK T 1 = fun _ ↦ ⟨0, hK.zero_mem⟩ := by
  ext x
  simp [coneRadialHomotopy]

private lemma coneRadialHomotopy_val_of_mem_Icc {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {K : Set E} (hK : IsProperConvexCone K) (T : E → E)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) {x : ↥K} (hx : T x.1 ∈ K) :
    (coneRadialHomotopy hK T t x).1 = (1 - t) • T x.1 := by
  have hmin : min (1 : ℝ) t = t := min_eq_right ht.2
  have hmax : max (0 : ℝ) (min 1 t) = t := by rw [hmin, max_eq_right ht.1]
  simp [coneRadialHomotopy, hmax, hx]

private lemma continuousOn_coneRadialHomotopy {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {K : Set E} (hK : IsProperConvexCone K) {T : E → E} {r : ℝ}
    (hcont : ContinuousOn T (coneTruncatedBall K r))
    (hmaps : ∀ x ∈ coneTruncatedBall K r, T x ∈ K) :
    ContinuousOn (fun p : ℝ × ↥K ↦ coneRadialHomotopy hK T p.1 p.2)
      (Set.Icc (0 : ℝ) 1 ×ˢ closure (coneOpenBall K r)) := by
  have hcl_sub : Subtype.val '' closure (coneOpenBall K r) ⊆ coneTruncatedBall K r := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨x.2, closure_coneOpenBall_subset K r hx⟩
  have hT_cl : ContinuousOn (coneInducedMap K T) (closure (coneOpenBall K r)) :=
    continuousOn_coneInducedMap (hcont.mono hcl_sub)
      fun x hx ↦ hmaps x.1 (hcl_sub ⟨x, hx, rfl⟩)
  rw [continuousOn_iff_continuous_domRestrict, Topology.IsInducing.subtypeVal.continuous_iff]
  have hcoeff : Continuous fun q : ↥(Set.Icc (0 : ℝ) 1 ×ˢ closure (coneOpenBall K r)) ↦
      1 - max (0 : ℝ) (min 1 q.1.1) :=
    continuous_const.sub (continuous_const.max
      (continuous_const.min (continuous_fst.comp continuous_subtype_val)))
  have hvec : Continuous fun q : ↥(Set.Icc (0 : ℝ) 1 ×ˢ closure (coneOpenBall K r)) ↦
      (coneInducedMap K T q.1.2).1 :=
    continuous_subtype_val.comp
      (hT_cl.comp_continuous (continuous_snd.comp continuous_subtype_val) fun q ↦ q.2.2)
  exact hcoeff.smul hvec

private lemma isCompact_closure_coneRadialHomotopy {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {K : Set E} (hK : IsProperConvexCone K) {T : E → E} {r : ℝ}
    (hmaps : ∀ x ∈ coneTruncatedBall K r, T x ∈ K)
    (hcomp : IsCompact (closure (T '' coneTruncatedBall K r))) :
    IsCompact (closure ((fun p : ℝ × ↥K ↦ coneRadialHomotopy hK T p.1 p.2) ''
      (Set.Icc (0 : ℝ) 1 ×ˢ coneOpenBall K r))) := by
  let S : Set (ℝ × E) := Set.Icc (0 : ℝ) 1 ×ˢ closure (T '' coneTruncatedBall K r)
  let φ : ℝ × E → E := fun q ↦ (1 - q.1) • q.2
  have hφ_comp : IsCompact (φ '' S) :=
    (isCompact_Icc.prod hcomp).image ((continuous_const.sub continuous_fst).smul continuous_snd)
  let M : Set ↥K := Subtype.val ⁻¹' (φ '' S)
  have hval_M : Subtype.val '' M = K ∩ (φ '' S) := by
    ext y
    exact ⟨fun ⟨x, hx, hEq⟩ ↦ ⟨hEq ▸ x.2, hEq ▸ hx⟩, fun ⟨hyK, hyF⟩ ↦ ⟨⟨y, hyK⟩, hyF, rfl⟩⟩
  have hM_comp : IsCompact M := by
    rw [Topology.IsInducing.subtypeVal.isCompact_iff, hval_M]
    exact hφ_comp.of_isClosed_subset (hK.isClosed.inter hφ_comp.isClosed) inter_subset_right
  have himg_sub : (fun p : ℝ × ↥K ↦ coneRadialHomotopy hK T p.1 p.2) ''
      (Set.Icc (0 : ℝ) 1 ×ˢ coneOpenBall K r) ⊆ M := by
    rintro _ ⟨⟨t, x⟩, ⟨ht, hx⟩, rfl⟩
    have hx_ball : x.1 ∈ coneTruncatedBall K r := ⟨x.2, le_of_lt hx⟩
    change (coneRadialHomotopy hK T t x).1 ∈ φ '' S
    rw [coneRadialHomotopy_val_of_mem_Icc hK T ht (hmaps x.1 hx_ball)]
    exact ⟨(t, T x.1), ⟨ht, subset_closure ⟨x.1, hx_ball, rfl⟩⟩, rfl⟩
  exact hM_comp.of_isClosed_subset isClosed_closure (closure_minimal himg_sub hM_comp.isClosed)

private lemma isCompact_fixedPoints_coneRadialHomotopy {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {K : Set E} (hK : IsProperConvexCone K) {T : E → E} {r : ℝ} (hr : 0 < r)
    (hcont : ContinuousOn T (coneTruncatedBall K r))
    (hmaps : ∀ x ∈ coneTruncatedBall K r, T x ∈ K)
    (hcomp : IsCompact (closure (T '' coneTruncatedBall K r)))
    (hsphere : ∀ x ∈ K, ‖x‖ = r → ‖T x‖ ≤ ‖x‖ ∧ T x ≠ x) :
    IsCompact {x ∈ coneOpenBall K r |
      ∃ t ∈ Set.Icc (0 : ℝ) 1, coneRadialHomotopy hK T t x = x} := by
  -- Step 1: Boundary points cannot be homotopy fixed points, so the fixed-point locus equals `F`.
  let F : Set ↥K := {x ∈ closure (coneOpenBall K r) |
    ∃ t ∈ Set.Icc (0 : ℝ) 1, coneRadialHomotopy hK T t x = x}
  have hF_eq : {x ∈ coneOpenBall K r |
      ∃ t ∈ Set.Icc (0 : ℝ) 1, coneRadialHomotopy hK T t x = x} = F := by
    ext x
    refine ⟨fun ⟨hx, h⟩ ↦ ⟨subset_closure hx, h⟩, fun ⟨hxcl, t, ht, hfix⟩ ↦ ⟨?_, t, ht, hfix⟩⟩
    by_contra hx_not
    have hfr : x ∈ frontier (coneOpenBall K r) :=
      ⟨hxcl, by simpa only [(isOpen_coneOpenBall K r).interior_eq] using hx_not⟩
    have hnorm : ‖x.1‖ = r := frontier_coneOpenBall_subset K r hfr
    have hx_ball : x.1 ∈ coneTruncatedBall K r := ⟨x.2, le_of_eq hnorm⟩
    have hval : (1 - t) • T x.1 = x.1 := by
      simpa only [coneRadialHomotopy_val_of_mem_Icc hK T ht (hmaps x.1 hx_ball)] using
        congrArg Subtype.val hfix
    obtain ⟨hTnorm, hTne⟩ := hsphere x.1 x.2 hnorm
    have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    have hle : r ≤ (1 - t) * r := by
      calc r = ‖x.1‖ := hnorm.symm
        _ = ‖(1 - t) • T x.1‖ := by rw [hval]
        _ = ‖1 - t‖ * ‖T x.1‖ := norm_smul (1 - t) (T x.1)
        _ = (1 - t) * ‖T x.1‖ := by rw [Real.norm_of_nonneg h1t]
        _ ≤ (1 - t) * r := mul_le_mul_of_nonneg_left (hnorm ▸ hTnorm) h1t
    have ht0 : t = 0 := by
      have htr : t * r ≤ 0 := by linarith
      exact le_antisymm (nonpos_of_mul_nonpos_left htr hr) ht.1
    subst ht0
    rw [sub_zero, one_smul] at hval
    exact hTne hval
  -- Step 2: `F` is closed as the projection of a closed fixed-point relation over compact `[0, 1]`.
  have hF_closed : IsClosed F := by
    have : CompactSpace ↥(Set.Icc (0 : ℝ) 1) := isCompact_iff_compactSpace.mp isCompact_Icc
    let P : Set (↥(Set.Icc (0 : ℝ) 1) × ↥K) :=
      {q | q.2 ∈ closure (coneOpenBall K r) ∧ coneRadialHomotopy hK T q.1.1 q.2 = q.2}
    have hH_sub : ContinuousOn (fun q : ↥(Set.Icc (0 : ℝ) 1) × ↥K ↦
        coneRadialHomotopy hK T q.1.1 q.2)
        (Set.univ ×ˢ closure (coneOpenBall K r)) :=
      (continuousOn_coneRadialHomotopy hK hcont hmaps).comp
        (continuous_subtype_val.prodMap continuous_id).continuousOn
        fun q hq ↦ ⟨q.1.2, hq.2⟩
    have hP_closed : IsClosed P := by
      have hdiag : IsClosed ((Set.univ ×ˢ closure (coneOpenBall K r)) ∩
          (fun q : ↥(Set.Icc (0 : ℝ) 1) × ↥K ↦
            (coneRadialHomotopy hK T q.1.1 q.2, q.2)) ⁻¹' diagonal ↥K) :=
        (hH_sub.prodMk continuousOn_snd).preimage_isClosed_of_isClosed
          (isClosed_univ.prod isClosed_closure) isClosed_diagonal
      convert hdiag using 1
      ext q
      simp [P]
    have himg_eq : Prod.snd '' P = F := by
      ext x
      exact ⟨fun ⟨q, hq, hEq⟩ ↦ ⟨hEq ▸ hq.1, q.1.1, q.1.2, hEq ▸ hq.2⟩,
        fun ⟨hxcl, t, ht, hfix⟩ ↦ ⟨(⟨t, ht⟩, x), ⟨hxcl, hfix⟩, rfl⟩⟩
    exact himg_eq ▸ isClosedMap_snd_of_compactSpace P hP_closed
  -- Step 3: Conclude compactness since `F` lies inside the compact closure of the homotopy image.
  have hF_sub : F ⊆ closure ((fun p : ℝ × ↥K ↦ coneRadialHomotopy hK T p.1 p.2) ''
      (Set.Icc (0 : ℝ) 1 ×ˢ coneOpenBall K r)) := by
    rw [← hF_eq]
    rintro x ⟨hxU, t, ht, hfix⟩
    exact subset_closure ⟨(t, x), ⟨ht, hxU⟩, hfix⟩
  rw [hF_eq]
  exact (isCompact_closure_coneRadialHomotopy hK hmaps hcomp).of_isClosed_subset hF_closed hF_sub

/-- **Guo--Lakshmikantham norm-le-sphere fixed-point-index theorem**: if $K$ is a proper closed
convex cone in a real normed space $E$, $r > 0$, $T : K_r \to K$ is continuous with relatively
compact image, and $\|T x\| \le \|x\|$ with $T x \ne x$ for all $x \in K$ with $\|x\| = r$, then
`coneFixedPointIndex K T r = 1`. -/
theorem coneFixedPointIndex_eq_one_of_norm_le_sphere
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} (hK : IsProperConvexCone K) {T : E → E} {r : ℝ} (hr : 0 < r)
    (hcont : ContinuousOn T (coneTruncatedBall K r))
    (hmaps : ∀ x ∈ coneTruncatedBall K r, T x ∈ K)
    (hcomp : IsCompact (closure (T '' coneTruncatedBall K r)))
    (hsphere : ∀ x ∈ K, ‖x‖ = r → ‖T x‖ ≤ ‖x‖ ∧ T x ≠ x) :
    coneFixedPointIndex K T r = 1 := by
  have hANR := isAbsoluteNeighborhoodRetractForMetrizable_of_isProperConvexCone hK
  have hU_open := isOpen_coneOpenBall K r
  have hH_cont : ContinuousOn (fun p : ℝ × ↥K ↦ coneRadialHomotopy hK T p.1 p.2)
      (Set.Icc (0 : ℝ) 1 ×ˢ coneOpenBall K r) :=
    (continuousOn_coneRadialHomotopy hK hcont hmaps).mono
      (prod_mono Subset.rfl subset_closure)
  have hH : Dynamics.IsCompactAdmissibleMapHomotopyOn
      (coneRadialHomotopy hK T) (coneOpenBall K r) :=
    ⟨hU_open, hH_cont, isCompact_closure_coneRadialHomotopy hK hmaps hcomp,
      isCompact_fixedPoints_coneRadialHomotopy hK hr hcont hmaps hcomp hsphere⟩
  rw [coneFixedPointIndex_def, ← coneRadialHomotopy_zero hK T,
    Dynamics.anrFixedPointIndex_homotopy hANR hH, coneRadialHomotopy_one hK T]
  exact Dynamics.anrFixedPointIndex_const_of_mem hANR hU_open (zero_mem_coneOpenBall hK hr)

/-- **Guo--Lakshmikantham norm-le-sphere fixed-point theorem**: if $K$ is a proper closed convex
cone in a real normed space $E$, $r > 0$, $T : K_r \to K$ is continuous with relatively compact
image, and $\|T x\| \le \|x\|$ for all $x \in K$ with $\|x\| = r$, then $T$ has a fixed point in
`coneTruncatedBall K r`. -/
theorem exists_fixedPoint_coneTruncatedBall_of_norm_le_sphere
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} (hK : IsProperConvexCone K) {T : E → E} {r : ℝ} (hr : 0 < r)
    (hcont : ContinuousOn T (coneTruncatedBall K r))
    (hmaps : ∀ x ∈ coneTruncatedBall K r, T x ∈ K)
    (hcomp : IsCompact (closure (T '' coneTruncatedBall K r)))
    (hsphere : ∀ x ∈ K, ‖x‖ = r → ‖T x‖ ≤ ‖x‖) :
    ∃ x ∈ coneTruncatedBall K r, T x = x := by
  by_cases hbdry : ∃ x ∈ K, ‖x‖ = r ∧ T x = x
  · obtain ⟨x, hxK, hnorm, hfix⟩ := hbdry
    exact ⟨x, ⟨hxK, le_of_eq hnorm⟩, hfix⟩
  · push Not at hbdry
    have hidx : coneFixedPointIndex K T r = 1 :=
      coneFixedPointIndex_eq_one_of_norm_le_sphere hK hr hcont hmaps hcomp
        fun x hxK hnorm ↦ ⟨hsphere x hxK hnorm, hbdry x hxK hnorm⟩
    have hne : Dynamics.anrFixedPointIndex (coneInducedMap K T) (coneOpenBall K r) ≠ 0 := by
      rw [← coneFixedPointIndex_def, hidx]
      exact one_ne_zero
    obtain ⟨x, hxU, hfix⟩ := Dynamics.exists_fixedPoint_of_anrFixedPointIndex_ne_zero hne
    have hx_ball : x.1 ∈ coneTruncatedBall K r := ⟨x.2, le_of_lt hxU⟩
    exact ⟨x.1, hx_ball,
      (coneInducedMap_apply_of_mem (hmaps x.1 hx_ball)).symm.trans (congrArg Subtype.val hfix)⟩

end ConeFixedPointIndex

section ConeIndexExamples

open Metric Set

/-- Base-case index computation on $K = [0, \infty) \subseteq \mathbb{R}$: for $r > 0$ and
$0 \le c < r$, the constant map $x \mapsto c$ has relative cone fixed-point index $1$. -/
theorem coneFixedPointIndex_const_Ici {r c : ℝ} (hr : 0 < r) (hc0 : 0 ≤ c) (hcr : c < r) :
    coneFixedPointIndex (Set.Ici (0 : ℝ)) (fun _ ↦ c) r = 1 := by
  refine coneFixedPointIndex_eq_one_of_norm_le_sphere isProperConvexCone_Ici hr
    continuousOn_const (fun _ _ ↦ hc0)
    (isCompact_singleton.of_isClosed_subset isClosed_closure
      (closure_minimal (fun _ ⟨_, _, h⟩ ↦ h.symm) isClosed_singleton))
    fun x _ hnorm ↦ ?_
  have hc_norm : ‖c‖ = c := Real.norm_of_nonneg hc0
  refine ⟨by rw [hc_norm, hnorm]; exact le_of_lt hcr, fun hEq ↦ ?_⟩
  have hnorm_eq : ‖c‖ = ‖x‖ := congrArg norm hEq
  linarith

/-- Sharpness index computation on $K = [0, \infty) \subseteq \mathbb{R}$: for $r > 0$, the
constant map $x \mapsto r + 1$ lies outside the open ball of radius $r$ and has relative cone
fixed-point index $0$. -/
theorem coneFixedPointIndex_const_Ici_of_gt {r : ℝ} (hr : 0 < r) :
    coneFixedPointIndex (Set.Ici (0 : ℝ)) (fun _ ↦ r + 1) r = 0 := by
  have hmem : r + 1 ∈ Set.Ici (0 : ℝ) := by simp only [Set.mem_Ici]; linarith
  have hind : coneInducedMap (Set.Ici (0 : ℝ)) (fun _ ↦ r + 1) = fun _ ↦ ⟨r + 1, hmem⟩ := by
    ext x
    exact coneInducedMap_apply_of_mem hmem
  have hnot : (⟨r + 1, hmem⟩ : ↥(Set.Ici (0 : ℝ))) ∉ coneOpenBall (Set.Ici (0 : ℝ)) r := by
    rw [mem_coneOpenBall_iff, Real.norm_of_nonneg hmem]
    linarith
  rw [coneFixedPointIndex_def, hind]
  exact Dynamics.anrFixedPointIndex_const_of_notMem
    (isAbsoluteNeighborhoodRetractForMetrizable_of_isProperConvexCone isProperConvexCone_Ici)
    (isOpen_coneOpenBall (Set.Ici (0 : ℝ)) r) hnot

/-- One-dimensional base case of the Guo--Lakshmikantham norm-le-sphere theorem on
$K = [0, \infty) \subseteq \mathbb{R}$: any continuous self-map of $[0, r]$ with $T(r) \le r$
admits a fixed point in $[0, r]$. -/
theorem exists_fixedPoint_coneTruncatedBall_Ici_of_norm_le {T : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (hcont : ContinuousOn T (coneTruncatedBall (Set.Ici (0 : ℝ)) r))
    (hmaps : ∀ x ∈ coneTruncatedBall (Set.Ici (0 : ℝ)) r, T x ∈ Set.Ici (0 : ℝ))
    (hsphere : T r ≤ r) :
    ∃ x ∈ coneTruncatedBall (Set.Ici (0 : ℝ)) r, T x = x := by
  have hball_eq : coneTruncatedBall (Set.Ici (0 : ℝ)) r = Set.Icc (0 : ℝ) r := by
    ext x
    simp only [mem_coneTruncatedBall_iff, Set.mem_Ici, Real.norm_eq_abs, Set.mem_Icc]
    exact ⟨fun ⟨hx0, hax⟩ ↦ ⟨hx0, (abs_le.mp hax).2⟩,
      fun ⟨hx0, hxr⟩ ↦ ⟨hx0, abs_le.mpr ⟨by linarith, hxr⟩⟩⟩
  have hcomp : IsCompact (closure (T '' coneTruncatedBall (Set.Ici (0 : ℝ)) r)) := by
    have himg : IsCompact (T '' coneTruncatedBall (Set.Ici (0 : ℝ)) r) :=
      (hball_eq ▸ isCompact_Icc).image_of_continuousOn hcont
    rw [himg.isClosed.closure_eq]
    exact himg
  refine exists_fixedPoint_coneTruncatedBall_of_norm_le_sphere isProperConvexCone_Ici hr
    hcont hmaps hcomp fun x hx hnorm ↦ ?_
  have hxr : x = r := by
    rw [Real.norm_of_nonneg hx] at hnorm
    exact hnorm
  subst hxr
  have hTr0 : 0 ≤ T x := hmaps x ⟨hx, le_of_eq hnorm⟩
  rw [Real.norm_of_nonneg hTr0, hnorm]
  exact hsphere

/-- Sharpness counterexample on $K = [0, \infty) \subseteq \mathbb{R}$: for $r \in \mathbb{R}$,
the constant map $T(x) = r + 1$ has norm $r + 1 > r$ on the sphere $\|x\| = r$ and admits no
fixed point in `coneTruncatedBall (Set.Ici 0) r`. -/
theorem not_exists_fixedPoint_coneTruncatedBall_Ici_of_gt (r : ℝ) :
    ¬ ∃ x ∈ coneTruncatedBall (Set.Ici (0 : ℝ)) r, (fun _ : ℝ ↦ r + 1) x = x := by
  rintro ⟨x, hx, hfix⟩
  have hx_le : x ≤ r := (abs_le.mp hx.2).2
  linarith

end ConeIndexExamples

end PaperLib.FixedPoint
