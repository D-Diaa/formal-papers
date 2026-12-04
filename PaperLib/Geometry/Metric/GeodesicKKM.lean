/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Metric.GeodesicConvexHull
public import PaperLib.Topology.FixedPoint.KyFanEquilibrium

import Mathlib.Topology.MetricSpace.Sequences

/-!
# Geodesic KKM Theory and Equilibrium Problems on $\mathrm{CAT}(0)$ Spaces

This module develops the Knaster–Kuratowski–Mazurkiewicz (KKM) and Ky Fan equilibrium theory in
$\mathrm{CAT}(0)$ and proper $\mathrm{CAT}(0)$ metric spaces, all proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Geodesic simplex map** (`PaperLib.Metric.catZeroSimplexMap`): an inductive geodesic barycentric
  parametrization from the standard unit simplex $\Delta_m$ into the geodesic convex hull of $m + 1$
  vertices in a $\mathrm{CAT}(0)$ metric space, together with hull containment and continuity on the
  simplex.
- **Geodesic KKM families and intersection theorems** (`PaperLib.Metric.IsGeodesicKKMMapOn`): the
  geodesic analog of KKM covering families on pseudometric spaces, stability properties, the
  finite geodesic KKM intersection theorem via Brouwer's fixed-point theorem on the standard
  simplex, and the compact geodesic KKM intersection theorem.
- **Equilibrium problems, Minty's lemma, and existence theorems** (`PaperLib.Metric.equibSolSet`,
  `PaperLib.Metric.IsMonotoneOn`, `PaperLib.Metric.IsGeodesicallyConvexFunOn`): geodesic Minty
  linearization, the compact geodesic Ky Fan equilibrium theorem, and unbounded equilibrium
  existence theorems on proper $\mathrm{CAT}(0)$ spaces under either geodesic convexity in the
  second argument with non-strict coercivity or strict sublevel convexity with strict coercivity.
- **Concrete witnesses on $\mathbb{R}$**: positive and negative geodesic KKM witnesses, compact
  and unbounded equilibrium existence witnesses, and a negative sharpness witness showing that the
  strictness of the coercivity inequality cannot be relaxed to $\le 0$ under sublevel convexity
  alone.

## Main definitions

- `PaperLib.Metric.catZeroSimplexMap`: inductive geodesic simplex map via the canonical
  $\mathrm{CAT}(0)$ geodesic bicombing.
- `PaperLib.Metric.IsGeodesicKKMMapOn`: geodesic KKM covering family on a subset of a pseudometric
  space.
- `PaperLib.Metric.equibSolSet`: equilibrium solution set $\{x \in C \mid \forall y \in C,\;
  0 \le F(x, y)\}$.
- `PaperLib.Metric.IsMonotoneOn`: monotonicity of a bifunction on a subset $C$.
- `PaperLib.Metric.IsGeodesicallyConvexFunOn`: geodesic convexity of a real-valued function along
  all constant-speed minimizing geodesic segments with endpoints in $C$.

## Main results

- `PaperLib.Metric.mem_geodesicConvexHull_catZeroSimplexMap`,
  `PaperLib.Metric.catZeroSimplexMap_mem_geodesicConvexHull_range`,
  `PaperLib.Metric.catZeroSimplexMap_single`, `PaperLib.Metric.continuousOn_catZeroSimplexMap`:
  hull containment, vertex interpolation, and continuity of `catZeroSimplexMap` on
  `kkmSimplex (Fin (m + 1))`.
- `PaperLib.Metric.IsGeodesicKKMMapOn.nonempty_iInter_inter_geodesicConvexHull_range`,
  `PaperLib.Metric.IsGeodesicKKMMapOn.nonempty_biInter_inter_geodesicConvexHull`,
  `PaperLib.Metric.IsGeodesicKKMMapOn.nonempty_biInter_inter_of_isGeodesicallyConvex`,
  `PaperLib.Metric.IsGeodesicKKMMapOn.exists_mem_forall_mem_of_isCompact`: finite and compact
  geodesic KKM intersection theorems in $\mathrm{CAT}(0)$ spaces.
- `PaperLib.Metric.IsGeodesicallyConvexFunOn.isGeodesicallyConvex_sublevel_lt`,
  `PaperLib.Metric.IsGeodesicallyConvexFunOn.isGeodesicallyConvex_sublevel_le`,
  `PaperLib.Metric.minty_lemma_of_isGeodesicallyConvex`: convexity of sublevel sets and the
  geodesic Minty lemma.
- `PaperLib.Metric.isGeodesicKKMMapOn_equibLevelSet`,
  `PaperLib.Metric.exists_mem_equibSolSet_of_isCompact`,
  `PaperLib.Metric.exists_mem_equibSolSet_of_isGeodesicallyConvex`,
  `PaperLib.Metric.exists_mem_equibSolSet_of_strict_coercivity`: compact geodesic Ky Fan and
  unbounded proper $\mathrm{CAT}(0)$ equilibrium existence theorems.
- `PaperLib.Metric.isGeodesicKKMMapOn_Icc_Iic`,
  `PaperLib.Metric.not_isGeodesicKKMMapOn_Icc_singleton_sub_half`,
  `PaperLib.Metric.exists_mem_equibSolSet_Icc_real`,
  `PaperLib.Metric.exists_mem_equibSolSet_real`,
  `PaperLib.Metric.equibSolSet_real_witness_eq_singleton`,
  `PaperLib.Metric.exists_bifunction_sharp_coercivity_real`: positive and sharpness witnesses on
  $\mathbb{R}$.

## References

* M. Bačák, *Convex Analysis and Optimization in Hadamard Spaces*, De Gruyter Series in Nonlinear
  Analysis and Applications **22**, De Gruyter, Berlin, 2014, doi:10.1515/9783110361629.
* M. R. Bridson and A. Haefliger, *Metric Spaces of Non-Positive Curvature*, Grundlehren der
  mathematischen Wissenschaften **319**, Springer, Berlin, 1999, doi:10.1007/978-3-662-12494-9.
* V. Colao, G. López, G. Marino, and V. Martín-Márquez, *Equilibrium problems in Hadamard
  manifolds*, J. Math. Anal. Appl. **388** (2012), 61–77, doi:10.1016/j.jmaa.2011.11.001.
* K. Fan, *A generalization of Tychonoff's fixed point theorem*, Math. Ann. **142** (1961),
  305–310, doi:10.1007/BF01353421.
* K. Goebel and W. A. Kirk, *Topics in Metric Fixed Point Theory*, Cambridge Studies in Advanced
  Mathematics **28**, Cambridge University Press, 1990, doi:10.1017/CBO9780511526152.
* C. P. Niculescu and I. Rovenţa, *Fan's inequality in geodesic spaces*, Appl. Math. Lett. **22**
  (2009), 1529–1533, doi:10.1016/j.aml.2009.03.020.
-/

public section

open Filter Set
open scoped Topology

namespace PaperLib.Metric

open _root_.Metric

/-! ### Geodesic Simplex Map on $\mathrm{CAT}(0)$ Spaces -/

section GeodesicSimplexMap

variable {X : Type*} [MetricSpace X] [TauCeti.IsCATZeroSpace X]

/-- Inductive geodesic simplex map sending a weight vector $w : \mathrm{Fin}\,(m + 1) \to
\mathbb{R}$ to a point determined by the vertices $v : \mathrm{Fin}\,(m + 1) \to X$ via the
canonical $\mathrm{CAT}(0)$ geodesic bicombing. On `kkmSimplex (Fin (m + 1))`, its values lie in
`Metric.geodesicConvexHull (v '' {i | 0 < w i})`. -/
@[expose] noncomputable def catZeroSimplexMap :
    ∀ {m : ℕ}, (Fin (m + 1) → X) → (Fin (m + 1) → ℝ) → X
  | 0, v, _ => v 0
  | m + 1, v, w =>
    let s := ∑ i : Fin (m + 1), w i.castSucc
    if s ≤ 0 then v (Fin.last (m + 1))
    else TauCeti.catZeroGeodesic (v (Fin.last (m + 1)))
      (catZeroSimplexMap (v ∘ Fin.castSucc) (fun i ↦ w i.castSucc / s)) s

/-- Base step of `PaperLib.Metric.catZeroSimplexMap`. -/
@[simp, grind =]
theorem catZeroSimplexMap_zero (v : Fin 1 → X) (w : Fin 1 → ℝ) :
    catZeroSimplexMap v w = v 0 :=
  rfl

/-- Inductive step of `PaperLib.Metric.catZeroSimplexMap`. -/
@[simp, grind =]
theorem catZeroSimplexMap_succ {m : ℕ} (v : Fin (m + 2) → X) (w : Fin (m + 2) → ℝ) :
    catZeroSimplexMap v w =
      let s := ∑ i : Fin (m + 1), w i.castSucc
      if s ≤ 0 then v (Fin.last (m + 1))
      else TauCeti.catZeroGeodesic (v (Fin.last (m + 1)))
        (catZeroSimplexMap (v ∘ Fin.castSucc) (fun i ↦ w i.castSucc / s)) s :=
  rfl

/-- Evaluation of `PaperLib.Metric.catZeroSimplexMap` in the boundary case where the leading
weights sum to at most zero. -/
theorem catZeroSimplexMap_succ_of_nonpos {m : ℕ} (v : Fin (m + 2) → X) {w : Fin (m + 2) → ℝ}
    (hs : ∑ i : Fin (m + 1), w i.castSucc ≤ 0) :
    catZeroSimplexMap v w = v (Fin.last (m + 1)) := by
  simp [hs]

/-- Evaluation of `PaperLib.Metric.catZeroSimplexMap` when the leading weights have positive
sum. -/
theorem catZeroSimplexMap_succ_of_pos {m : ℕ} (v : Fin (m + 2) → X) {w : Fin (m + 2) → ℝ}
    (hs : 0 < ∑ i : Fin (m + 1), w i.castSucc) :
    let s := ∑ i : Fin (m + 1), w i.castSucc
    catZeroSimplexMap v w = TauCeti.catZeroGeodesic (v (Fin.last (m + 1)))
      (catZeroSimplexMap (v ∘ Fin.castSucc) (fun i ↦ w i.castSucc / s)) s := by
  simp [not_le_of_gt hs]

private lemma kkmSimplex_succ_castSucc {m : ℕ} {w : Fin (m + 2) → ℝ}
    (hw : w ∈ kkmSimplex (Fin (m + 2))) (hs : 0 < ∑ i : Fin (m + 1), w i.castSucc) :
    (fun i : Fin (m + 1) ↦ w i.castSucc / ∑ j : Fin (m + 1), w j.castSucc) ∈
      kkmSimplex (Fin (m + 1)) := by
  rw [mem_kkmSimplex_iff] at hw ⊢
  refine ⟨fun i ↦ div_nonneg (hw.1 i.castSucc) hs.le, ?_⟩
  rw [← Finset.sum_div, div_self hs.ne']

/-- For every weight vector $w$ in `kkmSimplex (Fin (m + 1))`, the image `catZeroSimplexMap v w`
lies in the geodesic convex hull of the active vertices `{v i | 0 < w i}`. -/
theorem mem_geodesicConvexHull_catZeroSimplexMap :
    ∀ {m : ℕ} (v : Fin (m + 1) → X) {w : Fin (m + 1) → ℝ},
      w ∈ kkmSimplex (Fin (m + 1)) →
      catZeroSimplexMap v w ∈ geodesicConvexHull (v '' {i | 0 < w i})
  | 0, v, w, hw => by
    rw [mem_kkmSimplex_iff] at hw
    have hw0 : w 0 = 1 := by simpa using hw.2
    have hmem : (0 : Fin 1) ∈ {i : Fin 1 | 0 < w i} := by simp [hw0]
    rw [catZeroSimplexMap_zero]
    exact subset_geodesicConvexHull _ (mem_image_of_mem v hmem)
  | m + 1, v, w, hw => by
    have hw' := hw
    rw [mem_kkmSimplex_iff] at hw'
    set s := ∑ i : Fin (m + 1), w i.castSucc
    have hsum : s + w (Fin.last (m + 1)) = 1 := by
      simpa [s, Fin.sum_univ_castSucc] using hw'.2
    rcases le_or_gt s 0 with hs_le | hs_pos
    · have hlast_pos : 0 < w (Fin.last (m + 1)) := by linarith
      rw [catZeroSimplexMap_succ_of_nonpos v hs_le]
      exact subset_geodesicConvexHull _ (mem_image_of_mem v hlast_pos)
    · rw [catZeroSimplexMap_succ_of_pos v hs_pos]
      set w' : Fin (m + 1) → ℝ := fun i ↦ w i.castSucc / s
      have hw'_mem : w' ∈ kkmSimplex (Fin (m + 1)) := kkmSimplex_succ_castSucc hw hs_pos
      have ih := mem_geodesicConvexHull_catZeroSimplexMap (v ∘ Fin.castSucc) hw'_mem
      have himg : (v ∘ Fin.castSucc) '' {i : Fin (m + 1) | 0 < w' i} ⊆
          v '' {j : Fin (m + 2) | 0 < w j} := by
        rintro _ ⟨i, hi, rfl⟩
        refine ⟨i.castSucc, ?_, rfl⟩
        exact (div_pos_iff_of_pos_right hs_pos).mp hi
      have hz_mem : catZeroSimplexMap (v ∘ Fin.castSucc) w' ∈
          geodesicConvexHull (v '' {j : Fin (m + 2) | 0 < w j}) :=
        geodesicConvexHull_mono himg ih
      rcases (hw'.1 (Fin.last (m + 1))).eq_or_lt with hlast0 | hlast_pos
      · have hs1 : ∑ i : Fin (m + 1), w i.castSucc = 1 := by linarith
        simpa only [hs1, TauCeti.catZeroGeodesic_one] using hz_mem
      · have hlast_mem : v (Fin.last (m + 1)) ∈
            geodesicConvexHull (v '' {j : Fin (m + 2) | 0 < w j}) :=
          subset_geodesicConvexHull _ (mem_image_of_mem v hlast_pos)
        have hs_mem : s ∈ Icc (0 : ℝ) 1 := ⟨hs_pos.le, by linarith [hw'.1 (Fin.last (m + 1))]⟩
        exact isGeodesicallyConvex_iff.mp (isGeodesicallyConvex_geodesicConvexHull _)
          (TauCeti.isGeodesicSegment_catZeroGeodesic _ _) hlast_mem hz_mem s hs_mem

/-- For every weight vector $w$ in `kkmSimplex (Fin (m + 1))`, `catZeroSimplexMap v w` belongs
to `geodesicConvexHull (Set.range v)`. -/
theorem catZeroSimplexMap_mem_geodesicConvexHull_range {m : ℕ} (v : Fin (m + 1) → X)
    {w : Fin (m + 1) → ℝ} (hw : w ∈ kkmSimplex (Fin (m + 1))) :
    catZeroSimplexMap v w ∈ geodesicConvexHull (Set.range v) :=
  geodesicConvexHull_mono (Set.image_subset_range v _)
    (mem_geodesicConvexHull_catZeroSimplexMap v hw)

/-- Evaluating `PaperLib.Metric.catZeroSimplexMap` at the $j$-th standard vertex weight recovers
$v(j)$. -/
theorem catZeroSimplexMap_single {m : ℕ} (v : Fin (m + 1) → X) (j : Fin (m + 1)) :
    catZeroSimplexMap v (fun i ↦ if i = j then 1 else 0) = v j := by
  classical
  have hw : (fun i : Fin (m + 1) ↦ if i = j then (1 : ℝ) else 0) ∈ kkmSimplex (Fin (m + 1)) := by
    rw [mem_kkmSimplex_iff]
    refine ⟨fun i ↦ ?_, by simp⟩
    split_ifs <;> norm_num
  have hmem := mem_geodesicConvexHull_catZeroSimplexMap v hw
  have hact : {i : Fin (m + 1) | 0 < (if i = j then (1 : ℝ) else 0)} = {j} := by
    ext i
    by_cases hij : i = j <;> simp [hij]
  rw [hact, Set.image_singleton, geodesicConvexHull_singleton, Set.mem_singleton_iff] at hmem
  exact hmem

/-- Continuity of `PaperLib.Metric.catZeroSimplexMap v` on the standard simplex
`kkmSimplex (Fin (m + 1))`. -/
theorem continuousOn_catZeroSimplexMap :
    ∀ {m : ℕ} (v : Fin (m + 1) → X),
      ContinuousOn (catZeroSimplexMap v) (kkmSimplex (Fin (m + 1)))
  | 0, v => continuousOn_const.congr fun _ _ ↦ catZeroSimplexMap_zero v _
  | m + 1, v => by
    intro w hw
    let s : (Fin (m + 2) → ℝ) → ℝ := fun u ↦ ∑ i : Fin (m + 1), u i.castSucc
    have hs_cont : Continuous s :=
      continuous_finsetSum _ fun i _ ↦ continuous_apply i.castSucc
    have hsw_nn : 0 ≤ s w := Finset.sum_nonneg fun i _ ↦ (mem_kkmSimplex_iff.mp hw).1 i.castSucc
    rcases hsw_nn.eq_or_lt with hsw0 | hsw_pos
    · -- Case 1: `s w = 0`, controlled by the closed-ball diameter bound around `v (Fin.last _)`
      have hcat_w : catZeroSimplexMap v w = v (Fin.last (m + 1)) :=
        catZeroSimplexMap_succ_of_nonpos v hsw0.symm.le
      set z₀ : X := v (Fin.last (m + 1))
      set D : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i : Fin (m + 2) ↦ dist z₀ (v i))
      have hrange_ball : Set.range v ⊆ closedBall z₀ D := by
        rintro _ ⟨i, rfl⟩
        exact mem_closedBall'.2 (Finset.le_sup' (fun k ↦ dist z₀ (v k)) (Finset.mem_univ i))
      have hhull_ball : geodesicConvexHull (Set.range v) ⊆ closedBall z₀ D :=
        geodesicConvexHull_subset_closedBall_of_subset hrange_ball
      have hD_nn : 0 ≤ D :=
        dist_nonneg.trans (mem_closedBall'.1 (hrange_ball ⟨0, rfl⟩))
      have hbound : ∀ u ∈ kkmSimplex (Fin (m + 2)),
          dist (catZeroSimplexMap v u) (catZeroSimplexMap v w) ≤ s u * D := by
        intro u hu
        rw [hcat_w]
        rcases le_or_gt (s u) 0 with hsu_le | hsu_pos
        · have hsu_nn : 0 ≤ s u :=
            Finset.sum_nonneg fun i _ ↦ (mem_kkmSimplex_iff.mp hu).1 i.castSucc
          rw [catZeroSimplexMap_succ_of_nonpos v hsu_le, dist_self]
          exact mul_nonneg hsu_nn hD_nn
        · rw [catZeroSimplexMap_succ_of_pos v hsu_pos]
          set u' : Fin (m + 1) → ℝ := fun i ↦ u i.castSucc / s u
          set z : X := catZeroSimplexMap (v ∘ Fin.castSucc) u'
          have hu' : u' ∈ kkmSimplex (Fin (m + 1)) := kkmSimplex_succ_castSucc hu hsu_pos
          have hz_range : z ∈ geodesicConvexHull (Set.range v) :=
            geodesicConvexHull_mono
              (Set.range_comp_subset_range Fin.castSucc v)
              (catZeroSimplexMap_mem_geodesicConvexHull_range (v ∘ Fin.castSucc) hu')
          have hz_dist : dist z₀ z ≤ D := mem_closedBall'.1 (hhull_ball hz_range)
          have hsum_u : s u + u (Fin.last (m + 1)) = 1 := by
            simpa [s, Fin.sum_univ_castSucc] using (mem_kkmSimplex_iff.mp hu).2
          have hsu_mem : s u ∈ Icc (0 : ℝ) 1 :=
            ⟨hsu_pos.le, by linarith [(mem_kkmSimplex_iff.mp hu).1 (Fin.last (m + 1))]⟩
          rw [dist_comm, (TauCeti.isGeodesicSegment_catZeroGeodesic z₀ z).dist_source_apply hsu_mem]
          exact mul_le_mul_of_nonneg_left hz_dist hsu_pos.le
      have htend_s : Tendsto (fun u ↦ s u * D) (𝓝[kkmSimplex (Fin (m + 2))] w) (𝓝 0) := by
        have hmul : Tendsto (fun u ↦ s u * D) (𝓝[kkmSimplex (Fin (m + 2))] w) (𝓝 (s w * D)) :=
          (hs_cont.mul continuous_const).continuousWithinAt
        simpa [← hsw0, zero_mul] using hmul
      exact tendsto_iff_dist_tendsto_zero.2 <|
        squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg)
          (eventually_mem_nhdsWithin.mono hbound) htend_s
    · -- Case 2: `0 < s w`, continuous by induction and joint continuity of the bicombing
      let U : Set (Fin (m + 2) → ℝ) := {u | 0 < s u}
      have hU_open : IsOpen U := isOpen_lt continuous_const hs_cont
      let φ : (Fin (m + 2) → ℝ) → (Fin (m + 1) → ℝ) := fun u i ↦ u i.castSucc / s u
      have hφ_ca : ContinuousAt φ w := continuousAt_pi.2 fun i ↦
        (continuous_apply i.castSucc).continuousAt.div hs_cont.continuousAt hsw_pos.ne'
      have hmaps : MapsTo φ (kkmSimplex (Fin (m + 2)) ∩ U) (kkmSimplex (Fin (m + 1))) :=
        fun u hu ↦ kkmSimplex_succ_castSucc hu.1 hu.2
      have hcomp : ContinuousWithinAt (fun u ↦ catZeroSimplexMap (v ∘ Fin.castSucc) (φ u))
          (kkmSimplex (Fin (m + 2)) ∩ U) w :=
        (continuousOn_catZeroSimplexMap (v ∘ Fin.castSucc) (φ w)
          (hmaps ⟨hw, hsw_pos⟩)).comp hφ_ca.continuousWithinAt hmaps
      have hgeod : ContinuousWithinAt
          (fun u ↦ TauCeti.catZeroGeodesic (v (Fin.last (m + 1)))
            (catZeroSimplexMap (v ∘ Fin.castSucc) (φ u)) (s u))
          (kkmSimplex (Fin (m + 2)) ∩ U) w :=
        TauCeti.continuous_catZeroGeodesic.continuousAt.comp_continuousWithinAt <|
          continuousWithinAt_const.prodMk (hcomp.prodMk hs_cont.continuousWithinAt)
      have hcongr : EqOn (catZeroSimplexMap v)
          (fun u ↦ TauCeti.catZeroGeodesic (v (Fin.last (m + 1)))
            (catZeroSimplexMap (v ∘ Fin.castSucc) (φ u)) (s u))
          (kkmSimplex (Fin (m + 2)) ∩ U) := fun u hu ↦
        catZeroSimplexMap_succ_of_pos v hu.2
      exact (continuousWithinAt_inter' (nhdsWithin_le_nhds (hU_open.mem_nhds hsw_pos))).1
        (hgeod.congr hcongr (hcongr ⟨hw, hsw_pos⟩))

end GeodesicSimplexMap

/-! ### Geodesic KKM Families and Intersection Theorems -/

section GeodesicKKM

variable {X : Type*}

/-- A family of subsets $(G(x))_{x \in S}$ of a pseudometric space $X$ is a **geodesic KKM map**
on $S \subseteq X$ if for every finite nonempty subset $A \subseteq S$, the geodesic convex hull
`Metric.geodesicConvexHull A` is covered by $\bigcup_{x \in A} G(x)$. -/
@[expose] def IsGeodesicKKMMapOn [PseudoMetricSpace X] (S : Set X) (G : X → Set X) : Prop :=
  ∀ A ⊆ S, A.Finite → A.Nonempty → geodesicConvexHull A ⊆ ⋃ x ∈ A, G x

/-- Definitional equality for `PaperLib.Metric.IsGeodesicKKMMapOn`. -/
theorem isGeodesicKKMMapOn_def [PseudoMetricSpace X] (S : Set X) (G : X → Set X) :
    IsGeodesicKKMMapOn S G =
      (∀ A ⊆ S, A.Finite → A.Nonempty → geodesicConvexHull A ⊆ ⋃ x ∈ A, G x) :=
  rfl

/-- Logical characterization of `PaperLib.Metric.IsGeodesicKKMMapOn`. -/
@[grind =]
theorem isGeodesicKKMMapOn_iff [PseudoMetricSpace X] {S : Set X} {G : X → Set X} :
    IsGeodesicKKMMapOn S G ↔
      ∀ A ⊆ S, A.Finite → A.Nonempty → geodesicConvexHull A ⊆ ⋃ x ∈ A, G x :=
  Iff.rfl

/-- Characterization of `PaperLib.Metric.IsGeodesicKKMMapOn` in terms of nonempty `Finset`
subsets. -/
theorem isGeodesicKKMMapOn_iff_finset [PseudoMetricSpace X] {S : Set X} {G : X → Set X} :
    IsGeodesicKKMMapOn S G ↔
      ∀ A : Finset X, (A : Set X) ⊆ S → A.Nonempty →
        geodesicConvexHull (A : Set X) ⊆ ⋃ x ∈ A, G x := by
  constructor
  · intro hG A hAS hAne
    exact hG (A : Set X) hAS A.finite_toSet hAne
  · intro hG A hAS hAfin hAne
    simpa using hG hAfin.toFinset (by simpa using hAS) (by simpa using hAne)

/-- If $G$ is a geodesic KKM map on $S$, then $x \in G(x)$ for every $x \in S$. -/
theorem IsGeodesicKKMMapOn.self_mem [PseudoMetricSpace X] {S : Set X} {G : X → Set X}
    (hG : IsGeodesicKKMMapOn S G) {x : X} (hx : x ∈ S) : x ∈ G x := by
  have hcov := hG {x} (Set.singleton_subset_iff.mpr hx) (Set.finite_singleton x)
    (Set.singleton_nonempty x) (subset_geodesicConvexHull {x} (Set.mem_singleton x))
  simpa using hcov

/-- Restricting the domain of a geodesic KKM map to a subset preserves the geodesic KKM property. -/
theorem IsGeodesicKKMMapOn.mono [PseudoMetricSpace X] {S T : Set X} {G : X → Set X}
    (hG : IsGeodesicKKMMapOn S G) (hTS : T ⊆ S) : IsGeodesicKKMMapOn T G :=
  fun A hAT hAfin hAne ↦ hG A (hAT.trans hTS) hAfin hAne

/-- Pointwise enlargement of a geodesic KKM map on $S$ remains a geodesic KKM map on $S$. -/
theorem IsGeodesicKKMMapOn.mono_correspondence [PseudoMetricSpace X] {S : Set X}
    {G₁ G₂ : X → Set X} (hG : IsGeodesicKKMMapOn S G₁) (hsub : ∀ x ∈ S, G₁ x ⊆ G₂ x) :
    IsGeodesicKKMMapOn S G₂ :=
  fun A hAS hAfin hAne ↦
    (hG A hAS hAfin hAne).trans (Set.iUnion₂_mono fun x hx ↦ hsub x (hAS hx))

private lemma nonempty_iInter_inter_geodesicConvexHull_range_fin [MetricSpace X]
    [TauCeti.IsCATZeroSpace X] {S : Set X} {G : X → Set X} (hG : IsGeodesicKKMMapOn S G)
    {m : ℕ} {v : Fin (m + 1) → X} (hv : ∀ i, v i ∈ S)
    (hclosed : ∀ i, IsClosed (((↑) : geodesicConvexHull (Set.range v) → X) ⁻¹' G (v i))) :
    ((⋂ i, G (v i)) ∩ geodesicConvexHull (Set.range v)).Nonempty := by
  classical
  let H : Set X := geodesicConvexHull (Set.range v)
  let b : kkmSimplex (Fin (m + 1)) → H :=
    fun w ↦ ⟨catZeroSimplexMap v w.1, catZeroSimplexMap_mem_geodesicConvexHull_range v w.2⟩
  have hb_cont : Continuous b :=
    (continuousOn_iff_continuous_domRestrict.mp (continuousOn_catZeroSimplexMap v)).subtype_mk _
  have : CompactSpace (kkmSimplex (Fin (m + 1))) :=
    isCompact_iff_compactSpace.mp (isCompact_kkmSimplex (Fin (m + 1)))
  let C : Fin (m + 1) → Set (Fin (m + 1) → ℝ) :=
    fun i ↦ {w | ∃ hw : w ∈ kkmSimplex (Fin (m + 1)), (b ⟨w, hw⟩ : X) ∈ G (v i)}
  have hC_closed : ∀ i, IsClosed (C i) := fun i ↦ by
    have hC_eq : C i = ((↑) : kkmSimplex (Fin (m + 1)) → Fin (m + 1) → ℝ) ''
        (b ⁻¹' (((↑) : H → X) ⁻¹' G (v i))) := by ext w; simp [C]
    rw [hC_eq]
    exact (((hclosed i).preimage hb_cont).isCompact.image continuous_subtype_val).isClosed
  have hC_ne : ∀ i, (C i).Nonempty := fun i ↦ by
    refine ⟨fun j ↦ if j = i then 1 else 0, ⟨fun j ↦ ?_, by simp⟩, ?_⟩
    · by_cases hj : j = i <;> simp [hj]
    · simpa only [b, catZeroSimplexMap_single] using hG.self_mem (hv i)
  have hcov : ∀ w ∈ kkmSimplex (Fin (m + 1)), ∃ i, 0 < w i ∧ w ∈ C i := fun w hw ↦ by
    let act : Set (Fin (m + 1)) := {i | 0 < w i}
    have hact_ne : act.Nonempty := by
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty] at h
      have hw0 : ∀ i, w i = 0 := fun i ↦ by
        have hnot : i ∉ act := by simp [h]
        exact le_antisymm (not_lt.mp hnot) ((mem_kkmSimplex_iff.mp hw).1 i)
      have hsum0 : ∑ i : Fin (m + 1), w i = 0 := Finset.sum_eq_zero fun i _ ↦ hw0 i
      linarith [hsum0, (mem_kkmSimplex_iff.mp hw).2]
    have hAX : v '' act ⊆ S := by rintro _ ⟨i, -, rfl⟩; exact hv i
    have hcov_u := hG (v '' act) hAX ((Set.toFinite act).image v) (hact_ne.image v)
      (mem_geodesicConvexHull_catZeroSimplexMap v hw)
    rcases Set.mem_iUnion₂.mp hcov_u with ⟨_, ⟨i, hi_act, rfl⟩, hmem_G⟩
    exact ⟨i, hi_act, hw, hmem_G⟩
  obtain ⟨w, hw, hall⟩ := exists_mem_kkmSimplex_forall_mem_of_isClosed hC_closed hC_ne hcov
  exact ⟨(b ⟨w, hw⟩ : X), Set.mem_iInter.mpr fun i ↦ (hall i).choose_spec, (b ⟨w, hw⟩).2⟩

/-- Finite indexed geodesic KKM theorem on $\mathrm{CAT}(0)$ metric spaces: for any geodesic KKM
map $G$ on $S \subseteq X$ and any nonempty finite family $v : \iota \to S$ such that each
$G(v_i)$ has closed preimage in `geodesicConvexHull (Set.range v)`, the intersection
$\bigl(\bigcap_{i \in \iota} G(v_i)\bigr) \cap \mathrm{geodesicConvexHull}(\mathrm{range}(v))$ is
nonempty. -/
theorem IsGeodesicKKMMapOn.nonempty_iInter_inter_geodesicConvexHull_range [MetricSpace X]
    [TauCeti.IsCATZeroSpace X] {S : Set X} {G : X → Set X} (hG : IsGeodesicKKMMapOn S G)
    {ι : Type*} [Finite ι] [Nonempty ι] {v : ι → X} (hv : ∀ i, v i ∈ S)
    (hclosed : ∀ i, IsClosed (((↑) : geodesicConvexHull (Set.range v) → X) ⁻¹' G (v i))) :
    ((⋂ i, G (v i)) ∩ geodesicConvexHull (Set.range v)).Nonempty := by
  classical
  cases nonempty_fintype ι
  set m := Fintype.card ι - 1
  have hm : Fintype.card ι = m + 1 := (Nat.succ_pred_eq_of_pos Fintype.card_pos).symm
  let e : ι ≃ Fin (m + 1) := Fintype.equivFinOfCardEq hm
  let v' : Fin (m + 1) → X := v ∘ e.symm
  have hrange : Set.range v' = Set.range v := e.symm.surjective.range_comp v
  have hsub : geodesicConvexHull (Set.range v') ⊆ geodesicConvexHull (Set.range v) := by rw [hrange]
  have hclosed' : ∀ j,
      IsClosed (((↑) : geodesicConvexHull (Set.range v') → X) ⁻¹' G (v' j)) := fun j ↦ by
    have hpre : ((↑) : geodesicConvexHull (Set.range v') → X) ⁻¹' G (v' j) =
        Set.inclusion hsub ⁻¹'
          (((↑) : geodesicConvexHull (Set.range v) → X) ⁻¹' G (v (e.symm j))) := rfl
    rw [hpre]; exact (hclosed (e.symm j)).preimage (continuous_inclusion hsub)
  obtain ⟨y, hy_inter, hy_hull⟩ :=
    nonempty_iInter_inter_geodesicConvexHull_range_fin (v := v') hG (fun j ↦ hv (e.symm j)) hclosed'
  rw [hrange] at hy_hull
  refine ⟨y, Set.mem_iInter.mpr fun i ↦ ?_, hy_hull⟩
  simpa only [v', Function.comp_apply, e.symm_apply_apply] using Set.mem_iInter.mp hy_inter (e i)

/-- Finite-subset geodesic KKM theorem with subspace-closed values: for a finite nonempty subset
$A \subseteq S$ such that each $G(x)$ ($x \in A$) has closed preimage in `geodesicConvexHull A`,
$\bigl(\bigcap_{x \in A} G(x)\bigr) \cap \mathrm{geodesicConvexHull}(A)$ is nonempty. -/
theorem IsGeodesicKKMMapOn.nonempty_biInter_inter_geodesicConvexHull_of_isClosed_preimage
    [MetricSpace X] [TauCeti.IsCATZeroSpace X] {S : Set X} {G : X → Set X}
    (hG : IsGeodesicKKMMapOn S G) {A : Set X} (hAS : A ⊆ S) (hAfin : A.Finite)
    (hAne : A.Nonempty)
    (hclosed : ∀ x ∈ A, IsClosed (((↑) : geodesicConvexHull A → X) ⁻¹' G x)) :
    ((⋂ x ∈ A, G x) ∩ geodesicConvexHull A).Nonempty := by
  have : Nonempty hAfin.toFinset := (hAfin.toFinset_nonempty.mpr hAne).to_subtype
  have hrange : Set.range ((↑) : hAfin.toFinset → X) = A := by ext x; simp [Set.Finite.mem_toFinset]
  have hclosed' : ∀ i : hAfin.toFinset,
      IsClosed (((↑) : geodesicConvexHull (Set.range ((↑) : hAfin.toFinset → X)) → X) ⁻¹' G i.1) :=
    fun i ↦ by rw [hrange]; exact hclosed i.1 (hAfin.mem_toFinset.mp i.2)
  obtain ⟨y, hy_inter, hy_hull⟩ := hG.nonempty_iInter_inter_geodesicConvexHull_range
    (fun i : hAfin.toFinset ↦ hAS (hAfin.mem_toFinset.mp i.2)) hclosed'
  rw [hrange] at hy_hull
  refine ⟨y, Set.mem_iInter₂.mpr fun x hxA ↦ ?_, hy_hull⟩
  exact Set.mem_iInter.mp hy_inter ⟨x, hAfin.mem_toFinset.mpr hxA⟩

/-- Finite-subset geodesic KKM theorem for closed values: for any finite nonempty $A \subseteq S$
with each $G(x)$ ($x \in A$) closed in $X$,
$\bigl(\bigcap_{x \in A} G(x)\bigr) \cap \mathrm{geodesicConvexHull}(A)$ is nonempty. -/
theorem IsGeodesicKKMMapOn.nonempty_biInter_inter_geodesicConvexHull [MetricSpace X]
    [TauCeti.IsCATZeroSpace X] {S : Set X} {G : X → Set X} (hG : IsGeodesicKKMMapOn S G)
    {A : Set X} (hAS : A ⊆ S) (hAfin : A.Finite) (hAne : A.Nonempty)
    (hclosed : ∀ x ∈ A, IsClosed (G x)) :
    ((⋂ x ∈ A, G x) ∩ geodesicConvexHull A).Nonempty :=
  hG.nonempty_biInter_inter_geodesicConvexHull_of_isClosed_preimage hAS hAfin hAne fun x hx ↦
    (hclosed x hx).preimage continuous_subtype_val

/-- Finite-intersection property in a geodesically convex host set $K \supseteq S$: if each $G(x)$
($x \in S$) has closed preimage in $K$, then $\bigcap_{x \in A} (G(x) \cap K)$ is nonempty for
every finite nonempty subset $A \subseteq S$. -/
theorem IsGeodesicKKMMapOn.nonempty_biInter_inter_of_isGeodesicallyConvex [MetricSpace X]
    [TauCeti.IsCATZeroSpace X] {S K : Set X} {G : X → Set X} (hG : IsGeodesicKKMMapOn S G)
    (hSK : S ⊆ K) (hK_conv : IsGeodesicallyConvex K)
    (hclosed : ∀ x ∈ S, IsClosed (((↑) : K → X) ⁻¹' G x)) {A : Set X} (hAS : A ⊆ S)
    (hAfin : A.Finite) (hAne : A.Nonempty) :
    (⋂ x ∈ A, (G x ∩ K)).Nonempty := by
  have hsub : geodesicConvexHull A ⊆ K := geodesicConvexHull_min (hAS.trans hSK) hK_conv
  have hclosed_hull : ∀ x ∈ A, IsClosed (((↑) : geodesicConvexHull A → X) ⁻¹' G x) :=
    fun x hxA ↦ by
      have hpre : ((↑) : geodesicConvexHull A → X) ⁻¹' G x =
          Set.inclusion hsub ⁻¹' (((↑) : K → X) ⁻¹' G x) := rfl
      rw [hpre]
      exact (hclosed x (hAS hxA)).preimage (continuous_inclusion hsub)
  obtain ⟨y, hyG, hy_hull⟩ :=
    hG.nonempty_biInter_inter_geodesicConvexHull_of_isClosed_preimage hAS hAfin hAne hclosed_hull
  exact ⟨y, Set.mem_iInter₂.mpr fun x hxA ↦ ⟨Set.mem_iInter₂.mp hyG x hxA, hsub hy_hull⟩⟩

/-- Global compact geodesic KKM intersection theorem on $\mathrm{CAT}(0)$ metric spaces: if
$K \subseteq X$ is nonempty, compact, and geodesically convex, $S \subseteq K$, and $G$ is a
geodesic KKM map on $S$ such that each $G(x)$ ($x \in S$) has closed preimage in $K$, then there
exists $y \in K$ such that $y \in G(x)$ for every $x \in S$. -/
theorem IsGeodesicKKMMapOn.exists_mem_forall_mem_of_isCompact [MetricSpace X]
    [TauCeti.IsCATZeroSpace X] {S K : Set X} {G : X → Set X} (hG : IsGeodesicKKMMapOn S G)
    (hSK : S ⊆ K) (hK_ne : K.Nonempty) (hK_comp : IsCompact K) (hK_conv : IsGeodesicallyConvex K)
    (hclosed : ∀ x ∈ S, IsClosed (((↑) : K → X) ⁻¹' G x)) :
    ∃ y ∈ K, ∀ x ∈ S, y ∈ G x :=
  exists_mem_forall_mem_of_isCompact_of_fip hK_ne hK_comp hclosed fun _ hAS hAfin hAne ↦
    hG.nonempty_biInter_inter_of_isGeodesicallyConvex hSK hK_conv hclosed hAS hAfin hAne

end GeodesicKKM

/-! ### Equilibrium Solution Sets, Monotonicity, Geodesic Convexity, and Minty's Lemma -/

section EquilibriumProblems

variable {X : Type*}

/-- Solution set $\{x \in C \mid \forall y \in C,\, 0 \le F(x, y)\}$ of the equilibrium problem
for $F : X \to X \to \mathbb{R}$ on $C \subseteq X$. -/
@[expose] def equibSolSet (C : Set X) (F : X → X → ℝ) : Set X :=
  {x ∈ C | ∀ y ∈ C, 0 ≤ F x y}

/-- Definitional equality for `PaperLib.Metric.equibSolSet`. -/
theorem equibSolSet_def (C : Set X) (F : X → X → ℝ) :
    equibSolSet C F = {x ∈ C | ∀ y ∈ C, 0 ≤ F x y} :=
  rfl

/-- Membership characterization of `PaperLib.Metric.equibSolSet`. -/
@[grind =]
theorem mem_equibSolSet_iff {C : Set X} {F : X → X → ℝ} {x : X} :
    x ∈ equibSolSet C F ↔ x ∈ C ∧ ∀ y ∈ C, 0 ≤ F x y :=
  Iff.rfl

/-- Every equilibrium solution on $C$ belongs to $C$. -/
theorem equibSolSet_subset (C : Set X) (F : X → X → ℝ) : equibSolSet C F ⊆ C :=
  fun _ hx ↦ hx.1

/-- A bifunction $F : X \to X \to \mathbb{R}$ is **monotone** on $C \subseteq X$ if
$F(x, y) + F(y, x) \le 0$ for all $x, y \in C$. -/
@[expose] def IsMonotoneOn (C : Set X) (F : X → X → ℝ) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, F x y + F y x ≤ 0

/-- Definitional equality for `PaperLib.Metric.IsMonotoneOn`. -/
theorem isMonotoneOn_def (C : Set X) (F : X → X → ℝ) :
    IsMonotoneOn C F = (∀ x ∈ C, ∀ y ∈ C, F x y + F y x ≤ 0) :=
  rfl

/-- Logical characterization of `PaperLib.Metric.IsMonotoneOn`. -/
@[grind =]
theorem isMonotoneOn_iff {C : Set X} {F : X → X → ℝ} :
    IsMonotoneOn C F ↔ ∀ x ∈ C, ∀ y ∈ C, F x y + F y x ≤ 0 :=
  Iff.rfl

/-- Monotonicity of a bifunction restricts to subsets. -/
theorem IsMonotoneOn.mono {C D : Set X} {F : X → X → ℝ} (hF : IsMonotoneOn C F) (hDC : D ⊆ C) :
    IsMonotoneOn D F :=
  fun x hx y hy ↦ hF x (hDC hx) y (hDC hy)

section PseudoMetricSpace

variable [PseudoMetricSpace X]

/-- A real-valued function $f : X \to \mathbb{R}$ is **geodesically convex** on $C \subseteq X$ if
for every constant-speed minimizing geodesic segment $\gamma$ joining $x, y \in C$ and every
$t \in [0, 1]$, $f(\gamma(t)) \le (1 - t) f(x) + t f(y)$. -/
@[expose] def IsGeodesicallyConvexFunOn (f : X → ℝ) (C : Set X) : Prop :=
  ∀ ⦃γ : ℝ → X⦄ ⦃x y : X⦄, TauCeti.IsGeodesicSegment γ x y → x ∈ C → y ∈ C →
    ∀ t ∈ Icc (0 : ℝ) 1, f (γ t) ≤ (1 - t) * f x + t * f y

/-- Definitional equality for `PaperLib.Metric.IsGeodesicallyConvexFunOn`. -/
theorem isGeodesicallyConvexFunOn_def (f : X → ℝ) (C : Set X) :
    IsGeodesicallyConvexFunOn f C =
      (∀ ⦃γ : ℝ → X⦄ ⦃x y : X⦄, TauCeti.IsGeodesicSegment γ x y → x ∈ C → y ∈ C →
        ∀ t ∈ Icc (0 : ℝ) 1, f (γ t) ≤ (1 - t) * f x + t * f y) :=
  rfl

/-- Logical characterization of `PaperLib.Metric.IsGeodesicallyConvexFunOn`. -/
@[grind =]
theorem isGeodesicallyConvexFunOn_iff {f : X → ℝ} {C : Set X} :
    IsGeodesicallyConvexFunOn f C ↔
      ∀ ⦃γ : ℝ → X⦄ ⦃x y : X⦄, TauCeti.IsGeodesicSegment γ x y → x ∈ C → y ∈ C →
        ∀ t ∈ Icc (0 : ℝ) 1, f (γ t) ≤ (1 - t) * f x + t * f y :=
  Iff.rfl

/-- Geodesic convexity of a function restricts to subsets. -/
theorem IsGeodesicallyConvexFunOn.mono {f : X → ℝ} {C D : Set X}
    (hf : IsGeodesicallyConvexFunOn f C) (hDC : D ⊆ C) : IsGeodesicallyConvexFunOn f D :=
  fun _ _ _ hγ hx hy t ht ↦ hf hγ (hDC hx) (hDC hy) t ht

/-- Strict sublevel sets $\{y \in C \mid f(y) < c\}$ of a geodesically convex function on a
geodesically convex set $C$ are geodesically convex. -/
theorem IsGeodesicallyConvexFunOn.isGeodesicallyConvex_sublevel_lt {f : X → ℝ} {C : Set X}
    (hf : IsGeodesicallyConvexFunOn f C) (hC : IsGeodesicallyConvex C) (c : ℝ) :
    IsGeodesicallyConvex {y ∈ C | f y < c} := by
  rw [isGeodesicallyConvex_iff]
  intro γ x y hγ hx hy t ht
  refine ⟨isGeodesicallyConvex_iff.mp hC hγ hx.1 hy.1 t ht, ?_⟩
  have hle := hf hγ hx.1 hy.1 t ht
  rcases ht.1.eq_or_lt with rfl | ht_pos
  · linarith [hx.2]
  · have h1 : (1 - t) * f x ≤ (1 - t) * c := mul_le_mul_of_nonneg_left hx.2.le (sub_nonneg.2 ht.2)
    have h2 : t * f y < t * c := mul_lt_mul_of_pos_left hy.2 ht_pos
    linarith

/-- Non-strict sublevel sets $\{y \in C \mid f(y) \le c\}$ of a geodesically convex function on a
geodesically convex set $C$ are geodesically convex. -/
theorem IsGeodesicallyConvexFunOn.isGeodesicallyConvex_sublevel_le {f : X → ℝ} {C : Set X}
    (hf : IsGeodesicallyConvexFunOn f C) (hC : IsGeodesicallyConvex C) (c : ℝ) :
    IsGeodesicallyConvex {y ∈ C | f y ≤ c} := by
  rw [isGeodesicallyConvex_iff]
  intro γ x y hγ hx hy t ht
  refine ⟨isGeodesicallyConvex_iff.mp hC hγ hx.1 hy.1 t ht, ?_⟩
  have hle := hf hγ hx.1 hy.1 t ht
  have h1 : (1 - t) * f x ≤ (1 - t) * c := mul_le_mul_of_nonneg_left hx.2 (sub_nonneg.2 ht.2)
  have h2 : t * f y ≤ t * c := mul_le_mul_of_nonneg_left hy.2 ht.1
  linarith

/-- **Geodesic Minty Lemma**: on a geodesically convex subset $C$ of a geodesic pseudometric space,
if $0 \le F(z, z)$ for all $z \in C$, $u \mapsto F(u, y)$ is upper semicontinuous on $C$ for each
$y \in C$, $F(z, \cdot)$ is geodesically convex on $C$ for each $z \in C$, and $F$ is monotone on
$C$, then $x \in \mathrm{equibSolSet}(C, F)$ if and only if $x \in C$ and $F(y, x) \le 0$ for all
$y \in C$. -/
theorem minty_lemma_of_isGeodesicallyConvex [TauCeti.IsGeodesicSpace X] {C : Set X}
    {F : X → X → ℝ} (hC_conv : IsGeodesicallyConvex C) (hdiag : ∀ z ∈ C, 0 ≤ F z z)
    (husc : ∀ y ∈ C, UpperSemicontinuousOn (fun z ↦ F z y) C)
    (hconv : ∀ z ∈ C, IsGeodesicallyConvexFunOn (F z) C) (hmono : IsMonotoneOn C F) {x : X} :
    x ∈ equibSolSet C F ↔ x ∈ C ∧ ∀ y ∈ C, F y x ≤ 0 := by
  constructor
  · rintro ⟨hxC, hx_sol⟩
    refine ⟨hxC, fun y hyC ↦ ?_⟩
    linarith [hx_sol y hyC, hmono x hxC y hyC]
  · rintro ⟨hxC, hdual⟩
    refine ⟨hxC, fun y hyC ↦ ?_⟩
    obtain ⟨γ, hγ⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment x y
    let u : ℕ → X := fun n ↦ γ (1 / (n + 2 : ℝ))
    have ht_mem (n : ℕ) : (1 / (n + 2 : ℝ)) ∈ Icc (0 : ℝ) 1 :=
      ⟨by positivity, div_le_one_of_le₀ (by linarith) (by positivity)⟩
    have huC (n : ℕ) : u n ∈ C := isGeodesicallyConvex_iff.mp hC_conv hγ hxC hyC _ (ht_mem n)
    have hu_nonneg (n : ℕ) : 0 ≤ F (u n) y := by
      set t : ℝ := 1 / (n + 2 : ℝ)
      have ht_pos : 0 < t := by positivity
      have h1t_nn : 0 ≤ 1 - t := sub_nonneg.2 (ht_mem n).2
      have hdiag_u := hdiag (u n) (huC n)
      have hcvx := hconv (u n) (huC n) hγ hxC hyC t (ht_mem n)
      have hfx : F (u n) x ≤ 0 := hdual (u n) (huC n)
      exact nonneg_of_mul_nonneg_right (by nlinarith) ht_pos
    have ht_lim : Tendsto (fun n : ℕ ↦ (1 / (n + 2 : ℝ))) atTop (𝓝 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun n ↦ by
        simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two]
    have hu_lim : Tendsto u atTop (𝓝 x) := by
      have hγ_cwa : ContinuousWithinAt γ (Icc (0 : ℝ) 1) 0 :=
        hγ.continuousOn 0 (left_mem_Icc.2 zero_le_one)
      have hu_within : Tendsto (fun n : ℕ ↦ (1 / (n + 2 : ℝ))) atTop (𝓝[Icc (0 : ℝ) 1] 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ht_lim
          (Eventually.of_forall ht_mem)
      rw [← hγ.source]; exact hγ_cwa.tendsto.comp hu_within
    have hu_withinC : Tendsto u atTop (𝓝[C] x) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hu_lim (Eventually.of_forall huC)
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    have hev : ∀ᶠ z in 𝓝[C] x, F z y < F x y + ε :=
      husc y hyC x hxC (F x y + ε) (lt_add_of_pos_right _ hε)
    obtain ⟨n, hn⟩ := (hu_withinC.eventually hev).exists
    linarith [hu_nonneg n]

end PseudoMetricSpace

/-! ### Compact and Proper $\mathrm{CAT}(0)$ Equilibrium Existence Theorems -/

section Existence

/-- If $C$ is geodesically convex, $0 \le F(x, x)$ for all $x \in C$, and every strict sublevel
set $\{y \in C \mid F(x, y) < 0\}$ ($x \in C$) is geodesically convex, then the equilibrium
sublevel family $y \mapsto \{x \in C \mid 0 \le F(x, y)\}$ is a geodesic KKM map on $C$. -/
theorem isGeodesicKKMMapOn_equibLevelSet {X : Type*} [PseudoMetricSpace X] {C : Set X}
    {F : X → X → ℝ} (hC_conv : IsGeodesicallyConvex C) (hdiag : ∀ x ∈ C, 0 ≤ F x x)
    (hsub_conv : ∀ x ∈ C, IsGeodesicallyConvex {y ∈ C | F x y < 0}) :
    IsGeodesicKKMMapOn C (fun y ↦ {x ∈ C | 0 ≤ F x y}) := by
  intro A hAC _ _ x hx_hull
  have hxC : x ∈ C := geodesicConvexHull_min hAC hC_conv hx_hull
  by_contra hx_notMem
  have hA_sub : A ⊆ {y ∈ C | F x y < 0} := fun y hyA ↦
    ⟨hAC hyA, lt_of_not_ge fun hge ↦ hx_notMem (Set.mem_biUnion hyA ⟨hxC, hge⟩)⟩
  have hx_lt : x ∈ {y ∈ C | F x y < 0} :=
    geodesicConvexHull_min hA_sub (hsub_conv x hxC) hx_hull
  exact not_lt_of_ge (hdiag x hxC) hx_lt.2

/-- **Compact Geodesic Ky Fan Equilibrium Theorem**: on a nonempty compact geodesically convex
subset $K$ of a $\mathrm{CAT}(0)$ metric space, if $0 \le F(x, x)$ for all $x \in K$,
$x \mapsto F(x, y)$ is upper semicontinuous on $K$ for every $y \in K$, and each strict sublevel set
$\{y \in K \mid F(x, y) < 0\}$ ($x \in K$) is geodesically convex, then the equilibrium solution set
`PaperLib.Metric.equibSolSet K F` is nonempty. -/
theorem exists_mem_equibSolSet_of_isCompact {X : Type*} [MetricSpace X] [TauCeti.IsCATZeroSpace X]
    {K : Set X} (hK_ne : K.Nonempty) (hK_comp : IsCompact K) (hK_conv : IsGeodesicallyConvex K)
    {F : X → X → ℝ} (hdiag : ∀ x ∈ K, 0 ≤ F x x)
    (husc : ∀ y ∈ K, UpperSemicontinuousOn (fun x ↦ F x y) K)
    (hsub_conv : ∀ x ∈ K, IsGeodesicallyConvex {y ∈ K | F x y < 0}) :
    (equibSolSet K F).Nonempty := by
  have hKKM := isGeodesicKKMMapOn_equibLevelSet hK_conv hdiag hsub_conv
  have hclosed : ∀ y ∈ K, IsClosed (((↑) : K → X) ⁻¹' {x ∈ K | 0 ≤ F x y}) := fun y hy ↦ by
    have heq : ((↑) : K → X) ⁻¹' {x ∈ K | 0 ≤ F x y} =
        (K.domRestrict (fun x ↦ F x y)) ⁻¹' Set.Ici (0 : ℝ) := by
      ext x
      exact ⟨fun hx ↦ hx.2, fun hx ↦ ⟨x.2, hx⟩⟩
    rw [heq]
    exact (upperSemicontinuousOn_iff_restrict.mpr (husc y hy)).isClosed_preimage 0
  obtain ⟨xStar, hxK, hx_all⟩ :=
    hKKM.exists_mem_forall_mem_of_isCompact Subset.rfl hK_ne hK_comp hK_conv hclosed
  exact ⟨xStar, hxK, fun y hy ↦ (hx_all y hy).2⟩

private lemma exists_mem_equibSolSet_of_not_tendsto_dist {X : Type*} [MetricSpace X]
    [ProperSpace X] {C : Set X} (hC_closed : IsClosed C) {F : X → X → ℝ}
    (husc : ∀ y ∈ C, UpperSemicontinuousOn (fun x ↦ F x y) C) {z₀ : X} {R : ℕ → ℝ}
    (hR_lim : Tendsto R atTop atTop) {x : ℕ → X} (hxC : ∀ n, x n ∈ C)
    (hx_sol : ∀ n, ∀ y ∈ C ∩ closedBall z₀ (R n), 0 ≤ F (x n) y)
    (hnb : ¬ Tendsto (fun n ↦ dist (x n) z₀) atTop atTop) :
    (equibSolSet C F).Nonempty := by
  rw [tendsto_atTop_atTop] at hnb
  push Not at hnb
  obtain ⟨B, hB⟩ := hnb
  have hfreq : ∃ᶠ n in atTop, x n ∈ closedBall z₀ B :=
    frequently_atTop.2 fun N ↦
      let ⟨n, hn, hlt⟩ := hB N
      ⟨n, hn, mem_closedBall.2 hlt.le⟩
  obtain ⟨a, -, φ, hφ_mono, hφ_lim⟩ :=
    tendsto_subseq_of_frequently_bounded isBounded_closedBall hfreq
  have haC : a ∈ C :=
    hC_closed.mem_of_tendsto hφ_lim (Eventually.of_forall fun k ↦ hxC (φ k))
  refine ⟨a, haC, fun y hyC ↦ ?_⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hR_lim.eventually_ge_atTop (dist y z₀))
  have hev_nonneg : ∀ᶠ k in atTop, 0 ≤ F (x (φ k)) y :=
    eventually_atTop.2 ⟨N, fun k hk ↦
      hx_sol (φ k) y ⟨hyC, mem_closedBall.2 (hN (φ k) (hk.trans (hφ_mono.id_le k)))⟩⟩
  have hφ_withinC : Tendsto (x ∘ φ) atTop (𝓝[C] a) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hφ_lim
      (Eventually.of_forall fun k ↦ hxC (φ k))
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  have hev_lt : ∀ᶠ k in atTop, F (x (φ k)) y < F a y + ε :=
    hφ_withinC.eventually (husc y hyC a haC (F a y + ε) (lt_add_of_pos_right _ hε))
  obtain ⟨k, hge, hlt⟩ := (hev_nonneg.and hev_lt).exists
  linarith

private lemma exists_seq_equibSolSet_truncation {X : Type*} [MetricSpace X] [ProperSpace X]
    [TauCeti.IsCATZeroSpace X] {C : Set X} (hC_ne : C.Nonempty) (hC_closed : IsClosed C)
    (hC_conv : IsGeodesicallyConvex C) {F : X → X → ℝ} (hdiag : ∀ x ∈ C, 0 ≤ F x x)
    (husc : ∀ y ∈ C, UpperSemicontinuousOn (fun x ↦ F x y) C)
    (hsub_conv : ∀ x ∈ C, IsGeodesicallyConvex {y ∈ C | F x y < 0}) (z₀ : X) :
    ∃ R₀ : ℝ, 0 ≤ R₀ ∧ ∃ x : ℕ → X, (∀ n : ℕ, x n ∈ C ∩ closedBall z₀ (R₀ + n)) ∧
      (∀ n : ℕ, ∀ y ∈ C ∩ closedBall z₀ (R₀ + n), 0 ≤ F (x n) y) := by
  obtain ⟨c₀, hc₀⟩ := hC_ne
  refine ⟨dist c₀ z₀, dist_nonneg, ?_⟩
  have hex (n : ℕ) : (equibSolSet (C ∩ closedBall z₀ (dist c₀ z₀ + n)) F).Nonempty := by
    let K := C ∩ closedBall z₀ (dist c₀ z₀ + n)
    have hK_ne : K.Nonempty :=
      ⟨c₀, hc₀, mem_closedBall.2 (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩
    refine exists_mem_equibSolSet_of_isCompact hK_ne
      ((isCompact_closedBall z₀ _).inter_left hC_closed)
      (hC_conv.inter (isGeodesicallyConvex_closedBall _ _))
      (fun x hx ↦ hdiag x hx.1) (fun y hy ↦ (husc y hy.1).mono inter_subset_left)
      (fun x hx ↦ ?_)
    have heq : {y ∈ K | F x y < 0} = {y ∈ C | F x y < 0} ∩ closedBall z₀ (dist c₀ z₀ + n) := by
      ext y; simp only [K, mem_ofPred_eq, mem_inter_iff]; tauto
    rw [heq]
    exact (hsub_conv x hx.1).inter (isGeodesicallyConvex_closedBall _ _)
  choose x hx using hex
  exact ⟨x, fun n ↦ (hx n).1, fun n ↦ (hx n).2⟩

/-- **Unbounded Proper $\mathrm{CAT}(0)$ Equilibrium Theorem (Geodesic Convexity Form)**: on a
nonempty closed geodesically convex subset $C$ of a proper $\mathrm{CAT}(0)$ metric space $X$, if
$0 \le F(x, x)$ for all $x \in C$, $x \mapsto F(x, y)$ is upper semicontinuous on $C$ for each
$y \in C$, $F(x, \cdot)$ is geodesically convex on $C$ for each $x \in C$, and $F$ satisfies the
non-strict coercivity condition that every diverging sequence $(y_n)$ in $C$ admits $x^* \in C$
and $n_0$ with $F(y_n, x^*) \le 0$ for all $n \ge n_0$, then `PaperLib.Metric.equibSolSet C F` is
nonempty. -/
theorem exists_mem_equibSolSet_of_isGeodesicallyConvex {X : Type*} [MetricSpace X] [ProperSpace X]
    [TauCeti.IsCATZeroSpace X] {C : Set X} (hC_ne : C.Nonempty) (hC_closed : IsClosed C)
    (hC_conv : IsGeodesicallyConvex C) {F : X → X → ℝ} (hdiag : ∀ x ∈ C, 0 ≤ F x x)
    (husc : ∀ y ∈ C, UpperSemicontinuousOn (fun x ↦ F x y) C)
    (hconv : ∀ x ∈ C, IsGeodesicallyConvexFunOn (F x) C) {z₀ : X}
    (hcoerc : ∀ y : ℕ → C, Tendsto (fun n ↦ dist (y n : X) z₀) atTop atTop →
      ∃ xStar ∈ C, ∃ n₀ : ℕ, ∀ n ≥ n₀, F (y n) xStar ≤ 0) :
    (equibSolSet C F).Nonempty := by
  -- Step 1: solve the truncated equilibrium problems on `C ∩ closedBall z₀ (R₀ + n)`
  have hsub_conv : ∀ x ∈ C, IsGeodesicallyConvex {y ∈ C | F x y < 0} := fun x hx ↦
    (hconv x hx).isGeodesicallyConvex_sublevel_lt hC_conv 0
  obtain ⟨R₀, hR₀, x, hx_mem, hx_sol⟩ :=
    exists_seq_equibSolSet_truncation hC_ne hC_closed hC_conv hdiag husc hsub_conv z₀
  have hR_lim : Tendsto (fun n : ℕ ↦ R₀ + n) atTop atTop :=
    tendsto_atTop_add_const_left atTop R₀ tendsto_natCast_atTop_atTop
  -- Step 2: if `(x n)` diverges, coercivity + geodesic convexity promote `x n` to a global sol
  by_cases hdiv : Tendsto (fun n ↦ dist (x n) z₀) atTop atTop
  · obtain ⟨xStar, hxStarC, n₀, hn₀⟩ := hcoerc (fun n ↦ ⟨x n, (hx_mem n).1⟩) hdiv
    set n := max n₀ (Nat.floor (dist xStar z₀) + 1)
    have hdist_lt : dist xStar z₀ < R₀ + n := by
      have h1 : dist xStar z₀ < (Nat.floor (dist xStar z₀) + 1 : ℕ) := by
        push_cast; exact Nat.lt_floor_add_one _
      have h2 : ((Nat.floor (dist xStar z₀) + 1 : ℕ) : ℝ) ≤ n := by
        exact_mod_cast le_max_right n₀ (Nat.floor (dist xStar z₀) + 1)
      linarith
    refine ⟨x n, (hx_mem n).1, fun y hyC ↦ ?_⟩
    obtain ⟨γ, hγ⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment xStar y
    set r : ℝ := (R₀ + n) - dist xStar z₀
    have hr_pos : 0 < r := sub_pos.2 hdist_lt
    set t : ℝ := min (1 / 2) (r / (dist xStar y + 1))
    have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hr_pos (by positivity))
    have ht_mem : t ∈ Icc (0 : ℝ) 1 := ⟨ht_pos.le, (min_le_left _ _).trans (by norm_num)⟩
    have hγt_C : γ t ∈ C := isGeodesicallyConvex_iff.mp hC_conv hγ hxStarC hyC t ht_mem
    have hγt_ball : γ t ∈ closedBall z₀ (R₀ + n) := by
      rw [mem_closedBall]
      have htri := dist_triangle (γ t) xStar z₀
      rw [dist_comm (γ t) xStar, hγ.dist_source_apply ht_mem] at htri
      have hden : 0 < dist xStar y + 1 := by positivity
      have hle1 : t * (dist xStar y + 1) ≤ r := (le_div_iff₀ hden).1 (min_le_right _ _)
      linarith [ht_pos.le]
    have hge := hx_sol n (γ t) ⟨hγt_C, hγt_ball⟩
    have hcvx := hconv (x n) (hx_mem n).1 hγ hxStarC hyC t ht_mem
    have hxn_xStar : F (x n) xStar ≤ 0 := hn₀ n (le_max_left _ _)
    have h1t_nn : 0 ≤ 1 - t := sub_nonneg.2 ht_mem.2
    exact nonneg_of_mul_nonneg_right (by nlinarith) ht_pos
  · exact exists_mem_equibSolSet_of_not_tendsto_dist hC_closed husc hR_lim
      (fun n ↦ (hx_mem n).1) hx_sol hdiv

/-- **Unbounded Proper $\mathrm{CAT}(0)$ Equilibrium Theorem (Strict Coercivity Form)**: on a
nonempty closed geodesically convex subset $C$ of a proper $\mathrm{CAT}(0)$ metric space $X$, if
$0 \le F(x, x)$ for all $x \in C$, $x \mapsto F(x, y)$ is upper semicontinuous on $C$ for each
$y \in C$, each strict sublevel set $\{y \in C \mid F(x, y) < 0\}$ ($x \in C$) is geodesically
convex, and $F$ satisfies the strict coercivity condition that every diverging sequence $(y_n)$ in
$C$ admits $x^* \in C$ and $n_0$ with $F(y_n, x^*) < 0$ for all $n \ge n_0$, then
`PaperLib.Metric.equibSolSet C F` is nonempty. -/
theorem exists_mem_equibSolSet_of_strict_coercivity {X : Type*} [MetricSpace X] [ProperSpace X]
    [TauCeti.IsCATZeroSpace X] {C : Set X} (hC_ne : C.Nonempty) (hC_closed : IsClosed C)
    (hC_conv : IsGeodesicallyConvex C) {F : X → X → ℝ} (hdiag : ∀ x ∈ C, 0 ≤ F x x)
    (husc : ∀ y ∈ C, UpperSemicontinuousOn (fun x ↦ F x y) C)
    (hsub_conv : ∀ x ∈ C, IsGeodesicallyConvex {y ∈ C | F x y < 0}) {z₀ : X}
    (hcoerc : ∀ y : ℕ → C, Tendsto (fun n ↦ dist (y n : X) z₀) atTop atTop →
      ∃ xStar ∈ C, ∃ n₀ : ℕ, ∀ n ≥ n₀, F (y n) xStar < 0) :
    (equibSolSet C F).Nonempty := by
  obtain ⟨R₀, hR₀, x, hx_mem, hx_sol⟩ :=
    exists_seq_equibSolSet_truncation hC_ne hC_closed hC_conv hdiag husc hsub_conv z₀
  have hR_lim : Tendsto (fun n : ℕ ↦ R₀ + n) atTop atTop :=
    tendsto_atTop_add_const_left atTop R₀ tendsto_natCast_atTop_atTop
  by_cases hdiv : Tendsto (fun n ↦ dist (x n) z₀) atTop atTop
  · exfalso
    obtain ⟨xStar, hxStarC, n₀, hn₀⟩ := hcoerc (fun n ↦ ⟨x n, (hx_mem n).1⟩) hdiv
    set n := max n₀ (Nat.ceil (dist xStar z₀))
    have hxStar_ball : xStar ∈ closedBall z₀ (R₀ + n) := by
      rw [mem_closedBall]
      have h1 : dist xStar z₀ ≤ (Nat.ceil (dist xStar z₀) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil (dist xStar z₀) : ℝ) ≤ n := by
        exact_mod_cast le_max_right n₀ (Nat.ceil (dist xStar z₀))
      linarith
    exact not_lt_of_ge (hx_sol n xStar ⟨hxStarC, hxStar_ball⟩) (hn₀ n (le_max_left _ _))
  · exact exists_mem_equibSolSet_of_not_tendsto_dist hC_closed husc hR_lim
      (fun n ↦ (hx_mem n).1) hx_sol hdiv

end Existence

end EquilibriumProblems

/-! ### Concrete Positive and Sharpness Witnesses on $\mathbb{R}$ -/

section Witnesses

private lemma isGeodesicSegment_real_eq {γ : ℝ → ℝ} {a b t : ℝ}
    (hγ : TauCeti.IsGeodesicSegment γ a b) (ht : t ∈ Icc (0 : ℝ) 1) :
    γ t = (1 - t) * a + t * b := by
  rw [hγ.eq_lineMap ht, AffineMap.lineMap_apply_ring']
  ring

private lemma isGeodesicallyConvex_Iio_real (c : ℝ) : IsGeodesicallyConvex (Iio c) := by
  rw [isGeodesicallyConvex_iff]
  intro γ a b hγ ha hb t ht
  rw [mem_Iio, isGeodesicSegment_real_eq hγ ht]
  rcases ht.1.eq_or_lt with rfl | ht_pos
  · simpa using ha
  · have h1 : (1 - t) * a ≤ (1 - t) * c := mul_le_mul_of_nonneg_left ha.le (sub_nonneg.2 ht.2)
    have h2 : t * b < t * c := mul_lt_mul_of_pos_left hb ht_pos
    linarith

private lemma isGeodesicallyConvex_Ioi_real (c : ℝ) : IsGeodesicallyConvex (Ioi c) := by
  rw [isGeodesicallyConvex_iff]
  intro γ a b hγ ha hb t ht
  rw [mem_Ioi, isGeodesicSegment_real_eq hγ ht]
  rcases ht.1.eq_or_lt with rfl | ht_pos
  · simpa using ha
  · have h1 : (1 - t) * c ≤ (1 - t) * a := mul_le_mul_of_nonneg_left ha.le (sub_nonneg.2 ht.2)
    have h2 : t * c < t * b := mul_lt_mul_of_pos_left hb ht_pos
    linarith

/-- Positive geodesic KKM witness on $[0, 1] \subseteq \mathbb{R}$: the family
$x \mapsto (-\infty, x]$ is a geodesic KKM map on $[0, 1]$. -/
theorem isGeodesicKKMMapOn_Icc_Iic :
    IsGeodesicKKMMapOn (Icc (0 : ℝ) 1) Iic := by
  intro A _ _ _ y hy
  by_contra hy_notMem
  have hA_lt : A ⊆ Iio y := fun x hxA ↦
    lt_of_not_ge fun hxy ↦ hy_notMem (mem_biUnion hxA hxy)
  exact lt_irrefl y (geodesicConvexHull_min hA_lt (isGeodesicallyConvex_Iio_real y) hy)

/-- Negative geodesic KKM witness on $[0, 1] \subseteq \mathbb{R}$: the nonempty singleton family
$x \mapsto \{1 - x / 2\}$ is not a geodesic KKM map on $[0, 1]$. -/
theorem not_isGeodesicKKMMapOn_Icc_singleton_sub_half :
    ¬ IsGeodesicKKMMapOn (Icc (0 : ℝ) 1) (fun x ↦ {1 - x / 2}) := by
  intro hG
  have h0 : (0 : ℝ) ∈ ({1 - (0 : ℝ) / 2} : Set ℝ) :=
    hG.self_mem (left_mem_Icc.mpr zero_le_one)
  simp only [mem_singleton_iff] at h0
  linarith

/-- Compact equilibrium witness on $[0, 1] \subseteq \mathbb{R}$: applying
`PaperLib.Metric.exists_mem_equibSolSet_of_isCompact` to $F(x, y) = (2 x - 1)(y - x)$ yields a
nonempty equilibrium solution set on $[0, 1]$. -/
theorem exists_mem_equibSolSet_Icc_real :
    (equibSolSet (Icc (0 : ℝ) 1) (fun x y ↦ (2 * x - 1) * (y - x))).Nonempty := by
  refine exists_mem_equibSolSet_of_isCompact (nonempty_Icc.2 zero_le_one) isCompact_Icc
    isGeodesicallyConvex_Icc_zero_one (fun x _ ↦ by simp)
    (fun y _ ↦ (by fun_prop : Continuous fun x : ℝ ↦
      (2 * x - 1) * (y - x)).continuousOn.upperSemicontinuousOn)
    fun x _ ↦ ?_
  rw [isGeodesicallyConvex_iff]
  intro γ a b hγ ha hb t ht
  refine ⟨isGeodesicallyConvex_iff.mp isGeodesicallyConvex_Icc_zero_one hγ ha.1 hb.1 t ht, ?_⟩
  rw [isGeodesicSegment_real_eq hγ ht]
  have hid : (2 * x - 1) * ((1 - t) * a + t * b - x) =
      (1 - t) * ((2 * x - 1) * (a - x)) + t * ((2 * x - 1) * (b - x)) := by ring
  rw [hid]
  rcases ht.1.eq_or_lt with rfl | ht_pos
  · simpa using ha.2
  · have h1 : (1 - t) * ((2 * x - 1) * (a - x)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 ht.2) ha.2.le
    have h2 : t * ((2 * x - 1) * (b - x)) < 0 := mul_neg_of_pos_of_neg ht_pos hb.2
    linarith

/-- Unbounded equilibrium witness on $\mathbb{R}$: the bifunction $F(x, y) = (x - 1)(y - x)$
satisfies all hypotheses of `PaperLib.Metric.exists_mem_equibSolSet_of_isGeodesicallyConvex` on
`Set.univ` with unique equilibrium $1$. -/
theorem exists_mem_equibSolSet_real :
    (equibSolSet (univ : Set ℝ) (fun x y ↦ (x - 1) * (y - x))).Nonempty := by
  refine exists_mem_equibSolSet_of_isGeodesicallyConvex univ_nonempty isClosed_univ
    isGeodesicallyConvex_univ (fun x _ ↦ by simp)
    (fun y _ ↦ (by fun_prop : Continuous fun x : ℝ ↦
      (x - 1) * (y - x)).continuousOn.upperSemicontinuousOn)
    (fun x _ γ a b hγ _ _ t ht ↦ ?_) (z₀ := 0) fun y hdiv ↦ ?_
  · rw [isGeodesicSegment_real_eq hγ ht]
    have hid : (x - 1) * ((1 - t) * a + t * b - x) =
        (1 - t) * ((x - 1) * (a - x)) + t * ((x - 1) * (b - x)) := by ring
    rw [hid]
  · refine ⟨1, mem_univ 1, ?_⟩
    rw [tendsto_atTop_atTop] at hdiv
    obtain ⟨n₀, hn₀⟩ := hdiv 2
    refine ⟨n₀, fun n hn ↦ ?_⟩
    nlinarith [hn₀ n hn, sq_nonneg ((y n : ℝ) - 1)]

/-- Exact characterization of the equilibrium set of $F(x, y) = (x - 1)(y - x)$ on $\mathbb{R}$. -/
theorem equibSolSet_real_witness_eq_singleton :
    equibSolSet (univ : Set ℝ) (fun x y ↦ (x - 1) * (y - x)) = {1} := by
  ext x; simp only [mem_equibSolSet_iff, mem_univ, true_and, mem_singleton_iff]
  refine ⟨fun h ↦ by_contradiction fun hx1 ↦ ?_, by rintro rfl y _; norm_num⟩
  have hlt := h (x - (x - 1)) trivial
  have hid : (x - 1) * ((x - (x - 1)) - x) = -((x - 1) ^ 2) := by ring
  rw [hid] at hlt
  linarith [sq_pos_of_ne_zero (sub_ne_zero.2 hx1)]

/-- **Negative sharpness witness for coercivity on $\mathbb{R}$**: the bifunction
$F(x, y) = \min(0, 1 - (y - x))$ on `Set.univ : Set ℝ` satisfies $F(x, x) = 0$, continuity (hence
upper semicontinuity in $x$ and lower semicontinuity in $y$), geodesic convexity of every strict
sublevel set $\{y \mid F(x, y) < 0\}$, monotonicity on $\mathbb{R}$, and non-strict coercivity
$F(y_n, x^*) \le 0$ along every diverging sequence, yet
`PaperLib.Metric.equibSolSet Set.univ F = ∅`. Thus
`PaperLib.Metric.exists_mem_equibSolSet_of_strict_coercivity` fails if `< 0` is weakened to
`≤ 0`. -/
theorem exists_bifunction_sharp_coercivity_real :
    ∃ F : ℝ → ℝ → ℝ,
      (∀ x ∈ (univ : Set ℝ), F x x = 0) ∧
      (∀ y ∈ (univ : Set ℝ), UpperSemicontinuousOn (fun x ↦ F x y) univ) ∧
      (∀ x ∈ (univ : Set ℝ), LowerSemicontinuousOn (F x) univ) ∧
      (∀ x ∈ (univ : Set ℝ), IsGeodesicallyConvex {y ∈ (univ : Set ℝ) | F x y < 0}) ∧
      IsMonotoneOn (univ : Set ℝ) F ∧
      (∀ y : ℕ → (univ : Set ℝ), Tendsto (fun n ↦ dist (y n : ℝ) 0) atTop atTop →
        ∃ xStar ∈ (univ : Set ℝ), ∃ n₀ : ℕ, ∀ n ≥ n₀, F (y n) xStar ≤ 0) ∧
      equibSolSet (univ : Set ℝ) F = ∅ := by
  refine ⟨fun x y ↦ min 0 (1 - (y - x)), fun _ _ ↦ by simp,
    fun y _ ↦ (by fun_prop : Continuous fun x : ℝ ↦
      min 0 (1 - (y - x))).continuousOn.upperSemicontinuousOn,
    fun x _ ↦ (by fun_prop : Continuous fun y : ℝ ↦
      min 0 (1 - (y - x))).continuousOn.lowerSemicontinuousOn,
    ?_, fun _ _ _ _ ↦ add_nonpos (min_le_left _ _) (min_le_left _ _),
    fun _ _ ↦ ⟨0, mem_univ 0, 0, fun _ _ ↦ min_le_left _ _⟩, ?_⟩
  · intro x _
    have heq : {y ∈ (univ : Set ℝ) | min 0 (1 - (y - x)) < 0} = Ioi (x + 1) := by
      ext y
      simp only [mem_ofPred_eq, mem_univ, true_and, min_lt_iff, lt_self_iff_false, false_or,
        mem_Ioi]
      constructor <;> intro h <;> linarith
    rw [heq]
    exact isGeodesicallyConvex_Ioi_real (x + 1)
  · ext x; simp only [mem_equibSolSet_iff, mem_univ, true_and, mem_empty_iff_false, iff_false]
    intro h; have hlt := h (x + 2) trivial
    have hev : min (0 : ℝ) (1 - (x + 2 - x)) = -1 := by norm_num
    linarith

end Witnesses

end PaperLib.Metric
