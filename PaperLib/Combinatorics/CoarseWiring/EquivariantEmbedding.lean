module

public import PaperLib.Combinatorics.CoarseWiring.FineToCoarse

import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic
import Mathlib.Topology.Homotopy.Lifting
import TauCeti.AlgebraicTopology.UniversalCover.Deck.Connected.Basic
import TauCeti.Analysis.Calculus.Sard.LowDimension
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Minimizing
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Distance
import TauCeti.Geometry.Manifold.Topology
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Equivariant Thick Embeddings of Thickened Orbital Graphs

This module constructs vertex-equivariant $\varepsilon$-thick topological embeddings of
thickened orbital graphs $K_T(\mathcal{G}_{x_0}^L)$ into Riemannian coverings $M \to N$
of compact smooth boundaryless manifolds of dimension $n \ge 3$:

1. **Chart segments and general-position avoidance (`chartSeg`, `exists_mem_open_avoiding`)**:
   transversality / Sard-type avoidance in local charts of dimension at least $3$.
2. **Homotopic piecewise-linear paths in general position**: replacing finitely many paths in
   the compact base manifold by homotopic rel $\{0, 1\}$ piecewise-linear chart paths whose open
   interiors are pairwise disjoint and avoid the base vertices.
3. **Equivariant thick embedding (`TauCeti.Manifold.exists_isThickEmbedding_thickeningGraph`)**:
   every thickened orbital graph $K_T(\mathcal{G}_{x_0}^L)$ admits a vertex-equivariant
   $\varepsilon$-thick topological embedding into $M$ with uniformly bounded edge diameter.

## Main declarations

- `TauCeti.Manifold.exists_isThickEmbedding_thickeningGraph`.
-/

@[expose] public section

open Bundle Filter Manifold MeasureTheory Metric Set
open SimpleGraph (TopRealization)
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal Topology

namespace TauCeti.Manifold

open PaperLib.Manifold (IsRiemannianGaloisCovering)

private abbrev UI := unitInterval

section EquivariantEmbedding

/-! ### 1. Chart Segments and General-Position Avoidance -/

section ChartAvoidance

variable {F H' : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H']

section ChartSpace

variable {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

private noncomputable def chartSeg (J : ModelWithCorners ℝ F H') (c a b : N) (s : ℝ) : N :=
  (extChartAt J c).symm ((1 - s) • extChartAt J c a + s • extChartAt J c b)

private noncomputable def chartBall (J : ModelWithCorners ℝ F H') (r : ℝ) (c : N) : Set N :=
  (extChartAt J c).source ∩ (extChartAt J c) ⁻¹' Metric.ball (extChartAt J c c) r

private lemma isOpen_chartBall (J : ModelWithCorners ℝ F H') (r : ℝ) (c : N) :
    IsOpen (chartBall J r c) :=
  (continuousOn_extChartAt (I := J) c).isOpen_inter_preimage
    (isOpen_extChartAt_source (I := J) c) isOpen_ball

private lemma mem_chartBall_self (J : ModelWithCorners ℝ F H') {r : ℝ} (hr : 0 < r) (c : N) :
    c ∈ chartBall J r c := ⟨mem_extChartAt_source c, Metric.mem_ball_self hr⟩

private lemma chartSeg_mem_ball {J : ModelWithCorners ℝ F H'} {c a b : N} {r : ℝ}
    (hball : Metric.ball (extChartAt J c c) r ⊆ (extChartAt J c).target)
    (ha : a ∈ chartBall J r c) (hb : b ∈ chartBall J r c) {s : ℝ} (hs : s ∈ Set.Icc 0 1) :
    chartSeg J c a b s ∈ chartBall J r c := by
  have hy := (convex_ball (extChartAt J c c) r) ha.2 hb.2 (sub_nonneg.mpr hs.2) hs.1
    (sub_add_cancel 1 s)
  refine ⟨(extChartAt J c).map_target (hball hy), ?_⟩
  simpa only [Set.mem_preimage, chartSeg, (extChartAt J c).right_inv (hball hy)] using hy

private lemma continuousOn_chartSeg {J : ModelWithCorners ℝ F H'} {c a b : N} {r : ℝ}
    (hball : Metric.ball (extChartAt J c c) r ⊆ (extChartAt J c).target)
    (ha : a ∈ chartBall J r c) (hb : b ∈ chartBall J r c) :
    ContinuousOn (chartSeg J c a b) (Set.Icc 0 1) :=
  (continuousOn_extChartAt_symm (I := J) c).comp
    (((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)).continuousOn fun _ hs ↦
    hball ((convex_ball (extChartAt J c c) r) ha.2 hb.2 (sub_nonneg.mpr hs.2) hs.1
      (sub_add_cancel 1 _))

private lemma chartSeg_zero {J : ModelWithCorners ℝ F H'} {c a b : N}
    (ha : a ∈ (extChartAt J c).source) : chartSeg J c a b 0 = a := by
  dsimp only [chartSeg]; rw [sub_zero, one_smul, zero_smul, add_zero, (extChartAt J c).left_inv ha]

private lemma chartSeg_one {J : ModelWithCorners ℝ F H'} {c a b : N}
    (hb : b ∈ (extChartAt J c).source) : chartSeg J c a b 1 = b := by
  dsimp only [chartSeg]; rw [sub_self, zero_smul, one_smul, zero_add, (extChartAt J c).left_inv hb]

private lemma chartSeg_symm (J : ModelWithCorners ℝ F H') (c a b : N) (s : ℝ) :
    chartSeg J c a b (1 - s) = chartSeg J c b a s := by
  dsimp only [chartSeg]; rw [sub_sub_cancel, add_comm]

private lemma chartSeg_injOn {J : ModelWithCorners ℝ F H'} {c a b : N} {r : ℝ}
    (hball : Metric.ball (extChartAt J c c) r ⊆ (extChartAt J c).target)
    (ha : a ∈ chartBall J r c) (hb : b ∈ chartBall J r c) (hab : a ≠ b) :
    Set.InjOn (chartSeg J c a b) (Set.Icc 0 1) := by
  intro s hs t ht heq
  have hc := fun {u} (hu : u ∈ Set.Icc (0 : ℝ) 1) ↦ (extChartAt J c).right_inv <| hball
    ((convex_ball (extChartAt J c c) r) ha.2 hb.2 (sub_nonneg.mpr hu.2) hu.1 (sub_add_cancel 1 u))
  have h1 := congrArg (extChartAt J c) heq; dsimp only [chartSeg] at h1; rw [hc hs, hc ht] at h1
  have h2 : (s - t) • (extChartAt J c b - extChartAt J c a) = 0 := by
    calc (s - t) • (extChartAt J c b - extChartAt J c a)
        = ((1 - s) • extChartAt J c a + s • extChartAt J c b) -
            ((1 - t) • extChartAt J c a + t • extChartAt J c b) := by module
      _ = 0 := sub_eq_zero.mpr h1
  by_contra hne
  exact hab ((extChartAt J c).injOn ha.1 hb.1
    (sub_eq_zero.mp ((smul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr hne))).symm)

private noncomputable def chartSegPath (J : ModelWithCorners ℝ F H') {c a b : N} {r : ℝ}
    (hball : Metric.ball (extChartAt J c c) r ⊆ (extChartAt J c).target)
    (ha : a ∈ chartBall J r c) (hb : b ∈ chartBall J r c) : Path a b where
  toFun t := chartSeg J c a b t.1
  continuous_toFun :=
    (continuousOn_chartSeg hball ha hb).comp_continuous continuous_subtype_val fun t ↦ t.2
  source' := chartSeg_zero ha.1; target' := chartSeg_one hb.1

private lemma chartTransition_diffAt {J : ModelWithCorners ℝ F H'} [J.Boundaryless]
    [IsManifold J ∞ N] {c c' : N} {r' : ℝ}
    (hball' : Metric.ball (extChartAt J c' c') r' ⊆ (extChartAt J c').target) {y : F}
    (hy1 : y ∈ Metric.ball (extChartAt J c' c') r')
    (hy2 : (extChartAt J c').symm y ∈ (extChartAt J c).source) :
    DifferentiableAt ℝ (extChartAt J c ∘ (extChartAt J c').symm) y := by
  have hsymm := mdifferentiableWithinAt_extChartAt_symm (I := J) (hball' hy1)
  rw [ModelWithCorners.Boundaryless.range_eq_univ, mdifferentiableWithinAt_univ] at hsymm
  exact mdifferentiableAt_iff_differentiableAt.mp
    ((mdifferentiableAt_extChartAt (I := J) (extChartAt_source J c ▸ hy2)).comp y hsymm)

private lemma coneMap_differentiableOn {J : ModelWithCorners ℝ F H'} [J.Boundaryless]
    [IsManifold J ∞ N] (c c' a' b' : N) (r' : ℝ)
    (hball' : Metric.ball (extChartAt J c' c') r' ⊆ (extChartAt J c').target) (x₀ : F) :
    let segF : ℝ × ℝ → F := fun p ↦ (1 - p.2) • extChartAt J c' a' + p.2 • extChartAt J c' b'
    DifferentiableOn ℝ (fun p ↦ x₀ + p.1⁻¹ • (extChartAt J c ((extChartAt J c').symm (segF p)) -
      x₀)) {p | 0 < p.1 ∧ segF p ∈ Metric.ball (extChartAt J c' c') r' ∧
      (extChartAt J c').symm (segF p) ∈ (extChartAt J c).source} := by
  intro segF p hp
  have h1 : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ segF q) p :=
    (((differentiableAt_const _).sub differentiableAt_snd).smul (differentiableAt_const _)).add
      (differentiableAt_snd.smul (differentiableAt_const _))
  exact ((differentiableAt_const x₀).add ((differentiableAt_fst.inv hp.1.ne').smul
    (((chartTransition_diffAt hball' hp.2.1 hp.2.2).comp p h1).sub
      (differentiableAt_const x₀)))).differentiableWithinAt

private lemma segMap_differentiableOn {J : ModelWithCorners ℝ F H'} [J.Boundaryless]
    [IsManifold J ∞ N] (c c' a' b' : N) (r' : ℝ)
    (hball' : Metric.ball (extChartAt J c' c') r' ⊆ (extChartAt J c').target) :
    let segF : ℝ → F := fun s ↦ (1 - s) • extChartAt J c' a' + s • extChartAt J c' b'
    DifferentiableOn ℝ (fun s ↦ extChartAt J c ((extChartAt J c').symm (segF s)))
      {s | segF s ∈ Metric.ball (extChartAt J c' c') r' ∧
        (extChartAt J c').symm (segF s) ∈ (extChartAt J c).source} := fun s hs ↦
  ((chartTransition_diffAt hball' hs.1 hs.2).comp s
    ((((differentiableAt_const _).sub differentiableAt_id).smul (differentiableAt_const _)).add
      (differentiableAt_id.smul (differentiableAt_const _)))).differentiableWithinAt

private lemma measure_biUnion_list_null {α F : Type*} [MeasurableSpace F] (ν : Measure F)
    (l : List α) (f : α → Set F) (hf : ∀ a ∈ l, ν (f a) = 0) : ν (⋃ a ∈ l, f a) = 0 :=
  (measure_biUnion_null_iff l.finite_toSet.countable).mpr hf

private lemma measure_biUnion_finset_null {α F : Type*} [MeasurableSpace F] (ν : Measure F)
    (s : Finset α) (f : α → Set F) (hf : ∀ a ∈ s, ν (f a) = 0) : ν (⋃ a ∈ s, f a) = 0 :=
  (measure_biUnion_null_iff s.countable_toSet).mpr hf

private lemma exists_mem_open_avoiding [FiniteDimensional ℝ F] (hdimF : 3 ≤ Module.finrank ℝ F)
    {J : ModelWithCorners ℝ F H'} [J.Boundaryless] [IsManifold J ∞ N] (rad : N → ℝ)
    (hrad : ∀ c, 0 < rad c ∧ Metric.ball (extChartAt J c c) (rad c) ⊆ (extChartAt J c).target)
    (c : N) (W : Set N) (hW_open : IsOpen W) (hW_ne : W.Nonempty)
    (hW_sub : W ⊆ chartBall J (rad c) c) (bases : List N)
    (hbases : ∀ p ∈ bases, p ∈ chartBall J (rad c) c) (P_pts : Finset N)
    (Segs : List (N × N × N))
    (hSegs : ∀ σ ∈ Segs, σ.2.1 ∈ chartBall J (rad σ.1) σ.1 ∧ σ.2.2 ∈ chartBall J (rad σ.1) σ.1)
    (pairs : List (N × N)) :
    ∃ q ∈ W, q ∉ P_pts ∧
      (∀ σ ∈ Segs, ∀ s ∈ Set.Icc (0 : ℝ) 1, q ≠ chartSeg J σ.1 σ.2.1 σ.2.2 s) ∧
      (∀ p₀ ∈ bases, q ≠ p₀ ∧
        (∀ p ∈ P_pts, ∀ t ∈ Set.Ioc (0 : ℝ) 1, chartSeg J c p₀ q t ≠ p) ∧
        (∀ σ ∈ Segs, ∀ t ∈ Set.Ioc (0 : ℝ) 1, ∀ s ∈ Set.Icc (0 : ℝ) 1,
          chartSeg J c p₀ q t ≠ chartSeg J σ.1 σ.2.1 σ.2.2 s)) ∧
      (∀ ab ∈ pairs, ∀ t ∈ Set.Ioc (0 : ℝ) 1, ∀ s ∈ Set.Ico (0 : ℝ) 1,
        ab.1 ∈ chartBall J (rad c) c → ab.2 ∈ chartBall J (rad c) c → ab.1 ≠ ab.2 →
          chartSeg J c ab.1 q t = chartSeg J c q ab.2 s → t = 1 ∧ s = 0) := by
  classical
  let _ : MeasurableSpace F := borel F; let _ : BorelSpace F := ⟨rfl⟩
  let ν : Measure F := (Module.finBasis ℝ F).addHaar
  have : ν.IsAddHaarMeasure := isAddHaarMeasure_basis_addHaar (Module.finBasis ℝ F)
  let e := extChartAt J c
  have hWF_eq : e '' W = e.target ∩ e.symm ⁻¹' W := by
    ext y; exact ⟨by rintro ⟨w, hw, rfl⟩; exact ⟨e.map_source (hW_sub hw).1,
        by change e.symm (e w) ∈ W; rwa [e.left_inv (hW_sub hw).1]⟩,
      fun ⟨hy, hwy⟩ ↦ ⟨e.symm y, hwy, e.right_inv hy⟩⟩
  have hWF_open : IsOpen (e '' W) := hWF_eq ▸ (continuousOn_extChartAt_symm (I := J) c
    ).isOpen_inter_preimage (isOpen_extChartAt_target (I := J) c) hW_open
  let ray : F → F → Set F := fun x y ↦ Set.range fun r : ℝ ↦ x + r • (y - x)
  have hray_null : ∀ x y : F, ν (ray x y) = 0 := fun x y ↦
    Differentiable.addHaar_range_eq_zero_of_finrank_lt_finrank ν
      ((differentiable_const x).add (differentiable_id.smul (differentiable_const _)))
      (by simp; omega)
  let segImg : N × N × N → Set F := fun σ ↦
    let segF : ℝ → F := fun s ↦ (1 - s) • extChartAt J σ.1 σ.2.1 + s • extChartAt J σ.1 σ.2.2
    (fun s : ℝ ↦ e ((extChartAt J σ.1).symm (segF s))) ''
      {s | segF s ∈ Metric.ball (extChartAt J σ.1 σ.1) (rad σ.1) ∧
        (extChartAt J σ.1).symm (segF s) ∈ e.source}
  let coneImg : N → N × N × N → Set F := fun p₀ σ ↦
    let segF : ℝ × ℝ → F := fun p ↦
      (1 - p.2) • extChartAt J σ.1 σ.2.1 + p.2 • extChartAt J σ.1 σ.2.2
    (fun p : ℝ × ℝ ↦ e p₀ + p.1⁻¹ • (e ((extChartAt J σ.1).symm (segF p)) - e p₀)) ''
      {p | 0 < p.1 ∧ segF p ∈ Metric.ball (extChartAt J σ.1 σ.1) (rad σ.1) ∧
        (extChartAt J σ.1).symm (segF p) ∈ e.source}
  let S₁ := ⋃ p ∈ P_pts, ⋃ (_ : p ∈ e.source), ray (e p) (e p)
  let S₂ := ⋃ σ ∈ Segs, segImg σ
  let S₃ := ⋃ p₀ ∈ bases, ray (e p₀) (e p₀)
  let S₄ := ⋃ p₀ ∈ bases, ⋃ p ∈ P_pts, ⋃ (_ : p ∈ e.source), ray (e p₀) (e p)
  let S₅ := ⋃ p₀ ∈ bases, ⋃ σ ∈ Segs, coneImg p₀ σ
  let S₆ := ⋃ ab ∈ pairs, ⋃ (_ : ab.1 ∈ e.source ∧ ab.2 ∈ e.source), ray (e ab.1) (e ab.2)
  have hS1 : ν S₁ = 0 := measure_biUnion_finset_null ν P_pts _ fun p _ ↦ by
    by_cases h : p ∈ e.source <;> simp [h, hray_null]
  have hS2 : ν S₂ = 0 := measure_biUnion_list_null ν Segs segImg fun σ _ ↦
    (segMap_differentiableOn c σ.1 σ.2.1 σ.2.2 (rad σ.1)
      (hrad σ.1).2).addHaar_image_eq_zero_of_finrank_lt_finrank ν (by simp; omega)
  have hS3 : ν S₃ = 0 := measure_biUnion_list_null ν bases _ fun p₀ _ ↦ hray_null _ _
  have hS4 : ν S₄ = 0 := measure_biUnion_list_null ν bases _ fun p₀ _ ↦
    measure_biUnion_finset_null ν P_pts _ fun p _ ↦ by
      by_cases h : p ∈ e.source <;> simp [h, hray_null]
  have hS5 : ν S₅ = 0 := measure_biUnion_list_null ν bases _ fun p₀ _ ↦
    measure_biUnion_list_null ν Segs (coneImg p₀) fun σ _ ↦
      (coneMap_differentiableOn c σ.1 σ.2.1 σ.2.2 (rad σ.1) (hrad σ.1).2
        (e p₀)).addHaar_image_eq_zero_of_finrank_lt_finrank ν (by norm_num; omega)
  have hS6 : ν S₆ = 0 := measure_biUnion_list_null ν pairs _ fun ab _ ↦ by
    by_cases h : ab.1 ∈ e.source ∧ ab.2 ∈ e.source <;> simp [h, hray_null]
  have hU_null : ν (S₁ ∪ S₂ ∪ S₃ ∪ S₄ ∪ S₅ ∪ S₆) = 0 := measure_union_null (measure_union_null
    (measure_union_null (measure_union_null (measure_union_null hS1 hS2) hS3) hS4) hS5) hS6
  have hex : ∃ x ∈ e '' W, x ∉ S₁ ∪ S₂ ∪ S₃ ∪ S₄ ∪ S₅ ∪ S₆ := by
    by_contra hsub; push Not at hsub
    exact (hWF_open.measure_pos ν (hW_ne.image e)).ne' (measure_mono_null hsub hU_null)
  obtain ⟨_, ⟨w, hw, rfl⟩, hx_not⟩ := hex
  rcases (by simpa only [mem_union, not_or] using hx_not) with
    ⟨⟨⟨⟨⟨hn1, hn2⟩, hn3⟩, hn4⟩, hn5⟩, hn6⟩
  have hw_ball : w ∈ chartBall J (rad c) c := hW_sub hw
  have hsolve : ∀ (x₀ y z : F) (t : ℝ), t ≠ 0 →
      (1 - t) • x₀ + t • y = z → y = x₀ + t⁻¹ • (z - x₀) := fun x₀ y z t ht h ↦ by
    have h1 : t • (y - x₀) = z - x₀ := by rw [smul_sub, ← h, sub_smul, one_smul]; abel
    rw [← h1, smul_smul, inv_mul_cancel₀ ht, one_smul]; abel
  have he_seg : ∀ {a b : N} {t : ℝ}, a ∈ chartBall J (rad c) c → b ∈ chartBall J (rad c) c →
      t ∈ Set.Icc (0 : ℝ) 1 → e (chartSeg J c a b t) = (1 - t) • e a + t • e b :=
    fun {_ _ t} ha hb ht ↦ e.right_inv ((hrad c).2 ((convex_ball (e c) (rad c)) ha.2 hb.2
      (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)))
  refine ⟨w, hw,
    fun hwP ↦ hn1 (mem_iUnion₂.mpr ⟨w, hwP, mem_iUnion.mpr ⟨hw_ball.1, 0, by simp⟩⟩),
    fun σ hσ s hs heq ↦ hn2 (mem_iUnion₂.mpr ⟨σ, hσ, s, ⟨(convex_ball _ _) (hSegs σ hσ).1.2
      (hSegs σ hσ).2.2 (sub_nonneg.mpr hs.2) hs.1 (sub_add_cancel 1 s),
      by change chartSeg J σ.1 σ.2.1 σ.2.2 s ∈ e.source; rw [← heq]; exact hw_ball.1⟩,
      congrArg e heq.symm⟩),
    fun p₀ hp₀ ↦ ⟨fun hweq ↦ hn3 (mem_iUnion₂.mpr ⟨p₀, hp₀, 0, by simp [hweq]⟩),
      fun p hpP t ht heq ↦ ?_, fun σ hσ t ht s hs heq ↦ ?_⟩,
    fun ab hab t ht s hs ha_b hb_b hab_ne heq ↦ ?_⟩
  · have hlin : (1 - t) • e p₀ + t • e w = e p := by
      rw [← he_seg (hbases p₀ hp₀) hw_ball ⟨ht.1.le, ht.2⟩, heq]
    exact hn4 (mem_iUnion₂.mpr ⟨p₀, hp₀, mem_iUnion₂.mpr ⟨p, hpP, mem_iUnion.mpr
      ⟨heq ▸ (chartSeg_mem_ball (hrad c).2 (hbases p₀ hp₀) hw_ball ⟨ht.1.le, ht.2⟩).1,
        t⁻¹, (hsolve _ _ _ _ ht.1.ne' hlin).symm⟩⟩⟩)
  · have hσ' := hSegs σ hσ
    have hsrcσ : chartSeg J σ.1 σ.2.1 σ.2.2 s ∈ e.source :=
      heq ▸ (chartSeg_mem_ball (hrad c).2 (hbases p₀ hp₀) hw_ball ⟨ht.1.le, ht.2⟩).1
    have hlin : (1 - t) • e p₀ + t • e w = e (chartSeg J σ.1 σ.2.1 σ.2.2 s) := by
      rw [← he_seg (hbases p₀ hp₀) hw_ball ⟨ht.1.le, ht.2⟩, heq]
    exact hn5 (mem_iUnion₂.mpr ⟨p₀, hp₀, mem_iUnion₂.mpr ⟨σ, hσ, (t, s), ⟨ht.1,
      (convex_ball _ _) hσ'.1.2 hσ'.2.2 (sub_nonneg.mpr hs.2) hs.1 (sub_add_cancel 1 s),
      hsrcσ⟩, (hsolve _ _ _ _ ht.1.ne' hlin).symm⟩⟩)
  · have hlin : (1 - t) • e ab.1 + t • e w = (1 - s) • e w + s • e ab.2 := by
      rw [← he_seg ha_b hw_ball ⟨ht.1.le, ht.2⟩, ← he_seg hw_ball hb_b ⟨hs.1, hs.2.le⟩, heq]
    have hbal : (t + s - 1) • e w = (t - 1) • e ab.1 + s • e ab.2 := sub_eq_zero.mp <| by
      calc (t + s - 1) • e w - ((t - 1) • e ab.1 + s • e ab.2)
          = (1 - t) • e ab.1 + t • e w - ((1 - s) • e w + s • e ab.2) := by module
        _ = 0 := sub_eq_zero.mpr hlin
    by_cases hts : t + s - 1 = 0
    · rw [hts, zero_smul] at hbal
      have hdiff : (1 - t) • (e ab.2 - e ab.1) = 0 := by
        rw [show s = 1 - t by linarith] at hbal
        calc (1 - t) • (e ab.2 - e ab.1) = (t - 1) • e ab.1 + (1 - t) • e ab.2 := by module
          _ = 0 := hbal.symm
      rcases eq_or_ne (1 - t) 0 with h0 | hne0
      · exact ⟨by linarith, by linarith⟩
      · exact absurd (e.injOn ha_b.1 hb_b.1
          (sub_eq_zero.mp ((smul_eq_zero.mp hdiff).resolve_left hne0)).symm) hab_ne
    · exfalso
      have hxray : e w = e ab.1 + (s / (t + s - 1)) • (e ab.2 - e ab.1) := by
        have hc1 : (t + s - 1)⁻¹ * (t - 1) = 1 - s / (t + s - 1) := by field_simp [hts]; ring
        rw [← (by rw [smul_smul, inv_mul_cancel₀ hts, one_smul] :
          (t + s - 1)⁻¹ • ((t + s - 1) • e w) = e w),
          hbal, smul_add, smul_smul, smul_smul, hc1, ← div_eq_inv_mul]; module
      exact hn6 (mem_iUnion₂.mpr ⟨ab, hab, mem_iUnion.mpr
        ⟨⟨ha_b.1, hb_b.1⟩, s / (t + s - 1), hxray.symm⟩⟩)

private lemma exists_distinct_in_chartBall [FiniteDimensional ℝ F]
    (hdimF : 3 ≤ Module.finrank ℝ F) {J : ModelWithCorners ℝ F H'} [J.Boundaryless]
    [IsManifold J ∞ N] (rad : N → ℝ)
    (hrad : ∀ c, 0 < rad c ∧ Metric.ball (extChartAt J c c) (rad c) ⊆ (extChartAt J c).target)
    (p₀ : N) : ∀ k : ℕ, ∃ w : Fin k → N,
      (∀ i, w i ∈ chartBall J (rad p₀) p₀) ∧ Function.Injective w
  | 0 => ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  | k + 1 => by
      classical
      obtain ⟨w, hw_mem, hw_inj⟩ := exists_distinct_in_chartBall hdimF rad hrad p₀ k
      obtain ⟨q, hqW, hqP, _⟩ := exists_mem_open_avoiding hdimF rad hrad p₀
        (chartBall J (rad p₀) p₀) (isOpen_chartBall J (rad p₀) p₀)
        ⟨p₀, mem_chartBall_self J (hrad p₀).1 p₀⟩ le_rfl [] (by simp) (Finset.univ.image w)
        [] (by simp) []
      refine ⟨Fin.snoc w q, fun i ↦ ?_, fun a b heq ↦ ?_⟩
      · rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl <;> simp [hqW, hw_mem]
      · rcases Fin.eq_castSucc_or_eq_last a with ⟨a', rfl⟩ | rfl <;>
          rcases Fin.eq_castSucc_or_eq_last b with ⟨b', rfl⟩ | rfl <;>
          simp only [Fin.snoc_castSucc, Fin.snoc_last] at heq
        · exact congrArg _ (hw_inj heq)
        · exact absurd (heq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _)) hqP
        · exact absurd (heq.symm ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _)) hqP
        · rfl

end ChartSpace

/-! ### 2. Homotopic Piecewise-Linear Paths in General Position -/

private noncomputable def segI (a b : UI) : Path a b where
  toFun t := ⟨(1 - t.1) * a.1 + t.1 * b.1,
    (convex_Icc (0 : ℝ) 1) a.2 b.2 (sub_nonneg.mpr t.2.2) t.2.1 (sub_add_cancel 1 t.1)⟩
  continuous_toFun := Continuous.subtype_mk (((continuous_const.sub continuous_subtype_val).mul
    continuous_const).add (continuous_subtype_val.mul continuous_const)) _
  source' := by ext; simp
  target' := by ext; simp

private lemma segI_mem_Icc {a b : UI} (hab : a ≤ b) (t : UI) : segI a b t ∈ Set.Icc a b :=
  ⟨by change (a : ℝ) ≤ (1 - t.1) * a.1 + t.1 * b.1
      nlinarith [t.2.1, t.2.2, Subtype.coe_le_coe.mpr hab],
   by change (1 - t.1) * a.1 + t.1 * b.1 ≤ (b : ℝ)
      nlinarith [t.2.1, t.2.2, Subtype.coe_le_coe.mpr hab]⟩

private lemma convex_unitInterval_homotopic {a b : UI} (α β : Path a b) : α.Homotopic β :=
  ⟨⟨⟨⟨fun p ↦ ⟨(1 - p.1.1) * (α p.2).1 + p.1.1 * (β p.2).1,
    (convex_Icc (0 : ℝ) 1) (α p.2).2 (β p.2).2 (sub_nonneg.mpr p.1.2.2) p.1.2.1
      (sub_add_cancel 1 p.1.1)⟩, Continuous.subtype_mk
    (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
      (continuous_subtype_val.comp (α.continuous.comp continuous_snd))).add
      ((continuous_subtype_val.comp continuous_fst).mul
        (continuous_subtype_val.comp (β.continuous.comp continuous_snd)))) _⟩,
    fun _ ↦ by ext; simp, fun _ ↦ by ext; simp⟩,
    fun _ _ ht ↦ by rcases ht with rfl | rfl <;> ext <;> simp <;> ring⟩⟩

private lemma chartBall_homotopic {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
    {J : ModelWithCorners ℝ F H'} {c x y : N} {r : ℝ}
    (hball : Metric.ball (extChartAt J c c) r ⊆ (extChartAt J c).target)
    {p₁ p₂ : Path x y} (hp₁ : ∀ t : UI, p₁ t ∈ chartBall J r c)
    (hp₂ : ∀ t : UI, p₂ t ∈ chartBall J r c) : p₁.Homotopic p₂ := by
  let e := extChartAt J c
  let G : UI × UI → F := fun q ↦ (1 - q.1.1) • e (p₁ q.2) + q.1.1 • e (p₂ q.2)
  have hG : Continuous G :=
    ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
      ((continuousOn_extChartAt (I := J) c).comp_continuous (p₁.continuous.comp continuous_snd)
        fun q ↦ (hp₁ q.2).1)).add ((continuous_subtype_val.comp continuous_fst).smul
      ((continuousOn_extChartAt (I := J) c).comp_continuous (p₂.continuous.comp continuous_snd)
        fun q ↦ (hp₂ q.2).1))
  refine ⟨⟨⟨⟨fun q ↦ e.symm (G q), (continuousOn_extChartAt_symm (I := J) c).comp_continuous hG
    fun q ↦ hball ((convex_ball (e c) r) (hp₁ q.2).2 (hp₂ q.2).2 (sub_nonneg.mpr q.1.2.2)
      q.1.2.1 (sub_add_cancel 1 q.1.1))⟩,
    fun t ↦ by simp [G, e.left_inv (hp₁ t).1], fun t ↦ by simp [G, e.left_inv (hp₂ t).1]⟩,
    fun _ _ ht ↦ ?_⟩⟩
  rcases ht with rfl | rfl <;> dsimp [G]
  · rw [p₁.source, p₂.source, ← add_smul, sub_add_cancel, one_smul,
      e.left_inv (p₁.source ▸ (hp₁ 0).1)]
  · rw [p₁.target, p₂.target, ← add_smul, sub_add_cancel, one_smul,
      e.left_inv (p₁.target ▸ (hp₁ 1).1)]

private noncomputable def prefixPath {X : Type*} [TopologicalSpace X] {n : ℕ}
    (q : Fin (n + 1) → X) (seg : ∀ i : Fin n, Path (q i.castSucc) (q i.succ)) :
    ∀ k : ℕ, 0 < k → ∀ hk : k ≤ n, Path (q 0) (q ⟨k, Nat.lt_succ_of_le hk⟩)
  | 0, hk, _ => absurd hk (Nat.lt_irrefl 0)
  | 1, _, hk => (seg ⟨0, hk⟩).cast (congrArg q (Fin.ext rfl)) (congrArg q (Fin.ext rfl))
  | k + 2, _, hk => ((prefixPath q seg (k + 1) (Nat.succ_pos k) (Nat.le_of_succ_le hk)).trans
      (seg ⟨k + 1, hk⟩)).cast rfl (congrArg q (Fin.ext rfl))

private lemma prefixPath_map {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {n : ℕ}
    (q : Fin (n + 1) → X) (seg : ∀ i : Fin n, Path (q i.castSucc) (q i.succ))
    {f : X → Y} (hf : Continuous f) : ∀ (k : ℕ) (hk0 : 0 < k) (hkn : k ≤ n),
      (prefixPath q seg k hk0 hkn).map hf =
        prefixPath (fun i ↦ f (q i)) (fun i ↦ (seg i).map hf) k hk0 hkn
  | 0, hk0, _ => absurd hk0 (Nat.lt_irrefl 0)
  | 1, _, _ => by ext; rfl
  | k + 2, _, hkn => by
      have ih := prefixPath_map q seg hf (k + 1) (Nat.succ_pos k) (Nat.le_of_succ_le hkn)
      ext t; rw [Path.map_coe, Function.comp_apply, prefixPath, Path.cast_coe, Path.trans_apply,
        prefixPath, Path.cast_coe, Path.trans_apply]
      split_ifs
      · exact congrFun (congrArg DFunLike.coe ih) _
      · rfl

private lemma prefixPath_homotopic_trans {X : Type*} [TopologicalSpace X] {n : ℕ}
    (q : Fin (n + 1) → X) (seg : ∀ i : Fin n, Path (q i.castSucc) (q i.succ))
    (γ_pts : Fin (n + 1) → X) (seg_γ : ∀ i : Fin n, Path (γ_pts i.castSucc) (γ_pts i.succ))
    (η : ∀ i : Fin (n + 1), Path (γ_pts i) (q i)) (hη0_pt : γ_pts 0 = q 0)
    (hη0 : η 0 = (Path.refl (q 0)).cast hη0_pt rfl)
    (hstep : ∀ i : Fin n,
      (seg i).Homotopic ((η i.castSucc).symm.trans ((seg_γ i).trans (η i.succ)))) :
    ∀ (k : ℕ) (hk0 : 0 < k) (hkn : k ≤ n),
      (prefixPath q seg k hk0 hkn).Homotopic
        (((prefixPath γ_pts seg_γ k hk0 hkn).trans (η ⟨k, Nat.lt_succ_of_le hkn⟩)).cast
          hη0_pt.symm rfl)
  | 0, hk0, _ => absurd hk0 (Nat.lt_irrefl 0)
  | 1, _, hkn => by
      have hr : (η 0).symm.Homotopic ((Path.refl (γ_pts 0)).cast hη0_pt.symm rfl) := by
        rw [hη0]; exact ⟨⟨⟨⟨fun _ ↦ q 0, continuous_const⟩, fun _ ↦ rfl, fun _ ↦ hη0_pt.symm⟩,
          fun _ _ ht ↦ by rcases ht with rfl | rfl <;> rfl⟩⟩
      let R := (seg_γ ⟨0, hkn⟩).trans (η ⟨1, Nat.lt_succ_of_le hkn⟩)
      have h1 : (prefixPath q seg 1 Nat.zero_lt_one hkn).Homotopic ((η 0).symm.trans R) := by
        rw [show prefixPath q seg 1 Nat.zero_lt_one hkn = (seg ⟨0, hkn⟩).cast rfl rfl from
          by ext; rfl]
        exact ⟨(hstep ⟨0, hkn⟩).some⟩
      have h3 : (((Path.refl (γ_pts 0)).cast hη0_pt.symm rfl).trans R).Homotopic
          (((prefixPath γ_pts seg_γ 1 Nat.zero_lt_one hkn).trans
            (η ⟨1, Nat.lt_succ_of_le hkn⟩)).cast hη0_pt.symm rfl) := by
        rw [show ((Path.refl (γ_pts 0)).cast hη0_pt.symm rfl).trans R =
            ((Path.refl (γ_pts 0)).trans R).cast hη0_pt.symm rfl from by ext; rfl,
          show ((prefixPath γ_pts seg_γ 1 Nat.zero_lt_one hkn).trans
            (η ⟨1, Nat.lt_succ_of_le hkn⟩)).cast hη0_pt.symm rfl = R.cast hη0_pt.symm rfl from by
              ext t
              change (((seg_γ ⟨0, hkn⟩).cast (congrArg γ_pts (Fin.ext rfl))
                (congrArg γ_pts (Fin.ext rfl))).trans (η ⟨1, Nat.lt_succ_of_le hkn⟩)) t =
                ((seg_γ ⟨0, hkn⟩).trans (η ⟨1, Nat.lt_succ_of_le hkn⟩)) t
              rw [Path.trans_apply, Path.trans_apply]; split_ifs <;> rfl]
        exact ⟨(Path.Homotopic.refl_trans R).some⟩
      exact (h1.trans (hr.hcomp (Path.Homotopic.refl R))).trans h3
  | k + 2, _, hkn => by
      have ih := prefixPath_homotopic_trans q seg γ_pts seg_γ η hη0_pt hη0 hstep
        (k + 1) (Nat.succ_pos k) (Nat.le_of_succ_le hkn)
      let A := prefixPath γ_pts seg_γ (k + 1) (Nat.succ_pos k) (Nat.le_of_succ_le hkn)
      let B := η ⟨k + 1, by omega⟩; let C := seg_γ ⟨k + 1, hkn⟩
      let D := η ⟨k + 2, Nat.lt_succ_of_le hkn⟩
      have ha23 : (B.trans (B.symm.trans (C.trans D))).Homotopic (C.trans D) :=
        (Path.Homotopic.trans_assoc B B.symm (C.trans D)).symm.trans
          (((Path.Homotopic.trans_symm B).hcomp (Path.Homotopic.refl (C.trans D))).trans
            (Path.Homotopic.refl_trans (C.trans D)))
      have hmid : ((A.trans B).trans (B.symm.trans (C.trans D))).Homotopic
          ((A.trans C).trans D) :=
        ((Path.Homotopic.trans_assoc A B _).trans ((Path.Homotopic.refl A).hcomp ha23)).trans
          (Path.Homotopic.trans_assoc A C D).symm
      have hcast_mid : (((A.trans B).cast hη0_pt.symm rfl).trans
          (B.symm.trans (C.trans D))).Homotopic (((A.trans C).trans D).cast hη0_pt.symm rfl) := by
        rw [show ((A.trans B).cast hη0_pt.symm rfl).trans (B.symm.trans (C.trans D)) =
          ((A.trans B).trans (B.symm.trans (C.trans D))).cast hη0_pt.symm rfl from by ext; rfl]
        exact ⟨hmid.some⟩
      have hgoal := (ih.hcomp (by simpa [B, C, D] using hstep ⟨k + 1, hkn⟩)).trans hcast_mid
      rw [show prefixPath q seg (k + 2) (Nat.succ_pos _) hkn =
          ((prefixPath q seg (k + 1) (Nat.succ_pos k) (Nat.le_of_succ_le hkn)).trans
            (seg ⟨k + 1, hkn⟩)).cast rfl rfl from by ext; rfl,
        show (((prefixPath γ_pts seg_γ (k + 2) (Nat.succ_pos _) hkn).trans D).cast
          hη0_pt.symm rfl) = (((A.trans C).trans D).cast hη0_pt.symm rfl) from by
            ext t; simp only [Path.cast_coe, Path.trans_apply, prefixPath, A, C]]
      exact ⟨hgoal.some⟩

private lemma prefixPath_succ_split {X : Type*} [TopologicalSpace X] {n : ℕ}
    (q : Fin (n + 1) → X) (seg : ∀ i : Fin n, Path (q i.castSucc) (q i.succ))
    (k : ℕ) (hkn : k + 2 ≤ n) {t : UI} (ht : (t : ℝ) ∈ Set.Ioo 0 1) :
    ((t : ℝ) < 1 / 2 ∧ ∃ s : UI, (s : ℝ) = 2 * t.1 ∧ (s : ℝ) ∈ Set.Ioo 0 1 ∧
      prefixPath q seg (k + 2) (Nat.succ_pos _) hkn t =
        prefixPath q seg (k + 1) (Nat.succ_pos k) (Nat.le_of_succ_le hkn) s) ∨
    ((t : ℝ) = 1 / 2 ∧ prefixPath q seg (k + 2) (Nat.succ_pos _) hkn t = q ⟨k + 1, by omega⟩) ∨
    (1 / 2 < (t : ℝ) ∧ ∃ s : UI, (s : ℝ) = 2 * t.1 - 1 ∧ (s : ℝ) ∈ Set.Ioo 0 1 ∧
      prefixPath q seg (k + 2) (Nat.succ_pos _) hkn t = seg ⟨k + 1, hkn⟩ s) := by
  rcases lt_trichotomy (t : ℝ) (1 / 2) with h1 | h2 | hgt
  · exact Or.inl ⟨h1, ⟨2 * t.1, by linarith [ht.1], by linarith⟩, rfl,
      ⟨by linarith [ht.1], by linarith⟩, by
        dsimp only [prefixPath, Path.cast_coe]; rw [Path.trans_apply]
        split_ifs <;> [rfl; linarith]⟩
  · refine Or.inr (Or.inl ⟨h2, ?_⟩)
    dsimp only [prefixPath, Path.cast_coe]; rw [Path.trans_apply]; split_ifs
    · rw [show (⟨2 * (t : ℝ), by linarith, by linarith⟩ : UI) = 1 from
        Subtype.ext (by change 2 * (t : ℝ) = 1; linarith), Path.target]
    · linarith
  · exact Or.inr (Or.inr ⟨hgt, ⟨2 * t.1 - 1, by linarith, by linarith [ht.2]⟩, rfl,
      ⟨by linarith, by linarith [ht.2]⟩, by
        dsimp only [prefixPath, Path.cast_coe]; rw [Path.trans_apply]
        split_ifs <;> [linarith; rfl]⟩)

private lemma prefixPath_mem_Ioo {X : Type*} [TopologicalSpace X] {n : ℕ}
    (q : Fin (n + 1) → X) (seg : ∀ i : Fin n, Path (q i.castSucc) (q i.succ)) :
    ∀ (k : ℕ) (hk0 : 0 < k) (hkn : k ≤ n) {t : UI}, (t : ℝ) ∈ Set.Ioo 0 1 →
      (∃ j : Fin (n + 1), 0 < j.1 ∧ j.1 < k ∧ prefixPath q seg k hk0 hkn t = q j) ∨
      (∃ (i : Fin n) (s : UI), i.1 < k ∧ (s : ℝ) ∈ Set.Ioo 0 1 ∧
        prefixPath q seg k hk0 hkn t = seg i s)
  | 0, hk0, _, _, _ => absurd hk0 (Nat.lt_irrefl 0)
  | 1, _, hkn, t, ht => Or.inr ⟨⟨0, hkn⟩, t, Nat.zero_lt_one, ht, rfl⟩
  | k + 2, _, hkn, t, ht => by
      rcases prefixPath_succ_split q seg k hkn ht with
        ⟨_, s, _, hs, heq⟩ | ⟨_, heq⟩ | ⟨_, s, _, hs, heq⟩
      · rcases prefixPath_mem_Ioo q seg (k + 1) (Nat.succ_pos k) (Nat.le_of_succ_le hkn) hs with
          ⟨j, hj0, hjk, hqj⟩ | ⟨i, s', hik, hs', hsi⟩
        · exact Or.inl ⟨j, hj0, hjk.trans (Nat.lt_succ_self _), heq.trans hqj⟩
        · exact Or.inr ⟨i, s', hik.trans (Nat.lt_succ_self _), hs', heq.trans hsi⟩
      · exact Or.inl ⟨⟨k + 1, by omega⟩, Nat.succ_pos k, Nat.lt_succ_self _, heq⟩
      · exact Or.inr ⟨⟨k + 1, hkn⟩, s, Nat.lt_succ_self _, hs, heq⟩

private lemma prefixPath_injOn_Ioo {X : Type*} [TopologicalSpace X] {n : ℕ}
    (q : Fin (n + 1) → X) (seg : ∀ i : Fin n, Path (q i.castSucc) (q i.succ))
    (hseg_inj : ∀ i : Fin n, Set.InjOn (seg i) {t : UI | (t : ℝ) ∈ Set.Ioo 0 1})
    (hseg_avoid_pts : ∀ (i : Fin n) (j : Fin (n + 1)), 0 < j.1 → j.1 < n →
      ∀ t : UI, (t : ℝ) ∈ Set.Ioo 0 1 → seg i t ≠ q j)
    (hseg_disj : ∀ i₁ i₂ : Fin n, i₁ ≠ i₂ → ∀ t₁ t₂ : UI,
      (t₁ : ℝ) ∈ Set.Ioo 0 1 → (t₂ : ℝ) ∈ Set.Ioo 0 1 → seg i₁ t₁ ≠ seg i₂ t₂)
    (hq_inj : ∀ j₁ j₂ : Fin (n + 1), 0 < j₁.1 → j₁.1 < n → 0 < j₂.1 → j₂.1 < n →
      q j₁ = q j₂ → j₁ = j₂) :
    ∀ (k : ℕ) (hk0 : 0 < k) (hkn : k ≤ n),
      Set.InjOn (prefixPath q seg k hk0 hkn) {t : UI | (t : ℝ) ∈ Set.Ioo 0 1}
  | 0, hk0, _ => absurd hk0 (Nat.lt_irrefl 0)
  | 1, _, hkn => fun _ ht₁ _ ht₂ heq ↦ hseg_inj ⟨0, hkn⟩ ht₁ ht₂ heq
  | k + 2, _, hkn => by
      have ih := prefixPath_injOn_Ioo q seg hseg_inj hseg_avoid_pts hseg_disj hq_inj
        (k + 1) (Nat.succ_pos k) (Nat.le_of_succ_le hkn)
      have hk1n : k + 1 < n := by omega
      have hP₁_ne_mid : ∀ t : UI, (t : ℝ) ∈ Set.Ioo 0 1 → prefixPath q seg (k + 1)
          (Nat.succ_pos k) (Nat.le_of_succ_le hkn) t ≠ q ⟨k + 1, by omega⟩ := fun t ht heq ↦ by
        rcases prefixPath_mem_Ioo q seg (k + 1) (Nat.succ_pos k) (Nat.le_of_succ_le hkn) ht with
          ⟨j, hj0, hjk, hqj⟩ | ⟨i, s, _, hs, hsi⟩
        · have := congrArg Fin.val (hq_inj j ⟨k + 1, by omega⟩ hj0 (lt_trans hjk hk1n)
            (Nat.succ_pos k) hk1n (hqj.symm.trans heq)); change j.1 = k + 1 at this; omega
        · exact hseg_avoid_pts i ⟨k + 1, by omega⟩ (Nat.succ_pos k) hk1n s hs (hsi.symm.trans heq)
      have hP₁_disj_P₂ : ∀ t₁ t₂ : UI, (t₁ : ℝ) ∈ Set.Ioo 0 1 → (t₂ : ℝ) ∈ Set.Ioo 0 1 →
          prefixPath q seg (k + 1) (Nat.succ_pos k) (Nat.le_of_succ_le hkn) t₁ ≠
            seg ⟨k + 1, hkn⟩ t₂ := fun t₁ t₂ ht₁ ht₂ heq ↦ by
        rcases prefixPath_mem_Ioo q seg (k + 1) (Nat.succ_pos k) (Nat.le_of_succ_le hkn) ht₁ with
          ⟨j, hj0, hjk, hqj⟩ | ⟨i, s, _, hs, hsi⟩
        · exact hseg_avoid_pts ⟨k + 1, hkn⟩ j hj0 (lt_trans hjk hk1n) t₂ ht₂ (heq.symm.trans hqj)
        · exact hseg_disj i ⟨k + 1, hkn⟩ (fun he ↦ by
            have := congrArg Fin.val he; change i.1 = k + 1 at this; omega) s t₂ hs ht₂
            (hsi.symm.trans heq)
      intro t₁ ht₁ t₂ ht₂ heq
      rcases prefixPath_succ_split q seg k hkn ht₁ with
        ⟨_, s₁, _, hs₁, hv₁⟩ | ⟨_, hv₁⟩ | ⟨_, s₁, _, hs₁, hv₁⟩ <;>
      rcases prefixPath_succ_split q seg k hkn ht₂ with
        ⟨_, s₂, _, hs₂, hv₂⟩ | ⟨_, hv₂⟩ | ⟨_, s₂, _, hs₂, hv₂⟩ <;>
        first
        | exact absurd (hv₁.symm.trans (heq.trans hv₂)) (hP₁_ne_mid s₁ hs₁)
        | exact absurd (hv₁.symm.trans (heq.trans hv₂)) (hP₁_disj_P₂ s₁ s₂ hs₁ hs₂)
        | exact absurd (hv₂.symm.trans (heq.symm.trans hv₁)) (hP₁_ne_mid s₂ hs₂)
        | exact absurd (hv₂.symm.trans (heq.symm.trans hv₁)) (hP₁_disj_P₂ s₂ s₁ hs₂ hs₁)
        | exact absurd (hv₂.symm.trans (heq.symm.trans hv₁))
            (hseg_avoid_pts ⟨k + 1, hkn⟩ ⟨k + 1, by omega⟩ (Nat.succ_pos k) hk1n s₂ hs₂)
        | exact absurd (hv₁.symm.trans (heq.trans hv₂))
            (hseg_avoid_pts ⟨k + 1, hkn⟩ ⟨k + 1, by omega⟩ (Nat.succ_pos k) hk1n s₁ hs₁)
        | (ext; linarith [congrArg Subtype.val (ih hs₁ hs₂ (hv₁.symm.trans (heq.trans hv₂)))])
        | (ext; linarith)
        | (ext; linarith [congrArg Subtype.val
            (hseg_inj ⟨k + 1, hkn⟩ hs₁ hs₂ (hv₁.symm.trans (heq.trans hv₂)))])

private lemma path_homotopic_cast {X : Type*} [TopologicalSpace X] {a b a' b' : X}
    {p₁ p₂ : Path a b} (h : p₁.Homotopic p₂) (ha : a' = a) (hb : b' = b) :
    (p₁.cast ha hb).Homotopic (p₂.cast ha hb) := ⟨h.some⟩

section MetricAvoidance

variable {N : Type*} [MetricSpace N] [ChartedSpace H' N]

private lemma exists_avoiding_homotopic_path [FiniteDimensional ℝ F]
    (hdimF : 3 ≤ Module.finrank ℝ F) {J : ModelWithCorners ℝ F H'} [J.Boundaryless]
    [IsManifold J ∞ N] (rad : N → ℝ)
    (hrad : ∀ c, 0 < rad c ∧ Metric.ball (extChartAt J c c) (rad c) ⊆ (extChartAt J c).target)
    (P_pts : Finset N) (Segs : List (N × N × N))
    (hSegs : ∀ σ ∈ Segs, σ.2.1 ∈ chartBall J (rad σ.1) σ.1 ∧ σ.2.2 ∈ chartBall J (rad σ.1) σ.1)
    {x y : N} (_hx : x ∈ P_pts) (hy : y ∈ P_pts) (γ : Path x y) :
    ∃ (β : Path x y) (P_new : Finset N) (Segs_new : List (N × N × N)),
      P_pts ⊆ P_new ∧ Segs ⊆ Segs_new ∧
      (∀ σ ∈ Segs_new, σ.2.1 ∈ chartBall J (rad σ.1) σ.1 ∧
        σ.2.2 ∈ chartBall J (rad σ.1) σ.1) ∧
      β.Homotopic γ ∧
      (∀ t : UI, (t : ℝ) ∈ Set.Ioo 0 1 → β t ∉ P_pts) ∧
      (∀ t : UI, (t : ℝ) ∈ Set.Ioo 0 1 → ∀ σ ∈ Segs, ∀ s ∈ Set.Icc (0 : ℝ) 1,
        β t ≠ chartSeg J σ.1 σ.2.1 σ.2.2 s) ∧
      (∀ t : UI, (t : ℝ) ∈ Set.Ioo 0 1 → β t ∈ (P_new : Set N) ∨
        ∃ σ ∈ Segs_new, ∃ s ∈ Set.Icc (0 : ℝ) 1, β t = chartSeg J σ.1 σ.2.1 σ.2.2 s) ∧
      Set.InjOn β {t : UI | (t : ℝ) ∈ Set.Ioo 0 1} := by
  classical
  let _ : LocallyPathConnectedSpace N := J.locallyPathConnectedSpace_of_chartedSpace N
  let cb : N → Set N := fun z ↦ chartBall J (rad z) z
  let sg := chartSeg (N := N) J
  let Ioo01 := Set.Ioo (0 : ℝ) 1; let Icc01 := Set.Icc (0 : ℝ) 1; let Ioc01 := Set.Ioc (0 : ℝ) 1
  obtain ⟨δ, hδpos, hδ⟩ := lebesgue_number_lemma_of_metric
    (isCompact_univ : IsCompact (univ : Set UI))
    (fun c : N ↦ (isOpen_chartBall J (rad c) c).preimage γ.continuous)
    fun t _ ↦ mem_iUnion.mpr ⟨γ t, mem_preimage.mpr (mem_chartBall_self J (hrad _).1 _)⟩
  obtain ⟨m₀, hm₀⟩ := exists_nat_one_div_lt hδpos
  let m := max (m₀ + 1) 2; let n := 2 * m
  have hm_ge : m₀ + 1 ≤ m := le_max_left _ _; have hm2 : 2 ≤ m := le_max_right _ _
  have hn4 : 4 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := by positivity
  let t_grid : Fin (n + 1) → UI := fun i ↦ ⟨(i.1 : ℝ) / n, div_nonneg (Nat.cast_nonneg _) hn_pos.le,
    (div_le_one hn_pos).mpr (by exact_mod_cast Nat.le_of_lt_succ i.2)⟩
  let mid : Fin m → UI := fun j ↦ ⟨(2 * (j.1 : ℝ) + 1) / n, by positivity,
    (div_le_one hn_pos).mpr (by exact_mod_cast (by omega : 2 * j.1 + 1 ≤ n))⟩
  choose c_pair hc_pair using fun j : Fin m ↦ hδ (mid j) (mem_univ _)
  let c : Fin n → N := fun i ↦ c_pair ⟨i.1 / 2, by omega⟩
  have hγ_sub : ∀ (i : Fin n) (t : UI), t ∈ Set.Icc (t_grid i.castSucc) (t_grid i.succ) →
      γ t ∈ cb (c i) := fun i t ht ↦ by
    apply hc_pair ⟨i.1 / 2, by omega⟩; rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt]
    have hlo : (2 * ((i.1 / 2 : ℕ) : ℝ)) / n ≤ t.1 := le_trans (div_le_div_of_nonneg_right
      (by exact_mod_cast (by omega : 2 * (i.1 / 2) ≤ i.1)) hn_pos.le) ht.1
    have hhi : (t : ℝ) ≤ (2 * ((i.1 / 2 : ℕ) : ℝ) + 2) / n := le_trans ht.2
      (div_le_div_of_nonneg_right (by exact_mod_cast (by omega : i.1 + 1 ≤ 2 * (i.1 / 2) + 2))
        hn_pos.le)
    have h1n : (1 : ℝ) / n < δ := lt_of_le_of_lt
      (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (by omega : m₀ + 1 ≤ n))) hm₀
    change _ < t.1 - (2 * ((i.1 / 2 : ℕ) : ℝ) + 1) / n ∧ _ < _
    constructor <;> linarith [show (2 * ((i.1 / 2 : ℕ) : ℝ) + 1) / n - 1 / n =
        (2 * ((i.1 / 2 : ℕ) : ℝ)) / n by ring, show (2 * ((i.1 / 2 : ℕ) : ℝ) + 1) / n + 1 / n =
        (2 * ((i.1 / 2 : ℕ) : ℝ) + 2) / n by ring]
  have hγ_pt : ∀ (j : Fin (n + 1)) (h0 : 0 < j.1) (hn : j.1 < n),
      γ (t_grid j) ∈ cb (c ⟨j.1 - 1, by omega⟩) ∩ cb (c ⟨j.1, by omega⟩) := fun j h0 hn ↦
    ⟨hγ_sub ⟨j.1 - 1, by omega⟩ (t_grid j) ⟨div_le_div_of_nonneg_right
      (by exact_mod_cast Nat.sub_le j.1 1) hn_pos.le, by
      change (j.1 : ℝ) / n ≤ ((j.1 - 1 + 1 : ℕ) : ℝ) / n; rw [Nat.sub_add_cancel h0]⟩,
     hγ_sub ⟨j.1, hn⟩ (t_grid j)
      ⟨le_rfl, div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ j.1) hn_pos.le⟩⟩
  have hy_last : y ∈ cb (c ⟨n - 1, by omega⟩) := γ.target ▸ hγ_sub ⟨n - 1, by omega⟩ 1 ⟨by
    change ((n - 1 : ℕ) : ℝ) / n ≤ 1; rw [div_le_one hn_pos]; exact_mod_cast Nat.sub_le n 1,
    Subtype.coe_le_coe.mp (by change (1 : ℝ) ≤ ((n - 1 + 1 : ℕ) : ℝ) / n
                              rw [Nat.sub_add_cancel (by omega : 1 ≤ n), div_self hn_pos.ne'])⟩
  have hclast : c ⟨n - 2, by omega⟩ = c ⟨n - 1, by omega⟩ := by
    dsimp only [c]; congr 1; exact Fin.ext (by dsimp; omega)
  have hstep_rec : ∀ (k : ℕ) (hk : k ≤ n - 2),
      ∃ (pts : ℕ → N) (P_curr : Finset N) (Segs_curr : List (N × N × N)),
        pts 0 = x ∧ P_pts ⊆ P_curr ∧ Segs ⊆ Segs_curr ∧
        (∀ σ ∈ Segs_curr, σ.2.1 ∈ cb σ.1 ∧ σ.2.2 ∈ cb σ.1) ∧
        (∀ (j : ℕ), 0 < j → ∀ (hjk : j ≤ k), pts j ∈ pathComponentIn
          (cb (c ⟨j - 1, by omega⟩) ∩ cb (c ⟨j, by omega⟩)) (γ (t_grid ⟨j, by omega⟩))) ∧
        (∀ j, 0 < j → j ≤ k → pts j ∉ P_pts ∧ pts j ∈ P_curr ∧
          ∀ σ ∈ Segs, ∀ s ∈ Icc01, pts j ≠ sg σ.1 σ.2.1 σ.2.2 s) ∧
        (∀ j₁ j₂, 0 < j₁ → j₁ ≤ k → 0 < j₂ → j₂ ≤ k → pts j₁ = pts j₂ → j₁ = j₂) ∧
        (∀ (i : ℕ) (hi : i < k), pts i ≠ pts (i + 1) ∧
          (c ⟨i, by omega⟩, pts i, pts (i + 1)) ∈ Segs_curr ∧
          (∀ p ∈ P_pts, ∀ t ∈ Ioc01, sg (c ⟨i, by omega⟩) (pts i) (pts (i + 1)) t ≠ p) ∧
          (∀ σ ∈ Segs, ∀ t ∈ Ioc01, ∀ s ∈ Icc01,
            sg (c ⟨i, by omega⟩) (pts i) (pts (i + 1)) t ≠ sg σ.1 σ.2.1 σ.2.2 s)) ∧
        (∀ (i₁ : ℕ) (hi₁ : i₁ < k) (i₂ : ℕ) (hi₂ : i₂ < k), i₁ ≠ i₂ →
          ∀ t₁ t₂ : UI, (t₁ : ℝ) ∈ Ioo01 → (t₂ : ℝ) ∈ Ioo01 →
            sg (c ⟨i₁, by omega⟩) (pts i₁) (pts (i₁ + 1)) t₁ ≠
              sg (c ⟨i₂, by omega⟩) (pts i₂) (pts (i₂ + 1)) t₂) ∧
        (∀ (i : ℕ) (hi : i < k), ∀ j, 0 < j → j ≤ k → ∀ t : UI, (t : ℝ) ∈ Ioo01 →
          sg (c ⟨i, by omega⟩) (pts i) (pts (i + 1)) t ≠ pts j) := by
    intro k; induction k with
    | zero => exact fun _ ↦ ⟨fun _ ↦ x, P_pts, Segs, rfl, le_rfl, List.Subset.refl Segs, hSegs,
        fun _ h _ ↦ absurd h (by omega), fun _ h _ ↦ absurd h (by omega),
        fun _ _ h _ _ _ ↦ absurd h (by omega), fun _ hi ↦ absurd hi (by omega),
        fun _ hi ↦ absurd hi (by omega), fun _ hi ↦ absurd hi (by omega)⟩
    | succ k ih =>
      intro hk
      obtain ⟨pts, P_curr, Segs_curr, hpts0, hP_sub, hS_sub, hS_mem, hpc, hpts_mem, hpts_inj,
        hseg_ok, hseg_disj, hseg_pts⟩ := ih (Nat.le_of_succ_le hk)
      let c_cur : N := c ⟨k, by omega⟩; let c_nxt : N := c ⟨k + 1, by omega⟩
      let W := pathComponentIn (cb c_cur ∩ cb c_nxt) (γ (t_grid ⟨k + 1, by omega⟩))
      have hW_sub : W ⊆ cb c_cur := pathComponentIn_subset.trans Set.inter_subset_left
      have hlast_in_c : pts k ∈ cb c_cur := by
        rcases eq_or_ne k 0 with rfl | hk0
        · exact hpts0 ▸ γ.source ▸ hγ_sub ⟨0, by omega⟩ 0 (by simp [t_grid])
        · exact (pathComponentIn_subset (hpc k (Nat.pos_of_ne_zero hk0) le_rfl)).2
      obtain ⟨q, hqW, hqP, hq_avoid_segs, hqbases, _⟩ := exists_mem_open_avoiding hdimF rad
        hrad c_cur W (((isOpen_chartBall J (rad c_cur) c_cur).inter
          (isOpen_chartBall J (rad c_nxt) c_nxt)).pathComponentIn _)
        ⟨_, mem_pathComponentIn_self (hγ_pt ⟨k + 1, by omega⟩ (by dsimp; omega) (by dsimp; omega))⟩
        hW_sub [pts k] (fun p hp ↦ (List.mem_singleton.mp hp) ▸ hlast_in_c) P_curr Segs_curr
        hS_mem []
      have hq_in_c : q ∈ cb c_cur := hW_sub hqW
      have hq_last := hqbases (pts k) (List.mem_singleton.mpr rfl)
      let pts' : ℕ → N := fun j ↦ if j = k + 1 then q else pts j
      have hpts'_new : pts' (k + 1) = q := by dsimp [pts']; split_ifs <;> [rfl; omega]
      have hpts'_old : ∀ {j}, j ≤ k → pts' j = pts j := fun hj ↦ by
        dsimp [pts']; split_ifs <;> [omega; rfl]
      refine ⟨pts', insert q P_curr, (c_cur, pts k, q) :: Segs_curr,
        (hpts'_old (Nat.zero_le k)).trans hpts0, hP_sub.trans (Finset.subset_insert q P_curr),
        List.Subset.trans hS_sub (List.subset_cons_of_subset _ (List.Subset.refl _)),
        fun σ hσ ↦ (List.mem_cons.mp hσ).elim (fun h ↦ h ▸ ⟨hlast_in_c, hq_in_c⟩) (hS_mem σ),
        fun j hj0 hj ↦ ?_, fun j hj0 hj ↦ ?_, fun j₁ j₂ hj10 hj1 hj20 hj2 heq ↦ ?_,
        fun i hi ↦ ?_, fun i₁ hi₁ i₂ hi₂ hne t₁ t₂ ht₁ ht₂ ↦ ?_, fun i hi j hj0 hj t ht ↦ ?_⟩
      · rcases eq_or_lt_of_le hj with rfl | hjlt
        · rw [hpts'_new]; exact hqW
        · rw [hpts'_old (by omega)]; exact hpc j hj0 (by omega)
      · rcases eq_or_lt_of_le hj with rfl | hjlt
        · rw [hpts'_new]; exact ⟨fun h ↦ hqP (hP_sub h), Finset.mem_insert_self _ _,
            fun σ hσ ↦ hq_avoid_segs σ (hS_sub hσ)⟩
        · have hm := hpts_mem j hj0 (by omega); rw [hpts'_old (by omega)]
          exact ⟨hm.1, Finset.mem_insert_of_mem hm.2.1, hm.2.2⟩
      · rcases eq_or_lt_of_le hj1 with rfl | h1 <;> rcases eq_or_lt_of_le hj2 with rfl | h2
        · rfl
        · rw [hpts'_new, hpts'_old (by omega)] at heq
          exact absurd (heq ▸ (hpts_mem j₂ hj20 (by omega)).2.1) hqP
        · rw [hpts'_old (by omega), hpts'_new] at heq
          exact absurd (heq.symm ▸ (hpts_mem j₁ hj10 (by omega)).2.1) hqP
        · exact hpts_inj j₁ j₂ hj10 (by omega) hj20 (by omega)
            (by rwa [hpts'_old (by omega), hpts'_old (by omega)] at heq)
      · rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hilt | rfl
        · obtain ⟨hne, hmem, hp_ne, hσ_ne⟩ := hseg_ok i hilt
          rw [hpts'_old hilt.le, hpts'_old hilt]
          exact ⟨hne, List.mem_cons_of_mem _ hmem, hp_ne, hσ_ne⟩
        · rw [hpts'_old le_rfl, hpts'_new]
          exact ⟨hq_last.1.symm, List.mem_cons_self,
            fun p hp ↦ hq_last.2.1 p (hP_sub hp), fun σ hσ ↦ hq_last.2.2 σ (hS_sub hσ)⟩
      · rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hi₁) with h1 | rfl <;>
          rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hi₂) with h2 | rfl
        · rw [hpts'_old h1.le, hpts'_old h1, hpts'_old h2.le, hpts'_old h2]
          exact hseg_disj i₁ h1 i₂ h2 hne t₁ t₂ ht₁ ht₂
        · rw [hpts'_old h1.le, hpts'_old h1, hpts'_old le_rfl, hpts'_new]
          exact (hq_last.2.2 _ (hseg_ok i₁ h1).2.1 t₂ ⟨ht₂.1, ht₂.2.le⟩
            t₁ ⟨ht₁.1.le, ht₁.2.le⟩).symm
        · rw [hpts'_old le_rfl, hpts'_new, hpts'_old h2.le, hpts'_old h2]
          exact hq_last.2.2 _ (hseg_ok i₂ h2).2.1 t₁ ⟨ht₁.1, ht₁.2.le⟩ t₂ ⟨ht₂.1.le, ht₂.2.le⟩
        · exact absurd rfl hne
      · rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hilt | rfl <;>
          rcases eq_or_lt_of_le hj with rfl | hjlt
        · rw [hpts'_old hilt.le, hpts'_old hilt, hpts'_new]
          exact (hq_avoid_segs _ (hseg_ok i hilt).2.1 t.1 ⟨ht.1.le, ht.2.le⟩).symm
        · rw [hpts'_old hilt.le, hpts'_old hilt, hpts'_old (by omega)]
          exact hseg_pts i hilt j hj0 (by omega) t ht
        · rw [hpts'_old le_rfl, hpts'_new]; intro heq
          have hinj := chartSeg_injOn (hrad c_cur).2 hlast_in_c hq_in_c hq_last.1.symm
            ⟨ht.1.le, ht.2.le⟩ ⟨zero_le_one, le_rfl⟩ (heq.trans (chartSeg_one hq_in_c.1).symm)
          linarith [ht.2]
        · rw [hpts'_old le_rfl, hpts'_new, hpts'_old (by omega)]
          exact hq_last.2.1 (pts j) (hpts_mem j hj0 (by omega)).2.1 t.1 ⟨ht.1, ht.2.le⟩
  obtain ⟨pts₀, P_mid, Segs_mid, hpts₀0, hP_sub₀, hS_sub₀, hS_mem₀, hpc₀, hpts_mem₀, hpts_inj₀,
    hseg_ok₀, hseg_disj₀, hseg_pts₀⟩ := hstep_rec (n - 2) le_rfl
  let c_last : N := c ⟨n - 1, by omega⟩; have hc_pen : c ⟨n - 2, by omega⟩ = c_last := hclast
  have hpen_in : pts₀ (n - 2) ∈ cb c_last :=
    hc_pen ▸ (pathComponentIn_subset (hpc₀ (n - 2) (by omega) le_rfl)).2
  let W_last := pathComponentIn (cb (c ⟨n - 2, by omega⟩) ∩ cb c_last)
    (γ (t_grid ⟨n - 1, by omega⟩))
  obtain ⟨q_last, hqW_last, hqP_last, hq_segs_last, hqbases_last, hqpairs_last⟩ :=
    exists_mem_open_avoiding hdimF rad hrad c_last W_last
      (((isOpen_chartBall J _ _).inter (isOpen_chartBall J _ _)).pathComponentIn _)
      ⟨_, mem_pathComponentIn_self (hγ_pt ⟨n - 1, by omega⟩ (by dsimp; omega) (by dsimp; omega))⟩
      (pathComponentIn_subset.trans Set.inter_subset_right) [pts₀ (n - 2), y]
      (fun p hp ↦ (List.mem_cons.mp hp).elim (fun h ↦ h ▸ hpen_in)
        fun h ↦ (List.mem_singleton.mp h) ▸ hy_last) P_mid Segs_mid hS_mem₀ [(pts₀ (n - 2), y)]
  have hq_in_last : q_last ∈ cb c_last :=
    (pathComponentIn_subset.trans Set.inter_subset_right) hqW_last
  have hq_pen := hqbases_last (pts₀ (n - 2)) (by simp); have hq_y := hqbases_last y (by simp)
  have hq_ne_y : q_last ≠ y := fun h ↦ hqP_last (hP_sub₀ (h ▸ hy))
  let P_final := insert q_last P_mid
  let Segs_final := (c_last, q_last, y) :: (c_last, pts₀ (n - 2), q_last) :: Segs_mid
  have hP_sub : P_pts ⊆ P_final := hP_sub₀.trans (Finset.subset_insert _ _)
  have hS_sub : Segs ⊆ Segs_final := List.Subset.trans hS_sub₀
    (List.subset_cons_of_subset _ (List.subset_cons_of_subset _ (List.Subset.refl _)))
  have hS_mem : ∀ σ ∈ Segs_final, σ.2.1 ∈ cb σ.1 ∧ σ.2.2 ∈ cb σ.1 := fun σ hσ ↦
    (List.mem_cons.mp hσ).elim (fun h ↦ h ▸ ⟨hq_in_last, hy_last⟩) fun hσ1 ↦
      (List.mem_cons.mp hσ1).elim (fun h ↦ h ▸ ⟨hpen_in, hq_in_last⟩) (hS_mem₀ σ)
  let pts : ℕ → N := fun j ↦ if j < n - 1 then pts₀ j else if j = n - 1 then q_last else y
  have hpts_lt : ∀ {j}, j < n - 1 → pts j = pts₀ j := fun hj ↦ by dsimp [pts]; split_ifs; rfl
  have hpts_last : pts (n - 1) = q_last := by simp [pts]
  have hpts_n : pts n = y := by simp [pts, show ¬ n < n - 1 by omega, show n ≠ n - 1 by omega]
  have hpts0 : pts 0 = x := (hpts_lt (by omega)).trans hpts₀0
  have hpc : ∀ (j : ℕ), 0 < j → ∀ (hjn : j < n), pts j ∈ pathComponentIn
      (cb (c ⟨j - 1, by omega⟩) ∩ cb (c ⟨j, by omega⟩)) (γ (t_grid ⟨j, by omega⟩)) := by
    intro j hj0 hjn; rcases lt_or_eq_of_le (Nat.le_sub_one_of_lt hjn) with hjlt | rfl
    · rw [hpts_lt hjlt]; exact hpc₀ j hj0 (by omega)
    · rw [hpts_last]; exact hqW_last
  have hpts_mem : ∀ j, 0 < j → j < n → pts j ∉ P_pts ∧ pts j ∈ P_final ∧
      ∀ σ ∈ Segs, ∀ s ∈ Icc01, pts j ≠ sg σ.1 σ.2.1 σ.2.2 s := fun j hj0 hjn ↦ by
    rcases lt_or_eq_of_le (Nat.le_sub_one_of_lt hjn) with hjlt | rfl
    · have hm := hpts_mem₀ j hj0 (by omega); rw [hpts_lt hjlt]
      exact ⟨hm.1, Finset.mem_insert_of_mem hm.2.1, hm.2.2⟩
    · rw [hpts_last]; exact ⟨fun h ↦ hqP_last (hP_sub₀ h), Finset.mem_insert_self _ _,
        fun σ hσ ↦ hq_segs_last σ (hS_sub₀ hσ)⟩
  have hpts_inj : ∀ j₁ j₂, 0 < j₁ → j₁ < n → 0 < j₂ → j₂ < n → pts j₁ = pts j₂ → j₁ = j₂ := by
    intro j₁ j₂ h10 h1n h20 h2n heq
    rcases lt_or_eq_of_le (Nat.le_sub_one_of_lt h1n) with h1 | rfl <;>
      rcases lt_or_eq_of_le (Nat.le_sub_one_of_lt h2n) with h2 | rfl
    · exact hpts_inj₀ j₁ j₂ h10 (by omega) h20 (by omega) (by rwa [hpts_lt h1, hpts_lt h2] at heq)
    · rw [hpts_lt h1, hpts_last] at heq
      exact absurd (heq ▸ (hpts_mem₀ j₁ h10 (by omega)).2.1) hqP_last
    · rw [hpts_last, hpts_lt h2] at heq
      exact absurd (heq.symm ▸ (hpts_mem₀ j₂ h20 (by omega)).2.1) hqP_last
    · rfl
  have hseg_ok : ∀ (i : ℕ) (hi : i < n), pts i ≠ pts (i + 1) ∧
      (c ⟨i, hi⟩, pts i, pts (i + 1)) ∈ Segs_final ∧
      (∀ p ∈ P_pts, ∀ t ∈ Ioo01, sg (c ⟨i, hi⟩) (pts i) (pts (i + 1)) t ≠ p) ∧
      (∀ σ ∈ Segs, ∀ t ∈ Ioo01, ∀ s ∈ Icc01,
        sg (c ⟨i, hi⟩) (pts i) (pts (i + 1)) t ≠ sg σ.1 σ.2.1 σ.2.2 s) := fun i hi ↦ by
    rcases lt_trichotomy i (n - 2) with hilt | rfl | higt
    · obtain ⟨hne, hmem, hp_ne, hσ_ne⟩ := hseg_ok₀ i hilt
      rw [hpts_lt (by omega), hpts_lt (by omega)]
      exact ⟨hne, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hmem),
        fun p hp t ht ↦ hp_ne p hp t ⟨ht.1, ht.2.le⟩,
        fun σ hσ t ht s hs ↦ hσ_ne σ hσ t ⟨ht.1, ht.2.le⟩ s hs⟩
    · rw [hpts_lt (by omega), show n - 2 + 1 = n - 1 by omega, hpts_last,
        show (⟨n - 2, hi⟩ : Fin n) = ⟨n - 2, by omega⟩ from rfl, hc_pen]
      exact ⟨hq_pen.1.symm, List.mem_cons_of_mem _ List.mem_cons_self,
        fun p hp t ht ↦ hq_pen.2.1 p (hP_sub₀ hp) t ⟨ht.1, ht.2.le⟩,
        fun σ hσ t ht s hs ↦ hq_pen.2.2 σ (hS_sub₀ hσ) t ⟨ht.1, ht.2.le⟩ s hs⟩
    · have hi' : i = n - 1 := by omega
      subst i; rw [hpts_last, show n - 1 + 1 = n by omega, hpts_n]
      exact ⟨hq_ne_y, List.mem_cons_self,
        fun p hp t ht ↦ by dsimp only [sg]; rw [← chartSeg_symm]
                           exact hq_y.2.1 p (hP_sub₀ hp) (1 - t)
                             ⟨by linarith [ht.2], by linarith [ht.1]⟩,
        fun σ hσ t ht s hs ↦ by dsimp only [sg]; rw [← chartSeg_symm]
                                exact hq_y.2.2 σ (hS_sub₀ hσ) (1 - t)
                                  ⟨by linarith [ht.2], by linarith [ht.1]⟩ s hs⟩
  have hseg_disj_lt : ∀ (i₁ i₂ : ℕ) (h₁ : i₁ < n) (h₂ : i₂ < n), i₁ < i₂ →
      ∀ t₁ t₂ : UI, (t₁ : ℝ) ∈ Ioo01 → (t₂ : ℝ) ∈ Ioo01 →
        sg (c ⟨i₁, h₁⟩) (pts i₁) (pts (i₁ + 1)) t₁ ≠
          sg (c ⟨i₂, h₂⟩) (pts i₂) (pts (i₂ + 1)) t₂ := fun i₁ i₂ h₁ h₂ hlt t₁ t₂ ht₁ ht₂ ↦ by
    rcases lt_trichotomy i₂ (n - 2) with h2lt | rfl | h2gt
    · rw [hpts_lt (by omega), hpts_lt (by omega), hpts_lt (by omega), hpts_lt (by omega)]
      exact hseg_disj₀ i₁ (by omega) i₂ h2lt (by omega) t₁ t₂ ht₁ ht₂
    · rw [hpts_lt (by omega), hpts_lt (by omega), hpts_lt (by omega),
        show n - 2 + 1 = n - 1 by omega, hpts_last,
        show (⟨n - 2, h₂⟩ : Fin n) = ⟨n - 2, by omega⟩ from rfl, hc_pen]
      exact (hq_pen.2.2 _ (hseg_ok₀ i₁ hlt).2.1 t₂ ⟨ht₂.1, ht₂.2.le⟩
        t₁ ⟨ht₁.1.le, ht₁.2.le⟩).symm
    · have hi₂ : i₂ = n - 1 := by omega
      subst i₂; rw [hpts_last, show n - 1 + 1 = n by omega, hpts_n]
      rcases lt_or_eq_of_le (by omega : i₁ ≤ n - 2) with h1lt | rfl
      · rw [hpts_lt (by omega), hpts_lt (by omega)]; intro heq
        dsimp only [sg] at heq; rw [← chartSeg_symm J c_last y q_last t₂.1] at heq
        exact hq_y.2.2 _ (hseg_ok₀ i₁ h1lt).2.1 (1 - t₂.1)
          ⟨by linarith [ht₂.2], by linarith [ht₂.1]⟩ t₁.1 ⟨ht₁.1.le, ht₁.2.le⟩ heq.symm
      · rw [hpts_lt (by omega), show n - 2 + 1 = n - 1 by omega, hpts_last,
          show (⟨n - 2, h₁⟩ : Fin n) = ⟨n - 2, by omega⟩ from rfl, hc_pen]; intro heq
        have hpair := hqpairs_last (pts₀ (n - 2), y) (by simp) t₁.1 ⟨ht₁.1, ht₁.2.le⟩
          t₂.1 ⟨ht₂.1.le, ht₂.2⟩ hpen_in hy_last
          (by dsimp only; exact fun h ↦ (hpts_mem₀ (n - 2) (by omega) le_rfl).1 (h ▸ hy)) heq
        linarith [ht₁.2, hpair.1]
  have hseg_disj : ∀ (i₁ i₂ : ℕ) (h₁ : i₁ < n) (h₂ : i₂ < n), i₁ ≠ i₂ →
      ∀ t₁ t₂ : UI, (t₁ : ℝ) ∈ Ioo01 → (t₂ : ℝ) ∈ Ioo01 →
        sg (c ⟨i₁, h₁⟩) (pts i₁) (pts (i₁ + 1)) t₁ ≠
          sg (c ⟨i₂, h₂⟩) (pts i₂) (pts (i₂ + 1)) t₂ := fun i₁ i₂ h₁ h₂ hne t₁ t₂ ht₁ ht₂ ↦
    (lt_or_gt_of_ne hne).elim (fun h ↦ hseg_disj_lt i₁ i₂ h₁ h₂ h t₁ t₂ ht₁ ht₂)
      fun h ↦ (hseg_disj_lt i₂ i₁ h₂ h₁ h t₂ t₁ ht₂ ht₁).symm
  have hseg_pts : ∀ (i : ℕ) (hi : i < n) (j : ℕ), 0 < j → j < n → ∀ t : UI, (t : ℝ) ∈ Ioo01 →
      sg (c ⟨i, hi⟩) (pts i) (pts (i + 1)) t ≠ pts j := fun i hi j hj0 hjn t ht ↦ by
    rcases lt_trichotomy i (n - 2) with hilt | rfl | higt
    · rw [hpts_lt (by omega), hpts_lt (by omega)]
      rcases lt_or_eq_of_le (Nat.le_sub_one_of_lt hjn) with hjlt | rfl
      · rw [hpts_lt hjlt]; exact hseg_pts₀ i hilt j hj0 (by omega) t ht
      · rw [hpts_last]; exact (hq_segs_last _ (hseg_ok₀ i hilt).2.1 t.1 ⟨ht.1.le, ht.2.le⟩).symm
    · rw [hpts_lt (by omega), show n - 2 + 1 = n - 1 by omega, hpts_last,
        show (⟨n - 2, hi⟩ : Fin n) = ⟨n - 2, by omega⟩ from rfl, hc_pen]
      rcases lt_or_eq_of_le (Nat.le_sub_one_of_lt hjn) with hjlt | rfl
      · rw [hpts_lt hjlt]
        exact hq_pen.2.1 (pts₀ j) (hpts_mem₀ j hj0 (by omega)).2.1 t.1 ⟨ht.1, ht.2.le⟩
      · rw [hpts_last]; intro heq
        have hinj := chartSeg_injOn (hrad c_last).2 hpen_in hq_in_last hq_pen.1.symm
          ⟨ht.1.le, ht.2.le⟩ ⟨zero_le_one, le_rfl⟩ (heq.trans (chartSeg_one hq_in_last.1).symm)
        linarith [ht.2]
    · have hi' : i = n - 1 := by omega
      subst i; rw [hpts_last, show n - 1 + 1 = n by omega, hpts_n]
      rcases lt_or_eq_of_le (Nat.le_sub_one_of_lt hjn) with hjlt | rfl
      · rw [hpts_lt hjlt]; intro heq
        dsimp only [sg] at heq; rw [← chartSeg_symm J c_last y q_last t.1] at heq
        exact hq_y.2.1 (pts₀ j) (hpts_mem₀ j hj0 (by omega)).2.1
          (1 - t.1) ⟨by linarith [ht.2], by linarith [ht.1]⟩ heq
      · rw [hpts_last]; intro heq
        have hinj := chartSeg_injOn (hrad c_last).2 hq_in_last hy_last hq_ne_y
          ⟨ht.1.le, ht.2.le⟩ ⟨le_rfl, zero_le_one⟩ (heq.trans (chartSeg_zero hq_in_last.1).symm)
        linarith [ht.1]
  let q_fin : Fin (n + 1) → N := fun j ↦ pts j.1
  have hq0 : q_fin 0 = x := hpts0; have hqn : q_fin (Fin.last n) = y := hpts_n
  have hq_in_c : ∀ i : Fin n, q_fin i.castSucc ∈ cb (c i) ∧ q_fin i.succ ∈ cb (c i) :=
    fun i ↦ hS_mem _ (hseg_ok i.1 i.2).2.1
  let seg_fin : ∀ i : Fin n, Path (q_fin i.castSucc) (q_fin i.succ) := fun i ↦
    chartSegPath J (hrad (c i)).2 (hq_in_c i).1 (hq_in_c i).2
  let β : Path x y := (prefixPath q_fin seg_fin n (by omega) le_rfl).cast hq0.symm hqn.symm
  have ht0 : t_grid 0 = 0 := Subtype.ext (by simp [t_grid])
  have htn : t_grid (Fin.last n) = 1 := Subtype.ext (by simp [t_grid, div_self hn_pos.ne'])
  have hγ0 : γ (t_grid 0) = x := by rw [ht0, γ.source]
  have hγn : γ (t_grid (Fin.last n)) = y := by rw [htn, γ.target]
  let η : ∀ j : Fin (n + 1), Path (γ (t_grid j)) (q_fin j) := fun j ↦
    if hj0 : j.1 = 0 then (Path.refl x).cast (by rw [show j = 0 from Fin.ext hj0, hγ0])
      (by rw [show j = 0 from Fin.ext hj0, hq0])
    else if hjn : j.1 < n then (JoinedIn.somePath (hpc j.1 (Nat.pos_of_ne_zero hj0) hjn)).cast
      (congrArg (fun a ↦ γ (t_grid a)) (Fin.ext rfl)) rfl
    else (Path.refl y).cast (by rw [show j = Fin.last n from Fin.ext (by simp; omega), hγn])
      (by rw [show j = Fin.last n from Fin.ext (by simp; omega), hqn])
  have hη_mem : ∀ (i : Fin n) (t : UI),
      η i.castSucc t ∈ cb (c i) ∧ η i.succ t ∈ cb (c i) := fun i t ↦ by
    constructor <;> dsimp only [η] <;> split_ifs with h0 hlt
    · change x ∈ cb (c i); rw [show i = ⟨0, by omega⟩ from Fin.ext h0]
      exact γ.source ▸ hγ_sub ⟨0, by omega⟩ 0 (by simp [t_grid])
    · exact (JoinedIn.somePath_mem (hpc i.1 (Nat.pos_of_ne_zero h0) i.2) t).2
    · exfalso; have := i.2; rw [Fin.val_castSucc] at hlt; omega
    · exfalso; rw [Fin.val_succ] at h0; omega
    · rw [Fin.val_succ] at hlt
      exact (JoinedIn.somePath_mem (hpc (i.1 + 1) (Nat.succ_pos _) hlt) t).1
    · rw [Fin.val_succ] at hlt; change y ∈ cb (c i)
      rw [show i = ⟨n - 1, by omega⟩ from Fin.ext (by dsimp; omega)]; exact hy_last
  let seg_γ : ∀ i : Fin n, Path (γ (t_grid i.castSucc)) (γ (t_grid i.succ)) := fun i ↦
    (segI (t_grid i.castSucc) (t_grid i.succ)).map γ.continuous
  have ht_le : ∀ i : Fin n, t_grid i.castSucc ≤ t_grid i.succ := fun i ↦ Subtype.coe_le_coe.mp
    (by change (i.1 : ℝ) / n ≤ ((i.1 + 1 : ℕ) : ℝ) / n; gcongr; exact Nat.le_succ _)
  have hstep_hom : ∀ i : Fin n,
      (seg_fin i).Homotopic ((η i.castSucc).symm.trans ((seg_γ i).trans (η i.succ))) := fun i ↦ by
    refine chartBall_homotopic (hrad (c i)).2
      (fun t ↦ chartSeg_mem_ball (hrad (c i)).2 (hq_in_c i).1 (hq_in_c i).2 t.2) fun t ↦ ?_
    simp only [Path.trans_apply, Path.symm_apply]; split_ifs
    exacts [(hη_mem i _).1, hγ_sub i _ (segI_mem_Icc (ht_le i) _), (hη_mem i _).2]
  let P_γ : Path x y := (prefixPath (fun j ↦ γ (t_grid j)) seg_γ n (by omega) le_rfl).cast
    hγ0.symm hγn.symm
  have hηn_refl : ((η (Fin.last n)).cast hγn.symm hqn.symm).Homotopic (Path.refl y) := by
    have hval : ∀ t : UI, ((η (Fin.last n)).cast hγn.symm hqn.symm) t = y := fun t ↦ by
      change η (Fin.last n) t = y; dsimp only [η]
      split_ifs with h0 hlt <;> [rw [Fin.val_last] at h0; rw [Fin.val_last] at hlt; rfl] <;> omega
    exact ⟨⟨⟨⟨fun _ ↦ y, continuous_const⟩, fun t ↦ (hval t).symm, fun _ ↦ rfl⟩,
      fun _ _ ht ↦ by rcases ht with rfl | rfl <;> [exact (hval 0).symm; exact (hval 1).symm]⟩⟩
  have hhom_γ : β.Homotopic γ := by
    have h1a := path_homotopic_cast (prefixPath_homotopic_trans q_fin seg_fin
      (fun j ↦ γ (t_grid j)) seg_γ η (hγ0.trans hq0.symm) (by ext t; simp [η, hq0]) hstep_hom n
      (by omega) le_rfl) hq0.symm hqn.symm
    rw [show (((prefixPath (fun j ↦ γ (t_grid j)) seg_γ n (by omega) le_rfl).trans
        (η ⟨n, Nat.lt_succ_self n⟩)).cast (hγ0.trans hq0.symm).symm rfl).cast hq0.symm hqn.symm =
        P_γ.trans ((η (Fin.last n)).cast hγn.symm hqn.symm) from by ext; rfl] at h1a
    let P_t := (prefixPath t_grid (fun i ↦ segI (t_grid i.castSucc) (t_grid i.succ)) n
      (by omega) le_rfl).cast ht0.symm htn.symm
    have hmap : P_γ = (P_t.map γ.continuous).cast γ.source.symm γ.target.symm := by
      ext t; exact (congrFun (congrArg DFunLike.coe (prefixPath_map t_grid
        (fun i ↦ segI (t_grid i.castSucc) (t_grid i.succ)) γ.continuous n
        (by omega) le_rfl)) t).symm
    exact (h1a.trans (((Path.Homotopic.refl P_γ).hcomp hηn_refl).trans
      (Path.Homotopic.trans_refl P_γ))).trans (hmap ▸ path_homotopic_cast
      ((convex_unitInterval_homotopic P_t ⟨⟨id, continuous_id⟩, rfl, rfl⟩).map ⟨γ, γ.continuous⟩)
      γ.source.symm γ.target.symm)
  have hβ_cases : ∀ t : UI, (t : ℝ) ∈ Ioo01 → (∃ j : ℕ, 0 < j ∧ j < n ∧ β t = pts j) ∨
      (∃ (i : Fin n) (s : UI), (s : ℝ) ∈ Ioo01 ∧ β t = sg (c i) (pts i.1) (pts (i.1 + 1)) s.1) :=
    fun t ht ↦ (prefixPath_mem_Ioo q_fin seg_fin n (by omega) le_rfl ht).elim
      (fun ⟨j, hj0, hjn, hqj⟩ ↦ Or.inl ⟨j.1, hj0, hjn, hqj⟩)
      fun ⟨i, s, _, hs, hsi⟩ ↦ Or.inr ⟨i, s, hs, hsi⟩
  refine ⟨β, P_final, Segs_final, hP_sub, hS_sub, hS_mem, hhom_γ, fun t ht ↦ ?_,
    fun t ht σ hσ s hs ↦ ?_, fun t ht ↦ ?_, ?_⟩
  · rcases hβ_cases t ht with ⟨j, hj0, hj, hq⟩ | ⟨i, s, hs, h⟩
    · exact hq ▸ (hpts_mem j hj0 hj).1
    · rw [h]; exact fun hp ↦ (hseg_ok i.1 i.2).2.2.1 _ hp s.1 hs rfl
  · rcases hβ_cases t ht with ⟨j, hj0, hj, hq⟩ | ⟨i, s', hs', h⟩
    · exact hq ▸ (hpts_mem j hj0 hj).2.2 σ hσ s hs
    · rw [h]; exact (hseg_ok i.1 i.2).2.2.2 σ hσ s'.1 hs' s hs
  · rcases hβ_cases t ht with ⟨j, hj0, hj, hq⟩ | ⟨i, s, _, h⟩
    · exact Or.inl (hq ▸ (hpts_mem j hj0 hj).2.1)
    · exact Or.inr ⟨(c i, pts i.1, pts (i.1 + 1)), (hseg_ok i.1 i.2).2.1, s.1, s.2, h⟩
  · refine prefixPath_injOn_Ioo q_fin seg_fin
      (fun i t₁ _ t₂ _ heq ↦ Subtype.ext (chartSeg_injOn (hrad (c i)).2
        (hq_in_c i).1 (hq_in_c i).2 (hseg_ok i.1 i.2).1 t₁.2 t₂.2 heq))
      (fun i j hj0 hjn t ht ↦ hseg_pts i.1 i.2 j.1 hj0 hjn t ht)
      (fun i₁ i₂ hne ↦ hseg_disj i₁.1 i₂.1 i₁.2 i₂.2 (fun h ↦ hne (Fin.ext h)))
      (fun j₁ j₂ hj10 hj1n hj20 hj2n heq ↦ Fin.ext (hpts_inj j₁.1 j₂.1 hj10 hj1n hj20 hj2n heq))
      n (by omega) le_rfl

private lemma exists_avoiding_paths_fin [FiniteDimensional ℝ F] (hdimF : 3 ≤ Module.finrank ℝ F)
    {J : ModelWithCorners ℝ F H'} [J.Boundaryless] [IsManifold J ∞ N] (rad : N → ℝ)
    (hrad : ∀ c, 0 < rad c ∧ Metric.ball (extChartAt J c c) (rad c) ⊆ (extChartAt J c).target)
    (P_pts : Finset N) (Segs : List (N × N × N))
    (hSegs : ∀ σ ∈ Segs, σ.2.1 ∈ chartBall J (rad σ.1) σ.1 ∧ σ.2.2 ∈ chartBall J (rad σ.1) σ.1) :
    ∀ (m : ℕ) (γ : Fin m → (Σ p : N × N, Path p.1 p.2)),
      (∀ i : Fin m, (γ i).1.1 ∈ P_pts ∧ (γ i).1.2 ∈ P_pts) →
      ∃ β : ∀ i : Fin m, Path (γ i).1.1 (γ i).1.2, (∀ i, (β i).Homotopic (γ i).2) ∧
        (∀ i, ∀ t : UI, (t : ℝ) ∈ Set.Ioo 0 1 → β i t ∉ P_pts) ∧
        (∀ i, ∀ t : UI, (t : ℝ) ∈ Set.Ioo 0 1 → ∀ σ ∈ Segs, ∀ s ∈ Set.Icc (0 : ℝ) 1,
          β i t ≠ chartSeg J σ.1 σ.2.1 σ.2.2 s) ∧
        (∀ i, Set.InjOn (β i) {t : UI | (t : ℝ) ∈ Set.Ioo 0 1}) ∧
        (∀ i₁ i₂ : Fin m, i₁ ≠ i₂ → ∀ t₁ t₂ : UI,
          (t₁ : ℝ) ∈ Set.Ioo 0 1 → (t₂ : ℝ) ∈ Set.Ioo 0 1 → β i₁ t₁ ≠ β i₂ t₂)
  | 0, _, _ => ⟨fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0,
      fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  | m + 1, γ, hγ_pts => by
      obtain ⟨β₀, P₁, Segs₁, hP_sub, hS_sub, hS₁_mem, hhom₀, hβ₀_P, hβ₀_S, hβ₀_mem, hβ₀_inj⟩ :=
        exists_avoiding_homotopic_path hdimF rad hrad P_pts Segs hSegs
          (hγ_pts 0).1 (hγ_pts 0).2 (γ 0).2
      obtain ⟨β_tail, hhom_t, hβ_P, hβ_S, hβ_inj, hβ_disj⟩ :=
        exists_avoiding_paths_fin hdimF rad hrad P₁ Segs₁ hS₁_mem m (Fin.tail γ)
          fun j ↦ ⟨hP_sub (hγ_pts j.succ).1, hP_sub (hγ_pts j.succ).2⟩
      refine ⟨Fin.cases β₀ β_tail, Fin.cases hhom₀ hhom_t,
        Fin.cases hβ₀_P (fun j t ht hmem ↦ hβ_P j t ht (hP_sub hmem)),
        Fin.cases hβ₀_S (fun j t ht σ hσ s hs ↦ hβ_S j t ht σ (hS_sub hσ) s hs),
        Fin.cases hβ₀_inj hβ_inj, fun i₁ i₂ hne t₁ t₂ ht₁ ht₂ ↦ ?_⟩
      rcases Fin.eq_zero_or_eq_succ i₁ with rfl | ⟨j₁, rfl⟩ <;>
        rcases Fin.eq_zero_or_eq_succ i₂ with rfl | ⟨j₂, rfl⟩
      · exact absurd rfl hne
      · exact (hβ₀_mem t₁ ht₁).elim (fun hmem h ↦ hβ_P j₂ t₂ ht₂ (h ▸ hmem))
          fun ⟨σ, hσ, s, hs, heq⟩ h ↦ hβ_S j₂ t₂ ht₂ σ hσ s hs (h.symm.trans heq)
      · exact (hβ₀_mem t₂ ht₂).elim (fun hmem h ↦ hβ_P j₁ t₁ ht₁ (h.symm ▸ hmem))
          fun ⟨σ, hσ, s, hs, heq⟩ h ↦ hβ_S j₁ t₁ ht₁ σ hσ s hs (h.trans heq)
      · exact hβ_disj j₁ j₂ (fun h ↦ hne (congrArg Fin.succ h)) t₁ t₂ ht₁ ht₂

end MetricAvoidance

end ChartAvoidance

/-! ### 3. Equivariant Thick Embedding (`lem:cw-equivariant-embedding`) -/

private lemma pathConnectedSpace_of_completeSpace {E H M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless] [MetricSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [RiemannianBundle (fun y : M ↦ TangentSpace I y)]
    [IsContMDiffRiemannianBundle I ∞ E (fun y : M ↦ TangentSpace I y)]
    [IsRiemannianManifold I M] [CompleteSpace M] (x₀ : M) : PathConnectedSpace M :=
  ⟨⟨x₀⟩, fun y z ↦ by
    obtain ⟨v, hv, _⟩ := exists_riemannianExp_eq_and_norm_eq_dist
      (expDomain_eq_univ_of_completeSpace (I := I) y) z
    exact ⟨⟨⟨fun t ↦ riemannianExp I M y (t.1 • v), (continuousOn_riemannianExp y).comp_continuous
      (continuous_subtype_val.smul continuous_const) fun _ ↦
        (expDomain_eq_univ_of_completeSpace (I := I) y).symm ▸ mem_univ _⟩,
      by simp, by simpa using hv⟩⟩⟩

private lemma disjoint_isCompact_exists_pos_dist {M : Type*} [MetricSpace M]
    {A B : Set M} (hA : IsCompact A) (hB : IsCompact B) (hAne : A.Nonempty) (hBne : B.Nonempty)
    (hdisj : Disjoint A B) : ∃ δ : ℝ, 0 < δ ∧ ∀ a ∈ A, ∀ b ∈ B, δ ≤ dist a b := by
  obtain ⟨⟨a₀, b₀⟩, ⟨ha₀, hb₀⟩, hmin⟩ := (hA.prod hB).exists_isMinOn (hAne.prod hBne)
    (continuous_fst.dist continuous_snd).continuousOn
  exact ⟨dist a₀ b₀, dist_pos.mpr fun h ↦ hdisj.ne_of_mem ha₀ hb₀ h,
    fun a ha b hb ↦ hmin (Set.mk_mem_prod ha hb)⟩

private lemma edgeMap_ne_vertex_of_notMem {V : Type*} {G : SimpleGraph V}
    (e : G.edgeSet) (t : UI) (v : V) (hv : v ∉ (e : Sym2 V)) :
    TopRealization.edgeMap e t ≠ TopRealization.vertex v := by
  rcases eq_or_ne t 0 with rfl | ht0
  · exact TopRealization.edgeMap_zero e ▸ TopRealization.vertex_injective.ne fun h ↦
      hv (h ▸ SimpleGraph.edgeFst_mem G e)
  · rcases eq_or_ne t 1 with rfl | ht1
    · exact TopRealization.edgeMap_one e ▸ TopRealization.vertex_injective.ne fun h ↦
        hv (h ▸ SimpleGraph.edgeSnd_mem G e)
    · exact (TopRealization.vertex_ne_edgeMap_of_mem_Ioo v e
        ⟨lt_of_le_of_ne t.2.1 (Ne.symm (Subtype.coe_ne_coe.mpr ht0)),
         lt_of_le_of_ne t.2.2 (Subtype.coe_ne_coe.mpr ht1)⟩).symm

private lemma edgeMap_ne_edgeMap_of_disjoint {V : Type*} {G : SimpleGraph V}
    (e₁ e₂ : G.edgeSet) (t₁ t₂ : UI) (hdisj : ∀ v, ¬(v ∈ (e₁ : Sym2 V) ∧ v ∈ (e₂ : Sym2 V))) :
    TopRealization.edgeMap e₁ t₁ ≠ TopRealization.edgeMap e₂ t₂ := by
  rcases eq_or_ne t₁ 0 with rfl | ht10
  · exact TopRealization.edgeMap_zero e₁ ▸ (edgeMap_ne_vertex_of_notMem e₂ t₂ _ fun h ↦
      hdisj _ ⟨SimpleGraph.edgeFst_mem G e₁, h⟩).symm
  · rcases eq_or_ne t₁ 1 with rfl | ht11
    · exact TopRealization.edgeMap_one e₁ ▸ (edgeMap_ne_vertex_of_notMem e₂ t₂ _ fun h ↦
        hdisj _ ⟨SimpleGraph.edgeSnd_mem G e₁, h⟩).symm
    · exact TopRealization.edgeMap_ne_edgeMap_of_ne_of_mem_Ioo
        (fun h ↦ hdisj _ ⟨SimpleGraph.edgeFst_mem G e₁,
          (congrArg Subtype.val h) ▸ SimpleGraph.edgeFst_mem G e₁⟩)
        ⟨lt_of_le_of_ne t₁.2.1 (Ne.symm (Subtype.coe_ne_coe.mpr ht10)),
         lt_of_le_of_ne t₁.2.2 (Subtype.coe_ne_coe.mpr ht11)⟩

/-- **Equivariant thick embedding lemma (`lem:cw-equivariant-embedding`)**: for a compact
smooth boundaryless Riemannian manifold `N` of dimension at least `3` and a Riemannian Galois
covering `proj : M → N`, every thickened orbital graph $K_T(\mathcal{G}_{x_0}^L)$ ($T \ge 1$,
$L > 0$) admits a vertex-equivariant $\varepsilon$-thick topological embedding into $M$ whose
edge images lie in uniform $\Lambda$-balls around their initial endpoints. -/
theorem exists_isThickEmbedding_thickeningGraph {E H M F H' N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless] [MetricSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [RiemannianBundle (fun y : M ↦ TangentSpace I y)]
    [IsContMDiffRiemannianBundle I ∞ E (fun y : M ↦ TangentSpace I y)]
    [IsRiemannianManifold I M] [CompleteSpace M]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [TopologicalSpace H']
    {J : ModelWithCorners ℝ F H'} [J.Boundaryless] [MetricSpace N] [ChartedSpace H' N]
    [IsManifold J ∞ N] [RiemannianBundle (fun x : N ↦ TangentSpace J x)]
    {proj : M → N} (hproj : IsRiemannianGaloisCovering I J proj)
    (hdimF : 3 ≤ Module.finrank ℝ F) (x₀ : M) {L : ℝ} (hL : 0 < L)
    {T : ℕ} (_hT : 1 ≤ T) :
    ∃ (ε Λ : ℝ), 0 < ε ∧ 0 < Λ ∧
      ∃ Φ : TopRealization (SimpleGraph.thickeningGraph T (deckOrbitGraph proj x₀ L)) → M,
        SimpleGraph.IsThickEmbedding _ ε Φ ∧
        (∀ (Ψ : RiemannianIsometry I I M M), proj ∘ Ψ = proj →
          ∀ (y : {y : M // proj y = proj x₀}) (hy : proj (Ψ y.1) = proj x₀) (a : Fin T),
            Φ (.vertex (⟨Ψ y.1, hy⟩, a)) = Ψ (Φ (.vertex (y, a)))) ∧
        (∀ e : (SimpleGraph.thickeningGraph T (deckOrbitGraph proj x₀ L)).edgeSet,
          ∀ p ∈ TopRealization.edgeImage e,
            dist (Φ (.vertex (SimpleGraph.edgeFst _ e))) (Φ p) ≤ Λ) := by
  classical
  let _ : PathConnectedSpace M := pathConnectedSpace_of_completeSpace (I := I) x₀
  let p₀ : N := proj x₀; let Fib := {y : M // proj y = p₀}
  let _ : Nonempty (proj ⁻¹' {p₀}) := ⟨⟨x₀, rfl⟩⟩
  let triv := (hproj.isCoveringMap p₀).toTrivialization
  let s₀ : N → M := fun z ↦ triv.toOpenPartialHomeomorph.symm (z, ⟨x₀, rfl⟩)
  have hs₀_cont : ContinuousOn s₀ triv.baseSet :=
    triv.continuousOn_symm_prodMk_left (v := ⟨x₀, rfl⟩)
  have hs₀_proj : ∀ z ∈ triv.baseSet, proj (s₀ z) = z := fun z hz ↦ triv.proj_symm_apply' hz
  have hs₀_x₀ : s₀ p₀ = x₀ := by
    have hlab : (triv x₀).2 = ⟨x₀, rfl⟩ := (hproj.isCoveringMap p₀).toTrivialization_apply
    simpa only [s₀, hlab] using triv.symm_apply_mk_proj
      (triv.mem_source.mpr (hproj.isCoveringMap p₀).mem_toTrivialization_baseSet)
  have hrad_ex : ∀ c : N, ∃ r : ℝ, 0 < r ∧ Metric.ball (extChartAt J c c) r ⊆
      (extChartAt J c).target ∩
        (extChartAt J c).symm ⁻¹' (if c = p₀ then triv.baseSet else univ) := fun c ↦
    Metric.isOpen_iff.mp ((continuousOn_extChartAt_symm (I := J) c).isOpen_inter_preimage
      (isOpen_extChartAt_target (I := J) c)
      (by split_ifs <;> [exact triv.open_baseSet; exact isOpen_univ]))
      (extChartAt J c c) ⟨mem_extChartAt_target c, by
        simpa [(extChartAt J c).left_inv (mem_extChartAt_source c)] using show c ∈
          if c = p₀ then triv.baseSet else Set.univ from by
            split_ifs with h <;>
              [exact h.symm ▸ (hproj.isCoveringMap p₀).mem_toTrivialization_baseSet; trivial]⟩
  choose rad hrad_pos hrad_sub using hrad_ex
  have hrad : ∀ c : N, 0 < rad c ∧ Metric.ball (extChartAt J c c) (rad c) ⊆
      (extChartAt J c).target := fun c ↦ ⟨hrad_pos c, (hrad_sub c).trans Set.inter_subset_left⟩
  have hball_triv : ∀ z ∈ chartBall J (rad p₀) p₀, z ∈ triv.baseSet := fun z hz ↦ by
    have hsub := (hrad_sub p₀ hz.2).2; rw [Set.mem_preimage] at hsub
    simp only [↓reduceIte] at hsub; rwa [(extChartAt J p₀).left_inv hz.1] at hsub
  have hp₀_ball : p₀ ∈ chartBall J (rad p₀) p₀ := mem_chartBall_self J (hrad p₀).1 p₀
  obtain ⟨w, hw_ball, hw_inj⟩ := exists_distinct_in_chartBall hdimF rad hrad p₀ T
  let wLift : Fin T → M := fun a ↦ s₀ (w a)
  have hwLift_proj : ∀ a, proj (wLift a) = w a := fun a ↦ hs₀_proj (w a) (hball_triv _ (hw_ball a))
  choose deckOf hdeck_proj hdeck_x₀ using fun y : Fib ↦ hproj.exists_deck_isometry y.2.symm
  have hdeck_eq : ∀ {Φ₁ Φ₂ : M → M}, Continuous Φ₁ → Continuous Φ₂ → proj ∘ Φ₁ = proj →
      proj ∘ Φ₂ = proj → ∀ z : M, Φ₁ z = Φ₂ z → ∀ u : M, Φ₁ u = Φ₂ u := fun h1 h2 hc1 hc2 z hz ↦
    congr_fun (hproj.isCoveringMap.eq_of_comp_eq h1 h2 (hc1.trans hc2.symm) z hz)
  have hdeck_comp : ∀ (Ψ : RiemannianIsometry I I M M), proj ∘ Ψ = proj →
      ∀ (y : Fib) (hy : proj (Ψ y.1) = p₀) (u : M), deckOf ⟨Ψ y.1, hy⟩ u = Ψ (deckOf y u) :=
    fun Ψ hΨ y hy ↦ hdeck_eq (deckOf _).toDiffeomorph.continuous
      (Ψ.toDiffeomorph.continuous.comp (deckOf y).toDiffeomorph.continuous)
      (hdeck_proj ⟨Ψ y.1, hy⟩) (by ext z; exact (congrFun hΨ _).trans (congrFun (hdeck_proj y) z))
      x₀ (by simp [hdeck_x₀])
  let FL : Set Fib := {y | y.1 ≠ x₀ ∧ dist x₀ y.1 ≤ L}
  have hFL_fin : FL.Finite := Set.Finite.of_finite_image
    ((finite_closedBall_inter_fiber (I := I) hproj.isCoveringMap x₀ L).subset fun z hz ↦ by
      rcases hz with ⟨y, ⟨_, hyL⟩, rfl⟩; exact ⟨mem_closedBall.mpr (by rwa [dist_comm]), y.2⟩)
    Subtype.val_injective.injOn
  let H₀ := hFL_fin.toFinset
  let Pat := {ab : Fin T × Fin T // ab.1 ≠ ab.2} ⊕ (Fin T × Fin T × H₀)
  let eqvPat := Fintype.equivFin Pat
  let liftSeg : ∀ a b : N, a ∈ chartBall J (rad p₀) p₀ → b ∈ chartBall J (rad p₀) p₀ →
      Path (s₀ a) (s₀ b) := fun a b ha hb ↦
    ⟨⟨fun t ↦ s₀ (chartSegPath J (hrad p₀).2 ha hb t), hs₀_cont.comp_continuous
      (chartSegPath J (hrad p₀).2 ha hb).continuous fun t ↦ hball_triv _ (chartSeg_mem_ball
        (hrad p₀).2 ha hb t.2)⟩, by simp [chartSegPath], by simp [chartSegPath]⟩
  let geoPath : ∀ h : H₀, Path x₀ h.1.1 := fun h ↦
    let hex := exists_riemannianExp_eq_and_norm_eq_dist
      (expDomain_eq_univ_of_completeSpace (I := I) x₀) h.1.1
    ⟨⟨fun t ↦ riemannianExp I M x₀ (t.1 • hex.choose),
      (continuousOn_riemannianExp x₀).comp_continuous (continuous_subtype_val.smul continuous_const)
        fun _ ↦ (expDomain_eq_univ_of_completeSpace (I := I) x₀).symm ▸ mem_univ _⟩,
      by simp, by simpa using hex.choose_spec.1⟩
  let rawLift : ∀ idx : Pat, Σ pq : M × M, Path pq.1 pq.2 := fun
    | Sum.inl ⟨(a, b), _⟩ => ⟨(wLift a, wLift b), liftSeg (w a) (w b) (hw_ball a) (hw_ball b)⟩
    | Sum.inr (a, b, h) => ⟨(wLift a, deckOf h.1 (wLift b)),
        ((liftSeg (w a) p₀ (hw_ball a) hp₀_ball).cast rfl hs₀_x₀.symm).trans ((geoPath h).trans
          ((((liftSeg p₀ (w b) hp₀_ball (hw_ball b)).cast hs₀_x₀.symm rfl).map
            (deckOf h.1).toDiffeomorph.continuous).cast (hdeck_x₀ h.1).symm rfl))⟩
  let srcIdx : Pat → Fin T | Sum.inl ⟨(a, _), _⟩ => a | Sum.inr (a, _, _) => a
  let dstIdx : Pat → Fin T | Sum.inl ⟨(_, b), _⟩ => b | Sum.inr (_, b, _) => b
  have hraw_proj0 : ∀ idx : Pat, proj (rawLift idx).1.1 = w (srcIdx idx) := fun
    | Sum.inl ⟨(a, _), _⟩ => hwLift_proj a | Sum.inr (a, _, _) => hwLift_proj a
  have hraw_proj1 : ∀ idx : Pat, proj (rawLift idx).1.2 = w (dstIdx idx) := fun
    | Sum.inl ⟨(_, b), _⟩ => hwLift_proj b
    | Sum.inr (_, b, h) => (congrFun (hdeck_proj h.1) (wLift b)).trans (hwLift_proj b)
  let rawBase : Fin (Fintype.card Pat) → Σ p : N × N, Path p.1 p.2 := fun i ↦
    let idx := eqvPat.symm i
    ⟨(w (srcIdx idx), w (dstIdx idx)), ((rawLift idx).2.map hproj.isCoveringMap.continuous).cast
      (hraw_proj0 idx).symm (hraw_proj1 idx).symm⟩
  obtain ⟨β_fin, hβ_hom, hβ_avoidP, _, hβ_inj, hβ_disj⟩ := exists_avoiding_paths_fin
    hdimF rad hrad (Finset.univ.image w) [] (by simp) (Fintype.card Pat) rawBase fun i ↦
    ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  let β_pat : ∀ idx : Pat, Path (w (srcIdx idx)) (w (dstIdx idx)) := fun idx ↦
    (β_fin (eqvPat idx)).cast (congrArg (fun k ↦ w (srcIdx k)) (eqvPat.symm_apply_apply idx).symm)
      (congrArg (fun k ↦ w (dstIdx k)) (eqvPat.symm_apply_apply idx).symm)
  let liftPat : ∀ idx : Pat, C(UI, M) := fun idx ↦ hproj.isCoveringMap.liftPath
    (β_pat idx).toContinuousMap (wLift (srcIdx idx)) ((β_pat idx).source.trans (hwLift_proj _).symm)
  have hlift_lifts : ∀ idx : Pat, proj ∘ liftPat idx = β_pat idx :=
    fun _ ↦ hproj.isCoveringMap.liftPath_lifts _ _ _
  have hlift_zero : ∀ idx : Pat, liftPat idx 0 = wLift (srcIdx idx) :=
    fun _ ↦ hproj.isCoveringMap.liftPath_zero _ _ _
  have hlift_one : ∀ idx : Pat, liftPat idx 1 = (rawLift idx).1.2 := fun idx ↦ by
    have h0 : (rawBase (eqvPat idx)).2.toContinuousMap 0 = proj (wLift (srcIdx idx)) := by
      simp [rawBase, srcIdx, hwLift_proj]
    have h_hom : (β_pat idx).toContinuousMap.HomotopicRel
        (rawBase (eqvPat idx)).2.toContinuousMap {0, 1} := by
      rw [show (β_pat idx).toContinuousMap = (β_fin (eqvPat idx)).toContinuousMap from by ext; rfl]
      exact ⟨(hβ_hom (eqvPat idx)).some⟩
    have h1 := hproj.isCoveringMap.liftPath_apply_one_eq_of_homotopicRel h_hom
      (wLift (srcIdx idx)) ((β_pat idx).source.trans (hwLift_proj _).symm) h0
    have hraw_eq : hproj.isCoveringMap.liftPath (rawBase (eqvPat idx)).2.toContinuousMap
        (wLift (srcIdx idx)) h0 = (rawLift idx).2.toContinuousMap :=
      ((hproj.isCoveringMap.eq_liftPath_iff' (γ := (rawBase (eqvPat idx)).2.toContinuousMap)
        (e := wLift (srcIdx idx)) h0).mpr ⟨by ext t; dsimp only [rawBase]
                                              rw [eqvPat.symm_apply_apply]; rfl,
          by rcases idx with ⟨⟨_, _⟩, _⟩ | ⟨_, _, _⟩ <;> exact Path.source _⟩).symm
    rw [h1, hraw_eq]; exact (rawLift idx).2.target
  let K := SimpleGraph.thickeningGraph T (deckOrbitGraph proj x₀ L)
  let eF := SimpleGraph.edgeFst K; let eS := SimpleGraph.edgeSnd K
  let hAdj := SimpleGraph.edgeFst_adj_edgeSnd K
  let Φ_V : Fib × Fin T → M := fun v ↦ deckOf v.1 (wLift v.2)
  have hΦV_inj : Function.Injective Φ_V := fun u v heq ↦ by
    have hp := congrArg proj heq; dsimp only [Φ_V] at hp
    rw [← Function.comp_apply (f := proj), hdeck_proj, hwLift_proj,
      ← Function.comp_apply (f := proj), hdeck_proj, hwLift_proj] at hp
    have h2 : u.2 = v.2 := hw_inj hp
    exact Prod.ext (Subtype.ext (by
      rw [← hdeck_x₀ u.1, ← hdeck_x₀ v.1]
      exact hdeck_eq (deckOf u.1).toDiffeomorph.continuous (deckOf v.1).toDiffeomorph.continuous
        (hdeck_proj u.1) (hdeck_proj v.1) (wLift u.2)
        (heq.trans (congrArg (fun a ↦ deckOf v.1 (wLift a)) h2.symm)) x₀)) h2
  have hfib_symm : ∀ u v : Fib, proj ((deckOf u).symm v.1) = p₀ := fun u v ↦ by
    have h := congrFun (hdeck_proj u) ((deckOf u).symm v.1)
    simp only [Function.comp_apply, (deckOf u).apply_symm_apply] at h; exact h.symm.trans v.2
  have hdeck_mul : ∀ (u v : Fib) (z : M),
      deckOf u (deckOf ⟨(deckOf u).symm v.1, hfib_symm u v⟩ z) = deckOf v z := fun u v ↦
    hdeck_eq ((deckOf u).toDiffeomorph.continuous.comp
        (deckOf ⟨(deckOf u).symm v.1, hfib_symm u v⟩).toDiffeomorph.continuous)
      (deckOf v).toDiffeomorph.continuous
      (by ext z; exact (congrFun (hdeck_proj u) _).trans (congrFun (hdeck_proj _) z))
      (hdeck_proj v) x₀ (by simp [hdeck_x₀])
  let patOfAdj : ∀ u v : Fib × Fin T, K.Adj u v → Pat := fun u v hadj ↦
    if hu : u.1 = v.1 then Sum.inl ⟨(u.2, v.2), hadj.elim (fun h ↦ h.2)
      fun h ↦ absurd hu ((deckOrbitGraph proj x₀ L).ne_of_adj h)⟩
    else let h_pt : Fib := ⟨(deckOf u.1).symm v.1.1, hfib_symm u.1 v.1⟩
      Sum.inr (u.2, v.2, ⟨h_pt, hFL_fin.mem_toFinset.mpr ⟨fun h0 ↦ hu <| Subtype.ext <| by
          simpa only [h_pt, (deckOf u.1).apply_symm_apply, hdeck_x₀] using
            (congrArg (deckOf u.1) h0).symm, by
          have hdist : dist u.1.1 v.1.1 ≤ L := hadj.elim (fun h ↦ absurd h.1 hu) (·.2)
          rwa [← (IsometryClass.isometry (deckOf u.1).symm).dist_eq, ← hdeck_x₀ u.1,
            (deckOf u.1).symm_apply_apply] at hdist⟩⟩)
  let dirArc : ∀ u v : Fib × Fin T, K.Adj u v → UI → M :=
    fun u v hadj t ↦ deckOf u.1 (liftPat (patOfAdj u v hadj) t)
  have hdir_zero : ∀ u v hadj, dirArc u v hadj 0 = Φ_V u := fun u v hadj ↦ by
    dsimp only [dirArc, patOfAdj]; split_ifs <;> simp [hlift_zero, srcIdx, Φ_V]
  have hdir_one : ∀ u v hadj, dirArc u v hadj 1 = Φ_V v := fun u v hadj ↦ by
    dsimp only [dirArc, patOfAdj]; split_ifs with hu
    · simp [hlift_one, rawLift, hu, Φ_V]
    · simp only [hlift_one, rawLift]; exact hdeck_mul u.1 v.1 (wLift v.2)
  have hdir_proj : ∀ u v hadj (t : UI), proj (dirArc u v hadj t) = β_pat (patOfAdj u v hadj) t :=
    fun u v hadj t ↦ by dsimp only [dirArc]; rw [← Function.comp_apply (f := proj), hdeck_proj,
      ← Function.comp_apply (f := proj), hlift_lifts]
  let Φ : TopRealization K → M := TopRealization.lift Φ_V
    (fun e t ↦ dirArc (eF e) (eS e) (hAdj e) t)
    (fun e ↦ hdir_zero _ _ (hAdj e)) (fun e ↦ hdir_one _ _ (hAdj e))
  have hΦ_cont := TopRealization.continuous_lift Φ_V _
    (fun e ↦ hdir_zero _ _ (hAdj e)) (fun e ↦ hdir_one _ _ (hAdj e))
    (fun e ↦ (deckOf _).toDiffeomorph.continuous.comp
      (liftPat (patOfAdj (eF e) (eS e) (hAdj e))).continuous)
  have hΦ_vertex : ∀ v, Φ (.vertex v) = Φ_V v := TopRealization.lift_vertex _ _ _ _
  have hΦ_edgeMap : ∀ e t, Φ (.edgeMap e t) = dirArc (eF e) (eS e) (hAdj e) t :=
    TopRealization.lift_edgeMap _ _ _ _
  have hΦ_inj : Function.Injective Φ := fun x₁ x₂ heq ↦ by
    rcases TopRealization.eq_vertex_or_edgeMap_Ioo x₁ with ⟨u₁, rfl⟩ | ⟨e₁, t₁, ht₁, rfl⟩ <;>
      rcases TopRealization.eq_vertex_or_edgeMap_Ioo x₂ with ⟨u₂, rfl⟩ | ⟨e₂, t₂, ht₂, rfl⟩
    · rw [hΦ_vertex, hΦ_vertex] at heq; exact congrArg TopRealization.vertex (hΦV_inj heq)
    · exfalso; rw [hΦ_vertex, hΦ_edgeMap] at heq; have hp := congrArg proj heq
      dsimp only [Φ_V] at hp; rw [← Function.comp_apply (f := proj), hdeck_proj, hwLift_proj,
        hdir_proj _ _ (hAdj e₂)] at hp; dsimp only [β_pat] at hp; rw [Path.cast_coe] at hp
      exact hβ_avoidP _ t₂ ht₂ (by rw [← hp]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _))
    · exfalso; rw [hΦ_edgeMap, hΦ_vertex] at heq; have hp := congrArg proj heq
      dsimp only [Φ_V] at hp; rw [hdir_proj _ _ (hAdj e₁), ← Function.comp_apply (f := proj),
        hdeck_proj, hwLift_proj] at hp; dsimp only [β_pat] at hp; rw [Path.cast_coe] at hp
      exact hβ_avoidP _ t₁ ht₁ (by rw [hp]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _))
    · rw [hΦ_edgeMap, hΦ_edgeMap] at heq
      let pr₁ := patOfAdj _ _ (hAdj e₁); let pr₂ := patOfAdj _ _ (hAdj e₂)
      have hp : β_fin (eqvPat pr₁) t₁ = β_fin (eqvPat pr₂) t₂ := by
        have h1 := congrArg proj heq; rwa [hdir_proj _ _ (hAdj e₁), hdir_proj _ _ (hAdj e₂)] at h1
      have hidx : pr₁ = pr₂ := by_contra fun hne ↦
        hβ_disj (eqvPat pr₁) (eqvPat pr₂) (eqvPat.injective.ne hne) t₁ t₂ ht₁ ht₂ hp
      have ht_eq : t₁ = t₂ := hβ_inj (eqvPat pr₁) ht₁ ht₂ (hp.trans (by rw [hidx]))
      have hγ_eq : (deckOf (eF e₁).1 ∘ liftPat pr₁) = (deckOf (eF e₂).1 ∘ liftPat pr₁) :=
        hproj.isCoveringMap.eq_of_comp_eq
          ((IsometryClass.isometry (deckOf (eF e₁).1)).continuous.comp (liftPat pr₁).continuous)
          ((IsometryClass.isometry (deckOf (eF e₂).1)).continuous.comp (liftPat pr₁).continuous)
          (by ext s; change (proj ∘ deckOf (eF e₁).1) (liftPat pr₁ s) =
                (proj ∘ deckOf (eF e₂).1) (liftPat pr₁ s); rw [hdeck_proj, hdeck_proj])
          t₁ (heq.trans (by change deckOf (eF e₂).1 (liftPat pr₂ t₂) = _; rw [← hidx, ht_eq]; rfl))
      have hf_eq : eF e₁ = eF e₂ := hΦV_inj <| by
        have h0 := congrFun hγ_eq 0
        rw [Function.comp_apply, Function.comp_apply, show deckOf (eF e₁).1 (liftPat pr₁ 0) =
          dirArc (eF e₁) (eS e₁) (hAdj e₁) 0 from rfl, hdir_zero _ _ (hAdj e₁), hidx] at h0
        exact h0.trans (hdir_zero _ _ (hAdj e₂))
      have hs_eq : eS e₁ = eS e₂ := hΦV_inj <| by
        have h1 := congrFun hγ_eq 1
        rw [Function.comp_apply, Function.comp_apply, show deckOf (eF e₁).1 (liftPat pr₁ 1) =
          dirArc (eF e₁) (eS e₁) (hAdj e₁) 1 from rfl, hdir_one _ _ (hAdj e₁), hidx] at h1
        exact h1.trans (hdir_one _ _ (hAdj e₂))
      have he_eq : e₁ = e₂ := Subtype.ext <| by
        dsimp only [eF, eS] at hf_eq hs_eq
        rw [← SimpleGraph.mk_edgeFst_edgeSnd K e₁, ← SimpleGraph.mk_edgeFst_edgeSnd K e₂,
          hf_eq, hs_eq]
      subst he_eq; subst ht_eq; rfl
  let Λ : ℝ := 1 + ((Finset.univ : Finset Pat).sup fun idx ↦
    ⟨Metric.diam (Set.range (liftPat idx)), Metric.diam_nonneg⟩ : ℝ≥0)
  have hΛ_pos : 0 < Λ := by positivity
  have hΛ_lift : ∀ idx (t : UI), dist (wLift (srcIdx idx)) (liftPat idx t) ≤ Λ := fun idx t ↦ by
    rw [← hlift_zero idx]
    have hd := Metric.dist_le_diam_of_mem
      (isCompact_range (liftPat idx).continuous).isBounded ⟨0, rfl⟩ ⟨t, rfl⟩
    have hs : Metric.diam (Set.range (liftPat idx)) ≤ ((Finset.univ : Finset Pat).sup fun i ↦
        ⟨Metric.diam (Set.range (liftPat i)), Metric.diam_nonneg⟩ : ℝ≥0) := by
      exact_mod_cast Finset.le_sup (f := fun i : Pat ↦
        (⟨Metric.diam (Set.range (liftPat i)), Metric.diam_nonneg⟩ : ℝ≥0)) (Finset.mem_univ idx)
    linarith
  have hΛ_edge : ∀ (e : K.edgeSet) (p : TopRealization K), p ∈ TopRealization.edgeImage e →
      dist (Φ (.vertex (eF e))) (Φ p) ≤ Λ := by
    rintro e _ ⟨t, rfl⟩; rw [hΦ_vertex, hΦ_edgeMap, ← hdir_zero (eF e) (eS e) (hAdj e)]
    dsimp only [dirArc]; rw [(IsometryClass.isometry (deckOf (eF e).1)).dist_eq, hlift_zero]
    exact hΛ_lift _ t
  let Bv : ℝ := ((Finset.univ : Finset (Fin T)).sup fun a ↦ ⟨dist x₀ (wLift a), dist_nonneg⟩ : ℝ≥0)
  have hBv_le : ∀ a : Fin T, dist x₀ (wLift a) ≤ Bv := fun a ↦ by
    exact_mod_cast Finset.le_sup (f := fun b : Fin T ↦ (⟨dist x₀ (wLift b), dist_nonneg⟩ : ℝ≥0))
      (Finset.mem_univ a)
  have hΦ_closed : IsClosedMap Φ := fun C hC ↦ IsSeqClosed.isClosed fun seq z hseq hzu ↦ by
    choose x hx_mem hx_eq using hseq
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hzu 1 zero_lt_one
    let R : ℝ := max 1 ((Finset.range (N₀ + 1)).sup fun k ↦ ⟨dist z (seq k), dist_nonneg⟩ : ℝ≥0)
    have hR : ∀ n, dist z (seq n) ≤ R := fun n ↦ by
      by_cases hn : n < N₀
      · have hle : dist z (seq n) ≤ ((Finset.range (N₀ + 1)).sup fun k ↦
            ⟨dist z (seq k), dist_nonneg⟩ : ℝ≥0) := by
          exact_mod_cast Finset.le_sup (f := fun k ↦ (⟨dist z (seq k), dist_nonneg⟩ : ℝ≥0))
            (Finset.mem_range.mpr (by omega))
        exact hle.trans (le_max_right _ _)
      · have h1 := (hN₀ n (not_lt.mp hn)).le; rw [dist_comm] at h1; exact h1.trans (le_max_left _ _)
    have hF_fin := finite_closedBall_inter_fiber (I := I) hproj.isCoveringMap x₀
      (R + Bv + Λ + L + dist x₀ z)
    let F_V : Finset (Fib × Fin T) := hF_fin.toFinset.subtype (fun z ↦ proj z = p₀) ×ˢ Finset.univ
    let K_sub : Set (TopRealization K) := (⋃ v ∈ F_V, {TopRealization.vertex v}) ∪ (⋃ u ∈ F_V,
      ⋃ v ∈ F_V, ⋃ (hadj : K.Adj u v), TopRealization.edgeImage ⟨s(u, v), K.mem_edgeSet.mpr hadj⟩)
    have hK_cpt : IsCompact K_sub := (F_V.isCompact_biUnion fun _ _ ↦ isCompact_singleton).union
      (F_V.isCompact_biUnion fun u _ ↦ F_V.isCompact_biUnion fun v _ ↦ by
        by_cases hadj : K.Adj u v
        · simp only [hadj, Set.iUnion_true]
          exact isCompact_range (TopRealization.continuous_edgeMap _)
        · simp [hadj])
    have hx_sub : ∀ n, x n ∈ C ∩ K_sub := fun n ↦ ⟨hx_mem n, by
      have hdist_v : ∀ u : Fib × Fin T, dist u.1.1 (Φ (.vertex u)) ≤ Bv := fun u ↦ by
        rw [hΦ_vertex, show Φ_V u = (deckOf u.1) (wLift u.2) from rfl, ← hdeck_x₀ u.1,
          (IsometryClass.isometry (deckOf u.1)).dist_eq]; exact hBv_le u.2
      have hmem_FB : ∀ u : Fib × Fin T, dist u.1.1 (seq n) ≤ Bv + Λ + L → u ∈ F_V := fun u hu ↦
        Finset.mem_product.mpr ⟨Finset.mem_subtype.mpr (hF_fin.mem_toFinset.mpr ⟨mem_closedBall.mpr
          (by rw [dist_comm]; have t1 := dist_triangle u.1.1 (seq n) z
              rw [dist_comm (seq n) z] at t1; have t2 := dist_triangle u.1.1 z x₀
              rw [dist_comm u.1.1 x₀, dist_comm z x₀] at t2; linarith [hR n]),
          u.1.2⟩), Finset.mem_univ _⟩
      rcases TopRealization.eq_vertex_or_edgeMap_Ioo (x n) with ⟨v, hv⟩ | ⟨e, t, _, he⟩
      · refine Or.inl (Set.mem_biUnion (hmem_FB v ?_) (by rw [hv]; exact Set.mem_singleton _))
        rw [← hx_eq n, hv]; exact (hdist_v v).trans (by linarith [hΛ_pos, hL])
      · refine Or.inr (Set.mem_biUnion (hmem_FB (eF e) ?_)
          (Set.mem_biUnion (hmem_FB (eS e) ?_) (Set.mem_iUnion.mpr ⟨hAdj e, ?_⟩)))
        · have h2 := hΛ_edge e (x n) (he ▸ ⟨t, rfl⟩); rw [hx_eq n] at h2
          linarith [dist_triangle (eF e).1.1 (Φ (.vertex (eF e))) (seq n), hdist_v (eF e), hL]
        · have hL_e : dist (eS e).1.1 (eF e).1.1 ≤ L := (hAdj e).elim
            (fun h ↦ by rw [h.1, dist_self]; exact hL.le) fun h ↦ by rw [dist_comm]; exact h.2
          have h3 := hΛ_edge e (x n) (he ▸ ⟨t, rfl⟩); rw [hx_eq n] at h3
          linarith [dist_triangle (eS e).1.1 (eF e).1.1 (seq n),
            dist_triangle (eF e).1.1 (Φ (.vertex (eF e))) (seq n), hdist_v (eF e)]
        · rw [show (⟨s(eF e, eS e), K.mem_edgeSet.mpr (hAdj e)⟩ : K.edgeSet) = e from
            Subtype.ext (SimpleGraph.mk_edgeFst_edgeSnd K e), he]; exact ⟨t, rfl⟩⟩
    obtain ⟨x₀', hx₀', rfl⟩ := ((hK_cpt.inter_left hC).image hΦ_cont).isClosed.mem_of_tendsto hzu
      (Eventually.of_forall fun n ↦ ⟨x n, hx_sub n, hx_eq n⟩)
    exact ⟨x₀', hx₀'.1, rfl⟩
  have hΦ_emb : Topology.IsEmbedding Φ :=
    (Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap
      hΦ_cont hΦ_inj hΦ_closed).isEmbedding
  let Piece := Fin T ⊕ Pat
  let pieceAnchor : Piece → Set M := fun
    | Sum.inl a => {wLift a} | Sum.inr idx => Set.range (liftPat idx)
  have hpiece_cpt : ∀ p : Piece, IsCompact (pieceAnchor p) := fun
    | Sum.inl _ => isCompact_singleton | Sum.inr idx => isCompact_range (liftPat idx).continuous
  have hpiece_ne : ∀ p : Piece, (pieceAnchor p).Nonempty := fun
    | Sum.inl a => ⟨wLift a, rfl⟩ | Sum.inr idx => ⟨liftPat idx 0, 0, rfl⟩
  let R_anc : ℝ := Bv + Λ + 1
  have hpiece_bd : ∀ p : Piece, ∀ z ∈ pieceAnchor p, dist x₀ z ≤ R_anc := fun p z hz ↦ by
    rcases p with a | idx
    · rw [mem_singleton_iff.mp hz]; linarith [hBv_le a, hΛ_pos]
    · rcases hz with ⟨t, rfl⟩
      linarith [dist_triangle x₀ (wLift (srcIdx idx)) (liftPat idx t),
        hBv_le (srcIdx idx), hΛ_lift idx t]
  have hFN_fin := finite_closedBall_inter_fiber (I := I) hproj.isCoveringMap x₀ (2 * R_anc + 1)
  let F_near : Finset Fib := hFN_fin.toFinset.subtype (fun z ↦ proj z = p₀)
  let Triple := Piece × Fib × Piece
  let DisjTriples : Finset Triple := (Finset.univ ×ˢ (F_near ×ˢ Finset.univ)).filter fun τ ↦
    Disjoint (pieceAnchor τ.1) (deckOf τ.2.1 '' pieceAnchor τ.2.2)
  have hδ_ex : ∀ τ ∈ DisjTriples, ∃ δ : ℝ, 0 < δ ∧
      ∀ a ∈ pieceAnchor τ.1, ∀ b ∈ deckOf τ.2.1 '' pieceAnchor τ.2.2, δ ≤ dist a b := fun τ hτ ↦
    disjoint_isCompact_exists_pos_dist (hpiece_cpt τ.1)
      ((hpiece_cpt τ.2.2).image (deckOf τ.2.1).toDiffeomorph.continuous) (hpiece_ne τ.1)
      ((hpiece_ne τ.2.2).image _) (Finset.mem_filter.mp hτ).2
  let δ_fn : Triple → ℝ := fun τ ↦ if hτ : τ ∈ DisjTriples then (hδ_ex τ hτ).choose else 1
  let ε : ℝ := if hne : DisjTriples.Nonempty then min 1 (DisjTriples.inf' hne δ_fn) else 1
  have hε_pos : 0 < ε := by
    dsimp only [ε]; split_ifs with hne
    · exact lt_min zero_lt_one ((Finset.lt_inf'_iff hne).mpr fun τ hτ ↦ by
        simp only [δ_fn, hτ, ↓reduceDIte]; exact (hδ_ex τ hτ).choose_spec.1)
    · exact zero_lt_one
  have hsep : ∀ (y₁ y₂ : Fib) (p₁ p₂ : Piece),
      Disjoint (deckOf y₁ '' pieceAnchor p₁) (deckOf y₂ '' pieceAnchor p₂) →
      ∀ a ∈ pieceAnchor p₁, ∀ b ∈ pieceAnchor p₂, ε ≤ dist (deckOf y₁ a) (deckOf y₂ b) :=
    fun y₁ y₂ p₁ p₂ hdisj a ha b hb ↦ by
      let y' : Fib := ⟨(deckOf y₁).symm y₂.1, hfib_symm y₁ y₂⟩
      have hdeck_eq_symm : ∀ z : M, (deckOf y₁).symm (deckOf y₂ z) = deckOf y' z := fun z ↦
        (deckOf y₁).toDiffeomorph.injective <| by
          change (deckOf y₁) ((deckOf y₁).symm (deckOf y₂ z)) = (deckOf y₁) (deckOf y' z)
          rw [(deckOf y₁).apply_symm_apply]; exact (hdeck_mul y₁ y₂ z).symm
      rw [← (IsometryClass.isometry (deckOf y₁).symm).dist_eq,
        (deckOf y₁).symm_apply_apply, hdeck_eq_symm]
      by_cases hy' : dist x₀ y'.1 ≤ 2 * R_anc + 1
      · have hτ : (p₁, y', p₂) ∈ DisjTriples := Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_product.mpr
            ⟨Finset.mem_subtype.mpr (hFN_fin.mem_toFinset.mpr
              ⟨mem_closedBall.mpr (by rwa [dist_comm]), y'.2⟩), Finset.mem_univ _⟩⟩,
            Set.disjoint_iff_forall_ne.mpr fun a' ha' c ⟨b', hb', hbc⟩ heq ↦
              hdisj.ne_of_mem ⟨a', ha', rfl⟩ ⟨b', hb', rfl⟩ (by
                rw [← hbc, ← hdeck_eq_symm] at heq
                simpa only [(deckOf y₁).apply_symm_apply] using congrArg (deckOf y₁) heq)⟩
        have hle := (hδ_ex _ hτ).choose_spec.2 a ha (deckOf y' b) ⟨b, hb, rfl⟩
        have hδ_ge : ε ≤ δ_fn (p₁, y', p₂) := by
          dsimp only [ε]; split_ifs with hne
          · exact (min_le_right _ _).trans (Finset.inf'_le δ_fn hτ)
          · exact absurd ⟨_, hτ⟩ hne
        simp only [δ_fn, hτ, ↓reduceDIte] at hδ_ge; linarith
      · have hgt : 2 * R_anc + 1 < dist x₀ y'.1 := lt_of_not_ge hy'; have ha_bd := hpiece_bd p₁ a ha
        have hb_bd : dist y'.1 (deckOf y' b) ≤ R_anc := by
          rw [← hdeck_x₀ y', (IsometryClass.isometry (deckOf y')).dist_eq]; exact hpiece_bd p₂ b hb
        have htri := dist_triangle x₀ (deckOf y' b) y'.1; rw [dist_comm (deckOf y' b) y'.1] at htri
        have hε1 : ε ≤ 1 := by dsimp only [ε]; split_ifs <;> [exact min_le_left _ _; exact le_rfl]
        linarith [dist_triangle x₀ a (deckOf y' b)]
  refine ⟨ε, Λ, hε_pos, hΛ_pos, Φ, ⟨hΦ_emb, fun u v huv ↦ ?_, fun e t v hv ↦ ?_,
    fun e₁ e₂ t₁ t₂ hdisj ↦ ?_⟩, fun Ψ hΨ y hy a ↦ ?_, hΛ_edge⟩
  · refine hsep u.1 v.1 (Sum.inl u.2) (Sum.inl v.2) (Set.disjoint_iff_forall_ne.mpr ?_)
      (wLift u.2) rfl (wLift v.2) rfl
    rintro _ ⟨_, rfl, rfl⟩ _ ⟨_, rfl, rfl⟩ heq; exact huv (hΦV_inj heq)
  · let pr := patOfAdj _ _ (hAdj e)
    refine hsep (eF e).1 v.1 (Sum.inr pr) (Sum.inl v.2) (Set.disjoint_iff_forall_ne.mpr ?_)
      (liftPat pr t) ⟨_, rfl⟩ (wLift v.2) rfl
    rintro _ ⟨_, ⟨s, rfl⟩, rfl⟩ _ ⟨_, rfl, rfl⟩ heq
    exact edgeMap_ne_vertex_of_notMem e s v hv (hΦ_inj (by rw [hΦ_edgeMap, hΦ_vertex]; exact heq))
  · let pr₁ := patOfAdj _ _ (hAdj e₁); let pr₂ := patOfAdj _ _ (hAdj e₂)
    refine hsep (eF e₁).1 (eF e₂).1 (Sum.inr pr₁) (Sum.inr pr₂)
      (Set.disjoint_iff_forall_ne.mpr ?_) (liftPat pr₁ t₁) ⟨_, rfl⟩ (liftPat pr₂ t₂) ⟨_, rfl⟩
    rintro _ ⟨_, ⟨s₁, rfl⟩, rfl⟩ _ ⟨_, ⟨s₂, rfl⟩, rfl⟩ heq
    exact edgeMap_ne_edgeMap_of_disjoint e₁ e₂ s₁ s₂ hdisj
      (hΦ_inj (by rw [hΦ_edgeMap, hΦ_edgeMap]; exact heq))
  · rw [hΦ_vertex, hΦ_vertex]; exact hdeck_comp Ψ hΨ y hy (wLift a)

end EquivariantEmbedding

end TauCeti.Manifold

end
