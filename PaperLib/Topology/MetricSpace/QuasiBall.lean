/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import TauCeti.Topology.MetricSpace.Length

/-!
# The Quasi-Ball Property, Lens Diameter Bound, and Bounded Eccentricity

This module develops Chatterji–Niblo's quasi-ball property
(`Metric.HasQuasiBallPropertyWith` and `Metric.HasQuasiBallProperty`), proves Chatterji–Niblo's
lens diameter bound ($6\delta$) for tangent ball intersections in geodesic spaces, introduces set
eccentricity (`Metric.setEccentricity`) together with the bounded eccentricity property
(`Metric.HasBoundedEccentricityWith` and `Metric.HasBoundedEccentricity`) and Wenger's affine
generalization (`Metric.HasWengerBoundedEccentricityWith` and
`Metric.HasWengerBoundedEccentricity`), and exhibits positive and negative geodesic witnesses on
$\mathbb{R}$ and the Euclidean plane $\mathbb{R}^2$.

## Main definitions

- `Metric.HasQuasiBallPropertyWith`, `Metric.HasQuasiBallProperty`:
  the $\delta$-quasi-ball property asserting that every nonempty intersection of two closed balls is
  within extended Hausdorff distance $\delta$ of some closed ball, and its existential form.
- `Metric.setEccentricity`:
  extended eccentricity of a subset of a pseudometric space.
- `Metric.HasBoundedEccentricityWith`, `Metric.HasBoundedEccentricity`:
  $\delta$-bounded eccentricity and bounded eccentricity for pairwise closed-ball intersections.
- `Metric.HasWengerBoundedEccentricityWith`, `Metric.HasWengerBoundedEccentricity`:
  Wenger's $(\lambda, \delta)$-bounded eccentricity property and its existential form.

## Main results

- `Metric.hasQuasiBallPropertyWith_iff_infDist`:
  point-to-set infimum distance characterization of the $\delta$-quasi-ball property in arbitrary
  pseudometric spaces.
- `Metric.HasQuasiBallPropertyWith.dist_le_add_sub_half_dist_add`,
  `Metric.HasQuasiBallPropertyWith.diam_inter_closedBall_le_of_dist_eq_add`:
  Chatterji–Niblo's two-ball distance inequality and lens diameter bound ($6\delta$) for tangent
  closed balls in geodesic spaces.
- `Metric.setEccentricity_empty`, `Metric.setEccentricity_le_ofReal_iff`,
  `Metric.hasBoundedEccentricity_iff_setEccentricity_le`:
  characterization of bounded eccentricity in terms of uniform bounds on `setEccentricity`.
- `Metric.HasBoundedEccentricityWith.hasWengerBoundedEccentricityWith`,
  `Metric.HasBoundedEccentricity.hasWengerBoundedEccentricity`:
  implication from bounded eccentricity to Wenger bounded eccentricity.
- `Metric.hasQuasiBallPropertyWith_real_zero`, `Metric.Real.instHasQuasiBallProperty`,
  `Metric.hasBoundedEccentricityWith_real_zero`, `Metric.Real.instHasBoundedEccentricity`,
  `Metric.Real.instHasWengerBoundedEccentricity`,
  `Metric.not_hasQuasiBallPropertyWith_euclidean_fin_two`,
  `Metric.not_hasQuasiBallProperty_euclidean_fin_two`:
  exact $0$-quasi-ball and $0$-bounded-eccentricity witnesses on $\mathbb{R}$ and failure of the
  quasi-ball property on the Euclidean plane $\mathbb{R}^2$.

## References

- M. R. Bridson and A. Haefliger, *Metric Spaces of Non-Positive Curvature*, Grundlehren der
  mathematischen Wissenschaften **319**, Springer, Berlin, 1999,
  doi:10.1007/978-3-662-12494-9, ISBN 978-3-540-64324-1.
- I. Chatterji and G. Niblo, *From wall spaces to CAT(0) cube complexes*, Internat. J. Algebra
  Comput. **15** (2005), no. 5–6, 875–885, doi:10.1142/s0218196705002669.

## Tags

quasi-ball property, Gromov hyperbolicity, geodesic space, bounded eccentricity, Hausdorff distance
-/

public section

namespace Metric

open TauCeti Set

open scoped ENNReal NNReal

section QuasiBallDefs

/-- A pseudometric space $X$ has the *$\delta$-quasi-ball property* (for $\delta \in \mathbb{R}$) if
$\delta \ge 0$ and every nonempty intersection of two closed balls in $X$ lies within Hausdorff
extended distance $\mathrm{ENNReal.ofReal}(\delta)$ of some closed ball in $X$. -/
@[expose]
def HasQuasiBallPropertyWith (δ : ℝ) (X : Type*) [PseudoMetricSpace X] : Prop :=
  0 ≤ δ ∧ ∀ (x y : X) (r s : ℝ), 0 ≤ r → 0 ≤ s →
    (Metric.closedBall x r ∩ Metric.closedBall y s).Nonempty →
    ∃ (c : X) (t : ℝ), 0 ≤ t ∧
      Metric.hausdorffEDist (Metric.closedBall x r ∩ Metric.closedBall y s)
        (Metric.closedBall c t) ≤ ENNReal.ofReal δ

/-- Explicit equational unfolding of `Metric.HasQuasiBallPropertyWith`. -/
lemma hasQuasiBallPropertyWith_def (δ : ℝ) (X : Type*) [PseudoMetricSpace X] :
    HasQuasiBallPropertyWith δ X =
      (0 ≤ δ ∧ ∀ (x y : X) (r s : ℝ), 0 ≤ r → 0 ≤ s →
        (Metric.closedBall x r ∩ Metric.closedBall y s).Nonempty →
        ∃ (c : X) (t : ℝ), 0 ≤ t ∧
          Metric.hausdorffEDist (Metric.closedBall x r ∩ Metric.closedBall y s)
            (Metric.closedBall c t) ≤ ENNReal.ofReal δ) :=
  rfl

/-- Logical characterization of `Metric.HasQuasiBallPropertyWith`. -/
lemma hasQuasiBallPropertyWith_iff {δ : ℝ} {X : Type*} [PseudoMetricSpace X] :
    HasQuasiBallPropertyWith δ X ↔
      0 ≤ δ ∧ ∀ (x y : X) (r s : ℝ), 0 ≤ r → 0 ≤ s →
        (Metric.closedBall x r ∩ Metric.closedBall y s).Nonempty →
        ∃ (c : X) (t : ℝ), 0 ≤ t ∧
          Metric.hausdorffEDist (Metric.closedBall x r ∩ Metric.closedBall y s)
            (Metric.closedBall c t) ≤ ENNReal.ofReal δ :=
  Iff.rfl

/-- A pseudometric space $X$ has the *quasi-ball property* if it has the $\delta$-quasi-ball
property for some $\delta \in \mathbb{R}$. -/
class HasQuasiBallProperty (X : Type*) [PseudoMetricSpace X] : Prop where
  /-- Existence of a quasi-ball constant $\delta \in \mathbb{R}$ for $X$. -/
  exists_hasQuasiBallPropertyWith : ∃ δ : ℝ, HasQuasiBallPropertyWith δ X

/-- A pseudometric space $X$ satisfies `Metric.HasQuasiBallProperty` if and only if it satisfies
`Metric.HasQuasiBallPropertyWith δ X` for some $\delta \in \mathbb{R}$. -/
lemma hasQuasiBallProperty_iff (X : Type*) [PseudoMetricSpace X] :
    HasQuasiBallProperty X ↔ ∃ δ : ℝ, HasQuasiBallPropertyWith δ X :=
  ⟨fun h ↦ h.exists_hasQuasiBallPropertyWith, fun h ↦ ⟨h⟩⟩

/-- The constant $\delta$ of a $\delta$-quasi-ball space is nonnegative. -/
lemma HasQuasiBallPropertyWith.nonneg {δ : ℝ} {X : Type*} [PseudoMetricSpace X]
    (h : HasQuasiBallPropertyWith δ X) : 0 ≤ δ :=
  h.1

/-- Monotonicity of `Metric.HasQuasiBallPropertyWith` in the constant $\delta$. -/
lemma HasQuasiBallPropertyWith.mono {δ₁ δ₂ : ℝ} {X : Type*} [PseudoMetricSpace X]
    (hδ : δ₁ ≤ δ₂) (h : HasQuasiBallPropertyWith δ₁ X) : HasQuasiBallPropertyWith δ₂ X := by
  refine ⟨h.nonneg.trans hδ, fun x y r s hr hs hne ↦ ?_⟩
  obtain ⟨c, t, ht, hH⟩ := h.2 x y r s hr hs hne
  exact ⟨c, t, ht, hH.trans (ENNReal.ofReal_le_ofReal hδ)⟩

/-- Every pseudometric space with the $\delta$-quasi-ball property has the quasi-ball property. -/
lemma HasQuasiBallPropertyWith.hasQuasiBallProperty {δ : ℝ} {X : Type*} [PseudoMetricSpace X]
    (h : HasQuasiBallPropertyWith δ X) : HasQuasiBallProperty X :=
  ⟨⟨δ, h⟩⟩

/-- Point-to-set infimum distance characterization of the $\delta$-quasi-ball property in an
arbitrary pseudometric space: `hausdorffEDist A B ≤ ENNReal.ofReal δ` is equivalent to every point
of each nonempty set having `Metric.infDist` at most $\delta$ to the other set. -/
theorem hasQuasiBallPropertyWith_iff_infDist {δ : ℝ} {X : Type*} [PseudoMetricSpace X] :
    HasQuasiBallPropertyWith δ X ↔
      0 ≤ δ ∧ ∀ (x y : X) (r s : ℝ), 0 ≤ r → 0 ≤ s →
        (Metric.closedBall x r ∩ Metric.closedBall y s).Nonempty →
        ∃ (c : X) (t : ℝ), 0 ≤ t ∧
          (∀ u ∈ Metric.closedBall x r ∩ Metric.closedBall y s,
            Metric.infDist u (Metric.closedBall c t) ≤ δ) ∧
          (∀ v ∈ Metric.closedBall c t,
            Metric.infDist v (Metric.closedBall x r ∩ Metric.closedBall y s) ≤ δ) := by
  rw [hasQuasiBallPropertyWith_iff]
  refine and_congr_right fun hδ ↦ ⟨fun h x y r s hr hs hne ↦ ?_, fun h x y r s hr hs hne ↦ ?_⟩
  · obtain ⟨c, t, ht, hH⟩ := h x y r s hr hs hne
    have hB : (Metric.closedBall c t).Nonempty := ⟨c, Metric.mem_closedBall_self ht⟩
    refine ⟨c, t, ht, fun u hu ↦ ?_, fun v hv ↦ ?_⟩
    · exact ENNReal.toReal_le_of_le_ofReal hδ
        ((Metric.infEDist_le_hausdorffEDist_of_mem hu).trans hH)
    · rw [Metric.hausdorffEDist_comm] at hH
      exact ENNReal.toReal_le_of_le_ofReal hδ
        ((Metric.infEDist_le_hausdorffEDist_of_mem hv).trans hH)
  · obtain ⟨c, t, ht, h1, h2⟩ := h x y r s hr hs hne
    have hB : (Metric.closedBall c t).Nonempty := ⟨c, Metric.mem_closedBall_self ht⟩
    refine ⟨c, t, ht, Metric.hausdorffEDist_le_of_infEDist (fun u hu ↦ ?_) (fun v hv ↦ ?_)⟩
    · rw [← ENNReal.ofReal_toReal (Metric.infEDist_ne_top hB)]
      exact ENNReal.ofReal_le_ofReal (h1 u hu)
    · rw [← ENNReal.ofReal_toReal (Metric.infEDist_ne_top hne)]
      exact ENNReal.ofReal_le_ofReal (h2 v hv)

end QuasiBallDefs

section ChatterjiNiblo

private lemma exists_mem_closedBall_dist_lt_of_hausdorffEDist_le {X : Type*} [PseudoMetricSpace X]
    {A B : Set X} {δ ε : ℝ} (hδ : 0 ≤ δ) (hε : 0 < ε) (hB : B.Nonempty)
    (hH : Metric.hausdorffEDist A B ≤ ENNReal.ofReal δ) {u : X} (hu : u ∈ A) :
    ∃ v ∈ B, dist u v < δ + ε := by
  have hinf : Metric.infDist u B ≤ δ :=
    ENNReal.toReal_le_of_le_ofReal hδ ((Metric.infEDist_le_hausdorffEDist_of_mem hu).trans hH)
  exact (Metric.infDist_lt_iff hB).mp (hinf.trans_lt (lt_add_of_pos_right δ hε))

/-- In a geodesic space with the $\delta$-quasi-ball property, if two points $p, q$ lie in the
intersection of closed balls $\overline{B}(u, r_1) \cap \overline{B}(v, r_2)$ with
$r_1, r_2 \ge 0$, then $d(u, v) \le r_1 + r_2 - d(p, q)/2 + 3\delta$. -/
theorem HasQuasiBallPropertyWith.dist_le_add_sub_half_dist_add {δ : ℝ} {X : Type*}
    [PseudoMetricSpace X] [IsGeodesicSpace X] (h : HasQuasiBallPropertyWith δ X)
    {u v p q : X} {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂)
    (hp₁ : p ∈ Metric.closedBall u r₁) (hp₂ : p ∈ Metric.closedBall v r₂)
    (hq₁ : q ∈ Metric.closedBall u r₁) (hq₂ : q ∈ Metric.closedBall v r₂) :
    dist u v ≤ r₁ + r₂ - dist p q / 2 + 3 * δ := by
  -- Step 1: Approximate the nonempty lens `A` by a closed ball `B = closedBall c t`.
  let A : Set X := Metric.closedBall u r₁ ∩ Metric.closedBall v r₂
  have hne : A.Nonempty := ⟨p, hp₁, hp₂⟩
  obtain ⟨c, t, ht, hH⟩ := h.2 u v r₁ r₂ hr₁ hr₂ hne
  let B : Set X := Metric.closedBall c t
  have hB : B.Nonempty := ⟨c, Metric.mem_closedBall_self ht⟩
  have hcB : c ∈ B := Metric.mem_closedBall_self ht
  have hH' : Metric.hausdorffEDist B A ≤ ENNReal.ofReal δ := by
    simpa only [Metric.hausdorffEDist_comm] using hH
  -- Step 2: Lower-bound the radius `t` via `dist p q` and upper-bound `dist u c`.
  have ht_ge : dist p q / 2 - δ ≤ t := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨vp, hvp, hdvp⟩ :=
      exists_mem_closedBall_dist_lt_of_hausdorffEDist_le h.nonneg hε hB hH ⟨hp₁, hp₂⟩
    obtain ⟨vq, hvq, hdvq⟩ :=
      exists_mem_closedBall_dist_lt_of_hausdorffEDist_le h.nonneg hε hB hH ⟨hq₁, hq₂⟩
    rw [Metric.mem_closedBall] at hvp hvq
    have htri : dist p q ≤ dist p vp + dist vp c + dist c vq + dist vq q := by
      linarith [dist_triangle4 p vp c q, dist_triangle c vq q]
    rw [dist_comm c vq, dist_comm vq q] at htri
    linarith
  have huc : dist u c ≤ r₁ + δ := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨wc, hwc, hdwc⟩ :=
      exists_mem_closedBall_dist_lt_of_hausdorffEDist_le h.nonneg hε hne hH' hcB
    have hwu : dist u wc ≤ r₁ := by
      rw [dist_comm]
      exact Metric.mem_closedBall.mp hwc.1
    linarith [dist_triangle u wc c, dist_comm c wc]
  -- Step 3: Split on whether `t ≤ d(c, u)`, interpolating along a geodesic segment if so.
  rcases le_or_gt t (dist c u) with htle | htgt
  · obtain ⟨γ, hγ⟩ := IsGeodesicSpace.exists_isGeodesicSegment c u
    set s : ℝ := if dist c u = 0 then 0 else t / dist c u
    have hs : s ∈ Icc (0 : ℝ) 1 := by
      dsimp only [s]
      split_ifs with h0
      · exact ⟨le_rfl, zero_le_one⟩
      · have hpos : 0 < dist c u := lt_of_le_of_ne dist_nonneg (Ne.symm h0)
        exact ⟨div_nonneg ht hpos.le, (div_le_one hpos).2 htle⟩
    have hcs : dist c (γ s) = t := by
      rw [hγ.dist_source_apply hs]
      dsimp only [s]
      split_ifs with h0
      · linarith
      · exact div_mul_cancel₀ t h0
    have hsu : dist (γ s) u = dist c u - t := by
      rw [hγ.dist_apply_target hs, sub_mul, one_mul, ← hγ.dist_source_apply hs, hcs]
    have hγsB : γ s ∈ B := Metric.mem_closedBall.mpr (by rw [dist_comm, hcs])
    have hvs : dist v (γ s) ≤ r₂ + δ := by
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨ws, hws, hdws⟩ :=
        exists_mem_closedBall_dist_lt_of_hausdorffEDist_le h.nonneg hε hne hH' hγsB
      have hwv : dist v ws ≤ r₂ := by
        rw [dist_comm]
        exact Metric.mem_closedBall.mp hws.2
      linarith [dist_triangle v ws (γ s), dist_comm (γ s) ws]
    have hus : dist u (γ s) = dist u c - t := by
      rw [dist_comm u (γ s), dist_comm u c, hsu]
    linarith [dist_triangle u (γ s) v, dist_comm (γ s) v]
  · have huB : u ∈ B := Metric.mem_closedBall.mpr (by rw [dist_comm]; exact htgt.le)
    have huv : dist u v ≤ r₂ + δ := by
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨wu, hwu, hdwu⟩ :=
        exists_mem_closedBall_dist_lt_of_hausdorffEDist_le h.nonneg hε hne hH' huB
      have hwv : dist v wu ≤ r₂ := by
        rw [dist_comm]
        exact Metric.mem_closedBall.mp hwu.2
      linarith [dist_triangle v wu u, dist_comm u wu, dist_comm u v]
    have hpq_le : dist p q ≤ 2 * r₁ := by
      have hpu : dist p u ≤ r₁ := Metric.mem_closedBall.mp hp₁
      have hqu : dist q u ≤ r₁ := Metric.mem_closedBall.mp hq₁
      linarith [dist_triangle p u q, dist_comm u q]
    linarith [h.nonneg]

/-- **Chatterji–Niblo Lens Diameter Lemma**: in a geodesic space with the $\delta$-quasi-ball
property, if $d(x, y) = r_1 + r_2$ with $r_1, r_2 \ge 0$, then any two points in
$\overline{B}(x, r_1) \cap \overline{B}(y, r_2)$ are at distance at most $6\delta$. -/
theorem HasQuasiBallPropertyWith.diam_inter_closedBall_le_of_dist_eq_add {δ : ℝ} {X : Type*}
    [PseudoMetricSpace X] [IsGeodesicSpace X] (h : HasQuasiBallPropertyWith δ X)
    {x y p q : X} {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) (hxy : dist x y = r₁ + r₂)
    (hp : p ∈ Metric.closedBall x r₁ ∩ Metric.closedBall y r₂)
    (hq : q ∈ Metric.closedBall x r₁ ∩ Metric.closedBall y r₂) :
    dist p q ≤ 6 * δ := by
  have h2 := h.dist_le_add_sub_half_dist_add hr₁ hr₂ hp.1 hp.2 hq.1 hq.2
  linarith

end ChatterjiNiblo

section EccentricityAndWenger

/-- The *eccentricity* of a subset $S$ of a pseudometric space $X$ is $0$ if $S = \emptyset$, and
otherwise the infimum in $[0, \infty]$ of all $\delta \in \mathbb{R}_{\ge 0}$ for which there exist
centers $c, c' \in X$ and radius $R \ge 0$ with
$\overline{B}(c, R) \subseteq S \subseteq \overline{B}(c', R + \delta)$. -/
@[expose]
noncomputable def setEccentricity {X : Type*} [PseudoMetricSpace X] (S : Set X) : ℝ≥0∞ :=
  if S = ∅ then 0
  else ⨅ (δ : ℝ≥0) (_ : ∃ (c c' : X) (R : ℝ),
    0 ≤ R ∧ S ⊆ Metric.closedBall c' (R + δ) ∧ Metric.closedBall c R ⊆ S), (δ : ℝ≥0∞)

/-- The eccentricity of the empty set is $0$. -/
@[simp]
theorem setEccentricity_empty {X : Type*} [PseudoMetricSpace X] :
    setEccentricity (∅ : Set X) = 0 := by
  simp [setEccentricity]

/-- Characterization of `Metric.setEccentricity S ≤ ENNReal.ofReal δ` for a nonempty subset $S$ and
$\delta \ge 0$ in terms of arbitrarily tight nested closed balls $\overline{B}(c, R) \subseteq S
\subseteq \overline{B}(c', R + \delta + \varepsilon)$. -/
theorem setEccentricity_le_ofReal_iff {X : Type*} [PseudoMetricSpace X] {S : Set X}
    (hS : S.Nonempty) {δ : ℝ} (hδ : 0 ≤ δ) :
    setEccentricity S ≤ ENNReal.ofReal δ ↔
      ∀ ε > 0, ∃ (c c' : X) (R : ℝ), 0 ≤ R ∧
        Metric.closedBall c R ⊆ S ∧ S ⊆ Metric.closedBall c' (R + δ + ε) := by
  rw [setEccentricity]
  split_ifs with h_empty
  · exact absurd h_empty hS.ne_empty
  constructor
  · intro hle ε hε
    have hlt : (⨅ (d : ℝ≥0) (_ : ∃ (c c' : X) (R : ℝ),
        0 ≤ R ∧ S ⊆ Metric.closedBall c' (R + d) ∧ Metric.closedBall c R ⊆ S), (d : ℝ≥0∞)) <
        ENNReal.ofReal (δ + ε) :=
      hle.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (lt_add_of_pos_right δ hε))
    simp only [iInf_lt_iff, exists_prop] at hlt
    obtain ⟨d, ⟨c, c', R, hR, hsub_outer, hsub_inner⟩, hd_lt⟩ := hlt
    have hd_real : (d : ℝ) < δ + ε := by
      have hd_eq : (d : ℝ≥0∞) = ENNReal.ofReal (d : ℝ) := (ENNReal.ofReal_coe_nnreal).symm
      rw [hd_eq, ENNReal.ofReal_lt_ofReal_iff (by linarith)] at hd_lt
      exact hd_lt
    refine ⟨c, c', R, hR, hsub_inner, hsub_outer.trans ?_⟩
    exact Metric.closedBall_subset_closedBall (by linarith)
  · intro hex
    refine ENNReal.le_of_forall_pos_le_add fun ε₀ hε₀ _ ↦ ?_
    obtain ⟨c, c', R, hR, hsub_inner, hsub_outer⟩ := hex (ε₀ : ℝ) (NNReal.coe_pos.mpr hε₀)
    let d : ℝ≥0 := ⟨δ, hδ⟩ + ε₀
    have hd_val : (d : ℝ) = δ + (ε₀ : ℝ) := rfl
    have hP : ∃ (c₀ c₀' : X) (R₀ : ℝ),
        0 ≤ R₀ ∧ S ⊆ Metric.closedBall c₀' (R₀ + d) ∧ Metric.closedBall c₀ R₀ ⊆ S :=
      ⟨c, c', R, hR, by rwa [hd_val, ← add_assoc], hsub_inner⟩
    have hle_d : (⨅ (d₀ : ℝ≥0) (_ : ∃ (c₀ c₀' : X) (R₀ : ℝ),
        0 ≤ R₀ ∧ S ⊆ Metric.closedBall c₀' (R₀ + d₀) ∧ Metric.closedBall c₀ R₀ ⊆ S),
        (d₀ : ℝ≥0∞)) ≤ (d : ℝ≥0∞) :=
      iInf₂_le d hP
    have hd_enn : (d : ℝ≥0∞) = ENNReal.ofReal δ + (ε₀ : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_coe_nnreal, hd_val,
        ENNReal.ofReal_add hδ (NNReal.coe_nonneg ε₀), ENNReal.ofReal_coe_nnreal]
    exact hle_d.trans_eq hd_enn

/-- A pseudometric space $X$ has *$\delta$-bounded eccentricity* (for $\delta \in \mathbb{R}$) if
$\delta \ge 0$ and every nonempty intersection of two closed balls in $X$ sandwiches between two
closed balls of radii $R$ and $R + \delta$ for some $R \ge 0$. -/
@[expose]
def HasBoundedEccentricityWith (δ : ℝ) (X : Type*) [PseudoMetricSpace X] : Prop :=
  0 ≤ δ ∧ ∀ (x y : X) (r s : ℝ), 0 ≤ r → 0 ≤ s →
    (Metric.closedBall x r ∩ Metric.closedBall y s).Nonempty →
    ∃ (c c' : X) (R : ℝ), 0 ≤ R ∧
      Metric.closedBall c R ⊆ Metric.closedBall x r ∩ Metric.closedBall y s ∧
      Metric.closedBall x r ∩ Metric.closedBall y s ⊆ Metric.closedBall c' (R + δ)

/-- Explicit equational unfolding of `Metric.HasBoundedEccentricityWith`. -/
lemma hasBoundedEccentricityWith_def (δ : ℝ) (X : Type*) [PseudoMetricSpace X] :
    HasBoundedEccentricityWith δ X =
      (0 ≤ δ ∧ ∀ (x y : X) (r s : ℝ), 0 ≤ r → 0 ≤ s →
        (Metric.closedBall x r ∩ Metric.closedBall y s).Nonempty →
        ∃ (c c' : X) (R : ℝ), 0 ≤ R ∧
          Metric.closedBall c R ⊆ Metric.closedBall x r ∩ Metric.closedBall y s ∧
          Metric.closedBall x r ∩ Metric.closedBall y s ⊆ Metric.closedBall c' (R + δ)) :=
  rfl

/-- Logical characterization of `Metric.HasBoundedEccentricityWith`. -/
lemma hasBoundedEccentricityWith_iff {δ : ℝ} {X : Type*} [PseudoMetricSpace X] :
    HasBoundedEccentricityWith δ X ↔
      0 ≤ δ ∧ ∀ (x y : X) (r s : ℝ), 0 ≤ r → 0 ≤ s →
        (Metric.closedBall x r ∩ Metric.closedBall y s).Nonempty →
        ∃ (c c' : X) (R : ℝ), 0 ≤ R ∧
          Metric.closedBall c R ⊆ Metric.closedBall x r ∩ Metric.closedBall y s ∧
          Metric.closedBall x r ∩ Metric.closedBall y s ⊆ Metric.closedBall c' (R + δ) :=
  Iff.rfl

/-- A pseudometric space $X$ has *bounded eccentricity* if it has $\delta$-bounded eccentricity for
some $\delta \in \mathbb{R}$. -/
class HasBoundedEccentricity (X : Type*) [PseudoMetricSpace X] : Prop where
  /-- Existence of a bounded-eccentricity constant $\delta \in \mathbb{R}$ for $X$. -/
  exists_hasBoundedEccentricityWith : ∃ δ : ℝ, HasBoundedEccentricityWith δ X

/-- A pseudometric space $X$ satisfies `Metric.HasBoundedEccentricity` if and only if it satisfies
`Metric.HasBoundedEccentricityWith δ X` for some $\delta \in \mathbb{R}$. -/
lemma hasBoundedEccentricity_iff (X : Type*) [PseudoMetricSpace X] :
    HasBoundedEccentricity X ↔ ∃ δ : ℝ, HasBoundedEccentricityWith δ X :=
  ⟨fun h ↦ h.exists_hasBoundedEccentricityWith, fun h ↦ ⟨h⟩⟩

/-- The constant $\delta$ of a $\delta$-bounded-eccentricity space is nonnegative. -/
lemma HasBoundedEccentricityWith.nonneg {δ : ℝ} {X : Type*} [PseudoMetricSpace X]
    (h : HasBoundedEccentricityWith δ X) : 0 ≤ δ :=
  h.1

/-- Monotonicity of `Metric.HasBoundedEccentricityWith` in the constant $\delta$. -/
lemma HasBoundedEccentricityWith.mono {δ₁ δ₂ : ℝ} {X : Type*} [PseudoMetricSpace X]
    (hδ : δ₁ ≤ δ₂) (h : HasBoundedEccentricityWith δ₁ X) : HasBoundedEccentricityWith δ₂ X := by
  refine ⟨h.nonneg.trans hδ, fun x y r s hr hs hne ↦ ?_⟩
  obtain ⟨c, c', R, hR, hsub_in, hsub_out⟩ := h.2 x y r s hr hs hne
  exact ⟨c, c', R, hR, hsub_in, hsub_out.trans (Metric.closedBall_subset_closedBall (by linarith))⟩

/-- Every pseudometric space with $\delta$-bounded eccentricity has bounded eccentricity. -/
lemma HasBoundedEccentricityWith.hasBoundedEccentricity {δ : ℝ} {X : Type*}
    [PseudoMetricSpace X] (h : HasBoundedEccentricityWith δ X) : HasBoundedEccentricity X :=
  ⟨⟨δ, h⟩⟩

/-- Equivalence between `Metric.HasBoundedEccentricity X` and a uniform finite upper bound on
`Metric.setEccentricity` for all pairwise intersections of closed balls. -/
theorem hasBoundedEccentricity_iff_setEccentricity_le (X : Type*) [PseudoMetricSpace X] :
    HasBoundedEccentricity X ↔
      ∃ δ : ℝ, 0 ≤ δ ∧ ∀ (x y : X) (r s : ℝ), 0 ≤ r → 0 ≤ s →
        setEccentricity (Metric.closedBall x r ∩ Metric.closedBall y s) ≤ ENNReal.ofReal δ := by
  rw [hasBoundedEccentricity_iff]
  constructor
  · rintro ⟨δ, hδ, h⟩
    refine ⟨δ, hδ, fun x y r s hr hs ↦ ?_⟩
    rcases (Metric.closedBall x r ∩ Metric.closedBall y s).eq_empty_or_nonempty with hemp | hne
    · rw [hemp, setEccentricity_empty]
      exact bot_le
    · rw [setEccentricity_le_ofReal_iff hne hδ]
      intro ε hε
      obtain ⟨c, c', R, hR, hsub_in, hsub_out⟩ := h x y r s hr hs hne
      refine ⟨c, c', R, hR, hsub_in, hsub_out.trans ?_⟩
      exact Metric.closedBall_subset_closedBall (by linarith)
  · rintro ⟨δ, hδ, h⟩
    refine ⟨δ + 1, by linarith, fun x y r s hr hs hne ↦ ?_⟩
    have hle := h x y r s hr hs
    rw [setEccentricity_le_ofReal_iff hne hδ] at hle
    obtain ⟨c, c', R, hR, hsub_in, hsub_out⟩ := hle 1 zero_lt_one
    exact ⟨c, c', R, hR, hsub_in, by rwa [← add_assoc]⟩

/-- A pseudometric space $X$ has *Wenger $(\lambda, \delta)$-bounded eccentricity* (for
$\lambda > 0$ and $\delta > 0$) if every nonempty intersection of two closed balls in $X$
sandwiches between two closed balls of radii $R$ and $\lambda R + \delta$ for some $R \ge 0$. -/
@[expose]
def HasWengerBoundedEccentricityWith (lam δ : ℝ) (X : Type*) [PseudoMetricSpace X] : Prop :=
  0 < lam ∧ 0 < δ ∧ ∀ (x y : X) (r s : ℝ), 0 ≤ r → 0 ≤ s →
    (Metric.closedBall x r ∩ Metric.closedBall y s).Nonempty →
    ∃ (z z' : X) (R : ℝ), 0 ≤ R ∧
      Metric.closedBall z R ⊆ Metric.closedBall x r ∩ Metric.closedBall y s ∧
      Metric.closedBall x r ∩ Metric.closedBall y s ⊆ Metric.closedBall z' (lam * R + δ)

/-- Explicit equational unfolding of `Metric.HasWengerBoundedEccentricityWith`. -/
lemma hasWengerBoundedEccentricityWith_def (lam δ : ℝ) (X : Type*) [PseudoMetricSpace X] :
    HasWengerBoundedEccentricityWith lam δ X =
      (0 < lam ∧ 0 < δ ∧ ∀ (x y : X) (r s : ℝ), 0 ≤ r → 0 ≤ s →
        (Metric.closedBall x r ∩ Metric.closedBall y s).Nonempty →
        ∃ (z z' : X) (R : ℝ), 0 ≤ R ∧
          Metric.closedBall z R ⊆ Metric.closedBall x r ∩ Metric.closedBall y s ∧
          Metric.closedBall x r ∩ Metric.closedBall y s ⊆ Metric.closedBall z' (lam * R + δ)) :=
  rfl

/-- Logical characterization of `Metric.HasWengerBoundedEccentricityWith`. -/
lemma hasWengerBoundedEccentricityWith_iff {lam δ : ℝ} {X : Type*} [PseudoMetricSpace X] :
    HasWengerBoundedEccentricityWith lam δ X ↔
      0 < lam ∧ 0 < δ ∧ ∀ (x y : X) (r s : ℝ), 0 ≤ r → 0 ≤ s →
        (Metric.closedBall x r ∩ Metric.closedBall y s).Nonempty →
        ∃ (z z' : X) (R : ℝ), 0 ≤ R ∧
          Metric.closedBall z R ⊆ Metric.closedBall x r ∩ Metric.closedBall y s ∧
          Metric.closedBall x r ∩ Metric.closedBall y s ⊆ Metric.closedBall z' (lam * R + δ) :=
  Iff.rfl

/-- A pseudometric space $X$ has *Wenger bounded eccentricity* if it has Wenger
$(\lambda, \delta)$-bounded eccentricity for some $\lambda > 0$ and $\delta > 0$. -/
class HasWengerBoundedEccentricity (X : Type*) [PseudoMetricSpace X] : Prop where
  /-- Existence of Wenger eccentricity constants $\lambda, \delta > 0$ for $X$. -/
  exists_hasWengerBoundedEccentricityWith :
    ∃ lam δ : ℝ, HasWengerBoundedEccentricityWith lam δ X

/-- A pseudometric space $X$ satisfies `Metric.HasWengerBoundedEccentricity` if and only if it
satisfies `Metric.HasWengerBoundedEccentricityWith lam δ X` for some
$\lambda, \delta \in \mathbb{R}$. -/
lemma hasWengerBoundedEccentricity_iff (X : Type*) [PseudoMetricSpace X] :
    HasWengerBoundedEccentricity X ↔ ∃ lam δ : ℝ, HasWengerBoundedEccentricityWith lam δ X :=
  ⟨fun h ↦ h.exists_hasWengerBoundedEccentricityWith, fun h ↦ ⟨h⟩⟩

/-- Positivity of the multiplicative constant $\lambda$ in
`Metric.HasWengerBoundedEccentricityWith`. -/
lemma HasWengerBoundedEccentricityWith.lam_pos {lam δ : ℝ} {X : Type*} [PseudoMetricSpace X]
    (h : HasWengerBoundedEccentricityWith lam δ X) : 0 < lam :=
  h.1

/-- Positivity of the additive constant $\delta$ in `Metric.HasWengerBoundedEccentricityWith`. -/
lemma HasWengerBoundedEccentricityWith.delta_pos {lam δ : ℝ} {X : Type*} [PseudoMetricSpace X]
    (h : HasWengerBoundedEccentricityWith lam δ X) : 0 < δ :=
  h.2.1

/-- Monotonicity of `Metric.HasWengerBoundedEccentricityWith` in both $\lambda$ and $\delta$. -/
lemma HasWengerBoundedEccentricityWith.mono {lam₁ lam₂ δ₁ δ₂ : ℝ} {X : Type*}
    [PseudoMetricSpace X] (hlam : lam₁ ≤ lam₂) (hδ : δ₁ ≤ δ₂)
    (h : HasWengerBoundedEccentricityWith lam₁ δ₁ X) :
    HasWengerBoundedEccentricityWith lam₂ δ₂ X := by
  refine ⟨h.lam_pos.trans_le hlam, h.delta_pos.trans_le hδ, fun x y r s hr hs hne ↦ ?_⟩
  obtain ⟨z, z', R, hR, hsub_in, hsub_out⟩ := h.2.2 x y r s hr hs hne
  refine ⟨z, z', R, hR, hsub_in, hsub_out.trans (Metric.closedBall_subset_closedBall ?_)⟩
  nlinarith

/-- Every pseudometric space with Wenger $(\lambda, \delta)$-bounded eccentricity has Wenger bounded
eccentricity. -/
lemma HasWengerBoundedEccentricityWith.hasWengerBoundedEccentricity {lam δ : ℝ} {X : Type*}
    [PseudoMetricSpace X] (h : HasWengerBoundedEccentricityWith lam δ X) :
    HasWengerBoundedEccentricity X :=
  ⟨⟨lam, δ, h⟩⟩

/-- Quantitative upgrade from $\delta$-bounded eccentricity to Wenger $(1, \delta + 1)$-bounded
eccentricity. -/
theorem HasBoundedEccentricityWith.hasWengerBoundedEccentricityWith {δ : ℝ} {X : Type*}
    [PseudoMetricSpace X] (h : HasBoundedEccentricityWith δ X) :
    HasWengerBoundedEccentricityWith 1 (δ + 1) X := by
  refine ⟨zero_lt_one, by linarith [h.nonneg], fun x y r s hr hs hne ↦ ?_⟩
  obtain ⟨c, c', R, hR, hsub_in, hsub_out⟩ := h.2 x y r s hr hs hne
  refine ⟨c, c', R, hR, hsub_in, hsub_out.trans (Metric.closedBall_subset_closedBall ?_)⟩
  linarith

/-- Every pseudometric space with bounded eccentricity has Wenger bounded eccentricity. -/
theorem HasBoundedEccentricity.hasWengerBoundedEccentricity {X : Type*} [PseudoMetricSpace X]
    [HasBoundedEccentricity X] : HasWengerBoundedEccentricity X := by
  obtain ⟨δ, hδ⟩ := ‹HasBoundedEccentricity X›.exists_hasBoundedEccentricityWith
  exact hδ.hasWengerBoundedEccentricityWith.hasWengerBoundedEccentricity

end EccentricityAndWenger

section Witnesses

private lemma inter_closedBall_real_eq {x y r s : ℝ}
    (hne : (Metric.closedBall x r ∩ Metric.closedBall y s).Nonempty) :
    Metric.closedBall x r ∩ Metric.closedBall y s =
      Metric.closedBall ((max (x - r) (y - s) + min (x + r) (y + s)) / 2)
        ((min (x + r) (y + s) - max (x - r) (y - s)) / 2) ∧
    0 ≤ (min (x + r) (y + s) - max (x - r) (y - s)) / 2 := by
  obtain ⟨u, hux, huy⟩ := hne
  rw [Real.closedBall_eq_Icc] at hux huy
  have hab : max (x - r) (y - s) ≤ min (x + r) (y + s) :=
    max_le (le_min (hux.1.trans hux.2) (hux.1.trans huy.2))
      (le_min (huy.1.trans hux.2) (huy.1.trans huy.2))
  have hrad : 0 ≤ (min (x + r) (y + s) - max (x - r) (y - s)) / 2 := by linarith
  refine ⟨?_, hrad⟩
  ext z
  simp only [Set.mem_inter_iff, Metric.mem_closedBall, Real.dist_eq, abs_le]
  constructor
  · rintro ⟨⟨hzx₁, hzx₂⟩, ⟨hzy₁, hzy₂⟩⟩
    have hmax : max (x - r) (y - s) ≤ z := max_le (by linarith) (by linarith)
    have hmin : z ≤ min (x + r) (y + s) := le_min (by linarith) (by linarith)
    constructor <;> linarith
  · rintro ⟨hz₁, hz₂⟩
    have hmax : max (x - r) (y - s) ≤ z := by linarith
    have hmin : z ≤ min (x + r) (y + s) := by linarith
    have h1 := max_le_iff.mp hmax
    have h2 := le_min_iff.mp hmin
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- The real line $\mathbb{R}$ satisfies the $0$-quasi-ball property. -/
theorem hasQuasiBallPropertyWith_real_zero : HasQuasiBallPropertyWith 0 ℝ := by
  refine ⟨le_rfl, fun x y r s _ _ hne ↦ ?_⟩
  obtain ⟨heq, hrad⟩ := inter_closedBall_real_eq hne
  refine ⟨(max (x - r) (y - s) + min (x + r) (y + s)) / 2,
    (min (x + r) (y + s) - max (x - r) (y - s)) / 2, hrad, ?_⟩
  rw [heq, Metric.hausdorffEDist_self]
  exact bot_le

/-- The real line $\mathbb{R}$ has the quasi-ball property. -/
instance Real.instHasQuasiBallProperty : HasQuasiBallProperty ℝ :=
  hasQuasiBallPropertyWith_real_zero.hasQuasiBallProperty

/-- The real line $\mathbb{R}$ has $0$-bounded eccentricity. -/
theorem hasBoundedEccentricityWith_real_zero : HasBoundedEccentricityWith 0 ℝ := by
  refine ⟨le_rfl, fun x y r s _ _ hne ↦ ?_⟩
  obtain ⟨heq, hrad⟩ := inter_closedBall_real_eq hne
  set c := (max (x - r) (y - s) + min (x + r) (y + s)) / 2
  set R := (min (x + r) (y + s) - max (x - r) (y - s)) / 2
  refine ⟨c, c, R, hrad, heq.symm.subset, ?_⟩
  rw [add_zero]
  exact heq.subset

/-- The real line $\mathbb{R}$ has bounded eccentricity. -/
instance Real.instHasBoundedEccentricity : HasBoundedEccentricity ℝ :=
  hasBoundedEccentricityWith_real_zero.hasBoundedEccentricity

/-- The real line $\mathbb{R}$ has Wenger bounded eccentricity. -/
instance Real.instHasWengerBoundedEccentricity : HasWengerBoundedEccentricity ℝ :=
  HasBoundedEccentricity.hasWengerBoundedEccentricity

private lemma dist_toLp_fin_two (a₁ b₁ a₂ b₂ : ℝ) :
    dist (WithLp.toLp 2 ![a₁, b₁] : EuclideanSpace ℝ (Fin 2))
      (WithLp.toLp 2 ![a₂, b₂]) = √((a₁ - a₂) ^ 2 + (b₁ - b₂) ^ 2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Real.dist_eq,
    sq_abs]

/-- For every $\delta \in \mathbb{R}$, the Euclidean plane `EuclideanSpace ℝ (Fin 2)` fails to
satisfy the $\delta$-quasi-ball property. -/
theorem not_hasQuasiBallPropertyWith_euclidean_fin_two (δ : ℝ) :
    ¬ HasQuasiBallPropertyWith δ (EuclideanSpace ℝ (Fin 2)) := by
  intro h
  have hδ : 0 ≤ δ := h.nonneg
  -- Step 1: Construct a tall vertical lens `A` of radius `R + 1` around `(0, 0)` and `(2R, 0)`.
  let R : ℝ := 2 * (δ + 1) ^ 2 + 1
  have hRpos : 0 < R := by
    dsimp [R]
    positivity
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 0]
  let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2 * R, 0]
  let A : Set (EuclideanSpace ℝ (Fin 2)) :=
    Metric.closedBall x (R + 1) ∩ Metric.closedBall y (R + 1)
  let m : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![R, 0]
  have hmA : m ∈ A := by
    refine ⟨Metric.mem_closedBall.mpr ?_, Metric.mem_closedBall.mpr ?_⟩
    · rw [dist_toLp_fin_two, show (R - 0) ^ 2 + (0 - 0) ^ 2 = R ^ 2 by ring,
        Real.sqrt_sq hRpos.le]
      linarith
    · rw [dist_toLp_fin_two, show (R - 2 * R) ^ 2 + (0 - 0) ^ 2 = R ^ 2 by ring,
        Real.sqrt_sq hRpos.le]
      linarith
  let hgt : ℝ := √(2 * R + 1)
  have hhgt_sq : hgt ^ 2 = 2 * R + 1 := Real.sq_sqrt (by linarith)
  let pTop : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![R, hgt]
  let pBot : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![R, -hgt]
  have hpTopA : pTop ∈ A := by
    refine ⟨Metric.mem_closedBall.mpr ?_, Metric.mem_closedBall.mpr ?_⟩
    · rw [dist_toLp_fin_two,
        show (R - 0) ^ 2 + (hgt - 0) ^ 2 = (R + 1) ^ 2 by linarith [hhgt_sq],
        Real.sqrt_sq (by linarith)]
    · rw [dist_toLp_fin_two,
        show (R - 2 * R) ^ 2 + (hgt - 0) ^ 2 = (R + 1) ^ 2 by linarith [hhgt_sq],
        Real.sqrt_sq (by linarith)]
  have hpBotA : pBot ∈ A := by
    refine ⟨Metric.mem_closedBall.mpr ?_, Metric.mem_closedBall.mpr ?_⟩
    · rw [dist_toLp_fin_two,
        show (R - 0) ^ 2 + (-hgt - 0) ^ 2 = (R + 1) ^ 2 by linarith [hhgt_sq],
        Real.sqrt_sq (by linarith)]
    · rw [dist_toLp_fin_two,
        show (R - 2 * R) ^ 2 + (-hgt - 0) ^ 2 = (R + 1) ^ 2 by linarith [hhgt_sq],
        Real.sqrt_sq (by linarith)]
  -- Step 2: Approximate `A` by a closed ball `B = closedBall c t` and lower-bound `t`.
  obtain ⟨c, t, ht, hH⟩ := h.2 x y (R + 1) (R + 1) (by linarith) (by linarith) ⟨m, hmA⟩
  let B : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall c t
  have hB : B.Nonempty := ⟨c, Metric.mem_closedBall_self ht⟩
  have hH' : Metric.hausdorffEDist B A ≤ ENNReal.ofReal δ := by
    simpa only [Metric.hausdorffEDist_comm] using hH
  have ht_ge : hgt - δ ≤ t := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨v₁, hv₁, hd₁⟩ :=
      exists_mem_closedBall_dist_lt_of_hausdorffEDist_le hδ (half_pos hε) hB hH hpTopA
    obtain ⟨v₂, hv₂, hd₂⟩ :=
      exists_mem_closedBall_dist_lt_of_hausdorffEDist_le hδ (half_pos hε) hB hH hpBotA
    rw [Metric.mem_closedBall] at hv₁ hv₂
    have hdist_tb : dist pTop pBot = 2 * hgt := by
      rw [dist_toLp_fin_two,
        show (R - R) ^ 2 + (hgt - -hgt) ^ 2 = (2 * hgt) ^ 2 by ring,
        Real.sqrt_sq (by positivity)]
    have htri : dist pTop pBot ≤ dist pTop v₁ + dist v₁ c + dist c v₂ + dist v₂ pBot := by
      linarith [dist_triangle4 pTop v₁ c pBot, dist_triangle c v₂ pBot]
    rw [dist_comm c v₂, dist_comm v₂ pBot] at htri
    linarith
  -- Step 3: Upper-bound `t` using horizontal antipodal points `uL`, `uR ∈ B`.
  let c₀ : ℝ := c 0
  let c₁ : ℝ := c 1
  have hc_eq : WithLp.toLp 2 ![c₀, c₁] = c := by
    ext i
    fin_cases i <;> rfl
  let uL : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![c₀ - t, c₁]
  let uR : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![c₀ + t, c₁]
  have huLB : uL ∈ B := by
    rw [Metric.mem_closedBall, ← hc_eq, dist_toLp_fin_two,
      show (c₀ - t - c₀) ^ 2 + (c₁ - c₁) ^ 2 = t ^ 2 by ring, Real.sqrt_sq ht]
  have huRB : uR ∈ B := by
    rw [Metric.mem_closedBall, ← hc_eq, dist_toLp_fin_two,
      show (c₀ + t - c₀) ^ 2 + (c₁ - c₁) ^ 2 = t ^ 2 by ring, Real.sqrt_sq ht]
  have ht_left : t ≤ c₀ - R + 1 + δ := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨wL, hwL, hdwL⟩ :=
      exists_mem_closedBall_dist_lt_of_hausdorffEDist_le hδ hε ⟨m, hmA⟩ hH' huLB
    have hwy : dist y wL ≤ R + 1 := by
      rw [dist_comm]
      exact Metric.mem_closedBall.mp hwL.2
    have hcoord : 2 * R - (c₀ - t) ≤ dist y uL := by
      rw [dist_toLp_fin_two]
      have hsq : (2 * R - (c₀ - t)) ^ 2 ≤ (2 * R - (c₀ - t)) ^ 2 + (0 - c₁) ^ 2 :=
        le_add_of_nonneg_right (sq_nonneg _)
      exact (le_abs_self _).trans
        ((Real.sqrt_sq_eq_abs _).symm.trans_le (Real.sqrt_le_sqrt hsq))
    linarith [dist_triangle y wL uL, dist_comm uL wL]
  have ht_right : t ≤ R - c₀ + 1 + δ := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨wR, hwR, hdwR⟩ :=
      exists_mem_closedBall_dist_lt_of_hausdorffEDist_le hδ hε ⟨m, hmA⟩ hH' huRB
    have hwx : dist x wR ≤ R + 1 := by
      rw [dist_comm]
      exact Metric.mem_closedBall.mp hwR.1
    have hcoord : c₀ + t ≤ dist x uR := by
      rw [dist_toLp_fin_two]
      have hsq : (0 - (c₀ + t)) ^ 2 ≤ (0 - (c₀ + t)) ^ 2 + (0 - c₁) ^ 2 :=
        le_add_of_nonneg_right (sq_nonneg _)
      have habs : c₀ + t ≤ |0 - (c₀ + t)| := by
        rw [zero_sub, abs_neg]
        exact le_abs_self _
      exact habs.trans ((Real.sqrt_sq_eq_abs _).symm.trans_le (Real.sqrt_le_sqrt hsq))
    linarith [dist_triangle x wR uR, dist_comm uR wR]
  -- Step 4: Compare the lower and upper bounds on `t` to contradict `R = 2 * (δ + 1) ^ 2 + 1`.
  have hhgt_nonneg : 0 ≤ hgt := Real.sqrt_nonneg _
  have hhgt_le : hgt ≤ 1 + 2 * δ := by linarith
  have hhgt_sq_le : hgt ^ 2 ≤ (1 + 2 * δ) ^ 2 := by nlinarith
  have hR_eq : R = 2 * (δ + 1) ^ 2 + 1 := rfl
  rw [hR_eq] at hhgt_sq
  nlinarith [sq_nonneg δ]

/-- The Euclidean plane `EuclideanSpace ℝ (Fin 2)` does not have the quasi-ball property. -/
theorem not_hasQuasiBallProperty_euclidean_fin_two :
    ¬ HasQuasiBallProperty (EuclideanSpace ℝ (Fin 2)) := by
  rintro ⟨δ, hδ⟩
  exact not_hasQuasiBallPropertyWith_euclidean_fin_two δ hδ

end Witnesses

end Metric
