module

public import PaperLib.Geometry.Metric.FermatSteiner.Basic

import TauCeti.Analysis.Convex.Caratheodory

/-!
# Convex-Hull Commutation, Convexity of Set Distance, and Continuity of Thickening Intersections

Reusable convex and hyperspace thickening infrastructure under `PaperLib`
(`PaperLib.IsCompact`, `PaperLib.Convex`, `PaperLib.Metric`):

- **Convex-hull commutation with closed thickenings**: in finite-dimensional real normed spaces,
  `Metric.cthickening r` commutes with `convexHull ℝ` for every compact set and `r ≥ 0`
  (`PaperLib.IsCompact.cthickening_convexHull_eq`), yielding non-expansiveness of `convexHull ℝ`
  under `Metric.hausdorffDist` (`PaperLib.IsCompact.hausdorffDist_convexHull_le`).
- **Convexity of distance to a convex set**: for any nonempty convex set `A` in a real seminormed
  space, `x ↦ Metric.infDist x A` is convex on `Set.univ` (`PaperLib.Convex.convexOn_infDist`).
- **Thickening intersection carrier and Galstyan continuity**: for nonempty compact sets `A, B`
  with `PaperLib.Metric.setDist A B ≤ r`, `Metric.cthickening r A ∩ B` is nonempty and compact
  (`PaperLib.IsCompact.nonempty_cthickening_inter_of_setDist_le`), packaged as
  `PaperLib.Metric.cthickeningInter A B r` on `Set.Ici (PaperLib.Metric.setDist (A : Set X) B)`.
  When `A` and `B` are convex in a real normed space, `PaperLib.Metric.cthickeningInter A B` is
  continuous in the Hausdorff metric (`PaperLib.Convex.continuous_cthickeningInter`), with an
  inward thickening-inclusion corollary
  (`PaperLib.Convex.exists_pos_cthickening_inter_subset_cthickening`).
- **Sharpness witness on `ℝ`**: discontinuity at `r = 2` for `A = {0}` and the non-convex set
  `B = {0, 2}` (`PaperLib.Convex.not_continuous_cthickeningInter_nonconvex`).

## Main definitions

* `PaperLib.Metric.cthickeningInter`: `Metric.cthickening r.1 (A : Set X) ∩ B` bundled in
  `TopologicalSpace.NonemptyCompacts X` for
  `r ∈ Set.Ici (PaperLib.Metric.setDist (A : Set X) B)`.

## Main results

* `PaperLib.IsCompact.cthickening_convexHull_eq`,
  `PaperLib.IsCompact.hausdorffDist_convexHull_le`: commutation of closed thickenings with
  convex hulls and Hausdorff non-expansiveness of `convexHull ℝ`.
* `PaperLib.Convex.convexOn_infDist`: convexity of `x ↦ Metric.infDist x A` for nonempty convex
  sets.
* `PaperLib.IsCompact.nonempty_cthickening_inter_of_setDist_le`,
  `PaperLib.Metric.cthickeningInter_def`, `PaperLib.Metric.coe_cthickeningInter`,
  `PaperLib.Metric.mem_cthickeningInter`, `PaperLib.Metric.cthickeningInter_mono`,
  `PaperLib.Convex.cthickeningInter`: basic carrier API and convexity preservation.
* `PaperLib.Convex.continuous_cthickeningInter`,
  `PaperLib.Convex.exists_pos_cthickening_inter_subset_cthickening`: Galstyan continuity of
  `PaperLib.Metric.cthickeningInter A B` in the Hausdorff metric and inward thickening inclusion.
* `PaperLib.Convex.not_continuous_cthickeningInter_nonconvex`: sharpness witness showing
  discontinuity on `ℝ` without convexity.

## References

* Rolf Schneider, *Convex Bodies: The Brunn–Minkowski Theory*, Cambridge University Press, 2014,
  DOI: 10.1017/cbo9781139003858.
* R. Tyrrell Rockafellar, *Convex Analysis*, Princeton University Press, 1970,
  DOI: 10.1515/9781400873173.
* Vladimir Boltyanski, Horst Martini, and Petru S. Soltan, *Excursions into Combinatorial Geometry*,
  Springer, 1997, DOI: 10.1007/978-3-642-59237-9.
* Martin R. Bridson and André Haefliger, *Metric Spaces of Non-Positive Curvature*, Springer,
  1999, DOI: 10.1007/978-3-662-12494-9.
-/

public section

open Filter Metric Set TopologicalSpace
open scoped Pointwise Topology

/-! ### Convex-Hull Commutation with Closed Thickenings -/

namespace PaperLib.IsCompact

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

/-- In a finite-dimensional real normed vector space, the closed `r`-thickening (`r ≥ 0`)
commutes with the convex hull of any compact set `K`:
`Metric.cthickening r (convexHull ℝ K) = convexHull ℝ (Metric.cthickening r K)`. -/
theorem cthickening_convexHull_eq {K : Set X} (hK : IsCompact K) {r : ℝ} (hr : 0 ≤ r) :
    cthickening r (convexHull ℝ K) = convexHull ℝ (cthickening r K) := by
  rw [PaperLib.IsCompact.cthickening_eq_add_closedBall hK.convexHull hr,
    PaperLib.IsCompact.cthickening_eq_add_closedBall hK hr,
    convexHull_add, (convex_closedBall (0 : X) r).convexHull_eq]

/-- In a finite-dimensional real normed vector space, taking convex hulls is non-expansive under
`Metric.hausdorffDist` for nonempty compact sets. -/
theorem hausdorffDist_convexHull_le {A B : Set X} (hA : IsCompact A) (hB : IsCompact B)
    (hA_ne : A.Nonempty) (hB_ne : B.Nonempty) :
    hausdorffDist (convexHull ℝ A) (convexHull ℝ B) ≤ hausdorffDist A B := by
  have hsub := (PaperLib.Metric.hausdorffDist_le_iff_subset_cthickening hA_ne hB_ne
    hA.isBounded hB.isBounded hausdorffDist_nonneg).mp le_rfl
  refine (PaperLib.Metric.hausdorffDist_le_iff_subset_cthickening hA_ne.convexHull hB_ne.convexHull
    hA.convexHull.isBounded hB.convexHull.isBounded hausdorffDist_nonneg).mpr ⟨?_, ?_⟩
  · rw [PaperLib.IsCompact.cthickening_convexHull_eq hB hausdorffDist_nonneg]
    exact convexHull_mono hsub.1
  · rw [PaperLib.IsCompact.cthickening_convexHull_eq hA hausdorffDist_nonneg]
    exact convexHull_mono hsub.2

end PaperLib.IsCompact

/-! ### Convexity of Distance to a Convex Set -/

namespace PaperLib.Convex

/-- In a real seminormed space, the infimal distance `x ↦ Metric.infDist x A` to a nonempty
convex set `A` is convex on `Set.univ`. -/
theorem convexOn_infDist {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    {A : Set X} (hA_conv : Convex ℝ A) (hA_ne : A.Nonempty) :
    ConvexOn ℝ Set.univ (fun x : X ↦ infDist x A) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨u, huA, hxu⟩ := (infDist_lt_iff hA_ne).mp
    (lt_add_of_pos_right (infDist x A) (half_pos hε))
  obtain ⟨v, hvA, hyv⟩ := (infDist_lt_iff hA_ne).mp
    (lt_add_of_pos_right (infDist y A) (half_pos hε))
  calc
    infDist (a • x + b • y) A
      ≤ dist (a • x + b • y) (a • u + b • v) :=
        infDist_le_dist_of_mem (hA_conv huA hvA ha hb hab)
    _ = ‖a • (x - u) + b • (y - v)‖ := by
        rw [dist_eq_norm, add_sub_add_comm, ← smul_sub, ← smul_sub]
    _ ≤ ‖a • (x - u)‖ + ‖b • (y - v)‖ := norm_add_le _ _
    _ = a * dist x u + b * dist y v := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb,
          ← dist_eq_norm, ← dist_eq_norm]
    _ ≤ a * (infDist x A + ε / 2) + b * (infDist y A + ε / 2) := by
        gcongr
    _ = a * infDist x A + b * infDist y A + ε / 2 := by
        linear_combination (ε / 2) * hab
    _ ≤ a * infDist x A + b * infDist y A + ε := by linarith

end PaperLib.Convex

/-! ### Thickening Intersection Carrier and Galstyan Continuity Theorem -/

namespace PaperLib.IsCompact

/-- For two nonempty compact subsets `A, B` of a pseudometric space and
`r ≥ PaperLib.Metric.setDist A B`, the intersection `Metric.cthickening r A ∩ B` is nonempty. -/
theorem nonempty_cthickening_inter_of_setDist_le {X : Type*} [PseudoMetricSpace X]
    {A B : Set X} (hA : IsCompact A) (hB : IsCompact B)
    (hA_ne : A.Nonempty) (hB_ne : B.Nonempty) {r : ℝ} (hr : PaperLib.Metric.setDist A B ≤ r) :
    (cthickening r A ∩ B).Nonempty := by
  obtain ⟨a, ha, b, hb, hab⟩ := PaperLib.IsCompact.exists_setDist_eq_dist hA hB hA_ne hB_ne
  refine ⟨b, mem_cthickening_of_dist_le b a r A ha ?_, hb⟩
  rw [dist_comm, ← hab]
  exact hr

end PaperLib.IsCompact

namespace PaperLib.Metric

variable {X : Type*} [PseudoMetricSpace X]

/-- The intersection `Metric.cthickening r.1 (A : Set X) ∩ B` packaged as an element of
`TopologicalSpace.NonemptyCompacts X` for
`r` in `Set.Ici (PaperLib.Metric.setDist (A : Set X) B)`. -/
noncomputable def cthickeningInter (A B : NonemptyCompacts X)
    (r : Set.Ici (setDist (A : Set X) B)) : NonemptyCompacts X :=
  ⟨⟨cthickening r.1 (A : Set X) ∩ B, B.isCompact.inter_left isClosed_cthickening⟩,
    PaperLib.IsCompact.nonempty_cthickening_inter_of_setDist_le A.isCompact B.isCompact
      A.nonempty B.nonempty r.2⟩

/-- Definitional unfolding of `PaperLib.Metric.cthickeningInter`. -/
theorem cthickeningInter_def (A B : NonemptyCompacts X)
    (r : Set.Ici (setDist (A : Set X) B)) :
    cthickeningInter A B r =
      ⟨⟨cthickening r.1 (A : Set X) ∩ B, B.isCompact.inter_left isClosed_cthickening⟩,
        PaperLib.IsCompact.nonempty_cthickening_inter_of_setDist_le A.isCompact B.isCompact
          A.nonempty B.nonempty r.2⟩ := by
  rfl

/-- The underlying set of `PaperLib.Metric.cthickeningInter A B r` is
`Metric.cthickening r.1 (A : Set X) ∩ B`. -/
@[simp, grind =]
theorem coe_cthickeningInter (A B : NonemptyCompacts X)
    (r : Set.Ici (setDist (A : Set X) B)) :
    (cthickeningInter A B r : Set X) = cthickening r.1 (A : Set X) ∩ B := by
  rfl

/-- Membership in `PaperLib.Metric.cthickeningInter A B r` holds if and only if the point belongs
to `Metric.cthickening r.1 (A : Set X)` and to `B`. -/
@[simp, grind =]
theorem mem_cthickeningInter {A B : NonemptyCompacts X}
    {r : Set.Ici (setDist (A : Set X) B)} {x : X} :
    x ∈ cthickeningInter A B r ↔ x ∈ cthickening r.1 (A : Set X) ∧ x ∈ B := by
  rfl

/-- Monotonicity of `PaperLib.Metric.cthickeningInter A B` with respect to the thickening
radius `r`. -/
@[gcongr]
theorem cthickeningInter_mono {A B : NonemptyCompacts X}
    {r₁ r₂ : Set.Ici (setDist (A : Set X) B)} (hr : r₁ ≤ r₂) :
    cthickeningInter A B r₁ ≤ cthickeningInter A B r₂ :=
  Set.inter_subset_inter_left _ (cthickening_mono hr (A : Set X))

end PaperLib.Metric

namespace PaperLib.Convex

/-- If `A, B : TopologicalSpace.NonemptyCompacts X` are convex in a real seminormed space, then
every intersection `PaperLib.Metric.cthickeningInter A B r` is convex. -/
theorem cthickeningInter {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    {A B : NonemptyCompacts X}
    (hA : Convex ℝ (A : Set X)) (hB : Convex ℝ (B : Set X))
    (r : Set.Ici (PaperLib.Metric.setDist (A : Set X) B)) :
    Convex ℝ (PaperLib.Metric.cthickeningInter A B r : Set X) := by
  rw [PaperLib.Metric.coe_cthickeningInter]
  exact (hA.cthickening r.1).inter hB

private lemma infDist_le_of_mem_cthickening {X : Type*} [PseudoMetricSpace X]
    {A : Set X} {r : ℝ} (hr : 0 ≤ r) {x : X}
    (hx : x ∈ cthickening r A) : infDist x A ≤ r := by
  rw [infDist]
  rw [mem_cthickening_iff] at hx
  exact ENNReal.toReal_le_of_le_ofReal hr hx

private lemma mem_cthickening_of_infDist_le {X : Type*} [PseudoMetricSpace X]
    {A : Set X} (hA_ne : A.Nonempty) {r : ℝ} {x : X} (hx : infDist x A ≤ r) :
    x ∈ cthickening r A := by
  rw [mem_cthickening_iff, ← ENNReal.ofReal_toReal (infEDist_ne_top hA_ne)]
  exact ENNReal.ofReal_le_ofReal hx

private lemma exists_mem_cthickeningInter_dist_le {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {A B : NonemptyCompacts X}
    (hA : Convex ℝ (A : Set X)) (hB : Convex ℝ (B : Set X))
    {r₀ r : Set.Ici (PaperLib.Metric.setDist (A : Set X) B)}
    (hs₀ : PaperLib.Metric.setDist (A : Set X) B < r₀.1) (hr : r ≤ r₀)
    {x : X} (hx : x ∈ (PaperLib.Metric.cthickeningInter A B r₀ : Set X)) :
    ∃ z ∈ (PaperLib.Metric.cthickeningInter A B r : Set X),
      dist x z ≤
        ((r₀.1 - r.1) / (r₀.1 - PaperLib.Metric.setDist (A : Set X) B)) * diam (B : Set X) := by
  let s₀ : ℝ := PaperLib.Metric.setDist (A : Set X) B
  have hs₀_nonneg : 0 ≤ s₀ := PaperLib.Metric.setDist_nonneg (A : Set X) B
  have hr₀_nonneg : 0 ≤ r₀.1 := hs₀_nonneg.trans r₀.2
  obtain ⟨w, hw_cthick, hwB⟩ :=
    PaperLib.IsCompact.nonempty_cthickening_inter_of_setDist_le A.isCompact B.isCompact
      A.nonempty B.nonempty le_rfl
  have hw_inf : infDist w (A : Set X) ≤ s₀ :=
    infDist_le_of_mem_cthickening hs₀_nonneg hw_cthick
  rw [PaperLib.Metric.coe_cthickeningInter] at hx
  have hx_inf : infDist x (A : Set X) ≤ r₀.1 :=
    infDist_le_of_mem_cthickening hr₀_nonneg hx.1
  have hden_pos : 0 < r₀.1 - s₀ := sub_pos.mpr hs₀
  let t : ℝ := (r₀.1 - r.1) / (r₀.1 - s₀)
  have ht_nonneg : 0 ≤ t := div_nonneg (sub_nonneg.mpr hr) hden_pos.le
  have ht_le_one : t ≤ 1 := (div_le_one hden_pos).mpr (sub_le_sub_left r.2 r₀.1)
  let z : X := (1 - t) • x + t • w
  have hzB : z ∈ (B : Set X) :=
    hB hx.2 hwB (sub_nonneg.mpr ht_le_one) ht_nonneg (sub_add_cancel 1 t)
  have hz_inf : infDist z (A : Set X) ≤ r.1 := by
    have hconv := (PaperLib.Convex.convexOn_infDist hA A.nonempty).2 (mem_univ x) (mem_univ w)
      (sub_nonneg.mpr ht_le_one) ht_nonneg (sub_add_cancel 1 t)
    simp only [smul_eq_mul] at hconv
    have hmul : (1 - t) * r₀.1 + t * s₀ = r.1 := by
      dsimp [t]
      field_simp [hden_pos.ne']
      ring
    calc
      infDist z (A : Set X)
        ≤ (1 - t) * infDist x (A : Set X) + t * infDist w (A : Set X) := hconv
      _ ≤ (1 - t) * r₀.1 + t * s₀ := by gcongr
      _ = r.1 := hmul
  refine ⟨z, ?_, ?_⟩
  · rw [PaperLib.Metric.coe_cthickeningInter]
    exact ⟨mem_cthickening_of_infDist_le A.nonempty hz_inf, hzB⟩
  · have hsub : x - z = t • (x - w) := by
      dsimp [z]
      module
    rw [dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg ht_nonneg, ← dist_eq_norm]
    exact mul_le_mul_of_nonneg_left
      (dist_le_diam_of_mem B.isCompact.isBounded hx.2 hwB) ht_nonneg

private lemma exists_right_delta_cthickeningInter {X : Type*} [MetricSpace X]
    (A B : NonemptyCompacts X)
    (r₀ : Set.Ici (PaperLib.Metric.setDist (A : Set X) B)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ r : Set.Ici (PaperLib.Metric.setDist (A : Set X) B),
      r₀ ≤ r → r.1 - r₀.1 < δ →
      dist (PaperLib.Metric.cthickeningInter A B r)
        (PaperLib.Metric.cthickeningInter A B r₀) < ε := by
  by_contra hnot
  push Not at hnot
  have hstep : ∀ n : ℕ, ∃ r : Set.Ici (PaperLib.Metric.setDist (A : Set X) B),
      r₀ ≤ r ∧ r.1 - r₀.1 < 1 / ((n : ℝ) + 1) ∧
      ε ≤ dist (PaperLib.Metric.cthickeningInter A B r)
        (PaperLib.Metric.cthickeningInter A B r₀) :=
    fun n ↦ hnot (1 / ((n : ℝ) + 1)) (by positivity)
  choose rseq hr_ge hr_lt hr_dist using hstep
  have hx_exists : ∀ n : ℕ,
      ∃ x ∈ (PaperLib.Metric.cthickeningInter A B (rseq n) : Set X),
        ε / 2 < infDist x (PaperLib.Metric.cthickeningInter A B r₀ : Set X) := by
    intro n
    by_contra hnone
    push Not at hnone
    have hle : dist (PaperLib.Metric.cthickeningInter A B (rseq n))
        (PaperLib.Metric.cthickeningInter A B r₀) ≤ ε / 2 := by
      rw [_root_.TopologicalSpace.NonemptyCompacts.dist_eq]
      refine hausdorffDist_le_of_infDist (half_pos hε).le hnone fun y hy ↦ ?_
      have hy_mem : y ∈ (PaperLib.Metric.cthickeningInter A B (rseq n) : Set X) :=
        PaperLib.Metric.cthickeningInter_mono (hr_ge n) hy
      rw [infDist_zero_of_mem hy_mem]
      exact (half_pos hε).le
    linarith [hr_dist n]
  choose xseq hx_mem hx_inf using hx_exists
  have hxB : ∀ n : ℕ, xseq n ∈ (B : Set X) := fun n ↦ by
    have h := hx_mem n
    rw [PaperLib.Metric.coe_cthickeningInter] at h
    exact h.2
  obtain ⟨x, hxB_lim, φ, hφ_mono, hx_tendsto⟩ := B.isCompact.tendsto_subseq hxB
  have hr_tendsto : Tendsto (fun k ↦ (rseq (φ k)).1) atTop (𝓝 r₀.1) := by
    have h_upper : Tendsto (fun k : ℕ ↦ r₀.1 + 1 / ((k : ℝ) + 1)) atTop (𝓝 r₀.1) := by
      simpa only [add_zero] using
        (tendsto_const_nhds (x := r₀.1)).add tendsto_one_div_add_atTop_nhds_zero_nat
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_upper ?_ ?_
    · intro k
      exact hr_ge (φ k)
    · intro k
      have hle_k : (k : ℝ) + 1 ≤ (φ k : ℝ) + 1 := by
        exact_mod_cast Nat.add_le_add_right (hφ_mono.id_le k) 1
      have hdiv : 1 / ((φ k : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) hle_k
      linarith [hr_lt (φ k)]
  have hinfA_tendsto :
      Tendsto (fun k ↦ infDist (xseq (φ k)) (A : Set X)) atTop
        (𝓝 (infDist x (A : Set X))) :=
    (continuous_infDist_pt (A : Set X)).continuousAt.tendsto.comp hx_tendsto
  have hinfA_le_seq : ∀ k : ℕ, infDist (xseq (φ k)) (A : Set X) ≤ (rseq (φ k)).1 := by
    intro k
    have hk := hx_mem (φ k)
    rw [PaperLib.Metric.coe_cthickeningInter] at hk
    have hrk_nonneg : 0 ≤ (rseq (φ k)).1 :=
      (PaperLib.Metric.setDist_nonneg (A : Set X) B).trans (rseq (φ k)).2
    exact infDist_le_of_mem_cthickening hrk_nonneg hk.1
  have hinfA_le : infDist x (A : Set X) ≤ r₀.1 :=
    le_of_tendsto_of_tendsto' hinfA_tendsto hr_tendsto hinfA_le_seq
  have hx_mem_r₀ : x ∈ (PaperLib.Metric.cthickeningInter A B r₀ : Set X) := by
    rw [PaperLib.Metric.coe_cthickeningInter]
    exact ⟨mem_cthickening_of_infDist_le A.nonempty hinfA_le, hxB_lim⟩
  have hinf_r₀_tendsto :
      Tendsto (fun k ↦ infDist (xseq (φ k)) (PaperLib.Metric.cthickeningInter A B r₀ : Set X))
        atTop (𝓝 (infDist x (PaperLib.Metric.cthickeningInter A B r₀ : Set X))) :=
    (continuous_infDist_pt _).continuousAt.tendsto.comp hx_tendsto
  rw [infDist_zero_of_mem hx_mem_r₀] at hinf_r₀_tendsto
  have hge_eps : ε / 2 ≤ 0 :=
    ge_of_tendsto hinf_r₀_tendsto (Eventually.of_forall fun k ↦ (hx_inf (φ k)).le)
  linarith

/-- **Galstyan continuity theorem**: in a real normed vector space, if `A` and `B` are nonempty
compact convex sets, then the thickening-intersection map
`r ↦ PaperLib.Metric.cthickeningInter A B r` is continuous on
`Set.Ici (PaperLib.Metric.setDist (A : Set X) B)` with respect to the Hausdorff metric. -/
theorem continuous_cthickeningInter {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {A B : NonemptyCompacts X}
    (hA : Convex ℝ (A : Set X)) (hB : Convex ℝ (B : Set X)) :
    Continuous (PaperLib.Metric.cthickeningInter A B) := by
  rw [continuous_iff_continuousAt]
  intro r₀
  rw [continuousAt_iff]
  intro ε hε
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := exists_right_delta_cthickeningInter A B r₀ hε
  let s₀ : ℝ := PaperLib.Metric.setDist (A : Set X) B
  rcases eq_or_lt_of_le r₀.2 with hs₀_eq | hs₀_lt
  · refine ⟨δ₁, hδ₁_pos, fun {r} hr ↦ ?_⟩
    have hr_ge : r₀ ≤ r := by
      change r₀.1 ≤ r.1
      rw [← hs₀_eq]
      exact r.2
    have hr_diff : r.1 - r₀.1 < δ₁ := by
      have hdist : |r.1 - r₀.1| < δ₁ := by simpa [Subtype.dist_eq, Real.dist_eq] using hr
      exact (le_abs_self _).trans_lt hdist
    exact hδ₁ r hr_ge hr_diff
  · let M : ℝ := diam (B : Set X) + 1
    have hM_pos : 0 < M := by positivity
    have hden_pos : 0 < r₀.1 - s₀ := sub_pos.mpr hs₀_lt
    let δ₂ : ℝ := min (r₀.1 - s₀) ((ε / 2) * (r₀.1 - s₀) / M)
    have hδ₂_pos : 0 < δ₂ := lt_min hden_pos (by positivity)
    refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, fun {r} hr ↦ ?_⟩
    have hr_abs : |r.1 - r₀.1| < min δ₁ δ₂ := by
      simpa [Subtype.dist_eq, Real.dist_eq] using hr
    rcases le_or_gt r₀ r with hr_ge | hr_lt
    · have hr_diff : r.1 - r₀.1 < δ₁ :=
        (le_abs_self _).trans_lt (hr_abs.trans_le (min_le_left δ₁ δ₂))
      exact hδ₁ r hr_ge hr_diff
    · have hr_diff : r₀.1 - r.1 < δ₂ := by
        have := hr_abs.trans_le (min_le_right δ₁ δ₂)
        rw [abs_sub_comm] at this
        exact (le_abs_self _).trans_lt this
      have hle : dist (PaperLib.Metric.cthickeningInter A B r)
          (PaperLib.Metric.cthickeningInter A B r₀) ≤ ε / 2 := by
        rw [_root_.TopologicalSpace.NonemptyCompacts.dist_eq]
        refine hausdorffDist_le_of_infDist (half_pos hε).le ?_ ?_
        · intro y hy
          have hy' : y ∈ (PaperLib.Metric.cthickeningInter A B r₀ : Set X) :=
            PaperLib.Metric.cthickeningInter_mono hr_lt.le hy
          rw [infDist_zero_of_mem hy']
          exact (half_pos hε).le
        · intro x hx
          obtain ⟨z, hz, hxz⟩ :=
            exists_mem_cthickeningInter_dist_le hA hB hs₀_lt hr_lt.le hx
          have hδ₂_le : δ₂ ≤ (ε / 2) * (r₀.1 - s₀) / M := min_le_right _ _
          have hbound : ((r₀.1 - r.1) / (r₀.1 - s₀)) * diam (B : Set X) ≤ ε / 2 := by
            have h1 : (r₀.1 - r.1) / (r₀.1 - s₀) ≤ (ε / 2) / M := by
              rw [div_le_div_iff₀ hden_pos hM_pos]
              have := hr_diff.le.trans hδ₂_le
              rw [le_div_iff₀ hM_pos] at this
              linarith
            calc
              ((r₀.1 - r.1) / (r₀.1 - s₀)) * diam (B : Set X)
                ≤ ((ε / 2) / M) * diam (B : Set X) := by
                  gcongr
              _ ≤ ((ε / 2) / M) * M := by
                  gcongr
                  linarith
              _ = ε / 2 := div_mul_cancel₀ (ε / 2) hM_pos.ne'
          exact (infDist_le_dist_of_mem hz).trans (hxz.trans hbound)
      exact hle.trans_lt (half_lt_self hε)

/-- Ergonomic inward-inclusion corollary of `PaperLib.Convex.continuous_cthickeningInter`: when
`PaperLib.Metric.setDist (A : Set X) B < r₀` for nonempty compact convex sets `A, B` and
`0 < ε`, there exists `δ ∈ (0, r₀ - PaperLib.Metric.setDist (A : Set X) B]` such that
`Metric.cthickening r₀ (A : Set X) ∩ B ⊆`
`Metric.cthickening ε (Metric.cthickening (r₀ - δ) (A : Set X) ∩ B)`. -/
theorem exists_pos_cthickening_inter_subset_cthickening {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {A B : NonemptyCompacts X}
    (hA : Convex ℝ (A : Set X)) (hB : Convex ℝ (B : Set X))
    {r₀ ε : ℝ} (hr₀ : PaperLib.Metric.setDist (A : Set X) B < r₀) (hε : 0 < ε) :
    ∃ δ > 0, δ ≤ r₀ - PaperLib.Metric.setDist (A : Set X) B ∧
      (cthickening r₀ (A : Set X) ∩ B) ⊆
        cthickening ε (cthickening (r₀ - δ) (A : Set X) ∩ B) := by
  let r₀' : Set.Ici (PaperLib.Metric.setDist (A : Set X) B) := ⟨r₀, hr₀.le⟩
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ :=
    continuousAt_iff.mp
      ((PaperLib.Convex.continuous_cthickeningInter hA hB).continuousAt (x := r₀')) ε hε
  let δ : ℝ := min (δ₀ / 2) (r₀ - PaperLib.Metric.setDist (A : Set X) B)
  have hδ_pos : 0 < δ := lt_min (half_pos hδ₀_pos) (sub_pos.mpr hr₀)
  have hδ_le_diff : δ ≤ r₀ - PaperLib.Metric.setDist (A : Set X) B := min_le_right _ _
  have hr_mem : PaperLib.Metric.setDist (A : Set X) B ≤ r₀ - δ := by linarith
  let r : Set.Ici (PaperLib.Metric.setDist (A : Set X) B) := ⟨r₀ - δ, hr_mem⟩
  have hdist_r : dist r r₀' < δ₀ := by
    have hδ_le_half : δ ≤ δ₀ / 2 := min_le_left _ _
    rw [Subtype.dist_eq, Real.dist_eq]
    have hsub : r.1 - r₀'.1 = -δ := by
      dsimp [r, r₀']
      ring
    rw [hsub, abs_neg, abs_of_pos hδ_pos]
    linarith
  have hhd_lt : hausdorffDist (PaperLib.Metric.cthickeningInter A B r : Set X)
      (PaperLib.Metric.cthickeningInter A B r₀' : Set X) < ε := by
    simpa only [_root_.TopologicalSpace.NonemptyCompacts.dist_eq] using hδ₀ hdist_r
  have hsub := (PaperLib.Metric.hausdorffDist_le_iff_subset_cthickening
    (PaperLib.Metric.cthickeningInter A B r).nonempty
    (PaperLib.Metric.cthickeningInter A B r₀').nonempty
    (PaperLib.Metric.cthickeningInter A B r).isCompact.isBounded
    (PaperLib.Metric.cthickeningInter A B r₀').isCompact.isBounded hε.le).mp hhd_lt.le
  refine ⟨δ, hδ_pos, hδ_le_diff, ?_⟩
  simpa only [PaperLib.Metric.coe_cthickeningInter] using hsub.2

end PaperLib.Convex

/-! ### Non-Vacuity and Sharpness Witnesses on `ℝ` -/

namespace PaperLib.Convex

/-- Non-vacuity witness for `PaperLib.Convex.continuous_cthickeningInter`: on `ℝ`, for
`A = [0, 1]` and `B = [2, 4]`, the thickening-intersection map
`PaperLib.Metric.cthickeningInter A B` is continuous. -/
private theorem cthickeningInter_real_witness :
    let A : NonemptyCompacts ℝ :=
      ⟨⟨Set.Icc (0 : ℝ) 1, isCompact_Icc⟩, Set.nonempty_Icc.mpr zero_le_one⟩
    let B : NonemptyCompacts ℝ :=
      ⟨⟨Set.Icc (2 : ℝ) 4, isCompact_Icc⟩, Set.nonempty_Icc.mpr (by norm_num)⟩
    Continuous (PaperLib.Metric.cthickeningInter A B) := by
  intro A B
  exact PaperLib.Convex.continuous_cthickeningInter (convex_Icc (0 : ℝ) 1) (convex_Icc (2 : ℝ) 4)

/-- Sharpness witness for `PaperLib.Convex.continuous_cthickeningInter`: convexity of `B` cannot
be omitted. For `A = {0}` and the non-convex set `B = {0, 2}` in
`TopologicalSpace.NonemptyCompacts ℝ`, `PaperLib.Metric.cthickeningInter A B` is discontinuous at
`r = 2` (jumping from `{0}` for `r < 2` to `{0, 2}` at `r = 2`). -/
theorem not_continuous_cthickeningInter_nonconvex :
    let A : NonemptyCompacts ℝ := {0}
    let B : NonemptyCompacts ℝ :=
      ⟨⟨({0, 2} : Set ℝ), ((Set.finite_singleton (2 : ℝ)).insert 0).isCompact⟩,
        Set.insert_nonempty 0 {2}⟩
    ¬ Continuous (PaperLib.Metric.cthickeningInter A B) := by
  intro A B hcont
  have hs₀ : PaperLib.Metric.setDist (A : Set ℝ) B = 0 := by
    refine le_antisymm ?_ (PaperLib.Metric.setDist_nonneg (A : Set ℝ) B)
    have h0A : (0 : ℝ) ∈ (A : Set ℝ) := by simp [A]
    have h0B : (0 : ℝ) ∈ (B : Set ℝ) := by simp [B]
    exact (PaperLib.Metric.setDist_le_dist_of_mem h0A h0B).trans_eq (dist_self 0)
  let r₂ : Set.Ici (PaperLib.Metric.setDist (A : Set ℝ) B) := ⟨2, by rw [hs₀]; norm_num⟩
  obtain ⟨δ, hδ_pos, hδ⟩ := continuousAt_iff.mp (hcont.continuousAt (x := r₂)) 1 zero_lt_one
  let r₁_val : ℝ := max 0 (2 - δ / 2)
  have hr₁_nonneg : 0 ≤ r₁_val := le_max_left 0 _
  have hr₁_lt_two : r₁_val < 2 := max_lt zero_lt_two (by linarith)
  let r₁ : Set.Ici (PaperLib.Metric.setDist (A : Set ℝ) B) :=
    ⟨r₁_val, by rw [hs₀]; exact hr₁_nonneg⟩
  have hdist_r : dist r₁ r₂ < δ := by
    have hsub : r₁.1 - r₂.1 = r₁_val - 2 := rfl
    rw [Subtype.dist_eq, Real.dist_eq, hsub, abs_of_neg (sub_neg.mpr hr₁_lt_two)]
    have hle : 2 - δ / 2 ≤ r₁_val := le_max_right 0 _
    linarith
  have hdist_inter :
      dist (PaperLib.Metric.cthickeningInter A B r₁)
        (PaperLib.Metric.cthickeningInter A B r₂) < 1 :=
    hδ hdist_r
  have h2_mem_r₂ : (2 : ℝ) ∈ (PaperLib.Metric.cthickeningInter A B r₂ : Set ℝ) := by
    rw [PaperLib.Metric.coe_cthickeningInter]
    refine ⟨mem_cthickening_of_dist_le 2 0 2 (A : Set ℝ) (by simp [A]) ?_, by simp [B]⟩
    norm_num [Real.dist_eq]
  have h_coe_r₁ : (PaperLib.Metric.cthickeningInter A B r₁ : Set ℝ) = {0} := by
    ext y
    rw [PaperLib.Metric.coe_cthickeningInter]
    simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hyA, hyB⟩
      have hyB' : y = 0 ∨ y = 2 := by simpa [B] using hyB
      rcases hyB' with rfl | rfl
      · rfl
      · exfalso
        have hyA' : (2 : ℝ) ∈ cthickening r₁.1 ({0} : Set ℝ) := by simpa [A] using hyA
        rw [cthickening_singleton (0 : ℝ) hr₁_nonneg, mem_closedBall,
          Real.dist_eq, sub_zero, abs_of_nonneg zero_le_two] at hyA'
        exact hr₁_lt_two.not_ge hyA'
    · rintro rfl
      exact ⟨mem_cthickening_of_dist_le 0 0 r₁_val (A : Set ℝ) (by simp [A])
        (by simpa using hr₁_nonneg), by simp [B]⟩
  have hinf_lt : infDist (2 : ℝ) (PaperLib.Metric.cthickeningInter A B r₁ : Set ℝ) < 1 := by
    have hle : infDist (2 : ℝ) (PaperLib.Metric.cthickeningInter A B r₁ : Set ℝ) ≤
        dist (PaperLib.Metric.cthickeningInter A B r₂)
          (PaperLib.Metric.cthickeningInter A B r₁) :=
      infDist_le_hausdorffDist_of_mem h2_mem_r₂
        (edist_ne_top (PaperLib.Metric.cthickeningInter A B r₂)
          (PaperLib.Metric.cthickeningInter A B r₁))
    rw [dist_comm] at hle
    exact hle.trans_lt hdist_inter
  rw [h_coe_r₁, infDist_singleton, Real.dist_eq] at hinf_lt
  norm_num at hinf_lt

end PaperLib.Convex

end
