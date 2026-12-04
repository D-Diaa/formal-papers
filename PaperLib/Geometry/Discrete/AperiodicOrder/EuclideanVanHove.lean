/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Discrete.AperiodicOrder.BoundaryTube
public import PaperLib.MeasureTheory.Group.FoelnerVanHove
public import Mathlib.Analysis.AperiodicOrder.Delone.Basic
public import TauCeti.MeasureTheory.Group.TypeTags

import Mathlib.MeasureTheory.Measure.Real
import TauCeti.Topology.Frontier

/-!
# Euclidean van Hove Sequences and Delone Point-Count Bounds

This module connects the general locally compact group notion of a van Hove sequence
(`MeasureTheory.IsVanHoveSeq` on `Multiplicative (EuclideanSpace ℝ (Fin d))`) to Euclidean
boundary tubes (`PaperLib.Metric.boundaryTube`), proves the Gohlke–Nagai large-ball containment
property for Euclidean van Hove sequences, and establishes upper packing and lower covering
point-count bounds for Delone sets (`Delone.DeloneSet`) on bounded subsets of
`EuclideanSpace ℝ (Fin d)`.

## Main declarations

- `PaperLib.MeasureTheory.folnerBoundary_subset_boundaryTube`,
  `PaperLib.Metric.boundaryTube_subset_folnerBoundary`: two-sided inclusion between Følner
  boundaries in `Multiplicative E` and boundary tubes in a real seminormed space `E`.
- `PaperLib.MeasureTheory.euclideanMultVolume`, `PaperLib.MeasureTheory.euclideanMultVolume_def`:
  Lebesgue measure on `EuclideanSpace ℝ (Fin d)` viewed as a measure on
  `Multiplicative (EuclideanSpace ℝ (Fin d))`.
- `PaperLib.MeasureTheory.isVanHoveSeq_euclidean_of_boundaryTube`,
  `PaperLib.MeasureTheory.IsVanHoveSeq.tendsto_boundaryTube_div`,
  `PaperLib.MeasureTheory.isVanHoveSeq_euclidean_iff_tendsto_boundaryTube`: equivalence between the
  group-theoretic van Hove condition and vanishing relative boundary-tube volume in
  `EuclideanSpace ℝ (Fin d)`.
- `PaperLib.MeasureTheory.IsVanHoveSeq.exists_closedBall_subset_euclidean`: every Euclidean van
  Hove sequence eventually contains closed balls of arbitrarily large radius.
- `PaperLib.Delone.DeloneSet.finite_inter`, `PaperLib.Delone.DeloneSet.ncard_inter_le`,
  `PaperLib.Delone.DeloneSet.le_ncard_inter`: finiteness, upper packing bound, and lower covering
  bound for the intersection of a Delone set with a bounded subset of `EuclideanSpace ℝ (Fin d)`.
-/

public section

open Bornology Delone Filter MeasureTheory Metric PaperLib.Metric Set
open scoped ENNReal NNReal Pointwise Topology

/-! ### 1. Boundary tubes and Følner boundaries in real seminormed spaces -/

section BoundaryTubeFolner

namespace PaperLib.MeasureTheory

/-- In a real seminormed vector space `E` viewed as a multiplicative group via `Multiplicative E`,
if `K ⊆ Metric.closedBall 0 R`, then the `K`-Følner boundary of any set `A` lies inside
`PaperLib.Metric.boundaryTube R A`. -/
theorem folnerBoundary_subset_boundaryTube {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {K A : Set E} {R : ℝ} (hK : K ⊆ closedBall (0 : E) R) :
    folnerBoundary (G := Multiplicative E) K A ⊆ boundaryTube R A := by
  intro x hx
  obtain ⟨hxKA, hxNotInt⟩ := hx
  obtain ⟨k, hkK, a, haA, hka⟩ := Set.mem_mul.mp hxKA
  let x₀ : E := x.toAdd
  let k₀ : E := k.toAdd
  let a₀ : E := a.toAdd
  have hk_norm : ‖k₀‖ ≤ R := by
    have hk_dist : dist k₀ 0 ≤ R := mem_closedBall.mp (hK hkK)
    rwa [dist_zero_right] at hk_dist
  by_cases hxA : x₀ ∈ A
  · by_contra hxNotTube
    have hx_not_fr : x₀ ∉ frontier A := fun hfr ↦ hxNotTube (frontier_subset_boundaryTube R A hfr)
    have hx_intA : x₀ ∈ interior A := by
      rw [frontier, Set.mem_sdiff] at hx_not_fr
      push Not at hx_not_fr
      exact hx_not_fr (subset_closure hxA)
    let U : Set E := interior A \ boundaryTube R A
    have hU_open : IsOpen U := isOpen_interior.sdiff isClosed_boundaryTube
    have hU_sub : U ⊆ ⋂ g ∈ K, (g + ·) '' A := by
      refine subset_iInter₂ fun g hgK y hyU ↦ ?_
      have hg_norm : ‖g‖ ≤ R := by
        have hg_dist : dist g 0 ≤ R := mem_closedBall.mp (hK hgK)
        rwa [dist_zero_right] at hg_dist
      have hygA : y - g ∈ A := by
        by_contra hyg_notA
        have hy_sdiff : y ∈ A \ (g +ᵥ A) := by
          refine ⟨interior_subset hyU.1, fun hyv ↦ hyg_notA ?_⟩
          rw [mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub] at hyv
          exact hyv
        exact hyU.2 (sdiff_vadd_subset_boundaryTube_self hg_norm A hy_sdiff)
      exact ⟨y - g, hygA, add_sub_cancel g y⟩
    exact hxNotInt (mem_interior.mpr ⟨U, hU_sub, hU_open, ⟨hx_intA, hxNotTube⟩⟩)
  · have hka_add : k₀ + a₀ = x₀ := by
      simpa [x₀, k₀, a₀] using congr_arg Multiplicative.toAdd hka
    have hx_vadd : x₀ ∈ k₀ +ᵥ A := by
      rw [mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub]
      have hsub : x₀ - k₀ = a₀ := sub_eq_of_eq_add' hka_add.symm
      rwa [hsub]
    exact vadd_sdiff_subset_boundaryTube hk_norm A ⟨hx_vadd, hxA⟩

end PaperLib.MeasureTheory

namespace PaperLib.Metric

/-- In a real seminormed vector space `E` viewed as a multiplicative group via `Multiplicative E`,
for `0 ≤ ε < R` the closed `ε`-boundary tube of any set `A` lies inside the Følner boundary of
`A` with respect to `Metric.closedBall (0 : E) R`. -/
theorem boundaryTube_subset_folnerBoundary {E : Type*} [SeminormedAddCommGroup E]
    {ε R : ℝ} (hε : 0 ≤ ε) (hR : ε < R) (A : Set E) :
    boundaryTube ε A ⊆
      _root_.MeasureTheory.folnerBoundary (G := Multiplicative E) (closedBall (0 : E) R) A := by
  have hR_pos : 0 < R := hε.trans_lt hR
  intro x hx
  have hinf_lt : infEDist x (frontier A) < ENNReal.ofReal R :=
    (mem_boundaryTube_iff.mp hx).trans_lt ((ENNReal.ofReal_lt_ofReal_iff hR_pos).mpr hR)
  obtain ⟨y, hy_fr, hy_edist⟩ := (infEDist_lt_iff).mp hinf_lt
  have hy_dist : dist x y < R := by
    rwa [edist_dist, ENNReal.ofReal_lt_ofReal_iff hR_pos] at hy_edist
  refine ⟨?_, ?_⟩
  · have hrad : 0 < R - dist x y := sub_pos.mpr hy_dist
    obtain ⟨a, haA, hya⟩ := _root_.Metric.mem_closure_iff.mp (frontier_subset_closure hy_fr)
      (R - dist x y) hrad
    refine Set.mem_mul.mpr ⟨Multiplicative.ofAdd (x - a), ?_, Multiplicative.ofAdd a, haA, ?_⟩
    · change x - a ∈ closedBall (0 : E) R
      rw [mem_closedBall, dist_zero_right, ← dist_eq_norm]
      have htri : dist x a ≤ dist x y + dist y a := dist_triangle x y a
      linarith [hya.le]
    · exact congr_arg Multiplicative.ofAdd (sub_add_cancel x a)
  · intro hxInt
    obtain ⟨δ, hδ, hball⟩ := _root_.Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hxInt)
    have hball_sub : ball x δ ⊆ ⋂ g ∈ closedBall (0 : E) R, (g + ·) '' A :=
      hball.trans interior_subset
    have h0K : (0 : E) ∈ closedBall (0 : E) R := by simp [hR_pos.le]
    by_cases hxy : y = x
    · subst hxy
      have hy_int : y ∈ interior A := by
        refine mem_interior.mpr ⟨ball y δ, fun z hz ↦ ?_, isOpen_ball, mem_ball_self hδ⟩
        simpa using mem_iInter₂.mp (hball_sub hz) 0 h0K
      exact hy_fr.2 hy_int
    · let r : ℝ := min (δ / 2) (R - dist x y)
      have hr : 0 < r := lt_min (half_pos hδ) (sub_pos.mpr hy_dist)
      have hnot_sub : ¬ ball y r ⊆ A := fun hsub ↦
        hy_fr.2 (mem_interior.mpr ⟨ball y r, hsub, isOpen_ball, mem_ball_self hr⟩)
      rw [not_subset] at hnot_sub
      obtain ⟨z, hzy, hzA⟩ := hnot_sub
      have hxz : dist x z < R := by
        have htri : dist x z ≤ dist x y + dist y z := dist_triangle x y z
        have hzy' : dist y z < r := by
          rw [dist_comm]
          exact mem_ball.mp hzy
        have hr' : r ≤ R - dist x y := min_le_right _ _
        linarith
      have hgK : x - z ∈ closedBall (0 : E) R := by
        rw [mem_closedBall, dist_zero_right, ← dist_eq_norm]
        exact hxz.le
      have hx_img := mem_iInter₂.mp (hball_sub (mem_ball_self hδ)) (x - z) hgK
      obtain ⟨a, haA, hax⟩ := hx_img
      dsimp only at hax
      have haz : a = z := by
        calc a = z - x + ((x - z) + a) := by abel
          _ = z - x + x := by rw [hax]
          _ = z := sub_add_cancel z x
      exact hzA (haz ▸ haA)

end PaperLib.Metric

end BoundaryTubeFolner

/-! ### 2. Euclidean van Hove equivalence and large-ball containment -/

namespace PaperLib.MeasureTheory

section EuclideanVanHove

private lemma isCompact_multiplicative {E : Type*} [TopologicalSpace E] {s : Set E}
    (hs : IsCompact s) : IsCompact (s : Set (Multiplicative E)) :=
  hs

private lemma isCompact_of_multiplicative {E : Type*} [TopologicalSpace E]
    {s : Set (Multiplicative E)} (hs : IsCompact s) : IsCompact (s : Set E) :=
  hs

/-- Lebesgue measure on `EuclideanSpace ℝ (Fin d)` viewed as a measure on
`Multiplicative (EuclideanSpace ℝ (Fin d))`. -/
@[expose] noncomputable def euclideanMultVolume (d : ℕ) :
    Measure (Multiplicative (EuclideanSpace ℝ (Fin d))) :=
  (volume : Measure (EuclideanSpace ℝ (Fin d)))

/-- Definitional characterization of `PaperLib.MeasureTheory.euclideanMultVolume`. -/
theorem euclideanMultVolume_def (d : ℕ) :
    euclideanMultVolume d = (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  rfl

private lemma euclideanMultVolume_apply (d : ℕ) (s : Set (EuclideanSpace ℝ (Fin d))) :
    euclideanMultVolume d (s : Set (Multiplicative (EuclideanSpace ℝ (Fin d)))) =
      (volume : Measure (EuclideanSpace ℝ (Fin d))) s := by
  change (@MeasureSpace.volume (EuclideanSpace ℝ (Fin d)) _) s =
    (@MeasureSpace.volume (EuclideanSpace ℝ (Fin d)) _) s
  rfl

private lemma euclideanMultVolume_toReal (d : ℕ) (s : Set (EuclideanSpace ℝ (Fin d))) :
    (euclideanMultVolume d (s : Set (Multiplicative (EuclideanSpace ℝ (Fin d))))).toReal =
      (volume : Measure (EuclideanSpace ℝ (Fin d))).real s := by
  rw [euclideanMultVolume_apply, Measure.real_def]

private lemma isFiniteMeasureOnCompacts_euclideanMultVolume (d : ℕ) :
    IsFiniteMeasureOnCompacts (euclideanMultVolume d) :=
  TauCeti.instIsFiniteMeasureOnCompactsMultiplicative (volume : Measure (EuclideanSpace ℝ (Fin d)))

/-- A sequence `A : ℕ → Set (EuclideanSpace ℝ (Fin d))` of compact sets of positive volume whose
`ε`-boundary tube ratios `volume.real (PaperLib.Metric.boundaryTube ε (A n)) / volume.real (A n)`
tend to `0` for every `ε > 0` is a van Hove sequence in
`Multiplicative (EuclideanSpace ℝ (Fin d))` with respect to Lebesgue measure. -/
theorem isVanHoveSeq_euclidean_of_boundaryTube {d : ℕ}
    {A : ℕ → Set (EuclideanSpace ℝ (Fin d))}
    (hcomp : ∀ n, IsCompact (A n))
    (hpos : ∀ n, 0 < (volume : Measure (EuclideanSpace ℝ (Fin d))) (A n))
    (htube : ∀ ε > 0, Tendsto
      (fun n ↦ (volume : Measure (EuclideanSpace ℝ (Fin d))).real (boundaryTube ε (A n)) /
        (volume : Measure (EuclideanSpace ℝ (Fin d))).real (A n)) atTop (𝓝 0)) :
    IsVanHoveSeq (euclideanMultVolume d) A := by
  refine ⟨fun n ↦ isCompact_multiplicative (hcomp n),
    fun n ↦ by rw [euclideanMultVolume_apply]; exact hpos n, fun K hK _ ↦ ?_⟩
  obtain ⟨R, hKR⟩ :=
    (isCompact_of_multiplicative hK).isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
  let ε : ℝ := max R 1
  have hε : 0 < ε := zero_lt_one.trans_le (le_max_right R 1)
  let K' : Set (EuclideanSpace ℝ (Fin d)) := K
  have hKε : K' ⊆ closedBall (0 : EuclideanSpace ℝ (Fin d)) ε :=
    hKR.trans (closedBall_subset_closedBall (le_max_left R 1))
  let B : ℕ → Set (EuclideanSpace ℝ (Fin d)) :=
    fun n ↦ folnerBoundary (G := Multiplicative (EuclideanSpace ℝ (Fin d))) K' (A n)
  refine squeeze_zero (fun _ ↦ div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
    (fun n ↦ ?_) (htube ε hε)
  have hnum : (euclideanMultVolume d
      (folnerBoundary (G := Multiplicative (EuclideanSpace ℝ (Fin d))) K (A n))).toReal =
      (volume : Measure (EuclideanSpace ℝ (Fin d))).real (B n) :=
    euclideanMultVolume_toReal d (B n)
  have hden : (euclideanMultVolume d (A n)).toReal =
      (volume : Measure (EuclideanSpace ℝ (Fin d))).real (A n) :=
    euclideanMultVolume_toReal d (A n)
  rw [hnum, hden]
  refine div_le_div_of_nonneg_right ?_ ENNReal.toReal_nonneg
  have hsub : B n ⊆ boundaryTube ε (A n) :=
    folnerBoundary_subset_boundaryTube hKε
  exact ENNReal.toReal_mono
    (isCompact_boundaryTube (hcomp n).isBounded).measure_lt_top.ne (measure_mono hsub)

/-- Converse Euclidean van Hove characterization: if `A : ℕ → Set (EuclideanSpace ℝ (Fin d))` is a
van Hove sequence for Lebesgue measure, then the relative `ε`-boundary tube volumes
`volume.real (PaperLib.Metric.boundaryTube ε (A n)) / volume.real (A n)` converge to `0` for every
`ε > 0`. -/
theorem IsVanHoveSeq.tendsto_boundaryTube_div {d : ℕ}
    {A : ℕ → Set (EuclideanSpace ℝ (Fin d))}
    (hA : IsVanHoveSeq (euclideanMultVolume d) A)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto
      (fun n ↦ (volume : Measure (EuclideanSpace ℝ (Fin d))).real (boundaryTube ε (A n)) /
        (volume : Measure (EuclideanSpace ℝ (Fin d))).real (A n)) atTop (𝓝 0) := by
  let _ : IsFiniteMeasureOnCompacts (euclideanMultVolume d) :=
    isFiniteMeasureOnCompacts_euclideanMultVolume d
  let K₀ : Set (EuclideanSpace ℝ (Fin d)) := closedBall (0 : EuclideanSpace ℝ (Fin d)) (ε + 1)
  let K : Set (Multiplicative (EuclideanSpace ℝ (Fin d))) := K₀
  have hK₀ : IsCompact K₀ := isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) (ε + 1)
  have hK : IsCompact K := isCompact_multiplicative hK₀
  have h1K : (1 : Multiplicative (EuclideanSpace ℝ (Fin d))) ∈ K := by
    change (0 : EuclideanSpace ℝ (Fin d)) ∈ K₀
    simp [K₀, show (0 : ℝ) ≤ ε + 1 by linarith]
  refine squeeze_zero (fun _ ↦ div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
    (fun n ↦ ?_) (hA.tendsto_folnerBoundary_div hK h1K)
  refine div_le_div_of_nonneg_right ?_ ENNReal.toReal_nonneg
  let An : Set (Multiplicative (EuclideanSpace ℝ (Fin d))) := A n
  have hKA_fin : euclideanMultVolume d (K * An) ≠ ⊤ := by
    have hKA_eq : (K * An : Set (EuclideanSpace ℝ (Fin d))) = K₀ + A n := by
      ext x
      change x ∈ K * An ↔ x.toAdd ∈ K₀ + A n
      rw [Set.mem_mul, Set.mem_add]
      exact ⟨fun ⟨a, ha, b, hb, hab⟩ ↦ ⟨a.toAdd, ha, b.toAdd, hb,
          congr_arg Multiplicative.toAdd hab⟩,
        fun ⟨a, ha, b, hb, hab⟩ ↦ ⟨Multiplicative.ofAdd a, ha, Multiplicative.ofAdd b, hb,
          congr_arg Multiplicative.ofAdd hab⟩⟩
    have hKA_comp : IsCompact (K * An) :=
      isCompact_multiplicative (hKA_eq ▸ hK₀.add (isCompact_of_multiplicative (hA.isCompact n)))
    exact hKA_comp.measure_lt_top.ne
  exact measureReal_mono
    (boundaryTube_subset_folnerBoundary hε.le (lt_add_one ε) (A n))
    (ne_top_of_le_ne_top hKA_fin (measure_mono sdiff_subset))

/-- Equivalence between the group-theoretic van Hove condition and boundary-tube volume decay in
`EuclideanSpace ℝ (Fin d)`. -/
theorem isVanHoveSeq_euclidean_iff_tendsto_boundaryTube {d : ℕ}
    {A : ℕ → Set (EuclideanSpace ℝ (Fin d))} :
    IsVanHoveSeq (euclideanMultVolume d) A ↔
      (∀ n, IsCompact (A n)) ∧
        (∀ n, 0 < (volume : Measure (EuclideanSpace ℝ (Fin d))) (A n)) ∧
        ∀ ε > 0, Tendsto
          (fun n ↦ (volume : Measure (EuclideanSpace ℝ (Fin d))).real (boundaryTube ε (A n)) /
            (volume : Measure (EuclideanSpace ℝ (Fin d))).real (A n)) atTop (𝓝 0) :=
  ⟨fun hA ↦ ⟨hA.isCompact, hA.measure_pos,
      fun _ hε ↦ IsVanHoveSeq.tendsto_boundaryTube_div hA hε⟩,
    fun ⟨hcomp, hpos, htube⟩ ↦ isVanHoveSeq_euclidean_of_boundaryTube hcomp hpos htube⟩

/-- Every Euclidean van Hove sequence contains closed balls of arbitrarily large radius: for every
`R > 0`, there exist `n : ℕ` and `t : EuclideanSpace ℝ (Fin d)` with
`Metric.closedBall t R ⊆ A n`. -/
theorem IsVanHoveSeq.exists_closedBall_subset_euclidean {d : ℕ}
    {A : ℕ → Set (EuclideanSpace ℝ (Fin d))}
    (hA : IsVanHoveSeq (euclideanMultVolume d) A)
    {R : ℝ} (hR : 0 < R) :
    ∃ (n : ℕ) (t : EuclideanSpace ℝ (Fin d)), closedBall t R ⊆ A n := by
  let _ : IsFiniteMeasureOnCompacts (euclideanMultVolume d) :=
    isFiniteMeasureOnCompacts_euclideanMultVolume d
  by_contra hno
  push Not at hno
  have hsub : ∀ n, A n ⊆ boundaryTube R (A n) := by
    intro n t htA
    obtain ⟨w, hw_ball, hw_notA⟩ := not_subset.mp (hno n t)
    let γ : ℝ → EuclideanSpace ℝ (Fin d) := fun s ↦ t + s • (w - t)
    have hγ_cont : Continuous γ := by fun_prop
    have hconn : IsPreconnected (γ '' Icc 0 1) := isPreconnected_Icc.image γ hγ_cont.continuousOn
    obtain ⟨p, hp_img, hp_fr⟩ := hconn.inter_frontier_nonempty
      ⟨t, ⟨0, left_mem_Icc.mpr zero_le_one, by simp [γ]⟩, htA⟩
      ⟨w, ⟨1, right_mem_Icc.mpr zero_le_one, by simp [γ]⟩, hw_notA⟩
    obtain ⟨s, hs, rfl⟩ := hp_img
    refine mem_boundaryTube_of_dist_le hp_fr ?_
    have hdiff : t - γ s = (-s) • (w - t) := by
      calc t - (t + s • (w - t)) = -(s • (w - t)) := by abel
        _ = (-s) • (w - t) := (neg_smul s (w - t)).symm
    rw [dist_eq_norm, hdiff, norm_smul, Real.norm_eq_abs, abs_neg,
      abs_of_nonneg hs.1, ← dist_eq_norm]
    calc s * dist w t ≤ 1 * R :=
          mul_le_mul hs.2 (mem_closedBall.mp hw_ball) dist_nonneg zero_le_one
      _ = R := one_mul R
  have hev : ∀ᶠ n in atTop,
      (volume : Measure (EuclideanSpace ℝ (Fin d))).real (boundaryTube R (A n)) /
        (volume : Measure (EuclideanSpace ℝ (Fin d))).real (A n) < 1 :=
    (IsVanHoveSeq.tendsto_boundaryTube_div hA hR).eventually (gt_mem_nhds zero_lt_one)
  obtain ⟨n, hn⟩ := hev.exists
  have hpos : 0 < (volume : Measure (EuclideanSpace ℝ (Fin d))).real (A n) :=
    hA.measure_toReal_pos n
  have hle : (volume : Measure (EuclideanSpace ℝ (Fin d))).real (A n) ≤
      (volume : Measure (EuclideanSpace ℝ (Fin d))).real (boundaryTube R (A n)) :=
    measureReal_mono (hsub n) (measure_boundaryTube_ne_top (hA.isCompact n).isBounded)
  have hge : 1 ≤ (volume : Measure (EuclideanSpace ℝ (Fin d))).real (boundaryTube R (A n)) /
      (volume : Measure (EuclideanSpace ℝ (Fin d))).real (A n) :=
    (one_le_div hpos).mpr hle
  linarith

end EuclideanVanHove

end PaperLib.MeasureTheory

/-! ### 3. Point-count packing and covering bounds for Delone sets -/

namespace PaperLib.Delone

section DeloneCountBounds

private def coordCube {d : ℕ} (s : ℝ) (z : Fin d → ℤ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i : Fin d, (z i : ℝ) * s ≤ x i ∧ x i < ((z i : ℝ) + 1) * s}

private noncomputable def coordFloor {d : ℕ} (s : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    Fin d → ℤ :=
  fun i ↦ ⌊x i / s⌋

private lemma mem_coordCube_coordFloor {d : ℕ} {s : ℝ} (hs : 0 < s)
    (x : EuclideanSpace ℝ (Fin d)) :
    x ∈ coordCube s (coordFloor s x) := by
  intro i
  refine ⟨?_, ?_⟩
  · exact (le_div_iff₀ hs).mp (Int.floor_le (x i / s))
  · exact (div_lt_iff₀ hs).mp (Int.lt_floor_add_one (x i / s))

private lemma coordCube_pairwiseDisjoint {d : ℕ} {s : ℝ} (hs : 0 < s) :
    Pairwise fun z₁ z₂ : Fin d → ℤ ↦ Disjoint (coordCube s z₁) (coordCube s z₂) := by
  intro z₁ z₂ hne
  rw [disjoint_left]
  intro x hx₁ hx₂
  have hcoord : ∃ i, z₁ i ≠ z₂ i := by
    by_contra hall
    push Not at hall
    exact hne (funext hall)
  obtain ⟨i, hi⟩ := hcoord
  have h1 : (z₁ i : ℝ) * s < ((z₂ i : ℝ) + 1) * s := (hx₁ i).1.trans_lt (hx₂ i).2
  have h2 : (z₂ i : ℝ) * s < ((z₁ i : ℝ) + 1) * s := (hx₂ i).1.trans_lt (hx₁ i).2
  have h1' : (z₁ i : ℝ) < (z₂ i : ℝ) + 1 := lt_of_mul_lt_mul_right h1 hs.le
  have h2' : (z₂ i : ℝ) < (z₁ i : ℝ) + 1 := lt_of_mul_lt_mul_right h2 hs.le
  have hz1 : z₁ i < z₂ i + 1 := by exact_mod_cast h1'
  have hz2 : z₂ i < z₁ i + 1 := by exact_mod_cast h2'
  omega

private lemma abs_apply_sub_le_dist {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    |x i - y i| ≤ dist x y := by
  rw [EuclideanSpace.dist_eq]
  have hsq : |x i - y i| ^ 2 ≤ ∑ j : Fin d, dist (x j) (y j) ^ 2 := by
    rw [sq_abs]
    simpa [Real.dist_eq, sq_abs] using
      Finset.single_le_sum (f := fun j : Fin d ↦ (x j - y j) ^ 2)
        (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)
  calc |x i - y i| = Real.sqrt (|x i - y i| ^ 2) := (Real.sqrt_sq (abs_nonneg _)).symm
    _ ≤ Real.sqrt (∑ j : Fin d, dist (x j) (y j) ^ 2) := Real.sqrt_le_sqrt hsq

private lemma dist_le_sqrt_dim_mul_of_mem_coordCube {d : ℕ} {s : ℝ} (hs : 0 ≤ s)
    {z : Fin d → ℤ} {x y : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ coordCube s z) (hy : y ∈ coordCube s z) :
    dist x y ≤ Real.sqrt d * s := by
  have hsq : ∀ i : Fin d, (x i - y i) ^ 2 ≤ s ^ 2 := by
    intro i
    have habs : |x i - y i| ≤ s := by
      rw [abs_le]
      exact ⟨by linarith [(hx i).1, (hy i).2], by linarith [(hy i).1, (hx i).2]⟩
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs 2
  have hsum : ∑ i : Fin d, (x i - y i) ^ 2 ≤ (d : ℝ) * s ^ 2 := by
    calc ∑ i : Fin d, (x i - y i) ^ 2
        ≤ ∑ _ : Fin d, s ^ 2 := Finset.sum_le_sum fun i _ ↦ hsq i
      _ = (d : ℝ) * s ^ 2 := by simp
  rw [EuclideanSpace.dist_eq]
  have hsum' : ∑ i : Fin d, dist (x i) (y i) ^ 2 ≤ (d : ℝ) * s ^ 2 := by
    simpa [Real.dist_eq, sq_abs] using hsum
  calc Real.sqrt (∑ i : Fin d, dist (x i) (y i) ^ 2)
      ≤ Real.sqrt ((d : ℝ) * s ^ 2) := Real.sqrt_le_sqrt hsum'
    _ = Real.sqrt d * Real.sqrt (s ^ 2) := Real.sqrt_mul (Nat.cast_nonneg d) _
    _ = Real.sqrt d * s := by rw [Real.sqrt_sq hs]

private lemma measurableSet_coordCube {d : ℕ} (s : ℝ) (z : Fin d → ℤ) :
    MeasurableSet (coordCube s z) := by
  have heq : coordCube s z =
      ⋂ i : Fin d, {x : EuclideanSpace ℝ (Fin d) |
        (z i : ℝ) * s ≤ x i ∧ x i < ((z i : ℝ) + 1) * s} := by
    ext x
    simp [coordCube]
  rw [heq]
  refine MeasurableSet.iInter fun i ↦ ?_
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) :=
    (EuclideanSpace.proj i).continuous
  exact (measurableSet_le measurable_const hcont.measurable).inter
    (measurableSet_lt hcont.measurable measurable_const)

private lemma volume_coordCube {d : ℕ} {s : ℝ} (hs : 0 ≤ s) (z : Fin d → ℤ) :
    volume (coordCube s z) = ENNReal.ofReal (s ^ d) := by
  let box : Set (Fin d → ℝ) :=
    Set.pi Set.univ (fun i : Fin d ↦ Set.Ico ((z i : ℝ) * s) (((z i : ℝ) + 1) * s))
  have hbox_meas : MeasurableSet box :=
    MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico
  have hpre : coordCube s z = (@WithLp.ofLp 2 (Fin d → ℝ)) ⁻¹' box := by
    ext x
    simp [coordCube, box]
  rw [hpre, (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage hbox_meas.nullMeasurableSet]
  rw [volume_pi_pi]
  have hfac : ∀ i : Fin d, volume (Set.Ico ((z i : ℝ) * s) (((z i : ℝ) + 1) * s)) =
      ENNReal.ofReal s := fun i ↦ by
    rw [Real.volume_Ico]
    congr 1
    ring
  simp_rw [hfac, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact (ENNReal.ofReal_pow hs d).symm

private lemma coordCube_vadd_zero {d : ℕ} (s : ℝ) (z : Fin d → ℤ) :
    WithLp.toLp 2 (fun i : Fin d ↦ (z i : ℝ) * s) +ᵥ coordCube s 0 = coordCube s z := by
  ext x
  rw [mem_vadd_set_iff_neg_vadd_mem]
  simp only [coordCube, mem_ofPred_eq, Pi.zero_apply, Int.cast_zero, zero_mul, zero_add, one_mul,
    vadd_eq_add, PiLp.add_apply, PiLp.neg_apply]
  refine forall_congr' fun _ ↦ ⟨fun ⟨_, _⟩ ↦ ⟨by linarith, by linarith⟩,
    fun ⟨_, _⟩ ↦ ⟨by linarith, by linarith⟩⟩

private lemma bounded_coordFloor_finset {d : ℕ} {s : ℝ} (hs : 0 < s)
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE : IsBounded E) :
    ∃ Z : Finset (Fin d → ℤ), ∀ x ∈ E, coordFloor s x ∈ Z := by
  obtain ⟨R, hER⟩ := hE.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
  let M : ℝ := max R 0
  let I : Finset ℤ := Finset.Icc ⌊-M / s⌋ ⌈M / s⌉
  refine ⟨Fintype.piFinset fun _ : Fin d ↦ I, fun x hxE ↦ ?_⟩
  rw [Fintype.mem_piFinset]
  intro i
  rw [Finset.mem_Icc]
  have hxM : dist x 0 ≤ M := (mem_closedBall.mp (hER hxE)).trans (le_max_left R 0)
  have hxi : |x i| ≤ M := by
    simpa using (abs_apply_sub_le_dist x 0 i).trans hxM
  rw [abs_le] at hxi
  dsimp only [coordFloor]
  refine ⟨Int.floor_mono ((div_le_div_iff_of_pos_right hs).mpr hxi.1), ?_⟩
  have hle_ceil : (⌊x i / s⌋ : ℝ) ≤ (⌈M / s⌉ : ℝ) :=
    ((Int.floor_le (x i / s)).trans ((div_le_div_iff_of_pos_right hs).mpr hxi.2)).trans
      (Int.le_ceil (M / s))
  exact Int.cast_le.mp hle_ceil

/-- Any bounded subset of a proper metric space meets a Delone set in finitely many points. -/
theorem DeloneSet.finite_inter {X : Type*} [MetricSpace X] [ProperSpace X]
    (Λ : DeloneSet X) {E : Set X} (hE : IsBounded E) :
    (E ∩ (Λ : Set X)).Finite := by
  have hr : (0 : ℝ) < (Λ.packingRadius / 2 : ℝ≥0) := half_pos Λ.packingRadius_pos
  obtain ⟨t, -, ht_fin, ht_cov⟩ := hE.isCompact_closure.finite_cover_balls hr
  refine (ht_fin.biUnion (t := fun z ↦ ball z (Λ.packingRadius / 2 : ℝ≥0) ∩ (Λ : Set X))
    fun z _ ↦ ?_).subset ?_
  · refine Set.Subsingleton.finite fun x hx y hy ↦ ?_
    exact Λ.eq_of_mem_ball le_rfl hx.2 hy.2 hx.1 hy.1
  · intro x hx
    obtain ⟨z, hzt, hxz⟩ := mem_iUnion₂.mp (ht_cov (subset_closure hx.1))
    exact mem_iUnion₂.mpr ⟨z, hzt, hxz, hx.2⟩

/-- Upper packing bound for a Delone set `Λ` in `EuclideanSpace ℝ (Fin d)`: the number of points of
`Λ` in a bounded set `E` is bounded by `((2 * √d + 1) / r) ^ d` times the combined volume of `E`
and its `r`-boundary tube, where `r = Λ.packingRadius`. -/
theorem DeloneSet.ncard_inter_le {d : ℕ} (Λ : DeloneSet (EuclideanSpace ℝ (Fin d)))
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE : IsBounded E) :
    ((E ∩ (Λ : Set (EuclideanSpace ℝ (Fin d)))).ncard : ℝ) ≤
      (2 * Real.sqrt d + 1) ^ d / (Λ.packingRadius : ℝ) ^ d *
        (volume.real E + volume.real (boundaryTube Λ.packingRadius E)) := by
  classical
  let r : ℝ := Λ.packingRadius
  have hr : 0 < r := Λ.packingRadius_pos
  let c : ℝ := 2 * Real.sqrt d + 1
  have hc : 0 < c := by positivity
  let s : ℝ := r / c
  have hs : 0 < s := div_pos hr hc
  have h_inj_cube : ∀ z : Fin d → ℤ,
      (coordCube s z ∩ (Λ : Set (EuclideanSpace ℝ (Fin d)))).Subsingleton := by
    intro z x hx y hy
    by_contra hne
    have hlt : r < dist x y := Λ.packingRadius_lt_dist_of_mem_ne hx.2 hy.2 hne
    have hle : dist x y ≤ Real.sqrt d * s := dist_le_sqrt_dim_mul_of_mem_coordCube hs.le hx.1 hy.1
    have hlt2 : Real.sqrt d * s < r := by
      calc Real.sqrt d * s < c * s := mul_lt_mul_of_pos_right (by linarith) hs
        _ = r := mul_div_cancel₀ r hc.ne'
    linarith
  have h_cube_sub : ∀ z : Fin d → ℤ, (coordCube s z ∩ E).Nonempty →
      coordCube s z ⊆ E ∪ boundaryTube r E := by
    rintro z ⟨x₀, hx₀Q, hx₀E⟩ y hyQ
    by_cases hyE : y ∈ E
    · exact Or.inl hyE
    · refine Or.inr ?_
      let γ : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ y + t • (x₀ - y)
      have hγ_cont : Continuous γ := by fun_prop
      have hconn : IsPreconnected (γ '' Icc 0 1) := isPreconnected_Icc.image γ hγ_cont.continuousOn
      obtain ⟨p, hp_img, hp_fr⟩ := hconn.inter_frontier_nonempty
        ⟨x₀, ⟨1, right_mem_Icc.mpr zero_le_one, by simp [γ]⟩, hx₀E⟩
        ⟨y, ⟨0, left_mem_Icc.mpr zero_le_one, by simp [γ]⟩, hyE⟩
      obtain ⟨t, ht, rfl⟩ := hp_img
      refine mem_boundaryTube_of_dist_le hp_fr ?_
      have hdiff : y - γ t = (-t) • (x₀ - y) := by
        calc y - (y + t • (x₀ - y)) = -(t • (x₀ - y)) := by abel
          _ = (-t) • (x₀ - y) := (neg_smul t (x₀ - y)).symm
      rw [dist_eq_norm, hdiff, norm_smul, Real.norm_eq_abs, abs_neg,
        abs_of_nonneg ht.1, ← dist_eq_norm]
      calc t * dist x₀ y ≤ 1 * (Real.sqrt d * s) :=
            mul_le_mul ht.2 (dist_le_sqrt_dim_mul_of_mem_coordCube hs.le hx₀Q hyQ)
              dist_nonneg zero_le_one
        _ = Real.sqrt d * s := one_mul _
        _ ≤ c * s := mul_le_mul_of_nonneg_right (by linarith) hs.le
        _ = r := mul_div_cancel₀ r hc.ne'
  have hfin : (E ∩ (Λ : Set (EuclideanSpace ℝ (Fin d)))).Finite := DeloneSet.finite_inter Λ hE
  let P : Finset (EuclideanSpace ℝ (Fin d)) := hfin.toFinset
  let S : Finset (Fin d → ℤ) := P.image (coordFloor s)
  have hcard_le : (E ∩ (Λ : Set (EuclideanSpace ℝ (Fin d)))).ncard ≤ S.card := by
    have hP_coe : (P : Set (EuclideanSpace ℝ (Fin d))) =
        E ∩ (Λ : Set (EuclideanSpace ℝ (Fin d))) := hfin.coe_toFinset
    rw [← hP_coe, ncard_coe_finset]
    refine Finset.card_le_card_of_injOn (coordFloor s)
      (fun x hx ↦ Finset.mem_image_of_mem _ hx) fun x hx y hy hxy ↦ ?_
    rw [Finset.mem_coe, Set.Finite.mem_toFinset] at hx hy
    exact h_inj_cube (coordFloor s x) ⟨mem_coordCube_coordFloor hs x, hx.2⟩
      ⟨hxy ▸ mem_coordCube_coordFloor hs y, hy.2⟩
  have h_union_sub : (⋃ z ∈ S, coordCube s z) ⊆ E ∪ boundaryTube r E := by
    refine iUnion₂_subset fun z hzS ↦ ?_
    obtain ⟨x, hxP, rfl⟩ := Finset.mem_image.mp hzS
    rw [Set.Finite.mem_toFinset] at hxP
    exact h_cube_sub _ ⟨x, mem_coordCube_coordFloor hs x, hxP.1⟩
  have hmeas_union : volume (⋃ z ∈ S, coordCube s z) =
      (S.card : ℝ≥0∞) * ENNReal.ofReal (s ^ d) := by
    rw [measure_biUnion_finset (fun _ _ _ _ hne ↦ coordCube_pairwiseDisjoint hs hne)
      (fun z _ ↦ measurableSet_coordCube s z)]
    simp_rw [volume_coordCube hs.le]
    simp
  have hvol_le : (S.card : ℝ≥0∞) * ENNReal.ofReal (s ^ d) ≤
      volume E + volume (boundaryTube r E) := by
    rw [← hmeas_union]
    exact (measure_mono h_union_sub).trans (measure_union_le E (boundaryTube r E))
  have hE_ne_top : volume E ≠ ⊤ := hE.measure_lt_top.ne
  have hT_ne_top : volume (boundaryTube r E) ≠ ⊤ := measure_boundaryTube_ne_top hE
  have hreal_le : (S.card : ℝ) * s ^ d ≤ volume.real E + volume.real (boundaryTube r E) := by
    have h1 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hE_ne_top, hT_ne_top⟩) hvol_le
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (pow_nonneg hs.le d),
      ENNReal.toReal_add hE_ne_top hT_ne_top] at h1
    exact h1
  have hncard_real : ((E ∩ (Λ : Set (EuclideanSpace ℝ (Fin d)))).ncard : ℝ) ≤ (S.card : ℝ) := by
    exact_mod_cast hcard_le
  have hsd_pos : 0 < s ^ d := pow_pos hs d
  calc ((E ∩ (Λ : Set (EuclideanSpace ℝ (Fin d)))).ncard : ℝ)
      ≤ (S.card : ℝ) := hncard_real
    _ ≤ (volume.real E + volume.real (boundaryTube r E)) / s ^ d :=
        (le_div_iff₀ hsd_pos).mpr hreal_le
    _ = c ^ d / r ^ d * (volume.real E + volume.real (boundaryTube r E)) := by
        dsimp only [s]
        rw [div_pow, div_div_eq_mul_div]
        ring

/-- Lower covering bound for a Delone set `Λ` in `EuclideanSpace ℝ (Fin d)`: for any bounded
measurable set `E`, the number of points of `Λ` in `E` is bounded below by
`((1 / 3) / R) ^ d * (volume.real E - volume.real (PaperLib.Metric.boundaryTube R E))`, where
`R = Λ.coveringRadius`. -/
theorem DeloneSet.le_ncard_inter {d : ℕ} (Λ : DeloneSet (EuclideanSpace ℝ (Fin d)))
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE_bd : IsBounded E) (hE_meas : MeasurableSet E) :
    (1 / (3 : ℝ)) ^ d / (Λ.coveringRadius : ℝ) ^ d *
        (volume.real E - volume.real (boundaryTube Λ.coveringRadius E)) ≤
      ((E ∩ (Λ : Set (EuclideanSpace ℝ (Fin d)))).ncard : ℝ) := by
  classical
  let R : ℝ := Λ.coveringRadius
  have hR : 0 < R := Λ.coveringRadius_pos
  let L : ℝ := 3 * R
  have hL : 0 < L := by positivity
  by_cases hvol_small : volume.real E ≤ volume.real (boundaryTube R E)
  · have hnonpos : (1 / (3 : ℝ)) ^ d / R ^ d *
        (volume.real E - volume.real (boundaryTube R E)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hvol_small)
    exact hnonpos.trans (Nat.cast_nonneg _)
  · push Not at hvol_small
    let E₀ : Set (EuclideanSpace ℝ (Fin d)) := E \ boundaryTube R E
    have hE₀_meas : MeasurableSet E₀ := hE_meas.diff measurableSet_boundaryTube
    have hE₀_bd : IsBounded E₀ := hE_bd.subset sdiff_subset
    have hE_sub : E ⊆ E₀ ∪ boundaryTube R E := by
      intro x hx
      by_cases hxt : x ∈ boundaryTube R E
      · exact Or.inr hxt
      · exact Or.inl ⟨hx, hxt⟩
    have hE₀_ne_top : volume E₀ ≠ ⊤ := hE₀_bd.measure_lt_top.ne
    have hT_ne_top : volume (boundaryTube R E) ≠ ⊤ := measure_boundaryTube_ne_top hE_bd
    have hvol_E₀ : volume.real E - volume.real (boundaryTube R E) ≤ volume.real E₀ := by
      have h1 : volume E ≤ volume E₀ + volume (boundaryTube R E) :=
        (measure_mono hE_sub).trans (measure_union_le E₀ (boundaryTube R E))
      have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hE₀_ne_top, hT_ne_top⟩) h1
      rw [ENNReal.toReal_add hE₀_ne_top hT_ne_top,
        ← Measure.real_def, ← Measure.real_def, ← Measure.real_def] at h2
      linarith
    have hvol_E₀_pos : 0 < volume.real E₀ := by linarith
    let Q₀ : Set (EuclideanSpace ℝ (Fin d)) := coordCube L 0
    have hQ₀_meas : MeasurableSet Q₀ := measurableSet_coordCube L 0
    have hQ₀_vol : volume Q₀ = ENNReal.ofReal (L ^ d) := volume_coordCube hL.le 0
    let shift : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d) :=
      fun z ↦ WithLp.toLp 2 (fun i : Fin d ↦ (z i : ℝ) * L)
    obtain ⟨Zfin, hZfin⟩ := bounded_coordFloor_finset hL hE₀_bd
    have hE₀_decomp : E₀ = ⋃ z ∈ Zfin, (E₀ ∩ coordCube L z) := by
      refine Subset.antisymm (fun x hx ↦ ?_) (iUnion₂_subset fun _ _ ↦ inter_subset_left)
      exact mem_iUnion₂.mpr ⟨coordFloor L x, hZfin x hx, hx, mem_coordCube_coordFloor hL x⟩
    have hE₀_disj : Pairwise fun z₁ z₂ : Fin d → ℤ ↦
        Disjoint (E₀ ∩ coordCube L z₁) (E₀ ∩ coordCube L z₂) :=
      fun z₁ z₂ hne ↦ (coordCube_pairwiseDisjoint hL hne).mono inter_subset_right inter_subset_right
    have hE₀_term_meas : ∀ z : Fin d → ℤ, MeasurableSet (E₀ ∩ coordCube L z) :=
      fun z ↦ hE₀_meas.inter (measurableSet_coordCube L z)
    have hE₀_sum : volume E₀ = ∑ z ∈ Zfin, volume (E₀ ∩ coordCube L z) := by
      conv_lhs => rw [hE₀_decomp]
      exact measure_biUnion_finset (fun _ _ _ _ hne ↦ hE₀_disj hne) (fun z _ ↦ hE₀_term_meas z)
    have hterm_lint : ∀ z : Fin d → ℤ,
        volume (E₀ ∩ coordCube L z) =
          ∫⁻ t in Q₀, E₀.indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) (shift z + t) ∂volume := by
      intro z
      rw [← coordCube_vadd_zero L z]
      have hpre : E₀ ∩ (shift z +ᵥ Q₀) = (shift z + ·) '' (Q₀ ∩ ((shift z + ·) ⁻¹' E₀)) := by
        ext x
        simp only [mem_inter_iff, mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, mem_image,
          mem_preimage]
        refine ⟨fun ⟨hxE, hxQ⟩ ↦ ⟨-shift z + x, ⟨hxQ, by simpa using hxE⟩, by simp⟩, ?_⟩
        rintro ⟨t, ⟨htQ, htE⟩, rfl⟩
        exact ⟨htE, by simpa using htQ⟩
      have himg : (shift z + ·) '' (Q₀ ∩ ((shift z + ·) ⁻¹' E₀)) =
          (-shift z + ·) ⁻¹' (Q₀ ∩ ((shift z + ·) ⁻¹' E₀)) := by
        ext x
        simp only [mem_image, mem_preimage]
        exact ⟨fun ⟨t, ht, htx⟩ ↦ by subst htx; simpa using ht,
          fun hx ↦ ⟨-shift z + x, hx, by simp⟩⟩
      have hmeas_pre : MeasurableSet ((shift z + ·) ⁻¹' E₀) :=
        hE₀_meas.preimage (measurable_const_add _)
      rw [hpre, himg, measure_preimage_add, inter_comm,
        ← Measure.restrict_apply' hQ₀_meas, ← lintegral_indicator_one hmeas_pre]
      refine lintegral_congr fun t ↦ ?_
      by_cases htE : shift z + t ∈ E₀ <;> simp [htE]
    have h_sum_lint : ∀ s : Finset (Fin d → ℤ),
        (∑ z ∈ s,
            ∫⁻ t in Q₀, E₀.indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) (shift z + t) ∂volume) =
          ∫⁻ t in Q₀, (∑ z ∈ s,
            E₀.indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) (shift z + t)) ∂volume := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, ih]
        have ha_meas : Measurable
            (fun t : EuclideanSpace ℝ (Fin d) ↦
              E₀.indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) (shift a + t)) :=
          (measurable_const.indicator hE₀_meas).comp (measurable_const_add (shift a))
        simp_rw [Finset.sum_insert ha]
        exact (lintegral_add_left ha_meas _).symm
    have h_int_eq : volume E₀ =
        ∫⁻ t in Q₀, (∑ z ∈ Zfin,
          E₀.indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) (shift z + t)) ∂volume := by
      rw [hE₀_sum]
      simp_rw [hterm_lint]
      exact h_sum_lint Zfin
    let N : EuclideanSpace ℝ (Fin d) → ℕ :=
      fun t ↦ (Zfin.filter fun z ↦ shift z + t ∈ E₀).card
    have hsum_eq_N : ∀ t : EuclideanSpace ℝ (Fin d),
        (∑ z ∈ Zfin, E₀.indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) (shift z + t)) =
          (N t : ℝ≥0∞) := by
      intro t
      have h1 : ∀ z ∈ Zfin,
          E₀.indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) (shift z + t) =
            if shift z + t ∈ E₀ then (1 : ℝ≥0∞) else 0 := fun z _ ↦ by
        by_cases h : shift z + t ∈ E₀ <;> simp [h]
      rw [Finset.sum_congr rfl h1, ← Finset.sum_filter]
      simp [N]
    let thresh : ℝ := volume.real E₀ / L ^ d
    have hthresh_pos : 0 < thresh := div_pos hvol_E₀_pos (pow_pos hL d)
    have hex_t : ∃ t ∈ Q₀, thresh ≤ (N t : ℝ) := by
      by_contra hall
      push Not at hall
      let k : ℕ := Nat.ceil thresh - 1
      have hk_lt_ceil : k < Nat.ceil thresh :=
        Nat.sub_lt (Nat.ceil_pos.mpr hthresh_pos) zero_lt_one
      have hk_lt_thresh : (k : ℝ) < thresh := Nat.lt_ceil.mp hk_lt_ceil
      have hN_le_k : ∀ t ∈ Q₀, (N t : ℝ≥0∞) ≤ (k : ℝ≥0∞) := by
        intro t htQ
        have hlt_ceil : N t < Nat.ceil thresh := Nat.lt_ceil.mpr (hall t htQ)
        exact Nat.cast_le.mpr (Nat.le_pred_of_lt hlt_ceil)
      have hvol_bound : volume E₀ ≤ (k : ℝ≥0∞) * volume Q₀ := by
        rw [h_int_eq]
        simp_rw [hsum_eq_N]
        calc ∫⁻ t in Q₀, (N t : ℝ≥0∞) ∂volume
            ≤ ∫⁻ _ in Q₀, (k : ℝ≥0∞) ∂volume := setLIntegral_mono' hQ₀_meas hN_le_k
          _ = (k : ℝ≥0∞) * volume Q₀ := setLIntegral_const Q₀ (k : ℝ≥0∞)
      rw [hQ₀_vol, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg k)] at hvol_bound
      have hreal_bound := ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol_bound
      rw [ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg k) (pow_nonneg hL.le d)),
        ← Measure.real_def] at hreal_bound
      have hmul_lt : (k : ℝ) * L ^ d < thresh * L ^ d :=
        mul_lt_mul_of_pos_right hk_lt_thresh (pow_pos hL d)
      rw [div_mul_cancel₀ _ (pow_pos hL d).ne'] at hmul_lt
      linarith
    obtain ⟨t, _, ht_count⟩ := hex_t
    let S : Finset (Fin d → ℤ) := Zfin.filter fun z ↦ shift z + t ∈ E₀
    have hball_sub : ∀ z ∈ S, closedBall (shift z + t) R ⊆ E := by
      intro z hzS
      have hzE₀ : shift z + t ∈ E₀ := (Finset.mem_filter.mp hzS).2
      intro w hw_ball
      by_contra hw_notE
      let γ : ℝ → EuclideanSpace ℝ (Fin d) := fun s ↦ (shift z + t) + s • (w - (shift z + t))
      have hγ_cont : Continuous γ := by fun_prop
      have hconn : IsPreconnected (γ '' Icc 0 1) := isPreconnected_Icc.image γ hγ_cont.continuousOn
      obtain ⟨p, hp_img, hp_fr⟩ := hconn.inter_frontier_nonempty
        ⟨shift z + t, ⟨0, left_mem_Icc.mpr zero_le_one, by simp [γ]⟩, hzE₀.1⟩
        ⟨w, ⟨1, right_mem_Icc.mpr zero_le_one, by simp [γ]⟩, hw_notE⟩
      obtain ⟨s, hs, rfl⟩ := hp_img
      refine hzE₀.2 (mem_boundaryTube_of_dist_le hp_fr ?_)
      have hdiff : (shift z + t) - γ s = (-s) • (w - (shift z + t)) := by
        calc (shift z + t) - ((shift z + t) + s • (w - (shift z + t)))
            = -(s • (w - (shift z + t))) := by abel
          _ = (-s) • (w - (shift z + t)) := (neg_smul s _).symm
      rw [dist_eq_norm, hdiff, norm_smul, Real.norm_eq_abs, abs_neg,
        abs_of_nonneg hs.1, ← dist_eq_norm]
      calc s * dist w (shift z + t) ≤ 1 * R :=
            mul_le_mul hs.2 (mem_closedBall.mp hw_ball) dist_nonneg zero_le_one
        _ = R := one_mul R
    have hball_disj : Pairwise fun z₁ z₂ : Fin d → ℤ ↦
        Disjoint (closedBall (shift z₁ + t) R) (closedBall (shift z₂ + t) R) := by
      intro z₁ z₂ hne
      rw [disjoint_left]
      intro y hy₁ hy₂
      have hcoord : ∃ i, z₁ i ≠ z₂ i := by
        by_contra hall
        push Not at hall
        exact hne (funext hall)
      obtain ⟨i, hi⟩ := hcoord
      have hdist_ge : L ≤ dist (shift z₁ + t) (shift z₂ + t) := by
        have hcomp : |(shift z₁ + t) i - (shift z₂ + t) i| = |(z₁ i : ℝ) - (z₂ i : ℝ)| * L := by
          simp only [shift, PiLp.add_apply, add_sub_add_right_eq_sub,
            ← sub_mul, abs_mul, abs_of_pos hL]
        have hint_ge : (1 : ℝ) ≤ |(z₁ i : ℝ) - (z₂ i : ℝ)| := by
          have : (1 : ℤ) ≤ |z₁ i - z₂ i| := Int.one_le_abs (sub_ne_zero.mpr hi)
          exact_mod_cast this
        calc L = 1 * L := (one_mul L).symm
          _ ≤ |(z₁ i : ℝ) - (z₂ i : ℝ)| * L := mul_le_mul_of_nonneg_right hint_ge hL.le
          _ = |(shift z₁ + t) i - (shift z₂ + t) i| := hcomp.symm
          _ ≤ dist (shift z₁ + t) (shift z₂ + t) := abs_apply_sub_le_dist _ _ i
      have hdist_le : dist (shift z₁ + t) (shift z₂ + t) ≤ 2 * R := by
        calc dist (shift z₁ + t) (shift z₂ + t)
            ≤ dist y (shift z₁ + t) + dist y (shift z₂ + t) :=
              dist_triangle_left (shift z₁ + t) (shift z₂ + t) y
          _ ≤ R + R := add_le_add (mem_closedBall.mp hy₁) (mem_closedBall.mp hy₂)
          _ = 2 * R := (two_mul R).symm
      linarith
    have hex_pt : ∀ z ∈ S,
        ∃ y ∈ E ∩ (Λ : Set (EuclideanSpace ℝ (Fin d))), y ∈ closedBall (shift z + t) R := by
      intro z hzS
      obtain ⟨y, hyΛ, hy_dist⟩ := Λ.exists_dist_le_coveringRadius (shift z + t)
      have hy_ball : y ∈ closedBall (shift z + t) R := by
        rwa [mem_closedBall, dist_comm]
      exact ⟨y, ⟨hball_sub z hzS hy_ball, hyΛ⟩, hy_ball⟩
    let φ : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d) :=
      fun z ↦ if hz : z ∈ S then (hex_pt z hz).choose else 0
    have hφ_mem : ∀ z ∈ S, φ z ∈ E ∩ (Λ : Set (EuclideanSpace ℝ (Fin d))) := by
      intro z hzS
      simp only [φ, hzS, ↓reduceDIte]
      exact (hex_pt z hzS).choose_spec.1
    have hφ_ball : ∀ z ∈ S, φ z ∈ closedBall (shift z + t) R := by
      intro z hzS
      simp only [φ, hzS, ↓reduceDIte]
      exact (hex_pt z hzS).choose_spec.2
    have hφ_inj : Set.InjOn φ S := by
      intro z₁ hz₁ z₂ hz₂ hEq
      by_contra hne
      exact disjoint_left.mp (hball_disj hne) (hφ_ball z₁ hz₁) (hEq ▸ hφ_ball z₂ hz₂)
    have hcard_le : (S.card : ℝ) ≤
        ((E ∩ (Λ : Set (EuclideanSpace ℝ (Fin d)))).ncard : ℝ) := by
      have h1 : (S.image φ).card ≤ (E ∩ (Λ : Set (EuclideanSpace ℝ (Fin d)))).ncard := by
        rw [← ncard_coe_finset]
        refine Set.ncard_le_ncard ?_ (DeloneSet.finite_inter Λ hE_bd)
        intro y hy
        rw [Finset.mem_coe, Finset.mem_image] at hy
        obtain ⟨z, hzS, rfl⟩ := hy
        exact hφ_mem z hzS
      rw [Finset.card_image_of_injOn hφ_inj] at h1
      exact_mod_cast h1
    calc (1 / (3 : ℝ)) ^ d / R ^ d * (volume.real E - volume.real (boundaryTube R E))
        ≤ (1 / (3 : ℝ)) ^ d / R ^ d * volume.real E₀ := by gcongr
      _ = volume.real E₀ / L ^ d := by
          dsimp only [L]
          rw [mul_pow, one_div_pow, div_div, mul_comm_div, one_mul]
      _ = thresh := rfl
      _ ≤ (N t : ℝ) := ht_count
      _ = (S.card : ℝ) := rfl
      _ ≤ ((E ∩ (Λ : Set (EuclideanSpace ℝ (Fin d)))).ncard : ℝ) := hcard_le

end DeloneCountBounds

end PaperLib.Delone
