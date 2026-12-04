module

public import PaperLib.Geometry.Metric.GromovHausdorff.ScaledSimplex

import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# Diameter Bounds, Scaled Simplex Distances, and the Generalized Borsuk Criterion

This module develops quantitative Gromov–Hausdorff distance formulas involving diameters and scaled
equidistant simplexes, together with the Gromov–Hausdorff characterization of uniform
strict-diameter partitions (the generalized Borsuk partition problem):

1. **Singleton and diameter bounds**:
   - Exact distance to a singleton (`PaperLib.Metric.correspondenceEGHDist_punit_left`,
     `PaperLib.Metric.correspondenceEGHDist_punit_right`,
     `PaperLib.GromovHausdorff.ghDist_punit_left`,
     `PaperLib.GromovHausdorff.ghDist_punit_right`).
   - Diameter lower and upper bounds
     (`PaperLib.Metric.ofReal_half_abs_diam_sub_le_correspondenceEGHDist`,
     `PaperLib.GromovHausdorff.half_abs_diam_sub_le_ghDist`,
     `PaperLib.Metric.correspondenceEGHDist_le_half_max_diam`,
     `PaperLib.GromovHausdorff.ghDist_le_half_max_diam`).
2. **Large scaled simplexes (`m > |X|`)**:
   - Exact formula `2 * d_GH(λ Δ_m, X) = max{λ, diam(X) - λ}` whenever `#X < #α`
     (`PaperLib.Metric.correspondenceEGHDist_scaledSimplex_of_card_lt`,
     `PaperLib.Metric.correspondenceEGHDist_scaledSimplex_of_mk_lt`,
     `PaperLib.GromovHausdorff.ghDist_finSimplex_of_card_lt`).
3. **Uniform strict-diameter partitions and generalized Borsuk criterion**:
   - `PaperLib.Metric.IsStrictDiamPartition` and `PaperLib.Metric.IsStrictDiamFinPartition` with
     equivalence `PaperLib.Metric.isStrictDiamFinPartition_iff_isStrictDiamPartition`.
   - For `2 ≤ m ≤ #X` and `0 < λ < diam(X)`, `X` admits a uniform strict-diameter `m`-partition
     if and only if `2 * d_GH(λ Δ_m, X) < diam(X)`, and otherwise `2 * d_GH(λ Δ_m, X) = diam(X)`
     (`PaperLib.Metric.isStrictDiamPartition_iff_correspondenceEGHDist_lt`,
     `PaperLib.Metric.correspondenceEGHDist_eq_of_not_isStrictDiamPartition`,
     `PaperLib.GromovHausdorff.isStrictDiamFinPartition_iff_ghDist_lt`,
     `PaperLib.GromovHausdorff.two_mul_ghDist_eq_diam_of_not_isStrictDiamFinPartition`).
4. **Nontrivial witnesses on $\Delta_3$**:
   - Positive `m = 3` and negative `m = 2` partition and `ghDist` witnesses on `FinSimplex 3 1`.

## Main definitions

- `PaperLib.Metric.IsStrictDiamPartition`, `PaperLib.Metric.IsStrictDiamFinPartition`: cardinal-
  and finite-indexed uniform strict-diameter partitions.

## Main results

- `PaperLib.Metric.correspondenceEGHDist_punit_left`,
  `PaperLib.Metric.correspondenceEGHDist_punit_right`,
  `PaperLib.GromovHausdorff.ghDist_punit_left`, `PaperLib.GromovHausdorff.ghDist_punit_right`.
- `PaperLib.Metric.ofReal_half_abs_diam_sub_le_correspondenceEGHDist`,
  `PaperLib.GromovHausdorff.half_abs_diam_sub_le_ghDist`,
  `PaperLib.Metric.correspondenceEGHDist_le_half_max_diam`,
  `PaperLib.GromovHausdorff.ghDist_le_half_max_diam`.
- `PaperLib.Metric.correspondenceEGHDist_congr_left`,
  `PaperLib.Metric.correspondenceEGHDist_scaledSimplex_of_card_lt`,
  `PaperLib.Metric.correspondenceEGHDist_scaledSimplex_of_mk_lt`,
  `PaperLib.GromovHausdorff.ghDist_finSimplex_of_card_lt`.
- `PaperLib.Metric.isStrictDiamPartition_def`, `PaperLib.Metric.isStrictDiamPartition_iff`,
  `PaperLib.Metric.isStrictDiamPartition_iff_of_card_eq`,
  `PaperLib.Metric.isStrictDiamFinPartition_def`, `PaperLib.Metric.isStrictDiamFinPartition_iff`,
  `PaperLib.Metric.isStrictDiamFinPartition_iff_isStrictDiamPartition`.
- `PaperLib.Metric.isStrictDiamPartition_iff_correspondenceEGHDist_lt`,
  `PaperLib.Metric.correspondenceEGHDist_eq_of_not_isStrictDiamPartition`,
  `PaperLib.GromovHausdorff.isStrictDiamFinPartition_iff_ghDist_lt`,
  `PaperLib.GromovHausdorff.two_mul_ghDist_eq_diam_of_not_isStrictDiamFinPartition`.
- `PaperLib.Metric.isStrictDiamFinPartition_finSimplex_three`,
  `PaperLib.Metric.not_isStrictDiamFinPartition_finSimplex_two`,
  `PaperLib.GromovHausdorff.two_mul_ghDist_finSimplex_three_lt`,
  `PaperLib.GromovHausdorff.two_mul_ghDist_finSimplex_two_eq`.

## References

- Dmitri Burago, Yuri Burago, and Sergei Ivanov, *A Course in Metric Geometry*, Graduate Studies
  in Mathematics 33, American Mathematical Society, Providence, RI, 2001, `doi:10.1090/gsm/033`.
- Jiří Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer,
  New York, 2002, `doi:10.1007/978-1-4613-0039-7`.
- Jeff Kahn and Gil Kalai, *A counterexample to Borsuk's conjecture*, Bulletin of the American
  Mathematical Society 29 (1993), 60–62, `doi:10.1090/s0273-0979-1993-00398-7`.
- Facundo Mémoli, *Gromov–Wasserstein Distances and the Metric Approach to Object Matching*,
  Foundations of Computational Mathematics 11 (2011), 417–487, `doi:10.1007/s10208-011-9093-5`.
- Martin R. Bridson and André Haefliger, *Metric Spaces of Non-Positive Curvature*,
  Grundlehren der mathematischen Wissenschaften 319, Springer, Berlin, 1999,
  `doi:10.1007/978-3-662-12494-9`.
-/

public section

open Set
open scoped Cardinal ENNReal Function

universe u v w

namespace PaperLib.Metric

open _root_.Metric

/-! ### Singleton, Diameter Bounds, and Isometry Invariance -/

section DiameterBounds

private lemma edistortion_congr_left_le {A : Type u} {B : Type v} {X : Type w}
    [PseudoMetricSpace A] [PseudoMetricSpace B] [PseudoMetricSpace X]
    (e : A ≃ᵢ B) (R : Set (A × X)) :
    edistortion ((fun p : A × X ↦ (e p.1, p.2)) '' R) ≤ edistortion R := by
  rw [edistortion_le_iff]
  rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
  dsimp only
  rw [e.dist_eq p.1 q.1]
  exact edist_dist_le_edistortion hp hq

private lemma isCorrespondence_map_equiv_left {A : Type u} {B : Type v} {X : Type w}
    (e : A ≃ B) {R : Set (A × X)} (hR : IsCorrespondence R) :
    IsCorrespondence ((fun p : A × X ↦ (e p.1, p.2)) '' R) := by
  refine ⟨fun b ↦ ?_, fun x ↦ ?_⟩
  · obtain ⟨x, hx⟩ := hR.exists_right (e.symm b)
    exact ⟨x, (e.symm b, x), hx, by simp⟩
  · obtain ⟨a, ha⟩ := hR.exists_left x
    exact ⟨e a, (a, x), ha, rfl⟩

/-- Extended correspondence Gromov–Hausdorff distance is invariant under isometry equivalences in
the left factor. -/
theorem correspondenceEGHDist_congr_left {A : Type u} {B : Type v} {X : Type w}
    [PseudoMetricSpace A] [PseudoMetricSpace B] [PseudoMetricSpace X] (e : A ≃ᵢ B) :
    correspondenceEGHDist A X = correspondenceEGHDist B X := by
  rw [correspondenceEGHDist_def, correspondenceEGHDist_def]
  congr 1
  refine le_antisymm ?_ ?_
  · refine le_iInf₂ fun R hR ↦ ?_
    let R' : Set (A × X) := (fun p : B × X ↦ (e.symm p.1, p.2)) '' R
    have hR' : IsCorrespondence R' := isCorrespondence_map_equiv_left e.symm.toEquiv hR
    exact iInf₂_le_of_le R' hR' (edistortion_congr_left_le e.symm R)
  · refine le_iInf₂ fun R hR ↦ ?_
    let R' : Set (B × X) := (fun p : A × X ↦ (e p.1, p.2)) '' R
    have hR' : IsCorrespondence R' := isCorrespondence_map_equiv_left e.toEquiv hR
    exact iInf₂_le_of_le R' hR' (edistortion_congr_left_le e R)

/-- Extended correspondence Gromov–Hausdorff distance from a singleton `PUnit` on the left to
any nonempty pseudometric space `X` equals half the extended diameter of `X`. -/
theorem correspondenceEGHDist_punit_left {X : Type u} [PseudoMetricSpace X] [Nonempty X] :
    correspondenceEGHDist PUnit.{v + 1} X = ediam (Set.univ : Set X) / 2 := by
  rw [correspondenceEGHDist_def]
  congr 1
  have huniv_corr : IsCorrespondence (Set.univ : Set (PUnit.{v + 1} × X)) :=
    ⟨fun _ ↦ ⟨Classical.arbitrary X, Set.mem_univ _⟩, fun _ ↦ ⟨PUnit.unit, Set.mem_univ _⟩⟩
  have huniv_edis :
      edistortion (Set.univ : Set (PUnit.{v + 1} × X)) = ediam (Set.univ : Set X) := by
    refine le_antisymm (edistortion_le_iff.mpr fun p _ q _ ↦ ?_) (ediam_le_iff.mpr fun x _ y _ ↦ ?_)
    · have hsub : dist p.1 q.1 = 0 := by rw [Subsingleton.elim p.1 q.1, dist_self]
      rw [hsub, edist_dist, Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg dist_nonneg,
        ← edist_dist]
      exact edist_le_ediam_of_mem (Set.mem_univ _) (Set.mem_univ _)
    · have hmem₁ : (PUnit.unit, x) ∈ (Set.univ : Set (PUnit.{v + 1} × X)) := Set.mem_univ _
      have hmem₂ : (PUnit.unit, y) ∈ (Set.univ : Set (PUnit.{v + 1} × X)) := Set.mem_univ _
      have hed := edist_dist_le_edistortion hmem₁ hmem₂
      simpa only [dist_self, edist_dist, Real.dist_eq, zero_sub, abs_neg,
        abs_of_nonneg dist_nonneg] using hed
  refine le_antisymm ?_ (le_iInf₂ fun R hR ↦ ?_)
  · exact iInf₂_le_of_le Set.univ huniv_corr huniv_edis.le
  · have hReq : R = Set.univ := by
      refine Set.eq_univ_iff_forall.mpr fun ⟨u, x⟩ ↦ ?_
      obtain ⟨u', hu'⟩ := hR.exists_left x
      rwa [Subsingleton.elim u u']
    rw [hReq, huniv_edis]

/-- Extended correspondence Gromov–Hausdorff distance from a nonempty pseudometric space `X` to a
singleton `PUnit` on the right equals half the extended diameter of `X`. -/
theorem correspondenceEGHDist_punit_right {X : Type u} [PseudoMetricSpace X] [Nonempty X] :
    correspondenceEGHDist X PUnit.{v + 1} = ediam (Set.univ : Set X) / 2 := by
  rw [correspondenceEGHDist_comm, correspondenceEGHDist_punit_left]

private lemma ediam_univ_eq_ofReal_diam {X : Type*} [PseudoMetricSpace X] [BoundedSpace X] :
    ediam (Set.univ : Set X) = ENNReal.ofReal (diam (Set.univ : Set X)) := by
  rw [diam, ENNReal.ofReal_toReal BoundedSpace.bounded_univ.ediam_ne_top]

/-- For bounded nonempty pseudometric spaces `X` and `Y`,
`(1 / 2) * |diam X - diam Y|` (embedded in `[0, ∞]`) bounds `correspondenceEGHDist X Y` below. -/
theorem ofReal_half_abs_diam_sub_le_correspondenceEGHDist {X : Type u} {Y : Type v}
    [PseudoMetricSpace X] [BoundedSpace X] [Nonempty X]
    [PseudoMetricSpace Y] [BoundedSpace Y] [Nonempty Y] :
    ENNReal.ofReal ((1 / 2) * |diam (Set.univ : Set X) - diam (Set.univ : Set Y)|) ≤
      correspondenceEGHDist X Y := by
  have huniv : IsCorrespondence (Set.univ : Set (X × Y)) :=
    ⟨fun _ ↦ ⟨Classical.arbitrary Y, Set.mem_univ _⟩,
      fun _ ↦ ⟨Classical.arbitrary X, Set.mem_univ _⟩⟩
  have hfin_dist : correspondenceEGHDist X Y ≠ ⊤ := by
    rw [correspondenceEGHDist_def]
    refine ne_top_of_le_ne_top (ENNReal.div_ne_top
      (edistortion_ne_top_of_boundedSpace (Set.univ : Set (X × Y))) two_ne_zero) ?_
    gcongr
    exact iInf₂_le Set.univ huniv
  have htri₁ : correspondenceEGHDist PUnit.{1} X ≤
      correspondenceEGHDist PUnit.{1} Y + correspondenceEGHDist Y X :=
    correspondenceEGHDist_triangle PUnit.{1} Y X
  have htri₂ : correspondenceEGHDist PUnit.{1} Y ≤
      correspondenceEGHDist PUnit.{1} X + correspondenceEGHDist X Y :=
    correspondenceEGHDist_triangle PUnit.{1} X Y
  rw [correspondenceEGHDist_punit_left, correspondenceEGHDist_punit_left,
    correspondenceEGHDist_comm Y X, ediam_univ_eq_ofReal_diam,
    ediam_univ_eq_ofReal_diam] at htri₁
  rw [correspondenceEGHDist_punit_left, correspondenceEGHDist_punit_left,
    ediam_univ_eq_ofReal_diam, ediam_univ_eq_ofReal_diam] at htri₂
  have hdiv : ∀ r : ℝ, 0 ≤ r → ENNReal.ofReal r / 2 = ENNReal.ofReal (r / 2) := fun r _ ↦ by
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_div_of_pos zero_lt_two]
  rw [hdiv _ diam_nonneg, hdiv _ diam_nonneg] at htri₁ htri₂
  have hsub₁ : diam (Set.univ : Set X) / 2 - diam (Set.univ : Set Y) / 2 ≤
      (correspondenceEGHDist X Y).toReal := by
    have hto := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, hfin_dist⟩)
      htri₁
    rw [ENNReal.toReal_add ENNReal.ofReal_ne_top hfin_dist,
      ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)] at hto
    linarith
  have hsub₂ : diam (Set.univ : Set Y) / 2 - diam (Set.univ : Set X) / 2 ≤
      (correspondenceEGHDist X Y).toReal := by
    have hto := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, hfin_dist⟩)
      htri₂
    rw [ENNReal.toReal_add ENNReal.ofReal_ne_top hfin_dist,
      ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)] at hto
    linarith
  have habs2 : |diam (Set.univ : Set X) - diam (Set.univ : Set Y)| ≤
      2 * (correspondenceEGHDist X Y).toReal :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  have habs : (1 / 2) * |diam (Set.univ : Set X) - diam (Set.univ : Set Y)| ≤
      (correspondenceEGHDist X Y).toReal := by
    linarith
  rw [← ENNReal.ofReal_toReal hfin_dist]
  exact ENNReal.ofReal_le_ofReal habs

/-- For bounded nonempty pseudometric spaces `X` and `Y`, `correspondenceEGHDist X Y` is at most
`(1 / 2) * max (diam X) (diam Y)` (embedded in `[0, ∞]`). -/
theorem correspondenceEGHDist_le_half_max_diam {X : Type u} {Y : Type v}
    [PseudoMetricSpace X] [BoundedSpace X] [Nonempty X]
    [PseudoMetricSpace Y] [BoundedSpace Y] [Nonempty Y] :
    correspondenceEGHDist X Y ≤
      ENNReal.ofReal ((1 / 2) * max (diam (Set.univ : Set X)) (diam (Set.univ : Set Y))) := by
  have huniv : IsCorrespondence (Set.univ : Set (X × Y)) :=
    ⟨fun _ ↦ ⟨Classical.arbitrary Y, Set.mem_univ _⟩,
      fun _ ↦ ⟨Classical.arbitrary X, Set.mem_univ _⟩⟩
  have hedis : edistortion (Set.univ : Set (X × Y)) ≤
      ENNReal.ofReal (max (diam (Set.univ : Set X)) (diam (Set.univ : Set Y))) := by
    refine edistortion_le_iff.mpr fun p _ q _ ↦ ?_
    have hx : dist p.1 q.1 ≤ diam (Set.univ : Set X) :=
      dist_le_diam_of_mem BoundedSpace.bounded_univ (Set.mem_univ _) (Set.mem_univ _)
    have hy : dist p.2 q.2 ≤ diam (Set.univ : Set Y) :=
      dist_le_diam_of_mem BoundedSpace.bounded_univ (Set.mem_univ _) (Set.mem_univ _)
    rw [edist_dist, Real.dist_eq]
    refine ENNReal.ofReal_le_ofReal (abs_le.mpr ⟨?_, ?_⟩)
    · linarith [(dist_nonneg : 0 ≤ dist p.1 q.1),
        le_max_right (diam (Set.univ : Set X)) (diam (Set.univ : Set Y))]
    · linarith [(dist_nonneg : 0 ≤ dist p.2 q.2),
        le_max_left (diam (Set.univ : Set X)) (diam (Set.univ : Set Y))]
  rw [correspondenceEGHDist_def]
  calc
    (⨅ (R : Set (X × Y)) (_ : IsCorrespondence R), edistortion R) / 2
      ≤ edistortion (Set.univ : Set (X × Y)) / 2 := by
        gcongr
        exact iInf₂_le Set.univ huniv
    _ ≤ ENNReal.ofReal (max (diam (Set.univ : Set X)) (diam (Set.univ : Set Y))) / 2 := by
        gcongr
    _ = ENNReal.ofReal ((1 / 2) * max (diam (Set.univ : Set X)) (diam (Set.univ : Set Y))) := by
        rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_div_of_pos zero_lt_two, one_div,
          inv_mul_eq_div]

end DiameterBounds

/-! ### Large Scaled Simplex Distance Formula -/

section LargeSimplex

/-- For any bounded nonempty pseudometric space `X`, type `α` with `#X < #α` (across universes),
and `0 ≤ lam`, `correspondenceEGHDist (ScaledSimplex α lam) X` equals
`ENNReal.ofReal (max lam (diam (Set.univ : Set X) - lam) / 2)`. -/
theorem correspondenceEGHDist_scaledSimplex_of_card_lt {X : Type u} [PseudoMetricSpace X]
    [BoundedSpace X] [Nonempty X] {α : Type v}
    (hcard : Cardinal.lift.{v, u} #X < Cardinal.lift.{u, v} #α)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    correspondenceEGHDist (ScaledSimplex α lam) X =
      ENNReal.ofReal (max lam (diam (Set.univ : Set X) - lam) / 2) := by
  have hX_pos : (0 : Cardinal.{u}) < #X := pos_iff_ne_zero.mpr (Cardinal.mk_ne_zero X)
  have h1X : (1 : Cardinal.{u}) ≤ #X := Cardinal.one_le_iff_pos.mpr hX_pos
  have h1 : (1 : Cardinal.{max u v}) < Cardinal.lift.{u, v} #α := by
    have hlift : Cardinal.lift.{v, u} (1 : Cardinal.{u}) ≤ Cardinal.lift.{v, u} #X :=
      Cardinal.lift_le.mpr h1X
    rw [Cardinal.lift_one] at hlift
    exact hlift.trans_lt hcard
  have hα_nontriv : Nontrivial α := by
    rw [← Cardinal.one_lt_iff_nontrivial]
    have h1' : Cardinal.lift.{u, v} 1 < Cardinal.lift.{u, v} #α := by
      simpa only [Cardinal.lift_one] using h1
    exact Cardinal.lift_lt.mp h1'
  have hdiamS : diam (Set.univ : Set (ScaledSimplex α lam)) = lam :=
    ScaledSimplex.diam_univ_eq hlam
  refine le_antisymm ?_ ?_
  · obtain ⟨ι⟩ := Cardinal.lift_mk_le'.mp hcard.le
    let x₀ : X := Classical.arbitrary X
    let f : α → X := fun a ↦
      @Function.invFun X α ⟨x₀⟩ ι a
    have hf_surj : Function.Surjective f := fun x ↦ by
      refine ⟨ι x, ?_⟩
      change Function.invFun ι (ι x) = x
      exact Function.leftInverse_invFun ι.injective x
    let R : Set (ScaledSimplex α lam × X) := {p | p.2 = f p.1.val}
    have hR : IsCorrespondence R :=
      ⟨fun a ↦ ⟨f a.val, rfl⟩, fun x ↦ let ⟨a, ha⟩ := hf_surj x; ⟨⟨a⟩, ha.symm⟩⟩
    have hedis : edistortion R ≤
        ENNReal.ofReal (max lam (diam (Set.univ : Set X) - lam)) := by
      refine edistortion_le_iff.mpr fun p hp q hq ↦ ?_
      have hp' : p.2 = f p.1.val := hp
      have hq' : q.2 = f q.1.val := hq
      rw [edist_dist, Real.dist_eq]
      refine ENNReal.ofReal_le_ofReal ?_
      by_cases hpq : p.1 = q.1
      · have hfx : f p.1.val = f q.1.val := by rw [hpq]
        rw [hpq, dist_self, hp', hq', hfx, dist_self, sub_self, abs_zero]
        exact le_trans hlam (le_max_left _ _)
      · rw [ScaledSimplex.dist_eq_of_ne_of_nonneg hpq hlam]
        have hx : dist p.2 q.2 ≤ diam (Set.univ : Set X) :=
          dist_le_diam_of_mem BoundedSpace.bounded_univ (Set.mem_univ _) (Set.mem_univ _)
        rw [abs_le]
        exact ⟨by linarith [le_max_right lam (diam (Set.univ : Set X) - lam)],
          by linarith [(dist_nonneg : 0 ≤ dist p.2 q.2),
            le_max_left lam (diam (Set.univ : Set X) - lam)]⟩
    rw [correspondenceEGHDist_def]
    calc
      (⨅ (S : Set (ScaledSimplex α lam × X)) (_ : IsCorrespondence S), edistortion S) / 2
        ≤ edistortion R / 2 := by
          gcongr
          exact iInf₂_le R hR
      _ ≤ ENNReal.ofReal (max lam (diam (Set.univ : Set X) - lam)) / 2 := by gcongr
      _ = ENNReal.ofReal (max lam (diam (Set.univ : Set X) - lam) / 2) := by
          rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_div_of_pos zero_lt_two]
  · have h_diam : ENNReal.ofReal ((diam (Set.univ : Set X) - lam) / 2) ≤
        correspondenceEGHDist (ScaledSimplex α lam) X := by
      have hlow := ofReal_half_abs_diam_sub_le_correspondenceEGHDist
        (X := ScaledSimplex α lam) (Y := X)
      rw [hdiamS] at hlow
      refine le_trans (ENNReal.ofReal_le_ofReal ?_) hlow
      rw [one_div, inv_mul_eq_div]
      gcongr
      calc
        diam (Set.univ : Set X) - lam = -(lam - diam (Set.univ : Set X)) := by ring
        _ ≤ |lam - diam (Set.univ : Set X)| := neg_le_abs _
    have h_lam : ENNReal.ofReal (lam / 2) ≤ correspondenceEGHDist (ScaledSimplex α lam) X := by
      rw [correspondenceEGHDist_def]
      have hdiv : ENNReal.ofReal (lam / 2) = ENNReal.ofReal lam / 2 := by
        rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_div_of_pos zero_lt_two]
      rw [hdiv]
      gcongr
      refine le_iInf₂ fun R hR ↦ ?_
      let g : α → X := fun a ↦ (hR.exists_right ⟨a⟩).choose
      have hg : ∀ a : α, (⟨a⟩, g a) ∈ R := fun a ↦ (hR.exists_right ⟨a⟩).choose_spec
      have hnotinj : ¬ Function.Injective g := fun hinj ↦ by
        have hle : Cardinal.lift.{u, v} #α ≤ Cardinal.lift.{v, u} #X :=
          Cardinal.lift_mk_le'.mpr ⟨⟨g, hinj⟩⟩
        exact not_le_of_gt hcard hle
      rw [Function.Injective] at hnotinj
      push Not at hnotinj
      obtain ⟨a₁, a₂, hga, hne⟩ := hnotinj
      have hSne : (⟨a₁⟩ : ScaledSimplex α lam) ≠ ⟨a₂⟩ := fun h ↦ hne (ScaledSimplex.mk.inj h)
      have hed := edist_dist_le_edistortion (hg a₁) (hg a₂)
      dsimp only at hed
      rw [ScaledSimplex.dist_eq_of_ne_of_nonneg hSne hlam, hga, dist_self, edist_dist,
        Real.dist_eq, sub_zero, abs_of_nonneg hlam] at hed
      exact hed
    rcases le_total lam (diam (Set.univ : Set X) - lam) with hle | hle
    · simpa only [max_eq_right hle] using h_diam
    · simpa only [max_eq_left hle] using h_lam

/-- Same-universe specialization of
`PaperLib.Metric.correspondenceEGHDist_scaledSimplex_of_card_lt`. -/
theorem correspondenceEGHDist_scaledSimplex_of_mk_lt {X α : Type u} [PseudoMetricSpace X]
    [BoundedSpace X] [Nonempty X] (hcard : #X < #α) {lam : ℝ} (hlam : 0 ≤ lam) :
    correspondenceEGHDist (ScaledSimplex α lam) X =
      ENNReal.ofReal (max lam (diam (Set.univ : Set X) - lam) / 2) :=
  correspondenceEGHDist_scaledSimplex_of_card_lt (by simpa only [Cardinal.lift_id] using hcard) hlam

end LargeSimplex

/-! ### Uniform Strict-Diameter Partitions and the Generalized Borsuk Criterion -/

section StrictDiamPartition

/-- A pseudometric space `X` admits a *uniform strict-diameter `m`-partition* if `X` can be
partitioned into `m` nonempty pairwise disjoint subsets whose diameters are uniformly bounded away
from `diam (Set.univ : Set X)` by some `ε > 0`. -/
def IsStrictDiamPartition (X : Type u) [PseudoMetricSpace X] (m : Cardinal.{u}) : Prop :=
  ∃ (ι : Type u), #ι = m ∧ ∃ (P : ι → Set X) (ε : ℝ),
    0 < ε ∧ Pairwise (Disjoint on P) ∧ (⋃ i, P i) = Set.univ ∧
      (∀ i, (P i).Nonempty) ∧ ∀ i, diam (P i) ≤ diam (Set.univ : Set X) - ε

/-- Equational unfolding of `PaperLib.Metric.IsStrictDiamPartition`. -/
theorem isStrictDiamPartition_def (X : Type u) [PseudoMetricSpace X] (m : Cardinal.{u}) :
    IsStrictDiamPartition X m =
      (∃ (ι : Type u), #ι = m ∧ ∃ (P : ι → Set X) (ε : ℝ),
        0 < ε ∧ Pairwise (Disjoint on P) ∧ (⋃ i, P i) = Set.univ ∧
          (∀ i, (P i).Nonempty) ∧ ∀ i, diam (P i) ≤ diam (Set.univ : Set X) - ε) := by
  rfl

/-- Logical characterization of `PaperLib.Metric.IsStrictDiamPartition`. -/
@[grind =]
theorem isStrictDiamPartition_iff {X : Type u} [PseudoMetricSpace X] {m : Cardinal.{u}} :
    IsStrictDiamPartition X m ↔
      ∃ (ι : Type u), #ι = m ∧ ∃ (P : ι → Set X) (ε : ℝ),
        0 < ε ∧ Pairwise (Disjoint on P) ∧ (⋃ i, P i) = Set.univ ∧
          (∀ i, (P i).Nonempty) ∧ ∀ i, diam (P i) ≤ diam (Set.univ : Set X) - ε := by
  exact Iff.rfl

/-- Characterization of `PaperLib.Metric.IsStrictDiamPartition X m` using any fixed index type `α`
of cardinality `m`. -/
theorem isStrictDiamPartition_iff_of_card_eq {X : Type u} [PseudoMetricSpace X]
    {m : Cardinal.{u}} {α : Type u} (hα : #α = m) :
    IsStrictDiamPartition X m ↔
      ∃ (P : α → Set X) (ε : ℝ),
        0 < ε ∧ Pairwise (Disjoint on P) ∧ (⋃ a, P a) = Set.univ ∧
          (∀ a, (P a).Nonempty) ∧ ∀ a, diam (P a) ≤ diam (Set.univ : Set X) - ε := by
  refine ⟨?_, fun ⟨P, ε, hε⟩ ↦ ⟨α, hα, P, ε, hε⟩⟩
  rintro ⟨ι, hι, P, ε, hε, hdisj, huniv, hne, hdiam⟩
  obtain ⟨e⟩ := Cardinal.eq.mp (hα.trans hι.symm)
  refine ⟨P ∘ e, ε, hε, fun a b hab ↦ hdisj (e.injective.ne hab), ?_, fun a ↦ hne (e a),
    fun a ↦ hdiam (e a)⟩
  rw [← huniv]
  ext x
  simp only [Set.mem_iUnion, Function.comp_apply]
  exact ⟨fun ⟨a, ha⟩ ↦ ⟨e a, ha⟩, fun ⟨i, hi⟩ ↦ ⟨e.symm i, by simpa using hi⟩⟩

/-- A pseudometric space `X` admits a *uniform strict-diameter `m`-partition* for `m : ℕ` if
`X` can be partitioned into `m` nonempty pairwise disjoint subsets whose diameters are uniformly
bounded away from `diam (Set.univ : Set X)` by some `ε > 0`. -/
def IsStrictDiamFinPartition (X : Type*) [PseudoMetricSpace X] (m : ℕ) : Prop :=
  ∃ (P : Fin m → Set X) (ε : ℝ),
    0 < ε ∧ Pairwise (Disjoint on P) ∧ (⋃ i, P i) = Set.univ ∧
      (∀ i, (P i).Nonempty) ∧ ∀ i, diam (P i) ≤ diam (Set.univ : Set X) - ε

/-- Equational unfolding of `PaperLib.Metric.IsStrictDiamFinPartition`. -/
theorem isStrictDiamFinPartition_def (X : Type*) [PseudoMetricSpace X] (m : ℕ) :
    IsStrictDiamFinPartition X m =
      (∃ (P : Fin m → Set X) (ε : ℝ),
        0 < ε ∧ Pairwise (Disjoint on P) ∧ (⋃ i, P i) = Set.univ ∧
          (∀ i, (P i).Nonempty) ∧ ∀ i, diam (P i) ≤ diam (Set.univ : Set X) - ε) := by
  rfl

/-- Logical characterization of `PaperLib.Metric.IsStrictDiamFinPartition`. -/
@[grind =]
theorem isStrictDiamFinPartition_iff {X : Type*} [PseudoMetricSpace X] {m : ℕ} :
    IsStrictDiamFinPartition X m ↔
      ∃ (P : Fin m → Set X) (ε : ℝ),
        0 < ε ∧ Pairwise (Disjoint on P) ∧ (⋃ i, P i) = Set.univ ∧
          (∀ i, (P i).Nonempty) ∧ ∀ i, diam (P i) ≤ diam (Set.univ : Set X) - ε := by
  exact Iff.rfl

/-- Equivalence between finite-indexed `IsStrictDiamFinPartition X m` and cardinal-indexed
`IsStrictDiamPartition X (m : Cardinal.{u})`. -/
theorem isStrictDiamFinPartition_iff_isStrictDiamPartition {X : Type u} [PseudoMetricSpace X]
    {m : ℕ} :
    IsStrictDiamFinPartition X m ↔ IsStrictDiamPartition X (m : Cardinal.{u}) := by
  have hcard : #(ULift.{u} (Fin m)) = (m : Cardinal.{u}) := by simp
  rw [isStrictDiamPartition_iff_of_card_eq hcard]
  constructor
  · rintro ⟨P, ε, hε, hdisj, huniv, hne, hdiam⟩
    refine ⟨fun a ↦ P a.down, ε, hε, fun a b hab ↦ hdisj (fun h ↦ hab (ULift.down_injective h)),
      ?_, fun a ↦ hne a.down, fun a ↦ hdiam a.down⟩
    rw [← huniv]
    ext x
    simp only [Set.mem_iUnion]
    exact ⟨fun ⟨a, ha⟩ ↦ ⟨a.down, ha⟩, fun ⟨i, hi⟩ ↦ ⟨⟨i⟩, hi⟩⟩
  · rintro ⟨P, ε, hε, hdisj, huniv, hne, hdiam⟩
    refine ⟨fun i ↦ P ⟨i⟩, ε, hε, fun i j hij ↦ hdisj (fun h ↦ hij (congrArg ULift.down h)), ?_,
      fun i ↦ hne ⟨i⟩, fun i ↦ hdiam ⟨i⟩⟩
    rw [← huniv]
    ext x
    simp only [Set.mem_iUnion]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨⟨i⟩, hi⟩, fun ⟨a, ha⟩ ↦ ⟨a.down, ha⟩⟩

private lemma exists_nonempty_partition_of_partition {X : Type u} [PseudoMetricSpace X]
    [BoundedSpace X] {α : Type u} (hle : #α ≤ #X) (Q : α → Set X)
    (hdisj : Pairwise (Disjoint on Q)) (huniv : (⋃ a, Q a) = Set.univ)
    {r : ℝ} (hr0 : 0 ≤ r) (hdiam : ∀ a, diam (Q a) ≤ r) :
    ∃ P : α → Set X,
      Pairwise (Disjoint on P) ∧ (⋃ a, P a) = Set.univ ∧
        (∀ a, (P a).Nonempty) ∧ ∀ a, diam (P a) ≤ r := by
  classical
  let A₁ : Type u := {a : α // (Q a).Nonempty}
  let A₀ : Type u := {a : α // ¬ (Q a).Nonempty}
  have heα : A₁ ⊕ A₀ ≃ α := Equiv.sumCompl (fun a ↦ (Q a).Nonempty)
  have hmα : #A₁ + #A₀ = #α := by
    rw [Cardinal.add_def]
    exact heα.cardinal_eq
  let f : A₁ → X := fun a ↦ a.2.choose
  have hf : ∀ a : A₁, f a ∈ Q a.1 := fun a ↦ a.2.choose_spec
  have hf_inj : Function.Injective f := by
    intro a b hab
    by_contra hne
    have hdis := hdisj (fun h ↦ hne (Subtype.ext h))
    exact Set.disjoint_left.mp hdis (hf a) (hab ▸ hf b)
  let Y : Type u := {x : X // x ∉ Set.range f}
  have heX : A₁ ⊕ Y ≃ X :=
    ((Equiv.ofInjective f hf_inj).sumCongr (Equiv.refl Y)).trans
      (Equiv.Set.sumCompl (Set.range f))
  have hmX : #A₁ + #Y = #X := by
    rw [Cardinal.add_def]
    exact heX.cardinal_eq
  rcases le_or_gt #A₀ #Y with hAY | hYA
  · obtain ⟨g₀⟩ := (Cardinal.le_def A₀ Y).mp hAY
    let g : A₀ → X := fun a ↦ (g₀ a).1
    have hg_inj : Function.Injective g := Subtype.val_injective.comp g₀.injective
    have hg_not_f : ∀ a : A₀, g a ∉ Set.range f := fun a ↦ (g₀ a).2
    let P : α → Set X := fun a ↦
      if h : (Q a).Nonempty then Q a \ Set.range g else {g ⟨a, h⟩}
    refine ⟨P, fun a b hab ↦ ?_, ?_, fun a ↦ ?_, fun a ↦ ?_⟩
    · dsimp only [Function.onFun, P]
      by_cases ha : (Q a).Nonempty <;> by_cases hb : (Q b).Nonempty
      · rw [dite_eq_left ha, dite_eq_left hb]
        exact (hdisj hab).mono Set.sdiff_subset Set.sdiff_subset
      · rw [dite_eq_left ha, dite_eq_right hb, Set.disjoint_singleton_right]
        exact fun hmem ↦ hmem.2 ⟨⟨b, hb⟩, rfl⟩
      · rw [dite_eq_right ha, dite_eq_left hb, Set.disjoint_singleton_left]
        exact fun hmem ↦ hmem.2 ⟨⟨a, ha⟩, rfl⟩
      · rw [dite_eq_right ha, dite_eq_right hb, Set.disjoint_singleton]
        exact fun h ↦ hab (congrArg Subtype.val (hg_inj h))
    · refine Set.eq_univ_iff_forall.mpr fun x ↦ Set.mem_iUnion.mpr ?_
      by_cases hxg : x ∈ Set.range g
      · obtain ⟨⟨b, hb⟩, rfl⟩ := hxg
        refine ⟨b, ?_⟩
        dsimp only [P]
        rw [dite_eq_right hb, Set.mem_singleton_iff]
      · have hxuniv : x ∈ ⋃ a, Q a := huniv.symm ▸ Set.mem_univ x
        obtain ⟨a, hxa⟩ := Set.mem_iUnion.mp hxuniv
        have ha : (Q a).Nonempty := ⟨x, hxa⟩
        refine ⟨a, ?_⟩
        dsimp only [P]
        rw [dite_eq_left ha, Set.mem_sdiff]
        exact ⟨hxa, hxg⟩
    · dsimp only [P]
      by_cases ha : (Q a).Nonempty
      · rw [dite_eq_left ha]
        refine ⟨f ⟨a, ha⟩, hf ⟨a, ha⟩, ?_⟩
        rintro ⟨b, hb⟩
        exact hg_not_f b ⟨⟨a, ha⟩, hb.symm⟩
      · rw [dite_eq_right ha]
        exact Set.singleton_nonempty _
    · dsimp only [P]
      by_cases ha : (Q a).Nonempty
      · rw [dite_eq_left ha]
        exact (diam_mono Set.sdiff_subset
          (BoundedSpace.bounded_univ.subset (Set.subset_univ _))).trans (hdiam a)
      · rw [dite_eq_right ha, diam_singleton]
        exact hr0
  · have hinf₁ : ℵ₀ ≤ #A₁ := by
      by_contra hfin₁
      rw [not_le] at hfin₁
      rcases le_or_gt ℵ₀ #Y with hinfY | hfinY
      · have hsum : #A₁ + #Y = #Y := Cardinal.add_eq_right hinfY (hfin₁.le.trans hinfY)
        have hbad : #A₀ ≤ #Y := by
          calc
            #A₀ ≤ #A₁ + #A₀ := le_add_self
            _ = #α := hmα
            _ ≤ #X := hle
            _ = #A₁ + #Y := hmX.symm
            _ = #Y := hsum
        exact not_le_of_gt hYA hbad
      · have hfin_sum : #A₁ + #Y < ℵ₀ := Cardinal.add_lt_aleph0 hfin₁ hfinY
        have hfin₀ : #A₀ < ℵ₀ := by
          calc
            #A₀ ≤ #A₁ + #A₀ := le_add_self
            _ = #α := hmα
            _ ≤ #X := hle
            _ = #A₁ + #Y := hmX.symm
            _ < ℵ₀ := hfin_sum
        obtain ⟨n₁, hn₁⟩ := Cardinal.lt_aleph0.mp hfin₁
        obtain ⟨nY, hnY⟩ := Cardinal.lt_aleph0.mp hfinY
        obtain ⟨n₀, hn₀⟩ := Cardinal.lt_aleph0.mp hfin₀
        have hnat : n₁ + n₀ ≤ n₁ + nY := by
          rw [← @Nat.cast_le Cardinal.{u}, Nat.cast_add, Nat.cast_add, ← hn₁, ← hn₀, ← hnY,
            hmα, hmX]
          exact hle
        have h0Y : #A₀ ≤ #Y := by
          rw [hn₀, hnY, Nat.cast_le]
          omega
        exact not_le_of_gt hYA h0Y
    have hY1 : #Y ≤ #A₁ := by
      by_contra h1Y
      rw [not_le] at h1Y
      have hinfY : ℵ₀ ≤ #Y := hinf₁.trans h1Y.le
      have hsum : #A₁ + #Y = #Y := Cardinal.add_eq_right hinfY h1Y.le
      have hbad : #A₀ ≤ #Y := by
        calc
          #A₀ ≤ #A₁ + #A₀ := le_add_self
          _ = #α := hmα
          _ ≤ #X := hle
          _ = #A₁ + #Y := hmX.symm
          _ = #Y := hsum
      exact not_le_of_gt hYA hbad
    have hX1 : #X = #A₁ := by
      rw [← hmX]
      exact Cardinal.add_eq_left hinf₁ hY1
    have h1α : #A₁ ≤ #α := by
      rw [← hmα]
      exact le_self_add
    have hαX : #α = #X := le_antisymm hle (hX1 ▸ h1α)
    obtain ⟨e⟩ := Cardinal.eq.mp hαX
    refine ⟨fun a ↦ {e a}, fun a b hab ↦ ?_, ?_, fun a ↦ Set.singleton_nonempty _, fun a ↦ ?_⟩
    · rw [Function.onFun, Set.disjoint_singleton]
      exact e.injective.ne hab
    · refine Set.eq_univ_iff_forall.mpr fun x ↦ Set.mem_iUnion.mpr ⟨e.symm x, by simp⟩
    · simpa only [diam_singleton] using hr0

end StrictDiamPartition

section GeneralizedBorsuk

/-- Generalized Borsuk partition criterion (extended correspondence formulation): for a bounded
pseudometric space `X`, cardinal `2 ≤ m ≤ #X`, vertex type `α` of cardinality `m`, and
`0 < lam < diam (Set.univ : Set X)`, `X` admits a uniform strict-diameter `m`-partition if and
only if `correspondenceEGHDist (ScaledSimplex α lam) X < ENNReal.ofReal (diam X / 2)`. -/
theorem isStrictDiamPartition_iff_correspondenceEGHDist_lt {X : Type u} [PseudoMetricSpace X]
    [BoundedSpace X] {m : Cardinal.{u}} {α : Type u} (hα : #α = m) (hm2 : 2 ≤ m) (hmX : m ≤ #X)
    {lam : ℝ} (hlam0 : 0 < lam) (hlam : lam < diam (Set.univ : Set X)) :
    IsStrictDiamPartition X m ↔
      correspondenceEGHDist (ScaledSimplex α lam) X <
        ENNReal.ofReal (diam (Set.univ : Set X) / 2) := by
  have hm1_X : 1 < #X := (Cardinal.two_le_iff_one_lt.mp hm2).trans_le hmX
  have hX_nonempty : Nonempty X := (Cardinal.one_lt_iff_nontrivial.mp hm1_X).to_nonempty
  have hm1_α : 1 < #α := hα ▸ Cardinal.two_le_iff_one_lt.mp hm2
  have hα_nontriv : Nontrivial α := Cardinal.one_lt_iff_nontrivial.mp hm1_α
  set D : ℝ := diam (Set.univ : Set X)
  have hD_pos : 0 < D := hlam0.trans hlam
  constructor
  · intro hpart
    rw [isStrictDiamPartition_iff_of_card_eq hα] at hpart
    obtain ⟨P, ε, hε, hdisj, huniv, hne, hdiam⟩ := hpart
    let R : Set (ScaledSimplex α lam × X) := {p | p.2 ∈ P p.1.val}
    have hR : IsCorrespondence R := by
      refine ⟨fun ⟨a⟩ ↦ ?_, fun x ↦ ?_⟩
      · obtain ⟨x, hx⟩ := hne a
        exact ⟨x, hx⟩
      · have hx : x ∈ ⋃ a, P a := huniv.symm ▸ Set.mem_univ x
        obtain ⟨a, ha⟩ := Set.mem_iUnion.mp hx
        exact ⟨⟨a⟩, ha⟩
    let M : ℝ := max (D - ε) (max lam (D - lam))
    have hM_lt : M < D := by
      simp only [M, max_lt_iff]
      exact ⟨by linarith, hlam, by linarith⟩
    have hM_nonneg : 0 ≤ M := le_trans hlam0.le (le_trans (le_max_left _ _) (le_max_right _ _))
    have hedis : edistortion R ≤ ENNReal.ofReal M := by
      refine edistortion_le_iff.mpr fun p hp q hq ↦ ?_
      have hp' : p.2 ∈ P p.1.val := hp
      have hq' : q.2 ∈ P q.1.val := hq
      rw [edist_dist, Real.dist_eq]
      refine ENNReal.ofReal_le_ofReal ?_
      by_cases hpq : p.1 = q.1
      · have hq'' : q.2 ∈ P p.1.val := hpq ▸ hq'
        have hdist : dist p.2 q.2 ≤ D - ε :=
          (dist_le_diam_of_mem (BoundedSpace.bounded_univ.subset (Set.subset_univ _))
            hp' hq'').trans (hdiam p.1.val)
        rw [hpq, dist_self, zero_sub, abs_neg, abs_of_nonneg dist_nonneg]
        exact hdist.trans (le_max_left _ _)
      · rw [ScaledSimplex.dist_eq_of_ne_of_nonneg hpq hlam0.le]
        have hdist : dist p.2 q.2 ≤ D :=
          dist_le_diam_of_mem BoundedSpace.bounded_univ (Set.mem_univ _) (Set.mem_univ _)
        rw [abs_le]
        refine ⟨?_, ?_⟩
        · linarith [le_trans (le_max_right lam (D - lam)) (le_max_right (D - ε) _)]
        · linarith [(dist_nonneg : 0 ≤ dist p.2 q.2),
            le_trans (le_max_left lam (D - lam)) (le_max_right (D - ε) _)]
    calc
      correspondenceEGHDist (ScaledSimplex α lam) X
        ≤ edistortion R / 2 := by
          rw [correspondenceEGHDist_def]
          gcongr
          exact iInf₂_le R hR
      _ ≤ ENNReal.ofReal M / 2 := by gcongr
      _ = ENNReal.ofReal (M / 2) := by
          rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_div_of_pos zero_lt_two]
      _ < ENNReal.ofReal (D / 2) := by
          rw [ENNReal.ofReal_lt_ofReal_iff (by linarith)]
          linarith
  · intro hlt
    rw [correspondenceEGHDist_eq_iInf_irreducible] at hlt
    have hlt_mul : (⨅ (R : Set (ScaledSimplex α lam × X))
        (_ : IsIrreducibleCorrespondence R), edistortion R) < ENNReal.ofReal D := by
      have hdiv : ENNReal.ofReal (D / 2) = ENNReal.ofReal D / 2 := by
        rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_div_of_pos zero_lt_two]
      rw [hdiv] at hlt
      exact (ENNReal.div_lt_div_iff_left two_ne_zero ENNReal.ofNat_ne_top).mp hlt
    obtain ⟨R, hR_irr, hed_lt⟩ := by
      simpa only [iInf_lt_iff] using hlt_mul
    have hfin : edistortion R ≠ ⊤ := ne_top_of_lt (hed_lt.trans_le le_top)
    have hr_lt : distortion R < D := by
      rw [distortion_def]
      exact (ENNReal.lt_ofReal_iff_toReal_lt hfin).mp hed_lt
    set r : ℝ := distortion R
    have hr0 : 0 ≤ r := distortion_nonneg R
    set ε : ℝ := D - r
    have hε : 0 < ε := by linarith
    have hR : IsCorrespondence R := hR_irr.isCorrespondence
    let ψ : X → α := fun x ↦ (hR.exists_left x).choose.val
    have hψ : ∀ x : X, (⟨ψ x⟩, x) ∈ R := fun x ↦ by
      have hspec := (hR.exists_left x).choose_spec
      simpa only [ScaledSimplex.mk_val] using hspec
    let Q : α → Set X := fun a ↦ {x : X | ψ x = a}
    have hQ_disj : Pairwise (Disjoint on Q) := by
      intro a b hab
      rw [Function.onFun, Set.disjoint_left]
      intro x hxa hxb
      exact hab (hxa.symm.trans hxb)
    have hQ_univ : (⋃ a, Q a) = Set.univ := by
      refine Set.eq_univ_iff_forall.mpr fun x ↦ Set.mem_iUnion.mpr ⟨ψ x, rfl⟩
    have hQ_diam : ∀ a : α, diam (Q a) ≤ r := fun a ↦ by
      refine diam_le_of_forall_dist_le hr0 fun x hx y hy ↦ ?_
      have hx' : (⟨a⟩, x) ∈ R := hx ▸ hψ x
      have hy' : (⟨a⟩, y) ∈ R := hy ▸ hψ y
      have hsub := abs_dist_sub_le_distortion hfin hx' hy'
      dsimp only at hsub
      simpa only [dist_self, zero_sub, abs_neg, abs_of_nonneg dist_nonneg] using hsub
    obtain ⟨P, hP_disj, hP_univ, hP_ne, hP_diam⟩ :=
      exists_nonempty_partition_of_partition (hα.symm ▸ hmX) Q hQ_disj hQ_univ hr0 hQ_diam
    rw [isStrictDiamPartition_iff_of_card_eq hα]
    refine ⟨P, ε, hε, hP_disj, hP_univ, hP_ne, fun a ↦ ?_⟩
    exact (hP_diam a).trans (by dsimp only [ε]; linarith)

/-- When a bounded metric/pseudometric space `X` admits no uniform strict-diameter `m`-partition
(with `2 ≤ m ≤ #X` and `0 < lam < diam X`), the extended correspondence GH distance to
`ScaledSimplex α lam` equals `ENNReal.ofReal (diam (Set.univ : Set X) / 2)`. -/
theorem correspondenceEGHDist_eq_of_not_isStrictDiamPartition {X : Type u} [PseudoMetricSpace X]
    [BoundedSpace X] {m : Cardinal.{u}} {α : Type u} (hα : #α = m) (hm2 : 2 ≤ m) (hmX : m ≤ #X)
    {lam : ℝ} (hlam0 : 0 < lam) (hlam : lam < diam (Set.univ : Set X))
    (hnot : ¬ IsStrictDiamPartition X m) :
    correspondenceEGHDist (ScaledSimplex α lam) X =
      ENNReal.ofReal (diam (Set.univ : Set X) / 2) := by
  have hm1_X : 1 < #X := (Cardinal.two_le_iff_one_lt.mp hm2).trans_le hmX
  have hX_nonempty : Nonempty X := (Cardinal.one_lt_iff_nontrivial.mp hm1_X).to_nonempty
  have hm1_α : 1 < #α := hα ▸ Cardinal.two_le_iff_one_lt.mp hm2
  have hα_nontriv : Nontrivial α := Cardinal.one_lt_iff_nontrivial.mp hm1_α
  have hle : correspondenceEGHDist (ScaledSimplex α lam) X ≤
      ENNReal.ofReal (diam (Set.univ : Set X) / 2) := by
    have hupper := correspondenceEGHDist_le_half_max_diam (X := ScaledSimplex α lam) (Y := X)
    rw [ScaledSimplex.diam_univ_eq hlam0.le, max_eq_right hlam.le, one_div,
      inv_mul_eq_div] at hupper
    exact hupper
  have hnot_lt : ¬ correspondenceEGHDist (ScaledSimplex α lam) X <
      ENNReal.ofReal (diam (Set.univ : Set X) / 2) :=
    fun hlt ↦ hnot ((isStrictDiamPartition_iff_correspondenceEGHDist_lt hα hm2 hmX hlam0
      hlam).mpr hlt)
  exact le_antisymm hle (not_lt.mp hnot_lt)

end GeneralizedBorsuk

end PaperLib.Metric

namespace PaperLib.GromovHausdorff

open _root_.GromovHausdorff _root_.Metric PaperLib.Metric

/-! ### Compact Metric Realizations via `GromovHausdorff.ghDist` -/

section CompactRealization

/-- For any nonempty compact metric space `X`, `2 * ghDist PUnit X = diam (Set.univ : Set X)`. -/
theorem ghDist_punit_left {X : Type u} [MetricSpace X] [CompactSpace X] [Nonempty X] :
    2 * ghDist PUnit.{v + 1} X = diam (Set.univ : Set X) := by
  have heq : _root_.Metric.correspondenceEGHDist PUnit.{v + 1} X =
      ENNReal.ofReal (diam (Set.univ : Set X) / 2) := by
    rw [PaperLib.Metric.correspondenceEGHDist_punit_left,
      ← ENNReal.ofReal_toReal BoundedSpace.bounded_univ.ediam_ne_top,
      ← _root_.Metric.diam, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_div_of_pos zero_lt_two]
  rw [correspondenceEGHDist_eq_ofReal_ghDist] at heq
  have hgh : 0 ≤ ghDist PUnit.{v + 1} X := dist_nonneg
  have hreal := (ENNReal.ofReal_eq_ofReal_iff hgh (by positivity)).mp heq
  linarith

/-- For any nonempty compact metric space `X`, `2 * ghDist X PUnit = diam (Set.univ : Set X)`. -/
theorem ghDist_punit_right {X : Type u} [MetricSpace X] [CompactSpace X] [Nonempty X] :
    2 * ghDist X PUnit.{v + 1} = diam (Set.univ : Set X) := by
  rw [ghDist, dist_comm, ← ghDist, ghDist_punit_left]

/-- Diameter lower bound on the Gromov–Hausdorff distance between nonempty compact metric spaces
`X` and `Y`. -/
theorem half_abs_diam_sub_le_ghDist {X : Type u} {Y : Type v} [MetricSpace X] [CompactSpace X]
    [Nonempty X] [MetricSpace Y] [CompactSpace Y] [Nonempty Y] :
    (1 / 2) * |diam (Set.univ : Set X) - diam (Set.univ : Set Y)| ≤ ghDist X Y := by
  have h := PaperLib.Metric.ofReal_half_abs_diam_sub_le_correspondenceEGHDist (X := X) (Y := Y)
  rw [correspondenceEGHDist_eq_ofReal_ghDist] at h
  exact (ENNReal.ofReal_le_ofReal_iff dist_nonneg).mp h

/-- Diameter upper bound on the Gromov–Hausdorff distance between nonempty compact metric spaces
`X` and `Y`. -/
theorem ghDist_le_half_max_diam {X : Type u} {Y : Type v} [MetricSpace X] [CompactSpace X]
    [Nonempty X] [MetricSpace Y] [CompactSpace Y] [Nonempty Y] :
    ghDist X Y ≤ (1 / 2) * max (diam (Set.univ : Set X)) (diam (Set.univ : Set Y)) := by
  have h := PaperLib.Metric.correspondenceEGHDist_le_half_max_diam (X := X) (Y := Y)
  rw [correspondenceEGHDist_eq_ofReal_ghDist] at h
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h

/-- Exact Gromov–Hausdorff distance between a finite nonempty metric space `X` and a strictly
larger finite scaled simplex `FinSimplex m lam`:
`2 * ghDist (FinSimplex m lam) X = max lam (diam X - lam)`. -/
theorem ghDist_finSimplex_of_card_lt {X : Type u} [MetricSpace X] [Nonempty X]
    [Finite X] {m : ℕ} [NeZero m] (hm : Nat.card X < m) (lam : ℝ) [Fact (0 < lam)] :
    2 * ghDist (PaperLib.Metric.FinSimplex m lam) X = max lam (diam (Set.univ : Set X) - lam) := by
  have hlam : 0 < lam := Fact.out
  have hcard : Cardinal.lift.{0, u} #X < Cardinal.lift.{u, 0} #(Fin m) := by
    rw [← Nat.cast_card (α := X), Cardinal.mk_fin]
    simpa only [Cardinal.lift_natCast, Nat.cast_lt] using hm
  have heq := PaperLib.Metric.correspondenceEGHDist_scaledSimplex_of_card_lt hcard hlam.le
  rw [correspondenceEGHDist_eq_ofReal_ghDist] at heq
  have hgh : 0 ≤ ghDist (PaperLib.Metric.FinSimplex m lam) X := dist_nonneg
  have hreal := (ENNReal.ofReal_eq_ofReal_iff hgh (by positivity)).mp heq
  linarith

/-- Generalized Borsuk partition criterion for `GromovHausdorff.ghDist`: for a nonempty compact
metric space `X`, `2 ≤ m ≤ #X`, and `0 < lam < diam X`, `X` admits a uniform strict-diameter
`m`-partition if and only if `2 * ghDist (FinSimplex m lam) X < diam (Set.univ : Set X)`. -/
theorem isStrictDiamFinPartition_iff_ghDist_lt {X : Type u} [MetricSpace X] [CompactSpace X]
    [Nonempty X] {m : ℕ} [NeZero m] (hm2 : 2 ≤ m) (hmX : (m : Cardinal.{u}) ≤ #X)
    {lam : ℝ} [Fact (0 < lam)] (hlam : lam < diam (Set.univ : Set X)) :
    PaperLib.Metric.IsStrictDiamFinPartition X m ↔
      2 * ghDist (PaperLib.Metric.FinSimplex m lam) X < diam (Set.univ : Set X) := by
  have hlam0 : 0 < lam := Fact.out
  have hD_pos : 0 < diam (Set.univ : Set X) := hlam0.trans hlam
  let α : Type u := ULift.{u} (Fin m)
  have hα : #α = (m : Cardinal.{u}) := by simp [α]
  have hm2c : (2 : Cardinal.{u}) ≤ (m : Cardinal.{u}) := by exact_mod_cast hm2
  have heq_congr :
      _root_.Metric.correspondenceEGHDist (PaperLib.Metric.ScaledSimplex α lam) X =
        _root_.Metric.correspondenceEGHDist (PaperLib.Metric.FinSimplex m lam) X :=
    PaperLib.Metric.correspondenceEGHDist_congr_left
      (PaperLib.Metric.ScaledSimplex.isometryEquivOfEquiv Equiv.ulift lam)
  rw [PaperLib.Metric.isStrictDiamFinPartition_iff_isStrictDiamPartition,
    PaperLib.Metric.isStrictDiamPartition_iff_correspondenceEGHDist_lt hα hm2c hmX hlam0 hlam,
    heq_congr, correspondenceEGHDist_eq_ofReal_ghDist,
    ENNReal.ofReal_lt_ofReal_iff (by positivity)]
  constructor <;> intro h <;> linarith

/-- When a nonempty compact metric space `X` admits no uniform strict-diameter `m`-partition
(with `2 ≤ m ≤ #X` and `0 < lam < diam X`), `2 * ghDist (FinSimplex m lam) X = diam X`. -/
theorem two_mul_ghDist_eq_diam_of_not_isStrictDiamFinPartition {X : Type u} [MetricSpace X]
    [CompactSpace X] [Nonempty X] {m : ℕ} [NeZero m] (hm2 : 2 ≤ m)
    (hmX : (m : Cardinal.{u}) ≤ #X) {lam : ℝ} [Fact (0 < lam)]
    (hlam : lam < diam (Set.univ : Set X))
    (hnot : ¬ PaperLib.Metric.IsStrictDiamFinPartition X m) :
    2 * ghDist (PaperLib.Metric.FinSimplex m lam) X = diam (Set.univ : Set X) := by
  have hlam0 : 0 < lam := Fact.out
  have hD_pos : 0 < diam (Set.univ : Set X) := hlam0.trans hlam
  let α : Type u := ULift.{u} (Fin m)
  have hα : #α = (m : Cardinal.{u}) := by simp [α]
  have hm2c : (2 : Cardinal.{u}) ≤ (m : Cardinal.{u}) := by exact_mod_cast hm2
  have hnot' : ¬ PaperLib.Metric.IsStrictDiamPartition X (m : Cardinal.{u}) := fun h ↦
    hnot (PaperLib.Metric.isStrictDiamFinPartition_iff_isStrictDiamPartition.mpr h)
  have heq := PaperLib.Metric.correspondenceEGHDist_eq_of_not_isStrictDiamPartition hα hm2c hmX
    hlam0 hlam hnot'
  have heq_congr :
      _root_.Metric.correspondenceEGHDist (PaperLib.Metric.ScaledSimplex α lam) X =
        _root_.Metric.correspondenceEGHDist (PaperLib.Metric.FinSimplex m lam) X :=
    PaperLib.Metric.correspondenceEGHDist_congr_left
      (PaperLib.Metric.ScaledSimplex.isometryEquivOfEquiv Equiv.ulift lam)
  rw [heq_congr, correspondenceEGHDist_eq_ofReal_ghDist] at heq
  have hgh : 0 ≤ ghDist (PaperLib.Metric.FinSimplex m lam) X := dist_nonneg
  have hreal := (ENNReal.ofReal_eq_ofReal_iff hgh (by positivity)).mp heq
  linarith

end CompactRealization

end PaperLib.GromovHausdorff

/-! ### Nontrivial Positive and Negative Witnesses on `FinSimplex 3 1` -/

namespace PaperLib.Metric

open _root_.Metric

/-- Positive witness: the $3$-point unit equilateral space `FinSimplex 3 1` admits a uniform
strict-diameter $3$-partition into its three singletons. -/
theorem isStrictDiamFinPartition_finSimplex_three :
    IsStrictDiamFinPartition (FinSimplex 3 1) 3 := by
  refine ⟨fun i ↦ {⟨i⟩}, 1, zero_lt_one, fun i j hij ↦ ?_, ?_, fun i ↦ Set.singleton_nonempty _,
    fun i ↦ ?_⟩
  · rw [Function.onFun, Set.disjoint_singleton]
    exact fun h ↦ hij (ScaledSimplex.mk.inj h)
  · refine Set.eq_univ_iff_forall.mpr fun ⟨i⟩ ↦ Set.mem_iUnion.mpr ⟨i, rfl⟩
  · simp [diam_singleton]

/-- Negative witness: by the pigeonhole principle, the $3$-point unit equilateral space
`FinSimplex 3 1` admits no uniform strict-diameter $2$-partition. -/
theorem not_isStrictDiamFinPartition_finSimplex_two :
    ¬ IsStrictDiamFinPartition (FinSimplex 3 1) 2 := by
  rintro ⟨P, ε, hε, -, huniv, -, hdiam⟩
  have hcov : ∀ i : Fin 3, ∃ j : Fin 2, (⟨i⟩ : FinSimplex 3 1) ∈ P j := fun i ↦ by
    have hmem : (⟨i⟩ : FinSimplex 3 1) ∈ ⋃ j, P j := huniv.symm ▸ Set.mem_univ _
    exact Set.mem_iUnion.mp hmem
  let φ : Fin 3 → Fin 2 := fun i ↦ (hcov i).choose
  have hφ : ∀ i : Fin 3, (⟨i⟩ : FinSimplex 3 1) ∈ P (φ i) := fun i ↦ (hcov i).choose_spec
  obtain ⟨i₁, i₂, hne, hpeq⟩ := Fintype.exists_ne_map_eq_of_card_lt φ
    (by decide : Fintype.card (Fin 2) < Fintype.card (Fin 3))
  have hSne : (⟨i₁⟩ : FinSimplex 3 1) ≠ ⟨i₂⟩ := fun h ↦ hne (ScaledSimplex.mk.inj h)
  have hdist : dist (⟨i₁⟩ : FinSimplex 3 1) ⟨i₂⟩ = 1 :=
    ScaledSimplex.dist_eq_of_ne_of_nonneg hSne zero_le_one
  have hle : dist (⟨i₁⟩ : FinSimplex 3 1) ⟨i₂⟩ ≤ diam (P (φ i₁)) :=
    dist_le_diam_of_mem (BoundedSpace.bounded_univ.subset (Set.subset_univ _))
      (hφ i₁) (hpeq ▸ hφ i₂)
  have hdiam_univ : diam (Set.univ : Set (FinSimplex 3 1)) = 1 := by simp
  linarith [hdiam (φ i₁)]

end PaperLib.Metric

namespace PaperLib.GromovHausdorff

open _root_.GromovHausdorff _root_.Metric PaperLib.Metric

/-- Positive Gromov–Hausdorff witness on `FinSimplex 3 1`: for `0 < lam < 1`,
`2 * ghDist (FinSimplex 3 lam) (FinSimplex 3 1) < 1`. -/
theorem two_mul_ghDist_finSimplex_three_lt {lam : ℝ} [Fact (0 < lam)] (hlam : lam < 1) :
    2 * ghDist (PaperLib.Metric.FinSimplex 3 lam) (PaperLib.Metric.FinSimplex 3 1) < 1 := by
  have hdiam : diam (Set.univ : Set (PaperLib.Metric.FinSimplex 3 1)) = 1 := by simp
  have hlt := (isStrictDiamFinPartition_iff_ghDist_lt (by decide : 2 ≤ 3)
    (by simp) (hdiam.symm ▸ hlam)).mp PaperLib.Metric.isStrictDiamFinPartition_finSimplex_three
  simpa only [hdiam] using hlt

/-- Negative Gromov–Hausdorff witness on `FinSimplex 3 1`: for `0 < lam < 1`,
`2 * ghDist (FinSimplex 2 lam) (FinSimplex 3 1) = 1`. -/
theorem two_mul_ghDist_finSimplex_two_eq {lam : ℝ} [Fact (0 < lam)] (hlam : lam < 1) :
    2 * ghDist (PaperLib.Metric.FinSimplex 2 lam) (PaperLib.Metric.FinSimplex 3 1) = 1 := by
  have hdiam : diam (Set.univ : Set (PaperLib.Metric.FinSimplex 3 1)) = 1 := by simp
  have heq := two_mul_ghDist_eq_diam_of_not_isStrictDiamFinPartition (by decide : 2 ≤ 2)
    (by norm_num) (hdiam.symm ▸ hlam) PaperLib.Metric.not_isStrictDiamFinPartition_finSimplex_two
  simpa only [hdiam] using heq

end PaperLib.GromovHausdorff
