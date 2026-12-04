/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Convex.BoundaryC1
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import TauCeti.Analysis.Convex.SingularSet.FiniteDimensional

import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Geometry.Euclidean.Volume.Measure
import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Analysis.Convex.Subdifferential
import TauCeti.Analysis.Convex.SubgradientImage
import TauCeti.Analysis.Sobolev.LipschitzDomain.SurfaceMeasure
import TauCeti.Geometry.Euclidean.Volume.Measure

/-!
# Countable `(d - 1)`-Lipschitz Coverings and Hausdorff Dimension of Convex Singular Sets

Let `E` be a `d`-dimensional real inner product space. This module develops countable
codimension-one Lipschitz coverings (`Set.IsCountablyLipschitzHypersurface`) and proves that
both the nondifferentiability locus of a convex function on an open convex domain and the
frontier of an arbitrary convex set have Hausdorff dimension at most `d - 1` and are covered by
countably many Lipschitz images of `EuclideanSpace ℝ (Fin (d - 1))` (and hence by a Borel `F_σ`
set of Hausdorff dimension at most `d - 1`).

As a consequence, every measure `μ` on `E` assigning zero mass to Borel sets of Hausdorff
dimension at most `d - 1` (in particular, every measure absolutely continuous with respect to
Lebesgue volume) assigns zero mass to the convex frontier and nondifferentiability locus. Thus any
proper convex function `u : E → EReal` with `μ {x | u x = ⊤} = 0` is `μ`-almost everywhere finite
on a neighborhood and differentiable in `EReal.toReal`.

## Main declarations

* `Set.IsCountablyLipschitzHypersurface`, `Set.isCountablyLipschitzHypersurface_def`,
  `Set.isCountablyLipschitzHypersurface_iff`: countable covering by Lipschitz images of
  `EuclideanSpace ℝ (Fin (finrank ℝ E - 1))` (or `∅` in dimension `0`).
* `Set.IsCountablyLipschitzHypersurface.exists_measurableSet_superset_dimH_le`,
  `Set.IsCountablyLipschitzHypersurface.dimH_le`,
  `Set.IsCountablyLipschitzHypersurface.hausdorffMeasure_eq_zero_of_lt`,
  `Set.IsCountablyLipschitzHypersurface.volume_eq_zero`,
  `Set.IsCountablyLipschitzHypersurface.measure_eq_zero_of_dimH_le`: Borel `F_σ` covering,
  Hausdorff dimension upper bound `d - 1`, nullity for `μH[s]` (`s > d - 1`) and Lebesgue volume,
  and nullity for any measure vanishing on Borel sets of dimension at most `d - 1`.
* `ConvexOn.isCountablyLipschitzHypersurface_not_differentiableAt`,
  `ConvexOn.dimH_not_differentiableAt_le`,
  `ConvexOn.exists_measurableSet_not_differentiableAt_dimH_le`,
  `ConvexOn.measure_not_differentiableAt_eq_zero_of_dimH_le`: every convex function on an open
  convex subset `U ⊆ E` has nondifferentiability locus covered by countably many
  `(d - 1)`-Lipschitz graphs over hyperplanes, with Hausdorff dimension at most `d - 1`.
* `Convex.isCountablyLipschitzHypersurface_frontier`,
  `Convex.exists_measurableSet_frontier_dimH_le`, `Convex.measure_frontier_eq_zero_of_dimH_le`:
  the frontier of any convex set `C ⊆ E` is countably `(d - 1)`-Lipschitz covered and has
  Hausdorff dimension at most `d - 1` (re-exporting `Convex.dimH_frontier_le` from
  `TauCeti.Analysis.Convex.SingularSet.FiniteDimensional`).
* `MeasureTheory.ae_eventually_ne_top_and_differentiableAt_toReal_of_dimH_le`,
  `MeasureTheory.interior_nonempty_ne_top_of_dimH_le`: `μ`-almost everywhere neighborhood
  finiteness and differentiability of proper convex `u : E → EReal`, and nonempty effective-domain
  interior, under a `dimH ≤ d - 1` Borel-nullity hypothesis on `μ`.
* `ConvexOn.dimH_not_differentiableAt_abs_real`,
  `ConvexOn.dimH_not_differentiableAt_abs_fst_fin2`,
  `Convex.isCountablyLipschitzHypersurface_frontier_Icc_real`: non-vacuity and sharpness
  witnesses in dimensions `1` and `2`.
-/

public section

noncomputable section

open Filter MeasureTheory MeasureTheory.Measure Metric Module Set TauCeti Topology
open scoped ENNReal NNReal RealInnerProductSpace Topology

/-! ### 1. Countable `(d - 1)`-Lipschitz Coverings and Hausdorff Dimension -/

namespace Set

section HypersurfaceCover

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A subset `S` of a `d`-dimensional real inner product space `E` is **countably
`(d - 1)`-Lipschitz covered** (`IsCountablyLipschitzHypersurface`) if `S = ∅` when `d = 0`, and
`S` is covered by countably many images of `EuclideanSpace ℝ (Fin (d - 1))` under globally
Lipschitz maps.

Note: this predicate is intended for finite-dimensional spaces; on infinite-dimensional spaces,
`Module.finrank ℝ E = 0`, so the predicate holds if and only if `S = ∅`. -/
def IsCountablyLipschitzHypersurface (S : Set E) : Prop :=
  (Module.finrank ℝ E = 0 → S = ∅) ∧
    ∃ (I : Type) (_ : Countable I) (K : I → ℝ≥0)
      (f : I → EuclideanSpace ℝ (Fin (Module.finrank ℝ E - 1)) → E),
      (∀ i, LipschitzWith (K i) (f i)) ∧ S ⊆ ⋃ i, Set.range (f i)

/-- Definitional unfolding of `Set.IsCountablyLipschitzHypersurface`. -/
lemma isCountablyLipschitzHypersurface_def (S : Set E) :
    IsCountablyLipschitzHypersurface S =
      ((Module.finrank ℝ E = 0 → S = ∅) ∧
        ∃ (I : Type) (_ : Countable I) (K : I → ℝ≥0)
          (f : I → EuclideanSpace ℝ (Fin (Module.finrank ℝ E - 1)) → E),
          (∀ i, LipschitzWith (K i) (f i)) ∧ S ⊆ ⋃ i, Set.range (f i)) := by
  rfl

/-- Characterization of `Set.IsCountablyLipschitzHypersurface`. -/
lemma isCountablyLipschitzHypersurface_iff {S : Set E} :
    IsCountablyLipschitzHypersurface S ↔
      (Module.finrank ℝ E = 0 → S = ∅) ∧
        ∃ (I : Type) (_ : Countable I) (K : I → ℝ≥0)
          (f : I → EuclideanSpace ℝ (Fin (Module.finrank ℝ E - 1)) → E),
          (∀ i, LipschitzWith (K i) (f i)) ∧ S ⊆ ⋃ i, Set.range (f i) :=
  Iff.rfl

/-- The empty set is countably `(d - 1)`-Lipschitz covered. -/
theorem isCountablyLipschitzHypersurface_empty :
    IsCountablyLipschitzHypersurface (∅ : Set E) := by
  refine ⟨fun _ ↦ rfl, Empty, inferInstance, Empty.elim, Empty.elim, fun i ↦ Empty.elim i, ?_⟩
  simp

/-- Any subset of a countably `(d - 1)`-Lipschitz covered set is countably `(d - 1)`-Lipschitz
covered. -/
theorem IsCountablyLipschitzHypersurface.subset {S T : Set E}
    (hT : IsCountablyLipschitzHypersurface T) (hST : S ⊆ T) :
    IsCountablyLipschitzHypersurface S := by
  refine ⟨fun hd ↦ eq_empty_of_subset hST (hT.1 hd), ?_⟩
  obtain ⟨I, hI, K, f, hK, hcov⟩ := hT.2
  exact ⟨I, hI, K, f, hK, hST.trans hcov⟩

/-- The union of two countably `(d - 1)`-Lipschitz covered sets is countably `(d - 1)`-Lipschitz
covered. -/
theorem IsCountablyLipschitzHypersurface.union {S T : Set E}
    (hS : IsCountablyLipschitzHypersurface S) (hT : IsCountablyLipschitzHypersurface T) :
    IsCountablyLipschitzHypersurface (S ∪ T) := by
  refine ⟨fun hd ↦ by simp [hS.1 hd, hT.1 hd], ?_⟩
  obtain ⟨I₁, hI₁, K₁, f₁, hK₁, hcov₁⟩ := hS.2
  obtain ⟨I₂, hI₂, K₂, f₂, hK₂, hcov₂⟩ := hT.2
  refine ⟨I₁ ⊕ I₂, inferInstance, Sum.elim K₁ K₂, Sum.elim f₁ f₂, ?_, ?_⟩
  · rintro (i | j)
    · exact hK₁ i
    · exact hK₂ j
  · rintro x (hx | hx)
    · obtain ⟨i, y, rfl⟩ := mem_iUnion.1 (hcov₁ hx)
      exact mem_iUnion.2 ⟨Sum.inl i, y, rfl⟩
    · obtain ⟨j, y, rfl⟩ := mem_iUnion.1 (hcov₂ hx)
      exact mem_iUnion.2 ⟨Sum.inr j, y, rfl⟩

/-- A countable union of countably `(d - 1)`-Lipschitz covered sets is countably
`(d - 1)`-Lipschitz covered. -/
theorem isCountablyLipschitzHypersurface_iUnion {ι : Type*} [Countable ι] {S : ι → Set E}
    (hS : ∀ i, IsCountablyLipschitzHypersurface (S i)) :
    IsCountablyLipschitzHypersurface (⋃ i, S i) := by
  classical
  by_cases hd : Module.finrank ℝ E = 0
  · have hemp : (⋃ i, S i) = ∅ := iUnion_eq_empty.2 fun i ↦ (hS i).1 hd
    rw [hemp]
    exact isCountablyLipschitzHypersurface_empty
  · obtain ⟨e, he⟩ := Countable.exists_injective_nat ι
    choose I hI K f hK hcov using fun i ↦ (hS i).2
    let J : ℕ → Type := fun n ↦ Σ h : PLift (∃ i : ι, e i = n), I h.down.choose
    have hJ : ∀ n, Countable (J n) := fun n ↦ inferInstance
    let K' : (p : Σ n : ℕ, J n) → ℝ≥0 := fun ⟨_, ⟨h, j⟩⟩ ↦ K h.down.choose j
    let f' : (p : Σ n : ℕ, J n) → EuclideanSpace ℝ (Fin (Module.finrank ℝ E - 1)) → E :=
      fun ⟨_, ⟨h, j⟩⟩ ↦ f h.down.choose j
    refine ⟨fun hd0 ↦ absurd hd0 hd, Σ n : ℕ, J n, inferInstance, K', f', ?_, ?_⟩
    · rintro ⟨n, ⟨h, j⟩⟩
      exact hK h.down.choose j
    · intro x hx
      obtain ⟨i, hxi⟩ := mem_iUnion.1 hx
      obtain ⟨j, y, rfl⟩ := mem_iUnion.1 (hcov i hxi)
      let h : PLift (∃ i' : ι, e i' = e i) := ⟨⟨i, rfl⟩⟩
      have hi_eq : h.down.choose = i := he h.down.choose_spec
      let j' : I h.down.choose := cast (congrArg I hi_eq.symm) j
      refine mem_iUnion.2 ⟨⟨e i, ⟨h, j'⟩⟩, y, ?_⟩
      change f h.down.choose j' y = f i j y
      suffices H : ∀ (i' : ι) (hi' : i' = i),
          f i' (cast (congrArg I hi'.symm) j) y = f i j y from H h.down.choose hi_eq
      rintro _ rfl
      rfl

/-- A countable indexed union of countably `(d - 1)`-Lipschitz covered sets is countably
`(d - 1)`-Lipschitz covered. -/
theorem isCountablyLipschitzHypersurface_biUnion {ι : Type*} {A : Set ι} (hA : A.Countable)
    {S : ι → Set E} (hS : ∀ i ∈ A, IsCountablyLipschitzHypersurface (S i)) :
    IsCountablyLipschitzHypersurface (⋃ i ∈ A, S i) := by
  have : Countable A := hA.to_subtype
  rw [biUnion_eq_iUnion]
  exact isCountablyLipschitzHypersurface_iUnion fun a ↦ hS a.1 a.2

/-- A subset contained in a single Lipschitz image of `EuclideanSpace ℝ (Fin (finrank ℝ E - 1))`
when `1 ≤ finrank ℝ E` is countably `(d - 1)`-Lipschitz covered. -/
theorem isCountablyLipschitzHypersurface_of_lipschitzWith [FiniteDimensional ℝ E] [Nontrivial E]
    {K : ℝ≥0} {f : EuclideanSpace ℝ (Fin (Module.finrank ℝ E - 1)) → E} (hf : LipschitzWith K f)
    {S : Set E} (hS : S ⊆ Set.range f) :
    IsCountablyLipschitzHypersurface S := by
  have hpos : Module.finrank ℝ E ≠ 0 := (Module.finrank_pos (R := ℝ) (M := E)).ne'
  refine ⟨fun hd ↦ absurd hd hpos, PUnit, inferInstance, fun _ ↦ K, fun _ ↦ f, fun _ ↦ hf, ?_⟩
  exact hS.trans (subset_iUnion (fun _ : PUnit ↦ Set.range f) PUnit.unit)

section MeasureConsequences

variable [MeasurableSpace E] [BorelSpace E]

/-- Every countably `(d - 1)`-Lipschitz covered set is contained in a Borel (`F_σ`) set of
Hausdorff dimension at most `d - 1`. -/
theorem IsCountablyLipschitzHypersurface.exists_measurableSet_superset_dimH_le {S : Set E}
    (hS : IsCountablyLipschitzHypersurface S) :
    ∃ B : Set E, MeasurableSet B ∧ S ⊆ B ∧ dimH B ≤ ((Module.finrank ℝ E - 1 : ℕ) : ℝ≥0∞) := by
  by_cases hd : Module.finrank ℝ E = 0
  · refine ⟨∅, MeasurableSet.empty, (hS.1 hd).subset, ?_⟩
    simp
  · obtain ⟨I, _, K, f, hK, hcov⟩ := hS.2
    let B : Set E := ⋃ i, Set.range (f i)
    have hB_meas : MeasurableSet B := by
      have hB_eq : B = ⋃ p : I × ℕ, f p.1 '' Metric.closedBall 0 (p.2 : ℝ) := by
        ext x
        simp only [B, mem_iUnion, mem_range, mem_image, mem_closedBall, dist_zero_right]
        constructor
        · rintro ⟨i, y, rfl⟩
          obtain ⟨n, hn⟩ := exists_nat_ge ‖y‖
          exact ⟨(i, n), y, hn, rfl⟩
        · rintro ⟨⟨i, n⟩, y, _, rfl⟩
          exact ⟨i, y, rfl⟩
      rw [hB_eq]
      refine MeasurableSet.iUnion fun p ↦ ?_
      have hcomp : IsCompact (f p.1 '' Metric.closedBall 0 (p.2 : ℝ)) :=
        (isCompact_closedBall 0 (p.2 : ℝ)).image (hK p.1).continuous
      exact hcomp.isClosed.measurableSet
    have hB_dim : dimH B ≤ ((Module.finrank ℝ E - 1 : ℕ) : ℝ≥0∞) := by
      rw [dimH_iUnion]
      refine iSup_le fun i ↦ ?_
      calc
        dimH (Set.range (f i)) = dimH (f i '' Set.univ) := by rw [Set.image_univ]
        _ ≤ dimH (Set.univ : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E - 1)))) :=
            (hK i).dimH_image_le Set.univ
        _ = ((Module.finrank ℝ E - 1 : ℕ) : ℝ≥0∞) := by
            rw [Real.dimH_univ_eq_finrank, finrank_euclideanSpace_fin]
    exact ⟨B, hB_meas, hcov, hB_dim⟩

/-- A countably `(d - 1)`-Lipschitz covered set has Hausdorff dimension at most `d - 1`. -/
theorem IsCountablyLipschitzHypersurface.dimH_le {S : Set E}
    (hS : IsCountablyLipschitzHypersurface S) :
    dimH S ≤ ((Module.finrank ℝ E - 1 : ℕ) : ℝ≥0∞) := by
  obtain ⟨B, _, hSB, hBdim⟩ := hS.exists_measurableSet_superset_dimH_le
  exact (dimH_mono hSB).trans hBdim

/-- For every `s > d - 1`, any countably `(d - 1)`-Lipschitz covered set has zero `s`-dimensional
Hausdorff measure. -/
theorem IsCountablyLipschitzHypersurface.hausdorffMeasure_eq_zero_of_lt {S : Set E}
    (hS : IsCountablyLipschitzHypersurface S) {s : ℝ≥0}
    (hs : ((Module.finrank ℝ E - 1 : ℕ) : ℝ≥0) < s) :
    μH[s] S = 0 :=
  hausdorffMeasure_of_dimH_lt (hS.dimH_le.trans_lt (by exact_mod_cast hs))

/-- In any nontrivial finite-dimensional real inner product space, every countably
`(d - 1)`-Lipschitz covered set has Lebesgue measure zero. -/
theorem IsCountablyLipschitzHypersurface.volume_eq_zero [FiniteDimensional ℝ E] [Nontrivial E]
    {S : Set E} (hS : IsCountablyLipschitzHypersurface S) :
    (volume : Measure E) S = 0 := by
  have hd_pos : 0 < Module.finrank ℝ E := Module.finrank_pos
  have hlt : ((Module.finrank ℝ E - 1 : ℕ) : ℝ≥0) < (Module.finrank ℝ E : ℝ≥0) := by
    exact_mod_cast Nat.sub_lt hd_pos Nat.one_pos
  have hH : μH[(Module.finrank ℝ E : ℕ)] S = 0 := by
    simpa using hS.hausdorffMeasure_eq_zero_of_lt hlt
  have hHE : μHE[Module.finrank ℝ E] S = 0 :=
    MeasureTheory.Measure.euclideanHausdorffMeasure_eq_zero_iff.2 hH
  rwa [← InnerProductSpace.euclideanHausdorffMeasure_eq_volume]

/-- Every measure assigning zero mass to Borel sets of Hausdorff dimension at most `d - 1` assigns
zero mass to every countably `(d - 1)`-Lipschitz covered set. -/
theorem IsCountablyLipschitzHypersurface.measure_eq_zero_of_dimH_le {μ : Measure E}
    (hμ : ∀ B : Set E, MeasurableSet B →
      dimH B ≤ ((Module.finrank ℝ E - 1 : ℕ) : ℝ≥0∞) → μ B = 0)
    {S : Set E} (hS : IsCountablyLipschitzHypersurface S) :
    μ S = 0 := by
  obtain ⟨B, hBm, hSB, hBd⟩ := hS.exists_measurableSet_superset_dimH_le
  exact measure_mono_null hSB (hμ B hBm hBd)

end MeasureConsequences

end HypersurfaceCover

end Set

/-! ### 2. Nondifferentiability Locus of Convex Functions -/

namespace ConvexOn

section NondiffHypersurface

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- On an open set `U` where `f` is `K`-Lipschitz on `ball c (2 * r) ⊆ U`, every subgradient `g`
of `f` relative to `U` at a point `x ∈ ball c r` satisfies `‖g‖ ≤ K`. -/
private lemma norm_subgradient_le_of_lipschitzOn {U : Set E} {f : E → ℝ} {c : E} {r : ℝ} {K : ℝ≥0}
    (hr : 0 < r) (hsubU : Metric.ball c (2 * r) ⊆ U)
    (hlip : LipschitzOnWith K f (Metric.ball c (2 * r)))
    {x g : E} (hx : x ∈ Metric.ball c r)
    (hg : ∀ y ∈ U, f x + inner ℝ (y - x) g ≤ f y) :
    ‖g‖ ≤ (K : ℝ) := by
  by_cases hg0 : g = 0
  · simp [hg0]
  have hg_pos : 0 < ‖g‖ := norm_pos_iff.2 hg0
  let t : ℝ := (r / 2) / ‖g‖
  have ht_pos : 0 < t := div_pos (half_pos hr) hg_pos
  let y : E := x + t • g
  have hy_ball : y ∈ Metric.ball c (2 * r) := by
    rw [Metric.mem_ball]
    calc
      dist y c ≤ dist y x + dist x c := dist_triangle y x c
      _ = t * ‖g‖ + dist x c := by
          rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_pos.le]
      _ = r / 2 + dist x c := by dsimp [t]; field_simp [hg_pos.ne']
      _ < r / 2 + r := by linarith [Metric.mem_ball.1 hx]
      _ < 2 * r := by linarith
  have hx_ball : x ∈ Metric.ball c (2 * r) := Metric.ball_subset_ball (by linarith) hx
  have hsub := hg y (hsubU hy_ball)
  have hdiff : f y - f x ≤ (K : ℝ) * (r / 2) := by
    have h1 := hlip.dist_le_mul y hy_ball x hx_ball
    rw [Real.dist_eq, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg ht_pos.le] at h1
    have htr : t * ‖g‖ = r / 2 := by dsimp [t]; field_simp [hg_pos.ne']
    rw [htr] at h1
    exact (le_abs_self _).trans h1
  have hinner : inner ℝ (y - x) g = (r / 2) * ‖g‖ := by
    rw [show y - x = t • g by simp [y], inner_smul_left, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq, show t * ‖g‖ ^ 2 = (t * ‖g‖) * ‖g‖ by ring]
    dsimp [t]
    field_simp [hg_pos.ne']
  rw [hinner] at hsub
  have hmul : (r / 2) * ‖g‖ ≤ (r / 2) * (K : ℝ) := by linarith
  exact le_of_mul_le_mul_left hmul (half_pos hr)

private lemma decomp_orthogonal_unit {e : E} (he : ‖e‖ = 1) (v : E) :
    v = (((Submodule.span ℝ ({e} : Set E))ᗮ.orthogonalProjectionOnto v : _) : E) +
      inner ℝ v e • e := by
  let H : Submodule ℝ E := (Submodule.span ℝ ({e} : Set E))ᗮ
  let P : E →L[ℝ] H := H.orthogonalProjectionOnto
  have hmem_orth : v - (P v : E) ∈ Hᗮ := by
    simpa only [P, Submodule.coe_orthogonalProjectionOnto_apply] using
      H.sub_starProjection_mem_orthogonal v
  rw [Submodule.orthogonal_orthogonal] at hmem_orth
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1 hmem_orth
  have hPe : inner ℝ (P v : E) e = 0 := by
    rw [real_inner_comm]
    exact (Submodule.mem_orthogonal _ _).1 (P v).2 e (Submodule.subset_span (Set.mem_singleton e))
  have ht_eq : t = inner ℝ v e := by
    calc
      t = inner ℝ (t • e) e := by
          rw [inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq, he, one_pow,
            mul_one]
      _ = inner ℝ (v - (P v : E)) e := by rw [ht]
      _ = inner ℝ v e - inner ℝ (P v : E) e := inner_sub_left _ _ _
      _ = inner ℝ v e := by rw [hPe, sub_zero]
  rw [← ht_eq, ht]
  abel

/-- Given two subgradients of `f` on `U` at points `x₁, x₂ ∈ U` whose inner products against `e`
are separated by `a < b`, the component `⟪xᵢ, e⟫` is `(2 * K / (b - a))`-Lipschitz in the
orthogonal projection onto `(ℝ ∙ e)ᗮ`. -/
private lemma abs_inner_sub_le_of_separated_subgradients
    {U : Set E} {f : E → ℝ} {K : ℝ≥0} {e : E} (he : ‖e‖ = 1) {a b : ℝ} (hab : a < b)
    {x₁ x₂ g1p g2m : E} (hx₁ : x₁ ∈ U) (hx₂ : x₂ ∈ U)
    (hg₁ : ∀ y ∈ U, f x₁ + inner ℝ (y - x₁) g1p ≤ f y)
    (hg₂ : ∀ y ∈ U, f x₂ + inner ℝ (y - x₂) g2m ≤ f y)
    (hnorm₁ : ‖g1p‖ ≤ (K : ℝ)) (hnorm₂ : ‖g2m‖ ≤ (K : ℝ))
    (hb : b ≤ inner ℝ g1p e) (ha : inner ℝ g2m e ≤ a)
    (hle : inner ℝ x₁ e ≤ inner ℝ x₂ e) :
    inner ℝ x₂ e - inner ℝ x₁ e ≤
      (2 * (K : ℝ) / (b - a)) *
        ‖(Submodule.span ℝ ({e} : Set E))ᗮ.orthogonalProjectionOnto (x₂ - x₁)‖ := by
  let H : Submodule ℝ E := (Submodule.span ℝ ({e} : Set E))ᗮ
  let P : E →L[ℝ] H := H.orthogonalProjectionOnto
  have hsub₁ := hg₁ x₂ hx₂
  have hsub₂ := hg₂ x₁ hx₁
  have hsub₂' : f x₂ - inner ℝ (x₂ - x₁) g2m ≤ f x₁ := by
    rw [← neg_sub x₂ x₁, inner_neg_left] at hsub₂
    linarith
  have hcomb : inner ℝ (x₂ - x₁) (g1p - g2m) ≤ 0 := by
    rw [inner_sub_right]
    linarith
  have hdecomp : x₂ - x₁ = (P (x₂ - x₁) : E) + inner ℝ (x₂ - x₁) e • e :=
    decomp_orthogonal_unit he (x₂ - x₁)
  have hsplit : inner ℝ (x₂ - x₁) (g1p - g2m) =
      inner ℝ (P (x₂ - x₁) : E) (g1p - g2m) +
        inner ℝ (x₂ - x₁) e * inner ℝ e (g1p - g2m) := by
    conv_lhs => rw [hdecomp]
    rw [inner_add_left, inner_smul_left, RCLike.conj_to_real]
  rw [hsplit] at hcomb
  have hdt : 0 ≤ inner ℝ (x₂ - x₁) e := by
    rw [inner_sub_left]; exact sub_nonneg.2 hle
  have hslope : b - a ≤ inner ℝ e (g1p - g2m) := by
    rw [inner_sub_right, real_inner_comm g1p e, real_inner_comm g2m e]
    linarith
  have hcs : -inner ℝ (P (x₂ - x₁) : E) (g1p - g2m) ≤
      (2 * (K : ℝ)) * ‖P (x₂ - x₁)‖ := by
    calc
      -inner ℝ (P (x₂ - x₁) : E) (g1p - g2m)
          = inner ℝ (-(P (x₂ - x₁) : E)) (g1p - g2m) := by rw [inner_neg_left]
      _ ≤ ‖-(P (x₂ - x₁) : E)‖ * ‖g1p - g2m‖ := real_inner_le_norm _ _
      _ = ‖P (x₂ - x₁)‖ * ‖g1p - g2m‖ := by rw [norm_neg, Submodule.norm_coe]
      _ ≤ ‖P (x₂ - x₁)‖ * (2 * (K : ℝ)) := by
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          calc
            ‖g1p - g2m‖ ≤ ‖g1p‖ + ‖g2m‖ := norm_sub_le _ _
            _ ≤ (K : ℝ) + (K : ℝ) := add_le_add hnorm₁ hnorm₂
            _ = 2 * (K : ℝ) := by ring
      _ = (2 * (K : ℝ)) * ‖P (x₂ - x₁)‖ := mul_comm _ _
  have hmul : inner ℝ (x₂ - x₁) e * (b - a) ≤ (2 * (K : ℝ)) * ‖P (x₂ - x₁)‖ := by
    have h1 : inner ℝ (x₂ - x₁) e * (b - a) ≤ inner ℝ (x₂ - x₁) e * inner ℝ e (g1p - g2m) :=
      mul_le_mul_of_nonneg_left hslope hdt
    linarith
  have hba : 0 < b - a := sub_pos.2 hab
  rw [inner_sub_left] at hmul
  calc
    inner ℝ x₂ e - inner ℝ x₁ e
        = ((inner ℝ x₂ e - inner ℝ x₁ e) * (b - a)) / (b - a) := by field_simp [hba.ne']
    _ ≤ ((2 * (K : ℝ)) * ‖P (x₂ - x₁)‖) / (b - a) :=
        div_le_div_of_nonneg_right hmul hba.le
    _ = (2 * (K : ℝ) / (b - a)) * ‖P (x₂ - x₁)‖ := by ring

variable [FiniteDimensional ℝ E]

/-- **Nondifferentiability locus of a convex function is countably `(d - 1)`-Lipschitz covered.**
Let `E` be a `d`-dimensional real inner product space, `U ⊆ E` an open convex set, and
`f : E → ℝ` convex on `U`. Then `{x ∈ U | ¬ DifferentiableAt ℝ f x}` is covered by countably many
Lipschitz images of `EuclideanSpace ℝ (Fin (d - 1))` (and is empty when `d = 0`). -/
theorem isCountablyLipschitzHypersurface_not_differentiableAt {U : Set E} {f : E → ℝ}
    (hf : ConvexOn ℝ U f) (hU : IsOpen U) :
    {x ∈ U | ¬ DifferentiableAt ℝ f x}.IsCountablyLipschitzHypersurface := by
  classical
  by_cases hnt : Nontrivial E
  · let d := Module.finrank ℝ E
    have hd_pos : 0 < d := Module.finrank_pos
    let b := stdOrthonormalBasis ℝ E
    have hloc : LocallyLipschitzOn U f :=
      (hf.locallyLipschitzOn_iff_continuousOn hU).2 (hf.continuousOn hU)
    have hball_cover : ∀ c ∈ U, ∃ (Kc : ℝ≥0) (rc : ℝ), 0 < rc ∧ Metric.ball c (2 * rc) ⊆ U ∧
        LipschitzOnWith Kc f (Metric.ball c (2 * rc)) := by
      intro c hc
      obtain ⟨Kc, t, ht, hlip⟩ := @hloc c hc
      have ht_nhds : t ∈ 𝓝 c := by rwa [hU.nhdsWithin_eq hc] at ht
      obtain ⟨δ, hδ_pos, hδ_sub⟩ :=
        Metric.mem_nhds_iff.1 (Filter.inter_mem ht_nhds (hU.mem_nhds hc))
      refine ⟨Kc, δ / 2, half_pos hδ_pos, ?_, hlip.mono ?_⟩
      · have heq : 2 * (δ / 2) = δ := by ring
        rw [heq]
        exact hδ_sub.trans Set.inter_subset_right
      · have heq : 2 * (δ / 2) = δ := by ring
        rw [heq]
        exact hδ_sub.trans Set.inter_subset_left
    choose Kc rc hrc_pos hrc_sub hlipc using fun c : U ↦ hball_cover c.1 c.2
    obtain ⟨C, hCU, hC_cnt, hC_cov⟩ := TopologicalSpace.countable_cover_nhdsWithin (s := U)
      (f := fun c ↦ if hc : c ∈ U then Metric.ball c (rc ⟨c, hc⟩) else ∅)
      fun c hc ↦ by
        simpa only [dite_eq_left hc] using mem_nhdsWithin_of_mem_nhds
          (Metric.ball_mem_nhds c (hrc_pos ⟨c, hc⟩))
    have : Countable C := hC_cnt.to_subtype
    let fE : E → EReal := fun z ↦ if z ∈ U then (f z : EReal) else ⊤
    have hconvE : Convex ℝ {p : E × ℝ | fE p.1 ≤ p.2} := convexOn_iff_convex_epigraph_ite.1 hf
    have hmem_iff : ∀ {z g : E}, z ∈ U →
        (g ∈ subdifferential (innerₗ E) fE z ↔ ∀ y ∈ U, f z + inner ℝ (y - z) g ≤ f y) := by
      intro z g hz
      simpa only [innerₗ_apply_apply] using mem_subdifferential_ite_iff (innerₗ E) (u := f) hz
    let Idx := C × Fin d × {p : ℚ × ℚ // p.1 < p.2}
    have : Countable Idx := inferInstance
    let H : Fin d → Submodule ℝ E := fun k ↦ (Submodule.span ℝ ({b k} : Set E))ᗮ
    have hH_dim : ∀ k : Fin d, Module.finrank ℝ (H k) = d - 1 := fun k ↦ by
      have hsp_dim : Module.finrank ℝ (Submodule.span ℝ ({b k} : Set E)) = 1 :=
        finrank_span_singleton (b.orthonormal.ne_zero k)
      have hadd := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ ({b k} : Set E))
      change Module.finrank ℝ (Submodule.span ℝ ({b k} : Set E)) +
        Module.finrank ℝ (H k) = d at hadd
      omega
    let eH : ∀ k : Fin d, H k ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d - 1)) := fun k ↦
      (stdOrthonormalBasis ℝ (H k)).repr.trans
        (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr (hH_dim k)))
    let piece : Idx → Set E := fun ⟨c, k, q⟩ ↦
      {x ∈ Metric.ball c.1 (rc ⟨c.1, hCU c.2⟩) |
        ∃ g₁ g₂ : E,
          (∀ y ∈ U, f x + inner ℝ (y - x) g₁ ≤ f y) ∧
          (∀ y ∈ U, f x + inner ℝ (y - x) g₂ ≤ f y) ∧
          inner ℝ g₁ (b k) ≤ (q.1.1 : ℝ) ∧ (q.1.2 : ℝ) ≤ inner ℝ g₂ (b k)}
    have hpiece_cov : ∀ idx : Idx, (piece idx).IsCountablyLipschitzHypersurface := by
      rintro ⟨c, k, q⟩
      let cU : U := ⟨c.1, hCU c.2⟩
      let L0 : ℝ≥0 := Kc cU
      let a : ℝ := q.1.1
      let bq : ℝ := q.1.2
      have hab : a < bq := Rat.cast_lt.2 q.2
      let Lslope : ℝ≥0 := ⟨2 * (L0 : ℝ) / (bq - a),
        div_nonneg (mul_nonneg two_pos.le L0.coe_nonneg) (sub_pos.2 hab).le⟩
      let P : E →L[ℝ] H k := (H k).orthogonalProjectionOnto
      let dom : Set (EuclideanSpace ℝ (Fin (d - 1))) := (fun x ↦ eH k (P x)) '' piece ⟨c, k, q⟩
      let hfun : EuclideanSpace ℝ (Fin (d - 1)) → ℝ := fun u ↦
        if hu : u ∈ dom then
          let x := hu.choose
          inner ℝ x (b k)
        else 0
      have hpair_le : ∀ {x₁ x₂ : E}, x₁ ∈ piece ⟨c, k, q⟩ → x₂ ∈ piece ⟨c, k, q⟩ →
          |inner ℝ x₁ (b k) - inner ℝ x₂ (b k)| ≤ (Lslope : ℝ) * ‖P (x₂ - x₁)‖ := by
        intro x₁ x₂ hx₁_mem hx₂_mem
        have hx₁U : x₁ ∈ U :=
          hrc_sub cU (Metric.ball_subset_ball (by linarith [hrc_pos cU]) hx₁_mem.1)
        have hx₂U : x₂ ∈ U :=
          hrc_sub cU (Metric.ball_subset_ball (by linarith [hrc_pos cU]) hx₂_mem.1)
        obtain ⟨g₁₁, g₁₂, hg₁₁, hg₁₂, hg₁a, hg₁b⟩ := hx₁_mem.2
        obtain ⟨g₂₁, g₂₂, hg₂₁, hg₂₂, hg₂a, hg₂b⟩ := hx₂_mem.2
        rcases le_total (inner ℝ x₁ (b k)) (inner ℝ x₂ (b k)) with h12 | h21
        · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h12)]
          exact abs_inner_sub_le_of_separated_subgradients (b.orthonormal.1 k) hab hx₁U hx₂U
            hg₁₂ hg₂₁
            (norm_subgradient_le_of_lipschitzOn (hrc_pos cU) (hrc_sub cU) (hlipc cU)
              hx₁_mem.1 hg₁₂)
            (norm_subgradient_le_of_lipschitzOn (hrc_pos cU) (hrc_sub cU) (hlipc cU)
              hx₂_mem.1 hg₂₁)
            hg₁b hg₂a h12
        · rw [abs_of_nonneg (sub_nonneg.2 h21)]
          have hP_symm : ‖P (x₁ - x₂)‖ = ‖P (x₂ - x₁)‖ := by
            rw [← neg_sub x₂ x₁, map_neg, norm_neg]
          rw [← hP_symm]
          exact abs_inner_sub_le_of_separated_subgradients (b.orthonormal.1 k) hab hx₂U hx₁U
            hg₂₂ hg₁₁
            (norm_subgradient_le_of_lipschitzOn (hrc_pos cU) (hrc_sub cU) (hlipc cU)
              hx₂_mem.1 hg₂₂)
            (norm_subgradient_le_of_lipschitzOn (hrc_pos cU) (hrc_sub cU) (hlipc cU)
              hx₁_mem.1 hg₁₁)
            hg₂b hg₁a h21
      have hlip_on : LipschitzOnWith Lslope hfun dom := by
        rw [lipschitzOnWith_iff_dist_le_mul]
        rintro u₁ hu₁ u₂ hu₂
        let x₁ : E := hu₁.choose
        let x₂ : E := hu₂.choose
        have hx₁_mem : x₁ ∈ piece ⟨c, k, q⟩ := hu₁.choose_spec.1
        have hx₂_mem : x₂ ∈ piece ⟨c, k, q⟩ := hu₂.choose_spec.1
        have hu₁_eq : eH k (P x₁) = u₁ := hu₁.choose_spec.2
        have hu₂_eq : eH k (P x₂) = u₂ := hu₂.choose_spec.2
        have hdist_P : ‖P (x₂ - x₁)‖ = dist u₁ u₂ := by
          rw [dist_eq_norm, norm_sub_rev, ← hu₁_eq, ← hu₂_eq, ← map_sub, ← map_sub,
            LinearIsometryEquiv.norm_map]
        have hdist_h : dist (hfun u₁) (hfun u₂) = |inner ℝ x₁ (b k) - inner ℝ x₂ (b k)| := by
          simp only [hfun, dite_eq_left hu₁, dite_eq_left hu₂, Real.dist_eq]
          rfl
        rw [hdist_h, ← hdist_P]
        exact hpair_le hx₁_mem hx₂_mem
      obtain ⟨φ, hφ_lip, hφ_eq⟩ := hlip_on.extend_real
      let gidx : EuclideanSpace ℝ (Fin (d - 1)) → E := fun u ↦ ((eH k).symm u : E) + φ u • b k
      have hgidx_lip : LipschitzWith (1 + Lslope) gidx := by
        rw [lipschitzWith_iff_dist_le_mul]
        intro u₁ u₂
        rw [dist_eq_norm]
        have hsub : gidx u₁ - gidx u₂ =
            (((eH k).symm (u₁ - u₂) : H k) : E) + (φ u₁ - φ u₂) • b k := by
          simp only [gidx, map_sub, Submodule.coe_sub, sub_smul]
          abel
        rw [hsub]
        calc
          ‖(((eH k).symm (u₁ - u₂) : H k) : E) + (φ u₁ - φ u₂) • b k‖
              ≤ ‖(((eH k).symm (u₁ - u₂) : H k) : E)‖ + ‖(φ u₁ - φ u₂) • b k‖ :=
                  norm_add_le _ _
          _ = dist u₁ u₂ + |φ u₁ - φ u₂| := by
              rw [Submodule.norm_coe, LinearIsometryEquiv.norm_map, ← dist_eq_norm, norm_smul,
                Real.norm_eq_abs, b.orthonormal.1 k, mul_one]
          _ ≤ dist u₁ u₂ + (Lslope : ℝ) * dist u₁ u₂ := by
              gcongr
              simpa only [Real.dist_eq] using hφ_lip.dist_le_mul u₁ u₂
          _ = ((1 + Lslope : ℝ≥0) : ℝ) * dist u₁ u₂ := by
              simp only [NNReal.coe_add, NNReal.coe_one]; ring
      refine Set.isCountablyLipschitzHypersurface_of_lipschitzWith hgidx_lip fun x hx ↦ ?_
      let u := eH k (P x)
      have hu_mem : u ∈ dom := ⟨x, hx, rfl⟩
      refine ⟨u, ?_⟩
      have hφu : φ u = inner ℝ x (b k) := by
        rw [← hφ_eq hu_mem]
        simp only [hfun, dite_eq_left hu_mem]
        let x' := hu_mem.choose
        have hx'_mem : x' ∈ piece ⟨c, k, q⟩ := hu_mem.choose_spec.1
        have hu_eq : eH k (P x') = u := hu_mem.choose_spec.2
        have hPx : P x' = P x := (eH k).injective hu_eq
        have hP0 : P (x - x') = 0 := by rw [map_sub, hPx, sub_self]
        have hle := hpair_le hx'_mem hx
        rw [hP0, norm_zero, mul_zero] at hle
        exact sub_eq_zero.1 (abs_nonpos_iff.1 hle)
      dsimp only [gidx]
      rw [hφu, show (eH k).symm u = P x from (eH k).symm_apply_apply (P x)]
      exact (decomp_orthogonal_unit (b.orthonormal.1 k) x).symm
    have hcov_all : {x ∈ U | ¬ DifferentiableAt ℝ f x} ⊆ ⋃ idx : Idx, piece idx := by
      rintro x ⟨hxU, hnd⟩
      obtain ⟨c, hcC, hcx⟩ := mem_iUnion₂.1 (hC_cov hxU)
      have hcU : c ∈ U := hCU hcC
      rw [dite_eq_left hcU] at hcx
      have hx_int : x ∈ interior {z | fE z ≠ ⊤} := by
        rwa [setOf_ite_ne_top, hU.interior_eq]
      obtain ⟨g₀, hg₀⟩ := nonempty_subdifferential_of_mem_interior hconvE ite_ne_bot hx_int
      have hg₀' : ∀ y ∈ U, f x + inner ℝ (y - x) g₀ ≤ f y := (hmem_iff hxU).1 hg₀
      have hnot_uniq : ¬ ∃! g : E, ∀ y ∈ U, f x + inner ℝ (y - x) g ≤ f y :=
        (hf.differentiableAt_iff_existsUnique_subgradient hU hxU).not.1 hnd
      have hg₁_ex : ∃ g₁ : E, (∀ y ∈ U, f x + inner ℝ (y - x) g₁ ≤ f y) ∧ g₁ ≠ g₀ := by
        by_contra hnone
        push Not at hnone
        exact hnot_uniq ⟨g₀, hg₀', hnone⟩
      obtain ⟨g₁, hg₁', hne⟩ := hg₁_ex
      have hk_ex : ∃ k : Fin d, inner ℝ g₁ (b k) ≠ inner ℝ g₀ (b k) := by
        by_contra hall
        push Not at hall
        have hrepr : b.repr (g₁ - g₀) = 0 := by
          ext k
          rw [b.repr_apply_apply, PiLp.zero_apply, real_inner_comm (g₁ - g₀) (b k),
            inner_sub_left, sub_eq_zero]
          exact hall k
        exact hne (sub_eq_zero.1 (b.repr.injective (by simpa using hrepr)))
      obtain ⟨k, hk⟩ := hk_ex
      have hsep : ∃ gL gR : E,
          (∀ y ∈ U, f x + inner ℝ (y - x) gL ≤ f y) ∧
          (∀ y ∈ U, f x + inner ℝ (y - x) gR ≤ f y) ∧
          inner ℝ gL (b k) < inner ℝ gR (b k) := by
        rcases lt_or_gt_of_ne hk with hlt | hgt
        · exact ⟨g₁, g₀, hg₁', hg₀', hlt⟩
        · exact ⟨g₀, g₁, hg₀', hg₁', hgt⟩
      obtain ⟨gL, gR, hgL, hgR, hLR⟩ := hsep
      obtain ⟨q₁, hq₁L, hq₁R⟩ := exists_rat_btwn hLR
      obtain ⟨q₂, hq₂L, hq₂R⟩ := exists_rat_btwn hq₁R
      have hq12 : q₁ < q₂ := Rat.cast_lt.1 hq₂L
      exact mem_iUnion.2 ⟨(⟨c, hcC⟩, k, ⟨(q₁, q₂), hq12⟩),
        hcx, gL, gR, hgL, hgR, hq₁L.le, hq₂R.le⟩
    exact (Set.isCountablyLipschitzHypersurface_iUnion hpiece_cov).subset hcov_all
  · have : Subsingleton E := not_nontrivial_iff_subsingleton.1 hnt
    have hemp : {x ∈ U | ¬ DifferentiableAt ℝ f x} = ∅ := by
      ext x
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_not]
      intro _
      have hf0 : HasFDerivAt f (0 : E →L[ℝ] ℝ) x := by
        rw [hasFDerivAt_iff_isLittleO]
        refine Asymptotics.isLittleO_iff.2 fun c hc ↦ Filter.Eventually.of_forall fun y ↦ ?_
        rw [Subsingleton.elim y x, sub_self]
        simp
      exact hf0.differentiableAt
    rw [hemp]
    exact Set.isCountablyLipschitzHypersurface_empty

/-- The nondifferentiability locus of a convex function on an open convex subset `U ⊆ E` has
Hausdorff dimension at most `finrank ℝ E - 1`. -/
theorem dimH_not_differentiableAt_le [MeasurableSpace E] [BorelSpace E]
    {U : Set E} {f : E → ℝ} (hf : ConvexOn ℝ U f) (hU : IsOpen U) :
    dimH {x ∈ U | ¬ DifferentiableAt ℝ f x} ≤ ((Module.finrank ℝ E - 1 : ℕ) : ℝ≥0∞) :=
  (hf.isCountablyLipschitzHypersurface_not_differentiableAt hU).dimH_le

/-- The nondifferentiability locus of a convex function on an open convex subset `U ⊆ E` is
covered by a Borel (`F_σ`) set of Hausdorff dimension at most `finrank ℝ E - 1`. -/
theorem exists_measurableSet_not_differentiableAt_dimH_le [MeasurableSpace E] [BorelSpace E]
    {U : Set E} {f : E → ℝ} (hf : ConvexOn ℝ U f) (hU : IsOpen U) :
    ∃ B : Set E, MeasurableSet B ∧ {x ∈ U | ¬ DifferentiableAt ℝ f x} ⊆ B ∧
      dimH B ≤ ((Module.finrank ℝ E - 1 : ℕ) : ℝ≥0∞) :=
  (hf.isCountablyLipschitzHypersurface_not_differentiableAt
    hU).exists_measurableSet_superset_dimH_le

/-- Any measure on `E` assigning zero mass to Borel sets of Hausdorff dimension at most
`finrank ℝ E - 1` assigns zero mass to the nondifferentiability locus of a convex function on an
open set `U ⊆ E`. -/
theorem measure_not_differentiableAt_eq_zero_of_dimH_le [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} (hμ : ∀ B : Set E, MeasurableSet B →
      dimH B ≤ ((Module.finrank ℝ E - 1 : ℕ) : ℝ≥0∞) → μ B = 0)
    {U : Set E} {f : E → ℝ} (hf : ConvexOn ℝ U f) (hU : IsOpen U) :
    μ {x ∈ U | ¬ DifferentiableAt ℝ f x} = 0 :=
  (hf.isCountablyLipschitzHypersurface_not_differentiableAt hU).measure_eq_zero_of_dimH_le hμ

end NondiffHypersurface

end ConvexOn

/-! ### 3. Frontiers of Convex Sets -/

namespace Convex

section FrontierHypersurface

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Frontier of a convex set is countably `(d - 1)`-Lipschitz covered.** Let `E` be a
`d`-dimensional real inner product space and `C ⊆ E` an arbitrary convex set. Then `frontier C` is
covered by countably many Lipschitz images of `EuclideanSpace ℝ (Fin (d - 1))` (and is empty when
`d = 0`). -/
theorem isCountablyLipschitzHypersurface_frontier {C : Set E} (hC : Convex ℝ C) :
    (frontier C).IsCountablyLipschitzHypersurface := by
  classical
  by_cases hnt : Nontrivial E
  · by_cases hint : (interior C).Nonempty
    · have hfr_eq : frontier C = frontier (interior C) := by
        rw [frontier, frontier, interior_interior,
          hC.closure_interior_eq_closure_of_nonempty_interior hint]
      rw [hfr_eq]
      let D : Set E := interior C
      have hD_conv : Convex ℝ D := hC.interior
      have hD_open : IsOpen D := isOpen_interior
      choose L e φ a b hex hchart _ _ hpre using fun x : frontier D ↦
        hD_conv.exists_convex_isLipschitzChartWith hD_open x.2
      obtain ⟨c, hcs, hc_cnt, hcov⟩ := TopologicalSpace.countable_cover_nhdsWithin
        (s := frontier D)
        (f := fun x ↦ if hx : x ∈ frontier D then
          e ⟨x, hx⟩ ⁻¹' normalCylinder (a ⟨x, hx⟩) (b ⟨x, hx⟩) else ∅)
        fun x hx ↦ by
          simpa only [dite_eq_left hx] using mem_nhdsWithin_of_mem_nhds
            ((hchart ⟨x, hx⟩).preimage_normalCylinder_mem_nhds (hex ⟨x, hx⟩))
      have hsub : frontier D ⊆ ⋃ x ∈ c, frontier D ∩
          (if hx : x ∈ frontier D then
            e ⟨x, hx⟩ ⁻¹' normalCylinder (a ⟨x, hx⟩) (b ⟨x, hx⟩) else ∅) := by
        intro z hz
        obtain ⟨x, hxc, hzx⟩ := mem_iUnion₂.1 (hcov hz)
        exact mem_iUnion₂.2 ⟨x, hxc, hz, hzx⟩
      refine (Set.isCountablyLipschitzHypersurface_biUnion hc_cnt fun x hxc ↦ ?_).subset hsub
      have hx : x ∈ frontier D := hcs hxc
      simp only [dite_eq_left hx]
      set p : frontier D := ⟨x, hx⟩
      have hpatch : frontier D ∩ (e p) ⁻¹' normalCylinder (a p) (b p) ⊆
          Set.range (fun y ↦ (e p).symm (normalGraphEmbedding (φ p) y)) := by
        rw [← (hchart p).image_boundaryParametrization]
        exact Set.image_subset_range _ _
      exact Set.isCountablyLipschitzHypersurface_of_lipschitzWith
        (hchart p).lipschitzWith_boundaryParametrization hpatch
    · rcases C.eq_empty_or_nonempty with rfl | ⟨c₀, hc₀⟩
      · simp only [frontier_empty]
        exact Set.isCountablyLipschitzHypersurface_empty
      · let A : AffineSubspace ℝ E := affineSpan ℝ C
        have hA_ne_top : A ≠ ⊤ :=
          (hC.interior_nonempty_iff_affineSpan_eq_top).not.1 hint
        have hc₀A : c₀ ∈ A := subset_affineSpan ℝ C hc₀
        have hdir_ne_top : A.direction ≠ ⊤ := fun htop ↦ hA_ne_top <| by
          ext x
          simp only [AffineSubspace.mem_top, iff_true]
          have hmem : x - c₀ ∈ A.direction := by rw [htop]; exact Submodule.mem_top
          simpa [vsub_eq_sub, vadd_eq_add] using
            AffineSubspace.vadd_mem_of_mem_direction hmem hc₀A
        have hdir_lt : Module.finrank ℝ A.direction < Module.finrank ℝ E :=
          Submodule.finrank_lt hdir_ne_top
        have hdir_le : Module.finrank ℝ A.direction ≤ Module.finrank ℝ E - 1 := by omega
        let k := Module.finrank ℝ A.direction
        let eA : EuclideanSpace ℝ (Fin k) ≃ₗᵢ[ℝ] A.direction :=
          ((stdOrthonormalBasis ℝ A.direction).repr.trans
            (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.refl (Fin k)))).symm
        let proj : EuclideanSpace ℝ (Fin (Module.finrank ℝ E - 1)) →
            EuclideanSpace ℝ (Fin k) :=
          fun u ↦ WithLp.toLp 2 fun i : Fin k ↦ u (Fin.castLE hdir_le i)
        let fA : EuclideanSpace ℝ (Fin (Module.finrank ℝ E - 1)) → E :=
          fun u ↦ c₀ + (eA (proj u) : E)
        have hproj_lip : LipschitzWith 1 proj := by
          rw [lipschitzWith_iff_dist_le_mul]
          intro u₁ u₂
          rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
          refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
          have hinj : Function.Injective (Fin.castLE hdir_le) := Fin.castLE_injective hdir_le
          have hsum_eq : ∑ i : Fin k, ‖(proj u₁ - proj u₂) i‖ ^ 2 =
              ∑ j ∈ Finset.image (Fin.castLE hdir_le) Finset.univ, ‖(u₁ - u₂) j‖ ^ 2 := by
            rw [Finset.sum_image (fun a _ b _ h ↦ hinj h)]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp only [proj, PiLp.sub_apply]
          rw [hsum_eq]
          exact Finset.sum_le_univ_sum_of_nonneg fun j ↦ sq_nonneg _
        have hfA_lip : LipschitzWith 1 fA := by
          rw [lipschitzWith_iff_dist_le_mul]
          intro u₁ u₂
          rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
          calc
            ‖fA u₁ - fA u₂‖ = ‖(eA (proj u₁) : E) - (eA (proj u₂) : E)‖ := by
                simp only [fA, add_sub_add_left_eq_sub]
            _ = ‖proj u₁ - proj u₂‖ := by
                rw [← Submodule.coe_sub, Submodule.norm_coe, ← map_sub,
                  LinearIsometryEquiv.norm_map]
            _ ≤ ‖u₁ - u₂‖ := by
                simpa only [NNReal.coe_one, one_mul, dist_eq_norm] using
                  hproj_lip.dist_le_mul u₁ u₂
        have hfr_sub : frontier C ⊆ Set.range fA := by
          intro x hx
          have hx_cl : x ∈ closure C := hx.1
          have hA_cl : IsClosed (A : Set E) := AffineSubspace.isClosed_of_finiteDimensional A
          have hxA : x ∈ (A : Set E) :=
            (closure_minimal (subset_affineSpan ℝ C) hA_cl) hx_cl
          have hv_mem : x - c₀ ∈ A.direction := AffineSubspace.vsub_mem_direction hxA hc₀A
          let w : EuclideanSpace ℝ (Fin k) := eA.symm ⟨x - c₀, hv_mem⟩
          let u : EuclideanSpace ℝ (Fin (Module.finrank ℝ E - 1)) :=
            WithLp.toLp 2 fun j ↦ if hj : j.1 < k then w ⟨j.1, hj⟩ else 0
          refine ⟨u, ?_⟩
          have hproj_u : proj u = w := by
            ext i
            simp only [proj, u, Fin.castLE, dite_eq_left i.2]
          dsimp only [fA]
          rw [hproj_u, eA.apply_symm_apply]
          simp [add_sub_cancel]
        exact Set.isCountablyLipschitzHypersurface_of_lipschitzWith hfA_lip hfr_sub
  · have : Subsingleton E := not_nontrivial_iff_subsingleton.1 hnt
    have hfr : frontier C = ∅ := by
      have hopen : IsOpen C := isOpen_discrete C
      have hclosed : IsClosed C := isClosed_discrete C
      rw [frontier, hclosed.closure_eq, hopen.interior_eq, Set.sdiff_self]
    rw [hfr]
    exact Set.isCountablyLipschitzHypersurface_empty

/-- The frontier of any convex set `C ⊆ E` is covered by a Borel (`F_σ`) set of Hausdorff
dimension at most `finrank ℝ E - 1`. -/
theorem exists_measurableSet_frontier_dimH_le [MeasurableSpace E] [BorelSpace E]
    {C : Set E} (hC : Convex ℝ C) :
    ∃ B : Set E, MeasurableSet B ∧ frontier C ⊆ B ∧
      dimH B ≤ ((Module.finrank ℝ E - 1 : ℕ) : ℝ≥0∞) :=
  hC.isCountablyLipschitzHypersurface_frontier.exists_measurableSet_superset_dimH_le

/-- Every measure assigning zero mass to Borel sets of Hausdorff dimension at most
`finrank ℝ E - 1` assigns zero mass to the frontier of any convex set `C ⊆ E`. -/
theorem measure_frontier_eq_zero_of_dimH_le [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} (hμ : ∀ B : Set E, MeasurableSet B →
      dimH B ≤ ((Module.finrank ℝ E - 1 : ℕ) : ℝ≥0∞) → μ B = 0)
    {C : Set E} (hC : Convex ℝ C) :
    μ (frontier C) = 0 :=
  hC.isCountablyLipschitzHypersurface_frontier.measure_eq_zero_of_dimH_le hμ

end FrontierHypersurface

end Convex

/-! ### 4. Almost-Everywhere Differentiability of Extended-Real Convex Functions -/

namespace MeasureTheory

section ExtendedRealConvex

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Let `μ` be a Borel measure on a finite-dimensional real inner product space `E` assigning zero
mass to every Borel set of Hausdorff dimension at most `finrank ℝ E - 1`. If `u : E → EReal` has
convex real epigraph, never takes `⊥`, and satisfies `∀ᵐ x ∂μ, u x ≠ ⊤`, then `μ`-almost
everywhere `u` is finite on a neighborhood and `fun x' ↦ (u x').toReal` is differentiable. -/
theorem ae_eventually_ne_top_and_differentiableAt_toReal_of_dimH_le
    {μ : Measure E} (hμ : ∀ B : Set E, MeasurableSet B →
      dimH B ≤ ((Module.finrank ℝ E - 1 : ℕ) : ℝ≥0∞) → μ B = 0)
    {u : E → EReal} (hconv : Convex ℝ {p : E × ℝ | u p.1 ≤ p.2})
    (hbot : ∀ x, u x ≠ ⊥) (hdom : ∀ᵐ x ∂μ, u x ≠ ⊤) :
    ∀ᵐ x ∂μ, (∀ᶠ x' in 𝓝 x, u x' ≠ ⊤) ∧ DifferentiableAt ℝ (fun x' ↦ (u x').toReal) x := by
  let D : Set E := {x | u x ≠ ⊤}
  have hDc : Convex ℝ D := convex_setOf_ne_top hconv
  have hconv_toReal : ConvexOn ℝ (interior D) (fun x ↦ (u x).toReal) :=
    (convexOn_toReal hconv hbot).subset interior_subset hDc.interior
  have hnull_dom : μ Dᶜ = 0 := ae_iff.1 hdom
  have hnull_fr : μ (frontier D) = 0 := hDc.measure_frontier_eq_zero_of_dimH_le hμ
  have hnull_nd : μ {x ∈ interior D | ¬ DifferentiableAt ℝ (fun x' ↦ (u x').toReal) x} = 0 :=
    hconv_toReal.measure_not_differentiableAt_eq_zero_of_dimH_le hμ isOpen_interior
  have hbad_sub :
      {x | ¬ ((∀ᶠ x' in 𝓝 x, u x' ≠ ⊤) ∧ DifferentiableAt ℝ (fun x' ↦ (u x').toReal) x)} ⊆
        Dᶜ ∪ frontier D ∪ {x ∈ interior D | ¬ DifferentiableAt ℝ (fun x' ↦ (u x').toReal) x} := by
    intro x hx
    by_cases hxD : x ∈ D
    · by_cases hxint : x ∈ interior D
      · refine Or.inr ⟨hxint, fun hd ↦ hx ⟨?_, hd⟩⟩
        exact Filter.eventually_of_mem (isOpen_interior.mem_nhds hxint)
          fun y hy ↦ interior_subset hy
      · exact Or.inl (Or.inr ⟨subset_closure hxD, hxint⟩)
    · exact Or.inl (Or.inl hxD)
  rw [ae_iff]
  exact measure_mono_null hbad_sub
    (measure_union_null (measure_union_null hnull_dom hnull_fr) hnull_nd)

/-- If a nonzero measure `μ` assigns zero mass to Borel sets of Hausdorff dimension at most
`finrank ℝ E - 1` and `u : E → EReal` has convex real epigraph with `∀ᵐ x ∂μ, u x ≠ ⊤`, then the
effective domain `{x | u x ≠ ⊤}` has nonempty interior. -/
theorem interior_nonempty_ne_top_of_dimH_le
    {μ : Measure E} (hμ0 : μ ≠ 0)
    (hμ : ∀ B : Set E, MeasurableSet B →
      dimH B ≤ ((Module.finrank ℝ E - 1 : ℕ) : ℝ≥0∞) → μ B = 0)
    {u : E → EReal} (hconv : Convex ℝ {p : E × ℝ | u p.1 ≤ p.2})
    (hdom : ∀ᵐ x ∂μ, u x ≠ ⊤) :
    (interior {x | u x ≠ ⊤}).Nonempty := by
  by_contra hnone
  have hemp : interior {x | u x ≠ ⊤} = ∅ := not_nonempty_iff_eq_empty.1 hnone
  have hDc : Convex ℝ {x | u x ≠ ⊤} := convex_setOf_ne_top hconv
  have hD_sub : {x | u x ≠ ⊤} ⊆ frontier {x | u x ≠ ⊤} := by
    intro x hx
    refine ⟨subset_closure hx, ?_⟩
    rw [hemp]
    exact notMem_empty x
  have hnull_D : μ {x | u x ≠ ⊤} = 0 :=
    measure_mono_null hD_sub (hDc.measure_frontier_eq_zero_of_dimH_le hμ)
  have hnull_univ : μ Set.univ = 0 := by
    rw [← Set.union_compl_self {x | u x ≠ ⊤}]
    exact measure_union_null hnull_D (ae_iff.1 hdom)
  exact hμ0 (Measure.measure_univ_eq_zero.1 hnull_univ)

end ExtendedRealConvex

end MeasureTheory

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

namespace ConvexOn

/-- In dimension `1`, the nondifferentiability locus of `abs : ℝ → ℝ` has Hausdorff dimension
`0 = 1 - 1`. -/
theorem dimH_not_differentiableAt_abs_real :
    {x : ℝ | ¬ DifferentiableAt ℝ (abs : ℝ → ℝ) x}.IsCountablyLipschitzHypersurface ∧
      dimH {x : ℝ | ¬ DifferentiableAt ℝ (abs : ℝ → ℝ) x} = 0 := by
  have hconv : ConvexOn ℝ (Set.univ : Set ℝ) (abs : ℝ → ℝ) :=
    ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ by
      simpa only [smul_eq_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] using
        abs_add_le (a * x) (b * y)⟩
  have hset : {x : ℝ | ¬ DifferentiableAt ℝ (abs : ℝ → ℝ) x} = {(0 : ℝ)} := by
    ext x
    simp only [mem_ofPred_eq, mem_singleton_iff]
    constructor
    · intro hnd
      by_contra hx
      exact hnd (differentiableAt_abs hx)
    · rintro rfl
      exact not_differentiableAt_abs_zero
  refine ⟨?_, ?_⟩
  · simpa only [mem_univ, true_and] using
      hconv.isCountablyLipschitzHypersurface_not_differentiableAt isOpen_univ
  · rw [hset, dimH_singleton]

/-- Sharpness witness in dimension `2`: the convex function `x ↦ |x 0|` on
`EuclideanSpace ℝ (Fin 2)` has nondifferentiability locus `{x | x 0 = 0}` of Hausdorff dimension
exactly `1 = finrank ℝ (EuclideanSpace ℝ (Fin 2)) - 1`. -/
theorem dimH_not_differentiableAt_abs_fst_fin2 :
    dimH {x : EuclideanSpace ℝ (Fin 2) | ¬ DifferentiableAt ℝ (fun y ↦ |y 0|) x} = 1 := by
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ |y 0|
  have hset : {x : EuclideanSpace ℝ (Fin 2) | ¬ DifferentiableAt ℝ f x} =
      {x : EuclideanSpace ℝ (Fin 2) | x 0 = 0} := by
    ext x
    simp only [mem_ofPred_eq, f]
    constructor
    · intro hnd
      by_contra hx
      have hproj : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) x :=
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).differentiableAt
      have hcomp : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ |y 0|) x :=
        DifferentiableAt.comp x (differentiableAt_abs hx) hproj
      exact hnd hcomp
    · intro hx0 hd
      let v0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
      let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ x + t • v0
      have hγ : DifferentiableAt ℝ γ 0 :=
        (differentiableAt_const x).add
          ((differentiableAt_id : DifferentiableAt ℝ (fun t : ℝ ↦ t) (0 : ℝ)).smul_const v0)
      have hd' : DifferentiableAt ℝ f (γ 0) := by
        simpa only [γ, zero_smul, add_zero] using hd
      have hcomp : DifferentiableAt ℝ (f ∘ γ) 0 := hd'.comp 0 hγ
      have hcomp_eq : f ∘ γ = (abs : ℝ → ℝ) := by
        ext t
        simp [f, γ, v0, hx0]
      rw [hcomp_eq] at hcomp
      exact not_differentiableAt_abs_zero hcomp
  let ι : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ WithLp.toLp 2 ![0, t]
  have hι_iso : Isometry ι := by
    rw [isometry_iff_dist_eq]
    intro t₁ t₂
    rw [dist_eq_norm, dist_eq_norm]
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [ι]
  have hrange : {x : EuclideanSpace ℝ (Fin 2) | x 0 = 0} = ι '' Set.univ := by
    ext x
    simp only [mem_ofPred_eq, mem_image, mem_univ, true_and]
    constructor
    · intro hx0
      refine ⟨x 1, ?_⟩
      ext i
      fin_cases i
      · simp [ι, hx0]
      · simp [ι]
    · rintro ⟨t, rfl⟩
      simp [ι]
  rw [hset, hrange, hι_iso.dimH_image, Real.dimH_univ_eq_finrank, Module.finrank_self,
    Nat.cast_one]

end ConvexOn

namespace Convex

/-- Non-vacuity witness in dimension `1`: the closed interval `Icc (0 : ℝ) 1` is convex and its
frontier `{0, 1}` is countably `0`-Lipschitz covered with Hausdorff dimension `0`. -/
theorem isCountablyLipschitzHypersurface_frontier_Icc_real :
    (frontier (Set.Icc (0 : ℝ) 1)).IsCountablyLipschitzHypersurface ∧
      dimH (frontier (Set.Icc (0 : ℝ) 1)) = 0 :=
  ⟨(convex_Icc (0 : ℝ) 1).isCountablyLipschitzHypersurface_frontier,
    le_antisymm (by simpa using (convex_Icc (0 : ℝ) 1).dimH_frontier_le) zero_le⟩

end Convex

end Witnesses

end
