module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Affine.Isometry
public import Mathlib.Topology.Connected.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.MetricSpace.Bounded
import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On
import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On.AbsolutelyContinuous
import TauCeti.Analysis.Contour.Curve.Rectangle
import TauCeti.Analysis.Contour.Winding.AbsolutelyContinuous.Concat
import TauCeti.Analysis.Contour.Winding.AbsolutelyContinuous.Reparam
import TauCeti.Analysis.Contour.Winding.Number.Rectangle
import TauCeti.Analysis.Contour.Winding.UnboundedComponent

/-!
# Adelson–Vel'skii Property (P), Sublinear Growth, Comparison Principle, and Winding-Number Split

This module develops the topological and complex-analytic foundation for the planar
Adelson–Vel'skii theorem:

1. **Property (P) (`PaperLib.EuclideanGeometry.HasNoBoundedAffineCap`)**: for `U : ℝ² → ℝ`, every
   connected component of every strict affine superlevel set `{z | A z < U z}` and sublevel set
   `{z | U z < A z}` is unbounded, with closure under negation, affine shifts, and planar affine
   isometries, plus nontrivial witnesses.
2. **Sublinear Growth (`PaperLib.EuclideanGeometry.HasSublinearGrowth`)**: `|U z| ≤ ε * ‖z‖` for
   large `‖z‖` on any normed additive commutative group, with negation, bounded-range,
   affine-isometry invariance, cocompact limit equivalence on proper normed additive commutative
   groups, and nontrivial witnesses.
3. **Comparison / Maximum Principle (`le_of_frontier_le`, `ge_of_frontier_ge`,
   `sSup_le_sSup_frontier`, `sInf_frontier_le_sInf`)**: boundary comparison on bounded open planar
   domains for functions with Property (P).
4. **Disconnected Superlevel Set via Winding Numbers (`exists_affine_disconnected_superlevel`,
   `exists_affine_two_components_superlevel`)**: every non-constant continuous function on `ℝ²`
   with sublinear growth and Property (P) admits a non-constant affine map `A` (`A.linear ≠ 0`)
   whose strict superlevel set `{z | A z < U z}` is disconnected.

All results are proved under standard Lean axioms.

## Main definitions

- `PaperLib.EuclideanGeometry.HasNoBoundedAffineCap`: Adelson–Vel'skii Property (P) forbidding
  bounded connected components of strict affine superlevel and sublevel sets on `ℝ²`.
- `PaperLib.EuclideanGeometry.HasSublinearGrowth`: sublinear growth `|U z| ≤ ε * ‖z‖` at infinity
  on a normed additive commutative group.

## Main results

- `PaperLib.EuclideanGeometry.HasNoBoundedAffineCap.neg`, `HasNoBoundedAffineCap.add_const`,
  `HasNoBoundedAffineCap.sub_affine`, `HasNoBoundedAffineCap.comp_affineIsometryEquiv`,
  `hasNoBoundedAffineCap_const`, `not_hasNoBoundedAffineCap_bump`.
- `PaperLib.EuclideanGeometry.HasSublinearGrowth.neg`, `HasSublinearGrowth.of_isBounded_range`,
  `HasSublinearGrowth.comp_affineIsometryEquiv`, `hasSublinearGrowth_iff_tendsto_cocompact`,
  `hasSublinearGrowth_const`, `not_hasSublinearGrowth_id`.
- `PaperLib.EuclideanGeometry.HasNoBoundedAffineCap.le_of_frontier_le`,
  `HasNoBoundedAffineCap.ge_of_frontier_ge`, `HasNoBoundedAffineCap.sSup_le_sSup_frontier`,
  `HasNoBoundedAffineCap.sInf_frontier_le_sInf`.
- `PaperLib.EuclideanGeometry.HasNoBoundedAffineCap.exists_affine_disconnected_superlevel`,
  `HasNoBoundedAffineCap.exists_affine_two_components_superlevel`.

## References

- G. M. Adelson-Vel'skii, *Generalization of a geometric theorem of S. N. Bernstein*,
  Dokl. Akad. Nauk SSSR (N.S.) **49** (1945), 399–401.
- D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Springer, 2001, `doi:10.1007/978-3-642-61798-0`.
- W. Rudin, *Real and Complex Analysis*, 3rd ed., McGraw-Hill, 1987.
-/

public section

open Bornology Filter Metric Set Topology

namespace PaperLib.EuclideanGeometry

/-! ### Property (P): No Bounded Affine Caps -/

/-- Property (P) of Adelson–Vel'skii: for every affine function `A : ℝ² → ℝ`, every connected
component of the strict superlevel set `{z | A z < U z}` and every connected component of the
strict sublevel set `{z | U z < A z}` is unbounded. -/
def HasNoBoundedAffineCap (U : EuclideanSpace ℝ (Fin 2) → ℝ) : Prop :=
  ∀ (A : AffineMap ℝ (EuclideanSpace ℝ (Fin 2)) ℝ),
    (∀ z ∈ {z | A z < U z}, ¬ IsBounded (connectedComponentIn {z | A z < U z} z)) ∧
    (∀ z ∈ {z | U z < A z}, ¬ IsBounded (connectedComponentIn {z | U z < A z} z))

theorem hasNoBoundedAffineCap_def (U : EuclideanSpace ℝ (Fin 2) → ℝ) :
    HasNoBoundedAffineCap U ↔
      ∀ (A : AffineMap ℝ (EuclideanSpace ℝ (Fin 2)) ℝ),
        (∀ z ∈ {z | A z < U z}, ¬ IsBounded (connectedComponentIn {z | A z < U z} z)) ∧
        (∀ z ∈ {z | U z < A z}, ¬ IsBounded (connectedComponentIn {z | U z < A z} z)) :=
  Iff.rfl

theorem hasNoBoundedAffineCap_iff (U : EuclideanSpace ℝ (Fin 2) → ℝ) :
    HasNoBoundedAffineCap U ↔
      ∀ (A : AffineMap ℝ (EuclideanSpace ℝ (Fin 2)) ℝ),
        (∀ z ∈ {z | A z < U z}, ¬ IsBounded (connectedComponentIn {z | A z < U z} z)) ∧
        (∀ z ∈ {z | U z < A z}, ¬ IsBounded (connectedComponentIn {z | U z < A z} z)) :=
  Iff.rfl

/-- Property (P) is invariant under negation. -/
theorem HasNoBoundedAffineCap.neg {U : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hU : HasNoBoundedAffineCap U) : HasNoBoundedAffineCap (-U) := by
  intro A
  have h := hU (-A)
  have h1 : {z | A z < (-U) z} = {z | U z < (-A) z} := by ext z; simp [lt_neg]
  have h2 : {z | (-U) z < A z} = {z | (-A) z < U z} := by ext z; simp [neg_lt]
  simpa only [h1, h2] using And.intro h.2 h.1

/-- Property (P) is invariant under subtracting an affine function. -/
theorem HasNoBoundedAffineCap.sub_affine {U : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hU : HasNoBoundedAffineCap U) (B : AffineMap ℝ (EuclideanSpace ℝ (Fin 2)) ℝ) :
    HasNoBoundedAffineCap (fun z ↦ U z - B z) := by
  intro A
  have h := hU (A + B)
  have h1 : {z | A z < U z - B z} = {z | (A + B) z < U z} := by
    ext z; simp [lt_sub_iff_add_lt]
  have h2 : {z | U z - B z < A z} = {z | U z < (A + B) z} := by
    ext z; simp [sub_lt_iff_lt_add]
  simpa only [h1, h2] using h

/-- Property (P) is invariant under adding a constant. -/
theorem HasNoBoundedAffineCap.add_const {U : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hU : HasNoBoundedAffineCap U) (c : ℝ) :
    HasNoBoundedAffineCap (fun z ↦ U z + c) := by
  simpa only [AffineMap.const_apply, sub_neg_eq_add] using
    hU.sub_affine (AffineMap.const ℝ (EuclideanSpace ℝ (Fin 2)) (-c))

/-- Property (P) is invariant under composition with any planar affine isometry equivalence. -/
theorem HasNoBoundedAffineCap.comp_affineIsometryEquiv {U : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hU : HasNoBoundedAffineCap U)
    (Φ : EuclideanSpace ℝ (Fin 2) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2)) :
    HasNoBoundedAffineCap (U ∘ Φ) := by
  intro A
  let A' : AffineMap ℝ (EuclideanSpace ℝ (Fin 2)) ℝ :=
    A.comp Φ.symm.toAffineEquiv.toAffineMap
  have hA' : ∀ w, A' w = A (Φ.symm w) := fun _ ↦ rfl
  have hcomp_bdd : ∀ (S T : Set (EuclideanSpace ℝ (Fin 2))),
      (∀ z, z ∈ S ↔ Φ z ∈ T) →
      (∀ w ∈ T, ¬ IsBounded (connectedComponentIn T w)) →
      ∀ z ∈ S, ¬ IsBounded (connectedComponentIn S z) := by
    intro S T hST hT z hz hbdd
    have hΦT : Φ.toHomeomorph '' S = T := by
      ext w
      exact ⟨by rintro ⟨x, hx, rfl⟩; exact (hST x).mp hx,
        fun hw ↦ ⟨Φ.symm w, (hST (Φ.symm w)).mpr (by simpa using hw), by simp⟩⟩
    have himg : Φ.toHomeomorph '' connectedComponentIn S z =
        connectedComponentIn T (Φ z) := by
      have h := Φ.toHomeomorph.image_connectedComponentIn (s := S) hz
      rwa [hΦT] at h
    exact hT (Φ z) ((hST z).mp hz) (himg ▸ Φ.isometry.lipschitzWith.isBounded_image hbdd)
  exact ⟨hcomp_bdd _ _ (fun z ↦ by simp [hA']) (hU A').1,
    hcomp_bdd _ _ (fun z ↦ by simp [hA']) (hU A').2⟩

private lemma not_isBounded_halfplane_lt (A : AffineMap ℝ (EuclideanSpace ℝ (Fin 2)) ℝ)
    (c : ℝ) {z : EuclideanSpace ℝ (Fin 2)} (hz : A z < c) :
    ¬ IsBounded (connectedComponentIn {w | A w < c} z) := by
  intro hbdd
  have hconv : Convex ℝ {w | A w < c} := by
    intro x hx y hy a b ha hb hab
    have hx' : A x < c := hx
    have hy' : A y < c := hy
    change A (a • x + b • y) < c
    have hxy : a • x + b • y = (b • (y - x)) +ᵥ x := by
      rw [vadd_eq_add, smul_sub, show a = 1 - b by linarith, sub_smul, one_smul]; abel
    rw [hxy, AffineMap.map_vadd, map_smul, smul_eq_mul, vadd_eq_add,
      show A.linear (y - x) = A y - A x by simpa [vsub_eq_sub] using A.linear_apply_vsub y x,
      show b * (A y - A x) + A x = a * A x + b * A y by rw [show a = 1 - b by linarith]; ring]
    rcases ha.eq_or_lt with rfl | ha'
    · rw [show b = 1 by linarith]; simpa using hy'
    · have h1 : a * A x < a * c := mul_lt_mul_of_pos_left hx' ha'
      have h2 : b * A y ≤ b * c := mul_le_mul_of_nonneg_left hy'.le hb
      have h3 : a * c + b * c = c := by rw [← add_mul, hab, one_mul]
      linarith
  obtain ⟨R, hR⟩ := (hbdd.subset (hconv.isPreconnected.subset_connectedComponentIn hz subset_rfl))
    |>.subset_closedBall z
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let v : EuclideanSpace ℝ (Fin 2) := if A.linear e₀ ≤ 0 then e₀ else -e₀
  have hv_norm : ‖v‖ = 1 := by dsimp [v]; split_ifs <;> simp [e₀]
  have hv_le : A.linear v ≤ 0 := by
    dsimp [v]; split_ifs with h
    · exact h
    · simp only [map_neg, Left.neg_nonpos_iff]; linarith
  let t : ℝ := max R 0 + 1
  have ht : 0 < t := by positivity
  have hw_mem : t • v + z ∈ {w | A w < c} := by
    change A ((t • v) +ᵥ z) < c
    rw [AffineMap.map_vadd, map_smul, smul_eq_mul, vadd_eq_add]; nlinarith
  have hw_dist : dist (t • v + z) z ≤ R := mem_closedBall.mp (hR hw_mem)
  rw [dist_eq_norm, add_sub_cancel_right, norm_smul, Real.norm_of_nonneg ht.le, hv_norm,
    mul_one] at hw_dist
  linarith [le_max_left R 0]

/-- Every constant function on `ℝ²` satisfies Property (P). -/
theorem hasNoBoundedAffineCap_const (c : ℝ) :
    HasNoBoundedAffineCap (fun _ : EuclideanSpace ℝ (Fin 2) ↦ c) := by
  intro A
  refine ⟨fun z hz ↦ not_isBounded_halfplane_lt A c hz, fun z hz ↦ ?_⟩
  have h := not_isBounded_halfplane_lt (-A) (-c) (neg_lt_neg (show c < A z from hz))
  have heq : {w | (-A) w < -c} = {w | c < A w} := by ext w; simp
  rwa [heq] at h

/-- A compactly supported continuous bump on `ℝ²` fails Property (P), since its strict
zero-superlevel set is the unit ball `Metric.ball 0 1`. -/
theorem not_hasNoBoundedAffineCap_bump :
    ¬ HasNoBoundedAffineCap (fun z : EuclideanSpace ℝ (Fin 2) ↦ max 0 (1 - ‖z‖)) := by
  intro hU
  let A : AffineMap ℝ (EuclideanSpace ℝ (Fin 2)) ℝ := AffineMap.const ℝ _ 0
  have h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ {z | A z < max 0 (1 - ‖z‖)} := by simp [A]
  have hsub : connectedComponentIn {z | A z < max 0 (1 - ‖z‖)} 0 ⊆ Metric.ball 0 1 := by
    refine (connectedComponentIn_subset _ _).trans fun z hz ↦ ?_
    simp only [Set.mem_ofPred_eq, AffineMap.const_apply, lt_max_iff, lt_self_iff_false,
      false_or, sub_pos, A] at hz
    simpa [Metric.mem_ball, dist_zero_right] using hz
  exact (hU A).1 0 h0 (Metric.isBounded_ball.subset hsub)

/-! ### Sublinear Growth -/

/-- A function `U : E → ℝ` on a normed additive commutative group has sublinear growth if
`|U z| ≤ ε * ‖z‖` for every `ε > 0` and all sufficiently large `‖z‖`. -/
def HasSublinearGrowth {E : Type*} [NormedAddCommGroup E] (U : E → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧ ∀ z : E, R ≤ ‖z‖ → |U z| ≤ ε * ‖z‖

theorem hasSublinearGrowth_def {E : Type*} [NormedAddCommGroup E] (U : E → ℝ) :
    HasSublinearGrowth U ↔
      ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧ ∀ z : E, R ≤ ‖z‖ → |U z| ≤ ε * ‖z‖ :=
  Iff.rfl

theorem hasSublinearGrowth_iff {E : Type*} [NormedAddCommGroup E] (U : E → ℝ) :
    HasSublinearGrowth U ↔
      ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧ ∀ z : E, R ≤ ‖z‖ → |U z| ≤ ε * ‖z‖ :=
  Iff.rfl

/-- Sublinear growth is preserved under negation. -/
theorem HasSublinearGrowth.neg {E : Type*} [NormedAddCommGroup E] {U : E → ℝ}
    (hU : HasSublinearGrowth U) : HasSublinearGrowth (-U) := fun ε hε ↦
  let ⟨R, hR, h⟩ := hU ε hε; ⟨R, hR, fun z hz ↦ by simpa using h z hz⟩

/-- Every function with bounded range has sublinear growth. -/
theorem HasSublinearGrowth.of_isBounded_range {E : Type*} [NormedAddCommGroup E] {U : E → ℝ}
    (hU : IsBounded (Set.range U)) : HasSublinearGrowth U := by
  obtain ⟨M, hM⟩ := hU.subset_closedBall 0
  have hMb : ∀ z : E, |U z| ≤ max M 0 := fun z ↦ by
    have h := mem_closedBall_zero_iff.mp (hM (mem_range_self z))
    rw [Real.norm_eq_abs] at h
    exact h.trans (le_max_left _ _)
  intro ε hε
  refine ⟨max M 0 / ε + 1, by positivity, fun z hz ↦ ?_⟩
  have hmul : max M 0 ≤ ε * (max M 0 / ε + 1) := by
    rw [mul_add, mul_div_cancel₀ _ hε.ne']; linarith
  exact (hMb z).trans (hmul.trans (mul_le_mul_of_nonneg_left hz hε.le))

/-- Sublinear growth is invariant under composition with any affine isometry equivalence. -/
theorem HasSublinearGrowth.comp_affineIsometryEquiv {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {U : E → ℝ} (hU : HasSublinearGrowth U) (Φ : E ≃ᵃⁱ[ℝ] E) :
    HasSublinearGrowth (U ∘ Φ) := by
  intro ε hε
  obtain ⟨R, hR, h⟩ := hU (ε / 2) (half_pos hε)
  let c : ℝ := ‖Φ 0‖
  refine ⟨max (R + c) (2 * c + 1), by positivity, fun z hz ↦ ?_⟩
  have hRc : R + c ≤ ‖z‖ := (le_max_left _ _).trans hz
  have h2c : 2 * c + 1 ≤ ‖z‖ := (le_max_right _ _).trans hz
  have hdist : ‖Φ z - Φ 0‖ = ‖z‖ := by
    simpa [dist_eq_norm, sub_zero] using Φ.isometry.dist_eq z 0
  have hlow : ‖z‖ - c ≤ ‖Φ z‖ := by linarith [norm_sub_le (Φ z) (Φ 0)]
  have hup : ‖Φ z‖ ≤ ‖z‖ + c := by linarith [norm_le_norm_sub_add (Φ z) (Φ 0)]
  have hcz : c ≤ ‖z‖ := by linarith [norm_nonneg (Φ 0), h2c]
  exact (h (Φ z) (by linarith)).trans (by nlinarith [hup, hcz])

/-- On a proper normed additive commutative group, sublinear growth is equivalent to
`|U z| / ‖z‖ → 0` along the cocompact filter. -/
theorem hasSublinearGrowth_iff_tendsto_cocompact {E : Type*} [NormedAddCommGroup E]
    [ProperSpace E] (U : E → ℝ) :
    HasSublinearGrowth U ↔
      Tendsto (fun z : E ↦ |U z| / ‖z‖) (cocompact E) (𝓝 0) := by
  constructor
  · intro hU
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨R, hR, h⟩ := hU (ε / 2) (half_pos hε)
    filter_upwards [(tendsto_norm_cocompact_atTop (E := E)).eventually (eventually_ge_atTop R)]
      with z hz
    have hz_pos : 0 < ‖z‖ := lt_of_lt_of_le hR hz
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (abs_nonneg _) hz_pos.le)]
    linarith [(div_le_iff₀ hz_pos).mpr (h z hz)]
  · intro hT ε hε
    rw [Metric.tendsto_nhds] at hT
    obtain ⟨r, hr⟩ := Metric.closedBall_compl_subset_of_mem_cocompact (hT ε hε) (0 : E)
    refine ⟨max r 0 + 1, by positivity, fun z hz ↦ ?_⟩
    have hz_pos : 0 < ‖z‖ := lt_of_lt_of_le (by positivity) hz
    have hlt : dist (|U z| / ‖z‖) 0 < ε := hr (by
      simp only [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le]
      linarith [le_max_left r 0])
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (abs_nonneg _) hz_pos.le)] at hlt
    exact (div_le_iff₀ hz_pos).mp hlt.le

/-- Every constant function on a normed additive commutative group has sublinear growth. -/
theorem hasSublinearGrowth_const {E : Type*} [NormedAddCommGroup E] (c : ℝ) :
    HasSublinearGrowth (fun _ : E ↦ c) :=
  HasSublinearGrowth.of_isBounded_range (isBounded_iff_subset_closedBall 0 |>.mpr
    ⟨|c|, by rintro _ ⟨_, rfl⟩; simp [Metric.mem_closedBall, Real.norm_eq_abs]⟩)

/-- The identity function on `ℝ` does not have sublinear growth. -/
theorem not_hasSublinearGrowth_id : ¬ HasSublinearGrowth (id : ℝ → ℝ) := by
  intro h
  obtain ⟨R, hR, hRle⟩ := h (1 / 2) (by norm_num)
  have h1 := hRle R (by rw [Real.norm_of_nonneg hR.le])
  simp only [id_eq, Real.norm_of_nonneg hR.le, abs_of_pos hR] at h1
  linarith

/-! ### Comparison / Maximum Principle -/

/-- **Maximum comparison principle**: for a function `U` satisfying
Property (P), if `D` is a bounded open planar set and `U - A ≤ M` on `frontier D`, then
`U - A ≤ M` throughout `D`. -/
theorem HasNoBoundedAffineCap.le_of_frontier_le {U : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hU : HasNoBoundedAffineCap U) (A : AffineMap ℝ (EuclideanSpace ℝ (Fin 2)) ℝ)
    {D : Set (EuclideanSpace ℝ (Fin 2))} (hD_open : IsOpen D) (hD_bdd : IsBounded D)
    {M : ℝ} (hfr : ∀ w ∈ frontier D, U w - A w ≤ M) :
    ∀ z ∈ D, U z - A z ≤ M := by
  intro z₀ hz₀
  by_contra hgt
  push Not at hgt
  let c : ℝ := (M + (U z₀ - A z₀)) / 2
  have hMc : M < c := by dsimp [c]; linarith
  have hcU : c < U z₀ - A z₀ := by dsimp [c]; linarith
  let Ac : AffineMap ℝ (EuclideanSpace ℝ (Fin 2)) ℝ :=
    A + AffineMap.const ℝ (EuclideanSpace ℝ (Fin 2)) c
  let S : Set (EuclideanSpace ℝ (Fin 2)) := {z | Ac z < U z}
  let Z : Set (EuclideanSpace ℝ (Fin 2)) := connectedComponentIn S z₀
  have hz₀S : z₀ ∈ S := by change A z₀ + c < U z₀; linarith
  have hZ_disj_fr : Disjoint Z (frontier D) :=
    disjoint_left.mpr fun w hwZ hwfr ↦ by
      have hwS : A w + c < U w := connectedComponentIn_subset S z₀ hwZ
      linarith [hfr w hwfr]
  have hZD : Z ⊆ D := by
    refine isPreconnected_connectedComponentIn.subset_left_of_subset_union
      hD_open isClosed_closure.isOpen_compl
      (disjoint_compl_right.mono_left subset_closure) (fun w hwZ ↦ ?_)
      ⟨z₀, mem_connectedComponentIn hz₀S, hz₀⟩
    by_cases hwD : w ∈ D
    · exact Or.inl hwD
    · exact Or.inr fun hwcl ↦
        disjoint_left.mp hZ_disj_fr hwZ (hD_open.frontier_eq ▸ ⟨hwcl, hwD⟩)
  exact (hU Ac).1 z₀ hz₀S (hD_bdd.subset hZD)

/-- **Minimum comparison principle**: for a function `U` satisfying
Property (P), if `D` is a bounded open planar set and `M ≤ U - A` on `frontier D`, then
`M ≤ U - A` throughout `D`. -/
theorem HasNoBoundedAffineCap.ge_of_frontier_ge {U : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hU : HasNoBoundedAffineCap U) (A : AffineMap ℝ (EuclideanSpace ℝ (Fin 2)) ℝ)
    {D : Set (EuclideanSpace ℝ (Fin 2))} (hD_open : IsOpen D) (hD_bdd : IsBounded D)
    {M : ℝ} (hfr : ∀ w ∈ frontier D, M ≤ U w - A w) :
    ∀ z ∈ D, M ≤ U z - A z := by
  intro z hz
  have h := hU.neg.le_of_frontier_le (-A) hD_open hD_bdd (M := -M)
    (fun w hw ↦ by change -U w - (-A w) ≤ -M; linarith [hfr w hw]) z hz
  change -U z - (-A z) ≤ -M at h
  linarith

/-- **Supremum comparison principle**: for a nonempty bounded open planar set
`D` and continuous `U` with Property (P), `sSup ((U - A) '' D) ≤ sSup ((U - A) '' frontier D)`. -/
theorem HasNoBoundedAffineCap.sSup_le_sSup_frontier {U : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hU_cont : Continuous U) (hU : HasNoBoundedAffineCap U)
    (A : AffineMap ℝ (EuclideanSpace ℝ (Fin 2)) ℝ)
    {D : Set (EuclideanSpace ℝ (Fin 2))} (hD_open : IsOpen D) (hD_bdd : IsBounded D)
    (hD_ne : D.Nonempty) :
    sSup ((fun z ↦ U z - A z) '' D) ≤ sSup ((fun z ↦ U z - A z) '' frontier D) := by
  have hfr_bdd : BddAbove ((fun z ↦ U z - A z) '' frontier D) :=
    ((isCompact_of_isClosed_isBounded isClosed_frontier
      (hD_bdd.closure.subset frontier_subset_closure)).image
      (hU_cont.sub A.continuous_of_finiteDimensional)).bddAbove
  refine csSup_le (hD_ne.image _) ?_
  rintro _ ⟨z, hz, rfl⟩
  exact hU.le_of_frontier_le A hD_open hD_bdd (fun w hw ↦ le_csSup hfr_bdd ⟨w, hw, rfl⟩) z hz

/-- **Infimum comparison principle**: for a nonempty bounded open planar set
`D` and continuous `U` with Property (P), `sInf ((U - A) '' frontier D) ≤ sInf ((U - A) '' D)`. -/
theorem HasNoBoundedAffineCap.sInf_frontier_le_sInf {U : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hU_cont : Continuous U) (hU : HasNoBoundedAffineCap U)
    (A : AffineMap ℝ (EuclideanSpace ℝ (Fin 2)) ℝ)
    {D : Set (EuclideanSpace ℝ (Fin 2))} (hD_open : IsOpen D) (hD_bdd : IsBounded D)
    (hD_ne : D.Nonempty) :
    sInf ((fun z ↦ U z - A z) '' frontier D) ≤ sInf ((fun z ↦ U z - A z) '' D) := by
  have hfr_bdd : BddBelow ((fun z ↦ U z - A z) '' frontier D) :=
    ((isCompact_of_isClosed_isBounded isClosed_frontier
      (hD_bdd.closure.subset frontier_subset_closure)).image
      (hU_cont.sub A.continuous_of_finiteDimensional)).bddBelow
  refine le_csInf (hD_ne.image _) ?_
  rintro _ ⟨z, hz, rfl⟩
  exact hU.ge_of_frontier_ge A hD_open hD_bdd (fun w hw ↦ csInf_le hfr_bdd ⟨w, hw, rfl⟩) z hz

/-! ### Winding-Number Disconnection Lemma -/

section WindingSplit

open TauCeti TauCeti.Contour

/-- Piecewise-`C¹` joinability inside `G ⊆ ℂ` via a curve on `[0, 1]`. -/
private def IsPiecewiseC1JoinedIn (G : Set ℂ) (x y : ℂ) : Prop :=
  ∃ γ : ℝ → ℂ, IsPiecewiseC1On γ 0 1 ∧ γ 0 = x ∧ γ 1 = y ∧ ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ G

private lemma isPiecewiseC1JoinedIn_refl {G : Set ℂ} {x : ℂ} (hx : x ∈ G) :
    IsPiecewiseC1JoinedIn G x x :=
  ⟨fun _ ↦ x, IsPiecewiseC1On.of_contDiffOn contDiffOn_const, rfl, rfl, fun _ _ ↦ hx⟩

private lemma isPiecewiseC1JoinedIn_segment {G : Set ℂ} {x y : ℂ}
    (hseg : ∀ t ∈ Icc (0 : ℝ) 1, x + t • (y - x) ∈ G) :
    IsPiecewiseC1JoinedIn G x y :=
  ⟨fun t ↦ x + t • (y - x),
    IsPiecewiseC1On.of_contDiffOn (contDiffOn_const.add (contDiffOn_id.smul contDiffOn_const)),
    by simp, by simp, hseg⟩

private lemma isPiecewiseC1On_comp_mul {γ : ℝ → ℂ} {a b c : ℝ} (hc : 0 < c)
    (hγ : IsPiecewiseC1On γ (c * a) (c * b)) :
    IsPiecewiseC1On (fun t ↦ γ (c * t)) a b := by
  obtain ⟨p, hp, hC1⟩ := hγ.exists_breakpoints
  have hmem : ∀ {t : ℝ}, t ∈ uIcc a b → c * t ∈ uIcc (c * a) (c * b) := fun {t} ht ↦ by
    rw [← Set.image_const_mul_uIcc]; exact ⟨t, ht, rfl⟩
  refine IsPiecewiseC1On.of_breakpoints
    (hγ.continuousOn.comp (continuous_const_mul c).continuousOn fun _ ht ↦ hmem ht)
    (p.image (· / c)) ?_ fun d e hde hdisj ↦ ?_
  · intro x hx
    simp only [Finset.coe_image, mem_image, Finset.mem_coe] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    have hy' := hp hy
    rw [← mul_min_of_nonneg _ _ hc.le, ← mul_max_of_nonneg _ _ hc.le] at hy'
    exact ⟨(lt_div_iff₀ hc).mpr (by linarith [hy'.1]), (div_lt_iff₀ hc).mpr (by linarith [hy'.2])⟩
  · have hsub : Icc (c * d) (c * e) ⊆ uIcc (c * a) (c * b) := fun s hs ↦ by
      have hs' : s / c ∈ Icc d e :=
        ⟨(le_div_iff₀ hc).mpr (by linarith [hs.1]), (div_le_iff₀ hc).mpr (by linarith [hs.2])⟩
      simpa [mul_div_cancel₀ s hc.ne'] using hmem (hde hs')
    have hdisj' : Disjoint (↑p : Set ℝ) (Ioo (c * d) (c * e)) := by
      rw [Set.disjoint_left] at hdisj ⊢
      intro x hxp hx
      exact hdisj (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hxp))
        ⟨(lt_div_iff₀ hc).mpr (by linarith [hx.1]), (div_lt_iff₀ hc).mpr (by linarith [hx.2])⟩
    exact (hC1 _ _ hsub hdisj').comp ((contDiff_const.mul contDiff_id).contDiffOn)
      fun t ht ↦ ⟨mul_le_mul_of_nonneg_left ht.1 hc.le, mul_le_mul_of_nonneg_left ht.2 hc.le⟩

private lemma isPiecewiseC1JoinedIn_trans {G : Set ℂ} {x y z : ℂ}
    (hxy : IsPiecewiseC1JoinedIn G x y) (hyz : IsPiecewiseC1JoinedIn G y z) :
    IsPiecewiseC1JoinedIn G x z := by
  obtain ⟨γ₁, hγ₁, hγ₁0, hγ₁1, hγ₁G⟩ := hxy
  obtain ⟨γ₂, hγ₂, hγ₂0, hγ₂1, hγ₂G⟩ := hyz
  let η₁ : ℝ → ℂ := fun t ↦ γ₁ (2 * t)
  let η₂ : ℝ → ℂ := fun t ↦ γ₂ (2 * t - 1)
  have hη₁ : IsPiecewiseC1On η₁ 0 (1 / 2) :=
    isPiecewiseC1On_comp_mul (a := 0) (b := 1 / 2) (c := 2) (by norm_num)
      (by convert hγ₁ using 1 <;> norm_num)
  have hη₂ : IsPiecewiseC1On η₂ (1 / 2) 1 := by
    have hshift : IsPiecewiseC1On (fun u ↦ γ₂ (u - 1)) 1 2 := by
      convert hγ₂.comp_add_const (-1) using 1 <;> norm_num
    exact isPiecewiseC1On_comp_mul (a := 1 / 2) (b := 1) (c := 2) (by norm_num)
      (by convert hshift using 1 <;> norm_num)
  refine ⟨fun t ↦ if t ≤ 1 / 2 then η₁ t else η₂ t,
    hη₁.if_le hη₂ (by norm_num) (by norm_num)
      (by dsimp [η₁, η₂]; norm_num; exact hγ₁1.trans hγ₂0.symm),
    by dsimp [η₁]; norm_num; exact hγ₁0, by dsimp [η₂]; norm_num; exact hγ₂1, fun t ht ↦ ?_⟩
  dsimp only
  split_ifs with h
  · exact hγ₁G (2 * t) ⟨by linarith [ht.1], by linarith⟩
  · exact hγ₂G (2 * t - 1) ⟨by linarith, by linarith [ht.2]⟩

private lemma isPiecewiseC1JoinedIn_symm {G : Set ℂ} {x y : ℂ}
    (hxy : IsPiecewiseC1JoinedIn G x y) : IsPiecewiseC1JoinedIn G y x := by
  obtain ⟨γ, hγ, hγ0, hγ1, hγG⟩ := hxy
  exact ⟨fun t ↦ γ (1 - t), by simpa using (hγ.comp_const_sub 1).symm,
    by simp [hγ1], by simp [hγ0], fun t ht ↦ hγG (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩⟩

/-- Every two points in the same connected component of an open subset `G ⊆ ℂ` are joined by a
piecewise-`C¹` curve in `G` on `[0, 1]`. -/
private lemma isPiecewiseC1JoinedIn_of_mem_connectedComponentIn {G : Set ℂ} (hG : IsOpen G)
    {x y : ℂ} (hy : y ∈ connectedComponentIn G x) : IsPiecewiseC1JoinedIn G x y := by
  have hxG : x ∈ G := by
    by_contra hx; rw [connectedComponentIn_eq_empty hx] at hy; exact hy
  have hball_join : ∀ z ∈ G, ∃ r > 0, Metric.ball z r ⊆ G ∧
      ∀ w ∈ Metric.ball z r, IsPiecewiseC1JoinedIn G z w := fun z hz ↦ by
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hG z hz
    refine ⟨r, hr, hball, fun w hw ↦ isPiecewiseC1JoinedIn_segment fun t ht ↦ hball ?_⟩
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
    have hw' : ‖w - z‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hw
    calc t * ‖w - z‖ ≤ 1 * ‖w - z‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)
      _ < r := by linarith
  let S : Set ℂ := {z ∈ G | IsPiecewiseC1JoinedIn G x z}
  let T : Set ℂ := {z ∈ G | ¬ IsPiecewiseC1JoinedIn G x z}
  have hS_open : IsOpen S := Metric.isOpen_iff.mpr fun z ⟨hzG, hxz⟩ ↦
    let ⟨r, hr, hball, hjoin⟩ := hball_join z hzG
    ⟨r, hr, fun w hw ↦ ⟨hball hw, isPiecewiseC1JoinedIn_trans hxz (hjoin w hw)⟩⟩
  have hT_open : IsOpen T := Metric.isOpen_iff.mpr fun z ⟨hzG, hnxz⟩ ↦
    let ⟨r, hr, hball, hjoin⟩ := hball_join z hzG
    ⟨r, hr, fun w hw ↦ ⟨hball hw, fun hxw ↦
      hnxz (isPiecewiseC1JoinedIn_trans hxw (isPiecewiseC1JoinedIn_symm (hjoin w hw)))⟩⟩
  have hsub : connectedComponentIn G x ⊆ S :=
    isPreconnected_connectedComponentIn.subset_left_of_subset_union hS_open hT_open
      (disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.2)
      (fun z hz ↦ by
        have hzG : z ∈ G := connectedComponentIn_subset G x hz
        by_cases hxz : IsPiecewiseC1JoinedIn G x z
        · exact Or.inl ⟨hzG, hxz⟩
        · exact Or.inr ⟨hzG, hxz⟩)
      ⟨x, mem_connectedComponentIn hxG, hxG, isPiecewiseC1JoinedIn_refl hxG⟩
  exact (hsub hy).2

private lemma ac_affine (c d a b : ℝ) :
    AbsolutelyContinuousOnInterval (fun t : ℝ ↦ c * t + d) a b :=
  (IsPiecewiseC1On.of_contDiffOn
    ((contDiffOn_const.mul contDiffOn_id).add contDiffOn_const)).absolutelyContinuousOnInterval

private lemma windingNumber_comp_affine_pos {γ : ℝ → ℂ} {c d a b e f : ℝ} {w : ℂ}
    (hγ : IsPiecewiseC1On γ e f) (hc : 0 ≤ c) (hab : a ≤ b)
    (he : c * a + d = e) (hf : c * b + d = f) (hnot : w ∉ γ '' uIcc e f) :
    windingNumber (γ ∘ fun t ↦ c * t + d) a b w = windingNumber γ e f w :=
  hγ.absolutelyContinuousOnInterval.windingNumber_comp_of_monotoneOn
    (ac_affine c d a b) hab (fun _ _ _ _ h ↦ by nlinarith) he hf hnot

private lemma windingNumber_comp_affine_neg {γ : ℝ → ℂ} {c d a b e f : ℝ} {w : ℂ}
    (hγ : IsPiecewiseC1On γ e f) (hc : c ≤ 0) (hab : a ≤ b)
    (he : c * a + d = f) (hf : c * b + d = e) (hnot : w ∉ γ '' uIcc e f) :
    windingNumber (γ ∘ fun t ↦ c * t + d) a b w = -windingNumber γ e f w :=
  hγ.absolutelyContinuousOnInterval.windingNumber_comp_of_antitoneOn
    (ac_affine c d a b) hab (fun _ _ _ _ h ↦ by nlinarith) he hf hnot

/-- Concatenation of two curves `γ` on `[0, 1]` and `δ` on `[0, 1]` into a curve on `[0, 2]`. -/
private noncomputable def concatCurve (γ δ : ℝ → ℂ) : ℝ → ℂ :=
  fun t ↦ if t ≤ 1 then γ t else δ (t - 1)

private lemma isPiecewiseC1On_concatCurve {γ δ : ℝ → ℂ}
    (hγ : IsPiecewiseC1On γ 0 1) (hδ : IsPiecewiseC1On δ 0 1) (hjoin : γ 1 = δ 0) :
    IsPiecewiseC1On (concatCurve γ δ) 0 2 := by
  have hδ' : IsPiecewiseC1On (fun t ↦ δ (t - 1)) 1 2 := by
    convert hδ.comp_add_const (-1) using 1 <;> norm_num
  exact hγ.if_le hδ' (by norm_num) (by norm_num) (by simpa using hjoin)

private lemma windingNumber_concatCurve {γ δ : ℝ → ℂ} {w : ℂ}
    (hγ : IsPiecewiseC1On γ 0 1) (hδ : IsPiecewiseC1On δ 0 1) (hjoin : γ 1 = δ 0)
    (hγ_av : ∀ t ∈ Icc (0 : ℝ) 1, γ t ≠ w) (hδ_av : ∀ t ∈ Icc (0 : ℝ) 1, δ t ≠ w) :
    windingNumber (concatCurve γ δ) 0 2 w = windingNumber γ 0 1 w + windingNumber δ 0 1 w := by
  have hcat := isPiecewiseC1On_concatCurve hγ hδ hjoin
  have hcat_01 : IsPiecewiseC1On (concatCurve γ δ) 0 1 := hcat.mono (by
    rw [uIcc_of_le zero_le_one, uIcc_of_le (by norm_num)]; exact Icc_subset_Icc_right (by norm_num))
  have hcat_12 : IsPiecewiseC1On (concatCurve γ δ) 1 2 := hcat.mono (by
    rw [uIcc_of_le (by norm_num), uIcc_of_le (by norm_num)]; exact Icc_subset_Icc_left zero_le_one)
  have hnot_01 : w ∉ concatCurve γ δ '' uIcc (0 : ℝ) 1 := by
    rintro ⟨t, ht, rfl⟩; rw [uIcc_of_le zero_le_one] at ht
    exact hγ_av t ht (by simp [concatCurve, ht.2])
  have hnot_12 : w ∉ concatCurve γ δ '' uIcc (1 : ℝ) 2 := by
    rintro ⟨t, ht, htw⟩; rw [uIcc_of_le (by norm_num)] at ht; dsimp [concatCurve] at htw
    split_ifs at htw with h
    · have ht1 : t = 1 := le_antisymm h ht.1; subst ht1; exact hγ_av 1 ⟨zero_le_one, le_rfl⟩ htw
    · exact hδ_av (t - 1) ⟨by linarith, by linarith [ht.2]⟩ htw
  have h01 : windingNumber (concatCurve γ δ) 0 1 w = windingNumber γ 0 1 w :=
    windingNumber_congr_curve fun t ht ↦ by
      rw [uIoo_of_le zero_le_one] at ht; simp [concatCurve, ht.2.le]
  have h12 : windingNumber (concatCurve γ δ) 1 2 w = windingNumber δ 0 1 w := by
    rw [windingNumber_congr_curve (γ₂ := δ ∘ fun t ↦ 1 * t + (-1)) fun t ht ↦ by
      rw [uIoo_of_le (by norm_num)] at ht; simp [concatCurve, not_le.mpr ht.1, sub_eq_add_neg]]
    exact windingNumber_comp_affine_pos hδ zero_le_one (by norm_num) (by norm_num) (by norm_num)
      fun ⟨t, ht, htw⟩ ↦ hδ_av t (uIcc_of_le (zero_le_one (α := ℝ)) ▸ ht) htw
  rw [hcat_01.absolutelyContinuousOnInterval.windingNumber_concat
    hcat_12.absolutelyContinuousOnInterval hnot_01 hnot_12, h01, h12]

private lemma windingNumber_rev {γ : ℝ → ℂ} {w : ℂ}
    (hγ : IsPiecewiseC1On γ 0 1) (havoid : ∀ t ∈ Icc (0 : ℝ) 1, γ t ≠ w) :
    windingNumber (fun t ↦ γ (1 - t)) 0 1 w = -windingNumber γ 0 1 w := by
  rw [windingNumber_congr_curve (γ₂ := γ ∘ fun t ↦ (-1) * t + 1) fun t _ ↦ by
    change γ (1 - t) = γ ((-1) * t + 1); congr 1; ring]
  exact windingNumber_comp_affine_neg hγ (by norm_num) zero_le_one (by norm_num) (by norm_num)
    fun ⟨t, ht, htw⟩ ↦ havoid t (uIcc_of_le (zero_le_one (α := ℝ)) ▸ ht) htw

/-- Canonical linear isometry equivalence identifying `ℂ` with `EuclideanSpace ℝ (Fin 2)`. -/
private noncomputable def complexToE2 : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  Complex.orthonormalBasisOneI.repr

private lemma complexToE2_apply_zero (z : ℂ) : complexToE2 z 0 = z.re := by
  simp [complexToE2, Complex.orthonormalBasisOneI_repr_apply]

private lemma complexToE2_apply_one (z : ℂ) : complexToE2 z 1 = z.im := by
  simp [complexToE2, Complex.orthonormalBasisOneI_repr_apply]

/-- For a lower-U polygonal path `γm` and an upper-U polygonal path `γp` around `0` from `-R₀`
to `d` with `R₀ > 0`, `d > 0`, `ε > 0`, the winding numbers of `γm` and `γp` about `0` differ. -/
private lemma windingNumber_rect_paths_ne {R₀ d ε : ℝ} (hR₀ : 0 < R₀) (hd : 0 < d) (hε : 0 < ε) :
    ∃ (γm γp : ℝ → ℂ),
      IsPiecewiseC1On γm 0 1 ∧ IsPiecewiseC1On γp 0 1 ∧
      γm 0 = ((-R₀ : ℝ) : ℂ) ∧ γm 1 = (d : ℂ) ∧
      γp 0 = ((-R₀ : ℝ) : ℂ) ∧ γp 1 = (d : ℂ) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, (γm t).re ∈ Icc (-R₀) d ∧ (γm t).im ∈ Icc (-ε) 0 ∧
        ((γm t).re = -R₀ ∨ (γm t).re = d ∨ (γm t).im = -ε)) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, (γp t).re ∈ Icc (-R₀) d ∧ (γp t).im ∈ Icc 0 ε ∧
        ((γp t).re = -R₀ ∨ (γp t).re = d ∨ (γp t).im = ε)) ∧
      windingNumber γm 0 1 0 ≠ windingNumber γp 0 1 0 := by
  let z₀ : ℂ := (-R₀ : ℝ) + (-ε : ℝ) * Complex.I
  let w₀ : ℂ := (d : ℝ) + (ε : ℝ) * Complex.I
  let Rbd : ℝ → ℂ := Complex.rectBoundary z₀ w₀
  let η : ℝ → ℂ := fun t ↦ Rbd (t + 7 / 2)
  let γm : ℝ → ℂ := fun t ↦ η (2 * t)
  let γp : ℝ → ℂ := fun t ↦ η (4 - 2 * t)
  have hz₀_re : z₀.re = -R₀ := by simp [z₀]
  have hz₀_im : z₀.im = -ε := by simp [z₀]
  have hw₀_re : w₀.re = d := by simp [w₀]
  have hw₀_im : w₀.im = ε := by simp [w₀]
  have hper : Function.Periodic Rbd 4 := Complex.periodic_rectBoundary z₀ w₀
  have hRbd_pw : IsPiecewiseC1On Rbd 0 4 := Complex.isPiecewiseC1On_rectBoundary z₀ w₀
  have hη_pw : IsPiecewiseC1On η 0 4 := by
    have h48 : IsPiecewiseC1On Rbd 4 8 :=
      (by convert hRbd_pw.comp_add_const (-4) using 1 <;> norm_num :
        IsPiecewiseC1On (fun t ↦ Rbd (t + -4)) 4 8).congr fun t _ ↦ by
        simpa [sub_eq_add_neg, add_assoc] using hper (t - 4)
    have hsub0 : uIcc (7 / 2 : ℝ) (15 / 2) ⊆ uIcc 0 8 := by
      rw [uIcc_of_le (by norm_num), uIcc_of_le (by norm_num)]
      exact Icc_subset_Icc (by norm_num) (by norm_num)
    convert ((hRbd_pw.trans h48).mono hsub0).comp_add_const (7 / 2) using 1 <;> norm_num
  have hsub {f : ℝ → ℂ} (hf : IsPiecewiseC1On f 0 4) (a b : ℝ)
      (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 4) : IsPiecewiseC1On f a b :=
    hf.mono (by rw [uIcc_of_le hab, uIcc_of_le (by norm_num)]; exact Icc_subset_Icc ha hb)
  have hγm_pw : IsPiecewiseC1On γm 0 1 :=
    isPiecewiseC1On_comp_mul (a := 0) (b := 1) (c := 2) (by norm_num)
      (by convert hsub hη_pw 0 2 le_rfl (by norm_num) (by norm_num) using 1 <;> norm_num)
  have hγp_pw : IsPiecewiseC1On γp 0 1 :=
    isPiecewiseC1On_comp_mul (a := 0) (b := 1) (c := 2) (by norm_num)
      (by convert ((hsub hη_pw 2 4 (by norm_num) (by norm_num) le_rfl).comp_const_sub 4).symm
            using 1 <;> norm_num)
  have hη0 : η 0 = ((-R₀ : ℝ) : ℂ) := by
    dsimp [η, Rbd]
    rw [zero_add, Complex.rectBoundary_of_mem_Icc_three_four ⟨by norm_num, by norm_num⟩]
    exact Complex.ext (by simp [hz₀_re]) (by simp [hz₀_im, hw₀_im]; ring)
  have hη2 : η 2 = (d : ℂ) := by
    dsimp [η]; rw [show (2 : ℝ) + 7 / 2 = 3 / 2 + 4 by ring, hper (3 / 2)]
    dsimp [Rbd]; rw [Complex.rectBoundary_of_mem_Icc_one_two ⟨by norm_num, by norm_num⟩]
    exact Complex.ext (by simp [hw₀_re]) (by simp [hz₀_im, hw₀_im]; ring)
  have hη4 : η 4 = ((-R₀ : ℝ) : ℂ) := by
    dsimp [η]; rw [show (4 : ℝ) + 7 / 2 = 7 / 2 + 4 by ring, hper (7 / 2)]; simpa [η] using hη0
  have hγm_prop : ∀ t ∈ Icc (0 : ℝ) 1, (γm t).re ∈ Icc (-R₀) d ∧ (γm t).im ∈ Icc (-ε) 0 ∧
      ((γm t).re = -R₀ ∨ (γm t).re = d ∨ (γm t).im = -ε) := fun t ht ↦ by
    dsimp [γm, η]
    by_cases h1 : 2 * t ≤ 1 / 2
    · dsimp [Rbd]; rw [Complex.rectBoundary_of_mem_Icc_three_four ⟨by linarith [ht.1], by linarith⟩]
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, Or.inl ?_⟩ <;> simp [hz₀_re, hz₀_im, hw₀_im] <;> nlinarith [ht.1]
    · rw [show 2 * t + 7 / 2 = (2 * t - 1 / 2) + 4 by ring, hper]; dsimp [Rbd]
      by_cases h2 : 2 * t ≤ 3 / 2
      · rw [Complex.rectBoundary_of_mem_Icc_zero_one ⟨by linarith, by linarith⟩]
        refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, Or.inr (Or.inr ?_)⟩ <;>
          simp [hz₀_re, hz₀_im, hw₀_re] <;> nlinarith
      · rw [Complex.rectBoundary_of_mem_Icc_one_two ⟨by linarith, by linarith [ht.2]⟩]
        refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, Or.inr (Or.inl ?_)⟩ <;>
          simp [hw₀_re, hz₀_im, hw₀_im] <;> nlinarith [ht.2]
  have hγp_prop : ∀ t ∈ Icc (0 : ℝ) 1, (γp t).re ∈ Icc (-R₀) d ∧ (γp t).im ∈ Icc 0 ε ∧
      ((γp t).re = -R₀ ∨ (γp t).re = d ∨ (γp t).im = ε) := fun t ht ↦ by
    dsimp [γp, η]; rw [show 4 - 2 * t + 7 / 2 = (7 / 2 - 2 * t) + 4 by ring, hper]; dsimp [Rbd]
    by_cases h1 : 2 * t ≤ 1 / 2
    · rw [Complex.rectBoundary_of_mem_Icc_three_four ⟨by linarith, by linarith [ht.1]⟩]
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, Or.inl ?_⟩ <;> simp [hz₀_re, hz₀_im, hw₀_im] <;> nlinarith [ht.1]
    · by_cases h2 : 2 * t ≤ 3 / 2
      · rw [Complex.rectBoundary_of_mem_Icc_two_three ⟨by linarith, by linarith⟩]
        refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, Or.inr (Or.inr ?_)⟩ <;>
          simp [hz₀_re, hw₀_re, hw₀_im] <;> nlinarith
      · rw [Complex.rectBoundary_of_mem_Icc_one_two ⟨by linarith [ht.2], by linarith⟩]
        refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, Or.inr (Or.inl ?_)⟩ <;>
          simp [hw₀_re, hz₀_im, hw₀_im] <;> nlinarith [ht.2]
  have h0_mem : (0 : ℂ) ∈ Ioo z₀.re w₀.re ×ℂ Ioo z₀.im w₀.im := by
    simp only [Complex.mem_reProdIm, mem_Ioo, Complex.zero_re, Complex.zero_im,
      hz₀_re, hw₀_re, hz₀_im, hw₀_im]
    exact ⟨⟨by linarith, hd⟩, ⟨by linarith, hε⟩⟩
  have hRbd_avoid : ∀ t : ℝ, Rbd t ≠ 0 := fun t ht ↦ by
    have hfr : (0 : ℂ) ∈ frontier (Complex.Rectangle z₀ w₀) :=
      ht ▸ Complex.rectBoundary_mem_frontier (z := z₀) (w := w₀) t
    have hint : (0 : ℂ) ∈ interior (Complex.Rectangle z₀ w₀) := by
      rw [Complex.interior_rectangle (by linarith) (by linarith)]; exact h0_mem
    exact disjoint_left.mp disjoint_interior_frontier hint hfr
  have hnot (f : ℝ → ℂ) (hf : ∀ t, f t ≠ 0) (a b : ℝ) : (0 : ℂ) ∉ f '' uIcc a b :=
    fun ⟨t, _, ht⟩ ↦ hf t ht
  have hsplit {f : ℝ → ℂ} (hf : IsPiecewiseC1On f 0 4) (hav : ∀ t, f t ≠ 0) (m : ℝ)
      (hm0 : 0 ≤ m) (hm4 : m ≤ 4) :
      windingNumber f 0 4 0 = windingNumber f 0 m 0 + windingNumber f m 4 0 :=
    (hsub hf 0 m le_rfl hm0 hm4).absolutelyContinuousOnInterval.windingNumber_concat
      (hsub hf m 4 hm0 hm4 le_rfl).absolutelyContinuousOnInterval (hnot f hav _ _) (hnot f hav _ _)
  have hη_one : windingNumber η 0 4 0 = 1 := by
    have hpart1 : windingNumber η 0 (1 / 2) 0 = windingNumber Rbd (7 / 2) 4 0 := by
      rw [windingNumber_congr_curve (γ₂ := Rbd ∘ fun t ↦ 1 * t + 7 / 2) fun t _ ↦ by simp [η]]
      exact windingNumber_comp_affine_pos (hsub hRbd_pw (7 / 2) 4 (by norm_num) (by norm_num)
        le_rfl) zero_le_one (by norm_num) (by norm_num) (by norm_num) (hnot Rbd hRbd_avoid _ _)
    have hpart2 : windingNumber η (1 / 2) 4 0 = windingNumber Rbd 0 (7 / 2) 0 := by
      rw [windingNumber_congr_curve (γ₂ := Rbd ∘ fun t ↦ 1 * t + (-1 / 2)) fun t _ ↦ by
        change Rbd (t + 7 / 2) = Rbd (1 * t + (-1 / 2))
        rw [show t + 7 / 2 = (1 * t + (-1 / 2)) + 4 by ring, hper]]
      exact windingNumber_comp_affine_pos (hsub hRbd_pw 0 (7 / 2) le_rfl (by norm_num)
        (by norm_num)) zero_le_one (by norm_num) (by norm_num) (by norm_num)
        (hnot Rbd hRbd_avoid _ _)
    rw [hsplit hη_pw (fun _ ↦ hRbd_avoid _) (1 / 2) (by norm_num) (by norm_num), hpart1, hpart2,
      add_comm, ← hsplit hRbd_pw hRbd_avoid (7 / 2) (by norm_num) (by norm_num),
      windingNumber_rectBoundary_eq_one h0_mem]
  have hγm_eq : windingNumber γm 0 1 0 = windingNumber η 0 2 0 := by
    rw [windingNumber_congr_curve (γ₂ := η ∘ fun t ↦ 2 * t + 0) fun t _ ↦ by simp [γm]]
    exact windingNumber_comp_affine_pos (hsub hη_pw 0 2 le_rfl (by norm_num) (by norm_num))
      (by norm_num) zero_le_one (by norm_num) (by norm_num) (hnot η (fun _ ↦ hRbd_avoid _) _ _)
  have hγp_eq : windingNumber γp 0 1 0 = -windingNumber η 2 4 0 := by
    rw [windingNumber_congr_curve (γ₂ := η ∘ fun t ↦ (-2) * t + 4) fun t _ ↦ by
      change η (4 - 2 * t) = η ((-2) * t + 4); congr 1; ring]
    exact windingNumber_comp_affine_neg (hsub hη_pw 2 4 (by norm_num) (by norm_num) le_rfl)
      (by norm_num) zero_le_one (by norm_num) (by norm_num) (hnot η (fun _ ↦ hRbd_avoid _) _ _)
  refine ⟨γm, γp, hγm_pw, hγp_pw, by simpa [γm] using hη0, by simpa [γm] using hη2,
    by simpa [γp] using hη4,
    by change η (4 - 2 * 1) = (d : ℂ); rw [show (4 : ℝ) - 2 * 1 = 2 by norm_num]; exact hη2,
    hγm_prop, hγp_prop, fun heq ↦ ?_⟩
  rw [hγm_eq, hγp_eq] at heq
  have h0 : windingNumber η 0 2 0 + windingNumber η 2 4 0 = 0 := by rw [heq, neg_add_cancel]
  exact one_ne_zero (hη_one.symm.trans
    ((hsplit hη_pw (fun _ ↦ hRbd_avoid _) 2 (by norm_num) (by norm_num)).trans h0))

/-- Construct a planar affine isometry equivalence sending `p` to `0` and `q` to `(‖q - p‖, 0)`. -/
private lemma exists_affineIsometryEquiv_axis {p q : EuclideanSpace ℝ (Fin 2)} (hpq : p ≠ q) :
    ∃ Φ : EuclideanSpace ℝ (Fin 2) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2),
      Φ 0 = p ∧ Φ (complexToE2 (‖q - p‖ : ℂ)) = q := by
  have hd : 0 < ‖q - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hpq.symm)
  let u : ℂ := complexToE2.symm (q - p) / (‖q - p‖ : ℂ)
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_div, complexToE2.symm.norm_map, Complex.norm_real, Real.norm_of_nonneg hd.le,
      div_self hd.ne']
  have hu0 : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu_norm]; exact one_ne_zero)
  have hu_mul : u * (‖q - p‖ : ℂ) = complexToE2.symm (q - p) :=
    div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hd.ne')
  let rotC : ℂ ≃ₗᵢ[ℝ] ℂ :=
    { toLinearEquiv :=
        { toFun := fun z ↦ u * z
          invFun := fun z ↦ u⁻¹ * z
          map_add' := fun x y ↦ mul_add u x y
          map_smul' := fun r x ↦ by simp only [Complex.real_smul, RingHom.id_apply]; ring
          left_inv := fun z ↦ by simp [hu0]
          right_inv := fun z ↦ by simp [hu0] }
      norm_map' := fun z ↦ by change ‖u * z‖ = ‖z‖; rw [norm_mul, hu_norm, one_mul] }
  let Φ : EuclideanSpace ℝ (Fin 2) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (complexToE2.symm.trans (rotC.trans complexToE2)).toAffineIsometryEquiv.trans
      (AffineIsometryEquiv.constVAdd ℝ _ p)
  have hΦ_eval : ∀ x, Φ x = p + complexToE2 (u * complexToE2.symm x) := fun _ ↦ rfl
  refine ⟨Φ, by rw [hΦ_eval]; simp, ?_⟩
  rw [hΦ_eval, LinearIsometryEquiv.symm_apply_apply, hu_mul,
    LinearIsometryEquiv.apply_symm_apply, add_sub_cancel]

/-- Two piecewise-`C¹` paths in an open superlevel set `{A < V}` with the same endpoints have the
same winding number about `0` when `0` lies in an unbounded component of `{V < A}`. -/
private lemma windingNumber_eq_of_unbounded_sublevel {V : EuclideanSpace ℝ (Fin 2) → ℝ}
    {A : AffineMap ℝ (EuclideanSpace ℝ (Fin 2)) ℝ}
    (h0sub : V 0 < A 0) (hunb : ¬ IsBounded (connectedComponentIn {v | V v < A v} 0))
    {γ₁ γ₂ : ℝ → ℂ} {B Q : ℂ}
    (h₁ : IsPiecewiseC1On γ₁ 0 1) (h₂ : IsPiecewiseC1On γ₂ 0 1)
    (h₁0 : γ₁ 0 = B) (h₁1 : γ₁ 1 = Q) (h₂0 : γ₂ 0 = B) (h₂1 : γ₂ 1 = Q)
    (h₁G : ∀ s ∈ Icc (0 : ℝ) 1, A (complexToE2 (γ₁ s)) < V (complexToE2 (γ₁ s)))
    (h₂G : ∀ s ∈ Icc (0 : ℝ) 1, A (complexToE2 (γ₂ s)) < V (complexToE2 (γ₂ s))) :
    windingNumber γ₁ 0 1 0 = windingNumber γ₂ 0 1 0 := by
  let γ₂r : ℝ → ℂ := fun s ↦ γ₂ (1 - s)
  have h₂r : IsPiecewiseC1On γ₂r 0 1 := by simpa [γ₂r] using (h₂.comp_const_sub 1).symm
  have hjoin : γ₁ 1 = γ₂r 0 := by simp [γ₂r, h₁1, h₂1]
  have hloop_pw := isPiecewiseC1On_concatCurve h₁ h₂r hjoin
  have hloop_cl : concatCurve γ₁ γ₂r 0 = concatCurve γ₁ γ₂r 2 := by
    dsimp [concatCurve, γ₂r]; norm_num; exact h₁0.trans h₂0.symm
  have hloop_G : ∀ s ∈ uIcc (0 : ℝ) 2,
      A (complexToE2 (concatCurve γ₁ γ₂r s)) < V (complexToE2 (concatCurve γ₁ γ₂r s)) := by
    intro s hs; rw [uIcc_of_le (by norm_num)] at hs; dsimp [concatCurve]
    split_ifs with h
    · exact h₁G s ⟨hs.1, h⟩
    · exact h₂G (1 - (s - 1)) ⟨by linarith [hs.2], by linarith⟩
  have hloop_0 : windingNumber (concatCurve γ₁ γ₂r) 0 2 0 = 0 := by
    refine hloop_pw.windingNumber_eq_zero_of_unbounded_component hloop_cl fun hbdd ↦ hunb ?_
    have hsub_compl : complexToE2.symm '' {v | V v < A v} ⊆
        (concatCurve γ₁ γ₂r '' uIcc (0 : ℝ) 2)ᶜ := by
      rintro z ⟨v, hv, rfl⟩ ⟨s, hs, hsz⟩
      have hsG := hloop_G s hs
      rw [hsz, LinearIsometryEquiv.apply_symm_apply] at hsG
      exact not_lt.mpr hsG.le hv
    have hcc_sub : complexToE2.symm '' connectedComponentIn {v | V v < A v} 0 ⊆
        connectedComponentIn (concatCurve γ₁ γ₂r '' uIcc (0 : ℝ) 2)ᶜ 0 :=
      (isPreconnected_connectedComponentIn.image _
        complexToE2.symm.continuous.continuousOn).subset_connectedComponentIn
        ⟨0, mem_connectedComponentIn h0sub, by simp⟩
        ((Set.image_mono (connectedComponentIn_subset _ _)).trans hsub_compl)
    simpa [Set.image_image] using
      complexToE2.isometry.lipschitzWith.isBounded_image (hbdd.subset hcc_sub)
  have h₁_av : ∀ s ∈ Icc (0 : ℝ) 1, γ₁ s ≠ 0 := fun s hs h0 ↦ by
    have := h₁G s hs; rw [h0, map_zero] at this; linarith
  have h₂_av : ∀ s ∈ Icc (0 : ℝ) 1, γ₂ s ≠ 0 := fun s hs h0 ↦ by
    have := h₂G s hs; rw [h0, map_zero] at this; linarith
  have h₂r_av : ∀ s ∈ Icc (0 : ℝ) 1, γ₂r s ≠ 0 := fun s hs ↦
    h₂_av (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
  rw [windingNumber_concatCurve h₁ h₂r hjoin h₁_av h₂r_av, windingNumber_rev h₂ h₂_av] at hloop_0
  exact sub_eq_zero.mp (by simpa [sub_eq_add_neg] using hloop_0)

/-- Vertical-segment ball membership criterion used for both `γm` (at `t = T > 0`) and `γp`
(at `t = -T < 0`). -/
private lemma mem_superlevel_of_vertical_ball {fV : ℂ → ℝ} {α c r x₀ t : ℝ} {z : ℂ}
    (hball : Metric.ball (x₀ : ℂ) r ⊆ {w : ℂ | α * w.re + c < fV w})
    (hre : z.re = x₀) (him_lt : |z.im| < r) (ht_im : t * z.im ≤ 0) :
    α * z.re + t * z.im + c < fV z := by
  have hz_ball : z ∈ Metric.ball (x₀ : ℂ) r := by
    rw [Metric.mem_ball, Complex.dist_eq,
      show z - (x₀ : ℂ) = (z.im : ℂ) * Complex.I by apply Complex.ext <;> simp [hre],
      norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs]
    exact him_lt
  linarith [show α * z.re + c < fV z from hball hz_ball]

/-- A fixed compact path `γ` inside `{z | α * z.re + t * z.im + c < fV z}` remains inside
`{z | α * z.re + u * z.im + c < fV z}` for all `u` sufficiently close to `t`. -/
private lemma eventually_mem_superlevel_along_path {fV : ℂ → ℝ} (hfV_cont : Continuous fV)
    {α c t : ℝ} {γ : ℝ → ℂ} (hγc : ContinuousOn γ (Icc 0 1))
    (hγG : ∀ s ∈ Icc (0 : ℝ) 1, α * (γ s).re + t * (γ s).im + c < fV (γ s)) :
    ∀ᶠ u in 𝓝 t, ∀ s ∈ Icc (0 : ℝ) 1, α * (γ s).re + u * (γ s).im + c < fV (γ s) := by
  obtain ⟨s₀, hs₀, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨0, left_mem_Icc.mpr zero_le_one⟩
    ((hfV_cont.comp_continuousOn hγc).sub
      (((continuousOn_const.mul (Complex.continuous_re.comp_continuousOn hγc)).add
        (continuousOn_const.mul (Complex.continuous_im.comp_continuousOn hγc))).add
          continuousOn_const))
  let δ : ℝ := fV (γ s₀) - (α * (γ s₀).re + t * (γ s₀).im + c)
  have hδ : 0 < δ := sub_pos.mpr (hγG s₀ hs₀)
  obtain ⟨s₁, _, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr zero_le_one⟩
    (continuous_abs.comp_continuousOn (Complex.continuous_im.comp_continuousOn hγc))
  let M : ℝ := |(γ s₁).im| + 1
  have hM : 0 < M := by positivity
  refine Filter.eventually_of_mem (Metric.ball_mem_nhds t (div_pos hδ hM)) fun u hu s hs ↦ ?_
  have hut : |u - t| < δ / M := by simpa [Metric.mem_ball, Real.dist_eq] using hu
  have h1 : δ ≤ fV (γ s) - (α * (γ s).re + t * (γ s).im + c) := hmin hs
  have h2 : |(γ s).im| ≤ M := by dsimp [M]; linarith [show |(γ s).im| ≤ |(γ s₁).im| from hmax hs]
  have h3 : |(u - t) * (γ s).im| < δ := by
    rw [abs_mul]
    calc |u - t| * |(γ s).im| ≤ |u - t| * M := mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
      _ < (δ / M) * M := mul_lt_mul_of_pos_right hut hM
      _ = δ := div_mul_cancel₀ δ hM.ne'
  linarith [(abs_lt.mp h3).2]

/-- Core normalized case of `exists_affine_two_components_superlevel`, where `V 0 < V (d, 0)`
with `d > 0`. -/
private lemma exists_affine_two_components_normalized {V : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hV_cont : Continuous V) (hV_sub : HasSublinearGrowth V) (hV_P : HasNoBoundedAffineCap V)
    {d : ℝ} (hd : 0 < d) (hV0d : V 0 < V (complexToE2 (d : ℂ))) :
    ∃ A : AffineMap ℝ (EuclideanSpace ℝ (Fin 2)) ℝ,
      A.linear ≠ 0 ∧
      ∃ x ∈ {z | A z < V z}, ∃ y ∈ {z | A z < V z},
        y ∉ connectedComponentIn {z | A z < V z} x := by
  let c : ℝ := (V 0 + V (complexToE2 (d : ℂ))) / 2
  have hV0c : V 0 < c := by dsimp [c]; linarith
  have hcVd : c < V (complexToE2 (d : ℂ)) := by dsimp [c]; linarith
  let α : ℝ := (V (complexToE2 (d : ℂ)) - c) / (2 * d)
  have hα : 0 < α := div_pos (sub_pos.mpr hcVd) (by positivity)
  have hQ_gt : α * d + c < V (complexToE2 (d : ℂ)) := by
    have : α * d = (V (complexToE2 (d : ℂ)) - c) / 2 := by dsimp [α]; field_simp [hd.ne']
    linarith
  obtain ⟨R₁, hR₁, hsub_bound⟩ := hV_sub (α / 2) (half_pos hα)
  let R₀ : ℝ := max R₁ (2 * |c| / α + 1)
  have hR₀ : 0 < R₀ := lt_of_lt_of_le hR₁ (le_max_left _ _)
  let B : ℂ := ((-R₀ : ℝ) : ℂ)
  let Q : ℂ := (d : ℂ)
  have hB_gt : -α * R₀ + c < V (complexToE2 B) := by
    have hnormB : ‖complexToE2 B‖ = R₀ := by
      rw [complexToE2.norm_map, show B = ((-R₀ : ℝ) : ℂ) from rfl, Complex.norm_real,
        Real.norm_eq_abs, abs_neg, abs_of_pos hR₀]
    have hbd := hsub_bound (complexToE2 B) (hnormB ▸ le_max_left _ _)
    rw [hnormB] at hbd
    have h3 : |c| < α / 2 * R₀ := by
      have := (div_le_iff₀ hα).mp (show 2 * |c| / α ≤ R₀ - 1 by
        linarith [le_max_right R₁ (2 * |c| / α + 1)])
      linarith
    linarith [(abs_le.mp hbd).1, le_abs_self c]
  let fV : ℂ → ℝ := fun z ↦ V (complexToE2 z)
  have hfV_cont : Continuous fV := hV_cont.comp complexToE2.continuous
  let A_t : ℝ → AffineMap ℝ (EuclideanSpace ℝ (Fin 2)) ℝ := fun t ↦
    { toFun := fun v ↦ α * v 0 + t * v 1 + c
      linear :=
        { toFun := fun v ↦ α * v 0 + t * v 1
          map_add' := fun u v ↦ by simp; ring
          map_smul' := fun r v ↦ by simp; ring }
      map_vadd' := fun v w ↦ by simp; ring }
  have hA_t_eval (t : ℝ) (z : ℂ) : A_t t (complexToE2 z) = α * z.re + t * z.im + c := by
    simp [A_t, complexToE2_apply_zero, complexToE2_apply_one]
  have hA_t_lin (t : ℝ) : (A_t t).linear ≠ 0 := fun h0 ↦ by
    have h1 : (A_t t).linear (EuclideanSpace.single 0 1) = 0 := LinearMap.congr_fun h0 _
    have h2 : (A_t t).linear (EuclideanSpace.single 0 1) = α := by
      change α * (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) 0 +
        t * (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) 1 = α; simp
    exact hα.ne' (h2.symm.trans h1)
  let G : ℝ → Set ℂ := fun t ↦ {z : ℂ | α * z.re + t * z.im + c < fV z}
  have hB_mem (t : ℝ) : B ∈ G t := by
    change α * B.re + t * B.im + c < V (complexToE2 B); simpa [B] using hB_gt
  have hQ_mem (t : ℝ) : Q ∈ G t := by
    change α * Q.re + t * Q.im + c < V (complexToE2 Q); simpa [Q] using hQ_gt
  have h0_sub (t : ℝ) : V 0 < A_t t 0 := by
    change V 0 < α * (0 : EuclideanSpace ℝ (Fin 2)) 0 + t * (0 : EuclideanSpace ℝ (Fin 2)) 1 + c
    simpa using hV0c
  by_contra hcontra
  have hsame (t : ℝ) : Q ∈ connectedComponentIn (G t) B := by
    by_contra hnot
    apply hcontra
    refine ⟨A_t t, hA_t_lin t, complexToE2 B,
      by change A_t t (complexToE2 B) < V (complexToE2 B); rw [hA_t_eval]; exact hB_mem t,
      complexToE2 Q,
      by change A_t t (complexToE2 Q) < V (complexToE2 Q); rw [hA_t_eval]; exact hQ_mem t,
      fun hmem ↦ ?_⟩
    have hcc := complexToE2.symm.toHomeomorph.image_connectedComponentIn
      (s := {v | A_t t v < V v}) (x := complexToE2 B)
      (by change A_t t (complexToE2 B) < V (complexToE2 B); rw [hA_t_eval]; exact hB_mem t)
    have himg : complexToE2.symm.toHomeomorph '' {v | A_t t v < V v} = G t := by
      ext z
      simp only [mem_image, mem_ofPred_eq, LinearIsometryEquiv.coe_toHomeomorph]
      refine ⟨?_, fun hz ↦ ⟨complexToE2 z, by rw [hA_t_eval]; exact hz, by simp⟩⟩
      rintro ⟨v, hv, rfl⟩
      have h1 : A_t t (complexToE2 (complexToE2.symm v)) <
          V (complexToE2 (complexToE2.symm v)) := by simpa using hv
      rwa [hA_t_eval] at h1
    rw [himg, LinearIsometryEquiv.coe_toHomeomorph, LinearIsometryEquiv.symm_apply_apply] at hcc
    exact hnot (hcc ▸ ⟨complexToE2 Q, hmem, by simp⟩)
  choose γ hγ_pw hγ0 hγ1 hγG using fun t ↦
    isPiecewiseC1JoinedIn_of_mem_connectedComponentIn (isOpen_lt (by fun_prop) hfV_cont) (hsame t)
  have hwind_indep (t : ℝ) {γ₁ γ₂ : ℝ → ℂ} (h₁ : IsPiecewiseC1On γ₁ 0 1)
      (h₂ : IsPiecewiseC1On γ₂ 0 1) (h₁0 : γ₁ 0 = B) (h₁1 : γ₁ 1 = Q) (h₂0 : γ₂ 0 = B)
      (h₂1 : γ₂ 1 = Q) (h₁G : ∀ s ∈ Icc (0 : ℝ) 1, γ₁ s ∈ G t)
      (h₂G : ∀ s ∈ Icc (0 : ℝ) 1, γ₂ s ∈ G t) :
      windingNumber γ₁ 0 1 0 = windingNumber γ₂ 0 1 0 :=
    windingNumber_eq_of_unbounded_sublevel (h0_sub t) ((hV_P (A_t t)).2 0 (h0_sub t))
      h₁ h₂ h₁0 h₁1 h₂0 h₂1 (fun s hs ↦ by rw [hA_t_eval]; exact h₁G s hs)
      (fun s hs ↦ by rw [hA_t_eval]; exact h₂G s hs)
  let k : ℝ → ℂ := fun t ↦ windingNumber (γ t) 0 1 0
  have hk_lc : IsLocallyConstant k := (IsLocallyConstant.iff_eventually_eq k).mpr fun t ↦
    (eventually_mem_superlevel_along_path hfV_cont
      (by simpa [uIcc_of_le zero_le_one] using (hγ_pw t).continuousOn) (hγG t)).mono fun u hu ↦
      hwind_indep u (hγ_pw u) (hγ_pw t) (hγ0 u) (hγ1 u) (hγ0 t) (hγ1 t) (hγG u) hu
  have hk_const : ∀ t₁ t₂ : ℝ, k t₁ = k t₂ := fun t₁ t₂ ↦
    hk_lc.apply_eq_of_isPreconnected isPreconnected_univ (mem_univ t₁) (mem_univ t₂)
  have hbase_open : IsOpen {z : ℂ | α * z.re + c < fV z} := isOpen_lt (by fun_prop) hfV_cont
  obtain ⟨rB, hrB, hballB⟩ := Metric.isOpen_iff.mp hbase_open B (by
    change α * B.re + c < V (complexToE2 B); simpa [B] using hB_gt)
  obtain ⟨rQ, hrQ, hballQ⟩ := Metric.isOpen_iff.mp hbase_open Q (by
    change α * Q.re + c < V (complexToE2 Q); simpa [Q] using hQ_gt)
  let ε : ℝ := min rB rQ / 2
  have hε : 0 < ε := by positivity
  have hε_rB : ε < rB := by dsimp [ε]; linarith [min_le_left rB rQ]
  have hε_rQ : ε < rQ := by dsimp [ε]; linarith [min_le_right rB rQ]
  obtain ⟨γm, γp, hγm_pw, hγp_pw, hγm0, hγm1, hγp0, hγp1, hγm_prop, hγp_prop, hne⟩ :=
    windingNumber_rect_paths_ne hR₀ hd hε
  obtain ⟨zK, _, hK_min⟩ := (isCompact_Icc.reProdIm isCompact_Icc).exists_isMinOn
    (⟨0, by simp [Complex.mem_reProdIm, hd.le, hR₀.le, hε.le]⟩ :
      (Icc (-R₀) d ×ℂ Icc (-ε) ε).Nonempty)
    (hfV_cont.sub (by fun_prop : Continuous fun z : ℂ ↦ α * z.re + c)).continuousOn
  let L : ℝ := fV zK - (α * zK.re + c)
  let T : ℝ := (|L| + 1) / ε
  have hT : 0 < T := by positivity
  have hTε : T * ε = |L| + 1 := div_mul_cancel₀ _ hε.ne'
  have hγm_in : ∀ s ∈ Icc (0 : ℝ) 1, γm s ∈ G T := fun s hs ↦ by
    obtain ⟨hre, him, hB_re | hQ_re | hbot⟩ := hγm_prop s hs
    · exact mem_superlevel_of_vertical_ball hballB hB_re
        (by rw [abs_of_nonpos him.2]; linarith [him.1]) (mul_nonpos_of_nonneg_of_nonpos hT.le him.2)
    · exact mem_superlevel_of_vertical_ball hballQ hQ_re
        (by rw [abs_of_nonpos him.2]; linarith [him.1]) (mul_nonpos_of_nonneg_of_nonpos hT.le him.2)
    · have hLle : L ≤ fV (γm s) - (α * (γm s).re + c) := hK_min ⟨hre, ⟨him.1, him.2.trans hε.le⟩⟩
      change α * (γm s).re + T * (γm s).im + c < fV (γm s)
      rw [hbot, mul_neg, hTε]; linarith [neg_abs_le L]
  have hγp_in : ∀ s ∈ Icc (0 : ℝ) 1, γp s ∈ G (-T) := fun s hs ↦ by
    obtain ⟨hre, him, hB_re | hQ_re | htop⟩ := hγp_prop s hs
    · exact mem_superlevel_of_vertical_ball hballB hB_re
        (by rw [abs_of_nonneg him.1]; linarith [him.2])
        (mul_nonpos_of_nonpos_of_nonneg (by linarith) him.1)
    · exact mem_superlevel_of_vertical_ball hballQ hQ_re
        (by rw [abs_of_nonneg him.1]; linarith [him.2])
        (mul_nonpos_of_nonpos_of_nonneg (by linarith) him.1)
    · have hLle : L ≤ fV (γp s) - (α * (γp s).re + c) :=
        hK_min ⟨hre, ⟨(by linarith : -ε ≤ 0).trans him.1, him.2⟩⟩
      change α * (γp s).re + (-T) * (γp s).im + c < fV (γp s)
      rw [htop, neg_mul, hTε]; linarith [neg_abs_le L]
  have hkm := hwind_indep T (hγ_pw T) hγm_pw (hγ0 T) (hγ1 T) hγm0 hγm1 (hγG T) hγm_in
  have hkp := hwind_indep (-T) (hγ_pw (-T)) hγp_pw (hγ0 (-T)) (hγ1 (-T)) hγp0 hγp1 (hγG (-T)) hγp_in
  exact hne (hkm.symm.trans ((hk_const T (-T)).trans hkp))

/-- **Disconnected superlevel set via winding numbers**:
if `U : ℝ² → ℝ` is continuous, non-constant, has sublinear growth, and satisfies Property (P),
then there exists a non-constant affine function `A` (`A.linear ≠ 0`) and two points in
`{z | A z < U z}` belonging to different connected components of `{z | A z < U z}`. -/
theorem HasNoBoundedAffineCap.exists_affine_two_components_superlevel
    {U : EuclideanSpace ℝ (Fin 2) → ℝ} (hU_cont : Continuous U)
    (hU_sub : HasSublinearGrowth U) (hU : HasNoBoundedAffineCap U)
    (hU_nconst : ∃ p q, U p ≠ U q) :
    ∃ A : AffineMap ℝ (EuclideanSpace ℝ (Fin 2)) ℝ,
      A.linear ≠ 0 ∧
      ∃ x ∈ {z | A z < U z}, ∃ y ∈ {z | A z < U z},
        y ∉ connectedComponentIn {z | A z < U z} x := by
  obtain ⟨p₀, q₀, hpq₀⟩ := hU_nconst
  have ⟨p, q, hUpq⟩ : ∃ p q, U p < U q :=
    (lt_or_gt_of_ne hpq₀).elim (fun h ↦ ⟨p₀, q₀, h⟩) (fun h ↦ ⟨q₀, p₀, h⟩)
  have hpq : p ≠ q := fun h ↦ (h ▸ hUpq).false
  obtain ⟨Φ, hΦ0, hΦd⟩ := exists_affineIsometryEquiv_axis hpq
  have hd : 0 < ‖q - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hpq.symm)
  have hV0d : (U ∘ Φ) 0 < (U ∘ Φ) (complexToE2 (‖q - p‖ : ℂ)) := by
    change U (Φ 0) < U (Φ (complexToE2 (‖q - p‖ : ℂ))); rwa [hΦ0, hΦd]
  obtain ⟨A, hAlin, x, hx, y, hy, hxy⟩ := exists_affine_two_components_normalized
    (hU_cont.comp Φ.continuous) (hU_sub.comp_affineIsometryEquiv Φ)
    (hU.comp_affineIsometryEquiv Φ) hd hV0d
  let A' : AffineMap ℝ (EuclideanSpace ℝ (Fin 2)) ℝ :=
    A.comp Φ.symm.toAffineEquiv.toAffineMap
  have hA'lin : A'.linear ≠ 0 := fun h0 ↦ hAlin <| by
    ext v
    have h1 := LinearMap.congr_fun h0 (Φ.linearIsometryEquiv v)
    have h2 : A'.linear (Φ.linearIsometryEquiv v) = A.linear v := by
      change A.linear (Φ.linearIsometryEquiv.symm (Φ.linearIsometryEquiv v)) = A.linear v
      rw [LinearIsometryEquiv.symm_apply_apply]
    exact h2.symm.trans h1
  refine ⟨A', hA'lin, Φ x, by simpa [A'] using hx, Φ y, by simpa [A'] using hy, fun hmem ↦ ?_⟩
  have himg : Φ.toHomeomorph '' {z | A z < (U ∘ Φ) z} = {z | A' z < U z} := by
    ext w
    simp only [mem_image, mem_ofPred_eq, AffineIsometryEquiv.coe_toHomeomorph]
    exact ⟨by rintro ⟨z, hz, rfl⟩; simpa [A'] using hz,
      fun hw ↦ ⟨Φ.symm w, by simpa [A'] using hw, Φ.apply_symm_apply w⟩⟩
  have hcc := Φ.toHomeomorph.image_connectedComponentIn (s := {z | A z < (U ∘ Φ) z}) hx
  rw [himg] at hcc
  have hmem' : Φ.toHomeomorph y ∈ connectedComponentIn {z | A' z < U z} (Φ.toHomeomorph x) := hmem
  rw [← hcc] at hmem'
  obtain ⟨z, hz, hzeq⟩ := hmem'
  exact hxy (Φ.injective hzeq ▸ hz)

/-- **Disconnected superlevel set**:
if `U : ℝ² → ℝ` is continuous, non-constant, has sublinear growth, and satisfies Property (P),
then there exists a non-constant affine function `A` (`A.linear ≠ 0`) such that the strict
superlevel set `{z | A z < U z}` is not preconnected. -/
theorem HasNoBoundedAffineCap.exists_affine_disconnected_superlevel
    {U : EuclideanSpace ℝ (Fin 2) → ℝ} (hU_cont : Continuous U)
    (hU_sub : HasSublinearGrowth U) (hU : HasNoBoundedAffineCap U)
    (hU_nconst : ∃ p q, U p ≠ U q) :
    ∃ A : AffineMap ℝ (EuclideanSpace ℝ (Fin 2)) ℝ,
      A.linear ≠ 0 ∧ ¬ IsPreconnected {z | A z < U z} := by
  obtain ⟨A, hAlin, x, hx, y, hy, hxy⟩ :=
    hU.exists_affine_two_components_superlevel hU_cont hU_sub hU_nconst
  exact ⟨A, hAlin, fun hconn ↦ hxy (hconn.subset_connectedComponentIn hx subset_rfl hy)⟩

end WindingSplit

end PaperLib.EuclideanGeometry

end
