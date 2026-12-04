/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Geometry.Euclidean.SignedDistance.TubularBoundary

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Domain Signed-Distance Function, Tubular Eikonal Property, and `C^k` Regularity

Foundational theory (Lean with standard axioms) for the signed-distance function
`domainSignedDist Ω` of a Euclidean domain `Ω ⊆ EuclideanSpace ℝ (Fin d)` (positive inside `Ω`,
zero on `frontier Ω`, negative outside `closure Ω`):

* Global `1`-Lipschitz continuity (`lipschitzWith_domainSignedDist`) and sign trichotomy.
* Explicit ball formula `domainSignedDist (Metric.ball x₀ R) x = R - ‖x - x₀‖`.
* Exact gradient, eikonal property `IsEikonalOn`, and `closestPointMap = Metric.nearestPointProj`
  on the tubular neighborhood `openTube (domainSignedDist Ω) R₀` whenever
  `ENNReal.ofReal R₀ ≤ Metric.federerReachEdist (frontier Ω)` (`1 ≤ k`).
* Tubular `C^k` regularity `ContDiffOn ℝ k (domainSignedDist Ω) (openTube (domainSignedDist Ω) R₀)`
  via the `C^{k-1}` inverse function theorem (`2 ≤ k`).

## Main declarations

* `EuclideanGeometry.domainSignedDist`: signed distance to `frontier Ω` (positive inside `Ω`).
* `EuclideanGeometry.lipschitzWith_domainSignedDist`,
  `EuclideanGeometry.continuous_domainSignedDist`: global `1`-Lipschitz and continuity properties.
* `EuclideanGeometry.domainSignedDist_pos_iff`, `EuclideanGeometry.domainSignedDist_eq_zero_iff`,
  `EuclideanGeometry.domainSignedDist_neg_iff`: topological sign trichotomy on open domains.
* `EuclideanGeometry.domainSignedDist_ball`: exact radial formula on Euclidean balls.
* `EuclideanGeometry.hasGradientAt_domainSignedDist_of_defining`,
  `EuclideanGeometry.isEikonalOn_domainSignedDist`,
  `EuclideanGeometry.closestPointMap_domainSignedDist_eq_nearestPointProj`,
  `EuclideanGeometry.gradient_domainSignedDist_frontier_collinear`: tubular eikonal calculus.
* `EuclideanGeometry.contDiffOn_domainSignedDist`,
  `EuclideanGeometry.exists_tubular_contDiffOn_eikonal_domainSignedDist`: `C^k` regularity on a
  tubular neighborhood of `frontier Ω` for any `C^k` bounded domain (`2 ≤ k`, `0 < d`).
-/

@[expose] public section

noncomputable section

open Filter Metric Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace Topology

namespace EuclideanGeometry

/-! ### Signed-Distance Function, `1`-Lipschitz Property, and Trichotomy -/

section BasicSignedDist

variable {d : ℕ}

/-- The signed distance `d_∂` to `frontier Ω`, positive on `Ω`, zero on `frontier Ω`, and
negative on `(closure Ω)ᶜ`. -/
def domainSignedDist (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  @ite ℝ (x ∈ Ω) (Classical.propDecidable _)
    (Metric.infDist x (frontier Ω)) (-Metric.infDist x (frontier Ω))

/-- Definitional unfolding of `EuclideanGeometry.domainSignedDist`. -/
theorem domainSignedDist_def (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) :
    domainSignedDist Ω x =
      @ite ℝ (x ∈ Ω) (Classical.propDecidable _)
        (Metric.infDist x (frontier Ω)) (-Metric.infDist x (frontier Ω)) := rfl

/-- On `Ω`, `domainSignedDist Ω x` equals `Metric.infDist x (frontier Ω)`. -/
@[simp]
theorem domainSignedDist_of_mem {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Ω) :
    domainSignedDist Ω x = Metric.infDist x (frontier Ω) := by
  rw [domainSignedDist_def]
  split_ifs
  rfl

/-- Outside `Ω`, `domainSignedDist Ω x` equals `-Metric.infDist x (frontier Ω)`. -/
@[simp]
theorem domainSignedDist_of_notMem {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∉ Ω) :
    domainSignedDist Ω x = -Metric.infDist x (frontier Ω) := by
  rw [domainSignedDist_def]
  split_ifs
  rfl

/-- The absolute value of `domainSignedDist Ω x` is always `Metric.infDist x (frontier Ω)`. -/
@[simp]
theorem abs_domainSignedDist_eq_infDist (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) :
    |domainSignedDist Ω x| = Metric.infDist x (frontier Ω) := by
  by_cases hx : x ∈ Ω
  · rw [domainSignedDist_of_mem hx, abs_of_nonneg Metric.infDist_nonneg]
  · rw [domainSignedDist_of_notMem hx, abs_neg, abs_of_nonneg Metric.infDist_nonneg]

/-- Membership in `openTube (domainSignedDist Ω) R` means
`Metric.infDist x (frontier Ω) < R`. -/
theorem mem_openTube_domainSignedDist_iff {Ω : Set (EuclideanSpace ℝ (Fin d))} {R : ℝ}
    {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ openTube (domainSignedDist Ω) R ↔ Metric.infDist x (frontier Ω) < R := by
  rw [mem_openTube_iff, abs_domainSignedDist_eq_infDist]

private lemma exists_frontier_on_segment_of_mem_notMem {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {x y : EuclideanSpace ℝ (Fin d)} (hxΩ : x ∈ Ω) (hyΩ : y ∉ Ω)
    (hxfr : x ∉ frontier Ω) (hyfr : y ∉ frontier Ω) :
    ∃ t ∈ Icc (0 : ℝ) 1, (1 - t) • x + t • y ∈ frontier Ω := by
  by_contra hall
  push Not at hall
  let γ : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ (1 - t) • x + t • y
  have hγ : Continuous γ :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  let U : Set ℝ := γ ⁻¹' interior Ω
  let V : Set ℝ := γ ⁻¹' (closure Ω)ᶜ
  have hU : IsOpen U := isOpen_interior.preimage hγ
  have hV : IsOpen V := isClosed_closure.isOpen_compl.preimage hγ
  have h0 : (0 : ℝ) ∈ U := by
    change γ 0 ∈ interior Ω
    simp only [γ, sub_zero, one_smul, zero_smul, add_zero]
    by_contra hnot
    exact hxfr ⟨subset_closure hxΩ, hnot⟩
  have h1 : (1 : ℝ) ∈ V := by
    change γ 1 ∈ (closure Ω)ᶜ
    simp only [γ, sub_self, zero_smul, one_smul, zero_add]
    intro hcl
    exact hyfr ⟨hcl, fun hyint ↦ hyΩ (interior_subset hyint)⟩
  have hcov : Icc (0 : ℝ) 1 ⊆ U ∪ V := fun t ht ↦ by
    have hnotfr : γ t ∉ frontier Ω := hall t ht
    by_cases hcl : γ t ∈ closure Ω
    · left; change γ t ∈ interior Ω
      by_contra hni; exact hnotfr ⟨hcl, hni⟩
    · right; exact hcl
  obtain ⟨t, ht_mem, htU, htV⟩ := isPreconnected_Icc U V hU hV hcov
    ⟨0, left_mem_Icc.mpr zero_le_one, h0⟩ ⟨1, right_mem_Icc.mpr zero_le_one, h1⟩
  exact htV (closure_mono interior_subset (subset_closure htU))

/-- `domainSignedDist Ω` is globally `1`-Lipschitz on `EuclideanSpace ℝ (Fin d)`. -/
theorem lipschitzWith_domainSignedDist (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    LipschitzWith 1 (domainSignedDist Ω) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq]
  have hsame : ∀ a b : EuclideanSpace ℝ (Fin d),
      |Metric.infDist a (frontier Ω) - Metric.infDist b (frontier Ω)| ≤ dist a b := fun a b ↦ by
    have h1 : Metric.infDist a (frontier Ω) ≤ Metric.infDist b (frontier Ω) + dist a b :=
      Metric.infDist_le_infDist_add_dist
    have h2 : Metric.infDist b (frontier Ω) ≤ Metric.infDist a (frontier Ω) + dist b a :=
      Metric.infDist_le_infDist_add_dist
    rw [dist_comm b a] at h2
    exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  have hcross : ∀ a b : EuclideanSpace ℝ (Fin d), a ∈ Ω → b ∉ Ω →
      Metric.infDist a (frontier Ω) + Metric.infDist b (frontier Ω) ≤ dist a b := by
    intro a b ha hb
    by_cases hfr : (frontier Ω).Nonempty
    · by_cases hafr : a ∈ frontier Ω
      · rw [Metric.infDist_zero_of_mem hafr, zero_add]
        rw [dist_comm]
        exact Metric.infDist_le_dist_of_mem hafr
      · by_cases hbfr : b ∈ frontier Ω
        · rw [Metric.infDist_zero_of_mem hbfr, add_zero]
          exact Metric.infDist_le_dist_of_mem hbfr
        · obtain ⟨t, ht, hmem⟩ := exists_frontier_on_segment_of_mem_notMem ha hb hafr hbfr
          set z : EuclideanSpace ℝ (Fin d) := (1 - t) • a + t • b
          have haz : dist a z = t * dist a b := by
            have hsub : a - z = t • (a - b) := by
              simp only [z, sub_smul, one_smul]; module
            rw [dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg ht.1, dist_eq_norm]
          have hzb : dist z b = (1 - t) * dist a b := by
            have hsub : z - b = (1 - t) • (a - b) := by
              simp only [z, sub_smul, one_smul]; module
            rw [dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht.2),
              dist_eq_norm]
          calc Metric.infDist a (frontier Ω) + Metric.infDist b (frontier Ω)
              ≤ dist a z + dist b z :=
                add_le_add (Metric.infDist_le_dist_of_mem hmem)
                  (Metric.infDist_le_dist_of_mem hmem)
            _ = dist a z + dist z b := by rw [dist_comm b z]
            _ = dist a b := by rw [haz, hzb]; ring
    · rw [Set.not_nonempty_iff_eq_empty] at hfr
      simp [hfr, dist_nonneg]
  by_cases hx : x ∈ Ω <;> by_cases hy : y ∈ Ω
  · rw [domainSignedDist_of_mem hx, domainSignedDist_of_mem hy]
    exact hsame x y
  · rw [domainSignedDist_of_mem hx, domainSignedDist_of_notMem hy, sub_neg_eq_add,
      abs_of_nonneg (add_nonneg Metric.infDist_nonneg Metric.infDist_nonneg)]
    exact hcross x y hx hy
  · rw [domainSignedDist_of_notMem hx, domainSignedDist_of_mem hy, neg_sub_left, abs_neg,
      abs_of_nonneg (add_nonneg Metric.infDist_nonneg Metric.infDist_nonneg)]
    rw [dist_comm]
    simpa only [add_comm] using hcross y x hy hx
  · rw [domainSignedDist_of_notMem hx, domainSignedDist_of_notMem hy, neg_sub_neg, abs_sub_comm]
    exact hsame x y

/-- `domainSignedDist Ω` is globally continuous. -/
theorem continuous_domainSignedDist (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    Continuous (domainSignedDist Ω) :=
  (lipschitzWith_domainSignedDist Ω).continuous

private lemma infDist_frontier_pos_of_notMem {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hfr : (frontier Ω).Nonempty) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∉ frontier Ω) :
    0 < Metric.infDist x (frontier Ω) := by
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp isClosed_frontier.isOpen_compl x hx
  refine hr.trans_le ((Metric.le_infDist hfr).mpr fun y hy ↦ ?_)
  by_contra hlt
  push Not at hlt
  exact hsub (Metric.mem_ball'.mpr hlt) hy

/-- On an open set `Ω` with nonempty frontier, `0 < domainSignedDist Ω x ↔ x ∈ Ω`. -/
theorem domainSignedDist_pos_iff {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω)
    (hfr : (frontier Ω).Nonempty) (x : EuclideanSpace ℝ (Fin d)) :
    0 < domainSignedDist Ω x ↔ x ∈ Ω := by
  by_cases hx : x ∈ Ω
  · have hx_not_fr : x ∉ frontier Ω := fun hf ↦ by
      rw [frontier, hΩ.interior_eq] at hf; exact hf.2 hx
    rw [domainSignedDist_of_mem hx]
    exact ⟨fun _ ↦ hx, fun _ ↦ infDist_frontier_pos_of_notMem hfr hx_not_fr⟩
  · rw [domainSignedDist_of_notMem hx]
    exact ⟨fun h ↦ absurd h (not_lt.mpr (neg_nonpos.mpr Metric.infDist_nonneg)),
      fun h ↦ absurd h hx⟩

/-- On an open set `Ω` with nonempty frontier, `domainSignedDist Ω x = 0 ↔ x ∈ frontier Ω`. -/
theorem domainSignedDist_eq_zero_iff {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω)
    (hfr : (frontier Ω).Nonempty) (x : EuclideanSpace ℝ (Fin d)) :
    domainSignedDist Ω x = 0 ↔ x ∈ frontier Ω := by
  constructor
  · intro h0
    by_contra hxfr
    have hpos : 0 < Metric.infDist x (frontier Ω) := infDist_frontier_pos_of_notMem hfr hxfr
    have habs : |domainSignedDist Ω x| = Metric.infDist x (frontier Ω) :=
      abs_domainSignedDist_eq_infDist Ω x
    rw [h0, abs_zero] at habs
    linarith
  · intro hxfr
    have hx_not_Ω : x ∉ Ω := by rw [frontier, hΩ.interior_eq] at hxfr; exact hxfr.2
    rw [domainSignedDist_of_notMem hx_not_Ω, Metric.infDist_zero_of_mem hxfr, neg_zero]

/-- On an open set `Ω` with nonempty frontier, `domainSignedDist Ω x < 0 ↔ x ∈ (closure Ω)ᶜ`. -/
theorem domainSignedDist_neg_iff {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω)
    (hfr : (frontier Ω).Nonempty) (x : EuclideanSpace ℝ (Fin d)) :
    domainSignedDist Ω x < 0 ↔ x ∈ (closure Ω)ᶜ := by
  constructor
  · intro hneg hcl
    by_cases hxΩ : x ∈ Ω
    · linarith [(domainSignedDist_pos_iff hΩ hfr x).mpr hxΩ]
    · have hxfr : x ∈ frontier Ω := ⟨hcl, by rwa [hΩ.interior_eq]⟩
      linarith [(domainSignedDist_eq_zero_iff hΩ hfr x).mpr hxfr]
  · intro hnotcl
    have hx_not_Ω : x ∉ Ω := fun h ↦ hnotcl (subset_closure h)
    have hx_not_fr : x ∉ frontier Ω := fun h ↦ hnotcl h.1
    rw [domainSignedDist_of_notMem hx_not_Ω]
    exact neg_lt_zero.mpr (infDist_frontier_pos_of_notMem hfr hx_not_fr)

/-- Explicit signed-distance formula for an open Euclidean ball (`0 < d`, `0 < R`):
`domainSignedDist (Metric.ball x₀ R) x = R - ‖x - x₀‖`. -/
theorem domainSignedDist_ball (hd : 0 < d) (x₀ : EuclideanSpace ℝ (Fin d)) {R : ℝ}
    (hR : 0 < R) (x : EuclideanSpace ℝ (Fin d)) :
    domainSignedDist (Metric.ball x₀ R) x = R - ‖x - x₀‖ := by
  have hfr_eq : frontier (Metric.ball x₀ R) = Metric.sphere x₀ R := frontier_ball x₀ hR.ne'
  let e : EuclideanSpace ℝ (Fin d) := stdBasisVec ⟨0, hd⟩
  have he_norm : ‖e‖ = 1 := norm_stdBasisVec ⟨0, hd⟩
  have hinf : Metric.infDist x (Metric.sphere x₀ R) = |‖x - x₀‖ - R| := by
    apply le_antisymm
    · let u : EuclideanSpace ℝ (Fin d) :=
        if x = x₀ then e else ‖x - x₀‖⁻¹ • (x - x₀)
      have hu_norm : ‖u‖ = 1 := by
        by_cases hx : x = x₀
        · simp [u, hx, he_norm]
        · simp [u, hx, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx))]
      let y : EuclideanSpace ℝ (Fin d) := x₀ + R • u
      have hy_sph : y ∈ Metric.sphere x₀ R := by
        simp [y, norm_smul, hu_norm, abs_of_pos hR]
      have hdist_xy : dist x y = |‖x - x₀‖ - R| := by
        by_cases hx : x = x₀
        · subst hx
          simp [y, dist_eq_norm, norm_smul, hu_norm, abs_of_pos hR]
        · have hsub : x - y = (‖x - x₀‖ - R) • u := by
            have hne : ‖x - x₀‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx)
            simp only [y, u, hx, ↓reduceIte]
            calc x - (x₀ + R • (‖x - x₀‖⁻¹ • (x - x₀)))
                = (x - x₀) - (R * ‖x - x₀‖⁻¹) • (x - x₀) := by rw [smul_smul]; abel
              _ = (1 - R * ‖x - x₀‖⁻¹) • (x - x₀) := by rw [sub_smul, one_smul]
              _ = ((‖x - x₀‖ - R) * ‖x - x₀‖⁻¹) • (x - x₀) := by
                  congr 1; field_simp [hne]
              _ = (‖x - x₀‖ - R) • (‖x - x₀‖⁻¹ • (x - x₀)) := by rw [smul_smul]
          rw [dist_eq_norm, hsub, norm_smul, hu_norm, mul_one, Real.norm_eq_abs]
      exact hdist_xy ▸ Metric.infDist_le_dist_of_mem hy_sph
    · refine (Metric.le_infDist ?_).mpr fun y hy ↦ ?_
      · exact ⟨x₀ + R • e, by simp [norm_smul, he_norm, abs_of_pos hR]⟩
      · have hy_norm : ‖y - x₀‖ = R := by simpa [Metric.mem_sphere, dist_eq_norm] using hy
        rw [dist_eq_norm, ← hy_norm, abs_sub_comm, norm_sub_rev x y]
        simpa [sub_sub_sub_cancel_right] using abs_norm_sub_norm_le (y - x₀) (x - x₀)
  by_cases hx : x ∈ Metric.ball x₀ R
  · have hlt : ‖x - x₀‖ < R := by simpa [Metric.mem_ball, dist_eq_norm] using hx
    rw [domainSignedDist_of_mem hx, hfr_eq, hinf, abs_of_neg (sub_neg.mpr hlt), neg_sub]
  · have hge : R ≤ ‖x - x₀‖ := by simpa [Metric.mem_ball, dist_eq_norm, not_lt] using hx
    rw [domainSignedDist_of_notMem hx, hfr_eq, hinf, abs_of_nonneg (sub_nonneg.mpr hge), neg_sub]

end BasicSignedDist

/-! ### Tubular Gradient, Eikonal Equation, and Projection Identity -/

section TubularEikonal

variable {d : ℕ}

private lemma unit_gradient_defining_eq {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hgrad : gradient ρ x ≠ 0) :
    ‖‖gradient ρ x‖⁻¹ • gradient ρ x‖ = 1 := by
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hgrad)]

private lemma sub_nearestPointProj_frontier_eq_of_defining {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hd : 0 < d) {k : ℕ} (hΩ : IsCkBoundedDomain k Ω) (hΩne : Ω.Nonempty)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ_cd : ContDiff ℝ 1 ρ)
    (hρ_Ω : ∀ z, z ∈ Ω ↔ 0 < ρ z) (hρ_fr : ∀ z, z ∈ frontier Ω ↔ ρ z = 0)
    (hρ_out : ∀ z, z ∈ (closure Ω)ᶜ ↔ ρ z < 0) (hρ_grad : ∀ z ∈ frontier Ω, gradient ρ z ≠ 0)
    {R₀ : ℝ} (hreach : ENNReal.ofReal R₀ ≤ Metric.federerReachEdist (frontier Ω))
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ openTube (domainSignedDist Ω) R₀) :
    let p := Metric.nearestPointProj (frontier Ω) x
    x - p = domainSignedDist Ω x • (‖gradient ρ p‖⁻¹ • gradient ρ p) := by
  intro p
  have hfr_ne : (frontier Ω).Nonempty := frontier_nonempty_of_isCkBoundedDomain hd hΩ hΩne
  have hx_unp : x ∈ Metric.unpSet (frontier Ω) :=
    Metric.infDist_lt_subset_unpSet_of_le_federerReachEdist hfr_ne isClosed_frontier hreach
      (mem_openTube_domainSignedDist_iff.mp hx)
  have hp_proj : p ∈ Metric.metricProjSet (frontier Ω) x :=
    Metric.nearestPointProj_mem_metricProjSet_of_mem_unpSet hx_unp
  have hp_fr : p ∈ frontier Ω := Metric.nearestPointProj_mem_of_mem_unpSet hx_unp
  have hgp_ne : gradient ρ p ≠ 0 := hρ_grad p hp_fr
  let νp : EuclideanSpace ℝ (Fin d) := ‖gradient ρ p‖⁻¹ • gradient ρ p
  have hνp_norm : ‖νp‖ = 1 := unit_gradient_defining_eq hgp_ne
  by_cases hxfr : x ∈ frontier Ω
  · have hp_eq : p = x := Metric.nearestPointProj_of_mem hxfr
    have hd0 : domainSignedDist Ω x = 0 :=
      (domainSignedDist_eq_zero_iff hΩ.isOpen hfr_ne x).mpr hxfr
    rw [hp_eq, hd0, sub_self, zero_smul]
  · have hinf_pos : 0 < Metric.infDist x (frontier Ω) := infDist_frontier_pos_of_notMem hfr_ne hxfr
    have hnorm_xp : ‖x - p‖ = Metric.infDist x (frontier Ω) := by
      rw [← dist_eq_norm]
      exact Metric.dist_nearestPointProj_of_mem_unpSet hx_unp
    have hxp_ne : x - p ≠ 0 := norm_ne_zero_iff.mp (hnorm_xp.symm ▸ hinf_pos).ne'
    have hnormal : x - p ∈ ((ℝ ∙ gradient ρ p : Submodule ℝ (EuclideanSpace ℝ (Fin d))) :
        Set (EuclideanSpace ℝ (Fin d))) := by
      rw [← federerNormalCone_frontier_eq hρ_cd hρ_fr hp_fr hgp_ne]
      exact Metric.sub_mem_federerNormalCone_of_mem_metricProjSet hp_proj
    rw [SetLike.mem_coe, Submodule.mem_span_singleton] at hnormal
    obtain ⟨c, hc⟩ := hnormal
    set s : ℝ := c * ‖gradient ρ p‖
    have hs_eq : x - p = s • νp := by
      rw [← hc]
      simp only [s, νp, smul_smul, mul_assoc,
        mul_inv_cancel₀ (norm_ne_zero_iff.mpr hgp_ne), mul_one]
    have habs_s : |s| = ‖x - p‖ := by
      have := (congrArg norm hs_eq).symm
      rwa [norm_smul, hνp_norm, mul_one, Real.norm_eq_abs] at this
    have hball_disj : Disjoint (Metric.ball x (Metric.infDist x (frontier Ω))) (frontier Ω) := by
      rw [Set.disjoint_left]
      intro z hzb hzfr
      rw [Metric.mem_ball, dist_comm] at hzb
      exact hzb.not_ge (Metric.infDist_le_dist_of_mem hzfr)
    have hball_conn : IsConnected (Metric.ball x (Metric.infDist x (frontier Ω))) :=
      (convex_ball x _).isConnected (Metric.nonempty_ball.mpr hinf_pos)
    have hseg_ball : ∀ θ ∈ Ioc (0 : ℝ) 1,
        p + θ • (x - p) ∈ Metric.ball x (Metric.infDist x (frontier Ω)) := fun θ hθ ↦ by
      rw [Metric.mem_ball, dist_eq_norm]
      have hsub : p + θ • (x - p) - x = (1 - θ) • (p - x) := by module
      rw [hsub, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hθ.2), norm_sub_rev, hnorm_xp]
      nlinarith [hθ.1]
    have hderiv_ray : HasDerivAt (fun θ : ℝ ↦ ρ (p + θ • (x - p)))
        (s * ‖gradient ρ p‖) 0 := by
      have hline : HasDerivAt (fun θ : ℝ ↦ p + θ • (x - p)) (x - p) 0 := by
        simpa [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const (x - p)).const_add p
      have hfd_p : HasFDerivAt ρ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))
          (gradient ρ p)) (p + (0 : ℝ) • (x - p)) := by
        simpa only [zero_smul, add_zero] using
          (hρ_cd.differentiable one_ne_zero p).hasGradientAt.hasFDerivAt
      have hfd := hfd_p.comp_hasDerivAt 0 hline
      exact hfd.congr_deriv (by
        rw [InnerProductSpace.toDual_apply_apply, hs_eq, real_inner_smul_right,
          show ⟪gradient ρ p, νp⟫ = ‖gradient ρ p‖ by
            change ⟪gradient ρ p, ‖gradient ρ p‖⁻¹ • gradient ρ p⟫ = ‖gradient ρ p‖
            rw [real_inner_smul_right, real_inner_self_eq_norm_sq, sq]
            field_simp [norm_ne_zero_iff.mpr hgp_ne]])
    have htend_ray : Tendsto (fun θ : ℝ ↦ θ⁻¹ * ρ (p + θ • (x - p))) (𝓝[>] (0 : ℝ))
        (𝓝 (s * ‖gradient ρ p‖)) := by
      have hs := (hasDerivAt_iff_tendsto_slope.mp hderiv_ray).mono_left
        (nhdsWithin_mono 0 (fun θ (hθ : θ ∈ Set.Ioi (0 : ℝ)) ↦ ne_of_gt hθ))
      refine hs.congr' (Eventually.of_forall fun θ ↦ ?_)
      simp [slope_def_field, (hρ_fr p).mp hp_fr, inv_mul_eq_div]
    by_cases hxΩ : x ∈ Ω
    · have hball_Ω : Metric.ball x (Metric.infDist x (frontier Ω)) ⊆ Ω := by
        by_contra hnot
        obtain ⟨z, hzB, hznot⟩ := Set.not_subset.mp hnot
        have hz_notfr : z ∉ frontier Ω := Set.disjoint_left.mp hball_disj hzB
        have hz_out : z ∈ (closure Ω)ᶜ := fun hcl ↦ hz_notfr ⟨hcl, by rwa [hΩ.isOpen.interior_eq]⟩
        have hcov : Metric.ball x (Metric.infDist x (frontier Ω)) ⊆ Ω ∪ (closure Ω)ᶜ :=
          fun w hw ↦ by
          by_cases hwΩ : w ∈ Ω
          · exact Or.inl hwΩ
          · exact Or.inr fun hcl ↦ (Set.disjoint_left.mp hball_disj hw)
              ⟨hcl, by rwa [hΩ.isOpen.interior_eq]⟩
        obtain ⟨w, _, hw1, hw2⟩ := hball_conn.isPreconnected Ω (closure Ω)ᶜ hΩ.isOpen
          isClosed_closure.isOpen_compl hcov ⟨x, Metric.mem_ball_self hinf_pos, hxΩ⟩
          ⟨z, hzB, hz_out⟩
        exact hw2 (subset_closure hw1)
      have hpos_ev : ∀ᶠ θ in 𝓝[>] (0 : ℝ), 0 ≤ θ⁻¹ * ρ (p + θ • (x - p)) := by
        filter_upwards [self_mem_nhdsWithin,
          Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with θ (hθ0 : 0 < θ) hθ1
        exact mul_nonneg (inv_nonneg.mpr hθ0.le)
          ((hρ_Ω _).mp (hball_Ω (hseg_ball θ ⟨hθ0, hθ1.2.le⟩))).le
      have hsnn : 0 ≤ s * ‖gradient ρ p‖ := ge_of_tendsto htend_ray hpos_ev
      have hs_pos : 0 < s := by
        have hne : s ≠ 0 := fun h0 ↦ hxp_ne (by rw [hs_eq, h0, zero_smul])
        have : 0 ≤ s := nonneg_of_mul_nonneg_left hsnn (norm_pos_iff.mpr hgp_ne)
        exact lt_of_le_of_ne this (Ne.symm hne)
      rw [domainSignedDist_of_mem hxΩ, ← hnorm_xp, ← habs_s, abs_of_pos hs_pos]
      exact hs_eq
    · have hx_out : x ∈ (closure Ω)ᶜ := fun hcl ↦ hxfr ⟨hcl, by rwa [hΩ.isOpen.interior_eq]⟩
      have hball_out : Metric.ball x (Metric.infDist x (frontier Ω)) ⊆ (closure Ω)ᶜ := by
        by_contra hnot
        obtain ⟨z, hzB, hzcl⟩ := Set.not_subset.mp hnot
        have hz_notfr : z ∉ frontier Ω := Set.disjoint_left.mp hball_disj hzB
        have hzΩ : z ∈ Ω := by
          by_contra hznot; exact hz_notfr ⟨by simpa using hzcl, by rwa [hΩ.isOpen.interior_eq]⟩
        have hcov : Metric.ball x (Metric.infDist x (frontier Ω)) ⊆ (closure Ω)ᶜ ∪ Ω :=
          fun w hw ↦ by
          by_cases hwΩ : w ∈ Ω
          · exact Or.inr hwΩ
          · exact Or.inl fun hcl ↦ (Set.disjoint_left.mp hball_disj hw)
              ⟨hcl, by rwa [hΩ.isOpen.interior_eq]⟩
        obtain ⟨w, _, hw1, hw2⟩ := hball_conn.isPreconnected (closure Ω)ᶜ Ω
          isClosed_closure.isOpen_compl hΩ.isOpen hcov ⟨x, Metric.mem_ball_self hinf_pos, hx_out⟩
          ⟨z, hzB, hzΩ⟩
        exact hw1 (subset_closure hw2)
      have hneg_ev : ∀ᶠ θ in 𝓝[>] (0 : ℝ), θ⁻¹ * ρ (p + θ • (x - p)) ≤ 0 := by
        filter_upwards [self_mem_nhdsWithin,
          Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with θ (hθ0 : 0 < θ) hθ1
        exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hθ0.le)
          ((hρ_out _).mp (hball_out (hseg_ball θ ⟨hθ0, hθ1.2.le⟩))).le
      have hsnp : s * ‖gradient ρ p‖ ≤ 0 := le_of_tendsto htend_ray hneg_ev
      have hs_neg : s < 0 := by
        have hne : s ≠ 0 := fun h0 ↦ hxp_ne (by rw [hs_eq, h0, zero_smul])
        have : s ≤ 0 := by nlinarith [norm_pos_iff.mpr hgp_ne]
        exact lt_of_le_of_ne this hne
      rw [domainSignedDist_of_notMem hxΩ, ← hnorm_xp, ← habs_s, abs_of_neg hs_neg, neg_neg]
      exact hs_eq

/-- For any global `C^1` defining function `ρ` of a `C^k` bounded domain (`0 < d`) and any
reach tube `openTube (domainSignedDist Ω) R₀`, `domainSignedDist Ω` has Fréchet gradient
`‖gradient ρ (π_∂ x)‖⁻¹ • gradient ρ (π_∂ x)` at every `x` in the tube (including `frontier Ω`). -/
theorem hasGradientAt_domainSignedDist_of_defining {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hd : 0 < d) {k : ℕ} (hΩ : IsCkBoundedDomain k Ω) (hΩne : Ω.Nonempty)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ_cd : ContDiff ℝ 1 ρ)
    (hρ_Ω : ∀ z, z ∈ Ω ↔ 0 < ρ z) (hρ_fr : ∀ z, z ∈ frontier Ω ↔ ρ z = 0)
    (hρ_out : ∀ z, z ∈ (closure Ω)ᶜ ↔ ρ z < 0) (hρ_grad : ∀ z ∈ frontier Ω, gradient ρ z ≠ 0)
    {R₀ : ℝ} (hR₀ : 0 < R₀) (hreach : ENNReal.ofReal R₀ ≤ Metric.federerReachEdist (frontier Ω))
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ openTube (domainSignedDist Ω) R₀) :
    let p := Metric.nearestPointProj (frontier Ω) x
    HasGradientAt (domainSignedDist Ω) (‖gradient ρ p‖⁻¹ • gradient ρ p) x := by
  intro p
  have hfr_ne : (frontier Ω).Nonempty := frontier_nonempty_of_isCkBoundedDomain hd hΩ hΩne
  have hx_unp : x ∈ Metric.unpSet (frontier Ω) :=
    Metric.infDist_lt_subset_unpSet_of_le_federerReachEdist hfr_ne isClosed_frontier hreach
      (mem_openTube_domainSignedDist_iff.mp hx)
  have hp_fr : p ∈ frontier Ω := Metric.nearestPointProj_mem_of_mem_unpSet hx_unp
  have hgp_ne : gradient ρ p ≠ 0 := hρ_grad p hp_fr
  let ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun z ↦ ‖gradient ρ z‖⁻¹ • gradient ρ z
  have hxp_eq : x - p = domainSignedDist Ω x • ν p :=
    sub_nearestPointProj_frontier_eq_of_defining hd hΩ hΩne hρ_cd hρ_Ω hρ_fr hρ_out hρ_grad
      hreach hx
  by_cases hxfr : x ∈ frontier Ω
  · have hp_eq : p = x := Metric.nearestPointProj_of_mem hxfr
    have hd0 : domainSignedDist Ω x = 0 :=
      (domainSignedDist_eq_zero_iff hΩ.isOpen hfr_ne x).mpr hxfr
    have hνx_norm : ‖ν x‖ = 1 := unit_gradient_defining_eq (hρ_grad x hxfr)
    have hνx_span : ν x ∈ (ℝ ∙ gradient ρ x : Submodule ℝ (EuclideanSpace ℝ (Fin d))) :=
      Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
    have hνx_normal_pos : ν x ∈ Metric.federerNormalCone (frontier Ω) x := by
      rw [federerNormalCone_frontier_eq hρ_cd hρ_fr hxfr (hρ_grad x hxfr)]; exact hνx_span
    have hνx_normal_neg : -ν x ∈ Metric.federerNormalCone (frontier Ω) x := by
      rw [federerNormalCone_frontier_eq hρ_cd hρ_fr hxfr (hρ_grad x hxfr)]
      exact (ℝ ∙ gradient ρ x).neg_mem hνx_span
    have hinner_reach :=
      (Metric.ofReal_le_federerReachEdist_iff_inner_le hR₀).mp hreach x hxfr
    have hcont_grad : Continuous (gradient ρ) :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.comp
        (hρ_cd.continuous_fderiv one_ne_zero)
    have hν_contAt : ContinuousAt ν x := by
      have hg_norm_ne : ‖gradient ρ x‖ ≠ 0 := norm_ne_zero_iff.mpr (hρ_grad x hxfr)
      exact ((hcont_grad.continuousAt.norm.inv₀ hg_norm_ne).smul hcont_grad.continuousAt)
    have hproj_contAt : ContinuousAt (Metric.nearestPointProj (frontier Ω)) x :=
      Metric.continuousAt_nearestPointProj hfr_ne isClosed_frontier hx_unp
    have hνproj_tend : Tendsto (fun y ↦ ‖ν x - ν (Metric.nearestPointProj (frontier Ω) y)‖)
        (𝓝 x) (𝓝 0) := by
      have hνp_cont : ContinuousAt ν p := by rw [hp_eq]; exact hν_contAt
      have hcomp : ContinuousAt (ν ∘ Metric.nearestPointProj (frontier Ω)) x :=
        hνp_cont.comp hproj_contAt
      have ht : Tendsto (fun y ↦ ‖ν x - ν (Metric.nearestPointProj (frontier Ω) y)‖)
          (𝓝 x) (𝓝 ‖ν x - ν p‖) :=
        ((continuousAt_const (y := ν x)).sub hcomp).norm.tendsto
      rwa [hp_eq, sub_self, norm_zero] at ht
    rw [hp_eq, hasGradientAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro c hc
    have ht1 : ∀ᶠ y in 𝓝 x, ‖ν x - ν (Metric.nearestPointProj (frontier Ω) y)‖ < c / 2 :=
      hνproj_tend.eventually (gt_mem_nhds (half_pos hc))
    have ht2 : ∀ᶠ y in 𝓝 x, (2 * R₀⁻¹) * ‖y - x‖ < c / 2 := by
      have hcont : Continuous (fun y ↦ (2 * R₀⁻¹) * ‖y - x‖) :=
        continuous_const.mul (continuous_id.sub continuous_const).norm
      have ht : Tendsto (fun y ↦ (2 * R₀⁻¹) * ‖y - x‖) (𝓝 x) (𝓝 0) := by
        simpa using hcont.continuousAt (x := x) |>.tendsto
      exact ht.eventually (gt_mem_nhds (half_pos hc))
    have htube_ev : ∀ᶠ y in 𝓝 x, y ∈ openTube (domainSignedDist Ω) R₀ :=
      (isOpen_openTube (continuous_domainSignedDist Ω) R₀).mem_nhds hx
    filter_upwards [ht1, ht2, htube_ev] with y hy1 hy2 hytube
    set q := Metric.nearestPointProj (frontier Ω) y
    have hy_unp : y ∈ Metric.unpSet (frontier Ω) :=
      Metric.infDist_lt_subset_unpSet_of_le_federerReachEdist hfr_ne isClosed_frontier hreach
        (mem_openTube_domainSignedDist_iff.mp hytube)
    have hq_fr : q ∈ frontier Ω := Metric.nearestPointProj_mem_of_mem_unpSet hy_unp
    have hyq_eq : y - q = domainSignedDist Ω y • ν q :=
      sub_nearestPointProj_frontier_eq_of_defining hd hΩ hΩne hρ_cd hρ_Ω hρ_fr hρ_out hρ_grad
        hreach hytube
    have hdy_bound : |domainSignedDist Ω y| ≤ ‖y - x‖ := by
      have hlip := (lipschitzWith_domainSignedDist Ω).dist_le_mul y x
      simpa [Real.dist_eq, hd0, dist_eq_norm] using hlip
    have hqx_bound : ‖q - x‖ ≤ 2 * ‖y - x‖ := by
      have hyq_norm : ‖y - q‖ = |domainSignedDist Ω y| := by
        rw [hyq_eq, norm_smul, Real.norm_eq_abs, unit_gradient_defining_eq (hρ_grad q hq_fr),
          mul_one]
      calc ‖q - x‖ = ‖(y - x) - (y - q)‖ := by congr 1; abel
        _ ≤ ‖y - x‖ + ‖y - q‖ := norm_sub_le _ _
        _ ≤ ‖y - x‖ + ‖y - x‖ := by linarith [hyq_norm, hdy_bound]
        _ = 2 * ‖y - x‖ := by ring
    have hinner_qx : |⟪ν x, q - x⟫| ≤ (2 * R₀⁻¹) * ‖y - x‖ ^ 2 := by
      have hpos_in := hinner_reach q hq_fr (ν x) hνx_normal_pos
      have hneg_in := hinner_reach q hq_fr (-ν x) hνx_normal_neg
      rw [hνx_norm, one_div] at hpos_in
      rw [norm_neg, hνx_norm, one_div, inner_neg_left] at hneg_in
      have habs : |⟪ν x, q - x⟫| ≤ (R₀⁻¹ / 2) * ‖q - x‖ ^ 2 :=
        abs_le.mpr ⟨by linarith, by linarith⟩
      calc |⟪ν x, q - x⟫| ≤ (R₀⁻¹ / 2) * ‖q - x‖ ^ 2 := habs
        _ ≤ (R₀⁻¹ / 2) * (2 * ‖y - x‖) ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hqx_bound 2) (by positivity)
        _ = (2 * R₀⁻¹) * ‖y - x‖ ^ 2 := by ring
    have hdiff_split : domainSignedDist Ω y - domainSignedDist Ω x - ⟪ν x, y - x⟫ =
        domainSignedDist Ω y * ⟪ν x, ν x - ν q⟫ - ⟪ν x, q - x⟫ := by
      have hyx_decomp : y - x = domainSignedDist Ω y • ν q + (q - x) := by
        rw [← hyq_eq]; abel
      have hself : ⟪ν x, ν x⟫ = 1 := by
        rw [real_inner_self_eq_norm_sq, hνx_norm, one_pow]
      have hdiff_in : ⟪ν x, ν x - ν q⟫ = 1 - ⟪ν x, ν q⟫ := by
        rw [inner_sub_right, hself]
      rw [hd0, sub_zero, hyx_decomp, inner_add_right, real_inner_smul_right, hdiff_in]
      ring
    rw [Real.norm_eq_abs]
    change |domainSignedDist Ω y - domainSignedDist Ω x - ⟪ν x, y - x⟫| ≤ c * ‖y - x‖
    rw [hdiff_split]
    have h1 : |domainSignedDist Ω y * ⟪ν x, ν x - ν q⟫| ≤ ‖ν x - ν q‖ * ‖y - x‖ := by
      rw [abs_mul]
      calc |domainSignedDist Ω y| * |⟪ν x, ν x - ν q⟫|
          ≤ ‖y - x‖ * (‖ν x‖ * ‖ν x - ν q‖) :=
            mul_le_mul hdy_bound (abs_real_inner_le_norm _ _) (abs_nonneg _) (norm_nonneg _)
        _ = ‖ν x - ν q‖ * ‖y - x‖ := by rw [hνx_norm, one_mul, mul_comm]
    calc |domainSignedDist Ω y * ⟪ν x, ν x - ν q⟫ - ⟪ν x, q - x⟫|
        ≤ |domainSignedDist Ω y * ⟪ν x, ν x - ν q⟫| + |⟪ν x, q - x⟫| := abs_sub _ _
      _ ≤ ‖ν x - ν q‖ * ‖y - x‖ + ((2 * R₀⁻¹) * ‖y - x‖) * ‖y - x‖ := by
          gcongr; linarith
      _ = (‖ν x - ν q‖ + (2 * R₀⁻¹) * ‖y - x‖) * ‖y - x‖ := by ring
      _ ≤ c * ‖y - x‖ :=
          mul_le_mul_of_nonneg_right (by linarith [hy1.le, hy2.le]) (norm_nonneg _)
  · have hfd_sq := Metric.hasFDerivAt_infDist_sq hfr_ne isClosed_frontier hx_unp
    have hinf_pos : 0 < Metric.infDist x (frontier Ω) := infDist_frontier_pos_of_notMem hfr_ne hxfr
    have hsqrt_fd : HasFDerivAt (fun y ↦ Metric.infDist y (frontier Ω))
        (((Metric.infDist x (frontier Ω))⁻¹) • innerSL ℝ (x - p)) x := by
      have hsq_pos : 0 < Metric.infDist x (frontier Ω) ^ 2 := sq_pos_of_pos hinf_pos
      have hs :=
        ((Real.hasDerivAt_sqrt hsq_pos.ne').comp_hasFDerivAt x hfd_sq).congr_of_eventuallyEq
          (Eventually.of_forall fun y ↦ (Real.sqrt_sq Metric.infDist_nonneg).symm)
      refine hs.congr_fderiv ?_
      ext v
      simp only [smul_apply, smul_eq_mul, innerSL_apply_apply, Real.sqrt_sq hinf_pos.le, one_div]
      change (2 * Metric.infDist x (frontier Ω))⁻¹ * (2 * ⟪x - p, v⟫) =
        (Metric.infDist x (frontier Ω))⁻¹ * ⟪x - p, v⟫
      field_simp [hinf_pos.ne']
    by_cases hxΩ : x ∈ Ω
    · have hd_pos : 0 < domainSignedDist Ω x :=
        (domainSignedDist_pos_iff hΩ.isOpen hfr_ne x).mpr hxΩ
      have hdist_eq : domainSignedDist Ω x = Metric.infDist x (frontier Ω) :=
        domainSignedDist_of_mem hxΩ
      have hν_eq : ν p = (Metric.infDist x (frontier Ω))⁻¹ • (x - p) := by
        rw [hxp_eq, hdist_eq, smul_smul, inv_mul_cancel₀ hinf_pos.ne', one_smul]
      have hev : domainSignedDist Ω =ᶠ[𝓝 x] fun y ↦ Metric.infDist y (frontier Ω) := by
        filter_upwards [hΩ.isOpen.mem_nhds hxΩ] with y hy
        exact domainSignedDist_of_mem hy
      rw [hasGradientAt_iff_hasFDerivAt]
      refine (hsqrt_fd.congr_of_eventuallyEq hev).congr_fderiv ?_
      ext v
      change ((Metric.infDist x (frontier Ω))⁻¹ • innerSL ℝ (x - p)) v =
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (ν p)) v
      rw [hν_eq]
      simp [innerSL_apply_apply, InnerProductSpace.toDual_apply_apply]
    · have hx_out : x ∈ (closure Ω)ᶜ := fun hcl ↦ hxfr ⟨hcl, by rwa [hΩ.isOpen.interior_eq]⟩
      have hd_neg : domainSignedDist Ω x = -Metric.infDist x (frontier Ω) :=
        domainSignedDist_of_notMem hxΩ
      have hν_eq : ν p = -((Metric.infDist x (frontier Ω))⁻¹ • (x - p)) := by
        rw [hxp_eq, hd_neg, neg_smul, smul_neg, smul_smul, inv_mul_cancel₀ hinf_pos.ne', one_smul,
          neg_neg]
      have hev : domainSignedDist Ω =ᶠ[𝓝 x] fun y ↦ -Metric.infDist y (frontier Ω) := by
        filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hx_out] with y hy
        exact domainSignedDist_of_notMem fun h ↦ hy (subset_closure h)
      rw [hasGradientAt_iff_hasFDerivAt]
      refine (hsqrt_fd.neg.congr_of_eventuallyEq hev).congr_fderiv ?_
      ext v
      change (-((Metric.infDist x (frontier Ω))⁻¹ • innerSL ℝ (x - p))) v =
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (ν p)) v
      rw [hν_eq]
      simp [innerSL_apply_apply, InnerProductSpace.toDual_apply_apply]

/-- On any reach tube `openTube (domainSignedDist Ω) R₀`, `domainSignedDist Ω` is eikonal. -/
theorem isEikonalOn_domainSignedDist {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hd : 0 < d) {k : ℕ} (hk : 1 ≤ k) (hΩ : IsCkBoundedDomain k Ω) (hΩne : Ω.Nonempty)
    {R₀ : ℝ} (hR₀ : 0 < R₀) (hreach : ENNReal.ofReal R₀ ≤ Metric.federerReachEdist (frontier Ω)) :
    IsEikonalOn (domainSignedDist Ω) (openTube (domainSignedDist Ω) R₀) := by
  obtain ⟨ρ, hρ_cd, hρ_Ω, hρ_fr, hρ_out, hρ_grad, _⟩ := exists_globalCkDefiningFunction hk hΩ
  have hρ1 : ContDiff ℝ 1 ρ := hρ_cd.of_le (by exact_mod_cast hk)
  have hfr_ne : (frontier Ω).Nonempty := frontier_nonempty_of_isCkBoundedDomain hd hΩ hΩne
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · exact (hasGradientAt_domainSignedDist_of_defining hd hΩ hΩne hρ1 hρ_Ω hρ_fr hρ_out
      hρ_grad hR₀ hreach hx).differentiableAt.differentiableWithinAt
  · have hg := (hasGradientAt_domainSignedDist_of_defining hd hΩ hΩne hρ1 hρ_Ω hρ_fr hρ_out
      hρ_grad hR₀ hreach hx).gradient
    have hx_unp : x ∈ Metric.unpSet (frontier Ω) :=
      Metric.infDist_lt_subset_unpSet_of_le_federerReachEdist hfr_ne isClosed_frontier hreach
        (mem_openTube_domainSignedDist_iff.mp hx)
    have hp_fr := Metric.nearestPointProj_mem_of_mem_unpSet hx_unp
    rw [hg]
    exact unit_gradient_defining_eq (hρ_grad _ hp_fr)

/-- On any reach tube `openTube (domainSignedDist Ω) R₀`, `closestPointMap (domainSignedDist Ω)`
agrees with `Metric.nearestPointProj (frontier Ω)`. -/
theorem closestPointMap_domainSignedDist_eq_nearestPointProj {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hd : 0 < d) {k : ℕ} (hk : 1 ≤ k) (hΩ : IsCkBoundedDomain k Ω) (hΩne : Ω.Nonempty)
    {R₀ : ℝ} (hR₀ : 0 < R₀) (hreach : ENNReal.ofReal R₀ ≤ Metric.federerReachEdist (frontier Ω))
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ openTube (domainSignedDist Ω) R₀) :
    closestPointMap (domainSignedDist Ω) x = Metric.nearestPointProj (frontier Ω) x := by
  obtain ⟨ρ, hρ_cd, hρ_Ω, hρ_fr, hρ_out, hρ_grad, _⟩ := exists_globalCkDefiningFunction hk hΩ
  have hρ1 : ContDiff ℝ 1 ρ := hρ_cd.of_le (by exact_mod_cast hk)
  have hgrad := (hasGradientAt_domainSignedDist_of_defining hd hΩ hΩne hρ1 hρ_Ω hρ_fr hρ_out
    hρ_grad hR₀ hreach hx).gradient
  have hxp := sub_nearestPointProj_frontier_eq_of_defining hd hΩ hΩne hρ1 hρ_Ω hρ_fr hρ_out
    hρ_grad hreach hx
  rw [closestPointMap_def, hgrad, ← hxp]
  abel

/-- At any boundary point `y ∈ frontier Ω`, `gradient (domainSignedDist Ω) y` is positively
collinear with `-gradient φ y` for any `C^1` local defining chart `(V, φ)`. -/
theorem gradient_domainSignedDist_frontier_collinear {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hd : 0 < d) {k : ℕ} (hk : 1 ≤ k) (hΩ : IsCkBoundedDomain k Ω) (hΩne : Ω.Nonempty)
    {R₀ : ℝ} (hR₀ : 0 < R₀) (hreach : ENNReal.ofReal R₀ ≤ Metric.federerReachEdist (frontier Ω))
    {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ frontier Ω)
    {V : Set (EuclideanSpace ℝ (Fin d))} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV : IsOpen V) (hyV : y ∈ V) (hφ : ContDiff ℝ 1 φ) (h0 : φ y = 0)
    (hg : gradient φ y ≠ 0) (hset : V ∩ Ω = V ∩ {z | φ z < 0}) :
    ∃ c : ℝ, 0 < c ∧ gradient (domainSignedDist Ω) y = c • (-gradient φ y) := by
  obtain ⟨ρ, hρ_cd, hρ_Ω, hρ_fr, hρ_out, hρ_grad, hρ_col⟩ :=
    exists_globalCkDefiningFunction hk hΩ
  have hρ1 : ContDiff ℝ 1 ρ := hρ_cd.of_le (by exact_mod_cast hk)
  have hy_tube : y ∈ openTube (domainSignedDist Ω) R₀ := by
    rwa [mem_openTube_domainSignedDist_iff, Metric.infDist_zero_of_mem hy]
  have hgrad := (hasGradientAt_domainSignedDist_of_defining hd hΩ hΩne hρ1 hρ_Ω hρ_fr hρ_out
    hρ_grad hR₀ hreach hy_tube).gradient
  rw [Metric.nearestPointProj_of_mem hy] at hgrad
  obtain ⟨c, hc, hceq⟩ := hρ_col y hy V φ hV hyV hφ h0 hg hset
  refine ⟨‖gradient ρ y‖⁻¹ * c, mul_pos (inv_pos.mpr (norm_pos_iff.mpr (hρ_grad y hy))) hc, ?_⟩
  rw [hgrad, hceq, smul_smul]

end TubularEikonal

/-! ### Higher Tubular `C^k` Regularity via Inverse Function Theorem -/

section TubularRegularity

variable {d : ℕ}

private lemma contDiffAt_unitGrad {ρ : EuclideanSpace ℝ (Fin d) → ℝ} {m : ℕ}
    {y₀ : EuclideanSpace ℝ (Fin d)} (hρ : ContDiff ℝ ((m + 1 : ℕ) : WithTop ℕ∞) ρ)
    (hgrad : gradient ρ y₀ ≠ 0) :
    ContDiffAt ℝ (m : WithTop ℕ∞) (fun y ↦ ‖gradient ρ y‖⁻¹ • gradient ρ y) y₀ := by
  have hg_cd : ContDiff ℝ (m : WithTop ℕ∞) (gradient ρ) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.contDiff.comp
      (hρ.fderiv_right (m := (m : WithTop ℕ∞)) (by norm_cast))
  have hsq_cd : ContDiffAt ℝ (m : WithTop ℕ∞) (fun y ↦ inner ℝ (gradient ρ y) (gradient ρ y))
      y₀ :=
    (hg_cd.contDiffAt (x := y₀)).inner ℝ (hg_cd.contDiffAt (x := y₀))
  have hsq_pos : inner ℝ (gradient ρ y₀) (gradient ρ y₀) ≠ 0 := by
    rw [real_inner_self_eq_norm_sq]
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hgrad)
  have hinv_cd : ContDiffAt ℝ (m : WithTop ℕ∞)
      (fun y ↦ (Real.sqrt (inner ℝ (gradient ρ y) (gradient ρ y)))⁻¹) y₀ :=
    (hsq_cd.sqrt hsq_pos).inv (Real.sqrt_ne_zero'.mpr (by
      rw [real_inner_self_eq_norm_sq]
      exact sq_pos_of_pos (norm_pos_iff.mpr hgrad)))
  refine (hinv_cd.smul (hg_cd.contDiffAt (x := y₀))).congr_of_eventuallyEq
    (Eventually.of_forall fun y ↦ ?_)
  change ‖gradient ρ y‖⁻¹ • gradient ρ y =
    (Real.sqrt (inner ℝ (gradient ρ y) (gradient ρ y)))⁻¹ • gradient ρ y
  rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]

private lemma abs_inner_fderiv_unitGrad_le {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ_cd : ContDiff ℝ 1 ρ)
    (hρ_fr : ∀ z, z ∈ frontier Ω ↔ ρ z = 0)
    {y₀ : EuclideanSpace ℝ (Fin d)} (hy₀ : y₀ ∈ frontier Ω) (hgrad : gradient ρ y₀ ≠ 0)
    (hν_da : DifferentiableAt ℝ (fun z ↦ ‖gradient ρ z‖⁻¹ • gradient ρ z) y₀)
    {R₀ : ℝ} (hR₀ : 0 < R₀) (hreach : ENNReal.ofReal R₀ ≤ Metric.federerReachEdist (frontier Ω))
    (hgrad_fr : ∀ z ∈ frontier Ω, gradient ρ z ≠ 0)
    {w : EuclideanSpace ℝ (Fin d)} (hw : ⟪gradient ρ y₀, w⟫ = 0) :
    |⟪fderiv ℝ (fun z ↦ ‖gradient ρ z‖⁻¹ • gradient ρ z) y₀ w, w⟫| ≤ R₀⁻¹ * ‖w‖ ^ 2 := by
  let ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun z ↦ ‖gradient ρ z‖⁻¹ • gradient ρ z
  have hw_tan : w ∈ tangentConeAt ℝ≥0 (frontier Ω) y₀ := by
    rw [posTangentConeAt_frontier_eq_orthogonal hρ_cd hρ_fr hy₀ hgrad]
    rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_left, real_inner_comm]
    exact hw
  rcases exists_fun_of_mem_tangentConeAt hw_tan with ⟨α, l, hl, c, u, hu₀, hus, hcu⟩
  have hc_real : Tendsto (fun n ↦ (c n : ℝ) • u n) l (𝓝 w) := by
    simpa only [NNReal.smul_def] using hcu
  have hν_diff : HasFDerivAt ν (fderiv ℝ ν y₀) y₀ := hν_da.hasFDerivAt
  have hr_lim : Tendsto (fun n ↦ (c n : ℝ) • (ν (y₀ + u n) - ν y₀) -
      fderiv ℝ ν y₀ ((c n : ℝ) • u n)) l (𝓝 0) := by
    have ho := hν_diff.isLittleO
    rw [Asymptotics.isLittleO_iff] at ho
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hM_ev : ∀ᶠ n in l, ‖(c n : ℝ) • u n‖ ≤ ‖w‖ + 1 :=
      (hc_real.norm).eventually (ge_mem_nhds (by linarith))
    have hη_pos : 0 < ε / (2 * (‖w‖ + 1)) := by positivity
    have hx_u : Tendsto (fun n ↦ y₀ + u n) l (𝓝 y₀) := by
      simpa using tendsto_const_nhds.add hu₀
    have hdiff_ev : ∀ᶠ n in l, ‖ν (y₀ + u n) - ν y₀ - fderiv ℝ ν y₀ (u n)‖ ≤
        (ε / (2 * (‖w‖ + 1))) * ‖u n‖ := by
      filter_upwards [hx_u.eventually (ho hη_pos)] with n hn
      simpa only [add_sub_cancel_left] using hn
    filter_upwards [hM_ev, hdiff_ev] with n hMn hn
    rw [dist_zero_right]
    have hsplit : (c n : ℝ) • (ν (y₀ + u n) - ν y₀) - fderiv ℝ ν y₀ ((c n : ℝ) • u n) =
        (c n : ℝ) • (ν (y₀ + u n) - ν y₀ - fderiv ℝ ν y₀ (u n)) := by
      rw [map_smul]
      module
    rw [hsplit, norm_smul, Real.norm_of_nonneg (NNReal.coe_nonneg (c n))]
    calc (c n : ℝ) * ‖ν (y₀ + u n) - ν y₀ - fderiv ℝ ν y₀ (u n)‖
        ≤ (c n : ℝ) * ((ε / (2 * (‖w‖ + 1))) * ‖u n‖) :=
          mul_le_mul_of_nonneg_left hn (NNReal.coe_nonneg (c n))
      _ = (ε / (2 * (‖w‖ + 1))) * ‖(c n : ℝ) • u n‖ := by
          rw [norm_smul, Real.norm_of_nonneg (NNReal.coe_nonneg (c n))]; ring
      _ ≤ (ε / (2 * (‖w‖ + 1))) * (‖w‖ + 1) := mul_le_mul_of_nonneg_left hMn (by positivity)
      _ = ε / 2 := by field_simp
      _ < ε := half_lt_self hε
  have hDν_lim : Tendsto (fun n ↦ (c n : ℝ) • (ν (y₀ + u n) - ν y₀)) l (𝓝 (fderiv ℝ ν y₀ w)) := by
    have hlin_lim : Tendsto (fun n ↦ fderiv ℝ ν y₀ ((c n : ℝ) • u n)) l (𝓝 (fderiv ℝ ν y₀ w)) :=
      (fderiv ℝ ν y₀).continuous.continuousAt.tendsto.comp hc_real
    simpa only [sub_add_cancel, zero_add] using hr_lim.add hlin_lim
  have hLHS_lim : Tendsto (fun n ↦ |⟪(c n : ℝ) • (ν (y₀ + u n) - ν y₀), (c n : ℝ) • u n⟫|) l
      (𝓝 |⟪fderiv ℝ ν y₀ w, w⟫|) :=
    ((hDν_lim.inner hc_real).abs)
  have hRHS_lim : Tendsto (fun n ↦ R₀⁻¹ * ‖(c n : ℝ) • u n‖ ^ 2) l (𝓝 (R₀⁻¹ * ‖w‖ ^ 2)) :=
    tendsto_const_nhds.mul ((hc_real.norm).pow 2)
  have hle_ev : (fun n ↦ |⟪(c n : ℝ) • (ν (y₀ + u n) - ν y₀), (c n : ℝ) • u n⟫|) ≤ᶠ[l]
      fun n ↦ R₀⁻¹ * ‖(c n : ℝ) • u n‖ ^ 2 := by
    have hinner_reach := (Metric.ofReal_le_federerReachEdist_iff_inner_le hR₀).mp hreach
    filter_upwards [hus] with n hqn
    set q := y₀ + u n
    have hνy₀_norm : ‖ν y₀‖ = 1 := unit_gradient_defining_eq hgrad
    have hνq_norm : ‖ν q‖ = 1 := unit_gradient_defining_eq (hgrad_fr q hqn)
    have hN_y₀_span : ν y₀ ∈ (ℝ ∙ gradient ρ y₀ : Submodule ℝ (EuclideanSpace ℝ (Fin d))) :=
      Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
    have hN_y₀_pos : ν y₀ ∈ Metric.federerNormalCone (frontier Ω) y₀ := by
      rw [federerNormalCone_frontier_eq hρ_cd hρ_fr hy₀ hgrad]; exact hN_y₀_span
    have hN_y₀_neg : -ν y₀ ∈ Metric.federerNormalCone (frontier Ω) y₀ := by
      rw [federerNormalCone_frontier_eq hρ_cd hρ_fr hy₀ hgrad]
      exact (ℝ ∙ gradient ρ y₀).neg_mem hN_y₀_span
    have hN_q_span : ν q ∈ (ℝ ∙ gradient ρ q : Submodule ℝ (EuclideanSpace ℝ (Fin d))) :=
      Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
    have hN_q_pos : ν q ∈ Metric.federerNormalCone (frontier Ω) q := by
      rw [federerNormalCone_frontier_eq hρ_cd hρ_fr hqn (hgrad_fr q hqn)]; exact hN_q_span
    have hN_q_neg : -ν q ∈ Metric.federerNormalCone (frontier Ω) q := by
      rw [federerNormalCone_frontier_eq hρ_cd hρ_fr hqn (hgrad_fr q hqn)]
      exact (ℝ ∙ gradient ρ q).neg_mem hN_q_span
    have h1 := hinner_reach y₀ hy₀ q hqn (ν y₀) hN_y₀_pos
    have h2 := hinner_reach y₀ hy₀ q hqn (-ν y₀) hN_y₀_neg
    have h3 := hinner_reach q hqn y₀ hy₀ (ν q) hN_q_pos
    have h4 := hinner_reach q hqn y₀ hy₀ (-ν q) hN_q_neg
    rw [hνy₀_norm, one_div] at h1
    rw [norm_neg, hνy₀_norm, one_div, inner_neg_left] at h2
    rw [hνq_norm, one_div, norm_sub_rev,
      show y₀ - q = -(q - y₀) by abel, inner_neg_right] at h3
    rw [norm_neg, hνq_norm, one_div, norm_sub_rev,
      show y₀ - q = -(q - y₀) by abel, inner_neg_left, inner_neg_right, neg_neg] at h4
    have hdiff_le : |⟪ν q - ν y₀, u n⟫| ≤ R₀⁻¹ * ‖u n‖ ^ 2 := by
      have hqu : q - y₀ = u n := by simp [q]
      rw [hqu] at h1 h2 h3 h4
      rw [inner_sub_left]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hLHS_eq : |⟪(c n : ℝ) • (ν q - ν y₀), (c n : ℝ) • u n⟫| =
        (c n : ℝ) ^ 2 * |⟪ν q - ν y₀, u n⟫| := by
      rw [real_inner_smul_left, real_inner_smul_right, abs_mul, abs_mul,
        abs_of_nonneg (NNReal.coe_nonneg (c n))]
      ring
    have hRHS_eq : R₀⁻¹ * ‖(c n : ℝ) • u n‖ ^ 2 = (c n : ℝ) ^ 2 * (R₀⁻¹ * ‖u n‖ ^ 2) := by
      rw [norm_smul, Real.norm_of_nonneg (NNReal.coe_nonneg (c n))]; ring
    rw [hLHS_eq, hRHS_eq]
    exact mul_le_mul_of_nonneg_left hdiff_le (sq_nonneg _)
  exact le_of_tendsto_of_tendsto hLHS_lim hRHS_lim hle_ev

/-- On any reach tube `openTube (domainSignedDist Ω) R₀`, `domainSignedDist Ω` belongs to
`ContDiffOn ℝ k` whenever `Ω` is a nonempty `C^k` bounded domain (`2 ≤ k`, `0 < d`). -/
theorem contDiffOn_domainSignedDist {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hd : 0 < d) {k : ℕ} (hk : 2 ≤ k) (hΩ : IsCkBoundedDomain k Ω) (hΩne : Ω.Nonempty)
    {R₀ : ℝ} (hR₀ : 0 < R₀) (hreach : ENNReal.ofReal R₀ ≤ Metric.federerReachEdist (frontier Ω)) :
    ContDiffOn ℝ (k : WithTop ℕ∞) (domainSignedDist Ω) (openTube (domainSignedDist Ω) R₀) := by
  classical
  let m : ℕ := k - 1
  have hk_eq : k = m + 1 := by omega
  have hm_ne : ((m : ℕ) : WithTop ℕ∞) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  obtain ⟨ρ, hρ_cd, hρ_Ω, hρ_fr, hρ_out, hρ_grad, _⟩ :=
    exists_globalCkDefiningFunction (by omega : 1 ≤ k) hΩ
  have hρ1 : ContDiff ℝ 1 ρ := hρ_cd.of_le (by exact_mod_cast (by omega : 1 ≤ k))
  have hfr_ne : (frontier Ω).Nonempty := frontier_nonempty_of_isCkBoundedDomain hd hΩ hΩne
  let ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun y ↦ ‖gradient ρ y‖⁻¹ • gradient ρ y
  let Θ : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin d) × ℝ :=
    fun p ↦ (p.1 + p.2 • ν p.1, ρ p.1)
  have hU_open : IsOpen (openTube (domainSignedDist Ω) R₀) :=
    isOpen_openTube (continuous_domainSignedDist Ω) R₀
  have hdiffOn : DifferentiableOn ℝ (domainSignedDist Ω) (openTube (domainSignedDist Ω) R₀) :=
    (isEikonalOn_domainSignedDist hd (by omega : 1 ≤ k) hΩ hΩne hR₀ hreach).1
  have hfderiv_cd : ContDiffOn ℝ (m : WithTop ℕ∞) (fderiv ℝ (domainSignedDist Ω))
      (openTube (domainSignedDist Ω) R₀) := by
    intro x₀ hx₀
    have hx₀_unp : x₀ ∈ Metric.unpSet (frontier Ω) :=
      Metric.infDist_lt_subset_unpSet_of_le_federerReachEdist hfr_ne isClosed_frontier hreach
        (mem_openTube_domainSignedDist_iff.mp hx₀)
    set y₀ : EuclideanSpace ℝ (Fin d) := Metric.nearestPointProj (frontier Ω) x₀
    set t₀ : ℝ := domainSignedDist Ω x₀
    have hy₀_fr : y₀ ∈ frontier Ω := Metric.nearestPointProj_mem_of_mem_unpSet hx₀_unp
    have hgy₀ : gradient ρ y₀ ≠ 0 := hρ_grad y₀ hy₀_fr
    have hν_at : ContDiffAt ℝ (m : WithTop ℕ∞) ν y₀ :=
      contDiffAt_unitGrad (by rw [← hk_eq]; exact hρ_cd) hgy₀
    have hν_da : DifferentiableAt ℝ ν y₀ := hν_at.differentiableAt hm_ne
    have hΘ_at : ContDiffAt ℝ (m : WithTop ℕ∞) Θ (y₀, t₀) := by
      have h1 : ContDiffAt ℝ (m : WithTop ℕ∞) (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ p.1)
          (y₀, t₀) := contDiffAt_fst
      have h2 : ContDiffAt ℝ (m : WithTop ℕ∞) (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ p.2)
          (y₀, t₀) := contDiffAt_snd
      have h3 : ContDiffAt ℝ (m : WithTop ℕ∞) (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ ν p.1)
          (y₀, t₀) :=
        show ContDiffAt ℝ (m : WithTop ℕ∞) (ν ∘ Prod.fst) (y₀, t₀) from
          hν_at.comp (y₀, t₀) contDiffAt_fst
      have h4 : ContDiffAt ℝ (m : WithTop ℕ∞) (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ ρ p.1)
          (y₀, t₀) :=
        ((hρ_cd.of_le (by exact_mod_cast (by omega : m ≤ k))).contDiffAt (x := y₀)).comp
          (y₀, t₀) (contDiffAt_fst : ContDiffAt ℝ (m : WithTop ℕ∞) Prod.fst (y₀, t₀))
      exact (h1.add (h2.smul h3)).prodMk h4
    have hΘ_diff : DifferentiableAt ℝ Θ (y₀, t₀) := hΘ_at.differentiableAt hm_ne
    let DΘ : EuclideanSpace ℝ (Fin d) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin d) × ℝ :=
      fderiv ℝ Θ (y₀, t₀)
    have hν_orth : ∀ w : EuclideanSpace ℝ (Fin d), ⟪fderiv ℝ ν y₀ w, ν y₀⟫ = 0 := fun w ↦ by
      have hg_open : IsOpen {z : EuclideanSpace ℝ (Fin d) | gradient ρ z ≠ 0} :=
        isClosed_singleton.isOpen_compl.preimage
          ((InnerProductSpace.toDual ℝ _).symm.continuous.comp (hρ1.continuous_fderiv one_ne_zero))
      have hev1 : (fun z ↦ inner ℝ (ν z) (ν z)) =ᶠ[𝓝 y₀] fun _ ↦ (1 : ℝ) := by
        filter_upwards [hg_open.mem_nhds hgy₀] with z hz
        rw [real_inner_self_eq_norm_sq, unit_gradient_defining_eq hz, one_pow]
      have h0 : fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) y₀ w = 0 := by simp
      rw [← hev1.fderiv_eq, fderiv_inner_apply ℝ hν_da hν_da w,
        real_inner_comm (fderiv ℝ ν y₀ w) (ν y₀)] at h0
      linarith
    have hDΘ_apply : ∀ (h : EuclideanSpace ℝ (Fin d)) (s : ℝ),
        DΘ (h, s) = (h + t₀ • fderiv ℝ ν y₀ h + s • ν y₀, ⟪gradient ρ y₀, h⟫) := by
      intro h s
      have h1 : HasFDerivAt (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ p.1)
          (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin d)) ℝ) (y₀, t₀) := hasFDerivAt_fst
      have h2 : HasFDerivAt (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ p.2)
          (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin d)) ℝ) (y₀, t₀) := hasFDerivAt_snd
      have h3 : HasFDerivAt (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ ν p.1)
          ((fderiv ℝ ν y₀).comp (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin d)) ℝ))
          (y₀, t₀) :=
        show HasFDerivAt (ν ∘ Prod.fst) _ (y₀, t₀) from
          hν_da.hasFDerivAt.comp (y₀, t₀) hasFDerivAt_fst
      have h4 : HasFDerivAt (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ ρ p.1)
          ((innerSL ℝ (gradient ρ y₀)).comp
            (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin d)) ℝ)) (y₀, t₀) := by
        have hgr : HasFDerivAt ρ (innerSL ℝ (gradient ρ y₀)) y₀ := by
          refine (hρ1.differentiable one_ne_zero y₀).hasGradientAt.hasFDerivAt.congr_fderiv ?_
          ext v; rfl
        exact hgr.comp (y₀, t₀) hasFDerivAt_fst
      have hfull : HasFDerivAt Θ _ (y₀, t₀) := (h1.add (h2.smul h3)).prodMk h4
      rw [show DΘ = fderiv ℝ Θ (y₀, t₀) from rfl, hfull.fderiv]
      simp [add_assoc]
    have hDΘ_inj : Function.Injective DΘ := by
      rw [injective_iff_map_eq_zero]
      rintro ⟨h, s⟩ hzero
      rw [hDΘ_apply, Prod.mk_eq_zero] at hzero
      obtain ⟨hvec, hscal⟩ := hzero
      have hνy₀_norm : ‖ν y₀‖ = 1 := unit_gradient_defining_eq hgy₀
      have hs0 : s = 0 := by
        have hinn_h : ⟪h, ν y₀⟫ = 0 := by
          rw [real_inner_comm, show ν y₀ = ‖gradient ρ y₀‖⁻¹ • gradient ρ y₀ from rfl,
            real_inner_smul_left, hscal, mul_zero]
        have hinn := congrArg (fun v ↦ ⟪v, ν y₀⟫) hvec
        rw [inner_zero_left, inner_add_left, inner_add_left, hinn_h, zero_add,
          real_inner_smul_left, hν_orth h, mul_zero, zero_add, real_inner_smul_left,
          real_inner_self_eq_norm_sq, hνy₀_norm, one_pow, mul_one] at hinn
        exact hinn
      rw [hs0, zero_smul, add_zero] at hvec
      have hh_norm : ‖h‖ ^ 2 + t₀ * ⟪fderiv ℝ ν y₀ h, h⟫ = 0 := by
        have := congrArg (fun v ↦ ⟪v, h⟫) hvec
        simpa only [inner_zero_left, inner_add_left, real_inner_smul_left,
          real_inner_self_eq_norm_sq] using this
      have hinner_le := abs_inner_fderiv_unitGrad_le hρ1 hρ_fr hy₀_fr hgy₀ hν_da hR₀ hreach
        hρ_grad hscal
      have hnorm_sq_le : ‖h‖ ^ 2 ≤ |t₀| * R₀⁻¹ * ‖h‖ ^ 2 := by
        calc ‖h‖ ^ 2 = -(t₀ * ⟪fderiv ℝ ν y₀ h, h⟫) := by linarith
          _ ≤ |t₀ * ⟪fderiv ℝ ν y₀ h, h⟫| := neg_le_abs _
          _ = |t₀| * |⟪fderiv ℝ ν y₀ h, h⟫| := abs_mul _ _
          _ ≤ |t₀| * (R₀⁻¹ * ‖h‖ ^ 2) := mul_le_mul_of_nonneg_left hinner_le (abs_nonneg _)
          _ = |t₀| * R₀⁻¹ * ‖h‖ ^ 2 := by ring
      have ht₀_lt : |t₀| < R₀ := mem_openTube_iff.mp hx₀
      have hratio_lt : |t₀| * R₀⁻¹ < 1 :=
        (mul_lt_mul_of_pos_right ht₀_lt (inv_pos.mpr hR₀)).trans_eq (mul_inv_cancel₀ hR₀.ne')
      have hh0 : h = 0 := by
        by_contra hne
        have hsq_pos : 0 < ‖h‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
        have hlt : |t₀| * R₀⁻¹ * ‖h‖ ^ 2 < ‖h‖ ^ 2 := by nlinarith
        linarith
      exact Prod.ext hh0 hs0
    let DΘ_lin : (EuclideanSpace ℝ (Fin d) × ℝ) ≃ₗ[ℝ] (EuclideanSpace ℝ (Fin d) × ℝ) :=
      LinearEquiv.ofBijective DΘ.toLinearMap
        ⟨hDΘ_inj, LinearMap.injective_iff_surjective.mp hDΘ_inj⟩
    let DΘ_equiv : (EuclideanSpace ℝ (Fin d) × ℝ) ≃L[ℝ] (EuclideanSpace ℝ (Fin d) × ℝ) :=
      DΘ_lin.toContinuousLinearEquivOfContinuous DΘ.continuous
    have hΘ_fd : HasFDerivAt Θ (DΘ_equiv : EuclideanSpace ℝ (Fin d) × ℝ →L[ℝ]
        EuclideanSpace ℝ (Fin d) × ℝ) (y₀, t₀) :=
      hΘ_diff.hasFDerivAt.congr_fderiv (by ext p <;> rfl)
    have hΘ_strict := hΘ_at.hasStrictFDerivAt hΘ_fd hm_ne
    let Φ : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin d) × ℝ :=
      hΘ_at.localInverse hΘ_fd hm_ne
    have hΘ_eval : Θ (y₀, t₀) = (x₀, 0) := by
      have hxp := sub_nearestPointProj_frontier_eq_of_defining hd hΩ hΩne
        hρ1 hρ_Ω hρ_fr hρ_out hρ_grad hreach hx₀
      refine Prod.ext ?_ ((hρ_fr y₀).mp hy₀_fr)
      change y₀ + t₀ • ν y₀ = x₀
      rw [← hxp]; abel
    have hΦ_cd : ContDiffAt ℝ (m : WithTop ℕ∞) Φ (x₀, 0) := by
      have h := hΘ_at.to_localInverse hΘ_fd hm_ne
      rwa [hΘ_eval] at h
    let ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) × ℝ :=
      fun x ↦ (Metric.nearestPointProj (frontier Ω) x, domainSignedDist Ω x)
    have hψ_cont : ContinuousAt ψ x₀ :=
      (Metric.continuousAt_nearestPointProj hfr_ne isClosed_frontier hx₀_unp).prodMk
        (continuous_domainSignedDist Ω).continuousAt
    have hΦ_left : ∀ᶠ p in 𝓝 (y₀, t₀), Φ (Θ p) = p := hΘ_strict.eventually_left_inverse
    have hψ_ev : ∀ᶠ x in 𝓝 x₀, Φ (Θ (ψ x)) = ψ x :=
      hψ_cont.tendsto.eventually hΦ_left
    have hΘψ_ev : ∀ᶠ x in 𝓝 x₀, Θ (ψ x) = (x, 0) := by
      filter_upwards [hU_open.mem_nhds hx₀] with x hx
      have hx_unp : x ∈ Metric.unpSet (frontier Ω) :=
        Metric.infDist_lt_subset_unpSet_of_le_federerReachEdist hfr_ne isClosed_frontier hreach
          (mem_openTube_domainSignedDist_iff.mp hx)
      have hpx_fr : Metric.nearestPointProj (frontier Ω) x ∈ frontier Ω :=
        Metric.nearestPointProj_mem_of_mem_unpSet hx_unp
      have hxp := sub_nearestPointProj_frontier_eq_of_defining hd hΩ hΩne
        hρ1 hρ_Ω hρ_fr hρ_out hρ_grad hreach hx
      have heq_x : Metric.nearestPointProj (frontier Ω) x +
          domainSignedDist Ω x • ν (Metric.nearestPointProj (frontier Ω) x) = x := by
        rw [← hxp]; abel
      exact Prod.ext heq_x ((hρ_fr _).mp hpx_fr)
    have hproj_ev : ∀ᶠ x in 𝓝 x₀, Metric.nearestPointProj (frontier Ω) x = (Φ (x, 0)).1 := by
      filter_upwards [hψ_ev, hΘψ_ev] with x h1 h2
      rw [h2] at h1
      exact congrArg Prod.fst h1.symm
    have hproj_cd : ContDiffAt ℝ (m : WithTop ℕ∞) (Metric.nearestPointProj (frontier Ω)) x₀ := by
      have hphi0 : ContDiffAt ℝ (m : WithTop ℕ∞) (fun x ↦ Φ (x, (0 : ℝ))) x₀ :=
        hΦ_cd.comp x₀ (contDiffAt_id.prodMk contDiffAt_const)
      have hcomp : ContDiffAt ℝ (m : WithTop ℕ∞) (fun x ↦ (Φ (x, (0 : ℝ))).1) x₀ :=
        show ContDiffAt ℝ (m : WithTop ℕ∞) (Prod.fst ∘ fun x ↦ Φ (x, (0 : ℝ))) x₀ from
          contDiffAt_fst.comp x₀ hphi0
      exact hcomp.congr_of_eventuallyEq hproj_ev
    have hfderiv_ev : fderiv ℝ (domainSignedDist Ω) =ᶠ[𝓝 x₀]
        fun x ↦ InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))
          (ν (Metric.nearestPointProj (frontier Ω) x)) := by
      filter_upwards [hU_open.mem_nhds hx₀] with x hx
      exact (hasGradientAt_domainSignedDist_of_defining hd hΩ hΩne hρ1 hρ_Ω
        hρ_fr hρ_out hρ_grad hR₀ hreach hx).hasFDerivAt.fderiv
    have hfderiv_at : ContDiffAt ℝ (m : WithTop ℕ∞) (fderiv ℝ (domainSignedDist Ω)) x₀ := by
      let dualCLM := (InnerProductSpace.toDual ℝ
        (EuclideanSpace ℝ (Fin d))).toLinearIsometry.toContinuousLinearMap
      have hL : ContDiffAt ℝ (m : WithTop ℕ∞)
          (fun x ↦ dualCLM (ν (Metric.nearestPointProj (frontier Ω) x))) x₀ :=
        dualCLM.contDiff.contDiffAt.comp _ (hν_at.comp x₀ hproj_cd)
      exact hL.congr_of_eventuallyEq hfderiv_ev
    exact hfderiv_at.contDiffWithinAt
  rw [hk_eq, Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_fderiv_of_isOpen hU_open]
  refine ⟨hdiffOn, fun h ↦ by simp at h, hfderiv_cd⟩

/-- Every nonempty `C^k` bounded domain (`2 ≤ k`, `0 < d`) admits a positive radius `R₀ > 0`
on whose open tube `openTube (domainSignedDist Ω) R₀` the signed distance `domainSignedDist Ω`
is both eikonal (`IsEikonalOn`) and of class `ContDiffOn ℝ k`. -/
theorem exists_tubular_contDiffOn_eikonal_domainSignedDist
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hd : 0 < d) {k : ℕ} (hk : 2 ≤ k)
    (hΩ : IsCkBoundedDomain k Ω) (hΩne : Ω.Nonempty) :
    ∃ R₀ : ℝ, 0 < R₀ ∧ ENNReal.ofReal R₀ ≤ Metric.federerReachEdist (frontier Ω) ∧
      IsEikonalOn (domainSignedDist Ω) (openTube (domainSignedDist Ω) R₀) ∧
      ContDiffOn ℝ (k : WithTop ℕ∞) (domainSignedDist Ω) (openTube (domainSignedDist Ω) R₀) := by
  obtain ⟨R₀, hR₀, hreach⟩ := federerReachEdist_frontier_pos_of_isCkBoundedDomain hd hk hΩ hΩne
  exact ⟨R₀, hR₀, hreach, isEikonalOn_domainSignedDist hd (by omega) hΩ hΩne hR₀ hreach,
    contDiffOn_domainSignedDist hd hk hΩ hΩne hR₀ hreach⟩

end TubularRegularity

end EuclideanGeometry
