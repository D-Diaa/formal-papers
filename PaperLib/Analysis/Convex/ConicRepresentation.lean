/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Convex.Exposed
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Convex.Cone.Pointed

import PaperLib.Analysis.Convex.Straszewicz
import PaperLib.Optimization.VariationalAnalysis.WeakStarCone
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.FiniteDimension
import TauCeti.Analysis.Convex.Caratheodory

/-!
# Conic Linear Representation and Exposed-Ray Generation

Finite-dimensional real convex analysis covering two classical representation theorems of
Rockafellar (1970):
1. **Conic linear inequality representation for compact systems**: if `I_star` is a compact subset
   of `StrongDual ℝ E × ℝ` avoiding `(0, 0)` whose feasible locus
   `B = {x : E | ∀ p ∈ I_star, p.1 x ≤ p.2}` has nonempty interior in a finite-dimensional real
   normed space `E`, then every nontrivial valid linear inequality `ξ x ≤ μ` on `B` (`ξ ≠ 0`, or
   arbitrary `ξ` when `I_star` is nonempty) is dominated by a nonnegative combination of at most
   `Module.finrank ℝ E` inequalities drawn from `I_star`.
2. **Exposed-ray generation of closed salient cones**: `PointedCone.IsExposedRay` together with its
   dual nonpositive-functional characterization, Straszewicz-type generation of compact pointed
   conical hulls avoiding `0` in their convex hull by exposed-ray generators, and closedness of the
   conic hull of exposed rays for any closed salient pointed cone in finite dimension.
3. **Non-vacuity and sharpness witnesses**: concrete active witnesses on `EuclideanSpace ℝ (Fin 2)`
   and counterexamples showing the necessity of `(0, 0) ∉ I_star`, `(interior B).Nonempty`, and
   cone salience.

## Main declarations

* `Convex.valid_linear_ineq_of_compact_system_iff_of_nonempty`,
  `Convex.valid_linear_ineq_of_compact_system_iff`: conic linear inequality representation with at
  most `Module.finrank ℝ E` multipliers for compact inequality systems on finite-dimensional real
  normed spaces.
* `InnerProductSpace.valid_linear_ineq_of_compact_system_iff_of_nonempty`,
  `InnerProductSpace.valid_linear_ineq_of_compact_system_iff`: inner-product-space specialization
  for `I_star : Set (E × ℝ)` via Riesz duality.
* `PointedCone.IsExposedRay`, `PointedCone.isExposedRay_def`, `PointedCone.isExposedRay_iff`,
  `PointedCone.IsExposedRay.smul`, `PointedCone.isExposedRay_iff_exists_strongDual`,
  `PointedCone.isExposedRay_coe_iff_exists_strongDual`,
  `PointedCone.isExposedRay_iff_exists_inner`,
  `PointedCone.isExposedRay_coe_iff_exists_inner`: exposed rays of cones and dual/inner-product
  characterizations.
* `PointedCone.eq_closure_hull_exposedRayGenerators_of_isCompact`,
  `PointedCone.salient_hull_of_isCompact_of_zero_notMem_convexHull`,
  `PointedCone.eq_closure_hull_exposedRayGenerators`: exposed-ray generation for compact generator
  sets and general closed salient pointed cones in finite dimension.
* `Convex.valid_linear_ineq_unitDisk_fin2_witness`,
  `Convex.not_valid_linear_ineq_when_zero_mem_compact_system`,
  `Convex.not_valid_linear_ineq_when_interior_empty_fin2`,
  `PointedCone.quadrantCone_fin2_exposedRay_generation_witness`,
  `PointedCone.not_isExposedRay_univ_real`,
  `PointedCone.eq_empty_exposedRays_univ_real`,
  `PointedCone.not_isExposedRay_upperHalfPlane_fin2`: positive witnesses and hypothesis-sharpness
  counterexamples on `ℝ` and `EuclideanSpace ℝ (Fin 2)`.
-/

public section

open Set Filter Topology Function ContinuousLinearMap
open scoped InnerProductSpace

/-! ### Section 1: Conic Linear Inequality Representation for Compact Systems -/

namespace Convex

section CompactLinearSystem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- At an interior point `x₀` of `{x : E | ∀ p ∈ I_star, p.1 x ≤ p.2}`, every pair `p ∈ I_star`
with `p ≠ (0, 0)` satisfies the strict inequality `p.1 x₀ < p.2`. -/
private lemma apply_lt_snd_of_mem_interior {I_star : Set (StrongDual ℝ E × ℝ)}
    (hI_zero : (0, 0) ∉ I_star) {x₀ : E}
    (hx₀ : x₀ ∈ interior {x : E | ∀ p ∈ I_star, p.1 x ≤ p.2}) {p : StrongDual ℝ E × ℝ}
    (hp : p ∈ I_star) : p.1 x₀ < p.2 := by
  have hx₀B : ∀ q ∈ I_star, q.1 x₀ ≤ q.2 := interior_subset hx₀
  by_cases hp1 : p.1 = 0
  · have hp2_ne : p.2 ≠ 0 := fun hp2 ↦ hI_zero (by
      have hp0 : p = ((0 : StrongDual ℝ E), (0 : ℝ)) := Prod.ext hp1 hp2
      exact hp0 ▸ hp)
    have hp2_nonneg : 0 ≤ p.2 := by simpa [hp1] using hx₀B p hp
    simpa [hp1] using lt_of_le_of_ne hp2_nonneg hp2_ne.symm
  · have ⟨v, hv⟩ : ∃ v : E, 0 < p.1 v := by
      have ⟨w, hw⟩ : ∃ w : E, p.1 w ≠ 0 := by
        by_contra h
        push Not at h
        exact hp1 (ContinuousLinearMap.ext h)
      rcases lt_or_gt_of_ne hw with hlt | hgt
      · exact ⟨-w, by simpa using neg_pos.mpr hlt⟩
      · exact ⟨w, hgt⟩
    have hev : ∀ᶠ δ in 𝓝 (0 : ℝ), x₀ + δ • v ∈ {x : E | ∀ q ∈ I_star, q.1 x ≤ q.2} :=
      ((by fun_prop : Continuous fun δ : ℝ ↦ x₀ + δ • v).tendsto' 0 x₀ (by simp)).eventually
        (mem_interior_iff_mem_nhds.mp hx₀)
    obtain ⟨δ, hδB, hδpos⟩ :=
      ((hev.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi 0))).exists
    have hle : p.1 (x₀ + δ • v) ≤ p.2 := hδB p hp
    rw [map_add, map_smul, smul_eq_mul] at hle
    linarith [mul_pos (mem_Ioi.mp hδpos) hv]

variable [FiniteDimensional ℝ E]

/-- Helper: the dimension of `StrongDual ℝ E` does not exceed `Module.finrank ℝ E`. -/
private lemma finrank_strongDual_le :
    Module.finrank ℝ (StrongDual ℝ E) ≤ Module.finrank ℝ E := by
  let b := Module.finBasis ℝ E
  let L : StrongDual ℝ E →ₗ[ℝ] (Fin (Module.finrank ℝ E) → ℝ) :=
    { toFun := fun f i ↦ f (b i)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hL_inj : Injective L := fun f g hfg ↦
    ContinuousLinearMap.ext (LinearMap.congr_fun (b.ext fun i ↦ congrFun hfg i))
  calc Module.finrank ℝ (StrongDual ℝ E)
      ≤ Module.finrank ℝ (Fin (Module.finrank ℝ E) → ℝ) :=
        LinearMap.finrank_le_finrank_of_injective hL_inj
    _ = Module.finrank ℝ E := Module.finrank_fin_fun ℝ

/-- Carathéodory-type reduction on `StrongDual ℝ E × ℝ` using a strict Slater point `x₀`:
any finite positive combination from `I_star` realizing `(ξ, ≤ μ)` can be pruned to at most
`Module.finrank ℝ E` elements of `I_star`. -/
private theorem exists_finset_card_le_finrank_of_slater
    {I_star : Set (StrongDual ℝ E × ℝ)} {x₀ : E} (hstrict : ∀ p ∈ I_star, p.1 x₀ < p.2)
    {ξ : StrongDual ℝ E} {μ : ℝ} {S₀ : Finset (StrongDual ℝ E × ℝ)}
    {w₀ : StrongDual ℝ E × ℝ → ℝ} (hS₀ : ∀ p ∈ S₀, p ∈ I_star) (hw₀ : ∀ p ∈ S₀, 0 < w₀ p)
    (hξ₀ : ∑ p ∈ S₀, w₀ p • p.1 = ξ) (hμ₀ : ∑ p ∈ S₀, w₀ p * p.2 ≤ μ) :
    ∃ (S : Finset (StrongDual ℝ E × ℝ)) (w : StrongDual ℝ E × ℝ → ℝ),
      (∀ p ∈ S, p ∈ I_star) ∧ (∀ p ∈ S, 0 < w p) ∧ S.card ≤ Module.finrank ℝ E ∧
      ∑ p ∈ S, w p • p.1 = ξ ∧ ∑ p ∈ S, w p * p.2 ≤ μ := by
  classical
  suffices ∀ n : ℕ, ∀ (S : Finset (StrongDual ℝ E × ℝ)) (w : StrongDual ℝ E × ℝ → ℝ),
      (∀ p ∈ S, p ∈ I_star) → (∀ p ∈ S, 0 < w p) → S.card = n →
      ∑ p ∈ S, w p • p.1 = ξ → ∑ p ∈ S, w p * p.2 ≤ μ →
      ∃ (S' : Finset (StrongDual ℝ E × ℝ)) (w' : StrongDual ℝ E × ℝ → ℝ),
        (∀ p ∈ S', p ∈ I_star) ∧ (∀ p ∈ S', 0 < w' p) ∧ S'.card ≤ Module.finrank ℝ E ∧
        ∑ p ∈ S', w' p • p.1 = ξ ∧ ∑ p ∈ S', w' p * p.2 ≤ μ from
    this S₀.card S₀ w₀ hS₀ hw₀ rfl hξ₀ hμ₀
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro S w hS hw hcard hξ hμ
    by_cases hle : S.card ≤ Module.finrank ℝ E
    · exact ⟨S, w, hS, hw, hle, hξ, hμ⟩
    · push Not at hle
      have hnot_li : ¬ LinearIndependent ℝ (fun q : S ↦ q.1.1) := fun hli ↦ by
        have h1 := hli.fintype_card_le_finrank
        rw [Fintype.card_coe] at h1
        exact absurd (h1.trans finrank_strongDual_le) (not_le.mpr hle)
      obtain ⟨g₀, hg₀_sum, ⟨q₀, hq₀_ne⟩⟩ := Fintype.not_linearIndependent_iff.mp hnot_li
      obtain ⟨g, hg_sum, hg_cost, hq₀_g⟩ :
          ∃ g : S → ℝ, (∑ q : S, g q • q.1.1 = 0) ∧
            (∑ q : S, g q * q.1.2 ≤ 0) ∧ g q₀ ≠ 0 := by
        by_cases hc : ∑ q : S, g₀ q * q.1.2 ≤ 0
        · exact ⟨g₀, hg₀_sum, hc, hq₀_ne⟩
        · push Not at hc
          refine ⟨-g₀, ?_, ?_, neg_ne_zero.mpr hq₀_ne⟩
          · simpa [neg_smul, Finset.sum_neg_distrib] using congrArg Neg.neg hg₀_sum
          · simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, Right.neg_nonpos_iff]
            exact hc.le
      have ⟨q₁, hq₁_neg⟩ : ∃ q₁ : S, g q₁ < 0 := by
        by_contra hnone
        push Not at hnone
        have hq₀_pos : 0 < g q₀ := lt_of_le_of_ne (hnone q₀) (Ne.symm hq₀_g)
        have heval : ∑ q : S, g q * q.1.1 x₀ = 0 := by
          have h0 := congrArg (fun f : StrongDual ℝ E ↦ f x₀) hg_sum
          simpa [sum_apply, smul_eq_mul] using h0
        have hlt_sum : ∑ q : S, g q * q.1.1 x₀ < ∑ q : S, g q * q.1.2 := by
          refine Finset.sum_lt_sum (fun q _ ↦ mul_le_mul_of_nonneg_left
            (hstrict q.1 (hS q.1 q.2)).le (hnone q)) ⟨q₀, Finset.mem_univ q₀,
              mul_lt_mul_of_pos_left (hstrict q₀.1 (hS q₀.1 q₀.2)) hq₀_pos⟩
        linarith
      let Sneg : Finset S := Finset.univ.filter fun q : S ↦ g q < 0
      obtain ⟨qStar, hqStar_mem, hqStar_min⟩ := Sneg.exists_min_image
        (fun q : S ↦ w q.1 / (-g q)) ⟨q₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq₁_neg⟩⟩
      have hgStar_neg : g qStar < 0 := (Finset.mem_filter.mp hqStar_mem).2
      have hngStar_pos : 0 < -g qStar := neg_pos.mpr hgStar_neg
      let t : ℝ := w qStar.1 / (-g qStar)
      have ht_pos : 0 < t := div_pos (hw qStar.1 qStar.2) hngStar_pos
      let w' : StrongDual ℝ E × ℝ → ℝ :=
        fun p ↦ if hp : p ∈ S then w p + t * g ⟨p, hp⟩ else 0
      have hw'_nonneg : ∀ p ∈ S, 0 ≤ w' p := fun p hp ↦ by
        change 0 ≤ if hp' : p ∈ S then w p + t * g ⟨p, hp'⟩ else 0
        rw [dite_eq_left hp]
        by_cases hgp : g ⟨p, hp⟩ < 0
        · have hmin : t ≤ w p / (-g ⟨p, hp⟩) :=
            hqStar_min ⟨p, hp⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgp⟩)
          have hmul : t * (-g ⟨p, hp⟩) ≤ w p := (le_div_iff₀ (neg_pos.mpr hgp)).mp hmin
          linarith
        · push Not at hgp
          linarith [mul_nonneg ht_pos.le hgp, hw p hp]
      let S' : Finset (StrongDual ℝ E × ℝ) := S.filter fun p ↦ w' p ≠ 0
      have hS'_sub : S' ⊆ S := Finset.filter_subset _ S
      have hqStar_zero : w' qStar.1 = 0 := by
        change (if hp : qStar.1 ∈ S then w qStar.1 + t * g ⟨qStar.1, hp⟩ else 0) = 0
        rw [dite_eq_left qStar.2]
        have hmul : t * (-g qStar) = w qStar.1 := div_mul_cancel₀ _ hngStar_pos.ne'
        linarith
      have hqStar_notMem : qStar.1 ∉ S' := by
        simp [S', hqStar_zero]
      have hcard_lt : S'.card < n := by
        rw [← hcard]
        exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨hS'_sub, fun heq ↦ hqStar_notMem (by rw [heq]; exact qStar.2)⟩)
      have hw'_pos : ∀ p ∈ S', 0 < w' p := fun p hp ↦ by
        obtain ⟨hpS, hpne⟩ := Finset.mem_filter.mp hp
        exact lt_of_le_of_ne (hw'_nonneg p hpS) (Ne.symm hpne)
      have hξ' : ∑ p ∈ S', w' p • p.1 = ξ := by
        rw [Finset.sum_subset hS'_sub (fun p hpS hpS' ↦ by
          have hw0 : w' p = 0 := by simpa [S', hpS] using hpS'
          simp [hw0])]
        have hsplit : (∑ p ∈ S, w' p • p.1) =
            (∑ p ∈ S, w p • p.1) + t • (∑ q : S, g q • q.1.1) := by
          rw [Finset.smul_sum, ← Finset.sum_coe_sort S (fun p ↦ w' p • p.1),
            ← Finset.sum_coe_sort S (fun p ↦ w p • p.1), ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          change (if hp : q.1 ∈ S then w q.1 + t * g ⟨q.1, hp⟩ else 0) • q.1.1 = _
          rw [dite_eq_left q.2, add_smul, smul_smul]
        rw [hsplit, hξ, hg_sum, smul_zero, add_zero]
      have hμ' : ∑ p ∈ S', w' p * p.2 ≤ μ := by
        rw [Finset.sum_subset hS'_sub (fun p hpS hpS' ↦ by
          have hw0 : w' p = 0 := by simpa [S', hpS] using hpS'
          simp [hw0])]
        have hsplit : (∑ p ∈ S, w' p * p.2) =
            (∑ p ∈ S, w p * p.2) + t * (∑ q : S, g q * q.1.2) := by
          rw [Finset.mul_sum, ← Finset.sum_coe_sort S (fun p ↦ w' p * p.2),
            ← Finset.sum_coe_sort S (fun p ↦ w p * p.2), ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          change (if hp : q.1 ∈ S then w q.1 + t * g ⟨q.1, hp⟩ else 0) * q.1.2 = _
          rw [dite_eq_left q.2]
          ring
        rw [hsplit]
        linarith [mul_nonpos_of_nonneg_of_nonpos ht_pos.le hg_cost]
      exact ih S'.card hcard_lt S' w' (fun p hp ↦ hS p (hS'_sub hp)) hw'_pos rfl hξ' hμ'

/-- **Conic linear inequality representation for nonempty compact systems**: if `I_star` is a
nonempty compact subset of `StrongDual ℝ E × ℝ` avoiding `(0, 0)` on a finite-dimensional real
normed space `E` and `B = {x : E | ∀ p ∈ I_star, p.1 x ≤ p.2}` has nonempty interior, then any
continuous linear inequality `ξ x ≤ μ` (`ξ : StrongDual ℝ E`, `μ : ℝ`) holds on `B` if and only if
it is dominated by a nonnegative combination of at most `Module.finrank ℝ E` members of `I_star`. -/
theorem valid_linear_ineq_of_compact_system_iff_of_nonempty
    {I_star : Set (StrongDual ℝ E × ℝ)} (hI_ne : I_star.Nonempty) (hI_comp : IsCompact I_star)
    (hI_zero : (0, 0) ∉ I_star)
    (hB_int : (interior {x : E | ∀ p ∈ I_star, p.1 x ≤ p.2}).Nonempty)
    {ξ : StrongDual ℝ E} {μ : ℝ} :
    (∀ x ∈ {x : E | ∀ p ∈ I_star, p.1 x ≤ p.2}, ξ x ≤ μ) ↔
      ∃ (p : Fin (Module.finrank ℝ E) → StrongDual ℝ E × ℝ)
        (lam : Fin (Module.finrank ℝ E) → ℝ),
        (∀ i, p i ∈ I_star) ∧ (∀ i, 0 ≤ lam i) ∧
        ξ = ∑ i, lam i • (p i).1 ∧ ∑ i, lam i * (p i).2 ≤ μ := by
  classical
  constructor
  · intro hvalid
    obtain ⟨x₀, hx₀⟩ := hB_int
    have hstrict : ∀ p ∈ I_star, p.1 x₀ < p.2 :=
      fun p hp ↦ apply_lt_snd_of_mem_interior hI_zero hx₀ hp
    let K : Set (StrongDual ℝ E × ℝ) := insert ((0 : StrongDual ℝ E), (1 : ℝ)) I_star
    have hK_comp : IsCompact K := hI_comp.insert _
    let Φ : (StrongDual ℝ E × ℝ) →L[ℝ] ℝ :=
      ((ContinuousLinearMap.apply ℝ ℝ x₀).comp
        (ContinuousLinearMap.fst ℝ (StrongDual ℝ E) ℝ)) -
      ContinuousLinearMap.snd ℝ (StrongDual ℝ E) ℝ
    have hΦ_neg : ∀ q ∈ K, Φ q < 0 := by
      rintro q (rfl | hq)
      · simp [Φ]
      · simpa [Φ] using sub_neg.mpr (hstrict q hq)
    obtain ⟨qMax, hqMaxK, hqMax⟩ :=
      hK_comp.exists_isMaxOn ⟨(0, 1), mem_insert _ _⟩ Φ.continuous.continuousOn
    have hδ_pos : 0 < -Φ qMax := neg_pos.mpr (hΦ_neg qMax hqMaxK)
    have hcl_hull : IsClosed (PointedCone.hull ℝ K : Set (StrongDual ℝ E × ℝ)) :=
      VariationalAnalysis.isClosed_conicHull_of_isCompact_of_forall_apply_le_neg hK_comp hδ_pos
        fun q hq ↦ by simpa using (hqMax hq : Φ q ≤ Φ qMax)
    let gen : Option (StrongDual ℝ E × ℝ) → StrongDual ℝ E × ℝ :=
      fun o ↦ Option.elim o ((0 : StrongDual ℝ E), (1 : ℝ)) fun q ↦ (q.1, q.2)
    let J : Set (Option (StrongDual ℝ E × ℝ)) := insert none (some '' I_star)
    have himg : gen '' J = K := by ext ⟨f, r⟩; simp [gen, J, K]
    have hmem_wstar : (ξ, μ) ∈ VariationalAnalysis.weakStarClosureProd
        (VariationalAnalysis.indexedConicHull gen J) := by
      rw [VariationalAnalysis.mem_weakStarClosureProd_characteristicCone_iff
        (v := Prod.fst) (b := Prod.snd) (I := I_star) ⟨x₀, interior_subset hx₀⟩]
      exact fun x hx ↦ hvalid x hx
    rw [VariationalAnalysis.weakStarClosureProd_eq_closure_of_finiteDimensional,
      VariationalAnalysis.indexedConicHull_eq_pointedCone_hull, himg, hcl_hull.closure_eq]
      at hmem_wstar
    obtain ⟨c, hcsupp, hc0, hcsum⟩ := PointedCone.mem_hull_set.mp hmem_wstar
    let S₀ : Finset (StrongDual ℝ E × ℝ) := c.support.erase (0, 1)
    have hS₀_mem : ∀ q ∈ S₀, q ∈ I_star := fun q hq ↦ by
      obtain ⟨hq_ne, hq_supp⟩ := Finset.mem_erase.mp hq
      rcases hcsupp hq_supp with h01 | hqI
      · exact False.elim (hq_ne h01)
      · exact hqI
    have hw₀_pos : ∀ q ∈ S₀, 0 < c q := fun q hq ↦
      lt_of_le_of_ne (hc0 q) (Ne.symm (Finsupp.mem_support_iff.mp (Finset.mem_erase.mp hq).2))
    have hξ₀ : ∑ q ∈ S₀, c q • q.1 = ξ := by
      have h1 := congrArg Prod.fst hcsum
      simp only [Finsupp.sum, Prod.fst_sum, Prod.smul_fst] at h1
      rw [← h1]
      refine Finset.sum_subset (Finset.erase_subset _ _) fun q hq hqnot ↦ ?_
      have hq01 : q = ((0 : StrongDual ℝ E), (1 : ℝ)) := by
        by_contra hne
        exact hqnot (Finset.mem_erase.mpr ⟨hne, hq⟩)
      simp [hq01]
    have hμ₀ : ∑ q ∈ S₀, c q * q.2 ≤ μ := by
      have h2 := congrArg Prod.snd hcsum
      simp only [Finsupp.sum, Prod.snd_sum, Prod.smul_snd, smul_eq_mul] at h2
      rw [← h2]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
        fun q hq hqnot ↦ by
          have hq01 : q = ((0 : StrongDual ℝ E), (1 : ℝ)) := by
            by_contra hne
            exact hqnot (Finset.mem_erase.mpr ⟨hne, hq⟩)
          simpa [hq01] using hc0 _
    obtain ⟨S, w, hS, hw, hcard, hξ_eq, hμ_le⟩ :=
      exists_finset_card_le_finrank_of_slater hstrict hS₀_mem hw₀_pos hξ₀ hμ₀
    have hcard_fin : Fintype.card S ≤ Fintype.card (Fin (Module.finrank ℝ E)) := by
      simpa [Fintype.card_coe, Fintype.card_fin] using hcard
    obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le hcard_fin
    obtain ⟨p₀, hp₀⟩ := hI_ne
    let p : Fin (Module.finrank ℝ E) → StrongDual ℝ E × ℝ :=
      extend emb (fun q : S ↦ q.1) (fun _ ↦ p₀)
    let lam : Fin (Module.finrank ℝ E) → ℝ :=
      extend emb (fun q : S ↦ w q.1) 0
    refine ⟨p, lam, fun i ↦ ?_, fun i ↦ ?_, ?_, ?_⟩
    · dsimp only [p]
      by_cases hi : ∃ q : S, emb q = i
      · obtain ⟨q, rfl⟩ := hi
        rw [emb.injective.extend_apply]
        exact hS q.1 q.2
      · rw [extend_apply' _ _ _ hi]
        exact hp₀
    · dsimp only [lam]
      by_cases hi : ∃ q : S, emb q = i
      · obtain ⟨q, rfl⟩ := hi
        rw [emb.injective.extend_apply]
        exact (hw q.1 q.2).le
      · rw [extend_apply' _ _ _ hi]
        exact le_rfl
    · rw [← hξ_eq, ← Finset.sum_coe_sort S (fun q ↦ w q • q.1)]
      exact Fintype.sum_of_injective emb emb.injective (fun q : S ↦ w q.1 • q.1.1)
        (fun i ↦ lam i • (p i).1)
        (fun i hi ↦ by simp only [lam, extend_apply' _ _ _ hi, Pi.zero_apply, zero_smul])
        (fun q ↦ by simp only [lam, p, emb.injective.extend_apply])
    · have hsum_eq : ∑ i, lam i * (p i).2 = ∑ q : S, w q.1 * q.1.2 :=
        (Fintype.sum_of_injective emb emb.injective (fun q : S ↦ w q.1 * q.1.2)
          (fun i ↦ lam i * (p i).2)
          (fun i hi ↦ by simp only [lam, extend_apply' _ _ _ hi, Pi.zero_apply, zero_mul])
          (fun q ↦ by simp only [lam, p, emb.injective.extend_apply])).symm
      rw [hsum_eq, Finset.sum_coe_sort S (fun q ↦ w q * q.2)]
      exact hμ_le
  · rintro ⟨p, lam, hp, hlam, rfl, hμ_le⟩ x hx
    rw [sum_apply]
    refine (Finset.sum_le_sum fun i _ ↦ ?_).trans hμ_le
    simpa [smul_eq_mul] using mul_le_mul_of_nonneg_left (hx (p i) (hp i)) (hlam i)

/-- **Conic linear inequality representation for compact systems**: if `I_star` is a compact subset
of `StrongDual ℝ E × ℝ` avoiding `(0, 0)` on a finite-dimensional real normed space `E` and
`B = {x : E | ∀ p ∈ I_star, p.1 x ≤ p.2}` has nonempty interior, then a closed half-space
`{x : E | ξ x ≤ μ}` (`ξ ≠ 0`) contains `B` if and only if `(ξ, μ)` is dominated by a nonnegative
combination of at most `Module.finrank ℝ E` elements of `I_star`. -/
theorem valid_linear_ineq_of_compact_system_iff
    {I_star : Set (StrongDual ℝ E × ℝ)} (hI_comp : IsCompact I_star) (hI_zero : (0, 0) ∉ I_star)
    (hB_int : (interior {x : E | ∀ p ∈ I_star, p.1 x ≤ p.2}).Nonempty)
    {ξ : StrongDual ℝ E} (hξ : ξ ≠ 0) {μ : ℝ} :
    (∀ x ∈ {x : E | ∀ p ∈ I_star, p.1 x ≤ p.2}, ξ x ≤ μ) ↔
      ∃ (p : Fin (Module.finrank ℝ E) → StrongDual ℝ E × ℝ)
        (lam : Fin (Module.finrank ℝ E) → ℝ),
        (∀ i, p i ∈ I_star) ∧ (∀ i, 0 ≤ lam i) ∧
        ξ = ∑ i, lam i • (p i).1 ∧ ∑ i, lam i * (p i).2 ≤ μ := by
  rcases I_star.eq_empty_or_nonempty with rfl | hI_ne
  · have ⟨v, hv⟩ : ∃ v : E, ξ v ≠ 0 := by
      by_contra h
      push Not at h
      exact hξ (ContinuousLinearMap.ext h)
    have hv_ne : v ≠ 0 := fun hv0 ↦ hv (by simp [hv0])
    have hpos : 0 < Module.finrank ℝ E :=
      have : Nontrivial E := ⟨⟨v, 0, hv_ne⟩⟩
      Module.finrank_pos
    constructor
    · intro hvalid
      have ⟨u, hu⟩ : ∃ u : E, 0 < ξ u := by
        rcases lt_or_gt_of_ne hv with hlt | hgt
        · exact ⟨-v, by simpa using neg_pos.mpr hlt⟩
        · exact ⟨v, hgt⟩
      have hle := hvalid (((|μ| + 1) / ξ u) • u) (by simp)
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hu.ne'] at hle
      linarith [le_abs_self μ]
    · rintro ⟨p, _, hp, _, _, _⟩
      exact False.elim (hp ⟨0, hpos⟩)
  · exact valid_linear_ineq_of_compact_system_iff_of_nonempty hI_ne hI_comp hI_zero hB_int

end CompactLinearSystem

end Convex

namespace InnerProductSpace

section CompactInnerSystem

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Inner-product conic linear inequality representation for nonempty compact systems**: for a
nonempty compact set `I_star ⊆ E × ℝ` avoiding `(0, 0)` whose feasible locus
`B = {x : E | ∀ p ∈ I_star, ⟪p.1, x⟫_ℝ ≤ p.2}` has nonempty interior, `⟪x_bar, x⟫_ℝ ≤ μ` holds for
all `x ∈ B` if and only if `x_bar` is a nonnegative combination of at most `Module.finrank ℝ E`
vectors from `I_star` with weighted right-hand side at most `μ`. -/
theorem valid_linear_ineq_of_compact_system_iff_of_nonempty
    {I_star : Set (E × ℝ)} (hI_ne : I_star.Nonempty) (hI_comp : IsCompact I_star)
    (hI_zero : (0, 0) ∉ I_star)
    (hB_int : (interior {x : E | ∀ p ∈ I_star, ⟪p.1, x⟫_ℝ ≤ p.2}).Nonempty)
    {x_bar : E} {μ : ℝ} :
    (∀ x ∈ {x : E | ∀ p ∈ I_star, ⟪p.1, x⟫_ℝ ≤ p.2}, ⟪x_bar, x⟫_ℝ ≤ μ) ↔
      ∃ (p : Fin (Module.finrank ℝ E) → E × ℝ) (lam : Fin (Module.finrank ℝ E) → ℝ),
        (∀ i, p i ∈ I_star) ∧ (∀ i, 0 ≤ lam i) ∧
        x_bar = ∑ i, lam i • (p i).1 ∧ ∑ i, lam i * (p i).2 ≤ μ := by
  let D := InnerProductSpace.toDual ℝ E
  let φ : E × ℝ → StrongDual ℝ E × ℝ := Prod.map D id
  have hφ_cont : Continuous φ := D.continuous.prodMap continuous_id
  let J_star : Set (StrongDual ℝ E × ℝ) := φ '' I_star
  have hJ_ne : J_star.Nonempty := hI_ne.image φ
  have hJ_comp : IsCompact J_star := hI_comp.image hφ_cont
  have hJ_zero : ((0 : StrongDual ℝ E), (0 : ℝ)) ∉ J_star := by
    rintro ⟨⟨y, r⟩, hyr, heq⟩
    simp only [φ, Prod.map_apply, id_eq] at heq
    obtain ⟨h1, rfl⟩ := Prod.mk.inj heq
    have hy0 : y = 0 := D.injective (by simpa [D] using h1)
    exact hI_zero (hy0 ▸ hyr)
  have hB_eq : {x : E | ∀ q ∈ J_star, q.1 x ≤ q.2} =
      {x : E | ∀ p ∈ I_star, ⟪p.1, x⟫_ℝ ≤ p.2} := by
    ext x
    simp only [Set.mem_ofPred_eq, J_star, mem_image, Prod.exists, φ, Prod.map_apply, id_eq, D]
    constructor
    · intro hx p hp
      exact hx (D p.1, p.2) ⟨p.1, p.2, hp, rfl⟩
    · rintro hx _ ⟨a, b, hab, rfl⟩
      exact hx (a, b) hab
  have hiff := Convex.valid_linear_ineq_of_compact_system_iff_of_nonempty hJ_ne hJ_comp hJ_zero
    (hB_eq.symm ▸ hB_int) (ξ := D x_bar) (μ := μ)
  rw [hB_eq] at hiff
  simp only [D, InnerProductSpace.toDual_apply_apply] at hiff
  rw [hiff]
  constructor
  · rintro ⟨q, lam, hq, hlam, hsum, hcost⟩
    choose p hpI hpq using hq
    refine ⟨p, lam, hpI, hlam, ?_, ?_⟩
    · apply (InnerProductSpace.toDual ℝ E).injective
      rw [map_sum]
      refine hsum.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
      have hfst := congrArg Prod.fst (hpq i)
      simp only [φ, Prod.map_fst] at hfst
      rw [← hfst, map_smul]
    · refine (le_of_eq ?_).trans hcost
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hsnd := congrArg Prod.snd (hpq i)
      simp only [φ, Prod.map_snd, id_eq] at hsnd
      rw [hsnd]
  · rintro ⟨p, lam, hp, hlam, rfl, hcost⟩
    refine ⟨fun i ↦ φ (p i), lam, fun i ↦ ⟨p i, hp i, rfl⟩, hlam, ?_, ?_⟩
    · simp [φ, D, map_sum, map_smul]
    · simpa [φ] using hcost

/-- **Inner-product conic linear inequality representation for compact systems**: for a compact set
`I_star ⊆ E × ℝ` avoiding `(0, 0)` whose feasible locus
`B = {x : E | ∀ p ∈ I_star, ⟪p.1, x⟫_ℝ ≤ p.2}` has nonempty interior, a closed half-space
`{x : E | ⟪x_bar, x⟫_ℝ ≤ μ}` (`x_bar ≠ 0`) contains `B` if and only if `x_bar` is a nonnegative
combination of at most `Module.finrank ℝ E` vectors from `I_star` with weighted right-hand side at
most `μ`. -/
theorem valid_linear_ineq_of_compact_system_iff
    {I_star : Set (E × ℝ)} (hI_comp : IsCompact I_star) (hI_zero : (0, 0) ∉ I_star)
    (hB_int : (interior {x : E | ∀ p ∈ I_star, ⟪p.1, x⟫_ℝ ≤ p.2}).Nonempty)
    {x_bar : E} (hx_bar : x_bar ≠ 0) {μ : ℝ} :
    (∀ x ∈ {x : E | ∀ p ∈ I_star, ⟪p.1, x⟫_ℝ ≤ p.2}, ⟪x_bar, x⟫_ℝ ≤ μ) ↔
      ∃ (p : Fin (Module.finrank ℝ E) → E × ℝ) (lam : Fin (Module.finrank ℝ E) → ℝ),
        (∀ i, p i ∈ I_star) ∧ (∀ i, 0 ≤ lam i) ∧
        x_bar = ∑ i, lam i • (p i).1 ∧ ∑ i, lam i * (p i).2 ≤ μ := by
  rcases I_star.eq_empty_or_nonempty with rfl | hI_ne
  · have hpos : 0 < Module.finrank ℝ E :=
      have : Nontrivial E := ⟨⟨x_bar, 0, hx_bar⟩⟩
      Module.finrank_pos
    have hnorm_pos : 0 < ⟪x_bar, x_bar⟫_ℝ := real_inner_self_pos.mpr hx_bar
    constructor
    · intro hvalid
      have hle := hvalid (((|μ| + 1) / ⟪x_bar, x_bar⟫_ℝ) • x_bar) (by simp)
      rw [real_inner_smul_right, div_mul_cancel₀ _ hnorm_pos.ne'] at hle
      linarith [le_abs_self μ]
    · rintro ⟨p, _, hp, _, _, _⟩
      exact False.elim (hp ⟨0, hpos⟩)
  · exact valid_linear_ineq_of_compact_system_iff_of_nonempty hI_ne hI_comp hI_zero hB_int

end CompactInnerSystem

end InnerProductSpace

/-! ### Section 2: Exposed Rays and Exposed-Ray Generation of Salient Cones -/

namespace PointedCone

section ExposedRayDefs

variable {E : Type*} [AddCommMonoid E] [TopologicalSpace E] [Module ℝ E]

/-- A vector `v` generates an *exposed ray* of `P ⊆ E` if `v ≠ 0`, `v ∈ P`, and the closed ray
`{x : E | ∃ t : ℝ, 0 ≤ t ∧ x = t • v}` is an exposed subset of `P`. -/
def IsExposedRay (P : Set E) (v : E) : Prop :=
  v ≠ 0 ∧ v ∈ P ∧ IsExposed ℝ P {x | ∃ t : ℝ, 0 ≤ t ∧ x = t • v}

/-- Definitional unfolding of `PointedCone.IsExposedRay`. -/
theorem isExposedRay_def {P : Set E} {v : E} :
    PointedCone.IsExposedRay P v ↔
      v ≠ 0 ∧ v ∈ P ∧ IsExposed ℝ P {x | ∃ t : ℝ, 0 ≤ t ∧ x = t • v} := Iff.rfl

/-- Membership characterization for `PointedCone.IsExposedRay`. -/
@[simp, grind =]
theorem isExposedRay_iff {P : Set E} {v : E} :
    PointedCone.IsExposedRay P v ↔
      v ≠ 0 ∧ v ∈ P ∧ IsExposed ℝ P {x | ∃ t : ℝ, 0 ≤ t ∧ x = t • v} := Iff.rfl

theorem IsExposedRay.ne_zero {P : Set E} {v : E} (h : PointedCone.IsExposedRay P v) : v ≠ 0 :=
  h.1

theorem IsExposedRay.mem {P : Set E} {v : E} (h : PointedCone.IsExposedRay P v) : v ∈ P :=
  h.2.1

theorem IsExposedRay.isExposed {P : Set E} {v : E} (h : PointedCone.IsExposedRay P v) :
    IsExposed ℝ P {x | ∃ t : ℝ, 0 ≤ t ∧ x = t • v} :=
  h.2.2

/-- Scaling an exposed-ray generator by a positive scalar `c > 0` preserves `IsExposedRay`
whenever `c • v ∈ P`. -/
theorem IsExposedRay.smul {P : Set E} {v : E} (h : PointedCone.IsExposedRay P v)
    {c : ℝ} (hc : 0 < c) (hcv : c • v ∈ P) : PointedCone.IsExposedRay P (c • v) := by
  have hray : {x : E | ∃ t : ℝ, 0 ≤ t ∧ x = t • (c • v)} =
      {x : E | ∃ t : ℝ, 0 ≤ t ∧ x = t • v} := by
    ext x
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨t * c, mul_nonneg ht hc.le, (mul_smul t c v).symm⟩
    · rintro ⟨t, ht, rfl⟩
      refine ⟨t * c⁻¹, mul_nonneg ht (inv_nonneg.mpr hc.le), ?_⟩
      rw [smul_smul, mul_assoc, inv_mul_cancel₀ hc.ne', mul_one]
  refine ⟨fun h0 ↦ ?_, hcv, hray ▸ h.isExposed⟩
  have hv0 : v = 0 := by
    have := congrArg (c⁻¹ • ·) h0
    simpa [inv_smul_smul₀ hc.ne'] using this
  exact h.ne_zero hv0

end ExposedRayDefs

section ExposedRayDual

variable {E : Type*} [AddCommGroup E] [TopologicalSpace E] [Module ℝ E]

/-- On any subset `P ⊆ E` closed under nonnegative scalar multiplication, `v` generates an exposed
ray of `P` if and only if `v ≠ 0`, `v ∈ P`, and there exists `ℓ : StrongDual ℝ E` nonpositive on `P`
whose zero locus in `P` is the ray `{t • v | 0 ≤ t}`. -/
theorem isExposedRay_iff_exists_strongDual {P : Set E}
    (hcone : ∀ x ∈ P, ∀ t : ℝ, 0 ≤ t → t • x ∈ P) {v : E} :
    PointedCone.IsExposedRay P v ↔
      v ≠ 0 ∧ v ∈ P ∧ ∃ ℓ : StrongDual ℝ E, (∀ x ∈ P, ℓ x ≤ 0) ∧
        ∀ x ∈ P, (ℓ x = 0 ↔ ∃ t : ℝ, 0 ≤ t ∧ x = t • v) := by
  constructor
  · rintro ⟨hv0, hvP, hexp⟩
    obtain ⟨ℓ, hℓ⟩ := hexp ⟨v, 1, zero_le_one, (one_smul ℝ v).symm⟩
    have h0_mem : (0 : E) ∈ {x ∈ P | ∀ y ∈ P, ℓ y ≤ ℓ x} :=
      hℓ ▸ ⟨0, le_rfl, (zero_smul ℝ v).symm⟩
    have hnonpos : ∀ y ∈ P, ℓ y ≤ 0 := fun y hy ↦ by simpa using h0_mem.2 y hy
    refine ⟨hv0, hvP, ℓ, hnonpos, fun x hxP ↦ ⟨fun hx0 ↦ ?_, fun hray ↦ ?_⟩⟩
    · have hx_exp : x ∈ {z ∈ P | ∀ y ∈ P, ℓ y ≤ ℓ z} :=
        ⟨hxP, fun y hy ↦ by rw [hx0]; exact hnonpos y hy⟩
      rwa [← hℓ] at hx_exp
    · have hx_exp : x ∈ {z ∈ P | ∀ y ∈ P, ℓ y ≤ ℓ z} := hℓ ▸ hray
      exact le_antisymm (hnonpos x hxP) (by simpa using hx_exp.2 0 h0_mem.1)
  · rintro ⟨hv0, hvP, ℓ, hnonpos, hzero⟩
    have h0P : (0 : E) ∈ P := by simpa using hcone v hvP 0 le_rfl
    refine ⟨hv0, hvP, fun _ ↦ ⟨ℓ, Subset.antisymm ?_ ?_⟩⟩
    · rintro x ⟨t, ht, rfl⟩
      have htvP : t • v ∈ P := hcone v hvP t ht
      have h0 : ℓ (t • v) = 0 := (hzero (t • v) htvP).mpr ⟨t, ht, rfl⟩
      exact ⟨htvP, fun y hy ↦ by rw [h0]; exact hnonpos y hy⟩
    · rintro x ⟨hxP, hmax⟩
      have hx0 : ℓ x = 0 := le_antisymm (hnonpos x hxP) (by simpa using hmax 0 h0P)
      exact (hzero x hxP).mp hx0

/-- Dual characterization of `PointedCone.IsExposedRay` on a `PointedCone ℝ E`. -/
theorem isExposedRay_coe_iff_exists_strongDual (C : PointedCone ℝ E) {v : E} :
    PointedCone.IsExposedRay (C : Set E) v ↔
      v ≠ 0 ∧ v ∈ C ∧ ∃ ℓ : StrongDual ℝ E, (∀ x ∈ C, ℓ x ≤ 0) ∧
        ∀ x ∈ C, (ℓ x = 0 ↔ ∃ t : ℝ, 0 ≤ t ∧ x = t • v) :=
  isExposedRay_iff_exists_strongDual fun _ hx _ ht ↦ C.smul_mem ht hx

end ExposedRayDual

section ExposedRayInner

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Inner-product characterization of `PointedCone.IsExposedRay` on any subset `P ⊆ E` closed under
nonnegative scalar multiplication. -/
theorem isExposedRay_iff_exists_inner {P : Set E}
    (hcone : ∀ x ∈ P, ∀ t : ℝ, 0 ≤ t → t • x ∈ P) {v : E} :
    PointedCone.IsExposedRay P v ↔
      v ≠ 0 ∧ v ∈ P ∧ ∃ w : E, (∀ x ∈ P, ⟪w, x⟫_ℝ ≤ 0) ∧
        ∀ x ∈ P, (⟪w, x⟫_ℝ = 0 ↔ ∃ t : ℝ, 0 ≤ t ∧ x = t • v) := by
  rw [isExposedRay_iff_exists_strongDual hcone]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨ℓ, hnonpos, hzero⟩
    refine ⟨(InnerProductSpace.toDual ℝ E).symm ℓ, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · simpa using hnonpos x hx
    · simpa using hzero x hx
  · rintro ⟨w, hnonpos, hzero⟩
    refine ⟨InnerProductSpace.toDual ℝ E w, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · simpa using hnonpos x hx
    · simpa using hzero x hx

/-- Inner-product characterization of `PointedCone.IsExposedRay` on a `PointedCone ℝ E`. -/
theorem isExposedRay_coe_iff_exists_inner (C : PointedCone ℝ E) {v : E} :
    PointedCone.IsExposedRay (C : Set E) v ↔
      v ≠ 0 ∧ v ∈ C ∧ ∃ w : E, (∀ x ∈ C, ⟪w, x⟫_ℝ ≤ 0) ∧
        ∀ x ∈ C, (⟪w, x⟫_ℝ = 0 ↔ ∃ t : ℝ, 0 ≤ t ∧ x = t • v) :=
  isExposedRay_iff_exists_inner fun _ hx _ ht ↦ C.smul_mem ht hx

end ExposedRayInner

section ExposedRayGeneration

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- If `S` is compact in a finite-dimensional real normed space and `0 ∉ convexHull ℝ S`, then
`PointedCone.hull ℝ S` is salient. -/
theorem salient_hull_of_isCompact_of_zero_notMem_convexHull
    {S : Set E} (hS : IsCompact S) (h0 : (0 : E) ∉ convexHull ℝ S) :
    ∀ x ∈ PointedCone.hull ℝ S, -x ∈ PointedCone.hull ℝ S → x = 0 := by
  obtain ⟨f, u, hlt, hgt⟩ :=
    geometric_hahn_banach_closed_point (convex_convexHull ℝ S) hS.convexHull.isClosed h0
  rw [map_zero] at hgt
  let g : StrongDual ℝ E := -f
  have hg_pos : ∀ x ∈ S, 0 < g x := fun x hx ↦ by
    have hfx := hlt x (subset_convexHull ℝ S hx)
    change 0 < -f x
    linarith
  have hnonneg : ∀ z ∈ PointedCone.hull ℝ S, 0 ≤ g z ∧ (g z = 0 → z = 0) := by
    intro z hz
    obtain ⟨c, hcsupp, hc0, rfl⟩ := PointedCone.mem_hull_set.mp hz
    have hterm : ∀ y ∈ c.support, 0 ≤ c y * g y := fun y hy ↦
      mul_nonneg (hc0 y) (hg_pos y (hcsupp hy)).le
    have hsum_eq : g (c.sum fun y r ↦ r • y) = ∑ y ∈ c.support, c y * g y := by
      simp [Finsupp.sum, map_sum, smul_eq_mul]
    refine ⟨hsum_eq ▸ Finset.sum_nonneg hterm, fun hgz0 ↦ ?_⟩
    rw [hsum_eq] at hgz0
    have hall := (Finset.sum_eq_zero_iff_of_nonneg hterm).mp hgz0
    rw [Finsupp.sum]
    refine Finset.sum_eq_zero fun y hy ↦ ?_
    rcases mul_eq_zero.mp (hall y hy) with hcy | hgy
    · simp [hcy]
    · exact False.elim ((hg_pos y (hcsupp hy)).ne' hgy)
  intro x hx hnx
  have h1 := hnonneg x hx
  have h2 := hnonneg (-x) hnx
  rw [map_neg, neg_nonneg] at h2
  exact h1.2 (le_antisymm h2.1 h1.1)

/-- **Exposed-ray generation for compact generator sets**: in a finite-dimensional real normed
space `E`, if `S ⊆ E` is compact and `0 ∉ convexHull ℝ S`, then `PointedCone.hull ℝ S` equals the
closure of the pointed conical hull of the elements of `S` that generate exposed rays of
`PointedCone.hull ℝ S`. -/
theorem eq_closure_hull_exposedRayGenerators_of_isCompact
    {S : Set E} (hS : IsCompact S) (h0 : (0 : E) ∉ convexHull ℝ S) :
    (PointedCone.hull ℝ S : Set E) =
      closure (PointedCone.hull ℝ
        {v ∈ S | PointedCone.IsExposedRay (PointedCone.hull ℝ S : Set E) v} : Set E) := by
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · have hbot : (PointedCone.hull ℝ (∅ : Set E) : Set E) = {0} := by
      ext x; simp [PointedCone.hull]
    have hexp_empty :
        {v ∈ (∅ : Set E) | PointedCone.IsExposedRay (PointedCone.hull ℝ (∅ : Set E) : Set E) v} =
          ∅ := by ext x; simp
    rw [hexp_empty, hbot, isClosed_singleton.closure_eq]
  let C : PointedCone ℝ E := PointedCone.hull ℝ S
  let S_exp : Set E := {v ∈ S | PointedCone.IsExposedRay (C : Set E) v}
  have hC_closed : IsClosed (C : Set E) :=
    VariationalAnalysis.isClosed_pointedCone_hull_of_isCompact_of_zero_notMem_convexHull hS h0
  have hsub_right : closure (PointedCone.hull ℝ S_exp : Set E) ⊆ (C : Set E) :=
    closure_minimal (Submodule.span_mono (sep_subset S _)) hC_closed
  refine Subset.antisymm ?_ hsub_right
  obtain ⟨f, u, hlt, hgt⟩ :=
    geometric_hahn_banach_closed_point (convex_convexHull ℝ S) hS.convexHull.isClosed h0
  rw [map_zero] at hgt
  let g : StrongDual ℝ E := -f
  have hg_pos : ∀ x ∈ S, 0 < g x := fun x hx ↦ by
    have hfx := hlt x (subset_convexHull ℝ S hx)
    change 0 < -f x
    linarith
  let π : E → E := fun x ↦ (g x)⁻¹ • x
  have hπ_cont : ContinuousOn π S :=
    (g.continuous.continuousOn.inv₀ fun x hx ↦ (hg_pos x hx).ne').smul continuousOn_id
  let S' : Set E := π '' S
  have hS'_ne : S'.Nonempty := hSne.image π
  have hS'_comp : IsCompact S' := hS.image_of_continuousOn hπ_cont
  have hg_S' : ∀ y ∈ S', g y = 1 := by
    rintro _ ⟨x, hx, rfl⟩
    simp only [π, map_smul, smul_eq_mul, inv_mul_cancel₀ (hg_pos x hx).ne']
  have hhull_eq : PointedCone.hull ℝ S' = C := by
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨x, hx, rfl⟩
      exact C.smul_mem (inv_nonneg.mpr (hg_pos x hx).le) (PointedCone.subset_hull hx)
    · intro x hx
      have hx_eq : x = (g x) • π x := by
        simp [π, smul_inv_smul₀ (hg_pos x hx).ne']
      rw [hx_eq]
      exact (PointedCone.hull ℝ S').smul_mem (hg_pos x hx).le
        (PointedCone.subset_hull ⟨x, hx, rfl⟩)
  let B' : Set E := convexHull ℝ S'
  have hB'_conv : Convex ℝ B' := convex_convexHull ℝ S'
  have hB'_comp : IsCompact B' := hS'_comp.convexHull
  have hg_B' : ∀ b ∈ B', g b = 1 := fun b hb ↦
    convexHull_min (s := S') (t := {y : E | g y = 1}) hg_S'
      ((convex_singleton 1).linear_preimage g.toLinearMap) hb
  have hC_smul_B' : (C : Set E) = {z : E | ∃ t : ℝ, 0 ≤ t ∧ ∃ b ∈ B', z = t • b} := by
    rw [← hhull_eq]
    exact PointedCone.coe_hull_eq_setOf_smul_convexHull hS'_ne
  let K_exp : Set E := closure (PointedCone.hull ℝ S_exp : Set E)
  have hK_smul : ∀ {t : ℝ}, 0 ≤ t → ∀ {z : E}, z ∈ K_exp → t • z ∈ K_exp := by
    intro t ht z hz
    have himg : (fun w : E ↦ t • w) '' (PointedCone.hull ℝ S_exp : Set E) ⊆
        (PointedCone.hull ℝ S_exp : Set E) := by
      rintro _ ⟨w, hw, rfl⟩
      exact (PointedCone.hull ℝ S_exp).smul_mem ht hw
    exact closure_mono himg
      (image_closure_subset_closure_image (continuous_const_smul t) ⟨z, hz, rfl⟩)
  let A' : Set E := K_exp ∩ B'
  have hA'_conv : Convex ℝ A' := (PointedCone.hull ℝ S_exp).convex.closure.inter hB'_conv
  have hexp_sub : B'.exposedPoints ℝ ⊆ closure A' := by
    intro y hy
    have hyS' : y ∈ S' :=
      extremePoints_convexHull_subset (exposedPoints_subset_extremePoints hy)
    obtain ⟨v, hvS, rfl⟩ := hyS'
    obtain ⟨hyB', ℓ₀, hℓ₀⟩ := exposed_point_def.mp hy
    have hgv_pos : 0 < g v := hg_pos v hvS
    have hv_ne : v ≠ 0 := fun hv0 ↦ by simp [hv0] at hgv_pos
    have hvC : v ∈ C := PointedCone.subset_hull hvS
    have hv_ray : PointedCone.IsExposedRay (C : Set E) v := by
      rw [isExposedRay_coe_iff_exists_strongDual]
      let ℓ : StrongDual ℝ E := ℓ₀ - (ℓ₀ (π v)) • g
      have hℓ_B' : ∀ b ∈ B', ℓ b = ℓ₀ b - ℓ₀ (π v) := fun b hb ↦ by
        simp [ℓ, hg_B' b hb]
      refine ⟨hv_ne, hvC, ℓ, fun z hzC ↦ ?_, fun z hzC ↦ ⟨fun hz0 ↦ ?_, ?_⟩⟩
      · obtain ⟨t, ht, b, hb, rfl⟩ := hC_smul_B'.subset hzC
        rw [map_smul, smul_eq_mul, hℓ_B' b hb]
        exact mul_nonpos_of_nonneg_of_nonpos ht (sub_nonpos.mpr (hℓ₀ b hb).1)
      · obtain ⟨t, ht, b, hb, rfl⟩ := hC_smul_B'.subset hzC
        rw [map_smul, smul_eq_mul, hℓ_B' b hb] at hz0
        rcases mul_eq_zero.mp hz0 with rfl | hsub0
        · exact ⟨0, le_rfl, by simp⟩
        · have hb_eq : b = π v := (hℓ₀ b hb).2 (by linarith)
          refine ⟨t * (g v)⁻¹, mul_nonneg ht (inv_nonneg.mpr hgv_pos.le), ?_⟩
          rw [hb_eq]
          simp [π, smul_smul]
      · rintro ⟨t, _, rfl⟩
        have hv_eq : v = (g v) • π v := by simp [π, smul_inv_smul₀ hgv_pos.ne']
        rw [hv_eq, map_smul, map_smul, hℓ_B' (π v) hyB']
        simp
    have hπv_K : π v ∈ K_exp := subset_closure <|
      (PointedCone.hull ℝ S_exp).smul_mem (inv_nonneg.mpr hgv_pos.le)
        (PointedCone.subset_hull ⟨hvS, hv_ray⟩)
    exact subset_closure ⟨hπv_K, hyB'⟩
  have hcl_A' : closure A' = B' :=
    hB'_conv.closure_eq_of_exposedPoints_subset_closure hB'_comp hA'_conv inter_subset_right
      hexp_sub
  have hB'_sub : B' ⊆ K_exp := by
    rw [← hcl_A']
    exact closure_minimal inter_subset_left isClosed_closure
  intro z hzC
  obtain ⟨t, ht, b, hb, rfl⟩ := hC_smul_B'.subset hzC
  exact hK_smul ht (hB'_sub hb)

/-- **Exposed-ray generation of closed salient pointed cones**: in a finite-dimensional real normed
space `E`, every closed salient pointed cone `C` equals the closure of the pointed conical hull of
its exposed-ray generators. -/
theorem eq_closure_hull_exposedRayGenerators (C : PointedCone ℝ E)
    (hC_closed : IsClosed (C : Set E)) (hC_salient : ∀ x ∈ C, -x ∈ C → x = 0) :
    (C : Set E) =
      closure (PointedCone.hull ℝ {v ∈ (C : Set E) | PointedCone.IsExposedRay (C : Set E) v} :
        Set E) := by
  by_cases htriv : ∀ x ∈ C, x = 0
  · have hC0 : (C : Set E) = {0} :=
      Subset.antisymm (fun x hx ↦ mem_singleton_iff.mpr (htriv x hx))
        (singleton_subset_iff.mpr C.zero_mem)
    have hR0 : {v ∈ (C : Set E) | PointedCone.IsExposedRay (C : Set E) v} = ∅ := by
      ext v
      refine ⟨fun ⟨hvC, hvR⟩ ↦ hvR.ne_zero (htriv v hvC), False.elim⟩
    have hbot : (PointedCone.hull ℝ (∅ : Set E) : Set E) = {0} := by
      ext x; simp [PointedCone.hull]
    rw [hR0, hC0, hbot, isClosed_singleton.closure_eq]
  · push Not at htriv
    let R : Set E := {v ∈ (C : Set E) | PointedCone.IsExposedRay (C : Set E) v}
    let S : Set E := (C : Set E) ∩ Metric.sphere (0 : E) 1
    have hS_comp : IsCompact S := (isCompact_sphere (0 : E) 1).inter_left hC_closed
    have hhull : PointedCone.hull ℝ S = C := by
      refine le_antisymm (Submodule.span_le.mpr inter_subset_left) fun x hxC ↦ ?_
      by_cases hx0 : x = 0
      · exact hx0 ▸ (PointedCone.hull ℝ S).zero_mem
      · have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
        let u : E := ‖x‖⁻¹ • x
        have huS : u ∈ S := by
          refine ⟨C.smul_mem (inv_nonneg.mpr hnorm_pos.le) hxC, ?_⟩
          simp [u, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnorm_pos.le),
            inv_mul_cancel₀ hnorm_pos.ne']
        have hx_eq : x = ‖x‖ • u := by simp [u, smul_inv_smul₀ hnorm_pos.ne']
        rw [hx_eq]
        exact (PointedCone.hull ℝ S).smul_mem hnorm_pos.le (PointedCone.subset_hull huS)
    have h0_notMem : (0 : E) ∉ convexHull ℝ S := by
      intro h0_mem
      classical
      obtain ⟨ι, _, z, w, hzS, _, hw0, hw1, hsum0⟩ :=
        eq_pos_convex_span_of_mem_convexHull h0_mem
      have ⟨i₀⟩ : Nonempty ι := by
        by_contra hemp
        simp [not_nonempty_iff.mp hemp] at hw1
      let y : E := w i₀ • z i₀
      have hzC : ∀ i, z i ∈ C := fun i ↦ (hzS (mem_range_self i)).1
      have hyC : y ∈ C := C.smul_mem (hw0 i₀).le (hzC i₀)
      have hsplit : y + ∑ i ∈ Finset.univ.erase i₀, w i • z i = 0 := by
        simpa [y] using (Finset.add_sum_erase Finset.univ (fun i ↦ w i • z i)
          (Finset.mem_univ i₀)).trans hsum0
      have hny_eq : -y = ∑ i ∈ Finset.univ.erase i₀, w i • z i := by
        calc -y = -y + (y + ∑ i ∈ Finset.univ.erase i₀, w i • z i) := by rw [hsplit, add_zero]
          _ = ∑ i ∈ Finset.univ.erase i₀, w i • z i := neg_add_cancel_left y _
      have hnyC : -y ∈ C := by
        rw [hny_eq]
        exact Submodule.sum_mem C fun i _ ↦ C.smul_mem (hw0 i).le (hzC i)
      have hy0 : w i₀ • z i₀ = 0 := hC_salient y hyC hnyC
      have hzi0 : z i₀ = 0 := (smul_eq_zero.mp hy0).resolve_left (hw0 i₀).ne'
      have hnorm1 : ‖z i₀‖ = 1 := by
        simpa [Metric.mem_sphere] using (hzS (mem_range_self i₀)).2
      simp [hzi0] at hnorm1
    have hgen := eq_closure_hull_exposedRayGenerators_of_isCompact hS_comp h0_notMem
    rw [hhull] at hgen
    have hSR : {v ∈ S | PointedCone.IsExposedRay (C : Set E) v} ⊆ R :=
      fun v ⟨hvS, hvR⟩ ↦ ⟨hvS.1, hvR⟩
    refine Subset.antisymm ?_
      (closure_minimal (Submodule.span_le.mpr (sep_subset _ _)) hC_closed)
    exact hgen.subset.trans (closure_mono (Submodule.span_mono hSR))

end ExposedRayGeneration

end PointedCone

/-! ### Section 3: Non-Vacuity and Hypothesis-Sharpness Witnesses -/

section Witnesses

namespace Convex

/-- Active witness on `EuclideanSpace ℝ (Fin 2)` for
`InnerProductSpace.valid_linear_ineq_of_compact_system_iff`: the compact infinite inequality system
`{ (u, 1) | ‖u‖ = 1 }` cuts out the closed unit disk `Metric.closedBall 0 1` with nonempty interior,
satisfies `(0, 0) ∉ I_star`, and represents the valid inequality `⟪!₂[3, 4], x⟫_ℝ ≤ 5` using at
most `2` boundary functionals while rejecting the invalid bound `4`. -/
theorem valid_linear_ineq_unitDisk_fin2_witness :
    let E := EuclideanSpace ℝ (Fin 2)
    let I_star : Set (E × ℝ) := (fun u : E ↦ (u, (1 : ℝ))) '' Metric.sphere (0 : E) 1
    IsCompact I_star ∧ ((0 : E), (0 : ℝ)) ∉ I_star ∧
      (interior {x : E | ∀ p ∈ I_star, ⟪p.1, x⟫_ℝ ≤ p.2}).Nonempty ∧
      (∃ (p : Fin (Module.finrank ℝ E) → E × ℝ) (lam : Fin (Module.finrank ℝ E) → ℝ),
        (∀ i, p i ∈ I_star) ∧ (∀ i, 0 ≤ lam i) ∧
        !₂[(3 : ℝ), 4] = ∑ i, lam i • (p i).1 ∧ ∑ i, lam i * (p i).2 ≤ 5) ∧
      ¬ (∀ x ∈ {x : E | ∀ p ∈ I_star, ⟪p.1, x⟫_ℝ ≤ p.2}, ⟪!₂[(3 : ℝ), 4], x⟫_ℝ ≤ 4) := by
  let E := EuclideanSpace ℝ (Fin 2)
  let I_star : Set (E × ℝ) := (fun u : E ↦ (u, (1 : ℝ))) '' Metric.sphere (0 : E) 1
  have hcomp : IsCompact I_star :=
    (isCompact_sphere (0 : E) 1).image (continuous_id.prodMk continuous_const)
  have hzero : ((0 : E), (0 : ℝ)) ∉ I_star := by
    rintro ⟨u, _, heq⟩
    have h1 := congrArg Prod.snd heq
    norm_num at h1
  have hball_sub : Metric.ball (0 : E) 1 ⊆ {x : E | ∀ p ∈ I_star, ⟪p.1, x⟫_ℝ ≤ p.2} := by
    rintro x hx _ ⟨u, hu, rfl⟩
    have hu1 : ‖u‖ = 1 := by simpa [Metric.mem_sphere] using hu
    have hx1 : ‖x‖ < 1 := by simpa [Metric.mem_ball] using hx
    calc ⟪u, x⟫_ℝ ≤ ‖u‖ * ‖x‖ := real_inner_le_norm u x
      _ = ‖x‖ := by rw [hu1, one_mul]
      _ ≤ 1 := hx1.le
  have hint : (interior {x : E | ∀ p ∈ I_star, ⟪p.1, x⟫_ℝ ≤ p.2}).Nonempty :=
    ⟨0, interior_maximal hball_sub Metric.isOpen_ball (Metric.mem_ball_self zero_lt_one)⟩
  let x_bar : E := !₂[(3 : ℝ), 4]
  have hx_bar_ne : x_bar ≠ 0 := by
    intro h0
    have h3 : x_bar 0 = 0 := by simp [h0]
    simp [x_bar] at h3
  have hx_bar_norm : ‖x_bar‖ = 5 := by
    have hsq : ‖x_bar‖ ^ 2 = 25 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [x_bar]
      norm_num
    nlinarith [norm_nonneg x_bar]
  have hvalid5 : ∀ x ∈ {x : E | ∀ p ∈ I_star, ⟪p.1, x⟫_ℝ ≤ p.2}, ⟪x_bar, x⟫_ℝ ≤ 5 := by
    intro x hx
    by_cases hx0 : x = 0
    · simp [hx0]
    · have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      have huS : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : E) 1 := by
        simp [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hxn.le), inv_mul_cancel₀ hxn.ne']
      have hle1 : ⟪‖x‖⁻¹ • x, x⟫_ℝ ≤ 1 := hx (‖x‖⁻¹ • x, 1) ⟨‖x‖⁻¹ • x, huS, rfl⟩
      have hnorm_le1 : ‖x‖ ≤ 1 := by
        rw [real_inner_smul_left, real_inner_self_eq_norm_sq] at hle1
        have h1 : ‖x‖⁻¹ * ‖x‖ ^ 2 = ‖x‖ := by field_simp [hxn.ne']
        rwa [h1] at hle1
      calc ⟪x_bar, x⟫_ℝ ≤ ‖x_bar‖ * ‖x‖ := real_inner_le_norm x_bar x
        _ ≤ 5 * 1 := by rw [hx_bar_norm]; exact mul_le_mul_of_nonneg_left hnorm_le1 (by norm_num)
        _ = 5 := mul_one 5
  refine ⟨hcomp, hzero, hint, (InnerProductSpace.valid_linear_ineq_of_compact_system_iff
    hcomp hzero hint hx_bar_ne).mp hvalid5, fun h4 ↦ ?_⟩
  let x₀ : E := !₂[(3 / 5 : ℝ), 4 / 5]
  have hx₀_norm : ‖x₀‖ = 1 := by
    have hsq : ‖x₀‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [x₀]
      norm_num
    nlinarith [norm_nonneg x₀]
  have hx₀_mem : x₀ ∈ {x : E | ∀ p ∈ I_star, ⟪p.1, x⟫_ℝ ≤ p.2} := by
    rintro _ ⟨u, hu, rfl⟩
    have hu1 : ‖u‖ = 1 := by simpa [Metric.mem_sphere] using hu
    calc ⟪u, x₀⟫_ℝ ≤ ‖u‖ * ‖x₀‖ := real_inner_le_norm u x₀
      _ = 1 := by rw [hu1, hx₀_norm, mul_one]
  have hval : ⟪x_bar, x₀⟫_ℝ = 5 := by
    rw [PiLp.inner_apply]
    simp [Fin.sum_univ_two, x_bar, x₀]
    norm_num
  linarith [h4 x₀ hx₀_mem]

/-- Sharpness of `(0, 0) ∉ I_star` in `Convex.valid_linear_ineq_of_compact_system_iff`: on `ℝ`,
adjoining `(0, 0)` to the converging sequence `((n + 1)⁻¹ • id, (n + 1)⁻²)` together with
`(-id, 1)` produces a nonempty compact set `I_star` whose feasible set `[-1, 0]` has nonempty
interior and satisfies `x ≤ 0`, yet `id` has no finite nonnegative representation from `I_star`
with weighted right-hand side `≤ 0`. -/
theorem not_valid_linear_ineq_when_zero_mem_compact_system :
    ∃ (I_star : Set (StrongDual ℝ ℝ × ℝ)),
      I_star.Nonempty ∧ IsCompact I_star ∧ ((0 : StrongDual ℝ ℝ), (0 : ℝ)) ∈ I_star ∧
      (interior {x : ℝ | ∀ p ∈ I_star, p.1 x ≤ p.2}).Nonempty ∧
      (∀ x ∈ {x : ℝ | ∀ p ∈ I_star, p.1 x ≤ p.2}, ContinuousLinearMap.id ℝ ℝ x ≤ 0) ∧
      ¬ ∃ (p : Fin (Module.finrank ℝ ℝ) → StrongDual ℝ ℝ × ℝ)
          (lam : Fin (Module.finrank ℝ ℝ) → ℝ),
          (∀ i, p i ∈ I_star) ∧ (∀ i, 0 ≤ lam i) ∧
          ContinuousLinearMap.id ℝ ℝ = ∑ i, lam i • (p i).1 ∧ ∑ i, lam i * (p i).2 ≤ 0 := by
  let u : ℕ → StrongDual ℝ ℝ × ℝ := fun n ↦
    (((1 : ℝ) / ((n : ℝ) + 1)) • ContinuousLinearMap.id ℝ ℝ,
      ((1 : ℝ) / ((n : ℝ) + 1)) ^ 2)
  let I_star : Set (StrongDual ℝ ℝ × ℝ) :=
    insert (-ContinuousLinearMap.id ℝ ℝ, (1 : ℝ))
      (insert ((0 : StrongDual ℝ ℝ), (0 : ℝ)) (range u))
  have htend0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hu1 : Tendsto (fun n ↦ (u n).1) atTop (𝓝 (0 : StrongDual ℝ ℝ)) := by
    simpa [u] using htend0.smul_const (ContinuousLinearMap.id ℝ ℝ)
  have hu2 : Tendsto (fun n ↦ (u n).2) atTop (𝓝 (0 : ℝ)) := by
    simpa [u] using htend0.pow 2
  have hu_tend : Tendsto u atTop (𝓝 ((0 : StrongDual ℝ ℝ), (0 : ℝ))) := hu1.prodMk_nhds hu2
  have hcomp : IsCompact I_star :=
    ((hu_tend.isCompact_insert_range).insert (-ContinuousLinearMap.id ℝ ℝ, (1 : ℝ)))
  have hB_eq : {x : ℝ | ∀ p ∈ I_star, p.1 x ≤ p.2} = Icc (-1 : ℝ) 0 := by
    ext x
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro hx
      have hneg1 : -x ≤ 1 := by
        simpa using hx (-ContinuousLinearMap.id ℝ ℝ, 1) (mem_insert _ _)
      refine ⟨by linarith, le_of_forall_pos_le_add fun ε hε ↦ ?_⟩
      obtain ⟨n, hn⟩ := exists_nat_gt (1 / ε)
      have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hle := hx (u n) (mem_insert_of_mem _ (mem_insert_of_mem _ ⟨n, rfl⟩))
      simp only [u, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul] at hle
      have hx_le : x ≤ 1 / ((n : ℝ) + 1) := by
        have hmul := mul_le_mul_of_nonneg_left hle hn_pos.le
        have h1 : ((n : ℝ) + 1) * (1 / ((n : ℝ) + 1) * x) = x := by field_simp [hn_pos.ne']
        have h2 : ((n : ℝ) + 1) * (1 / ((n : ℝ) + 1)) ^ 2 = 1 / ((n : ℝ) + 1) := by
          field_simp [hn_pos.ne']
        rwa [h1, h2] at hmul
      have hinv_lt : 1 / ((n : ℝ) + 1) < ε := by
        rw [div_lt_iff₀ hn_pos]
        have := (div_lt_iff₀ hε).mp hn
        linarith
      linarith
    · rintro ⟨hx1, hx0⟩ p hp
      rcases hp with rfl | rfl | ⟨n, rfl⟩
      · simp; linarith
      · simp
      · simp only [u, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
        have hpos : 0 ≤ (1 : ℝ) / ((n : ℝ) + 1) := by positivity
        nlinarith [sq_nonneg ((1 : ℝ) / ((n : ℝ) + 1))]
  have hint : (interior {x : ℝ | ∀ p ∈ I_star, p.1 x ≤ p.2}).Nonempty := by
    rw [hB_eq, interior_Icc]
    exact ⟨-1 / 2, by norm_num, by norm_num⟩
  refine ⟨I_star, ⟨_, mem_insert _ _⟩, hcomp, mem_insert_of_mem _ (mem_insert _ _), hint,
    fun x hx ↦ ?_, ?_⟩
  · rw [hB_eq] at hx
    exact hx.2
  · rintro ⟨p, lam, hp, hlam, hid, hcost⟩
    have hp_prop : ∀ q ∈ I_star, 0 ≤ q.2 ∧ (q.2 = 0 → q.1 1 = 0) := by
      rintro q (rfl | rfl | ⟨n, rfl⟩)
      · simp
      · simp
      · refine ⟨by positivity, fun hsq ↦ ?_⟩
        have hne : (1 : ℝ) / ((n : ℝ) + 1) ≠ 0 := by positivity
        exact False.elim (pow_ne_zero 2 hne hsq)
    have hterm_nonneg : ∀ i, 0 ≤ lam i * (p i).2 := fun i ↦
      mul_nonneg (hlam i) (hp_prop (p i) (hp i)).1
    have hall0 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hterm_nonneg i).mp
      (le_antisymm hcost (Finset.sum_nonneg fun i _ ↦ hterm_nonneg i))
    have heval := congrArg (fun f : StrongDual ℝ ℝ ↦ f 1) hid
    simp only [ContinuousLinearMap.id_apply, sum_apply, smul_apply, smul_eq_mul] at heval
    have hsum0 : ∑ i, lam i * (p i).1 1 = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      rcases mul_eq_zero.mp (hall0 i hi) with h0 | h0
      · simp [h0]
      · simp [(hp_prop (p i) (hp i)).2 h0]
    linarith

/-- Sharpness of `(interior B).Nonempty` in
`InnerProductSpace.valid_linear_ineq_of_compact_system_iff`: on `EuclideanSpace ℝ (Fin 2)`, the
compact circle-and-halfplane system `{(u, 1 - u 1) | ‖u‖ = 1} ∪ {(!₂[0, -1], 0)}` avoids `(0, 0)`
and has nonempty feasible set `{0}` (with empty interior), so `⟪!₂[1, 0], x⟫_ℝ ≤ 0` holds on `B`,
yet `!₂[1, 0]` admits no finite nonnegative representation from `I_star` with weighted right-hand
side `≤ 0`. -/
theorem not_valid_linear_ineq_when_interior_empty_fin2 :
    let E := EuclideanSpace ℝ (Fin 2)
    ∃ (I_star : Set (E × ℝ)),
      I_star.Nonempty ∧ IsCompact I_star ∧ ((0 : E), (0 : ℝ)) ∉ I_star ∧
      {x : E | ∀ p ∈ I_star, ⟪p.1, x⟫_ℝ ≤ p.2} = {0} ∧
      ¬ (interior {x : E | ∀ p ∈ I_star, ⟪p.1, x⟫_ℝ ≤ p.2}).Nonempty ∧
      (∀ x ∈ {x : E | ∀ p ∈ I_star, ⟪p.1, x⟫_ℝ ≤ p.2}, ⟪!₂[(1 : ℝ), 0], x⟫_ℝ ≤ 0) ∧
      ¬ ∃ (p : Fin (Module.finrank ℝ E) → E × ℝ) (lam : Fin (Module.finrank ℝ E) → ℝ),
          (∀ i, p i ∈ I_star) ∧ (∀ i, 0 ≤ lam i) ∧
          !₂[(1 : ℝ), 0] = ∑ i, lam i • (p i).1 ∧ ∑ i, lam i * (p i).2 ≤ 0 := by
  let φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) × ℝ := fun u ↦ (u, 1 - u 1)
  let I_star : Set (EuclideanSpace ℝ (Fin 2) × ℝ) :=
    insert (!₂[(0 : ℝ), -1], (0 : ℝ)) (φ '' Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
  have hφ_cont : Continuous φ :=
    continuous_id.prodMk (continuous_const.sub (PiLp.continuous_apply 2 _ 1))
  have hcomp : IsCompact I_star :=
    ((isCompact_sphere (0 : EuclideanSpace ℝ (Fin 2)) 1).image hφ_cont).insert _
  have hzero : ((0 : EuclideanSpace ℝ (Fin 2)), (0 : ℝ)) ∉ I_star := by
    rintro (heq | ⟨u, hu, heq⟩)
    · have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ p.1 1) heq
      simp at h1
    · have h1 : u = 0 := congrArg Prod.fst heq
      have hu1 : ‖u‖ = 1 := by simpa [Metric.mem_sphere] using hu
      simp [h1] at hu1
  have hu_coord_le : ∀ u : EuclideanSpace ℝ (Fin 2),
      u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → u 0 ^ 2 + u 1 ^ 2 = 1 := by
    intro u hu
    have hu1 : ‖u‖ = 1 := by simpa [Metric.mem_sphere] using hu
    have hsq : ‖u‖ ^ 2 = 1 := by rw [hu1]; norm_num
    rwa [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs,
      sq_abs, sq_abs] at hsq
  have hB_eq : {x : EuclideanSpace ℝ (Fin 2) | ∀ p ∈ I_star, ⟪p.1, x⟫_ℝ ≤ p.2} = {0} := by
    refine Subset.antisymm (fun x hx ↦ ?_) (singleton_subset_iff.mpr fun p hp ↦ ?_)
    · rw [mem_singleton_iff]
      have hx1_nonneg : 0 ≤ x 1 := by
        have h := hx (!₂[(0 : ℝ), -1], 0) (mem_insert _ _)
        rw [PiLp.inner_apply] at h
        simp [Fin.sum_univ_two] at h
        linarith
      let w : EuclideanSpace ℝ (Fin 2) := !₂[x 0, x 1 + 1]
      have hw_sq : ‖w‖ ^ 2 = x 0 ^ 2 + (x 1 + 1) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp [w, sq_abs]
      have hw_pos : 0 < ‖w‖ := by
        have h1 : 1 ≤ ‖w‖ ^ 2 := by nlinarith [sq_nonneg (x 0)]
        by_contra hle
        push Not at hle
        have hw0 : ‖w‖ = 0 := le_antisymm hle (norm_nonneg w)
        nlinarith
      let u : EuclideanSpace ℝ (Fin 2) := ‖w‖⁻¹ • w
      have hu_sph : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
        simp [u, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hw_pos.le),
          inv_mul_cancel₀ hw_pos.ne']
      have hle := hx (φ u) (mem_insert_of_mem _ ⟨u, hu_sph, rfl⟩)
      simp only [φ, u, real_inner_smul_left, PiLp.smul_apply, smul_eq_mul] at hle
      have hwx : ⟪w, x⟫_ℝ = x 0 * w 0 + x 1 * w 1 := by
        rw [PiLp.inner_apply, Fin.sum_univ_two]
        simp [w]
        ring
      rw [hwx] at hle
      have hmul := mul_le_mul_of_nonneg_left hle hw_pos.le
      have hlhs : ‖w‖ * (‖w‖⁻¹ * (x 0 * w 0 + x 1 * w 1)) = x 0 * w 0 + x 1 * w 1 := by
        field_simp [hw_pos.ne']
      have hrhs : ‖w‖ * (1 - ‖w‖⁻¹ * w 1) = ‖w‖ - w 1 := by
        field_simp [hw_pos.ne']
      rw [hlhs, hrhs] at hmul
      have hnorm_le1 : ‖w‖ ≤ 1 := by
        have : x 0 * w 0 + x 1 * w 1 + w 1 = ‖w‖ ^ 2 := by
          rw [hw_sq]
          simp [w]
          ring
        nlinarith
      have hsq_le1 : x 0 ^ 2 + (x 1 + 1) ^ 2 ≤ 1 := by
        rw [← hw_sq]
        nlinarith [norm_nonneg w]
      ext i
      fin_cases i
      · simp; nlinarith
      · simp; nlinarith
    · rcases hp with rfl | ⟨u, hu, rfl⟩
      · simp
      · have hsq := hu_coord_le u hu
        simp only [φ, inner_zero_right]
        nlinarith [sq_nonneg (u 0), sq_nonneg (u 1 - 1)]
  have hint_empty :
      ¬ (interior {x : EuclideanSpace ℝ (Fin 2) | ∀ p ∈ I_star, ⟪p.1, x⟫_ℝ ≤ p.2}).Nonempty := by
    rw [hB_eq]
    intro ⟨z, hz⟩
    have hev : ∀ᶠ t in 𝓝 (0 : ℝ),
        z + t • !₂[(1 : ℝ), 0] ∈ ({0} : Set (EuclideanSpace ℝ (Fin 2))) :=
      ((by fun_prop : Continuous fun t : ℝ ↦ z + t • (!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)))
        |>.tendsto' 0 z (by simp)).eventually (mem_interior_iff_mem_nhds.mp hz)
    obtain ⟨t, ht0, htpos⟩ :=
      ((hev.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi 0))).exists
    have hz0 : z = 0 := interior_subset hz
    rw [hz0, zero_add, mem_singleton_iff] at ht0
    have h0 : t = 0 := by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) ht0
    exact (mem_Ioi.mp htpos).ne' h0
  refine ⟨I_star, ⟨_, mem_insert _ _⟩, hcomp, hzero, hB_eq, hint_empty,
    fun x hx ↦ by rw [hB_eq] at hx; simp [mem_singleton_iff.mp hx], ?_⟩
  rintro ⟨p, lam, hp, hlam, hsum, hcost⟩
  have hp_prop : ∀ q ∈ I_star, 0 ≤ q.2 ∧ (q.2 = 0 → ⟪!₂[(1 : ℝ), 0], q.1⟫_ℝ = 0) := by
    rintro q (rfl | ⟨u, hu, rfl⟩)
    · rw [PiLp.inner_apply, Fin.sum_univ_two]; simp
    · have hsq := hu_coord_le u hu
      refine ⟨by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1 - 1)], fun h1 ↦ ?_⟩
      simp only [φ] at h1 ⊢
      have hu1 : u 1 = 1 := by linarith
      have hu0 : u 0 = 0 := by nlinarith
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      simp [hu0]
  have hterm_nonneg : ∀ i, 0 ≤ lam i * (p i).2 := fun i ↦
    mul_nonneg (hlam i) (hp_prop (p i) (hp i)).1
  have hall0 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hterm_nonneg i).mp
    (le_antisymm hcost (Finset.sum_nonneg fun i _ ↦ hterm_nonneg i))
  have heval := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ ⟪!₂[(1 : ℝ), 0], v⟫_ℝ) hsum
  have he1 : ⟪(!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)), !₂[(1 : ℝ), 0]⟫_ℝ = 1 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]; simp
  rw [he1, inner_sum] at heval
  simp only [real_inner_smul_right] at heval
  have hsum0 : ∑ i, lam i * ⟪!₂[(1 : ℝ), 0], (p i).1⟫_ℝ = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rcases mul_eq_zero.mp (hall0 i hi) with h0 | h0
    · simp [h0]
    · simp [(hp_prop (p i) (hp i)).2 h0]
  linarith

end Convex

namespace PointedCone

/-- Active witness on `EuclideanSpace ℝ (Fin 2)` for
`PointedCone.eq_closure_hull_exposedRayGenerators`: the nonnegative quadrant is a closed salient
pointed cone whose coordinate axes `!₂[1, 0]` and `!₂[0, 1]` are exposed rays and which equals the
closure of the pointed conical hull of its exposed rays. -/
theorem quadrantCone_fin2_exposedRay_generation_witness :
    ∃ Q : PointedCone ℝ (EuclideanSpace ℝ (Fin 2)),
      (Q : Set (EuclideanSpace ℝ (Fin 2))) = {x | 0 ≤ x 0 ∧ 0 ≤ x 1} ∧
      IsClosed (Q : Set (EuclideanSpace ℝ (Fin 2))) ∧ (∀ x ∈ Q, -x ∈ Q → x = 0) ∧
      PointedCone.IsExposedRay (Q : Set (EuclideanSpace ℝ (Fin 2))) !₂[(1 : ℝ), 0] ∧
      PointedCone.IsExposedRay (Q : Set (EuclideanSpace ℝ (Fin 2))) !₂[(0 : ℝ), 1] ∧
      (Q : Set (EuclideanSpace ℝ (Fin 2))) = closure (PointedCone.hull ℝ
        {v ∈ (Q : Set (EuclideanSpace ℝ (Fin 2))) |
          PointedCone.IsExposedRay (Q : Set (EuclideanSpace ℝ (Fin 2))) v} :
        Set (EuclideanSpace ℝ (Fin 2))) := by
  let Q : PointedCone ℝ (EuclideanSpace ℝ (Fin 2)) :=
    PointedCone.ofConeComb {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 0 ∧ 0 ≤ x 1}
      ⟨0, by simp⟩ fun x hx y hy a ha b hb ↦
        ⟨add_nonneg (mul_nonneg ha hx.1) (mul_nonneg hb hy.1),
         add_nonneg (mul_nonneg ha hx.2) (mul_nonneg hb hy.2)⟩
  have hQ_coe : (Q : Set (EuclideanSpace ℝ (Fin 2))) = {x | 0 ≤ x 0 ∧ 0 ≤ x 1} := rfl
  have hclosed : IsClosed (Q : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [hQ_coe]
    exact (isClosed_le continuous_const (PiLp.continuous_apply 2 _ 0)).inter
      (isClosed_le continuous_const (PiLp.continuous_apply 2 _ 1))
  have hsalient : ∀ x ∈ Q, -x ∈ Q → x = 0 := by
    intro x hx hnx
    have hx' : 0 ≤ x 0 ∧ 0 ≤ x 1 := hx
    have hnx' : 0 ≤ (-x) 0 ∧ 0 ≤ (-x) 1 := hnx
    simp only [PiLp.neg_apply] at hnx'
    ext i
    fin_cases i <;> simp <;> linarith
  have hray0 : PointedCone.IsExposedRay (Q : Set (EuclideanSpace ℝ (Fin 2))) !₂[(1 : ℝ), 0] := by
    rw [isExposedRay_coe_iff_exists_inner]
    refine ⟨fun h0 ↦ by have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0; simp at this,
      (by simp : (0 : ℝ) ≤ (!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) 0 ∧
        0 ≤ (!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) 1),
      !₂[(0 : ℝ), -1], fun x hx ↦ ?_, fun x hx ↦ ⟨fun h0 ↦ ?_, ?_⟩⟩
    · have hx' : 0 ≤ x 0 ∧ 0 ≤ x 1 := hx
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      simp; linarith
    · have hx' : 0 ≤ x 0 ∧ 0 ≤ x 1 := hx
      rw [PiLp.inner_apply, Fin.sum_univ_two] at h0
      simp at h0
      refine ⟨x 0, hx'.1, ?_⟩
      ext i
      fin_cases i <;> simp [h0]
    · rintro ⟨t, _, rfl⟩
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      simp
  have hray1 : PointedCone.IsExposedRay (Q : Set (EuclideanSpace ℝ (Fin 2))) !₂[(0 : ℝ), 1] := by
    rw [isExposedRay_coe_iff_exists_inner]
    refine ⟨fun h0 ↦ by have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h0; simp at this,
      (by simp : (0 : ℝ) ≤ (!₂[(0 : ℝ), 1] : EuclideanSpace ℝ (Fin 2)) 0 ∧
        0 ≤ (!₂[(0 : ℝ), 1] : EuclideanSpace ℝ (Fin 2)) 1),
      !₂[(-1 : ℝ), 0], fun x hx ↦ ?_, fun x hx ↦ ⟨fun h0 ↦ ?_, ?_⟩⟩
    · have hx' : 0 ≤ x 0 ∧ 0 ≤ x 1 := hx
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      simp; linarith
    · have hx' : 0 ≤ x 0 ∧ 0 ≤ x 1 := hx
      rw [PiLp.inner_apply, Fin.sum_univ_two] at h0
      simp at h0
      refine ⟨x 1, hx'.2, ?_⟩
      ext i
      fin_cases i <;> simp [h0]
    · rintro ⟨t, _, rfl⟩
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      simp
  exact ⟨Q, hQ_coe, hclosed, hsalient, hray0, hray1,
    eq_closure_hull_exposedRayGenerators Q hclosed hsalient⟩

/-- Sharpness of salience in `PointedCone.eq_closure_hull_exposedRayGenerators`: `Set.univ : Set ℝ`
has no exposed rays. -/
theorem not_isExposedRay_univ_real (v : ℝ) :
    ¬ PointedCone.IsExposedRay (Set.univ : Set ℝ) v := by
  intro h
  rw [isExposedRay_iff_exists_strongDual (fun _ _ _ _ ↦ trivial)] at h
  obtain ⟨hv0, -, ℓ, hnonpos, hzero⟩ := h
  have hℓ0 : ∀ x : ℝ, ℓ x = 0 := fun x ↦ by
    have h1 := hnonpos x trivial
    have h2 := hnonpos (-x) trivial
    rw [map_neg, neg_nonpos] at h2
    exact le_antisymm h1 h2
  obtain ⟨t, ht, htv⟩ := (hzero (-v) trivial).mp (hℓ0 (-v))
  simp only [smul_eq_mul] at htv
  have ht1 : t + 1 = 0 := mul_right_cancel₀ hv0 (by linarith)
  linarith

/-- Consequently, for the closed non-salient cone `⊤ : PointedCone ℝ ℝ` (`Set.univ`), the closure
of the conical hull of its exposed rays is `{0} ≠ Set.univ`. -/
theorem eq_empty_exposedRays_univ_real :
    {v ∈ (Set.univ : Set ℝ) | PointedCone.IsExposedRay (Set.univ : Set ℝ) v} = ∅ ∧
      closure (PointedCone.hull ℝ
        {v ∈ (Set.univ : Set ℝ) | PointedCone.IsExposedRay (Set.univ : Set ℝ) v} : Set ℝ) ≠
        (Set.univ : Set ℝ) := by
  have hemp : {v ∈ (Set.univ : Set ℝ) | PointedCone.IsExposedRay (Set.univ : Set ℝ) v} = ∅ := by
    ext v
    refine ⟨fun ⟨_, hv⟩ ↦ not_isExposedRay_univ_real v hv, False.elim⟩
  refine ⟨hemp, ?_⟩
  rw [hemp]
  have hbot : (PointedCone.hull ℝ (∅ : Set ℝ) : Set ℝ) = {0} := by
    ext x; simp [PointedCone.hull]
  rw [hbot, isClosed_singleton.closure_eq]
  intro heq
  have h1 : (1 : ℝ) ∈ ({0} : Set ℝ) := heq.symm ▸ trivial
  norm_num at h1

/-- Sharpness of salience on a proper closed cone in `EuclideanSpace ℝ (Fin 2)`: the closed upper
half-plane `{x | 0 ≤ x 1}` is a proper closed pointed cone (`≠ Set.univ`), yet because it contains
the line `ℝ • !₂[1, 0]` it has no exposed rays at all. -/
theorem not_isExposedRay_upperHalfPlane_fin2 (v : EuclideanSpace ℝ (Fin 2)) :
    ¬ PointedCone.IsExposedRay {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 1} v := by
  let H : Set (EuclideanSpace ℝ (Fin 2)) := {x | 0 ≤ x 1}
  intro h
  rw [isExposedRay_iff_exists_inner
    (fun x (hx : 0 ≤ x 1) t ht ↦ mul_nonneg ht hx)] at h
  obtain ⟨hv0, _, w, hnonpos, hzero⟩ := h
  let e₀ : EuclideanSpace ℝ (Fin 2) := !₂[(1 : ℝ), 0]
  have he₀H : e₀ ∈ H := by simp [H, e₀]
  have hne₀H : -e₀ ∈ H := by simp [H, e₀]
  have hw0 : ⟪w, e₀⟫_ℝ = 0 := by
    have h1 := hnonpos e₀ he₀H
    have h2 := hnonpos (-e₀) hne₀H
    rw [inner_neg_right, neg_nonpos] at h2
    exact le_antisymm h1 h2
  obtain ⟨t₁, ht₁, h1⟩ := (hzero e₀ he₀H).mp hw0
  obtain ⟨t₂, ht₂, h2⟩ := (hzero (-e₀) hne₀H).mp (by rw [inner_neg_right, hw0, neg_zero])
  have hsum : (t₁ + t₂) • v = 0 := by
    rw [add_smul, ← h1, ← h2, add_neg_cancel]
  rcases smul_eq_zero.mp hsum with ht0 | hv_zero
  · have ht10 : t₁ = 0 := by linarith
    rw [ht10, zero_smul] at h1
    have := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h1
    simp [e₀] at this
  · exact hv0 hv_zero

end PointedCone

end Witnesses
