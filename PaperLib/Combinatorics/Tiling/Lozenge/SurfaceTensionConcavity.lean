module

public import PaperLib.Combinatorics.Tiling.Lozenge.SurfaceTension

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrability.Log
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Continuity and Strict Concavity of the Lozenge Surface Tension

This module establishes the regularity and concavity properties of the planar lozenge-tiling
surface tension `Combinatorics.LozengeTiling.lozengeSurfaceTension` under standard Lean axioms:

- Global continuity of `lozengeSurfaceTension` on `ℝ × ℝ` via the continuity of the Lobachevsky
  integral `lobachevsky`.
- Strict concavity of `lozengeSurfaceTension` on `liquidSlopeTriangle`, proved by computing the
  second directional derivative along segments in `liquidSlopeTriangle` and verifying that the
  Hessian quadratic form is strictly negative definite via the triangle-angle cotangent identity.
- Concavity and nonnegativity on `closedSlopeTriangle`, unique global maximization at the
  barycenter `(2 / 3, -1 / 3)`, and the exact equality characterization for midpoint concavity.

## Main results

- `PaperLib.Combinatorics.Tiling.Lozenge.continuous_lozengeSurfaceTension`
- `PaperLib.Combinatorics.Tiling.Lozenge.strictConcaveOn_lozengeSurfaceTension`
- `PaperLib.Combinatorics.Tiling.Lozenge.concaveOn_lozengeSurfaceTension`
- `PaperLib.Combinatorics.Tiling.Lozenge.lozengeSurfaceTension_nonneg`
- `PaperLib.Combinatorics.Tiling.Lozenge.lozengeSurfaceTension_lt_barycenter`
- `PaperLib.Combinatorics.Tiling.Lozenge.lozengeSurfaceTension_le_barycenter`
- `PaperLib.Combinatorics.Tiling.Lozenge.lozengeSurfaceTension_barycenter_pos`
- `PaperLib.Combinatorics.Tiling.Lozenge.lozengeSurfaceTension_midpoint_eq_cases`

## References

- H. Cohn, R. Kenyon, and J. Propp, *A variational principle for domino tilings*, J. Amer. Math.
  Soc. 14 (2001), no. 2, 297–346, Section 2, DOI `10.1090/S0894-0347-00-00355-6`.
- R. Kenyon and A. Okounkov, *Limit shapes and the complex Burgers equation*, Acta Math. 199
  (2007), no. 2, 263–302, Section 2, DOI `10.1007/s11511-007-0021-0`.
- D. De Silva and O. Savin, *Minimizers of convex functionals arising in random surfaces*, Duke
  Math. J. 151 (2010), no. 3, 487–532, Section 2, DOI `10.1215/00127094-2010-004`.
-/

public section

namespace PaperLib.Combinatorics.Tiling.Lozenge

open Combinatorics.LozengeTiling Filter HyperbolicSurface MeasureTheory Real Set Topology

/-! ### 1. Continuity, Concavity, and Barycenter Maximum of `lozengeSurfaceTension` -/

private lemma continuous_lobachevsky : Continuous lobachevsky := by
  have hint : ∀ a b : ℝ,
      IntervalIntegrable (fun t ↦ Real.log |2 * Real.sin t|) volume a b := by
    intro a b
    rw [show (fun t ↦ Real.log |2 * Real.sin t|) = fun t ↦ Real.log (2 * Real.sin t) from
      funext fun _ ↦ Real.log_abs _]
    exact (AnalyticOnNhd.mul (analyticOnNhd_const (v := (2 : ℝ)))
      Real.analyticOnNhd_sin).meromorphicOn.intervalIntegrable_log
  rw [show lobachevsky = fun θ : ℝ ↦ -∫ t in (0 : ℝ)..θ, Real.log |2 * Real.sin t| from
    funext lobachevsky_def]
  exact (intervalIntegral.continuous_primitive hint 0).neg

/-- `lozengeSurfaceTension` is continuous on all of `ℝ × ℝ`. -/
theorem continuous_lozengeSurfaceTension : Continuous lozengeSurfaceTension := by
  let g : (ℝ × ℝ) → ℝ := fun p ↦
    (Real.pi)⁻¹ *
      (lobachevsky (Real.pi * (1 - p.1)) + lobachevsky (-Real.pi * p.2) +
        lobachevsky (Real.pi * (p.1 + p.2)))
  have hg : Continuous g := by
    refine continuous_const.mul (((continuous_lobachevsky.comp ?_).add
      (continuous_lobachevsky.comp ?_)).add (continuous_lobachevsky.comp ?_))
    · exact continuous_const.mul (continuous_const.sub continuous_fst)
    · exact continuous_const.mul continuous_snd
    · exact continuous_const.mul (continuous_fst.add continuous_snd)
  have hcl : ContinuousOn lozengeSurfaceTension closedSlopeTriangle :=
    hg.continuousOn.congr fun _ hp ↦ lozengeSurfaceTension_of_mem hp
  have hcompl : ContinuousOn lozengeSurfaceTension liquidSlopeTriangleᶜ := by
    refine continuousOn_const (c := (0 : ℝ)).congr fun p hp ↦ ?_
    by_cases hmem : p ∈ closedSlopeTriangle
    · exact lozengeSurfaceTension_eq_zero_of_boundary ⟨hmem, hp⟩
    · exact lozengeSurfaceTension_of_notMem hmem
  have huniv : closedSlopeTriangle ∪ liquidSlopeTriangleᶜ = Set.univ := by
    ext p
    simp only [mem_union, mem_compl_iff, mem_univ, iff_true]
    by_cases hp : p ∈ liquidSlopeTriangle
    · exact Or.inl (liquidSlopeTriangle_subset_closedSlopeTriangle hp)
    · exact Or.inr hp
  exact continuousOn_univ.mp <| huniv ▸ hcl.union_of_isClosed hcompl
    isClosed_closedSlopeTriangle isOpen_liquidSlopeTriangle.isClosed_compl

private lemma convex_liquidSlopeTriangle : Convex ℝ liquidSlopeTriangle := by
  intro p hp q hq a b ha hb hab
  rcases hp with ⟨h1, h2, h3, h4, h5⟩
  rcases hq with ⟨k1, k2, k3, k4, k5⟩
  rw [mem_liquidSlopeTriangle]
  simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
  rcases ha.eq_or_lt with rfl | ha'
  · have hb1 : b = 1 := by linarith
    rw [hb1]; exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

private lemma convex_closedSlopeTriangle : Convex ℝ closedSlopeTriangle := by
  intro p hp q hq a b ha hb hab
  rcases hp with ⟨h1, h2, h3, h4, h5⟩
  rcases hq with ⟨k1, k2, k3, k4, k5⟩
  rw [mem_closedSlopeTriangle]
  simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

private noncomputable def segmentTensionDeriv (p q : ℝ × ℝ) (t : ℝ) : ℝ :=
  let γ := (1 - t) • p + t • q
  let d := q - p
  d.1 * Real.log (Real.sin (Real.pi * (1 - γ.1)) / Real.sin (Real.pi * (γ.1 + γ.2))) +
    d.2 * Real.log (Real.sin (-Real.pi * γ.2) / Real.sin (Real.pi * (γ.1 + γ.2)))

private lemma lozengeSurfaceTension_segment_derivs {p q : ℝ × ℝ} {τ : ℝ}
    (hmem : (1 - τ) • p + τ • q ∈ liquidSlopeTriangle) :
    HasDerivAt (fun t ↦ lozengeSurfaceTension ((1 - t) • p + t • q))
        (segmentTensionDeriv p q τ) τ ∧
      ∃ c : ℝ, HasDerivAt (segmentTensionDeriv p q) c τ ∧ (p ≠ q → c < 0) := by
  let γ : ℝ → ℝ × ℝ := fun t ↦ (1 - t) • p + t • q
  let d := q - p
  let φ' : ℝ → ℝ := segmentTensionDeriv p q
  change HasDerivAt (fun t ↦ lozengeSurfaceTension (γ t)) (φ' τ) τ ∧
    ∃ c : ℝ, HasDerivAt φ' c τ ∧ (p ≠ q → c < 0)
  have hpi : 0 < Real.pi := Real.pi_pos
  have hγ_eq : ∀ t : ℝ, γ t = (p.1 + t * d.1, p.2 + t * d.2) := by
    intro t; ext <;> simp [γ, d] <;> ring
  have hα_pos : Real.pi * (1 - (γ τ).1) ∈ Ioo 0 Real.pi := by
    rcases hmem with ⟨h1, h2, _, _, _⟩; exact ⟨by nlinarith, by nlinarith⟩
  have hβ_pos : -Real.pi * (γ τ).2 ∈ Ioo 0 Real.pi := by
    rcases hmem with ⟨_, _, h3, h4, _⟩; exact ⟨by nlinarith, by nlinarith⟩
  have hδ_pos : Real.pi * ((γ τ).1 + (γ τ).2) ∈ Ioo 0 Real.pi := by
    rcases hmem with ⟨h1, h2, h3, h4, h5⟩; exact ⟨by nlinarith, by nlinarith⟩
  have hsinα : 0 < Real.sin (Real.pi * (1 - (γ τ).1)) :=
    Real.sin_pos_of_pos_of_lt_pi hα_pos.1 hα_pos.2
  have hsinβ : 0 < Real.sin (-Real.pi * (γ τ).2) :=
    Real.sin_pos_of_pos_of_lt_pi hβ_pos.1 hβ_pos.2
  have hsinδ : 0 < Real.sin (Real.pi * ((γ τ).1 + (γ τ).2)) :=
    Real.sin_pos_of_pos_of_lt_pi hδ_pos.1 hδ_pos.2
  have hα_d : HasDerivAt (fun t : ℝ ↦ Real.pi * (1 - (γ t).1)) (-Real.pi * d.1) τ := by
    have hfun : (fun t : ℝ ↦ Real.pi * (1 - (γ t).1)) =
        fun t ↦ Real.pi * (1 - p.1) + (-Real.pi * d.1) * t :=
      funext fun t ↦ by rw [hγ_eq]; ring
    rw [hfun]
    exact (((hasDerivAt_id τ).const_mul (-Real.pi * d.1)).const_add
      (Real.pi * (1 - p.1))).congr_deriv (by ring)
  have hβ_d : HasDerivAt (fun t : ℝ ↦ -Real.pi * (γ t).2) (-Real.pi * d.2) τ := by
    have hfun : (fun t : ℝ ↦ -Real.pi * (γ t).2) =
        fun t ↦ -Real.pi * p.2 + (-Real.pi * d.2) * t :=
      funext fun t ↦ by rw [hγ_eq]; ring
    rw [hfun]
    exact (((hasDerivAt_id τ).const_mul (-Real.pi * d.2)).const_add
      (-Real.pi * p.2)).congr_deriv (by ring)
  have hδ_d : HasDerivAt (fun t : ℝ ↦ Real.pi * ((γ t).1 + (γ t).2))
      (Real.pi * (d.1 + d.2)) τ := by
    have hfun : (fun t : ℝ ↦ Real.pi * ((γ t).1 + (γ t).2)) =
        fun t ↦ Real.pi * (p.1 + p.2) + (Real.pi * (d.1 + d.2)) * t :=
      funext fun t ↦ by rw [hγ_eq]; ring
    rw [hfun]
    exact (((hasDerivAt_id τ).const_mul (Real.pi * (d.1 + d.2))).const_add
      (Real.pi * (p.1 + p.2))).congr_deriv (by ring)
  have hcont_γ : Continuous γ :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have hnhd : γ ⁻¹' liquidSlopeTriangle ∈ 𝓝 τ :=
    (isOpen_liquidSlopeTriangle.preimage hcont_γ).mem_nhds hmem
  have hφ_d : HasDerivAt (fun t ↦ lozengeSurfaceTension (γ t)) (φ' τ) τ := by
    have hd1 := (hasDerivAt_lobachevsky hα_pos).comp τ hα_d
    have hd2 := (hasDerivAt_lobachevsky hβ_pos).comp τ hβ_d
    have hd3 := (hasDerivAt_lobachevsky hδ_pos).comp τ hδ_d
    have hsum := ((hd1.add hd2).add hd3).const_mul (Real.pi)⁻¹
    have hev : (fun t ↦ lozengeSurfaceTension (γ t)) =ᶠ[𝓝 τ]
        fun t ↦ (Real.pi)⁻¹ *
          (lobachevsky (Real.pi * (1 - (γ t).1)) + lobachevsky (-Real.pi * (γ t).2) +
            lobachevsky (Real.pi * ((γ t).1 + (γ t).2))) := by
      filter_upwards [hnhd] with t ht
      exact lozengeSurfaceTension_of_mem (liquidSlopeTriangle_subset_closedSlopeTriangle ht)
    refine (hsum.congr_of_eventuallyEq hev).congr_deriv ?_
    dsimp only [φ', segmentTensionDeriv]
    rw [Real.log_mul two_ne_zero hsinα.ne', Real.log_mul two_ne_zero hsinβ.ne',
      Real.log_mul two_ne_zero hsinδ.ne', Real.log_div hsinα.ne' hsinδ.ne',
      Real.log_div hsinβ.ne' hsinδ.ne']
    field_simp [hpi.ne']
    ring
  refine ⟨hφ_d, ?_⟩
  set α := Real.pi * (1 - (γ τ).1)
  set β := -Real.pi * (γ τ).2
  set δ := Real.pi * ((γ τ).1 + (γ τ).2)
  have hlogα : HasDerivAt (fun t ↦ Real.log (Real.sin (Real.pi * (1 - (γ t).1))))
      ((Real.cos α / Real.sin α) * (-Real.pi * d.1)) τ :=
    (hα_d.sin.log hsinα.ne').congr_deriv (by ring)
  have hlogβ : HasDerivAt (fun t ↦ Real.log (Real.sin (-Real.pi * (γ t).2)))
      ((Real.cos β / Real.sin β) * (-Real.pi * d.2)) τ :=
    (hβ_d.sin.log hsinβ.ne').congr_deriv (by ring)
  have hlogδ : HasDerivAt (fun t ↦ Real.log (Real.sin (Real.pi * ((γ t).1 + (γ t).2))))
      ((Real.cos δ / Real.sin δ) * (Real.pi * (d.1 + d.2))) τ :=
    (hδ_d.sin.log hsinδ.ne').congr_deriv (by ring)
  have hev' : φ' =ᶠ[𝓝 τ] fun t ↦
      d.1 * (Real.log (Real.sin (Real.pi * (1 - (γ t).1))) -
          Real.log (Real.sin (Real.pi * ((γ t).1 + (γ t).2)))) +
        d.2 * (Real.log (Real.sin (-Real.pi * (γ t).2)) -
          Real.log (Real.sin (Real.pi * ((γ t).1 + (γ t).2)))) := by
    filter_upwards [hnhd] with t ht
    rcases ht with ⟨h1, h2, h3, h4, h5⟩
    have hs1 : (Real.sin (Real.pi * (1 - (γ t).1))) ≠ 0 :=
      (Real.sin_pos_of_pos_of_lt_pi (by nlinarith) (by nlinarith)).ne'
    have hs2 : (Real.sin (-Real.pi * (γ t).2)) ≠ 0 :=
      (Real.sin_pos_of_pos_of_lt_pi (by nlinarith) (by nlinarith)).ne'
    have hs3 : (Real.sin (Real.pi * ((γ t).1 + (γ t).2))) ≠ 0 :=
      (Real.sin_pos_of_pos_of_lt_pi (by nlinarith) (by nlinarith)).ne'
    dsimp only [φ', segmentTensionDeriv]
    rw [Real.log_div hs1 hs3, Real.log_div hs2 hs3]
  set cotα := Real.cos α / Real.sin α
  set cotβ := Real.cos β / Real.sin β
  set cotδ := Real.cos δ / Real.sin δ
  set Q := d.1 ^ 2 * cotα + d.2 ^ 2 * cotβ + (d.1 + d.2) ^ 2 * cotδ
  have hφ'_d : HasDerivAt φ' (-Real.pi * Q) τ := by
    have hcomb := ((hlogα.sub hlogδ).const_mul d.1).add ((hlogβ.sub hlogδ).const_mul d.2)
    refine (hcomb.congr_of_eventuallyEq hev').congr_deriv ?_
    dsimp only [Q, cotα, cotβ, cotδ]
    ring
  refine ⟨-Real.pi * Q, hφ'_d, fun hne ↦ ?_⟩
  have hsum_ang : α + β + δ = Real.pi := by dsimp only [α, β, δ]; ring
  have hδ_eq : δ = Real.pi - (α + β) := by linarith
  have hsin_add : Real.sin δ = Real.sin α * Real.cos β + Real.cos α * Real.sin β := by
    rw [hδ_eq, Real.sin_pi_sub, Real.sin_add]
  have hcos_add : Real.cos δ = -(Real.cos α * Real.cos β - Real.sin α * Real.sin β) := by
    rw [hδ_eq, Real.cos_pi_sub, Real.cos_add]
  have hcot_pos : 0 < cotα + cotδ := by
    have hnum : Real.cos α * Real.sin δ + Real.sin α * Real.cos δ = Real.sin β := by
      rw [hsin_add, hcos_add]
      have hsc : Real.sin α ^ 2 + Real.cos α ^ 2 = 1 := Real.sin_sq_add_cos_sq α
      nlinarith
    have hrew : cotα + cotδ = Real.sin β / (Real.sin α * Real.sin δ) := by
      dsimp only [cotα, cotδ]
      field_simp [hsinα.ne', hsinδ.ne']
      linarith [hnum]
    rw [hrew]
    positivity
  have hdet : cotα * cotβ + cotβ * cotδ + cotδ * cotα = 1 := by
    dsimp only [cotα, cotβ, cotδ]
    field_simp [hsinα.ne', hsinβ.ne', hsinδ.ne']
    rw [hsin_add, hcos_add]
    have h1 := Real.sin_sq_add_cos_sq α
    have h2 := Real.sin_sq_add_cos_sq β
    nlinarith
  have hsq : (cotα + cotδ) * Q = ((cotα + cotδ) * d.1 + cotδ * d.2) ^ 2 + d.2 ^ 2 := by
    have hQ : Q = (cotα + cotδ) * d.1 ^ 2 + 2 * cotδ * d.1 * d.2 + (cotβ + cotδ) * d.2 ^ 2 := by
      dsimp only [Q]; ring
    rw [hQ]
    have hdet' : (cotα + cotδ) * (cotβ + cotδ) - cotδ ^ 2 = 1 := by linarith [hdet]
    nlinarith [hdet']
  have hQ_pos : 0 < Q := by
    have hprod_pos : 0 < (cotα + cotδ) * Q := by
      rw [hsq]
      by_cases hd2 : d.2 = 0
      · have hd1 : d.1 ≠ 0 := by
          intro hd1
          apply hne
          ext
          · have : q.1 - p.1 = 0 := hd1; linarith
          · have : q.2 - p.2 = 0 := hd2; linarith
        rw [hd2, mul_zero, add_zero, zero_pow two_ne_zero, add_zero]
        exact sq_pos_of_ne_zero (mul_ne_zero hcot_pos.ne' hd1)
      · positivity
    nlinarith
  nlinarith

/-- `lozengeSurfaceTension` is strictly concave on `liquidSlopeTriangle`. -/
theorem strictConcaveOn_lozengeSurfaceTension :
    StrictConcaveOn ℝ liquidSlopeTriangle lozengeSurfaceTension := by
  refine ⟨convex_liquidSlopeTriangle, fun p hp q hq hne a b ha hb hab ↦ ?_⟩
  let γ : ℝ → ℝ × ℝ := fun t ↦ (1 - t) • p + t • q
  let φ : ℝ → ℝ := fun t ↦ lozengeSurfaceTension (γ t)
  have hγ_mem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ liquidSlopeTriangle := fun t ht ↦
    convex_liquidSlopeTriangle hp hq (by linarith [ht.2]) ht.1 (by linarith)
  let φ' : ℝ → ℝ := segmentTensionDeriv p q
  have hφ_d : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt φ (φ' t) t := fun t ht ↦
    (lozengeSurfaceTension_segment_derivs (hγ_mem t ht)).1
  have hφ'_anti : StrictAntiOn φ' (Icc (0 : ℝ) 1) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 1) ?_ fun t ht ↦ ?_
    · exact fun t ht ↦
        ((lozengeSurfaceTension_segment_derivs (hγ_mem t ht)).2.choose_spec.1.continuousAt
          ).continuousWithinAt
    · rw [interior_Icc] at ht
      obtain ⟨c, hc, hneg⟩ := (lozengeSurfaceTension_segment_derivs
        (hγ_mem t ⟨ht.1.le, ht.2.le⟩)).2
      rw [hc.deriv]
      exact hneg hne
  have hb_mem : b ∈ Ioo (0 : ℝ) 1 := ⟨hb, by linarith⟩
  have hcont_φ : ContinuousOn φ (Icc (0 : ℝ) 1) := fun t ht ↦
    (hφ_d t ht).continuousAt.continuousWithinAt
  obtain ⟨c₁, hc₁_mem, hc₁_eq⟩ := exists_deriv_eq_slope φ hb_mem.1
    (hcont_φ.mono (Icc_subset_Icc_right hb_mem.2.le))
    (fun t ht ↦ (hφ_d t ⟨ht.1.le, ht.2.le.trans hb_mem.2.le⟩).differentiableAt
      |>.differentiableWithinAt)
  obtain ⟨c₂, hc₂_mem, hc₂_eq⟩ := exists_deriv_eq_slope φ hb_mem.2
    (hcont_φ.mono (Icc_subset_Icc_left hb_mem.1.le))
    (fun t ht ↦ (hφ_d t ⟨hb_mem.1.le.trans ht.1.le, ht.2.le⟩).differentiableAt
      |>.differentiableWithinAt)
  have hd1 : deriv φ c₁ = φ' c₁ := (hφ_d c₁ ⟨hc₁_mem.1.le, hc₁_mem.2.le.trans hb_mem.2.le⟩).deriv
  have hd2 : deriv φ c₂ = φ' c₂ := (hφ_d c₂ ⟨hb_mem.1.le.trans hc₂_mem.1.le, hc₂_mem.2.le⟩).deriv
  have hlt : φ' c₂ < φ' c₁ := hφ'_anti ⟨hc₁_mem.1.le, hc₁_mem.2.le.trans hb_mem.2.le⟩
    ⟨hb_mem.1.le.trans hc₂_mem.1.le, hc₂_mem.2.le⟩ (hc₁_mem.2.trans hc₂_mem.1)
  rw [← hd1, hc₁_eq, ← hd2, hc₂_eq, sub_zero] at hlt
  have h1b : 1 - b = a := by linarith
  rw [h1b] at hlt
  have h0 : φ 0 = lozengeSurfaceTension p := by simp [φ, γ]
  have h1 : φ 1 = lozengeSurfaceTension q := by simp [φ, γ]
  have hba : φ b = lozengeSurfaceTension (a • p + b • q) := by
    simp only [φ, γ, h1b]
  have hmul : (φ 1 - φ b) * b < (φ b - φ 0) * a := by
    have h1' := (div_lt_div_iff₀ ha hb).mp hlt
    linarith
  have hab_φ : (a + b) * φ b = φ b := by rw [hab, one_mul]
  simp only [smul_eq_mul]
  rw [← h0, ← h1, ← hba]
  linarith

/-- `lozengeSurfaceTension` is concave on `closedSlopeTriangle`. -/
theorem concaveOn_lozengeSurfaceTension :
    ConcaveOn ℝ closedSlopeTriangle lozengeSurfaceTension := by
  refine ⟨convex_closedSlopeTriangle, fun p hp q hq a b ha hb hab ↦ ?_⟩
  let bary : ℝ × ℝ := (2 / 3, -1 / 3)
  let pseq : ℕ → ℝ × ℝ := fun n ↦ (1 - ((n : ℝ) + 2)⁻¹) • p + ((n : ℝ) + 2)⁻¹ • bary
  let qseq : ℕ → ℝ × ℝ := fun n ↦ (1 - ((n : ℝ) + 2)⁻¹) • q + ((n : ℝ) + 2)⁻¹ • bary
  have hmem_liq : ∀ r ∈ closedSlopeTriangle, ∀ n : ℕ,
      (1 - ((n : ℝ) + 2)⁻¹) • r + ((n : ℝ) + 2)⁻¹ • bary ∈ liquidSlopeTriangle := by
    intro r hr n
    rcases hr with ⟨r1, r2, r3, r4, r5⟩
    have hn : (0 : ℝ) < ((n : ℝ) + 2)⁻¹ := by positivity
    have hn1 : ((n : ℝ) + 2)⁻¹ < 1 := by
      rw [inv_lt_one_iff₀]; right; linarith [Nat.cast_nonneg (α := ℝ) n]
    rw [mem_liquidSlopeTriangle]
    simp only [bary, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
    refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
  have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hp_lim : Tendsto pseq atTop (𝓝 p) := by
    have h := ((tendsto_const_nhds (x := (1 : ℝ)).sub hinv).smul_const p).add (hinv.smul_const bary)
    simpa [pseq] using h
  have hq_lim : Tendsto qseq atTop (𝓝 q) := by
    have h := ((tendsto_const_nhds (x := (1 : ℝ)).sub hinv).smul_const q).add (hinv.smul_const bary)
    simpa [qseq] using h
  have hlhs : Tendsto (fun n ↦ a * lozengeSurfaceTension (pseq n) +
      b * lozengeSurfaceTension (qseq n)) atTop
      (𝓝 (a * lozengeSurfaceTension p + b * lozengeSurfaceTension q)) :=
    ((continuous_lozengeSurfaceTension.tendsto p).comp hp_lim |>.const_mul a).add
      ((continuous_lozengeSurfaceTension.tendsto q).comp hq_lim |>.const_mul b)
  have hrhs : Tendsto (fun n ↦ lozengeSurfaceTension (a • pseq n + b • qseq n)) atTop
      (𝓝 (lozengeSurfaceTension (a • p + b • q))) :=
    (continuous_lozengeSurfaceTension.tendsto _).comp
      ((hp_lim.const_smul a).add (hq_lim.const_smul b))
  have hineq : ∀ n : ℕ, a * lozengeSurfaceTension (pseq n) + b * lozengeSurfaceTension (qseq n) ≤
      lozengeSurfaceTension (a • pseq n + b • qseq n) := fun n ↦
    strictConcaveOn_lozengeSurfaceTension.concaveOn.2 (hmem_liq p hp n) (hmem_liq q hq n) ha hb hab
  simpa only [smul_eq_mul] using le_of_tendsto_of_tendsto hlhs hrhs (Eventually.of_forall hineq)

private lemma zero_mem_closedSlopeTriangle_diff_liquid :
    ((0 : ℝ), (0 : ℝ)) ∈ closedSlopeTriangle \ liquidSlopeTriangle := by
  refine ⟨?_, ?_⟩
  · rw [mem_closedSlopeTriangle]
    norm_num
  · rw [mem_liquidSlopeTriangle]
    norm_num

/-- `lozengeSurfaceTension` is everywhere nonnegative on `ℝ × ℝ`. -/
theorem lozengeSurfaceTension_nonneg (p : ℝ × ℝ) : 0 ≤ lozengeSurfaceTension p := by
  by_cases hp : p ∈ closedSlopeTriangle
  · rcases hp with ⟨hs0, hs1, ht1, ht0, hst⟩
    by_cases h0 : p.1 = 0
    · have ht : p.2 = 0 := by linarith
      have hp0 : p = (0, 0) := Prod.ext h0 ht
      rw [hp0, lozengeSurfaceTension_eq_zero_of_boundary zero_mem_closedSlopeTriangle_diff_liquid]
    · have hs_pos : 0 < p.1 := lt_of_le_of_ne hs0 (Ne.symm h0)
      let q : ℝ × ℝ := (1, p.2 / p.1)
      have hq_cl : q ∈ closedSlopeTriangle := by
        rw [mem_closedSlopeTriangle]
        refine ⟨by norm_num, le_rfl, ?_, div_nonpos_of_nonpos_of_nonneg ht0 hs0, ?_⟩
        · rw [le_div_iff₀ hs_pos]; linarith
        · rw [show (1 : ℝ) + p.2 / p.1 = (p.1 + p.2) / p.1 by field_simp [hs_pos.ne']]
          exact div_nonneg hst hs0
      have hq_bd : q ∈ closedSlopeTriangle \ liquidSlopeTriangle :=
        ⟨hq_cl, fun h ↦ lt_irrefl (1 : ℝ) h.2.1⟩
      have hp_eq : p = (1 - p.1) • (0, (0 : ℝ)) + p.1 • q := by
        ext
        · simp [q]
        · simp only [q, Prod.smul_snd, Prod.snd_add, smul_eq_mul, mul_zero, zero_add]
          field_simp [hs_pos.ne']
      have h0_bd := zero_mem_closedSlopeTriangle_diff_liquid
      have hconc : (1 - p.1) • lozengeSurfaceTension (0, 0) + p.1 • lozengeSurfaceTension q ≤
          lozengeSurfaceTension ((1 - p.1) • (0, (0 : ℝ)) + p.1 • q) :=
        concaveOn_lozengeSurfaceTension.2 h0_bd.1 hq_cl (by linarith) hs0 (by ring)
      rw [← hp_eq, lozengeSurfaceTension_eq_zero_of_boundary h0_bd,
        lozengeSurfaceTension_eq_zero_of_boundary hq_bd] at hconc
      simpa using hconc
  · rw [lozengeSurfaceTension_of_notMem hp]

/-- `lozengeSurfaceTension` attains its strict unique global maximum at `(2 / 3, -1 / 3)`. -/
theorem lozengeSurfaceTension_lt_barycenter {p : ℝ × ℝ} (hp : p ∈ closedSlopeTriangle)
    (hne : p ≠ (2 / 3, -1 / 3)) :
    lozengeSurfaceTension p < lozengeSurfaceTension (2 / 3, -1 / 3) := by
  let b : ℝ × ℝ := (2 / 3, -1 / 3)
  let γ : ℝ → ℝ × ℝ := fun t ↦ (1 - t) • b + t • p
  let φ : ℝ → ℝ := fun t ↦ lozengeSurfaceTension (γ t)
  have hγ_mem : ∀ t ∈ Ico (0 : ℝ) 1, γ t ∈ liquidSlopeTriangle := by
    intro t ht
    rcases hp with ⟨s0, s1, t1, t0, st⟩
    rw [mem_liquidSlopeTriangle]
    simp only [γ, b, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
    refine ⟨by nlinarith [ht.1, ht.2], by nlinarith [ht.1, ht.2], by nlinarith [ht.1, ht.2],
      by nlinarith [ht.1, ht.2], by nlinarith [ht.1, ht.2]⟩
  let φ' : ℝ → ℝ := segmentTensionDeriv b p
  have hφ'_zero : φ' 0 = 0 := by
    dsimp only [φ', segmentTensionDeriv]
    have hγ0 : ((1 : ℝ) - 0) • b + (0 : ℝ) • p = b := by simp
    rw [hγ0]
    have h1 : Real.pi * (1 - b.1) = Real.pi / 3 := by dsimp only [b]; ring
    have h2 : -Real.pi * b.2 = Real.pi / 3 := by dsimp only [b]; ring
    have h3 : Real.pi * (b.1 + b.2) = Real.pi / 3 := by dsimp only [b]; ring
    rw [h1, h2, h3, div_self (Real.sin_pos_of_pos_of_lt_pi (by positivity)
      (by linarith [Real.pi_pos])).ne', Real.log_one, mul_zero, mul_zero, add_zero]
  have hφ'_anti : StrictAntiOn φ' (Ico (0 : ℝ) 1) := by
    refine strictAntiOn_of_deriv_neg (convex_Ico 0 1) ?_ fun t ht ↦ ?_
    · exact fun t ht ↦
        ((lozengeSurfaceTension_segment_derivs (hγ_mem t ht)).2.choose_spec.1.continuousAt
          ).continuousWithinAt
    · rw [interior_Ico] at ht
      obtain ⟨c, hc, hneg⟩ := (lozengeSurfaceTension_segment_derivs
        (hγ_mem t ⟨ht.1.le, ht.2⟩)).2
      rw [hc.deriv]
      exact hneg hne.symm
  have hφ_anti : StrictAntiOn φ (Icc (0 : ℝ) 1) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 1) ?_ fun t ht ↦ ?_
    · exact (continuous_lozengeSurfaceTension.comp
        (((continuous_const.sub continuous_id).smul continuous_const).add
          (continuous_id.smul continuous_const))).continuousOn
    · rw [interior_Icc] at ht
      rw [(lozengeSurfaceTension_segment_derivs (hγ_mem t ⟨ht.1.le, ht.2⟩)).1.deriv]
      rw [← hφ'_zero]
      exact hφ'_anti ⟨le_rfl, zero_lt_one⟩ ⟨ht.1.le, ht.2⟩ ht.1
  have hlt := hφ_anti ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_lt_one
  have hγ0 : γ 0 = b := by ext <;> simp [γ]
  have hγ1 : γ 1 = p := by ext <;> simp [γ]
  simpa [φ, hγ0, hγ1, b] using hlt

/-- Global upper bound `lozengeSurfaceTension p ≤ lozengeSurfaceTension (2 / 3, -1 / 3)`. -/
theorem lozengeSurfaceTension_le_barycenter (p : ℝ × ℝ) :
    lozengeSurfaceTension p ≤ lozengeSurfaceTension (2 / 3, -1 / 3) := by
  by_cases hp : p ∈ closedSlopeTriangle
  · by_cases heq : p = (2 / 3, -1 / 3)
    · rw [heq]
    · exact (lozengeSurfaceTension_lt_barycenter hp heq).le
  · rw [lozengeSurfaceTension_of_notMem hp]
    have h0 := zero_mem_closedSlopeTriangle_diff_liquid
    have hlt := lozengeSurfaceTension_lt_barycenter h0.1 (by norm_num)
    rw [lozengeSurfaceTension_eq_zero_of_boundary h0] at hlt
    exact hlt.le

/-- The surface tension is strictly positive at the barycenter `(2 / 3, -1 / 3)`. -/
theorem lozengeSurfaceTension_barycenter_pos :
    0 < lozengeSurfaceTension (2 / 3, -1 / 3) := by
  have h0 := zero_mem_closedSlopeTriangle_diff_liquid
  have hlt := lozengeSurfaceTension_lt_barycenter h0.1 (by norm_num)
  rwa [lozengeSurfaceTension_eq_zero_of_boundary h0] at hlt

/-- Equality in midpoint concavity of `lozengeSurfaceTension` on `closedSlopeTriangle` holds
only when the two slopes coincide or their midpoint lies on the frozen boundary (zero tension). -/
theorem lozengeSurfaceTension_midpoint_eq_cases {p q : ℝ × ℝ}
    (hp : p ∈ closedSlopeTriangle) (hq : q ∈ closedSlopeTriangle)
    (heq : lozengeSurfaceTension ((1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q) =
      (lozengeSurfaceTension p + lozengeSurfaceTension q) / 2) :
    lozengeSurfaceTension p = lozengeSurfaceTension ((1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q) ∧
      lozengeSurfaceTension q = lozengeSurfaceTension ((1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q) ∧
      (p = q ∨ lozengeSurfaceTension ((1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q) = 0) := by
  set m := (1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q
  by_cases hpq : p = q
  · subst hpq
    have hm : m = p := by dsimp only [m]; ext <;> simp <;> ring
    rw [hm]
    exact ⟨rfl, rfl, Or.inl rfl⟩
  · have hm_not_liq : m ∉ liquidSlopeTriangle := by
      intro hm_liq
      let p' := (1 / 2 : ℝ) • p + (1 / 2 : ℝ) • m
      let q' := (1 / 2 : ℝ) • m + (1 / 2 : ℝ) • q
      have hp'_liq : p' ∈ liquidSlopeTriangle := by
        rcases hp with ⟨p1, p2, p3, p4, p5⟩
        rcases hm_liq with ⟨m1, m2, m3, m4, m5⟩
        rw [mem_liquidSlopeTriangle]
        simp only [p', Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
        refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
      have hq'_liq : q' ∈ liquidSlopeTriangle := by
        rcases hq with ⟨q1, q2, q3, q4, q5⟩
        rcases hm_liq with ⟨m1, m2, m3, m4, m5⟩
        rw [mem_liquidSlopeTriangle]
        simp only [q', Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
        refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
      have hpq'_ne : p' ≠ q' := by
        intro h
        apply hpq
        have h1 := congrArg Prod.fst h
        have h2 := congrArg Prod.snd h
        simp only [p', q', m, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
          smul_eq_mul] at h1 h2
        ext <;> linarith
      have hmid : (1 / 2 : ℝ) • p' + (1 / 2 : ℝ) • q' = m := by
        ext <;> simp only [p', q', m, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
          smul_eq_mul] <;> ring
      have hstrict := strictConcaveOn_lozengeSurfaceTension.2 hp'_liq hq'_liq hpq'_ne
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
      rw [hmid] at hstrict
      have hc1 := concaveOn_lozengeSurfaceTension.2 hp
        (liquidSlopeTriangle_subset_closedSlopeTriangle hm_liq) (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      have hc2 := concaveOn_lozengeSurfaceTension.2
        (liquidSlopeTriangle_subset_closedSlopeTriangle hm_liq) hq (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      simp only [smul_eq_mul] at hstrict hc1 hc2
      change (1 / 2 : ℝ) * lozengeSurfaceTension p + (1 / 2 : ℝ) * lozengeSurfaceTension m ≤
        lozengeSurfaceTension p' at hc1
      change (1 / 2 : ℝ) * lozengeSurfaceTension m + (1 / 2 : ℝ) * lozengeSurfaceTension q ≤
        lozengeSurfaceTension q' at hc2
      linarith
    have hm_cl : m ∈ closedSlopeTriangle :=
      convex_closedSlopeTriangle hp hq (by norm_num) (by norm_num) (by norm_num)
    have hm0 : lozengeSurfaceTension m = 0 :=
      lozengeSurfaceTension_eq_zero_of_boundary ⟨hm_cl, hm_not_liq⟩
    have hp0 : 0 ≤ lozengeSurfaceTension p := lozengeSurfaceTension_nonneg p
    have hq0 : 0 ≤ lozengeSurfaceTension q := lozengeSurfaceTension_nonneg q
    refine ⟨by linarith, by linarith, Or.inr hm0⟩

end PaperLib.Combinatorics.Tiling.Lozenge
