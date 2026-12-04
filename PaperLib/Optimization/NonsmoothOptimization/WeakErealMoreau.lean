/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.Nonconvex.WeaklyConvex
public import PaperLib.Optimization.NonsmoothOptimization.ExtendedWeakConvexity

import PaperLib.Optimization.VariationalAnalysis.LojasiewiczExponent
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Convex.EffectiveDomain

/-!
# Extended-Real Weak Convexity, Composite Sum Rules, and Hilbert Subdifferential Bridges

Paper-independent extensions of `ExtendedWeakConvexity`
(`NonsmoothOptimization.IsErealWeaklyConvex`) on real inner product and Hilbert spaces:

- **Structural calculus and geodesic equivalence**: convexity of the effective domain
  (`IsErealWeaklyConvex.convex_domain`), global modulus monotonicity (`IsErealWeaklyConvex.mono`),
  epigraph-convexity embedding (`IsErealWeaklyConvex.of_convex_epigraph`), and equivalence with
  `TauCeti.GeodesicallyConvex (-m)` (`isErealWeaklyConvex_iff_geodesicallyConvex`,
  `IsErealWeaklyConvex.geodesicallyConvex`).
- **Composite smooth-plus-convex regularity without global continuity**: weak convexity and global
  lower semicontinuity of `x ↦ (f x : EReal) + h x` when `f` is `L`-smooth only on `dom(h)`
  (`isErealWeaklyConvex_coe_add_of_isLipschitzGradOn`,
  `lowerSemicontinuous_coe_add_of_isLipschitzGradOn`).
- **Moreau envelope complements**: pointwise dominance
  (`moreauEnvelope_le_toReal_of_isErealWeaklyConvex`), proximal strong-subdifferential inclusion
  (`smul_sub_proximalMap_mem_strongSubdifferential`), and the multiplicative gradient Lipschitz
  modulus `τ⁻¹ * (1 + (1 - m * τ)⁻¹)`
  (`lipschitzWith_gradient_moreauEnvelope_mul_of_isErealWeaklyConvex`).
- **Hilbert limiting subdifferential identifications and composite sum rules**: convex-epigraph
  coincidence (`innerLimitingSubdiff_eq_subdifferential_of_convex`), strong-subdifferential
  coincidence (`innerLimitingSubdiff_eq_strongSubdifferential`), and exact composite sum rules
  (`mem_innerLimitingSubdiff_coe_add_iff_of_isLipschitzGradOn`,
  `mem_innerLimitingSubdiff_coe_add_iff_innerLimitingSubdiff_of_isLipschitzGradOn`).
- **Generic `[Nontrivial]` separation witnesses**:
  `exists_nontrivial_isErealWeaklyConvex_moreau` and `exists_nontrivial_not_isErealWeaklyConvex`.

## Main declarations

- `NonsmoothOptimization.IsErealWeaklyConvex.convex_domain`,
  `NonsmoothOptimization.IsErealWeaklyConvex.mono`,
  `NonsmoothOptimization.IsErealWeaklyConvex.of_convex_epigraph`,
  `NonsmoothOptimization.isErealWeaklyConvex_iff_geodesicallyConvex`,
  `NonsmoothOptimization.IsErealWeaklyConvex.geodesicallyConvex`.
- `NonsmoothOptimization.isErealWeaklyConvex_coe_add_of_isLipschitzGradOn`,
  `NonsmoothOptimization.lowerSemicontinuous_coe_add_of_isLipschitzGradOn`.
- `NonsmoothOptimization.moreauEnvelope_le_toReal_of_isErealWeaklyConvex`,
  `NonsmoothOptimization.smul_sub_proximalMap_mem_strongSubdifferential`,
  `NonsmoothOptimization.lipschitzWith_gradient_moreauEnvelope_mul_of_isErealWeaklyConvex`.
- `NonsmoothOptimization.innerLimitingSubdiff_eq_subdifferential_of_convex`,
  `NonsmoothOptimization.innerLimitingSubdiff_eq_strongSubdifferential`,
  `NonsmoothOptimization.mem_innerLimitingSubdiff_coe_add_iff_of_isLipschitzGradOn`,
  and `mem_innerLimitingSubdiff_coe_add_iff_innerLimitingSubdiff_of_isLipschitzGradOn`.
- `NonsmoothOptimization.exists_nontrivial_isErealWeaklyConvex_moreau`,
  `NonsmoothOptimization.exists_nontrivial_not_isErealWeaklyConvex`.
-/

public section

open Filter Set Topology
open scoped ENNReal NNReal RealInnerProductSpace Gradient

namespace NonsmoothOptimization

/-! ### Structural Calculus and Composite Regularity -/

section InnerProductEreal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma coe_mul_ne_top_of_nonneg_of_ne_top {a : ℝ} (ha : 0 ≤ a) {r : EReal}
    (hr : r ≠ ⊤) : (a : EReal) * r ≠ ⊤ := by
  rcases ha.eq_or_lt with rfl | ha_pos
  · simp
  · induction r using EReal.rec with
    | bot => rw [EReal.coe_mul_bot_of_pos ha_pos]; exact bot_ne_top
    | coe x => rw [← EReal.coe_mul]; exact EReal.coe_ne_top _
    | top => exact absurd rfl hr

/-- The effective domain `{x : H | φ x ≠ ⊤}` of a weakly convex extended-real functional is
convex. -/
theorem IsErealWeaklyConvex.convex_domain {m : ℝ} {φ : H → EReal}
    (h : IsErealWeaklyConvex m φ) : Convex ℝ {x : H | φ x ≠ ⊤} := by
  intro x hx y hy a b ha hb hab
  have hsec := (isErealWeaklyConvex_iff.1 h) x y a b ha hb hab
  have hrhs : (a : EReal) * φ x + (b : EReal) * φ y +
      (((m / 2) * a * b * ‖x - y‖ ^ 2 : ℝ) : EReal) ≠ ⊤ :=
    EReal.add_ne_top
      (EReal.add_ne_top (coe_mul_ne_top_of_nonneg_of_ne_top ha hx)
        (coe_mul_ne_top_of_nonneg_of_ne_top hb hy))
      (EReal.coe_ne_top _)
  exact ne_top_of_le_ne_top hrhs hsec

/-- Global monotonicity of `IsErealWeaklyConvex` in the modulus `m₁ ≤ m₂`. -/
theorem IsErealWeaklyConvex.mono {m₁ m₂ : ℝ} {φ : H → EReal}
    (h : IsErealWeaklyConvex m₁ φ) (hm : m₁ ≤ m₂) : IsErealWeaklyConvex m₂ φ :=
  IsErealWeaklyConvexOn.mono h hm

/-- Every extended-real functional avoiding `⊥` with convex real epigraph is `m`-weakly convex
for every `0 ≤ m`. -/
theorem IsErealWeaklyConvex.of_convex_epigraph {m : ℝ} {φ : H → EReal} (hm : 0 ≤ m)
    (hbot : ∀ x, φ x ≠ ⊥) (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) :
    IsErealWeaklyConvex m φ := by
  have h0 : IsErealWeaklyConvex 0 φ := by
    rw [isErealWeaklyConvex_def, ← convex_epigraph_add_half_norm_sq_iff convex_univ
      (fun z _ ↦ hbot z)]
    simpa only [zero_div, zero_mul, EReal.coe_zero, add_zero, mem_univ, true_and] using hconv
  exact h0.mono hm

/-- Characterization of `IsErealWeaklyConvex m φ` via `TauCeti.GeodesicallyConvex (-m)` when
`∀ x, φ x ≠ ⊥`. -/
theorem isErealWeaklyConvex_iff_geodesicallyConvex {m : ℝ} {φ : H → EReal}
    (hbot : ∀ x, φ x ≠ ⊥) :
    IsErealWeaklyConvex m φ ↔ TauCeti.GeodesicallyConvex (-m) φ := by
  rw [TauCeti.geodesicallyConvex_iff_convex_epigraph_sub hbot,
    isErealWeaklyConvex_def, ← convex_epigraph_add_half_norm_sq_iff (ρ := m) convex_univ
      (fun z _ ↦ hbot z)]
  have heq : {p : H × ℝ | p.1 ∈ (Set.univ : Set H) ∧
        φ p.1 + (((m / 2) * ‖p.1‖ ^ 2 : ℝ) : EReal) ≤ (p.2 : EReal)} =
      {p : H × ℝ | φ p.1 - (((-m / 2) * ‖p.1‖ ^ 2 : ℝ) : EReal) ≤ p.2} := by
    ext p
    simp only [Set.mem_ofPred_eq, mem_univ, true_and, sub_eq_add_neg, ← EReal.coe_neg]
    have hcoeff : -(-m / 2 * ‖p.1‖ ^ 2) = m / 2 * ‖p.1‖ ^ 2 := by ring
    rw [hcoeff]
  rw [heq]

/-- Every `IsErealWeaklyConvex m` functional avoiding `⊥` is `(-m)`-geodesically convex. -/
theorem IsErealWeaklyConvex.geodesicallyConvex {m : ℝ} {φ : H → EReal}
    (h : IsErealWeaklyConvex m φ) (hbot : ∀ x, φ x ≠ ⊥) :
    TauCeti.GeodesicallyConvex (-m) φ :=
  (isErealWeaklyConvex_iff_geodesicallyConvex hbot).1 h

/-- **Composite smooth-plus-convex weak convexity**: if `h : H → EReal` never takes `⊥` and has
convex epigraph, and `f : H → ℝ` is `L`-smooth on `dom(h) = {x | h x ≠ ⊤}`, then
`x ↦ (f x : EReal) + h x` is `IsErealWeaklyConvex L`. -/
theorem isErealWeaklyConvex_coe_add_of_isLipschitzGradOn {L : ℝ} {f : H → ℝ} {gradF : H → H}
    {h : H → EReal} (hbot : ∀ x, h x ≠ ⊥) (hconv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2})
    (hf : PaperLib.Optimization.IsLipschitzGradOn L f gradF {x | h x ≠ ⊤}) :
    IsErealWeaklyConvex L (fun x ↦ (f x : EReal) + h x) := by
  set C : Set H := {x : H | h x ≠ ⊤}
  have hC : Convex ℝ C := TauCeti.convex_setOf_ne_top hconv
  have hwc_f := (hf.isWeaklyConvexOn hC).convexOn
  have hconv_h := TauCeti.convexOn_toReal hconv hbot
  rw [isErealWeaklyConvex_iff]
  intro x y a b ha hb hab
  rcases ha.eq_or_lt with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    subst hb1
    simp
  rcases hb.eq_or_lt with rfl | hb_pos
  · have ha1 : a = 1 := by linarith
    subst ha1
    simp
  have hne_bot (z : H) : (f z : EReal) + h z ≠ ⊥ := fun hb_eq ↦
    (EReal.add_eq_bot_iff.1 hb_eq).elim (EReal.coe_ne_bot _) (hbot z)
  rcases eq_or_ne (h x) ⊤ with hxt | hxC
  · have hbn : (b : EReal) * ((f y : EReal) + h y) ≠ ⊥ := by
      cases hfy : (f y : EReal) + h y with
      | bot => exact absurd hfy (hne_bot y)
      | top => rw [EReal.coe_mul_top_of_pos hb_pos]; exact top_ne_bot
      | coe ry => rw [← EReal.coe_mul]; exact EReal.coe_ne_bot _
    have hadd_ne : (b : EReal) * ((f y : EReal) + h y) +
        (((L / 2) * a * b * ‖x - y‖ ^ 2 : ℝ) : EReal) ≠ ⊥ :=
      EReal.add_ne_bot_iff.2 ⟨hbn, EReal.coe_ne_bot _⟩
    rw [hxt, EReal.coe_add_top, EReal.coe_mul_top_of_pos ha_pos, add_assoc,
      EReal.top_add_of_ne_bot hadd_ne]
    exact le_top
  rcases eq_or_ne (h y) ⊤ with hyt | hyC
  · have han : (a : EReal) * ((f x : EReal) + h x) ≠ ⊥ := by
      rw [← EReal.coe_toReal hxC (hbot x), ← EReal.coe_add, ← EReal.coe_mul]
      exact EReal.coe_ne_bot _
    rw [hyt, EReal.coe_add_top, EReal.coe_mul_top_of_pos hb_pos,
      EReal.add_top_of_ne_bot han, EReal.top_add_coe]
    exact le_top
  have hzC : h (a • x + b • y) ≠ ⊤ := hC hxC hyC ha hb hab
  have hfc := hwc_f.2 hxC hyC ha hb hab
  have hhc := hconv_h.2 hxC hyC ha hb hab
  simp only [smul_eq_mul] at hfc hhc
  have hnorm_id : ‖a • x + b • y‖ ^ 2 = a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - a * b * ‖x - y‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb,
      mul_pow, mul_pow, real_inner_smul_left, real_inner_smul_right, norm_sub_sq_real]
    conv_rhs => rw [← mul_one (a * ‖x‖ ^ 2), ← mul_one (b * ‖y‖ ^ 2), ← hab]
    ring
  have hfc' : f (a • x + b • y) ≤ a * f x + b * f y + L / 2 * a * b * ‖x - y‖ ^ 2 := by
    have hid : a * (f x + L / 2 * ‖x‖ ^ 2) + b * (f y + L / 2 * ‖y‖ ^ 2) -
        L / 2 * (a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - a * b * ‖x - y‖ ^ 2) =
        a * f x + b * f y + L / 2 * a * b * ‖x - y‖ ^ 2 := by ring
    rw [hnorm_id] at hfc
    linarith
  have hdist : a * (f x + (h x).toReal) + b * (f y + (h y).toReal) =
      (a * f x + b * f y) + (a * (h x).toReal + b * (h y).toReal) := by ring
  rw [← EReal.coe_toReal hxC (hbot x), ← EReal.coe_toReal hyC (hbot y),
    ← EReal.coe_toReal hzC (hbot _), ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add,
    ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
  linarith [hfc', hhc, hdist]

/-- **Composite smooth-plus-convex lower semicontinuity**: if `h : H → EReal` never takes `⊥`, is
lower semicontinuous, and has convex epigraph, and `f : H → ℝ` is `L`-smooth on `{x | h x ≠ ⊤}`,
then `x ↦ (f x : EReal) + h x` is lower semicontinuous everywhere on `H` (without requiring global
continuity of `f`). -/
theorem lowerSemicontinuous_coe_add_of_isLipschitzGradOn {L : ℝ} {f : H → ℝ} {gradF : H → H}
    {h : H → EReal} (hbot : ∀ x, h x ≠ ⊥) (hlsc : LowerSemicontinuous h)
    (hconv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2})
    (hf : PaperLib.Optimization.IsLipschitzGradOn L f gradF {x | h x ≠ ⊤}) :
    LowerSemicontinuous (fun x ↦ (f x : EReal) + h x) := by
  intro x a ha
  set C : Set H := {y : H | h y ≠ ⊤}
  have hC : Convex ℝ C := TauCeti.convex_setOf_ne_top hconv
  by_cases hx : x ∈ C
  · have hx_eq : (f x : EReal) + h x = ((f x + (h x).toReal : ℝ) : EReal) := by
      conv_lhs => rw [← EReal.coe_toReal hx (hbot x)]
      rw [← EReal.coe_add]
    change a < (f x : EReal) + h x at ha; rw [hx_eq] at ha
    obtain ⟨r, har, hr_lt⟩ := EReal.exists_between_coe_real ha
    rw [EReal.coe_lt_coe_iff] at hr_lt
    let ε : ℝ := (f x + (h x).toReal - r) / 2
    have hε : 0 < ε := by dsimp [ε]; linarith
    have hf_ev : ∀ᶠ y in 𝓝 x, y ∈ C → f x - ε < f y := by
      rw [← eventually_nhdsWithin_iff]
      exact (hf.continuousOn x hx).eventually (Ioi_mem_nhds (by linarith))
    have hh_lt : (((h x).toReal - ε : ℝ) : EReal) < h x := by
      conv_rhs => rw [← EReal.coe_toReal hx (hbot x)]
      exact EReal.coe_lt_coe_iff.2 (by linarith)
    filter_upwards [hf_ev, hlsc x _ hh_lt] with y hyf hyh
    refine har.trans ?_
    by_cases hy : y ∈ C
    · rw [← EReal.coe_toReal hy (hbot y)] at hyh
      have hyh' := EReal.coe_lt_coe_iff.1 hyh
      rw [← EReal.coe_toReal hy (hbot y), ← EReal.coe_add, EReal.coe_lt_coe_iff]
      linarith [hyf hy, show ε = (f x + (h x).toReal - r) / 2 from rfl]
    · rw [not_not.1 hy, EReal.coe_add_top]; exact EReal.coe_lt_top r
  · have hxt : h x = ⊤ := not_not.1 hx
    change a < (f x : EReal) + h x at ha; rw [hxt, EReal.coe_add_top] at ha
    obtain ⟨r, har, _⟩ := EReal.exists_between_coe_real ha
    by_cases hne : (C ∩ Metric.ball x 1).Nonempty
    · obtain ⟨y₀, hy₀C, hy₀B⟩ := hne
      set M : ℝ := f y₀ - ‖gradF y₀‖ * 2 - 2 * L
      have hf_bdd : ∀ y ∈ C ∩ Metric.ball x 1, M ≤ f y := fun y ⟨hyC, hyB⟩ ↦ by
        have hdist : ‖y - y₀‖ ≤ 2 := by
          have hyx : ‖y - x‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hyB
          have hy₀x : ‖x - y₀‖ < 1 := by
            simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hy₀B
          calc ‖y - y₀‖ = ‖(y - x) + (x - y₀)‖ := by abel_nf
            _ ≤ ‖y - x‖ + ‖x - y₀‖ := norm_add_le _ _
            _ ≤ 2 := by linarith
        have hquad := (abs_le.1 (hf.abs_sub_sub_inner_le hC hy₀C hyC)).1
        have hcs : -⟪gradF y₀, y - y₀⟫ ≤ ‖gradF y₀‖ * 2 := by
          have h1 : -⟪gradF y₀, y - y₀⟫ ≤ ‖gradF y₀‖ * ‖y - y₀‖ := by
            rw [← inner_neg_left]
            exact (real_inner_le_norm (-gradF y₀) (y - y₀)).trans_eq (by rw [norm_neg])
          exact h1.trans (mul_le_mul_of_nonneg_left hdist (norm_nonneg _))
        have hsq : L / 2 * ‖y - y₀‖ ^ 2 ≤ 2 * L := by
          have h1 : ‖y - y₀‖ ^ 2 ≤ 2 ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hdist 2
          nlinarith [hf.nonneg]
        dsimp [M]; linarith
      have hh_ev : ∀ᶠ y in 𝓝 x, ((r - M : ℝ) : EReal) < h y :=
        hlsc x ((r - M : ℝ) : EReal)
          (by change ((r - M : ℝ) : EReal) < h x; rw [hxt]; exact EReal.coe_lt_top _)
      filter_upwards [Metric.ball_mem_nhds x zero_lt_one, hh_ev] with y hyB hyh
      refine har.trans ?_
      by_cases hy : y ∈ C
      · rw [← EReal.coe_toReal hy (hbot y)] at hyh
        have hyh' := EReal.coe_lt_coe_iff.1 hyh
        rw [← EReal.coe_toReal hy (hbot y), ← EReal.coe_add, EReal.coe_lt_coe_iff]
        linarith [hf_bdd y ⟨hy, hyB⟩]
      · rw [not_not.1 hy, EReal.coe_add_top]; exact EReal.coe_lt_top r
    · filter_upwards [Metric.ball_mem_nhds x zero_lt_one] with y hyB
      have hy : y ∉ C := fun hyC ↦ hne ⟨y, hyC, hyB⟩
      rw [not_not.1 hy, EReal.coe_add_top]; exact har.trans (EReal.coe_lt_top r)

private lemma mem_strongSubdifferential_coe_add_iff_of_isLipschitzGradOn {L : ℝ} {f : H → ℝ}
    {gradF : H → H} {h : H → EReal} (hbot : ∀ y, h y ≠ ⊥)
    (hconv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2})
    (hf : PaperLib.Optimization.IsLipschitzGradOn L f gradF {y | h y ≠ ⊤}) {x v : H} :
    v ∈ TauCeti.strongSubdifferential (-L) (fun y ↦ (f y : EReal) + h y) x ↔
      v - gradF x ∈ TauCeti.subdifferential (innerₗ H) h x := by
  set C : Set H := {y : H | h y ≠ ⊤}
  have hC : Convex ℝ C := TauCeti.convex_setOf_ne_top hconv
  have hconv_h := TauCeti.convexOn_toReal hconv hbot
  have hbot_sum (y : H) : (f y : EReal) + h y ≠ ⊥ := fun hb ↦
    (EReal.add_eq_bot_iff.1 hb).elim (EReal.coe_ne_bot _) (hbot y)
  have hx_top_iff : (f x : EReal) + h x ≠ ⊤ ↔ x ∈ C := by
    refine ⟨fun ht hxt ↦ ht ?_, fun hxC ↦ ?_⟩
    · rw [hxt, EReal.coe_add_top]
    · rw [← EReal.coe_toReal hxC (hbot x), ← EReal.coe_add]
      exact EReal.coe_ne_top _
  rw [TauCeti.mem_strongSubdifferential_iff, TauCeti.mem_subdifferential_iff]
  constructor
  · rintro ⟨_, hxt, hle⟩
    have hxC : x ∈ C := hx_top_iff.1 hxt
    refine ⟨hbot x, hxC, fun y ↦ ?_⟩
    rcases eq_or_ne (h y) ⊤ with hyt | hyC
    · rw [hyt]; exact le_top
    have hlim : Tendsto (slope (fun t : ℝ ↦ f (x + t • (y - x))) 0) (𝓝[>] (0 : ℝ))
        (𝓝 ⟪gradF x, y - x⟫) := by
      have hpath : HasDerivAt (fun t : ℝ ↦ x + t • (y - x)) (y - x) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (y - x)).const_add x
      have hfx : HasFDerivAt f (innerSL ℝ (gradF x)) (x + (0 : ℝ) • (y - x)) := by
        simpa only [zero_smul, add_zero] using hf.hasFDerivAt hxC
      have hd : HasDerivAt (fun t : ℝ ↦ f (x + t • (y - x))) ⟪gradF x, y - x⟫ 0 := by
        have hcomp := hfx.comp_hasDerivAt 0 hpath
        simpa [Function.comp_def, innerSL_apply_apply] using hcomp
      exact (hasDerivAt_iff_tendsto_slope.1 hd).mono_left
        (nhdsWithin_mono 0 fun _ ht ↦ ne_of_gt (mem_Ioi.1 ht))
    have hev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
        ⟪v, y - x⟫ - (L / 2) * t * ‖y - x‖ ^ 2 ≤
          slope (fun s : ℝ ↦ f (x + s • (y - x))) 0 t + ((h y).toReal - (h x).toReal) := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
      have ht_pos : 0 < t := ht.1
      have h1t : 0 ≤ 1 - t := sub_nonneg.2 ht.2.le
      set yt : H := (1 - t) • x + t • y
      have hyt_eq : yt = x + t • (y - x) := by
        dsimp only [yt]; rw [sub_smul, one_smul, smul_sub]; abel
      have hytC : yt ∈ C := hC hxC hyC h1t ht_pos.le (sub_add_cancel 1 t)
      have hle_t := hle yt
      rw [← EReal.coe_toReal hxC (hbot x), ← EReal.coe_toReal hytC (hbot yt),
        ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hle_t
      have hhc := hconv_h.2 hxC hyC h1t ht_pos.le (sub_add_cancel 1 t)
      simp only [smul_eq_mul] at hhc
      change (h yt).toReal ≤ (1 - t) * (h x).toReal + t * (h y).toReal at hhc
      have hsub_eq : yt - x = t • (y - x) := by rw [hyt_eq, add_sub_cancel_left]
      rw [hsub_eq, real_inner_smul_right, norm_smul, Real.norm_of_nonneg ht_pos.le, mul_pow]
        at hle_t
      have hmul : t * (⟪v, y - x⟫ - L / 2 * t * ‖y - x‖ ^ 2) ≤
          t * (slope (fun s : ℝ ↦ f (x + s • (y - x))) 0 t + ((h y).toReal - (h x).toReal)) := by
        rw [slope_def_field, sub_zero, zero_smul, add_zero, ← hyt_eq]
        have hc : t * ((f yt - f x) / t) = f yt - f x := mul_div_cancel₀ _ ht_pos.ne'
        linarith
      exact le_of_mul_le_mul_left hmul ht_pos
    have hlhs : Tendsto (fun t : ℝ ↦ ⟪v, y - x⟫ - (L / 2) * t * ‖y - x‖ ^ 2)
        (𝓝[>] (0 : ℝ)) (𝓝 ⟪v, y - x⟫) := by
      simpa using ((by fun_prop : Continuous fun t : ℝ ↦
        ⟪v, y - x⟫ - (L / 2) * t * ‖y - x‖ ^ 2).tendsto 0).mono_left nhdsWithin_le_nhds
    have hrhs := hlim.add_const ((h y).toReal - (h x).toReal)
    have hres := le_of_tendsto_of_tendsto hlhs hrhs hev
    rw [← EReal.coe_toReal hxC (hbot x), ← EReal.coe_toReal hyC (hbot y), ← EReal.coe_add,
      EReal.coe_le_coe_iff, innerₗ_apply_apply, real_inner_comm (v - gradF x) (y - x),
      inner_sub_left]
    linarith
  · rintro ⟨_, hxC, hle⟩
    refine ⟨hbot_sum x, hx_top_iff.2 hxC, fun y ↦ ?_⟩
    rcases eq_or_ne (h y) ⊤ with hyt | hyC
    · rw [hyt, EReal.coe_add_top]; exact le_top
    have hle_y := hle y
    rw [← EReal.coe_toReal hxC (hbot x), ← EReal.coe_toReal hyC (hbot y), ← EReal.coe_add,
      ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
    rw [← EReal.coe_toReal hxC (hbot x), ← EReal.coe_toReal hyC (hbot y), ← EReal.coe_add,
      EReal.coe_le_coe_iff, innerₗ_apply_apply, real_inner_comm (v - gradF x) (y - x),
      inner_sub_left] at hle_y
    have hquad := (abs_le.1 (hf.abs_sub_sub_inner_le hC hxC hyC)).1
    linarith

end InnerProductEreal

/-! ### Weakly Convex Moreau Envelope Complements -/

section WeakErealMoreauComplements

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Pointwise dominance `TauCeti.moreauEnvelope φ τ x ≤ (φ x).toReal` on the effective domain. -/
theorem moreauEnvelope_le_toReal_of_isErealWeaklyConvex {m : ℝ} {φ : H → EReal}
    {τ : ℝ≥0} (hφ : TauCeti.IsProper φ) (hlsc : LowerSemicontinuous φ)
    (hwc : IsErealWeaklyConvex m φ) (hτ : 0 < τ) (hmτ : 0 < 1 - m * (τ : ℝ))
    {x : H} (hx : φ x ≠ ⊤) :
    TauCeti.moreauEnvelope φ τ x ≤ (φ x).toReal := by
  simpa using moreauEnvelope_le_toReal_add_div_of_isErealWeaklyConvex hφ hlsc hwc hτ hmτ x hx

/-- **Proximal strong-subdifferential inclusion**:
`(τ : ℝ)⁻¹ • (x - proximalMap φ τ x) ∈ strongSubdifferential (-m) φ (proximalMap φ τ x)`. -/
theorem smul_sub_proximalMap_mem_strongSubdifferential {m : ℝ} {φ : H → EReal}
    {τ : ℝ≥0} (hφ : TauCeti.IsProper φ) (hlsc : LowerSemicontinuous φ)
    (hwc : IsErealWeaklyConvex m φ) (hτ : 0 < τ) (hmτ : 0 < 1 - m * (τ : ℝ)) (x : H) :
    (τ : ℝ)⁻¹ • (x - TauCeti.proximalMap φ τ x) ∈
      TauCeti.strongSubdifferential (-m) φ (TauCeti.proximalMap φ τ x) :=
  TauCeti.smul_sub_mem_strongSubdifferential_of_mem_moreauYosidaResolvent hφ
    (hwc.geodesicallyConvex hφ.ne_bot) hτ (by linarith)
    (proximalMap_mem_moreauYosidaResolvent_of_isErealWeaklyConvex hφ hlsc hwc hτ hmτ x)

/-- Multiplicative Lipschitz constant `τ⁻¹ * (1 + (1 - m * τ)⁻¹)` for the Moreau envelope
gradient. -/
theorem lipschitzWith_gradient_moreauEnvelope_mul_of_isErealWeaklyConvex {m : ℝ} {φ : H → EReal}
    {τ : ℝ≥0} (hφ : TauCeti.IsProper φ) (hlsc : LowerSemicontinuous φ)
    (hwc : IsErealWeaklyConvex m φ) (hτ : 0 < τ) (hmτ : 0 < 1 - m * (τ : ℝ)) :
    LipschitzWith (Real.toNNReal ((τ : ℝ)⁻¹ * (1 + (1 - m * (τ : ℝ))⁻¹)))
      (∇ (TauCeti.moreauEnvelope φ τ)) := by
  have hτ' : (0 : ℝ) < τ := NNReal.coe_pos.2 hτ
  have hmax : max (τ : ℝ)⁻¹ (|m| / (1 - m * (τ : ℝ))) ≤
      (τ : ℝ)⁻¹ * (1 + (1 - m * (τ : ℝ))⁻¹) := by
    refine max_le ?_ ?_
    · have h1 : (1 : ℝ) ≤ 1 + (1 - m * (τ : ℝ))⁻¹ := le_add_of_nonneg_right (inv_nonneg.2 hmτ.le)
      simpa using mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hτ'.le)
    · rw [div_le_iff₀ hmτ]
      have hmul : (τ : ℝ)⁻¹ * (1 + (1 - m * (τ : ℝ))⁻¹) * (1 - m * (τ : ℝ)) =
          (2 - m * (τ : ℝ)) * (τ : ℝ)⁻¹ := by
        have h1 : (1 + (1 - m * (τ : ℝ))⁻¹) * (1 - m * (τ : ℝ)) = 2 - m * (τ : ℝ) := by
          rw [add_mul, one_mul, inv_mul_cancel₀ hmτ.ne']
          ring
        rw [mul_assoc, h1, mul_comm]
      rw [hmul, le_mul_inv_iff₀ hτ']
      rcases le_total 0 m with hm | hm
      · rw [abs_of_nonneg hm]
        linarith
      · rw [abs_of_nonpos hm]
        linarith
  exact (lipschitzWith_gradient_moreauEnvelope_of_isErealWeaklyConvex hφ hlsc hwc hτ hmτ).weaken
    (Real.toNNReal_mono hmax)

end WeakErealMoreauComplements

/-! ### Limiting Subdifferential Identification and Composite Sum Rule -/

section WeakErealLimitingSubdiff

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- On a Hilbert space `H`, for any extended-real functional `φ : H → EReal` with convex real
epigraph, `VariationalAnalysis.innerLimitingSubdiff φ x` coincides with
`TauCeti.subdifferential (innerₗ H) φ x`. -/
theorem innerLimitingSubdiff_eq_subdifferential_of_convex {φ : H → EReal}
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (x : H) :
    VariationalAnalysis.innerLimitingSubdiff φ x = TauCeti.subdifferential (innerₗ H) φ x := by
  ext v
  rw [VariationalAnalysis.mem_innerLimitingSubdiff_iff,
    show innerSL ℝ v = InnerProductSpace.toDual ℝ H v from rfl]
  exact VariationalAnalysis.toDual_mem_limitingSubdiff_iff_mem_subdifferential hconv

/-- **Limiting subdifferential equals strong subdifferential for extended-real weakly convex
functionals**: on a Hilbert space `H`, if `∀ z, φ z ≠ ⊥` and `IsErealWeaklyConvex m φ`, then
`VariationalAnalysis.innerLimitingSubdiff φ x = TauCeti.strongSubdifferential (-m) φ x`. -/
theorem innerLimitingSubdiff_eq_strongSubdifferential {m : ℝ} {φ : H → EReal}
    (hbot : ∀ z : H, φ z ≠ ⊥) (hwc : IsErealWeaklyConvex m φ) (x : H) :
    VariationalAnalysis.innerLimitingSubdiff φ x = TauCeti.strongSubdifferential (-m) φ x := by
  ext v
  rw [mem_innerLimitingSubdiff_iff_mem_subdifferential_add_half_norm_sq hbot hwc,
    TauCeti.mem_strongSubdifferential_iff_mem_subdifferential_sub, neg_smul, sub_neg_eq_add]
  have hfun : (fun z : H ↦ φ z + (((m / 2) * ‖z‖ ^ 2 : ℝ) : EReal)) =
      fun z : H ↦ φ z - (((-m / 2) * ‖z‖ ^ 2 : ℝ) : EReal) := by
    ext z
    rw [sub_eq_add_neg, ← EReal.coe_neg, show -((-m / 2) * ‖z‖ ^ 2) = (m / 2) * ‖z‖ ^ 2 by ring]
  rw [hfun]

/-- **Composite limiting-subdifferential sum rule (convex subdifferential target)**: if `h` never
takes `⊥` and has convex epigraph, and `f` is `L`-smooth on `{y | h y ≠ ⊤}`, then `v` lies in
`innerLimitingSubdiff (fun y ↦ (f y : EReal) + h y) x` iff
`v - gradF x ∈ subdifferential (innerₗ H) h x`. -/
theorem mem_innerLimitingSubdiff_coe_add_iff_of_isLipschitzGradOn {L : ℝ} {f : H → ℝ}
    {gradF : H → H} {h : H → EReal} (hbot : ∀ y, h y ≠ ⊥)
    (hconv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2})
    (hf : PaperLib.Optimization.IsLipschitzGradOn L f gradF {y | h y ≠ ⊤}) {x v : H} :
    v ∈ VariationalAnalysis.innerLimitingSubdiff (fun y ↦ (f y : EReal) + h y) x ↔
      v - gradF x ∈ TauCeti.subdifferential (innerₗ H) h x := by
  have hbot_sum : ∀ z : H, (f z : EReal) + h z ≠ ⊥ := fun z hb ↦
    (EReal.add_eq_bot_iff.1 hb).elim (EReal.coe_ne_bot _) (hbot z)
  rw [innerLimitingSubdiff_eq_strongSubdifferential hbot_sum
    (isErealWeaklyConvex_coe_add_of_isLipschitzGradOn hbot hconv hf)]
  exact mem_strongSubdifferential_coe_add_iff_of_isLipschitzGradOn hbot hconv hf

/-- **Composite limiting-subdifferential sum rule (limiting subdifferential target)**: under the
hypotheses of `mem_innerLimitingSubdiff_coe_add_iff_of_isLipschitzGradOn`,
`v ∈ innerLimitingSubdiff (fun y ↦ (f y : EReal) + h y) x ↔ v - gradF x ∈ innerLimitingSubdiff h x`.
-/
theorem mem_innerLimitingSubdiff_coe_add_iff_innerLimitingSubdiff_of_isLipschitzGradOn
    {L : ℝ} {f : H → ℝ} {gradF : H → H} {h : H → EReal} (hbot : ∀ y, h y ≠ ⊥)
    (hconv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2})
    (hf : PaperLib.Optimization.IsLipschitzGradOn L f gradF {y | h y ≠ ⊤}) {x v : H} :
    v ∈ VariationalAnalysis.innerLimitingSubdiff (fun y ↦ (f y : EReal) + h y) x ↔
      v - gradF x ∈ VariationalAnalysis.innerLimitingSubdiff h x := by
  rw [mem_innerLimitingSubdiff_coe_add_iff_of_isLipschitzGradOn hbot hconv hf,
    innerLimitingSubdiff_eq_subdifferential_of_convex hconv x]

end WeakErealLimitingSubdiff

/-! ### Non-Vacuity and Separation Witnesses -/

section Witnesses

/-- **Positive `[Nontrivial]` witness**: on any nontrivial real Hilbert space `H`,
`φ(x) = δ_{B(0, 1)}(x) - ½ ‖x‖²` is proper, lower semicontinuous, `1`-weakly convex, NOT
`0`-weakly convex, and at `τ = 1 / 2` its Moreau envelope satisfies the exact gradient formula
and proximal subgradient inclusion in both `strongSubdifferential (-1)` and
`innerLimitingSubdiff`. -/
theorem exists_nontrivial_isErealWeaklyConvex_moreau (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [Nontrivial H] :
    ∃ φ : H → EReal,
      (∀ x, φ x = VariationalAnalysis.charIndicator (Metric.closedBall 0 1) x -
        ((1 / 2 * ‖x‖ ^ 2 : ℝ) : EReal)) ∧
      TauCeti.IsProper φ ∧ LowerSemicontinuous φ ∧
      IsErealWeaklyConvex 1 φ ∧ ¬ IsErealWeaklyConvex 0 φ ∧
      ∀ x : H,
        HasGradientAt (TauCeti.moreauEnvelope φ (1 / 2))
          (((1 / 2 : ℝ≥0) : ℝ)⁻¹ • (x - TauCeti.proximalMap φ (1 / 2) x)) x ∧
        ((1 / 2 : ℝ≥0) : ℝ)⁻¹ • (x - TauCeti.proximalMap φ (1 / 2) x) ∈
          TauCeti.strongSubdifferential (-1) φ (TauCeti.proximalMap φ (1 / 2) x) ∧
        ((1 / 2 : ℝ≥0) : ℝ)⁻¹ • (x - TauCeti.proximalMap φ (1 / 2) x) ∈
          VariationalAnalysis.innerLimitingSubdiff φ (TauCeti.proximalMap φ (1 / 2) x) := by
  let φ : H → EReal := fun x ↦
    VariationalAnalysis.charIndicator (Metric.closedBall 0 1) x - ((1 / 2 * ‖x‖ ^ 2 : ℝ) : EReal)
  have hprop : TauCeti.IsProper φ := by
    rw [TauCeti.isProper_iff]
    refine ⟨fun x ↦ ?_, 0, by simp [φ]⟩
    dsimp only [φ]
    by_cases hx : x ∈ Metric.closedBall (0 : H) 1
    · rw [VariationalAnalysis.charIndicator_of_mem hx, zero_sub, ← EReal.coe_neg]
      exact EReal.coe_ne_bot _
    · rw [VariationalAnalysis.charIndicator_of_notMem hx, EReal.top_sub_coe]; exact top_ne_bot
  have hlsc : LowerSemicontinuous φ := by
    have hcont : Continuous (fun x : H ↦ ((-(1 / 2 * ‖x‖ ^ 2) : ℝ) : EReal)) :=
      continuous_coe_real_ereal.comp ((continuous_const.mul (continuous_norm.pow 2)).neg)
    have hadd := (VariationalAnalysis.lowerSemicontinuous_charIndicator_iff.2
      (Metric.isClosed_closedBall (x := (0 : H)) (ε := 1))).add'
      hcont.lowerSemicontinuous fun _ ↦
      EReal.continuousAt_add (.inr (EReal.coe_ne_bot _)) (.inr (EReal.coe_ne_top _))
    simpa [φ, sub_eq_add_neg, EReal.coe_neg] using hadd
  have hwc1 : IsErealWeaklyConvex 1 φ := by
    have heq : {p : H × ℝ | p.1 ∈ (Set.univ : Set H) ∧
          φ p.1 + (((1 / 2 : ℝ) * ‖p.1‖ ^ 2 : ℝ) : EReal) ≤ (p.2 : EReal)} =
        {p : H × ℝ | VariationalAnalysis.charIndicator (Metric.closedBall 0 1) p.1 ≤ p.2} := by
      ext p; simp only [φ, Set.mem_ofPred_eq, mem_univ, true_and]
      by_cases hp : p.1 ∈ Metric.closedBall (0 : H) 1
      · rw [VariationalAnalysis.charIndicator_of_mem hp, zero_sub, ← EReal.coe_neg,
          ← EReal.coe_add, neg_add_cancel, EReal.coe_zero]
      · rw [VariationalAnalysis.charIndicator_of_notMem hp, EReal.top_sub_coe, EReal.top_add_coe]
    rw [isErealWeaklyConvex_def,
      ← convex_epigraph_add_half_norm_sq_iff (ρ := 1) convex_univ (fun z _ ↦ hprop.ne_bot z), heq]
    exact VariationalAnalysis.convex_epigraph_charIndicator_iff.2 (convex_closedBall 0 1)
  have hnot0 : ¬ IsErealWeaklyConvex 0 φ := by
    intro h0; obtain ⟨u, hu⟩ := exists_ne (0 : H); have hu_pos : 0 < ‖u‖ := norm_pos_iff.2 hu
    let u₀ : H := ‖u‖⁻¹ • u
    have hu₀_norm : ‖u₀‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hu_pos.le), inv_mul_cancel₀ hu_pos.ne']
    have hu₀_mem : u₀ ∈ Metric.closedBall (0 : H) 1 := by
      simp [Metric.mem_closedBall, dist_zero_right, hu₀_norm]
    have hneg_mem : -u₀ ∈ Metric.closedBall (0 : H) 1 := by
      simp [Metric.mem_closedBall, dist_zero_right, hu₀_norm]
    have hmid : (1 / 2 : ℝ) • u₀ + (1 / 2 : ℝ) • (-u₀) = 0 := by
      rw [smul_neg, ← sub_eq_add_neg, sub_self]
    have hφ0 : φ 0 = 0 := by simp [φ]
    have hφu : φ u₀ = -((1 / 2 : ℝ) : EReal) := by simp [φ, hu₀_norm]
    have hφnu : φ (-u₀) = -((1 / 2 : ℝ) : EReal) := by simp [φ, hu₀_norm]
    have hsec := (isErealWeaklyConvex_iff.1 h0) u₀ (-u₀) (1 / 2) (1 / 2)
      (by norm_num) (by norm_num) (by norm_num)
    rw [hmid, hφ0, hφu, hφnu, zero_div, zero_mul, zero_mul, zero_mul,
      EReal.coe_zero, add_zero, ← EReal.coe_neg, ← EReal.coe_mul,
      ← EReal.coe_add, ← EReal.coe_zero, EReal.coe_le_coe_iff] at hsec
    norm_num at hsec
  have hmτ : (0 : ℝ) < 1 - 1 * ((1 / 2 : ℝ≥0) : ℝ) := by norm_num
  have hτ : (0 : ℝ≥0) < 1 / 2 := by norm_num
  exact ⟨φ, fun _ ↦ rfl, hprop, hlsc, hwc1, hnot0, fun x ↦
    ⟨hasGradientAt_moreauEnvelope_of_isErealWeaklyConvex hprop hlsc hwc1 hτ hmτ x,
     smul_sub_proximalMap_mem_strongSubdifferential hprop hlsc hwc1 hτ hmτ x,
     smul_sub_proximalMap_mem_innerLimitingSubdiff hprop hlsc hwc1 hτ hmτ x⟩⟩

/-- **Negative `[Nontrivial]` witness**: on any nontrivial real inner product space `E`, the
continuous concave cone `x ↦ (-‖x‖ : EReal)` fails `IsErealWeaklyConvex m` for every `m : ℝ`. -/
theorem exists_nontrivial_not_isErealWeaklyConvex (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Nontrivial E] :
    ∃ φ : E → EReal, (∀ x, φ x = (-‖x‖ : EReal)) ∧ ∀ m : ℝ, ¬ IsErealWeaklyConvex m φ := by
  obtain ⟨u, hu⟩ := exists_ne (0 : E)
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.2 hu
  refine ⟨fun x ↦ (-‖x‖ : EReal), fun _ ↦ rfl, fun m hm ↦ ?_⟩
  let t : ℝ := 1 / ((|m| + 1) * ‖u‖); have ht_pos : 0 < t := by positivity
  have htu : t * ‖u‖ = 1 / (|m| + 1) := by dsimp [t]; field_simp
  have hsec := (isErealWeaklyConvex_iff.1 hm) (t • u) (-(t • u)) (1 / 2) (1 / 2)
    (by norm_num) (by norm_num) (by norm_num)
  have hdiff_norm : ‖t • u - -(t • u)‖ = 2 * (t * ‖u‖) := by
    rw [sub_neg_eq_add, ← two_smul ℝ (t • u), norm_smul, norm_smul,
      Real.norm_of_nonneg (by norm_num), Real.norm_of_nonneg ht_pos.le]
  simp only [smul_neg, add_neg_cancel, norm_zero, EReal.coe_zero, neg_zero] at hsec
  rw [hdiff_norm, norm_neg, norm_smul, Real.norm_of_nonneg ht_pos.le] at hsec
  simp only [← EReal.coe_neg, ← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_zero,
    EReal.coe_le_coe_iff] at hsec
  have hm_le : m / 2 * (t * ‖u‖) ≤ 1 / 2 := by
    rw [htu]
    have h1 : |m| / (|m| + 1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith [abs_nonneg m])
    have h2 := mul_le_mul_of_nonneg_right (le_abs_self m) (by positivity : 0 ≤ (|m| + 1)⁻¹)
    linarith [show m / 2 * (1 / (|m| + 1)) = (m * (|m| + 1)⁻¹) / 2 by ring,
      show |m| / (|m| + 1) / 2 = (|m| * (|m| + 1)⁻¹) / 2 by ring]
  nlinarith [mul_pos ht_pos hu_pos]

end Witnesses

end NonsmoothOptimization
