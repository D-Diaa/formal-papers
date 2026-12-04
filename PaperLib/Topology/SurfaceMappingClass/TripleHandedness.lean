module

public import PaperLib.Topology.SurfaceMappingClass.BoundaryOrientation
public import PaperLib.Topology.SurfaceMappingClass.HyperbolicAxes
public import PaperLib.Topology.SurfaceMappingClass.HyperbolicHexagon

import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Handedness Dichotomy for Non-Separating Hyperbolic Triples

This module proves the orientation dichotomy and translation-sign criterion for any non-separating
triple `u * v * w = 1` of hyperbolic elements in `PSL(2, ℝ)`:

1. `isCCWInwardTriple_of_endpoints_eq` and `hyperbolicAxis_inv_endpoints`: endpoint invariance of
   `IsCCWInwardTriple` and reversal of ideal endpoints for `g⁻¹`.
2. `tau_neg_of_isCCWInwardTriple`: on any counterclockwise inward triple with `u * v * w = 1`, the
   translation parameters along the inwardly oriented axes are strictly negative.
3. `isCCWInwardTriple_mul_pslS_dichotomy`: either `(axis u * pslS, axis v * pslS, axis w * pslS)`
   is `IsCCWInwardTriple` or its reversed inverse triple is `IsCCWInwardTriple`, characterized by
   `attractingFixedPoint v ∈ boundaryLeftHalfPlane (axis u * pslS)`.
-/

public section

noncomputable section

open Metric MulAction Set Topology UpperHalfPlane
open scoped MatrixGroups OnePoint Pointwise Real

namespace TauCeti.UpperHalfPlane

open Matrix.SpecialLinearGroup (dilation dilation_add dilation_inv dilation_zero
  pslMk_rotation_pi_div_two rotation rotation_add)

private theorem pslS_mul_dilation' (s : ℝ) : pslS * ↑(dilation s) = ↑(dilation (-s)) * pslS := by
  rw [← pslS_mul_dilation_mul_pslS, mul_assoc, mul_assoc, pslS_mul_self, mul_one]

private theorem dilation_psl_inv (s : ℝ) :
    ((↑(dilation s) : PSL(2, ℝ)))⁻¹ = ↑(dilation (-s)) := by
  rw [← QuotientGroup.mk_inv, dilation_inv]

/-- `IsCCWInwardTriple` depends only on the ordered pairs of ideal endpoints `(g • 0, g • ∞)`. -/
theorem isCCWInwardTriple_of_endpoints_eq {g₀ g₁ g₂ g₀' g₁' g₂' : PSL(2, ℝ)}
    (h0a : g₀' • ((0 : ℝ) : OnePoint ℝ) = g₀ • ((0 : ℝ) : OnePoint ℝ))
    (h0b : g₀' • (∞ : OnePoint ℝ) = g₀ • (∞ : OnePoint ℝ))
    (h1a : g₁' • ((0 : ℝ) : OnePoint ℝ) = g₁ • ((0 : ℝ) : OnePoint ℝ))
    (h1b : g₁' • (∞ : OnePoint ℝ) = g₁ • (∞ : OnePoint ℝ))
    (h2a : g₂' • ((0 : ℝ) : OnePoint ℝ) = g₂ • ((0 : ℝ) : OnePoint ℝ))
    (h2b : g₂' • (∞ : OnePoint ℝ) = g₂ • (∞ : OnePoint ℝ))
    (h : IsCCWInwardTriple g₀ g₁ g₂) : IsCCWInwardTriple g₀' g₁' g₂' := by
  obtain ⟨u, a₁, b₁, a₂, b₂, ha₁, hab₁, hb₁a₂, hab₂, hg0, hg10, hg1i, hg20, hg2i⟩ :=
    (isCCWInwardTriple_def g₀ g₁ g₂).1 h
  obtain ⟨s, hs⟩ := exists_eq_mul_dilation_of_smul_zero_eq_of_smul_infty_eq h0a.symm h0b.symm
  let e := Real.exp s
  have he_pos : 0 < e := Real.exp_pos s
  let u' : PSL(2, ℝ) := ↑(dilation s) * u
  have hu'0 : u' * g₀' = pslS := by
    rw [show u' * g₀' = ↑(dilation s) * (u * g₀) * ↑(dilation s) by
      dsimp only [u']; rw [hs]; group, hg0, mul_assoc, pslS_mul_dilation', ← mul_assoc,
      ← QuotientGroup.mk_mul, ← dilation_add, add_neg_cancel, dilation_zero,
      QuotientGroup.mk_one, one_mul]
  have hact : ∀ {g g' : PSL(2, ℝ)} {ξ : OnePoint ℝ} {a : ℝ},
      g' • ξ = g • ξ → (u * g) • ξ = (a : OnePoint ℝ) →
      (u' * g') • ξ = ((e * a : ℝ) : OnePoint ℝ) := by
    intro g g' ξ a heq ha
    calc (u' * g') • ξ = (↑(dilation s) : PSL(2, ℝ)) • (u • (g' • ξ)) := by
            dsimp only [u']; rw [mul_smul, mul_smul]
      _ = (↑(dilation s) : PSL(2, ℝ)) • ((u * g) • ξ) := by rw [heq, mul_smul]
      _ = ((e * a : ℝ) : OnePoint ℝ) := by rw [ha, dilation_smul_coe]
  exact (isCCWInwardTriple_def g₀' g₁' g₂').2
    ⟨u', e * a₁, e * b₁, e * a₂, e * b₂, mul_pos he_pos ha₁,
      mul_lt_mul_of_pos_left hab₁ he_pos, mul_lt_mul_of_pos_left hb₁a₂ he_pos,
      mul_lt_mul_of_pos_left hab₂ he_pos, hu'0,
      hact h1a hg10, hact h1b hg1i, hact h2a hg20, hact h2b hg2i⟩

/-- `boundaryLeftHalfPlane (g * pslS)` is the complement of `boundaryLeftHalfPlane g` inside
`{g • 0, g • ∞}ᶜ`. -/
theorem mem_boundaryLeftHalfPlane_mul_pslS_iff {g : PSL(2, ℝ)} {ξ : OnePoint ℝ}
    (h0 : ξ ≠ g • ((0 : ℝ) : OnePoint ℝ)) (hinf : ξ ≠ g • (∞ : OnePoint ℝ)) :
    ξ ∈ boundaryLeftHalfPlane (g * pslS) ↔ ξ ∉ boundaryLeftHalfPlane g := by
  have h1 : ξ ∈ boundaryLeftHalfPlane (g * pslS) ↔ g⁻¹ • ξ ∈ boundaryLeftHalfPlane pslS := by
    rw [← inv_mul_cancel_left g pslS, ← smul_boundaryLeftHalfPlane g⁻¹ (g * pslS),
      mem_smul_set_iff_inv_smul_mem, inv_inv, inv_mul_cancel_left, smul_inv_smul]
  have h2 : ξ ∈ boundaryLeftHalfPlane g ↔ g⁻¹ • ξ ∈ boundaryLeftHalfPlane 1 := by
    rw [← inv_mul_cancel g, ← smul_boundaryLeftHalfPlane g⁻¹ g,
      mem_smul_set_iff_inv_smul_mem, inv_inv, smul_inv_smul]
  rw [h1, h2]
  have hη0 : g⁻¹ • ξ ≠ ((0 : ℝ) : OnePoint ℝ) := fun h ↦ h0 (by rw [← smul_inv_smul g ξ, h])
  have hηinf : g⁻¹ • ξ ≠ ∞ := fun h ↦ hinf (by rw [← smul_inv_smul g ξ, h])
  obtain ⟨x, hx⟩ : ∃ x : ℝ, g⁻¹ • ξ = (x : OnePoint ℝ) := by
    rcases h : g⁻¹ • ξ with _ | x
    · exact absurd h hηinf
    · exact ⟨x, rfl⟩
  rw [hx, coe_mem_boundaryLeftHalfPlane_iff, coe_mem_boundaryLeftHalfPlane_iff,
    sideForm_pslS, sideForm_one, Complex.ofReal_re]
  have hx0 : x ≠ 0 := fun h ↦ hη0 (hx.trans (by rw [h]))
  constructor
  · intro hp hn; linarith
  · intro hnot; push Not at hnot; exact neg_lt_zero.2 (lt_of_le_of_ne hnot hx0.symm)

/-- `hyperbolicAxis (isHyperbolic_inv_iff.2 hg)` has the exact same ideal endpoints as
`hyperbolicAxis hg * pslS`. -/
theorem hyperbolicAxis_inv_endpoints {g : PSL(2, ℝ)} (hg : IsHyperbolic g) :
    hyperbolicAxis (isHyperbolic_inv_iff.2 hg) • ((0 : ℝ) : OnePoint ℝ) =
      (hyperbolicAxis hg * pslS) • ((0 : ℝ) : OnePoint ℝ) ∧
    hyperbolicAxis (isHyperbolic_inv_iff.2 hg) • (∞ : OnePoint ℝ) =
      (hyperbolicAxis hg * pslS) • (∞ : OnePoint ℝ) := by
  have hg_inv : IsHyperbolic g⁻¹ := isHyperbolic_inv_iff.2 hg
  have hinv_eq : g⁻¹ = (hyperbolicAxis hg * pslS) * ↑(dilation (translationLength hg)) *
      (hyperbolicAxis hg * pslS)⁻¹ := by
    calc g⁻¹ = (hyperbolicAxis hg * ↑(dilation (translationLength hg)) *
            (hyperbolicAxis hg)⁻¹)⁻¹ := congrArg Inv.inv (eq_conj_dilation_translationLength hg)
      _ = hyperbolicAxis hg * ↑(dilation (-translationLength hg)) * (hyperbolicAxis hg)⁻¹ := by
            rw [mul_inv_rev, mul_inv_rev, inv_inv, dilation_psl_inv, mul_assoc]
      _ = hyperbolicAxis hg * (pslS * ↑(dilation (translationLength hg)) * pslS) *
            (hyperbolicAxis hg)⁻¹ := by rw [pslS_mul_dilation_mul_pslS]
      _ = (hyperbolicAxis hg * pslS) * ↑(dilation (translationLength hg)) *
            (hyperbolicAxis hg * pslS)⁻¹ := by rw [mul_inv_rev, pslS_inv]; group
  have hne : (hyperbolicAxis hg * pslS) • ((0 : ℝ) : OnePoint ℝ) ≠
      (hyperbolicAxis hg * pslS) • (∞ : OnePoint ℝ) := fun h ↦
    OnePoint.coe_ne_infty 0 ((smul_left_cancel_iff (g := hyperbolicAxis hg * pslS)).1 h)
  have h0 : g⁻¹ • ((hyperbolicAxis hg * pslS) • ((0 : ℝ) : OnePoint ℝ)) =
      (hyperbolicAxis hg * pslS) • ((0 : ℝ) : OnePoint ℝ) := by
    rw [hinv_eq, mul_smul, mul_smul, inv_smul_smul, dilation_smul_zero]
  have hinf : g⁻¹ • ((hyperbolicAxis hg * pslS) • (∞ : OnePoint ℝ)) =
      (hyperbolicAxis hg * pslS) • (∞ : OnePoint ℝ) := by
    rw [hinv_eq, mul_smul, mul_smul, inv_smul_smul, dilation_smul_infty]
  have hfix0 := (smul_eq_self_iff_of_isHyperbolic hg_inv _).1 h0
  have hfixinf := (smul_eq_self_iff_of_isHyperbolic hg_inv _).1 hinf
  have ha : attractingFixedPoint hg_inv = (hyperbolicAxis hg * pslS) • (∞ : OnePoint ℝ) := by
    rcases hfixinf with hr | ha
    · exfalso
      have hfix0' : (hyperbolicAxis hg * pslS) • ((0 : ℝ) : OnePoint ℝ) =
          attractingFixedPoint hg_inv := hfix0.resolve_left (fun h ↦ hne (h.trans hr.symm))
      obtain ⟨s, hs⟩ := exists_eq_mul_dilation_of_smul_zero_eq_of_smul_infty_eq
        (g := hyperbolicAxis hg_inv) (g' := hyperbolicAxis hg * pslS * pslS)
        (by rw [hyperbolicAxis_smul_zero, mul_smul, pslS_smul_zero, hr])
        (by rw [hyperbolicAxis_smul_infty, mul_smul, pslS_smul_infty, hfix0'])
      have h3 : (hyperbolicAxis hg * pslS * pslS)⁻¹ * g⁻¹ * (hyperbolicAxis hg * pslS * pslS) =
          ↑(dilation (-translationLength hg)) := by
        calc (hyperbolicAxis hg * pslS * pslS)⁻¹ * g⁻¹ * (hyperbolicAxis hg * pslS * pslS)
            = (hyperbolicAxis hg * pslS * pslS)⁻¹ *
                ((hyperbolicAxis hg * pslS) * ↑(dilation (translationLength hg)) *
                  (hyperbolicAxis hg * pslS)⁻¹) * (hyperbolicAxis hg * pslS * pslS) := by
              rw [hinv_eq]
          _ = pslS * ↑(dilation (translationLength hg)) * pslS := by
              rw [mul_inv_rev, pslS_inv]; group
          _ = ↑(dilation (-translationLength hg)) := pslS_mul_dilation_mul_pslS _
      have h4 : (hyperbolicAxis hg * pslS * pslS)⁻¹ * g⁻¹ * (hyperbolicAxis hg * pslS * pslS) =
          ↑(dilation (translationLength hg_inv)) := by
        have hcomm : (↑(dilation (-s)) : PSL(2, ℝ)) * ↑(dilation (translationLength hg_inv)) *
            ↑(dilation s) = ↑(dilation (translationLength hg_inv)) := by
          rw [← QuotientGroup.mk_mul, ← dilation_add, ← QuotientGroup.mk_mul, ← dilation_add]
          congr 2; ring
        calc (hyperbolicAxis hg * pslS * pslS)⁻¹ * g⁻¹ * (hyperbolicAxis hg * pslS * pslS)
            = (hyperbolicAxis hg_inv * ↑(dilation s))⁻¹ *
                (hyperbolicAxis hg_inv * ↑(dilation (translationLength hg_inv)) *
                  (hyperbolicAxis hg_inv)⁻¹) *
                (hyperbolicAxis hg_inv * ↑(dilation s)) := by
              rw [hs]; congr 2; exact eq_conj_dilation_translationLength hg_inv
          _ = ↑(dilation (-s)) * ↑(dilation (translationLength hg_inv)) * ↑(dilation s) := by
              rw [mul_inv_rev, dilation_psl_inv]; group
          _ = ↑(dilation (translationLength hg_inv)) := hcomm
      have hLeq : -translationLength hg = translationLength hg_inv := geodesicLine_injective 1 <| by
        simpa only [UpperHalfPlane.pslMk_smul, ← geodesicLine_one_eq_dilation_smul_I] using
          congrArg (fun x : PSL(2, ℝ) ↦ x • UpperHalfPlane.I) (h3.symm.trans h4)
      linarith [translationLength_pos hg, translationLength_pos hg_inv]
    · exact ha.symm
  have hr : repellingFixedPoint hg_inv = (hyperbolicAxis hg * pslS) • ((0 : ℝ) : OnePoint ℝ) :=
    (hfix0.resolve_right (fun h ↦ hne (h.trans ha))).symm
  exact ⟨(hyperbolicAxis_smul_zero hg_inv).trans hr, (hyperbolicAxis_smul_infty hg_inv).trans ha⟩

/-- Reversing the axis of `g⁻¹` recovers `boundaryLeftHalfPlane (hyperbolicAxis hg)`. -/
theorem boundaryLeftHalfPlane_hyperbolicAxis_inv_mul_pslS {g : PSL(2, ℝ)} (hg : IsHyperbolic g) :
    boundaryLeftHalfPlane (hyperbolicAxis (isHyperbolic_inv_iff.2 hg) * pslS) =
      boundaryLeftHalfPlane (hyperbolicAxis hg) := by
  obtain ⟨h0, hi⟩ := hyperbolicAxis_inv_endpoints hg
  obtain ⟨s, hs⟩ := exists_eq_mul_dilation_of_smul_zero_eq_of_smul_infty_eq
    (g := hyperbolicAxis hg) (g' := hyperbolicAxis (isHyperbolic_inv_iff.2 hg) * pslS)
    (by rw [mul_smul, pslS_smul_zero, hi, mul_smul, pslS_smul_infty])
    (by rw [mul_smul, pslS_smul_infty, h0, mul_smul, pslS_smul_zero])
  rw [hs, boundaryLeftHalfPlane_mul_dilation]

/-- **Negative translation sign on counterclockwise inward triples**: if `u * v * w = 1` with
`IsCCWInwardTriple l_u l_v l_w` and `u = l_u * dilation τ_u * l_u⁻¹`,
`v = l_v * dilation τ_v * l_v⁻¹`, `w = l_w * dilation τ_w * l_w⁻¹` (`τ_w ≠ 0`), then `τ_u < 0`. -/
theorem tau_neg_of_isCCWInwardTriple {u v w l_u l_v l_w : PSL(2, ℝ)} {τ_u τ_v τ_w : ℝ}
    (h : IsCCWInwardTriple l_u l_v l_w) (hτw : τ_w ≠ 0)
    (hu : u = l_u * ↑(dilation τ_u) * l_u⁻¹)
    (hv : v = l_v * ↑(dilation τ_v) * l_v⁻¹)
    (hw : w = l_w * ↑(dilation τ_w) * l_w⁻¹)
    (hprod : u * v * w = 1) : τ_u < 0 := by
  obtain ⟨k, a₁, b₁, a₂, b₂, ha₁, hab₁, hb₁a₂, hab₂, hk0, hk10, hk1i, hk20, hk2i⟩ :=
    (isCCWInwardTriple_def l_u l_v l_w).1 h
  have hstd : IsCCWInwardTriple pslS (k * l_v) (k * l_w) := by
    rw [← hk0]; exact (isCCWInwardTriple_mul_left k l_u l_v l_w).2 h
  have hprod' : (k * u * k⁻¹) * (k * v * k⁻¹) * (k * w * k⁻¹) = 1 := by
    rw [show (k * u * k⁻¹) * (k * v * k⁻¹) * (k * w * k⁻¹) = k * (u * v * w) * k⁻¹ by group,
      hprod, mul_one, mul_inv_cancel]
  have hu' : k * u * k⁻¹ = pslS * ↑(dilation τ_u) * pslS⁻¹ := by
    rw [hu, ← hk0]; group
  have hv' : k * v * k⁻¹ = (k * l_v) * ↑(dilation τ_v) * (k * l_v)⁻¹ := by rw [hv]; group
  have hw' : k * w * k⁻¹ = (k * l_w) * ↑(dilation τ_w) * (k * l_w)⁻¹ := by rw [hw]; group
  obtain ⟨hfact, -, -⟩ := reflection_factorization_of_mul_eq_one hτw hu' hv' hw' hprod'
    hstd.areUltraparallel_01 hstd.areUltraparallel_12 hstd.areUltraparallel_20
  have hfoot_semi : ∀ (g : PSL(2, ℝ)) (a b : ℝ), 0 < a → a < b →
      g • ((0 : ℝ) : OnePoint ℝ) = (a : OnePoint ℝ) → g • (∞ : OnePoint ℝ) = (b : OnePoint ℝ) →
      ∀ (hup : AreUltraparallel pslS g),
        orthoInter (areOrthogonal_left_commonPerpendicular hup) =
          geodesicLine pslS (-Real.log √(a * b)) := by
    intro g a b ha hab hg0 hgi hup
    have hr_pos : 0 < √(a * b) := Real.sqrt_pos.2 (mul_pos ha (ha.trans hab))
    have hr_sq : √(a * b) ^ 2 = a * b := Real.sq_sqrt (mul_pos ha (ha.trans hab)).le
    let m : PSL(2, ℝ) := ↑(dilation (Real.log √(a * b))) * ↑(rotation (π / 4))
    have hm_pslS : AreOrthogonal pslS m := by
      rw [areOrthogonal_iff_exists_range_eq]
      refine ⟨-Real.log √(a * b), ?_⟩
      have hsr : pslS * ↑(dilation (-Real.log √(a * b))) * ↑(rotation (π / 4)) = m * pslS := by
        dsimp only [m]
        have hr_comm : pslS * (↑(rotation (π / 4)) : PSL(2, ℝ)) =
            ↑(rotation (π / 4)) * pslS := by
          rw [← pslMk_rotation_pi_div_two, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul,
            ← rotation_add, ← rotation_add, add_comm]
        rw [pslS_mul_dilation', neg_neg, mul_assoc, hr_comm, ← mul_assoc]
      rw [hsr, range_geodesicLine_mul_pslS]
    have hm_g : AreOrthogonal m g := by
      have hswap := areOrthogonal_semicircle_of_swap (c := 0) hr_pos hab ha.ne'
        (ha.trans hab).ne' (by rw [hr_sq]; ring) hg0 hgi
      simpa only [m, AddChar.map_zero_eq_one, one_mul] using hswap
    have hrange_eq := range_eq_commonPerpendicular_of_areOrthogonal hup hm_pslS hm_g
    refine (orthoInter_eq_of_mem (areOrthogonal_left_commonPerpendicular hup)
      (mem_range_self _) ?_).symm
    rw [← hrange_eq]
    refine ⟨0, ?_⟩
    rw [geodesicLine_zero, show geodesicLine pslS (-Real.log √(a * b)) =
        geodesicLine (1 * pslS) (-Real.log √(a * b)) by rw [one_mul],
      geodesicLine_mul_pslS, neg_neg, geodesicLine_one_eq_dilation_smul_I]
    dsimp only [m]
    rw [mul_smul, UpperHalfPlane.pslMk_smul, UpperHalfPlane.pslMk_smul, rotation_smul_I]
  have hf1 : geodesicLine pslS (-Real.log √(a₁ * b₁)) =
      orthoInter (areOrthogonal_left_commonPerpendicular hstd.areUltraparallel_01).symm := by
    rw [orthoInter_comm]; exact (hfoot_semi (k * l_v) a₁ b₁ ha₁ hab₁ hk10 hk1i _).symm
  have hf2 : geodesicLine pslS (-Real.log √(a₂ * b₂)) =
      orthoInter (areOrthogonal_commonPerpendicular_right hstd.areUltraparallel_20) := by
    have hcomm := range_commonPerpendicular_comm hstd.areUltraparallel_20
    have h1 := hfoot_semi (k * l_w) a₂ b₂ (by linarith) hab₂ hk20 hk2i hstd.areUltraparallel_20.symm
    have h2 : orthoInter (areOrthogonal_left_commonPerpendicular hstd.areUltraparallel_20.symm) =
        orthoInter (areOrthogonal_commonPerpendicular_right hstd.areUltraparallel_20) := by
      rw [orthoInter_comm]
      exact orthoInter_eq_of_range_eq hcomm rfl
        (areOrthogonal_left_commonPerpendicular hstd.areUltraparallel_20.symm).symm
        (areOrthogonal_commonPerpendicular_right hstd.areUltraparallel_20)
    exact (h2.symm.trans h1).symm
  have hcomp := geodesicReflectionComp_of_areOrthogonal
    (areOrthogonal_commonPerpendicular_right hstd.areUltraparallel_20)
    (areOrthogonal_left_commonPerpendicular hstd.areUltraparallel_01).symm hf2 hf1
  have hdil : (↑(dilation (2 * (-Real.log √(a₂ * b₂) - -Real.log √(a₁ * b₁)))) : PSL(2, ℝ)) =
      ↑(dilation τ_u) := by
    simpa [mul_assoc] using congrArg (fun x ↦ pslS⁻¹ * x * pslS)
      (hcomp.symm.trans (hfact.symm.trans hu'))
  have hτ_eq : 2 * (-Real.log √(a₂ * b₂) - -Real.log √(a₁ * b₁)) = τ_u :=
    geodesicLine_injective 1 <| by
      simpa only [UpperHalfPlane.pslMk_smul, ← geodesicLine_one_eq_dilation_smul_I] using
        congrArg (fun x : PSL(2, ℝ) ↦ x • UpperHalfPlane.I) hdil
  have hlt : √(a₁ * b₁) < √(a₂ * b₂) :=
    Real.sqrt_lt_sqrt (mul_pos ha₁ (ha₁.trans hab₁)).le (by nlinarith)
  have hlog : Real.log √(a₁ * b₁) < Real.log √(a₂ * b₂) :=
    Real.log_lt_log (Real.sqrt_pos.2 (mul_pos ha₁ (ha₁.trans hab₁))) hlt
  linarith

private theorem conj_of_range_eq_hyperbolicAxis {g k : PSL(2, ℝ)} (hg : IsHyperbolic g)
    (hr : Set.range (geodesicLine k) = Set.range (geodesicLine (hyperbolicAxis hg))) :
    ∃ τ : ℝ, g = k * ↑(dilation τ) * k⁻¹ ∧
      ((0 < τ ∧ k • ((0 : ℝ) : OnePoint ℝ) = hyperbolicAxis hg • ((0 : ℝ) : OnePoint ℝ) ∧
          k • (∞ : OnePoint ℝ) = hyperbolicAxis hg • (∞ : OnePoint ℝ)) ∨
       (τ < 0 ∧
          k • ((0 : ℝ) : OnePoint ℝ) = (hyperbolicAxis hg * pslS) • ((0 : ℝ) : OnePoint ℝ) ∧
          k • (∞ : OnePoint ℝ) = (hyperbolicAxis hg * pslS) • (∞ : OnePoint ℝ))) := by
  rcases exists_eq_mul_dilation_or_eq_mul_pslS_mul_dilation_of_range_eq hr.symm with
    ⟨s, hs⟩ | ⟨s, hs⟩
  · refine ⟨translationLength hg, ?_, Or.inl ⟨translationLength_pos hg, ?_, ?_⟩⟩
    · have hcomm : ↑(dilation s) * ↑(dilation (translationLength hg)) *
          (↑(dilation (-s)) : PSL(2, ℝ)) = ↑(dilation (translationLength hg)) := by
        rw [← QuotientGroup.mk_mul, ← dilation_add, ← QuotientGroup.mk_mul, ← dilation_add]
        congr 2; ring
      calc g = hyperbolicAxis hg * ↑(dilation (translationLength hg)) * (hyperbolicAxis hg)⁻¹ :=
            eq_conj_dilation_translationLength hg
        _ = hyperbolicAxis hg *
              (↑(dilation s) * ↑(dilation (translationLength hg)) * ↑(dilation (-s))) *
              (hyperbolicAxis hg)⁻¹ := by rw [hcomm]
        _ = k * ↑(dilation (translationLength hg)) * k⁻¹ := by
            rw [hs, mul_inv_rev, dilation_psl_inv]; group
    · rw [hs, mul_smul, dilation_smul_zero]
    · rw [hs, mul_smul, dilation_smul_infty]
  · refine ⟨-translationLength hg, ?_,
        Or.inr ⟨neg_neg_of_pos (translationLength_pos hg), ?_, ?_⟩⟩
    · have hcomm : (pslS * ↑(dilation s)) * ↑(dilation (-translationLength hg)) *
          (↑(dilation (-s)) * pslS) = ↑(dilation (translationLength hg)) := by
        rw [show (pslS * ↑(dilation s)) * ↑(dilation (-translationLength hg)) *
            (↑(dilation (-s)) * pslS) =
            pslS * (↑(dilation s) * ↑(dilation (-translationLength hg)) * ↑(dilation (-s))) *
              pslS by group,
          ← QuotientGroup.mk_mul, ← dilation_add, ← QuotientGroup.mk_mul, ← dilation_add,
          show s + -translationLength hg + -s = -translationLength hg by ring,
          pslS_mul_dilation_mul_pslS, neg_neg]
      calc g = hyperbolicAxis hg * ↑(dilation (translationLength hg)) * (hyperbolicAxis hg)⁻¹ :=
            eq_conj_dilation_translationLength hg
        _ = hyperbolicAxis hg *
              ((pslS * ↑(dilation s)) * ↑(dilation (-translationLength hg)) *
                (↑(dilation (-s)) * pslS)) * (hyperbolicAxis hg)⁻¹ := by rw [hcomm]
        _ = k * ↑(dilation (-translationLength hg)) * k⁻¹ := by
            rw [hs, mul_inv_rev, mul_inv_rev, pslS_inv, dilation_psl_inv]; group
    · rw [hs, mul_smul, dilation_smul_zero]
    · rw [hs, mul_smul, dilation_smul_infty]

/-- **Handedness dichotomy & sign characterization** for any non-separating hyperbolic triple
`u * v * w = 1`:
1. Either `(axis u * pslS, axis v * pslS, axis w * pslS)` is `IsCCWInwardTriple` (CCW), OR
   `(axis w⁻¹ * pslS, axis v⁻¹ * pslS, axis u⁻¹ * pslS)` is `IsCCWInwardTriple` (CW);
2. CCW holds iff each remaining attracting fixed point lies in the left half-plane of each
   inwardly oriented cuff axis. -/
theorem isCCWInwardTriple_mul_pslS_dichotomy {u v w : PSL(2, ℝ)}
    (hu : IsHyperbolic u) (hv : IsHyperbolic v) (hw : IsHyperbolic w)
    (hprod : u * v * w = 1)
    (hns : AreNonSeparatingTriple (hyperbolicAxis hu) (hyperbolicAxis hv) (hyperbolicAxis hw)) :
    (IsCCWInwardTriple (hyperbolicAxis hu * pslS) (hyperbolicAxis hv * pslS)
        (hyperbolicAxis hw * pslS) ∨
      IsCCWInwardTriple (hyperbolicAxis (isHyperbolic_inv_iff.2 hw) * pslS)
        (hyperbolicAxis (isHyperbolic_inv_iff.2 hv) * pslS)
        (hyperbolicAxis (isHyperbolic_inv_iff.2 hu) * pslS)) ∧
    (IsCCWInwardTriple (hyperbolicAxis hu * pslS) (hyperbolicAxis hv * pslS)
        (hyperbolicAxis hw * pslS) ↔
      attractingFixedPoint hv ∈ boundaryLeftHalfPlane (hyperbolicAxis hu * pslS)) ∧
    (IsCCWInwardTriple (hyperbolicAxis hu * pslS) (hyperbolicAxis hv * pslS)
        (hyperbolicAxis hw * pslS) ↔
      attractingFixedPoint hw ∈ boundaryLeftHalfPlane (hyperbolicAxis hu * pslS)) ∧
    (IsCCWInwardTriple (hyperbolicAxis hu * pslS) (hyperbolicAxis hv * pslS)
        (hyperbolicAxis hw * pslS) ↔
      attractingFixedPoint hu ∈ boundaryLeftHalfPlane (hyperbolicAxis hv * pslS)) ∧
    (IsCCWInwardTriple (hyperbolicAxis hu * pslS) (hyperbolicAxis hv * pslS)
        (hyperbolicAxis hw * pslS) ↔
      attractingFixedPoint hw ∈ boundaryLeftHalfPlane (hyperbolicAxis hv * pslS)) ∧
    (IsCCWInwardTriple (hyperbolicAxis hu * pslS) (hyperbolicAxis hv * pslS)
        (hyperbolicAxis hw * pslS) ↔
      attractingFixedPoint hu ∈ boundaryLeftHalfPlane (hyperbolicAxis hw * pslS)) ∧
    (IsCCWInwardTriple (hyperbolicAxis hu * pslS) (hyperbolicAxis hv * pslS)
        (hyperbolicAxis hw * pslS) ↔
      attractingFixedPoint hv ∈ boundaryLeftHalfPlane (hyperbolicAxis hw * pslS)) := by
  obtain ⟨h₀, h₁, h₂, hr₀, hr₁, hr₂, hinw⟩ := (areNonSeparatingTriple_def _ _ _).1 hns
  obtain ⟨τ₀, hu_eq, h0_end⟩ := conj_of_range_eq_hyperbolicAxis hu hr₀
  obtain ⟨τ₁, hv_eq, h1_end⟩ := conj_of_range_eq_hyperbolicAxis hv hr₁
  obtain ⟨τ₂, hw_eq, h2_end⟩ := conj_of_range_eq_hyperbolicAxis hw hr₂
  have hτ₀_ne : τ₀ ≠ 0 := by
    rcases h0_end with ⟨h, _⟩ | ⟨h, _⟩
    · exact h.ne'
    · exact h.ne
  have hτ₁_ne : τ₁ ≠ 0 := by
    rcases h1_end with ⟨h, _⟩ | ⟨h, _⟩
    · exact h.ne'
    · exact h.ne
  have hτ₂_ne : τ₂ ≠ 0 := by
    rcases h2_end with ⟨h, _⟩ | ⟨h, _⟩
    · exact h.ne'
    · exact h.ne
  have hprod_v : v * w * u = 1 := by
    have := congrArg (fun x ↦ u⁻¹ * x * u) hprod; simpa [mul_assoc] using this
  have hprod_w : w * u * v = 1 := by
    have := congrArg (fun x ↦ w * x * w⁻¹) hprod; simpa [mul_assoc] using this
  have hprod_inv : w⁻¹ * v⁻¹ * u⁻¹ = 1 := by
    have := congrArg Inv.inv hprod; simpa [mul_inv_rev, mul_assoc] using this
  have hprod_inv_v : v⁻¹ * u⁻¹ * w⁻¹ = 1 := by
    have := congrArg (fun x ↦ w * x * w⁻¹) hprod_inv; simpa [mul_assoc] using this
  have hprod_inv_u : u⁻¹ * w⁻¹ * v⁻¹ = 1 := by
    have := congrArg (fun x ↦ u⁻¹ * x * u) hprod_inv; simpa [mul_assoc] using this
  have hinv_eq : ∀ {g k : PSL(2, ℝ)} {τ : ℝ}, g = k * ↑(dilation τ) * k⁻¹ →
      g⁻¹ = k * ↑(dilation (-τ)) * k⁻¹ := fun h ↦ by
    rw [h, mul_inv_rev, mul_inv_rev, inv_inv, dilation_psl_inv, mul_assoc]
  have hinv_end : ∀ {g : PSL(2, ℝ)} (hg : IsHyperbolic g),
      (hyperbolicAxis (isHyperbolic_inv_iff.2 hg) * pslS) • ((0 : ℝ) : OnePoint ℝ) =
        hyperbolicAxis hg • ((0 : ℝ) : OnePoint ℝ) ∧
      (hyperbolicAxis (isHyperbolic_inv_iff.2 hg) * pslS) • (∞ : OnePoint ℝ) =
        hyperbolicAxis hg • (∞ : OnePoint ℝ) := fun hg ↦ by
    obtain ⟨ha, hb⟩ := hyperbolicAxis_inv_endpoints hg
    exact ⟨by rw [mul_smul, pslS_smul_zero, hb, mul_smul, pslS_smul_infty],
           by rw [mul_smul, pslS_smul_infty, ha, mul_smul, pslS_smul_zero]⟩
  have hccw_mem : IsCCWInwardTriple (hyperbolicAxis hu * pslS) (hyperbolicAxis hv * pslS)
      (hyperbolicAxis hw * pslS) →
      attractingFixedPoint hv ∈ boundaryLeftHalfPlane (hyperbolicAxis hu * pslS) ∧
      attractingFixedPoint hw ∈ boundaryLeftHalfPlane (hyperbolicAxis hu * pslS) ∧
      attractingFixedPoint hu ∈ boundaryLeftHalfPlane (hyperbolicAxis hv * pslS) ∧
      attractingFixedPoint hw ∈ boundaryLeftHalfPlane (hyperbolicAxis hv * pslS) ∧
      attractingFixedPoint hu ∈ boundaryLeftHalfPlane (hyperbolicAxis hw * pslS) ∧
      attractingFixedPoint hv ∈ boundaryLeftHalfPlane (hyperbolicAxis hw * pslS) := by
    intro hccw
    have hi := (areInwardTriple_def _ _ _).1 hccw.areInwardTriple
    have ha : ∀ {g : PSL(2, ℝ)} (hg : IsHyperbolic g),
        (hyperbolicAxis hg * pslS) • ((0 : ℝ) : OnePoint ℝ) = attractingFixedPoint hg := fun hg ↦ by
      rw [mul_smul, pslS_smul_zero, hyperbolicAxis_smul_infty]
    exact ⟨ha hv ▸ ((endpointsInLeft_def _ _).1 hi.1).1,
      ha hw ▸ ((endpointsInLeft_def _ _).1 hi.2.1).1,
      ha hu ▸ ((endpointsInLeft_def _ _).1 hi.2.2.1).1,
      ha hw ▸ ((endpointsInLeft_def _ _).1 hi.2.2.2.1).1,
      ha hu ▸ ((endpointsInLeft_def _ _).1 hi.2.2.2.2.1).1,
      ha hv ▸ ((endpointsInLeft_def _ _).1 hi.2.2.2.2.2).1⟩
  have hcw_not_mem : IsCCWInwardTriple (hyperbolicAxis (isHyperbolic_inv_iff.2 hw) * pslS)
      (hyperbolicAxis (isHyperbolic_inv_iff.2 hv) * pslS)
      (hyperbolicAxis (isHyperbolic_inv_iff.2 hu) * pslS) →
      attractingFixedPoint hv ∉ boundaryLeftHalfPlane (hyperbolicAxis hu * pslS) ∧
      attractingFixedPoint hw ∉ boundaryLeftHalfPlane (hyperbolicAxis hu * pslS) ∧
      attractingFixedPoint hu ∉ boundaryLeftHalfPlane (hyperbolicAxis hv * pslS) ∧
      attractingFixedPoint hw ∉ boundaryLeftHalfPlane (hyperbolicAxis hv * pslS) ∧
      attractingFixedPoint hu ∉ boundaryLeftHalfPlane (hyperbolicAxis hw * pslS) ∧
      attractingFixedPoint hv ∉ boundaryLeftHalfPlane (hyperbolicAxis hw * pslS) := by
    intro hcw
    have hccw' : IsCCWInwardTriple (hyperbolicAxis hw) (hyperbolicAxis hv) (hyperbolicAxis hu) :=
      isCCWInwardTriple_of_endpoints_eq (hinv_end hw).1.symm (hinv_end hw).2.symm
        (hinv_end hv).1.symm (hinv_end hv).2.symm (hinv_end hu).1.symm (hinv_end hu).2.symm hcw
    have hi := (areInwardTriple_def _ _ _).1 hccw'.areInwardTriple
    have hnot : ∀ {g₁ g₂ : PSL(2, ℝ)} (hg₁ : IsHyperbolic g₁) (hg₂ : IsHyperbolic g₂),
        EndpointsInLeft (hyperbolicAxis hg₁) (hyperbolicAxis hg₂) →
        attractingFixedPoint hg₂ ∉ boundaryLeftHalfPlane (hyperbolicAxis hg₁ * pslS) := by
      intro g₁ g₂ hg₁ hg₂ he hmem
      have ha : attractingFixedPoint hg₂ ∈ boundaryLeftHalfPlane (hyperbolicAxis hg₁) := by
        rw [← hyperbolicAxis_smul_infty hg₂]; exact ((endpointsInLeft_def _ _).1 he).2
      have hne0 : attractingFixedPoint hg₂ ≠ hyperbolicAxis hg₁ • ((0 : ℝ) : OnePoint ℝ) :=
        fun h ↦ smul_zero_notMem_boundaryLeftHalfPlane _ (h ▸ ha)
      have hnei : attractingFixedPoint hg₂ ≠ hyperbolicAxis hg₁ • (∞ : OnePoint ℝ) :=
        fun h ↦ smul_infty_notMem_boundaryLeftHalfPlane _ (h ▸ ha)
      exact ((mem_boundaryLeftHalfPlane_mul_pslS_iff hne0 hnei).1 hmem) ha
    exact ⟨hnot hu hv hi.2.2.2.2.2, hnot hu hw hi.2.2.2.2.1, hnot hv hu hi.2.2.2.1,
      hnot hv hw hi.2.2.1, hnot hw hu hi.2.1, hnot hw hv hi.1⟩
  have hmain : IsCCWInwardTriple (hyperbolicAxis hu * pslS) (hyperbolicAxis hv * pslS)
      (hyperbolicAxis hw * pslS) ∨
      IsCCWInwardTriple (hyperbolicAxis (isHyperbolic_inv_iff.2 hw) * pslS)
        (hyperbolicAxis (isHyperbolic_inv_iff.2 hv) * pslS)
        (hyperbolicAxis (isHyperbolic_inv_iff.2 hu) * pslS) := by
    rcases hinw.isCCWInwardTriple_or_swap with hccw | hcw
    · left
      have hτ0 : τ₀ < 0 := tau_neg_of_isCCWInwardTriple hccw hτ₂_ne hu_eq hv_eq hw_eq hprod
      have hτ1 : τ₁ < 0 := tau_neg_of_isCCWInwardTriple hccw.rotate hτ₀_ne hv_eq hw_eq hu_eq hprod_v
      have hτ2 : τ₂ < 0 :=
        tau_neg_of_isCCWInwardTriple hccw.rotate.rotate hτ₁_ne hw_eq hu_eq hv_eq hprod_w
      obtain ⟨-, e0a, e0b⟩ := h0_end.resolve_left (fun h ↦ not_lt.2 h.1.le hτ0)
      obtain ⟨-, e1a, e1b⟩ := h1_end.resolve_left (fun h ↦ not_lt.2 h.1.le hτ1)
      obtain ⟨-, e2a, e2b⟩ := h2_end.resolve_left (fun h ↦ not_lt.2 h.1.le hτ2)
      exact isCCWInwardTriple_of_endpoints_eq e0a.symm e0b.symm e1a.symm e1b.symm
        e2a.symm e2b.symm hccw
    · right
      have hcw_rot : IsCCWInwardTriple h₂ h₁ h₀ := hcw.rotate
      have hτ2 : -τ₂ < 0 := tau_neg_of_isCCWInwardTriple hcw_rot (neg_ne_zero.2 hτ₀_ne)
        (hinv_eq hw_eq) (hinv_eq hv_eq) (hinv_eq hu_eq) hprod_inv
      have hτ1 : -τ₁ < 0 := tau_neg_of_isCCWInwardTriple hcw_rot.rotate (neg_ne_zero.2 hτ₂_ne)
        (hinv_eq hv_eq) (hinv_eq hu_eq) (hinv_eq hw_eq) hprod_inv_v
      have hτ0 : -τ₀ < 0 := tau_neg_of_isCCWInwardTriple hcw_rot.rotate.rotate
        (neg_ne_zero.2 hτ₁_ne) (hinv_eq hu_eq) (hinv_eq hw_eq) (hinv_eq hv_eq) hprod_inv_u
      obtain ⟨-, e0a, e0b⟩ := h0_end.resolve_right (fun h ↦ not_lt.2 h.1.le (neg_lt_zero.1 hτ0))
      obtain ⟨-, e1a, e1b⟩ := h1_end.resolve_right (fun h ↦ not_lt.2 h.1.le (neg_lt_zero.1 hτ1))
      obtain ⟨-, e2a, e2b⟩ := h2_end.resolve_right (fun h ↦ not_lt.2 h.1.le (neg_lt_zero.1 hτ2))
      exact isCCWInwardTriple_of_endpoints_eq
        ((hinv_end hw).1.trans e2a.symm) ((hinv_end hw).2.trans e2b.symm)
        ((hinv_end hv).1.trans e1a.symm) ((hinv_end hv).2.trans e1b.symm)
        ((hinv_end hu).1.trans e0a.symm) ((hinv_end hu).2.trans e0b.symm) hcw_rot
  refine ⟨hmain,
    ⟨fun h ↦ (hccw_mem h).1, fun hm ↦ hmain.resolve_right fun hcw ↦ (hcw_not_mem hcw).1 hm⟩,
    ⟨fun h ↦ (hccw_mem h).2.1, fun hm ↦ hmain.resolve_right fun hcw ↦ (hcw_not_mem hcw).2.1 hm⟩,
    ⟨fun h ↦ (hccw_mem h).2.2.1, fun hm ↦ hmain.resolve_right fun hcw ↦ (hcw_not_mem hcw).2.2.1 hm⟩,
    ⟨fun h ↦ (hccw_mem h).2.2.2.1,
      fun hm ↦ hmain.resolve_right fun hcw ↦ (hcw_not_mem hcw).2.2.2.1 hm⟩,
    ⟨fun h ↦ (hccw_mem h).2.2.2.2.1,
      fun hm ↦ hmain.resolve_right fun hcw ↦ (hcw_not_mem hcw).2.2.2.2.1 hm⟩,
    ⟨fun h ↦ (hccw_mem h).2.2.2.2.2,
      fun hm ↦ hmain.resolve_right fun hcw ↦ (hcw_not_mem hcw).2.2.2.2.2 hm⟩⟩

end TauCeti.UpperHalfPlane
