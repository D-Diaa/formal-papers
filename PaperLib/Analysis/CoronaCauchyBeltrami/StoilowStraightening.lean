module

public import PaperLib.Analysis.CoronaCauchyBeltrami.BeltramiPullback

import PaperLib.Analysis.Complex.UnivalentDistortion.AreaTheorem
import PaperLib.Analysis.Complex.UnivalentDistortion.Distortion
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.TaylorSeries

/-!
# Origin-Centered Beltrami Homeomorphisms, Quasiregular Intertwining, and Monic Power Rigidity

This module develops the exterior displacement analysis and origin-centered renormalization of
compactly supported Beltrami homeomorphisms conformal at infinity, establishes explicit inverse
quasiconformality base cases and dilatation/orientation sharpness counterexamples, defines global
quasiregular Beltrami intertwining data with base cases and pullback-sharpness counterexamples, and
proves unconditional monic entire polynomial rigidity `P w = w ^ d`.

## Main declarations

- `PaperLib.Complex.exteriorDisplacement`, `PaperLib.Complex.continuous_exteriorDisplacement`,
  `PaperLib.Complex.differentiableOn_exteriorDisplacement`,
  `PaperLib.Complex.norm_sub_self_le_of_forall_mem_closedBall_le`,
  `PaperLib.Complex.norm_apply_le_two_mul_of_tsupport_subset_closedBall`,
  `PaperLib.Complex.norm_apply_sub_self_le_three_mul_of_tsupport_subset_closedBall`,
  `PaperLib.Complex.exists_norm_sub_self_le_of_isCompactBeltramiSolution`: inverted exterior
  displacement `u ↦ ρ(u⁻¹) - u⁻¹` extended by `0` at `0`, global continuity, holomorphicity on
  `B(0, 1 / R)` when `tsupport μ ⊆ closedBall 0 R`, maximum-modulus propagation, and the
  unconditional sharp Grunsky–Bieberbach displacement bounds `‖ρ z₀‖ ≤ 2 * R`
  (`z₀ ∈ closedBall 0 R`) and `‖ρ z - z‖ ≤ 3 * R` (`z ∈ ℂ`).
- `PaperLib.Complex.originBeltramiHomeomorph`,
  `PaperLib.Complex.isQuasiconformalHomeomorphOn_originBeltramiHomeomorph`,
  `PaperLib.Complex.isQuasiconformalHomeomorph_originBeltramiHomeomorph`,
  `PaperLib.Complex.ae_planarWirtingerDerivBar_originBeltramiHomeomorph`,
  `PaperLib.Complex.differentiableOn_originBeltramiHomeomorph`,
  `PaperLib.Complex.tendsto_originBeltramiHomeomorph_div_self_cocompact`,
  `PaperLib.Complex.tendsto_originBeltramiHomeomorph_symm_div_self_cocompact`,
  `PaperLib.Complex.norm_originBeltramiHomeomorph_sub_self_le_five_mul`: the origin-centered
  planar homeomorphism `z ↦ ρ z - ρ 0`, retention of analytic `K(k)`-quasiconformality, Beltrami
  equation, and exterior holomorphicity, exact monic cocompact asymptotics
  `lim_{z → ∞} (ρ(z) - ρ(0)) / z = 1` for both forward and inverse maps, and the sharp global
  bound `‖originBeltramiHomeomorph ρ z - z‖ ≤ 5 * R`.
- `PaperLib.Complex.isQuasiconformalHomeomorphOn_preimage_of_univ`,
  `PaperLib.Complex.isQuasiconformalHomeomorphOn_symm_id`,
  `PaperLib.Complex.isQuasiconformalHomeomorphOn_affineBeltramiHomeomorph_symm`,
  `PaperLib.Complex.not_isQuasiconformalHomeomorphOn_affineBeltramiHomeomorph_symm_of_lt`,
  `PaperLib.Complex.not_isQuasiconformalHomeomorphOn_conj_symm`: preimage restriction for global
  quasiconformal homeomorphisms, inverse quasiconformality base-case witnesses, and dilatation /
  orientation sharpness counterexamples.
- `PaperLib.Complex.IsBeltramiQuasiregularIntertwining`,
  `PaperLib.Complex.differentiable_conj_of_zero_beltrami_of_differentiable`,
  `PaperLib.Complex.differentiable_conj_pow_baseCase`,
  `PaperLib.Complex.not_differentiable_affineBeltramiMap_of_ne_zero`,
  `PaperLib.Complex.exists_not_differentiable_conj_without_pullback`: global quasiregular Beltrami
  intertwining data, zero-dilatation base-case witnesses, and pullback-sharpness counterexamples.
- `PaperLib.Complex.eq_pow_of_differentiable_of_ne_zero_of_tendsto_div_pow`,
  `PaperLib.Complex.exists_differentiable_tendsto_div_pow_ne_pow`,
  `PaperLib.Complex.exists_differentiable_ne_zero_ne_pow`,
  `PaperLib.Complex.tendsto_cocompact_of_tendsto_div_pow`: unconditional complex-analytic rigidity
  forcing any monic entire function nonvanishing on `ℂ \ {0}` to equal `w ^ d`, sharp
  counterexamples when either hypothesis is dropped, and properness from monic cocompact
  asymptotics.
-/

public section

namespace PaperLib.Complex

open Set Metric Filter MeasureTheory _root_.Complex
open scoped ComplexConjugate Topology

section ExteriorDisplacement

/-- The inverted exterior displacement `u ↦ ρ(u⁻¹) - u⁻¹` of a planar homeomorphism `ρ : ℂ ≃ₜ ℂ`,
extended across the origin by `0` at `u = 0`. -/
@[expose] noncomputable def exteriorDisplacement (ρ : ℂ ≃ₜ ℂ) : ℂ → ℂ :=
  Function.update (fun u : ℂ ↦ ρ u⁻¹ - u⁻¹) 0 0

/-- Definitional unfolding of `PaperLib.Complex.exteriorDisplacement`. -/
lemma exteriorDisplacement_def (ρ : ℂ ≃ₜ ℂ) :
    exteriorDisplacement ρ = Function.update (fun u : ℂ ↦ ρ u⁻¹ - u⁻¹) 0 0 := rfl

/-- Pointwise evaluation of `PaperLib.Complex.exteriorDisplacement`. -/
lemma exteriorDisplacement_apply (ρ : ℂ ≃ₜ ℂ) (u : ℂ) :
    exteriorDisplacement ρ u = if u = 0 then 0 else ρ u⁻¹ - u⁻¹ := by
  rw [exteriorDisplacement_def, Function.update_apply]

/-- Value of `PaperLib.Complex.exteriorDisplacement` at `0`. -/
@[simp, grind =]
lemma exteriorDisplacement_zero (ρ : ℂ ≃ₜ ℂ) : exteriorDisplacement ρ 0 = 0 := by
  simp [exteriorDisplacement_def]

/-- Evaluation of `PaperLib.Complex.exteriorDisplacement` at a nonzero point `u ≠ 0`. -/
@[simp, grind =]
lemma exteriorDisplacement_of_ne_zero (ρ : ℂ ≃ₜ ℂ) {u : ℂ} (hu : u ≠ 0) :
    exteriorDisplacement ρ u = ρ u⁻¹ - u⁻¹ := by
  simp [exteriorDisplacement_def, hu]

/-- The inverted exterior displacement of `Homeomorph.refl ℂ` vanishes identically. -/
@[simp]
lemma exteriorDisplacement_refl (u : ℂ) : exteriorDisplacement (Homeomorph.refl ℂ) u = 0 := by
  by_cases hu : u = 0 <;> simp [hu]

/-- For any compactly supported `k`-Beltrami solution `ρ` conformal at `∞`,
`exteriorDisplacement ρ` is continuous at `0`. -/
theorem continuousAt_exteriorDisplacement_zero {k : ℝ} {μ : ℂ → ℂ} {ρ : ℂ ≃ₜ ℂ}
    (hρ : IsCompactBeltramiSolution k μ ρ) :
    ContinuousAt (exteriorDisplacement ρ) 0 := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  have hlim : Tendsto (fun u : ℂ ↦ ρ u⁻¹ - u⁻¹) (𝓝[≠] (0 : ℂ)) (𝓝 0) :=
    hρ.tendsto_sub_cocompact.comp
      (Metric.cobounded_eq_cocompact (α := ℂ) ▸ tendsto_inv₀_nhdsNE_zero)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp (hlim.eventually (Metric.ball_mem_nhds (0 : ℂ) hε)))
  refine ⟨δ, hδ, fun u hu ↦ ?_⟩
  by_cases hu0 : u = 0
  · simp [hu0, hε]
  · simpa [hu0] using hball hu (Set.mem_compl_singleton_iff.mpr hu0)

/-- For any compactly supported `k`-Beltrami solution `ρ` conformal at `∞`,
`exteriorDisplacement ρ` is continuous on all of `ℂ`. -/
theorem continuous_exteriorDisplacement {k : ℝ} {μ : ℂ → ℂ} {ρ : ℂ ≃ₜ ℂ}
    (hρ : IsCompactBeltramiSolution k μ ρ) :
    Continuous (exteriorDisplacement ρ) := by
  rw [continuous_iff_continuousAt]
  intro u
  by_cases hu : u = 0
  · exact hu ▸ continuousAt_exteriorDisplacement_zero hρ
  · have hev : exteriorDisplacement ρ =ᶠ[𝓝 u] fun w : ℂ ↦ ρ w⁻¹ - w⁻¹ := by
      filter_upwards [isOpen_ne.mem_nhds hu] with w hw using exteriorDisplacement_of_ne_zero ρ hw
    exact ContinuousAt.congr
      ((ρ.continuous.continuousAt.comp (continuousAt_inv₀ hu)).sub (continuousAt_inv₀ hu)) hev.symm

/-- Removable-singularity holomorphicity of `exteriorDisplacement ρ`: if `ρ` satisfies
`IsCompactBeltramiSolution k μ ρ` and `tsupport μ ⊆ closedBall 0 R` (`R > 0`), then
`exteriorDisplacement ρ` is complex differentiable on `ball 0 (1 / R)`. -/
theorem differentiableOn_exteriorDisplacement {k : ℝ} {μ : ℂ → ℂ} {ρ : ℂ ≃ₜ ℂ}
    (hρ : IsCompactBeltramiSolution k μ ρ) {R : ℝ} (hR : 0 < R)
    (hsupp : tsupport μ ⊆ Metric.closedBall (0 : ℂ) R) :
    DifferentiableOn ℂ (exteriorDisplacement ρ) (Metric.ball (0 : ℂ) (1 / R)) := by
  refine (_root_.Complex.differentiableOn_compl_singleton_and_continuousAt_iff
    (isOpen_ball.mem_nhds (mem_ball_self (one_div_pos.mpr hR)))).mp
    ⟨fun u hu ↦ ?_, continuousAt_exteriorDisplacement_zero hρ⟩
  have hu0 : u ≠ 0 := hu.2
  have hu_lt : ‖u‖ < R⁻¹ := by simpa only [one_div] using mem_ball_zero_iff.mp hu.1
  have hinv_gt : R < ‖u⁻¹‖ := by
    rw [norm_inv]
    simpa only [inv_inv] using inv_strictAnti₀ (norm_pos_iff.mpr hu0) hu_lt
  have hu_not_cb : u⁻¹ ∉ Metric.closedBall (0 : ℂ) R :=
    mem_closedBall_zero_iff.not.mpr (not_le.mpr hinv_gt)
  have hρ_diff : DifferentiableAt ℂ ρ u⁻¹ :=
    (hρ.differentiableOn_compl_tsupport.mono (Set.compl_subset_compl.mpr hsupp)).differentiableAt
      (isClosed_closedBall.isOpen_compl.mem_nhds hu_not_cb)
  have hdiff : DifferentiableAt ℂ (fun w : ℂ ↦ ρ w⁻¹ - w⁻¹) u :=
    (hρ_diff.comp u (differentiableAt_inv hu0)).sub (differentiableAt_inv hu0)
  have hev : exteriorDisplacement ρ =ᶠ[𝓝 u] fun w : ℂ ↦ ρ w⁻¹ - w⁻¹ := by
    filter_upwards [isOpen_ne.mem_nhds hu0] with w hw using exteriorDisplacement_of_ne_zero ρ hw
  exact (hdiff.congr_of_eventuallyEq hev).differentiableWithinAt

/-- Maximum-modulus propagation of exterior displacement bounds: if `ρ` satisfies
`IsCompactBeltramiSolution k μ ρ` with `tsupport μ ⊆ closedBall 0 R` (`R > 0`) and
`‖ρ w - w‖ ≤ M` for every `w ∈ closedBall 0 R`, then `‖ρ z - z‖ ≤ M` for every `z ∈ ℂ`. -/
theorem norm_sub_self_le_of_forall_mem_closedBall_le {k : ℝ} {μ : ℂ → ℂ} {ρ : ℂ ≃ₜ ℂ}
    (hρ : IsCompactBeltramiSolution k μ ρ) {R M : ℝ} (hR : 0 < R)
    (hsupp : tsupport μ ⊆ Metric.closedBall (0 : ℂ) R)
    (hM : ∀ w ∈ Metric.closedBall (0 : ℂ) R, ‖ρ w - w‖ ≤ M) (z : ℂ) :
    ‖ρ z - z‖ ≤ M := by
  by_cases hz : z ∈ Metric.closedBall (0 : ℂ) R
  · exact hM z hz
  · have hz_gt : R < ‖z‖ := not_le.mp (mem_closedBall_zero_iff.not.mp hz)
    have hz_ne : z ≠ 0 := norm_pos_iff.mp (hR.trans hz_gt)
    have hr_pos : 0 < 1 / R := one_div_pos.mpr hR
    have hdiff_cl : DiffContOnCl ℂ (exteriorDisplacement ρ) (Metric.ball (0 : ℂ) (1 / R)) :=
      ⟨differentiableOn_exteriorDisplacement hρ hR hsupp,
        (continuous_exteriorDisplacement hρ).continuousOn⟩
    have hfront : ∀ u ∈ frontier (Metric.ball (0 : ℂ) (1 / R)),
        ‖exteriorDisplacement ρ u‖ ≤ M := fun u hu ↦ by
      rw [frontier_ball (0 : ℂ) hr_pos.ne'] at hu
      have hu_norm : ‖u‖ = 1 / R := mem_sphere_zero_iff_norm.mp hu
      have hu_ne : u ≠ 0 := norm_pos_iff.mp (hu_norm.symm ▸ hr_pos)
      have hu_inv_cb : u⁻¹ ∈ Metric.closedBall (0 : ℂ) R := by
        rw [mem_closedBall_zero_iff, norm_inv, hu_norm, one_div, inv_inv]
      simpa [hu_ne] using hM u⁻¹ hu_inv_cb
    have hz_inv_cl : z⁻¹ ∈ closure (Metric.ball (0 : ℂ) (1 / R)) := by
      rw [closure_ball (0 : ℂ) hr_pos.ne', mem_closedBall_zero_iff, norm_inv, one_div]
      exact ((inv_lt_inv₀ (hR.trans hz_gt) hR).mpr hz_gt).le
    have hmax := _root_.Complex.norm_le_of_forall_mem_frontier_norm_le
      Metric.isBounded_ball hdiff_cl hfront hz_inv_cl
    simpa [inv_ne_zero hz_ne] using hmax

/-- Unconditional sharp Grunsky–Bieberbach bound for compactly supported Beltrami solutions
conformal at `∞`: if `IsCompactBeltramiSolution k μ ρ` holds and
`tsupport μ ⊆ closedBall 0 R` with `R > 0`, then `‖ρ z₀‖ ≤ 2 * R` for every
`z₀ ∈ closedBall 0 R` (independent of `k`, `μ`, and `ρ`). -/
theorem norm_apply_le_two_mul_of_tsupport_subset_closedBall {k : ℝ} {μ : ℂ → ℂ} {ρ : ℂ ≃ₜ ℂ}
    (hρ : IsCompactBeltramiSolution k μ ρ) {R : ℝ} (hR : 0 < R)
    (hsupp : tsupport μ ⊆ Metric.closedBall (0 : ℂ) R) {z₀ : ℂ}
    (hz₀ : z₀ ∈ Metric.closedBall (0 : ℂ) R) :
    ‖ρ z₀‖ ≤ 2 * R := by
  have hRc_ne : (R : ℂ) ≠ 0 := _root_.Complex.ofReal_ne_zero.mpr hR.ne'
  have h0_ball : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hH_diff := differentiableOn_exteriorDisplacement hρ hR hsupp
  let sMap : ℂ → ℂ := fun w ↦ (R : ℂ)⁻¹ * w
  have hs_maps : Set.MapsTo sMap (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) (1 / R)) :=
    fun w hw ↦ by
      rw [mem_ball_zero_iff, norm_mul, norm_inv, _root_.Complex.norm_of_nonneg hR.le, one_div]
      exact mul_lt_of_lt_one_right (inv_pos.mpr hR) (mem_ball_zero_iff.mp hw)
  let G : ℂ → ℂ := fun u ↦ u * (exteriorDisplacement ρ u - ρ z₀)
  have hG_diff : DifferentiableOn ℂ G (Metric.ball (0 : ℂ) (1 / R)) :=
    differentiableOn_id.mul (hH_diff.sub_const (ρ z₀))
  let Φ : ℂ → ℂ := fun w ↦ 1 + G (sMap w)
  have hΦ_diff : DifferentiableOn ℂ Φ (Metric.ball (0 : ℂ) 1) :=
    (differentiableOn_const 1).add
      (hG_diff.comp (differentiable_id.const_mul (R : ℂ)⁻¹).differentiableOn hs_maps)
  have hΦ0 : Φ 0 = 1 := by simp [Φ, G, sMap]
  have hΦ_eq_mul : ∀ w ∈ Metric.ball (0 : ℂ) 1, w ≠ 0 →
      ((R : ℂ) / w) * Φ w = ρ ((R : ℂ) / w) - ρ z₀ := fun w _ hw0 ↦ by
    have hu_ne : sMap w ≠ 0 := mul_ne_zero (inv_ne_zero hRc_ne) hw0
    have hinv : (sMap w)⁻¹ = (R : ℂ) / w := by
      dsimp [sMap]; rw [mul_inv, inv_inv, div_eq_mul_inv]
    have hH_val : exteriorDisplacement ρ (sMap w) = ρ ((R : ℂ) / w) - (R : ℂ) / w := by
      rw [exteriorDisplacement_of_ne_zero ρ hu_ne, hinv]
    dsimp [Φ, G, sMap]
    rw [show (R : ℂ)⁻¹ * w = sMap w from rfl, hH_val]
    dsimp [sMap]; field_simp [hRc_ne, hw0]; ring
  have hρ_sub_ne : ∀ w ∈ Metric.ball (0 : ℂ) 1, w ≠ 0 → ρ ((R : ℂ) / w) - ρ z₀ ≠ 0 :=
    fun w hw hw0 hsub ↦ by
      have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
      have hgt : R < ‖(R : ℂ) / w‖ := by
        rw [norm_div, _root_.Complex.norm_of_nonneg hR.le, lt_div_iff₀ hw_pos]
        exact mul_lt_of_lt_one_right hR (mem_ball_zero_iff.mp hw)
      have hne : (R : ℂ) / w ≠ z₀ := fun heq ↦ by
        linarith [heq ▸ hgt, mem_closedBall_zero_iff.mp hz₀]
      exact hne (ρ.injective (sub_eq_zero.mp hsub))
  have hΦ_ne : ∀ w ∈ Metric.ball (0 : ℂ) 1, Φ w ≠ 0 := fun w hw ↦ by
    by_cases hw0 : w = 0
    · rw [hw0, hΦ0]; exact one_ne_zero
    · exact fun h0 ↦ hρ_sub_ne w hw hw0 (by simpa [h0] using (hΦ_eq_mul w hw hw0).symm)
  let g : ℂ → ℂ := fun w ↦ w / Φ w
  have hg_eq : ∀ w ∈ Metric.ball (0 : ℂ) 1, w ≠ 0 →
      g w = (R : ℂ) / (ρ ((R : ℂ) / w) - ρ z₀) := fun w hw hw0 ↦ by
    have hm := hΦ_eq_mul w hw hw0
    have hsub := hρ_sub_ne w hw hw0
    have hΦw := hΦ_ne w hw
    dsimp [g]
    rw [div_eq_div_iff hΦw hsub]
    have hm' : (R : ℂ) * Φ w = w * (ρ ((R : ℂ) / w) - ρ z₀) := by
      have := congrArg (w * ·) hm
      field_simp [hw0] at this
      exact this
    exact hm'.symm
  have hg_deriv : ∀ w ∈ Metric.ball (0 : ℂ) 1,
      HasDerivAt g ((Φ w - w * deriv Φ w) / Φ w ^ 2) w := fun w hw ↦ by
    have hΦ_d : HasDerivAt Φ (deriv Φ w) w :=
      (hΦ_diff.differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt
    exact ((hasDerivAt_id' w).div hΦ_d (hΦ_ne w hw)).congr_deriv (by ring)
  have hg_schlicht : IsSchlicht g := by
    refine isSchlicht_iff.mpr ⟨differentiableOn_id.div hΦ_diff hΦ_ne, fun w₁ hw₁ w₂ hw₂ heq ↦ ?_,
      by simp [g], ?_⟩
    · by_cases hw₁0 : w₁ = 0
      · subst hw₁0
        have h0 : w₂ / Φ w₂ = 0 := by simpa [g] using heq.symm
        exact ((div_eq_zero_iff.mp h0).resolve_right (hΦ_ne w₂ hw₂)).symm
      · have hgw₁_ne : g w₁ ≠ 0 := div_ne_zero hw₁0 (hΦ_ne w₁ hw₁)
        have hw₂0 : w₂ ≠ 0 := fun h0 ↦ hgw₁_ne (heq.trans (by simp [g, h0]))
        rw [hg_eq w₁ hw₁ hw₁0, hg_eq w₂ hw₂ hw₂0] at heq
        have hsub_eq : ρ ((R : ℂ) / w₁) - ρ z₀ = ρ ((R : ℂ) / w₂) - ρ z₀ := by
          have h1 := (div_eq_div_iff (hρ_sub_ne w₁ hw₁ hw₁0) (hρ_sub_ne w₂ hw₂ hw₂0)).mp heq
          exact (mul_left_cancel₀ hRc_ne h1).symm
        have hdiv_eq : (R : ℂ) / w₁ = (R : ℂ) / w₂ := ρ.injective (sub_left_inj.mp hsub_eq)
        have h2 := (div_eq_div_iff hw₁0 hw₂0).mp hdiv_eq
        exact (mul_left_cancel₀ hRc_ne h2).symm
    · rw [(hg_deriv 0 h0_ball).deriv, hΦ0]; ring
  have hΦ_d0 : HasDerivAt Φ (-(R : ℂ)⁻¹ * ρ z₀) 0 := by
    have hH_d0 : DifferentiableAt ℂ (exteriorDisplacement ρ) 0 :=
      hH_diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self (one_div_pos.mpr hR)))
    have hG_d0 : HasDerivAt G (-ρ z₀) 0 :=
      ((hasDerivAt_id' (0 : ℂ)).fun_mul (hH_d0.hasDerivAt.sub_const (ρ z₀))).congr_deriv
        (by simp)
    have hs_d0 : HasDerivAt sMap (R : ℂ)⁻¹ 0 := by
      simpa using (hasDerivAt_id' (0 : ℂ)).const_mul (R : ℂ)⁻¹
    have hG_comp : HasDerivAt (fun w ↦ G (sMap w)) (-ρ z₀ * (R : ℂ)⁻¹) 0 := by
      have h0 : sMap 0 = 0 := by simp [sMap]
      exact (h0 ▸ hG_d0).comp 0 hs_d0
    exact ((hasDerivAt_const (0 : ℂ) (1 : ℂ)).fun_add hG_comp).congr_deriv (by ring)
  have hΦ_an0 : AnalyticAt ℂ Φ 0 := hΦ_diff.analyticAt (isOpen_ball.mem_nhds h0_ball)
  have hnum_d0 : HasDerivAt (fun w ↦ Φ w - w * deriv Φ w) 0 0 := by
    have hd_prod : HasDerivAt (fun w ↦ w * deriv Φ w) (deriv Φ 0) 0 :=
      ((hasDerivAt_id' (0 : ℂ)).fun_mul hΦ_an0.deriv.differentiableAt.hasDerivAt).congr_deriv
        (by ring)
    exact (hΦ_an0.differentiableAt.hasDerivAt.fun_sub hd_prod).congr_deriv (by ring)
  have hden_d0 : HasDerivAt (fun w ↦ Φ w ^ 2) (2 * deriv Φ 0) 0 := by
    have hpow := (hΦ_an0.differentiableAt.hasDerivAt).pow 2
    exact hpow.congr_deriv (by rw [hΦ0]; ring)
  have hg_d2 : HasDerivAt (fun w ↦ (Φ w - w * deriv Φ w) / Φ w ^ 2) (-2 * deriv Φ 0) 0 := by
    have hdiv := hnum_d0.div hden_d0 (by rw [hΦ0]; norm_num)
    exact hdiv.congr_deriv (by rw [hΦ0]; ring)
  have hev_dg : deriv g =ᶠ[𝓝 0] fun w ↦ (Φ w - w * deriv Φ w) / Φ w ^ 2 := by
    filter_upwards [isOpen_ball.mem_nhds h0_ball] with w hw using (hg_deriv w hw).deriv
  have hiter2 : iteratedDeriv 2 g 0 / 2 = ρ z₀ / (R : ℂ) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hev_dg.deriv_eq, hg_d2.deriv, hΦ_d0.deriv]
    ring
  have hbieb := norm_iteratedDeriv_two_zero_div_two_le_two hg_schlicht
  rw [hiter2, norm_div, _root_.Complex.norm_of_nonneg hR.le, div_le_iff₀ hR] at hbieb
  exact hbieb

/-- Unconditional sharp global displacement bound for compactly supported Beltrami solutions
conformal at `∞`: if `IsCompactBeltramiSolution k μ ρ` holds and
`tsupport μ ⊆ closedBall 0 R` with `R > 0`, then `‖ρ z - z‖ ≤ 3 * R` for every `z ∈ ℂ`. -/
theorem norm_apply_sub_self_le_three_mul_of_tsupport_subset_closedBall {k : ℝ} {μ : ℂ → ℂ}
    {ρ : ℂ ≃ₜ ℂ} (hρ : IsCompactBeltramiSolution k μ ρ) {R : ℝ} (hR : 0 < R)
    (hsupp : tsupport μ ⊆ Metric.closedBall (0 : ℂ) R) (z : ℂ) :
    ‖ρ z - z‖ ≤ 3 * R := by
  refine norm_sub_self_le_of_forall_mem_closedBall_le hρ hR hsupp (fun w hw ↦ ?_) z
  have hρw := norm_apply_le_two_mul_of_tsupport_subset_closedBall hρ hR hsupp hw
  have hw_le : ‖w‖ ≤ R := mem_closedBall_zero_iff.mp hw
  calc ‖ρ w - w‖ ≤ ‖ρ w‖ + ‖w‖ := norm_sub_le _ _
    _ ≤ 2 * R + R := add_le_add hρw hw_le
    _ = 3 * R := by ring

/-- Every compactly supported `k`-Beltrami solution `ρ` conformal at `∞` has uniformly bounded
global displacement: there exists `C ≥ 0` such that `‖ρ z - z‖ ≤ C` for all `z ∈ ℂ`. -/
theorem exists_norm_sub_self_le_of_isCompactBeltramiSolution {k : ℝ} {μ : ℂ → ℂ} {ρ : ℂ ≃ₜ ℂ}
    (hρ : IsCompactBeltramiSolution k μ ρ) :
    ∃ C ≥ 0, ∀ z : ℂ, ‖ρ z - z‖ ≤ C := by
  have hev : ∀ᶠ z : ℂ in cocompact ℂ, ‖ρ z - z‖ ≤ 1 := by
    filter_upwards [hρ.tendsto_sub_cocompact.eventually
      (Metric.closedBall_mem_nhds (0 : ℂ) one_pos)] with z hz using mem_closedBall_zero_iff.mp hz
  obtain ⟨K, hK, hK_compl⟩ := mem_cocompact.mp hev
  obtain ⟨z₀, _, hz₀⟩ := (hK.union isCompact_singleton).exists_isMaxOn ⟨(0 : ℂ), Or.inr rfl⟩
    (ρ.continuous.sub continuous_id).norm.continuousOn
  refine ⟨max ‖ρ z₀ - z₀‖ 1, zero_le_one.trans (le_max_right _ _), fun z ↦ ?_⟩
  by_cases hz : z ∈ K
  · exact (hz₀ (Or.inl hz)).trans (le_max_left _ _)
  · exact (hK_compl hz).trans (le_max_right _ _)

end ExteriorDisplacement

section OriginBeltramiHomeomorph

/-- The origin-centered planar homeomorphism `z ↦ ρ z - ρ 0` associated with any homeomorphism
`ρ : ℂ ≃ₜ ℂ`, with explicit inverse `w ↦ ρ.symm (w + ρ 0)`. -/
@[expose] noncomputable def originBeltramiHomeomorph (ρ : ℂ ≃ₜ ℂ) : ℂ ≃ₜ ℂ where
  toFun z := ρ z - ρ 0
  invFun w := ρ.symm (w + ρ 0)
  left_inv _ := by simp
  right_inv _ := by simp
  continuous_toFun := ρ.continuous.sub continuous_const
  continuous_invFun := ρ.symm.continuous.comp (continuous_id.add continuous_const)

/-- Pointwise evaluation of `PaperLib.Complex.originBeltramiHomeomorph`. -/
@[simp, grind =]
lemma originBeltramiHomeomorph_apply (ρ : ℂ ≃ₜ ℂ) (z : ℂ) :
    originBeltramiHomeomorph ρ z = ρ z - ρ 0 := rfl

/-- Pointwise evaluation of the inverse of `PaperLib.Complex.originBeltramiHomeomorph`. -/
@[simp, grind =]
lemma originBeltramiHomeomorph_symm_apply (ρ : ℂ ≃ₜ ℂ) (w : ℂ) :
    (originBeltramiHomeomorph ρ).symm w = ρ.symm (w + ρ 0) := rfl

/-- Function-level unfolding of `PaperLib.Complex.originBeltramiHomeomorph`. -/
lemma originBeltramiHomeomorph_def (ρ : ℂ ≃ₜ ℂ) :
    (originBeltramiHomeomorph ρ : ℂ → ℂ) = fun z ↦ ρ z - ρ 0 := rfl

/-- Origin-centering the identity homeomorphism yields the identity homeomorphism. -/
@[simp]
theorem originBeltramiHomeomorph_refl :
    originBeltramiHomeomorph (Homeomorph.refl ℂ) = Homeomorph.refl ℂ := by
  ext z; simp

/-- Origin-centering is idempotent on `ℂ ≃ₜ ℂ`. -/
@[simp]
theorem originBeltramiHomeomorph_idem (ρ : ℂ ≃ₜ ℂ) :
    originBeltramiHomeomorph (originBeltramiHomeomorph ρ) = originBeltramiHomeomorph ρ := by
  ext z; simp

/-- When `ρ₁ 0 = 0`, origin-centering a composition `ρ₁.trans ρ₂` commutes with `ρ₁`. -/
theorem originBeltramiHomeomorph_trans_of_map_zero {ρ₁ ρ₂ : ℂ ≃ₜ ℂ} (h0 : ρ₁ 0 = 0) :
    originBeltramiHomeomorph (ρ₁.trans ρ₂) = ρ₁.trans (originBeltramiHomeomorph ρ₂) := by
  ext z; simp [h0]

/-- `originBeltramiHomeomorph ρ` fixes `0 ∈ ℂ`. -/
theorem originBeltramiHomeomorph_zero (ρ : ℂ ≃ₜ ℂ) : originBeltramiHomeomorph ρ 0 = 0 :=
  sub_self (ρ 0)

/-- The inverse `(originBeltramiHomeomorph ρ).symm` fixes `0 ∈ ℂ`. -/
theorem originBeltramiHomeomorph_symm_zero (ρ : ℂ ≃ₜ ℂ) :
    (originBeltramiHomeomorph ρ).symm 0 = 0 := by simp

/-- Zero-locus characterization: `originBeltramiHomeomorph ρ z = 0 ↔ z = 0`. -/
theorem originBeltramiHomeomorph_eq_zero_iff (ρ : ℂ ≃ₜ ℂ) (z : ℂ) :
    originBeltramiHomeomorph ρ z = 0 ↔ z = 0 :=
  sub_eq_zero.trans ρ.injective.eq_iff

/-- Zero-locus characterization for the inverse:
`(originBeltramiHomeomorph ρ).symm w = 0 ↔ w = 0`. -/
theorem originBeltramiHomeomorph_symm_eq_zero_iff (ρ : ℂ ≃ₜ ℂ) (w : ℂ) :
    (originBeltramiHomeomorph ρ).symm w = 0 ↔ w = 0 := by
  rw [← (originBeltramiHomeomorph ρ).injective.eq_iff, Homeomorph.apply_symm_apply,
    originBeltramiHomeomorph_zero]

private lemma fderiv_originBeltramiHomeomorph (ρ : ℂ ≃ₜ ℂ) (z : ℂ) :
    fderiv ℝ (originBeltramiHomeomorph ρ : ℂ → ℂ) z = fderiv ℝ (ρ : ℂ → ℂ) z := by
  rw [originBeltramiHomeomorph_def, fderiv_sub_const]

/-- `planarWirtingerDeriv` is invariant under replacing `ρ` by `originBeltramiHomeomorph ρ`. -/
@[simp]
theorem planarWirtingerDeriv_originBeltramiHomeomorph (ρ : ℂ ≃ₜ ℂ) (z : ℂ) :
    planarWirtingerDeriv (originBeltramiHomeomorph ρ) z = planarWirtingerDeriv ρ z := by
  rw [originBeltramiHomeomorph_def, planarWirtingerDeriv_sub_const]

/-- `planarWirtingerDerivBar` is invariant under replacing `ρ` by `originBeltramiHomeomorph ρ`. -/
@[simp]
theorem planarWirtingerDerivBar_originBeltramiHomeomorph (ρ : ℂ ≃ₜ ℂ) (z : ℂ) :
    planarWirtingerDerivBar (originBeltramiHomeomorph ρ) z = planarWirtingerDerivBar ρ z := by
  rw [originBeltramiHomeomorph_def, planarWirtingerDerivBar_sub_const]

/-- `complexJacobian` is invariant under replacing `ρ` by `originBeltramiHomeomorph ρ`. -/
@[simp]
theorem complexJacobian_originBeltramiHomeomorph (ρ : ℂ ≃ₜ ℂ) (z : ℂ) :
    complexJacobian (originBeltramiHomeomorph ρ) z = complexJacobian ρ z := by
  simp only [complexJacobian_apply, planarWirtingerDeriv_originBeltramiHomeomorph,
    planarWirtingerDerivBar_originBeltramiHomeomorph]

private lemma isQuasiconformalHomeomorphOn_originBeltramiHomeomorph_univ {K : ℝ} {ρ : ℂ ≃ₜ ℂ}
    (hqc : IsQuasiconformalHomeomorphOn K ρ Set.univ Set.univ) :
    IsQuasiconformalHomeomorphOn K (originBeltramiHomeomorph ρ) Set.univ Set.univ := by
  rw [isQuasiconformalHomeomorphOn_iff]
  refine ⟨hqc.one_le,
    ⟨(Homeomorph.Set.univ ℂ).trans
      ((originBeltramiHomeomorph ρ).trans (Homeomorph.Set.univ ℂ).symm), fun _ ↦ rfl⟩,
    hqc.isACLOn.sub_const (ρ 0), ?_, ?_, ?_, ?_⟩
  · have hfd : (fun z : ℂ ↦ ‖fderiv ℝ (originBeltramiHomeomorph ρ : ℂ → ℂ) z‖ ^ 2) =
        fun z : ℂ ↦ ‖fderiv ℝ (ρ : ℂ → ℂ) z‖ ^ 2 :=
      funext fun z ↦ by rw [fderiv_originBeltramiHomeomorph]
    exact hfd ▸ hqc.locallyIntegrableOn
  · filter_upwards [hqc.ae_differentiableAt] with z hz
    rw [originBeltramiHomeomorph_def]
    exact hz.sub_const (ρ 0)
  · simpa only [complexJacobian_originBeltramiHomeomorph] using hqc.ae_complexJacobian_pos
  · simpa only [planarWirtingerDeriv_originBeltramiHomeomorph,
      planarWirtingerDerivBar_originBeltramiHomeomorph] using hqc.ae_norm_planarWirtingerDerivBar_le

/-- For any compactly supported `k`-Beltrami solution `ρ` conformal at `∞`,
`originBeltramiHomeomorph ρ` is an analytic `maximalDilatation k`-quasiconformal
self-homeomorphism of `ℂ`. -/
theorem isQuasiconformalHomeomorphOn_originBeltramiHomeomorph {k : ℝ} {μ : ℂ → ℂ} {ρ : ℂ ≃ₜ ℂ}
    (hρ : IsCompactBeltramiSolution k μ ρ) :
    IsQuasiconformalHomeomorphOn (maximalDilatation k) (originBeltramiHomeomorph ρ)
      Set.univ Set.univ :=
  isQuasiconformalHomeomorphOn_originBeltramiHomeomorph_univ hρ.isQuasiconformalHomeomorphOn

/-- For any compactly supported `k`-Beltrami solution `ρ` conformal at `∞`,
`originBeltramiHomeomorph ρ` is a global quasiconformal homeomorphism of `ℂ`. -/
theorem isQuasiconformalHomeomorph_originBeltramiHomeomorph {k : ℝ} {μ : ℂ → ℂ} {ρ : ℂ ≃ₜ ℂ}
    (hρ : IsCompactBeltramiSolution k μ ρ) :
    IsQuasiconformalHomeomorph (originBeltramiHomeomorph ρ) :=
  ⟨maximalDilatation k, isQuasiconformalHomeomorphOn_originBeltramiHomeomorph hρ⟩

/-- For any compactly supported `k`-Beltrami solution `ρ` conformal at `∞`,
`originBeltramiHomeomorph ρ` solves `∂_{\bar z} φ(z) = μ(z) * ∂_z φ(z)` almost everywhere on `ℂ`. -/
theorem ae_planarWirtingerDerivBar_originBeltramiHomeomorph {k : ℝ} {μ : ℂ → ℂ} {ρ : ℂ ≃ₜ ℂ}
    (hρ : IsCompactBeltramiSolution k μ ρ) :
    ∀ᵐ z : ℂ ∂volume,
      planarWirtingerDerivBar (originBeltramiHomeomorph ρ) z =
        μ z * planarWirtingerDeriv (originBeltramiHomeomorph ρ) z := by
  simp_rw [planarWirtingerDeriv_originBeltramiHomeomorph,
    planarWirtingerDerivBar_originBeltramiHomeomorph]
  exact hρ.ae_planarWirtingerDerivBar_eq

/-- For any compactly supported `k`-Beltrami solution `ρ` conformal at `∞`,
`originBeltramiHomeomorph ρ` is complex differentiable on `(tsupport μ)ᶜ`. -/
theorem differentiableOn_originBeltramiHomeomorph {k : ℝ} {μ : ℂ → ℂ} {ρ : ℂ ≃ₜ ℂ}
    (hρ : IsCompactBeltramiSolution k μ ρ) :
    DifferentiableOn ℂ (originBeltramiHomeomorph ρ) (tsupport μ)ᶜ := by
  rw [originBeltramiHomeomorph_def]
  exact hρ.differentiableOn_compl_tsupport.sub_const (ρ 0)

/-- Exact monic cocompact asymptotic for `originBeltramiHomeomorph`: for any compactly supported
`k`-Beltrami solution `ρ` conformal at `∞`,
`lim_{z → ∞} originBeltramiHomeomorph ρ z / z = 1` along `cocompact ℂ`. -/
theorem tendsto_originBeltramiHomeomorph_div_self_cocompact {k : ℝ} {μ : ℂ → ℂ} {ρ : ℂ ≃ₜ ℂ}
    (hρ : IsCompactBeltramiSolution k μ ρ) :
    Tendsto (fun z : ℂ ↦ originBeltramiHomeomorph ρ z / z) (cocompact ℂ) (𝓝 1) := by
  have hinv : Tendsto (fun z : ℂ ↦ z⁻¹) (cocompact ℂ) (𝓝 0) :=
    Metric.cobounded_eq_cocompact (α := ℂ) ▸ tendsto_inv₀_cobounded
  have h1 : Tendsto (fun z : ℂ ↦ 1 + (ρ z - z) * z⁻¹ - ρ 0 * z⁻¹) (cocompact ℂ) (𝓝 1) := by
    have ha := hρ.tendsto_sub_cocompact.mul hinv
    have hb := (tendsto_const_nhds (x := ρ 0)).mul hinv
    simpa using ((tendsto_const_nhds (x := (1 : ℂ))).add ha).sub hb
  refine h1.congr' ?_
  filter_upwards [(isCompact_singleton : IsCompact ({(0 : ℂ)} : Set ℂ)).compl_mem_cocompact]
    with z hz
  have hz0 : z ≠ 0 := Set.mem_compl_singleton_iff.mp hz
  rw [originBeltramiHomeomorph_apply]
  field_simp [hz0]
  ring

/-- Exact monic cocompact asymptotic for `(originBeltramiHomeomorph ρ).symm`: for any compactly
supported `k`-Beltrami solution `ρ` conformal at `∞`,
`lim_{w → ∞} (originBeltramiHomeomorph ρ).symm w / w = 1` along `cocompact ℂ`. -/
theorem tendsto_originBeltramiHomeomorph_symm_div_self_cocompact {k : ℝ} {μ : ℂ → ℂ} {ρ : ℂ ≃ₜ ℂ}
    (hρ : IsCompactBeltramiSolution k μ ρ) :
    Tendsto (fun w : ℂ ↦ (originBeltramiHomeomorph ρ).symm w / w) (cocompact ℂ) (𝓝 1) := by
  let φ := originBeltramiHomeomorph ρ
  have hcomp : Tendsto (fun w : ℂ ↦ φ (φ.symm w) / φ.symm w) (cocompact ℂ) (𝓝 1) :=
    (tendsto_originBeltramiHomeomorph_div_self_cocompact hρ).comp
      φ.symm.isClosedEmbedding.tendsto_cocompact
  have hinv := hcomp.inv₀ one_ne_zero
  rw [inv_one] at hinv
  refine hinv.congr' ?_
  have hw_ne : ∀ᶠ w : ℂ in cocompact ℂ, w ≠ 0 :=
    (isCompact_singleton : IsCompact ({(0 : ℂ)} : Set ℂ)).compl_mem_cocompact
  have hz_ne : ∀ᶠ w : ℂ in cocompact ℂ, φ.symm w ≠ 0 :=
    φ.symm.isClosedEmbedding.tendsto_cocompact.eventually hw_ne
  filter_upwards [hw_ne, hz_ne] with w hw0 hz0
  rw [φ.apply_symm_apply, inv_div]

/-- Uniform global displacement bound for `originBeltramiHomeomorph`: for any compactly supported
`k`-Beltrami solution `ρ` conformal at `∞`, there exists `C ≥ 0` such that
`‖originBeltramiHomeomorph ρ z - z‖ ≤ C` for every `z ∈ ℂ`. -/
theorem exists_norm_originBeltramiHomeomorph_sub_self_le {k : ℝ} {μ : ℂ → ℂ} {ρ : ℂ ≃ₜ ℂ}
    (hρ : IsCompactBeltramiSolution k μ ρ) :
    ∃ C ≥ 0, ∀ z : ℂ, ‖originBeltramiHomeomorph ρ z - z‖ ≤ C := by
  obtain ⟨C₀, hC₀, hbound⟩ := exists_norm_sub_self_le_of_isCompactBeltramiSolution hρ
  refine ⟨C₀ + ‖ρ 0‖, add_nonneg hC₀ (norm_nonneg _), fun z ↦ ?_⟩
  have heq : originBeltramiHomeomorph ρ z - z = (ρ z - z) - ρ 0 := by
    rw [originBeltramiHomeomorph_apply]; ring
  calc ‖originBeltramiHomeomorph ρ z - z‖ = ‖(ρ z - z) - ρ 0‖ := by rw [heq]
    _ ≤ ‖ρ z - z‖ + ‖ρ 0‖ := norm_sub_le _ _
    _ ≤ C₀ + ‖ρ 0‖ := add_le_add_left (hbound z) _

/-- Unconditional sharp global displacement bound for `originBeltramiHomeomorph`: if
`IsCompactBeltramiSolution k μ ρ` holds and `tsupport μ ⊆ closedBall 0 R` with `R > 0`, then
`‖originBeltramiHomeomorph ρ z - z‖ ≤ 5 * R` for every `z ∈ ℂ`. -/
theorem norm_originBeltramiHomeomorph_sub_self_le_five_mul {k : ℝ} {μ : ℂ → ℂ} {ρ : ℂ ≃ₜ ℂ}
    (hρ : IsCompactBeltramiSolution k μ ρ) {R : ℝ} (hR : 0 < R)
    (hsupp : tsupport μ ⊆ Metric.closedBall (0 : ℂ) R) (z : ℂ) :
    ‖originBeltramiHomeomorph ρ z - z‖ ≤ 5 * R := by
  have h3 := norm_apply_sub_self_le_three_mul_of_tsupport_subset_closedBall hρ hR hsupp z
  have h0_mem : (0 : ℂ) ∈ Metric.closedBall (0 : ℂ) R := by
    simpa [mem_closedBall_zero_iff] using hR.le
  have h2 := norm_apply_le_two_mul_of_tsupport_subset_closedBall hρ hR hsupp h0_mem
  have heq : originBeltramiHomeomorph ρ z - z = (ρ z - z) - ρ 0 := by
    rw [originBeltramiHomeomorph_apply]; ring
  calc ‖originBeltramiHomeomorph ρ z - z‖ = ‖(ρ z - z) - ρ 0‖ := by rw [heq]
    _ ≤ ‖ρ z - z‖ + ‖ρ 0‖ := norm_sub_le _ _
    _ ≤ 3 * R + 2 * R := add_le_add h3 h2
    _ = 5 * R := by ring

end OriginBeltramiHomeomorph

section InverseQuasiconformalityAndConjugacy

/-- Restricting a global analytic `K`-quasiconformal self-homeomorphism `φ : ℂ ≃ₜ ℂ` to the
preimage `φ ⁻¹' Ω'` yields an analytic `K`-quasiconformal homeomorphism from `φ ⁻¹' Ω'` onto
`Ω'`. -/
theorem isQuasiconformalHomeomorphOn_preimage_of_univ {K : ℝ} (φ : ℂ ≃ₜ ℂ)
    (hqc : IsQuasiconformalHomeomorphOn K φ Set.univ Set.univ) (Ω' : Set ℂ) :
    IsQuasiconformalHomeomorphOn K φ (φ ⁻¹' Ω') Ω' := by
  have hinv_mem : ∀ w : Ω', φ.symm w.1 ∈ φ ⁻¹' Ω' := fun w ↦ by
    rw [Set.mem_preimage, φ.apply_symm_apply]; exact w.2
  let e : (φ ⁻¹' Ω') ≃ₜ Ω' :=
    { toFun := fun z ↦ ⟨φ z.1, z.2⟩
      invFun := fun w ↦ ⟨φ.symm w.1, hinv_mem w⟩
      left_inv := fun z ↦ Subtype.ext (φ.symm_apply_apply z.1)
      right_inv := fun w ↦ Subtype.ext (φ.apply_symm_apply w.1)
      continuous_toFun := (φ.continuous.comp continuous_subtype_val).subtype_mk fun z ↦ z.2
      continuous_invFun := (φ.symm.continuous.comp continuous_subtype_val).subtype_mk hinv_mem }
  rw [isQuasiconformalHomeomorphOn_iff]
  refine ⟨hqc.one_le, ⟨e, fun _ ↦ rfl⟩,
    hqc.isACLOn.mono (Set.subset_univ _),
    (locallyIntegrableOn_univ.mp hqc.locallyIntegrableOn).locallyIntegrableOn (φ ⁻¹' Ω'),
    ae_restrict_of_ae (by simpa only [Measure.restrict_univ] using hqc.ae_differentiableAt),
    ae_restrict_of_ae (by simpa only [Measure.restrict_univ] using hqc.ae_complexJacobian_pos),
    ae_restrict_of_ae
      (by simpa only [Measure.restrict_univ] using hqc.ae_norm_planarWirtingerDerivBar_le)⟩

private noncomputable def mulLeftRealCLM (a : ℂ) : ℂ →L[ℝ] ℂ :=
  (a • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ

private lemma mulLeftRealCLM_apply (a w : ℂ) : mulLeftRealCLM a w = a * w := rfl

private noncomputable def affineBeltramiInvCLM (c : ℂ) : ℂ →L[ℝ] ℂ :=
  ((1 - ‖c‖ ^ 2 : ℝ)⁻¹) •
    (mulLeftRealCLM (1 + c) -
      (mulLeftRealCLM (c * conj (1 + c))).comp conjCLE.toContinuousLinearMap)

private lemma affineBeltramiInvCLM_eval (c w : ℂ) :
    affineBeltramiInvCLM c w =
      (((1 - ‖c‖ ^ 2 : ℝ)⁻¹ : ℝ) : ℂ) * ((1 + c) * w - c * conj (1 + c) * conj w) := by
  simp only [affineBeltramiInvCLM, smul_apply, sub_apply, ContinuousLinearMap.comp_apply,
    mulLeftRealCLM_apply, ContinuousLinearEquiv.coe_coe, conjCLE_apply, _root_.Complex.real_smul]

private lemma affineBeltramiInvCLM_apply (c : ℂ) (hc : ‖c‖ < 1) (w : ℂ) :
    affineBeltramiInvCLM c w = (affineBeltramiHomeomorph c hc).symm w := by
  rw [affineBeltramiInvCLM_eval, affineBeltramiHomeomorph_symm_apply, _root_.Complex.real_smul,
    map_mul, mul_assoc]

private lemma planarWirtingerDeriv_affineBeltramiHomeomorph_symm (c : ℂ) (hc : ‖c‖ < 1) (w : ℂ) :
    planarWirtingerDeriv (affineBeltramiHomeomorph c hc).symm w =
      (((1 - ‖c‖ ^ 2 : ℝ)⁻¹ : ℝ) : ℂ) * (1 + c) := by
  have h : (⇑(affineBeltramiHomeomorph c hc).symm : ℂ → ℂ) = ⇑(affineBeltramiInvCLM c) :=
    funext fun u ↦ (affineBeltramiInvCLM_apply c hc u).symm
  rw [planarWirtingerDeriv_eq_fderiv, h, (affineBeltramiInvCLM c).fderiv,
    affineBeltramiInvCLM_eval, affineBeltramiInvCLM_eval]
  simp only [map_one, mul_one, conj_I, mul_neg]
  linear_combination -((((1 - ‖c‖ ^ 2 : ℝ)⁻¹ : ℝ) : ℂ) * (1 + c) +
    (((1 - ‖c‖ ^ 2 : ℝ)⁻¹ : ℝ) : ℂ) * (c * conj (1 + c))) * I_mul_I / 2

private lemma planarWirtingerDerivBar_affineBeltramiHomeomorph_symm (c : ℂ) (hc : ‖c‖ < 1)
    (w : ℂ) :
    planarWirtingerDerivBar (affineBeltramiHomeomorph c hc).symm w =
      -((((1 - ‖c‖ ^ 2 : ℝ)⁻¹ : ℝ) : ℂ) * (c * conj (1 + c))) := by
  have h : (⇑(affineBeltramiHomeomorph c hc).symm : ℂ → ℂ) = ⇑(affineBeltramiInvCLM c) :=
    funext fun u ↦ (affineBeltramiInvCLM_apply c hc u).symm
  rw [planarWirtingerDerivBar_eq_fderiv, h, (affineBeltramiInvCLM c).fderiv,
    affineBeltramiInvCLM_eval, affineBeltramiInvCLM_eval]
  simp only [map_one, mul_one, conj_I, mul_neg]
  linear_combination ((((1 - ‖c‖ ^ 2 : ℝ)⁻¹ : ℝ) : ℂ) * (1 + c) +
    (((1 - ‖c‖ ^ 2 : ℝ)⁻¹ : ℝ) : ℂ) * (c * conj (1 + c))) * I_mul_I / 2

/-- Identity base case for inverse quasiconformality: for every `K ≥ 1` and every set `Ω ⊆ ℂ`, the
identity map `id` is `K`-quasiconformal on `Ω`. -/
theorem isQuasiconformalHomeomorphOn_symm_id {K : ℝ} (hK : 1 ≤ K) (Ω : Set ℂ) :
    IsQuasiconformalHomeomorphOn K (id : ℂ → ℂ) Ω Ω :=
  isQuasiconformalHomeomorphOn_id hK Ω

/-- Explicit non-holomorphic inverse quasiconformality witness (`K > 1` when `c ≠ 0`): for
`‖c‖ < 1`, the inverse `(affineBeltramiHomeomorph c hc).symm` is an analytic
`maximalDilatation ‖c‖`-quasiconformal self-homeomorphism of `ℂ`. -/
theorem isQuasiconformalHomeomorphOn_affineBeltramiHomeomorph_symm {c : ℂ} (hc : ‖c‖ < 1) :
    IsQuasiconformalHomeomorphOn (maximalDilatation ‖c‖)
      (affineBeltramiHomeomorph c hc).symm Set.univ Set.univ := by
  have hk : IsBeltramiCoeff ‖c‖ := ⟨norm_nonneg c, hc⟩
  have h1c : 1 + c ≠ 0 := fun h ↦ by simp [eq_neg_of_add_eq_zero_right h] at hc
  have hden_pos : 0 < 1 - ‖c‖ ^ 2 := by nlinarith [norm_nonneg c]
  have hcoe : (⇑(affineBeltramiHomeomorph c hc).symm : ℂ → ℂ) = ⇑(affineBeltramiInvCLM c) :=
    funext fun u ↦ (affineBeltramiInvCLM_apply c hc u).symm
  have hcd : ContDiff ℝ 1 (⇑(affineBeltramiHomeomorph c hc).symm : ℂ → ℂ) :=
    hcoe ▸ (affineBeltramiInvCLM c).contDiff
  let e : (Set.univ : Set ℂ) ≃ₜ (Set.univ : Set ℂ) :=
    (Homeomorph.Set.univ ℂ).trans
      ((affineBeltramiHomeomorph c hc).symm.trans (Homeomorph.Set.univ ℂ).symm)
  have hcont_fd :
      Continuous (fun w : ℂ ↦ ‖fderiv ℝ (⇑(affineBeltramiHomeomorph c hc).symm) w‖ ^ 2) :=
    (continuous_norm.comp (hcd.continuous_fderiv one_ne_zero)).pow 2
  refine ⟨one_le_maximalDilatation hk, ⟨e, fun _ ↦ rfl⟩,
    isACLOn_of_contDiffOn hcd.contDiffOn,
    hcont_fd.locallyIntegrable.locallyIntegrableOn _,
    Eventually.of_forall fun w ↦ hcd.differentiable one_ne_zero w,
    Eventually.of_forall fun w ↦ ?_,
    Eventually.of_forall fun w ↦ ?_⟩
  · rw [complexJacobian_apply, planarWirtingerDeriv_affineBeltramiHomeomorph_symm c hc w,
      planarWirtingerDerivBar_affineBeltramiHomeomorph_symm c hc w, norm_neg, norm_mul, norm_mul,
      norm_mul, _root_.Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hden_pos.le),
      norm_conj]
    have h1c_pos : 0 < ‖1 + c‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr h1c)
    have hfac : ((1 - ‖c‖ ^ 2)⁻¹ * ‖1 + c‖) ^ 2 - ((1 - ‖c‖ ^ 2)⁻¹ * (‖c‖ * ‖1 + c‖)) ^ 2 =
        (1 - ‖c‖ ^ 2)⁻¹ ^ 2 * ‖1 + c‖ ^ 2 * (1 - ‖c‖ ^ 2) := by ring
    rw [hfac]
    positivity
  · rw [beltramiEccentricity_maximalDilatation hc,
      planarWirtingerDeriv_affineBeltramiHomeomorph_symm c hc w,
      planarWirtingerDerivBar_affineBeltramiHomeomorph_symm c hc w, norm_neg, norm_mul, norm_mul,
      norm_mul, norm_conj]
    exact le_of_eq (by ring)

/-- Dilatation-sharpness counterexample (`K(f⁻¹) = K(f)`): for every `c : ℂ` with `‖c‖ < 1` and
every `K < maximalDilatation ‖c‖`, `(affineBeltramiHomeomorph c hc).symm` fails
`IsQuasiconformalHomeomorphOn K _ Set.univ Set.univ` (in particular, when `c ≠ 0`, every admissible
dilatation `1 ≤ K < maximalDilatation ‖c‖` fails). -/
theorem not_isQuasiconformalHomeomorphOn_affineBeltramiHomeomorph_symm_of_lt {c : ℂ}
    (hc : ‖c‖ < 1) {K : ℝ} (hK : K < maximalDilatation ‖c‖) :
    ¬ IsQuasiconformalHomeomorphOn K (affineBeltramiHomeomorph c hc).symm Set.univ Set.univ := by
  intro hqc
  have hK1 : 1 ≤ K := hqc.one_le
  have h1c : 1 + c ≠ 0 := fun h ↦ by simp [eq_neg_of_add_eq_zero_right h] at hc
  have hden_pos : 0 < 1 - ‖c‖ ^ 2 := by nlinarith [norm_nonneg c]
  have hecc_lt : beltramiEccentricity K < ‖c‖ := by
    rw [beltramiEccentricity_def, div_lt_iff₀ (by linarith : (0 : ℝ) < K + 1)]
    rw [maximalDilatation_def, lt_div_iff₀ (sub_pos.mpr hc)] at hK
    linarith
  have hle := hqc.ae_norm_planarWirtingerDerivBar_le
  rw [Measure.restrict_univ] at hle
  have hfalse : ∀ᵐ _ : ℂ ∂volume, False := by
    filter_upwards [hle] with w hw
    rw [planarWirtingerDeriv_affineBeltramiHomeomorph_symm c hc w,
      planarWirtingerDerivBar_affineBeltramiHomeomorph_symm c hc w, norm_neg, norm_mul, norm_mul,
      norm_mul, _root_.Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hden_pos.le),
      norm_conj] at hw
    have hpos : 0 < (1 - ‖c‖ ^ 2)⁻¹ * ‖1 + c‖ :=
      mul_pos (inv_pos.mpr hden_pos) (norm_pos_iff.mpr h1c)
    have hmul : ‖c‖ * ((1 - ‖c‖ ^ 2)⁻¹ * ‖1 + c‖) ≤
        beltramiEccentricity K * ((1 - ‖c‖ ^ 2)⁻¹ * ‖1 + c‖) := by linarith
    have hc_le : ‖c‖ ≤ beltramiEccentricity K := le_of_mul_le_mul_right hmul hpos
    linarith
  exact (Metric.measure_ball_pos volume (0 : ℂ) one_pos).ne'
    (measure_mono_null (Set.subset_univ _) (by simpa using ae_iff.mp hfalse))

/-- Orientation-preservation sharpness counterexample: complex conjugation
`conjCLE.toHomeomorph.symm` fails `IsQuasiconformalHomeomorphOn` on `ℂ` for every `K : ℝ`. -/
theorem not_isQuasiconformalHomeomorphOn_conj_symm (K : ℝ) :
    ¬ IsQuasiconformalHomeomorphOn K conjCLE.toHomeomorph.symm Set.univ Set.univ := by
  intro hqc
  have hcoe : (⇑conjCLE.toHomeomorph.symm : ℂ → ℂ) = conj := funext fun _ ↦ rfl
  exact not_isKQuasiregularOn_conj K (hcoe ▸ hqc.isKQuasiregularOn)

/-- Global Beltrami quasiregular intertwining predicate on `ℂ`: `ρ₁` and `ρ₂` are compactly
supported `k₁`- and `k₂`-Beltrami solutions conformal at `∞` for `μ₁` and `μ₂`, and `F : ℂ → ℂ`
is a global planar `K`-quasiregular mapping satisfying
`SatisfiesBeltramiPullback μ₁ μ₂ F Set.univ`. -/
@[expose] def IsBeltramiQuasiregularIntertwining (k₁ k₂ K : ℝ) (μ₁ μ₂ F : ℂ → ℂ)
    (ρ₁ ρ₂ : ℂ ≃ₜ ℂ) : Prop :=
  IsCompactBeltramiSolution k₁ μ₁ ρ₁ ∧ IsCompactBeltramiSolution k₂ μ₂ ρ₂ ∧
    IsKQuasiregularOn K F Set.univ ∧ SatisfiesBeltramiPullback μ₁ μ₂ F Set.univ

/-- Characterization of `PaperLib.Complex.IsBeltramiQuasiregularIntertwining`. -/
@[grind =]
lemma isBeltramiQuasiregularIntertwining_iff {k₁ k₂ K : ℝ} {μ₁ μ₂ F : ℂ → ℂ} {ρ₁ ρ₂ : ℂ ≃ₜ ℂ} :
    IsBeltramiQuasiregularIntertwining k₁ k₂ K μ₁ μ₂ F ρ₁ ρ₂ ↔
      IsCompactBeltramiSolution k₁ μ₁ ρ₁ ∧ IsCompactBeltramiSolution k₂ μ₂ ρ₂ ∧
        IsKQuasiregularOn K F Set.univ ∧ SatisfiesBeltramiPullback μ₁ μ₂ F Set.univ := Iff.rfl

/-- Positive witness for arbitrary degree `d : ℕ`: `z ↦ z ^ d` satisfies
`IsBeltramiQuasiregularIntertwining` with `k₁ = k₂ = 0`, `K = 1`, `μ₁ = μ₂ = 0`, and
`ρ₁ = ρ₂ = Homeomorph.refl ℂ`. -/
theorem isBeltramiQuasiregularIntertwining_pow (d : ℕ) :
    IsBeltramiQuasiregularIntertwining 0 0 1 0 0 (fun z : ℂ ↦ z ^ d)
      (Homeomorph.refl ℂ) (Homeomorph.refl ℂ) := by
  refine ⟨isCompactBeltramiSolution_refl, isCompactBeltramiSolution_refl,
    isKQuasiregularOn_one_of_differentiableOn (differentiable_id.pow d).differentiableOn
      isOpen_univ, ?_⟩
  rw [satisfiesBeltramiPullback_iff]
  exact Eventually.of_forall fun z ↦ by simp

/-- Positive nontrivial witness (branched holomorphic covering): the quadratic map `F(z) = z ^ 2`
satisfies `IsBeltramiQuasiregularIntertwining` on `ℂ` with `k₁ = k₂ = 0`, `K = 1`, `μ₁ = μ₂ = 0`,
and `ρ₁ = ρ₂ = Homeomorph.refl ℂ`. -/
theorem isBeltramiQuasiregularIntertwining_sq :
    IsBeltramiQuasiregularIntertwining 0 0 1 0 0 (fun z : ℂ ↦ z ^ 2)
      (Homeomorph.refl ℂ) (Homeomorph.refl ℂ) :=
  isBeltramiQuasiregularIntertwining_pow 2

/-- Negative witness: complex conjugation `conj` fails `IsBeltramiQuasiregularIntertwining` for
`μ₁ = μ₂ = 0` and all `k₁, k₂, K ∈ ℝ` and `ρ₁, ρ₂ : ℂ ≃ₜ ℂ`. -/
theorem not_isBeltramiQuasiregularIntertwining_conj (k₁ k₂ K : ℝ) (ρ₁ ρ₂ : ℂ ≃ₜ ℂ) :
    ¬ IsBeltramiQuasiregularIntertwining k₁ k₂ K 0 0 conj ρ₁ ρ₂ := fun h ↦
  not_satisfiesBeltramiPullback_zero_conj_univ h.2.2.2

/-- Negative witness: for `c ≠ 0`, the identity map `z ↦ z` fails
`IsBeltramiQuasiregularIntertwining` from constant dilatation `fun _ ↦ c` to `0`. -/
theorem not_isBeltramiQuasiregularIntertwining_const_zero_id {c : ℂ} (hc : c ≠ 0)
    (k₁ k₂ K : ℝ) (ρ₁ ρ₂ : ℂ ≃ₜ ℂ) :
    ¬ IsBeltramiQuasiregularIntertwining k₁ k₂ K (fun _ ↦ c) 0 (fun z : ℂ ↦ z) ρ₁ ρ₂ := fun h ↦
  not_satisfiesBeltramiPullback_const_id_univ hc h.2.2.2

/-- Zero-dilatation conjugacy base case (`μ₁ = μ₂ = 0`, any compact Beltrami solutions `ρ₁, ρ₂`,
any entire `F`): if `ρ₁` and `ρ₂` solve the zero Beltrami equation and `F : ℂ → ℂ` is entire, then
`w ↦ ρ₂ (F (ρ₁.symm w))` is entire on `ℂ` via `IsCompactBeltramiSolution.eq_refl_of_zero`. -/
theorem differentiable_conj_of_zero_beltrami_of_differentiable {k₁ k₂ : ℝ} {F : ℂ → ℂ}
    {ρ₁ ρ₂ : ℂ ≃ₜ ℂ} (hρ₁ : IsCompactBeltramiSolution k₁ 0 ρ₁)
    (hρ₂ : IsCompactBeltramiSolution k₂ 0 ρ₂) (hF : Differentiable ℂ F) :
    Differentiable ℂ (fun w : ℂ ↦ ρ₂ (F (ρ₁.symm w))) := by
  rw [hρ₁.eq_refl_of_zero, hρ₂.eq_refl_of_zero]
  exact hF

/-- Base case (`μ₁ = μ₂ = 0`, `ρ₁ = ρ₂ = Homeomorph.refl ℂ`, `F z = z ^ d`) for Beltrami
conjugacy: for every degree `d : ℕ`, the conjugate
`w ↦ (Homeomorph.refl ℂ) ((Homeomorph.refl ℂ).symm w ^ d)` is entire on `ℂ`. -/
theorem differentiable_conj_pow_baseCase (d : ℕ) :
    Differentiable ℂ (fun w : ℂ ↦ Homeomorph.refl ℂ ((Homeomorph.refl ℂ).symm w ^ d)) :=
  differentiable_conj_of_zero_beltrami_of_differentiable
    isCompactBeltramiSolution_refl isCompactBeltramiSolution_refl (differentiable_id.pow d)

/-- Sharpness counterexample (dropping `SatisfiesBeltramiPullback`) for Beltrami conjugacy: for
`c ≠ 0` with `‖c‖ < 1`, `affineBeltramiMap c` is not `ℂ`-differentiable
(`∂_{\bar z} f_c = c / (1 + c) ≠ 0`). -/
theorem not_differentiable_affineBeltramiMap_of_ne_zero {c : ℂ} (hc0 : c ≠ 0) (hc : ‖c‖ < 1) :
    ¬ Differentiable ℂ (affineBeltramiMap c) := by
  intro hd
  have h1c : 1 + c ≠ 0 := fun h ↦ by simp [eq_neg_of_add_eq_zero_right h] at hc
  have hbar0 : planarWirtingerDerivBar (affineBeltramiMap c) 0 = 0 :=
    planarWirtingerDerivBar_of_differentiableAt (hd 0)
  rw [planarWirtingerDerivBar_affineBeltramiMap] at hbar0
  exact div_ne_zero hc0 h1c hbar0

/-- Bundled sharpness witness for Beltrami conjugacy when `SatisfiesBeltramiPullback` is dropped:
for `c ≠ 0` with `‖c‖ < 1`, `Homeomorph.refl ℂ` solves `μ₁ = μ₂ = 0`, `affineBeltramiMap c` is
globally `maximalDilatation ‖c‖`-quasiregular on `ℂ`, yet the conjugate
`w ↦ (Homeomorph.refl ℂ) (affineBeltramiMap c ((Homeomorph.refl ℂ).symm w))` fails to be
`ℂ`-differentiable. -/
theorem exists_not_differentiable_conj_without_pullback {c : ℂ} (hc0 : c ≠ 0) (hc : ‖c‖ < 1) :
    IsCompactBeltramiSolution 0 0 (Homeomorph.refl ℂ) ∧
      IsKQuasiregularOn (maximalDilatation ‖c‖) (affineBeltramiMap c) Set.univ ∧
      ¬ Differentiable ℂ
        (fun w : ℂ ↦ Homeomorph.refl ℂ (affineBeltramiMap c ((Homeomorph.refl ℂ).symm w))) :=
  ⟨isCompactBeltramiSolution_refl,
    (isQuasiconformalHomeomorphOn_affineBeltramiMap hc).isKQuasiregularOn,
    not_differentiable_affineBeltramiMap_of_ne_zero hc0 hc⟩

end InverseQuasiconformalityAndConjugacy

section MonicPowerStraightening

private lemma eq_X_pow_of_monic_of_eval_ne_zero :
    ∀ (d : ℕ) (p : Polynomial ℂ), p.Monic → p.natDegree = d →
      (∀ w : ℂ, w ≠ 0 → p.eval w ≠ 0) → p = Polynomial.X ^ d
  | 0, p, hp, hd, _ => by rw [pow_zero]; exact Polynomial.eq_one_of_monic_natDegree_zero hp hd
  | d + 1, p, hp, hd, hroot => by
      have hdeg : 0 < p.degree := by
        rw [Polynomial.degree_eq_natDegree hp.ne_zero, hd]; exact_mod_cast Nat.succ_pos d
      obtain ⟨r, hr⟩ := _root_.Complex.exists_root hdeg
      have hr0 : r = 0 := by_contra fun hne ↦ hroot r hne hr
      subst hr0
      obtain ⟨q, rfl⟩ : Polynomial.X ∣ p := by simpa using Polynomial.dvd_iff_isRoot.mpr hr
      have hq_ne : q ≠ 0 := fun h0 ↦ hp.ne_zero (by simp [h0])
      have hq_monic : q.Monic := Polynomial.Monic.def.mpr (by
        simpa [Polynomial.leadingCoeff_mul, Polynomial.monic_X.leadingCoeff] using hp.leadingCoeff)
      have hq_deg : q.natDegree = d := by
        rw [Polynomial.natDegree_mul Polynomial.X_ne_zero hq_ne, Polynomial.natDegree_X] at hd
        omega
      rw [eq_X_pow_of_monic_of_eval_ne_zero d q hq_monic hq_deg
        (fun w hw hqw ↦ hroot w hw (by simp [hqw])), ← pow_succ']

/-- Unconditional complex-analytic rigidity of monic entire functions nonvanishing off the origin:
if `P : ℂ → ℂ` is entire (`Differentiable ℂ P`), satisfies `P w ≠ 0` for all `w ≠ 0`, and satisfies
`lim_{w → ∞} P w / w ^ d = 1` along `cocompact ℂ`, then `P w = w ^ d` for every `w ∈ ℂ`. -/
theorem eq_pow_of_differentiable_of_ne_zero_of_tendsto_div_pow {d : ℕ} {P : ℂ → ℂ}
    (hP : Differentiable ℂ P) (hzero : ∀ w : ℂ, w ≠ 0 → P w ≠ 0)
    (hlim : Tendsto (fun w : ℂ ↦ P w / w ^ d) (cocompact ℂ) (𝓝 1)) (w : ℂ) :
    P w = w ^ d := by
  have hev_le : ∀ᶠ z : ℂ in cocompact ℂ, ‖P z / z ^ d‖ ≤ 2 := by
    filter_upwards [hlim.eventually (Metric.ball_mem_nhds (1 : ℂ) one_pos)] with z hz
    have hlt : ‖P z / z ^ d - 1‖ < 1 := by simpa [dist_eq_norm] using hz
    have htri := norm_le_norm_sub_add (P z / z ^ d) 1
    rw [norm_one] at htri; linarith
  obtain ⟨K, hK, hK_sub⟩ := mem_cocompact.mp hev_le
  obtain ⟨R₀, hR₀_sub⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
  let M₀ : ℝ := max R₀ 1 + 1
  have hM₀_gt_one : 1 < M₀ := by dsimp [M₀]; linarith [le_max_right R₀ 1]
  have hP_bound : ∀ z : ℂ, M₀ ≤ ‖z‖ → ‖P z‖ ≤ 2 * ‖z‖ ^ d := fun z hz ↦ by
    have hz_not_K : z ∉ K := fun hzK ↦ by
      have hle : ‖z‖ ≤ R₀ := mem_closedBall_zero_iff.mp (hR₀_sub hzK)
      dsimp [M₀] at hz; linarith [le_max_left R₀ 1]
    have hdiv_le : ‖P z / z ^ d‖ ≤ 2 := hK_sub hz_not_K
    have hz_pos : 0 < ‖z‖ := zero_lt_one.trans (hM₀_gt_one.trans_le hz)
    rwa [norm_div, norm_pow, div_le_iff₀ (pow_pos hz_pos d)] at hdiv_le
  let c : ℕ → ℂ := fun n ↦ (n.factorial : ℂ)⁻¹ * iteratedDeriv n P 0
  have hcauchy_bound : ∀ (n : ℕ) {r : ℝ}, M₀ ≤ r → ‖c n‖ * r ^ n ≤ 2 * r ^ d :=
    fun n r hr_ge ↦ by
      have hr_pos : 0 < r := zero_lt_one.trans (hM₀_gt_one.trans_le hr_ge)
      have hiter : ‖iteratedDeriv n P 0‖ ≤ n.factorial * (2 * r ^ d) / r ^ n := by
        refine _root_.Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr_pos
          hP.diffContOnCl fun z hz ↦ ?_
        have hzn : ‖z‖ = r := mem_sphere_zero_iff_norm.mp hz
        simpa only [hzn] using hP_bound z (hzn ▸ hr_ge)
      have hfac_pos : (0 : ℝ) < n.factorial := Nat.cast_pos.mpr (Nat.factorial_pos n)
      have hcn_norm : ‖c n‖ = (n.factorial : ℝ)⁻¹ * ‖iteratedDeriv n P 0‖ := by
        dsimp [c]; rw [norm_mul, norm_inv, _root_.Complex.norm_natCast]
      rw [hcn_norm, ← le_div_iff₀ (pow_pos hr_pos n)]
      calc (n.factorial : ℝ)⁻¹ * ‖iteratedDeriv n P 0‖
          ≤ (n.factorial : ℝ)⁻¹ * (n.factorial * (2 * r ^ d) / r ^ n) :=
            mul_le_mul_of_nonneg_left hiter (inv_nonneg.mpr hfac_pos.le)
        _ = 2 * r ^ d / r ^ n := by field_simp [hfac_pos.ne']
  have htc_zero : ∀ n : ℕ, d < n → c n = 0 := fun n hn ↦ by
    by_contra hc_ne
    have hc_pos : 0 < ‖c n‖ := norm_pos_iff.mpr hc_ne
    let r : ℝ := max M₀ (2 / ‖c n‖ + 1)
    have hr_ge_M₀ : M₀ ≤ r := le_max_left _ _
    have hr_gt_one : 1 < r := hM₀_gt_one.trans_le hr_ge_M₀
    have hr_pos : 0 < r := zero_lt_one.trans hr_gt_one
    have hcr_gt : 2 < ‖c n‖ * r := by
      have hr_gt2 : 2 / ‖c n‖ < r := lt_of_lt_of_le (by linarith) (le_max_right _ _)
      rwa [div_lt_iff₀ hc_pos, mul_comm] at hr_gt2
    have hcauchy := hcauchy_bound n hr_ge_M₀
    have hpow_ge : r * r ^ d ≤ r ^ n := by
      obtain ⟨m, rfl⟩ : ∃ m, n = d + 1 + m := ⟨n - (d + 1), by omega⟩
      calc r * r ^ d = (r * r ^ d) * 1 := (mul_one _).symm
        _ ≤ (r * r ^ d) * r ^ m := mul_le_mul_of_nonneg_left (one_le_pow₀ hr_gt_one.le)
            (by positivity)
        _ = r ^ (d + 1 + m) := by rw [pow_add, pow_succ, mul_comm r (r ^ d)]
    have hgt : 2 * r ^ d < ‖c n‖ * r ^ n := by
      calc 2 * r ^ d < (‖c n‖ * r) * r ^ d := mul_lt_mul_of_pos_right hcr_gt (pow_pos hr_pos d)
        _ = ‖c n‖ * (r * r ^ d) := by ring
        _ ≤ ‖c n‖ * r ^ n := mul_le_mul_of_nonneg_left hpow_ge hc_pos.le
    linarith
  have hP_sum : ∀ z : ℂ, P z = ∑ n ∈ Finset.range (d + 1), c n * z ^ n := fun z ↦ by
    have h1 : HasSum (fun n : ℕ ↦ c n * z ^ n) (P z) := by
      refine (_root_.Complex.hasSum_taylorSeries_of_entire hP 0 z).congr_fun fun n ↦ ?_
      dsimp [c]; simp only [sub_zero]; ring
    have h2 : HasSum (fun n : ℕ ↦ c n * z ^ n) (∑ n ∈ Finset.range (d + 1), c n * z ^ n) :=
      hasSum_sum_of_ne_finset_zero fun n hn ↦ by
        rw [htc_zero n (by have := Finset.mem_range.not.mp hn; omega), zero_mul]
    exact h1.unique h2
  have hcd_eq : c d = 1 := by
    have hsum0 : Tendsto (fun z : ℂ ↦ ∑ n ∈ Finset.range d, c n * (z⁻¹) ^ (d - n))
        (cocompact ℂ) (𝓝 0) := by
      have hterm : ∀ n ∈ Finset.range d,
          Tendsto (fun z : ℂ ↦ c n * (z⁻¹) ^ (d - n)) (cocompact ℂ) (𝓝 0) := fun n hn ↦ by
        have hpos : d - n ≠ 0 := by have := Finset.mem_range.mp hn; omega
        have hm := (tendsto_const_nhds (x := c n)).mul
          ((Metric.cobounded_eq_cocompact (α := ℂ) ▸ tendsto_inv₀_cobounded).pow (d - n))
        rwa [zero_pow hpos, mul_zero] at hm
      simpa only [Finset.sum_const_zero] using tendsto_finsetSum (Finset.range d) hterm
    have hlim_cd : Tendsto (fun z : ℂ ↦ P z / z ^ d) (cocompact ℂ) (𝓝 (c d)) := by
      have hadd := (tendsto_const_nhds (x := c d)).add hsum0
      rw [add_zero] at hadd
      refine hadd.congr' ?_
      filter_upwards [(isCompact_singleton : IsCompact ({(0 : ℂ)} : Set ℂ)).compl_mem_cocompact]
        with z hz
      have hz0 : z ≠ 0 := Set.mem_compl_singleton_iff.mp hz
      rw [hP_sum z, Finset.sum_range_succ, add_comm, add_div,
        mul_div_cancel_right₀ _ (pow_ne_zero d hz0), Finset.sum_div]
      congr 1
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hle : n ≤ d := (Finset.mem_range.mp hn).le
      have hpow : z ^ d = z ^ n * z ^ (d - n) := by rw [← pow_add, Nat.add_sub_cancel' hle]
      rw [hpow, inv_pow]; field_simp [pow_ne_zero n hz0, pow_ne_zero (d - n) hz0]
    exact tendsto_nhds_unique hlim_cd hlim
  let q : Polynomial ℂ :=
    Polynomial.X ^ d + ∑ n ∈ Finset.range d, Polynomial.C (c n) * Polynomial.X ^ n
  have hq_eval : ∀ z : ℂ, q.eval z = P z := fun z ↦ by
    rw [hP_sum z, Finset.sum_range_succ, hcd_eq, one_mul, add_comm]
    simp [q, Polynomial.eval_finsetSum]
  by_cases hd0 : d = 0
  · subst hd0; simp [← hq_eval w, q]
  · have hd_pos : 0 < d := Nat.pos_of_ne_zero hd0
    have htail_lt : (∑ n ∈ Finset.range d,
        Polynomial.C (c n) * Polynomial.X ^ n).natDegree < d := by
      refine (Polynomial.natDegree_sum_le (Finset.range d) _).trans_lt ?_
      rw [Finset.fold_max_lt]
      exact ⟨hd_pos, fun n hn ↦
        (Polynomial.natDegree_C_mul_X_pow_le (c n) n).trans_lt (Finset.mem_range.mp hn)⟩
    have htail_deg : (∑ n ∈ Finset.range d,
        Polynomial.C (c n) * Polynomial.X ^ n).degree < (d : WithBot ℕ) :=
      Polynomial.degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr htail_lt)
    have hq_monic : q.Monic := Polynomial.monic_X_pow_add htail_deg
    have hq_deg : q.natDegree = d := by
      have hlhs : (Polynomial.X ^ d : Polynomial ℂ).natDegree = d := Polynomial.natDegree_X_pow d
      rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (hlhs.symm ▸ htail_lt), hlhs]
    have hq_eq := eq_X_pow_of_monic_of_eval_ne_zero d q hq_monic hq_deg
      fun z hz ↦ (hq_eval z).symm ▸ hzero z hz
    rw [← hq_eval w, hq_eq, Polynomial.eval_pow, Polynomial.eval_X]

/-- Sharpness of the punctured nonvanishing hypothesis in
`eq_pow_of_differentiable_of_ne_zero_of_tendsto_div_pow`: for every `d ≥ 1`, `P(w) = w ^ d - 1` is
entire and satisfies `lim_{w → ∞} P w / w ^ d = 1`, yet `P 0 = -1 ≠ 0 ^ d`. -/
theorem exists_differentiable_tendsto_div_pow_ne_pow {d : ℕ} (hd : 1 ≤ d) :
    ∃ P : ℂ → ℂ, Differentiable ℂ P ∧
      Tendsto (fun w : ℂ ↦ P w / w ^ d) (cocompact ℂ) (𝓝 1) ∧ P 0 ≠ (0 : ℂ) ^ d := by
  refine ⟨fun w : ℂ ↦ w ^ d - 1, (differentiable_id.pow d).sub_const 1, ?_, ?_⟩
  · have hlim : Tendsto (fun w : ℂ ↦ 1 - (w⁻¹) ^ d) (cocompact ℂ) (𝓝 1) := by
      have hp := (Metric.cobounded_eq_cocompact (α := ℂ) ▸ tendsto_inv₀_cobounded).pow d
      rw [zero_pow (by omega)] at hp
      simpa using (tendsto_const_nhds (x := (1 : ℂ))).sub hp
    refine hlim.congr' ?_
    filter_upwards [(isCompact_singleton : IsCompact ({(0 : ℂ)} : Set ℂ)).compl_mem_cocompact]
      with w hw
    have hw0 : w ≠ 0 := Set.mem_compl_singleton_iff.mp hw
    rw [sub_div, div_self (pow_ne_zero d hw0), inv_pow, one_div]
  · simp [zero_pow (by omega : d ≠ 0)]

/-- Sharpness of the monic asymptotic hypothesis in
`eq_pow_of_differentiable_of_ne_zero_of_tendsto_div_pow`: for every `d ≥ 1`, `Complex.exp` is
entire and nowhere zero on `ℂ \ {0}`, yet `Complex.exp 0 = 1 ≠ 0 ^ d`. -/
theorem exists_differentiable_ne_zero_ne_pow {d : ℕ} (hd : 1 ≤ d) :
    ∃ P : ℂ → ℂ, Differentiable ℂ P ∧ (∀ w : ℂ, w ≠ 0 → P w ≠ 0) ∧ P 0 ≠ (0 : ℂ) ^ d := by
  refine ⟨_root_.Complex.exp, _root_.Complex.differentiable_exp,
    fun w _ ↦ _root_.Complex.exp_ne_zero w, ?_⟩
  rw [_root_.Complex.exp_zero, zero_pow (by omega)]
  exact one_ne_zero

/-- A function `F : ℂ → ℂ` satisfying `lim_{z → ∞} F z / z ^ d = 1` along `cocompact ℂ` (`d ≥ 1`)
is proper: `Tendsto F (cocompact ℂ) (cocompact ℂ)`. -/
theorem tendsto_cocompact_of_tendsto_div_pow {d : ℕ} (hd : 1 ≤ d) {F : ℂ → ℂ}
    (hlim : Tendsto (fun z : ℂ ↦ F z / z ^ d) (cocompact ℂ) (𝓝 1)) :
    Tendsto F (cocompact ℂ) (cocompact ℂ) := by
  rw [tendsto_iff_forall_eventually_mem]
  intro s hs
  obtain ⟨K, hK, hKs⟩ := mem_cocompact.mp hs
  obtain ⟨M, hMK⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
  have hev_half : ∀ᶠ z : ℂ in cocompact ℂ, (1 / 2 : ℝ) ≤ ‖F z / z ^ d‖ := by
    filter_upwards [hlim.eventually (Metric.ball_mem_nhds (1 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2))]
      with z hz
    have hlt : ‖1 - F z / z ^ d‖ < 1 / 2 := by simpa [dist_eq_norm'] using hz
    have htri := norm_le_norm_sub_add (1 : ℂ) (F z / z ^ d)
    rw [norm_one] at htri; linarith
  let B : ℝ := 2 * max M 0 + 2
  have hB_gt_one : 1 < B := by dsimp [B]; linarith [le_max_right M 0]
  filter_upwards [hev_half, (isCompact_closedBall (0 : ℂ) B).compl_mem_cocompact]
    with z hz_half hzB
  refine hKs fun hFzK ↦ ?_
  have hz_gt : B < ‖z‖ := not_le.mp (mem_closedBall_zero_iff.not.mp hzB)
  have hz_gt1 : 1 < ‖z‖ := hB_gt_one.trans hz_gt
  have hz_pos : 0 < ‖z‖ := zero_lt_one.trans hz_gt1
  rw [norm_div, norm_pow, le_div_iff₀ (pow_pos hz_pos d)] at hz_half
  have hpow_ge : ‖z‖ ≤ ‖z‖ ^ d := by
    obtain ⟨m, rfl⟩ : ∃ m, d = 1 + m := ⟨d - 1, by omega⟩
    calc ‖z‖ = ‖z‖ * 1 := (mul_one _).symm
      _ ≤ ‖z‖ * ‖z‖ ^ m := mul_le_mul_of_nonneg_left (one_le_pow₀ hz_gt1.le) hz_pos.le
      _ = ‖z‖ ^ (1 + m) := by rw [pow_add, pow_one]
  have hFz_le : ‖F z‖ ≤ M := mem_closedBall_zero_iff.mp (hMK hFzK)
  dsimp [B] at hz_gt; linarith [le_max_left M 0]

end MonicPowerStraightening

end PaperLib.Complex
