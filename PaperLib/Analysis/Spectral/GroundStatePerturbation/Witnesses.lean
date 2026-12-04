/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Spectral.GroundStatePerturbation.HellmannFeynman
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Smooth Ground-State Branches and Two-Level Pauli Witnesses

Local `C¹` and `C²` parallel-transported ground-state branches with second-order
Rayleigh–Schrödinger formulas for boundedly perturbed self-adjoint operators `T₀.addBounded (W t)`,
together with `[Nontrivial]` two-level `EuclideanSpace ℂ (Fin 2)` Pauli witnesses (gapped
avoided-crossing positive witness and gap-closing non-differentiability sharpness witness).

## Main declarations

* `LinearPMap.exists_contDiffOn_groundState_addBounded`: local `C¹` parallel-transported
  ground-state curve and `C²` upgrade with second-order Rayleigh–Schrödinger formulas.
* `LinearPMap.pauli_gapped_witness`: two-level `ℂ²` positive witness `D₀₁ + t σ_x` with simple
  ground state `e₁`, spectral gap `1`, and smooth ground energy `(1 - √(1 + 4 t²)) / 2`.
* `LinearPMap.pauli_zero_gap_sharpness_witness`: two-level `ℂ²` zero-gap sharpness
  counterexample `t σ_z` with `e₀(t) = -|t|` and no continuous unit eigenvector branch at `0`.
-/

public section
noncomputable section

open Complex MeasureTheory Filter Set Topology TauCeti
open scoped InnerProductSpace LinearPMap

namespace LinearPMap

section CalculusHelpers

private lemma re_hasDerivAt {f : ℝ → ℂ} {f' : ℂ} {t₀ : ℝ} (hf : HasDerivAt f f' t₀) :
    HasDerivAt (fun s ↦ (f s).re) f'.re t₀ := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t₀ hf

private lemma im_hasDerivAt {f : ℝ → ℂ} {f' : ℂ} {t₀ : ℝ} (hf : HasDerivAt f f' t₀) :
    HasDerivAt (fun s ↦ (f s).im) f'.im t₀ := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t₀ hf

private lemma ofReal_hasDerivAt {f : ℝ → ℝ} {f' : ℝ} {t₀ : ℝ} (hf : HasDerivAt f f' t₀) :
    HasDerivAt (fun s ↦ (f s : ℂ)) (f' : ℂ) t₀ :=
  Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t₀ hf

private lemma clm_apply_hasDerivAt {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ E] [NormedSpace ℂ F]
    [IsScalarTower ℝ ℂ E] [IsScalarTower ℝ ℂ F]
    {c : ℝ → E →L[ℂ] F} {c' : E →L[ℂ] F} {u : ℝ → E} {u' : E} {t₀ : ℝ}
    (hc : HasDerivAt c c' t₀) (hu : HasDerivAt u u' t₀) :
    HasDerivAt (fun t ↦ c t (u t)) (c' (u t₀) + c t₀ u') t₀ :=
  ((ContinuousLinearMap.restrictScalarsIsometry ℂ E F ℝ
    ℝ).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t₀ hc).clm_apply hu

private lemma contDiffOn_one_of_hasDerivAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f f' : ℝ → E} {s : Set ℝ} (hs : IsOpen s)
    (hd : ∀ t ∈ s, HasDerivAt f (f' t) t) (hc : ContinuousOn f' s) : ContDiffOn ℝ 1 f s :=
  (contDiffOn_succ_iff_deriv_of_isOpen hs).mpr ⟨fun t ht ↦
    (hd t ht).differentiableAt.differentiableWithinAt, fun h ↦ by simp at h,
    contDiffOn_zero.mpr (hc.congr fun t ht ↦ (hd t ht).deriv)⟩

private lemma contDiffOn_two_of_hasDerivAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f f'' : ℝ → E} {s : Set ℝ} (hs : IsOpen s)
    (hf1 : ContDiffOn ℝ 1 f s) (hd : ∀ t ∈ s, HasDerivAt (deriv f) (f'' t) t)
    (hc : ContinuousOn f'' s) : ContDiffOn ℝ 2 f s :=
  (contDiffOn_succ_iff_deriv_of_isOpen hs).mpr ⟨hf1.differentiableOn one_ne_zero,
    fun h ↦ by simp at h, contDiffOn_one_of_hasDerivAt hs hd hc⟩

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private def rankOneOp (u v : H) : H →L[ℂ] H := (innerSL ℂ u).smulRight v

private lemma rankOneOp_apply (u v x : H) : rankOneOp u v x = ⟪u, x⟫_ℂ • v := rfl

private lemma norm_rankOneOp (u v : H) : ‖rankOneOp u v‖ ≤ ‖u‖ * ‖v‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg u) (norm_nonneg v)) fun x ↦ by
    rw [rankOneOp_apply, norm_smul]
    exact (mul_le_mul_of_nonneg_right (norm_inner_le_norm u x) (norm_nonneg v)).trans_eq (by ring)

private lemma rankOneOp_continuousOn {s : Set ℝ} {f g : ℝ → H}
    (hf : ContinuousOn f s) (hg : ContinuousOn g s) :
    ContinuousOn (fun t ↦ rankOneOp (f t) (g t)) s :=
  (isBoundedBilinearMap_smulRight (𝕜 := ℂ) (E := H) (F := H)).continuous.comp_continuousOn
    (((innerSL ℂ).continuous.comp_continuousOn hf).prodMk hg)

private lemma rankOneOp_hasDerivAt {f g : ℝ → H} {f' g' : H} {t₀ : ℝ}
    (hf : HasDerivAt f f' t₀) (hg : HasDerivAt g g' t₀) :
    HasDerivAt (fun t ↦ rankOneOp (f t) (g t)) (rankOneOp f' (g t₀) + rankOneOp (f t₀) g') t₀ := by
  rw [hasDerivAt_iff_tendsto_slope, tendsto_iff_norm_sub_tendsto_zero]
  have h1 := ((hasDerivAt_iff_tendsto_slope.mp hf).sub_const f').norm
  have h2 := ((hg.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := {t₀}ᶜ))).sub_const
    (g t₀)).norm
  have h3 := ((hasDerivAt_iff_tendsto_slope.mp hg).sub_const g').norm
  have hlim : Tendsto (fun t ↦ ‖slope f t₀ t - f'‖ * ‖g t‖ + ‖f'‖ * ‖g t - g t₀‖ +
      ‖f t₀‖ * ‖slope g t₀ t - g'‖) (𝓝[≠] t₀) (𝓝 0) := by
    have ha := h1.mul ((hg.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := {t₀}ᶜ))).norm)
    simpa using (ha.add ((tendsto_const_nhds (x := ‖f'‖)).mul h2)).add
      ((tendsto_const_nhds (x := ‖f t₀‖)).mul h3)
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hlim (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_)
  filter_upwards [self_mem_nhdsWithin] with t (_ : t ≠ t₀)
  rw [norm_norm]
  have hsplit : slope (fun s ↦ rankOneOp (f s) (g s)) t₀ t -
      (rankOneOp f' (g t₀) + rankOneOp (f t₀) g') =
      rankOneOp (slope f t₀ t - f') (g t) + rankOneOp f' (g t - g t₀) +
        rankOneOp (f t₀) (slope g t₀ t - g') := by
    ext x
    simp only [slope, vsub_eq_sub, _root_.sub_apply, _root_.add_apply, _root_.smul_apply,
      rankOneOp_apply, inner_sub_left, smul_sub, sub_smul, ← algebraMap_smul ℂ ((t - t₀)⁻¹),
      Complex.coe_algebraMap, inner_smul_left, Complex.conj_ofReal, smul_smul]
    rw [mul_comm (⟪f t₀, x⟫_ℂ) (((t - t₀)⁻¹ : ℝ) : ℂ)]; module
  rw [hsplit]
  exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans
    (add_le_add (add_le_add (norm_rankOneOp _ _) (norm_rankOneOp _ _)) (norm_rankOneOp _ _))

end CalculusHelpers

section SmoothBranches

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma clm_inner_symm {B : H →L[ℂ] H} (hB : IsSelfAdjoint B) (x y : H) :
    ⟪B x, y⟫_ℂ = ⟪x, B y⟫_ℂ := hB.isSymmetric x y

private lemma onePMap_sa : IsSelfAdjoint ((1 : H →L[ℂ] H).toLinearMap.toPMap ⊤) :=
  isSelfAdjoint_toPMap_top (IsSelfAdjoint.one (R := H →L[ℂ] H))

omit [CompleteSpace H] in
private lemma onePMap_nn : ((1 : H →L[ℂ] H).toLinearMap.toPMap ⊤).IsNonnegative := by
  rw [isNonnegative_iff]; intro u; exact inner_self_nonneg

omit [CompleteSpace H] in
private lemma onePMap_lb : ((1 : H →L[ℂ] H).toLinearMap.toPMap ⊤).HasLowerBound 1 := fun u ↦ by
  change 1 * ‖(u : H)‖ ^ 2 ≤ RCLike.re ⟪(u : H), (u : H)⟫_ℂ
  rw [one_mul, InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ)]

private lemma onePMap_mem_rpow_half (x : H) :
    x ∈ (((1 : H →L[ℂ] H).toLinearMap.toPMap ⊤).rpow onePMap_sa onePMap_nn (1 / 2)).domain := by
  have hx1 : x ∈ (((1 : H →L[ℂ] H).toLinearMap.toPMap ⊤).rpow
      onePMap_sa onePMap_nn 1).domain := by rw [rpow_one]; trivial
  exact rpow_domain_le_of_le onePMap_sa onePMap_nn (by norm_num) (by norm_num) hx1

private lemma onePMap_rpow_half_norm (x : H)
    (hx : x ∈ (((1 : H →L[ℂ] H).toLinearMap.toPMap ⊤).rpow
      onePMap_sa onePMap_nn (1 / 2)).domain) :
    ‖((1 : H →L[ℂ] H).toLinearMap.toPMap ⊤).rpow onePMap_sa onePMap_nn (1 / 2) ⟨x, hx⟩‖ =
      ‖x‖ := by
  have hx1 : x ∈ (((1 : H →L[ℂ] H).toLinearMap.toPMap ⊤).rpow
      onePMap_sa onePMap_nn 1).domain := by rw [rpow_one]; trivial
  have hsq := norm_sq_rpow_half_eq_re_inner onePMap_sa onePMap_nn zero_lt_one ⟨x, hx1⟩
  have hval := (LinearPMap.ext_iff.mp (rpow_one onePMap_sa onePMap_nn)).2 (hf := hx1)
    (hg := trivial)
  rw [hval, show ((1 : H →L[ℂ] H).toLinearMap.toPMap ⊤) ⟨x, trivial⟩ = x from rfl,
    show (⟨x, _⟩ : ((((1 : H →L[ℂ] H).toLinearMap.toPMap ⊤).rpow onePMap_sa
      onePMap_nn (1 / 2)).domain)) = ⟨x, hx⟩ from Subtype.ext rfl] at hsq
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
    simpa [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) x] using hsq)

private lemma isSelfAdjoint_deriv_of_eventually {W : ℝ → H →L[ℂ] H} {W' : H →L[ℂ] H} {t₀ : ℝ}
    (hW_sa : ∀ᶠ t in 𝓝 t₀, IsSelfAdjoint (W t)) (hW : HasDerivAt W W' t₀) : IsSelfAdjoint W' := by
  have hsl := hasDerivAt_iff_tendsto_slope.mp hW
  refine tendsto_nhds_unique (continuous_star.continuousAt.tendsto.comp hsl) (hsl.congr' ?_)
  filter_upwards [hW_sa.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t hWt _
  change slope W t₀ t = star (slope W t₀ t)
  rw [slope, vsub_eq_sub, star_smul, star_sub, star_trivial, hWt.star_eq,
    hW_sa.self_of_nhds.star_eq]

private lemma addBounded_coercivity_ball {T₀ : H →ₗ.[ℂ] H} {c₀ : ℝ} (hc₀ : T₀.HasLowerBound c₀)
    {W : ℝ → H →L[ℂ] H} {t₀ : ℝ} {W₀_bd : ℝ} (hW_bd : ‖W t₀‖ ≤ W₀_bd)
    {B : H →L[ℂ] H} (hB : ‖B - W t₀‖ ≤ 1) (u : (T₀.addBounded B).domain) :
    let Ah := ((1 : H →L[ℂ] H).toLinearMap.toPMap ⊤).rpow onePMap_sa onePMap_nn (1 / 2)
    1 * ‖Ah ⟨(u : H), onePMap_mem_rpow_half (u : H)⟩‖ ^ 2 ≤
      (⟪(u : H), (T₀.addBounded B) u⟫_ℂ).re + (max (1 - c₀ + (W₀_bd + 1)) 0) * ‖(u : H)‖ ^ 2 := by
  intro Ah
  rw [one_mul, onePMap_rpow_half_norm, addBounded_apply, inner_add_right, Complex.add_re]
  have hT := hc₀ ⟨(u : H), (addBounded_domain T₀ B) ▸ u.2⟩
  have hB_norm : ‖B‖ ≤ W₀_bd + 1 := by
    have h2 := norm_sub_le (B - W t₀) (-W t₀)
    simp only [sub_neg_eq_add, sub_add_cancel, norm_neg] at h2; linarith
  have hB_re : |(⟪(u : H), B (u : H)⟫_ℂ).re| ≤ (W₀_bd + 1) * ‖(u : H)‖ ^ 2 :=
    (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans
      ((mul_le_mul_of_nonneg_left (B.le_opNorm _ |>.trans
        (mul_le_mul_of_nonneg_right hB_norm (norm_nonneg _))) (norm_nonneg _)).trans_eq (by ring)))
  simp only [RCLike.re_to_complex] at hT
  nlinarith [sq_nonneg ‖(u : H)‖, hT, (abs_le.mp hB_re).1, le_max_left (1 - c₀ + (W₀_bd + 1)) 0]

private lemma addBounded_coupling_ball {T₀ : H →ₗ.[ℂ] H} (hT₀ : IsSelfAdjoint T₀)
    {W₁ W₂ : H →L[ℂ] H} (hW₁ : IsSelfAdjoint W₁)
    (u₁ : (T₀.addBounded W₁).domain) (u₂ : (T₀.addBounded W₂).domain) :
    let Ah := ((1 : H →L[ℂ] H).toLinearMap.toPMap ⊤).rpow onePMap_sa onePMap_nn (1 / 2)
    ‖⟪(u₁ : H), (T₀.addBounded W₂) u₂⟫_ℂ - ⟪(T₀.addBounded W₁) u₁, (u₂ : H)⟫_ℂ‖ ≤
      ‖W₂ - W₁‖ * ‖Ah ⟨(u₁ : H), onePMap_mem_rpow_half (u₁ : H)⟩‖ *
        ‖Ah ⟨(u₂ : H), onePMap_mem_rpow_half (u₂ : H)⟩‖ := by
  intro Ah
  have hu₂_1 : (u₂ : H) ∈ (T₀.addBounded W₁).domain :=
    (addBounded_domain T₀ W₁).symm ▸ ((addBounded_domain T₀ W₂) ▸ u₂.2)
  rw [onePMap_rpow_half_norm, onePMap_rpow_half_norm, addBounded_apply, addBounded_apply,
    inner_add_right, inner_add_left,
    hT₀.isFormalAdjoint ⟨(u₁ : H), (addBounded_domain T₀ W₁) ▸ u₁.2⟩
      ⟨(u₂ : H), (addBounded_domain T₀ W₂) ▸ u₂.2⟩,
    clm_inner_symm hW₁]
  have hsub : ⟪(u₁ : H), T₀ ⟨(u₂ : H), (addBounded_domain T₀ W₁) ▸ hu₂_1⟩⟫_ℂ +
      ⟪(u₁ : H), W₂ (u₂ : H)⟫_ℂ - (⟪(u₁ : H), T₀ ⟨(u₂ : H), (addBounded_domain T₀ W₁) ▸ hu₂_1⟩⟫_ℂ +
      ⟪(u₁ : H), W₁ (u₂ : H)⟫_ℂ) = ⟪(u₁ : H), (W₂ - W₁) (u₂ : H)⟫_ℂ := by
    simp only [_root_.sub_apply, inner_sub_right]; ring
  rw [hsub]
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
    ((W₂ - W₁).le_opNorm _) (norm_nonneg _)) |>.trans_eq (by ring)

private lemma exists_simpleGroundState_addBounded_near [Nontrivial H] {T₀ : H →ₗ.[ℂ] H}
    (hT₀ : IsSelfAdjoint T₀) {c₀ : ℝ} (hc₀ : T₀.HasLowerBound c₀) {W : ℝ → H →L[ℂ] H}
    {U : Set ℝ} (hU : IsOpen U) (hW_sa : ∀ t ∈ U, IsSelfAdjoint (W t))
    {t₀ : ℝ} (ht₀ : t₀ ∈ U) (hW_cont : ContinuousAt W t₀) {ψ₀ : T₀.domain}
    (hsimple₀ : (T₀.addBounded (W t₀)).IsSimpleGroundState
      ⟨(ψ₀ : H), (addBounded_domain T₀ (W t₀)).symm ▸ ψ₀.2⟩)
    {Δ₀ : ℝ} (hΔ₀ : 0 < Δ₀)
    (hgap₀ : (T₀.addBounded (W t₀)).HasSpectralGapAt
      (isSelfAdjoint_addBounded hT₀ (hW_sa t₀ ht₀)) (T₀.addBounded (W t₀)).groundEnergy Δ₀) :
    ∃ r > 0, Metric.ball t₀ r ⊆ U ∧ ∃ K₀ > 0, ∃ φ : ℝ → H, ∀ t ∈ Metric.ball t₀ r,
      ∃ (hv : φ t ∈ T₀.domain) (hWt : IsSelfAdjoint (W t)),
        (T₀.addBounded (W t)).IsSimpleGroundState ⟨φ t, (addBounded_domain T₀ (W t)).symm ▸ hv⟩ ∧
        (T₀.addBounded (W t)).HasSpectralGapAt (isSelfAdjoint_addBounded hT₀ hWt)
          (T₀.addBounded (W t)).groundEnergy (Δ₀ / 2) ∧
        3 / 4 ≤ (⟪(ψ₀ : H), φ t⟫_ℂ).re ∧ (⟪(ψ₀ : H), φ t⟫_ℂ).im = 0 ∧
        (∀ ψ' : (T₀.addBounded (W t)).domain, ‖(ψ' : H)‖ = 1 →
          (T₀.addBounded (W t)) ψ' = ((T₀.addBounded (W t)).groundEnergy : ℂ) • (ψ' : H) →
          0 ≤ (⟪(ψ₀ : H), (ψ' : H)⟫_ℂ).re → (⟪(ψ₀ : H), (ψ' : H)⟫_ℂ).im = 0 →
          (ψ' : H) = φ t) ∧
        ‖φ t - (ψ₀ : H)‖ ≤ K₀ * ‖W t - W t₀‖ := by
  obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.isOpen_iff.mp hU t₀ ht₀
  have hdom (t : ℝ) : (T₀.addBounded (W t)).domain ≤ (((1 : H →L[ℂ] H).toLinearMap.toPMap ⊤).rpow
      onePMap_sa onePMap_nn (1 / 2)).domain := fun x _ ↦ onePMap_mem_rpow_half x
  have hcoer₀ := addBounded_coercivity_ball hc₀ (le_refl ‖W t₀‖)
    (by rw [sub_self, norm_zero]; exact zero_le_one)
  have hW₀_sa := hW_sa t₀ ht₀
  obtain ⟨δs, hδs, _, _, K₀, hK₀, hcore⟩ := exists_simpleGroundState_of_coupling onePMap_sa
    onePMap_nn onePMap_lb (isSelfAdjoint_addBounded hT₀ hW₀_sa) (hdom t₀) one_pos hΔ₀ hcoer₀
    hsimple₀ hgap₀
  obtain ⟨r₂, hr₂_pos, hr₂_bd⟩ := Metric.continuousAt_iff.mp hW_cont (min δs 1) (lt_min hδs one_pos)
  set r := min r₁ r₂
  have hball_sub : Metric.ball t₀ r ⊆ U :=
    fun _ ht ↦ hr₁_sub (lt_of_lt_of_le (Metric.mem_ball.mp ht) (min_le_left _ _))
  have hex : ∀ t : ℝ, ∃ v : H, t ∈ Metric.ball t₀ r → ∃ (hv : v ∈ T₀.domain)
      (hWt : IsSelfAdjoint (W t)),
      (T₀.addBounded (W t)).IsSimpleGroundState ⟨v, (addBounded_domain T₀ (W t)).symm ▸ hv⟩ ∧
      (T₀.addBounded (W t)).HasSpectralGapAt (isSelfAdjoint_addBounded hT₀ hWt)
        (T₀.addBounded (W t)).groundEnergy (Δ₀ / 2) ∧
      3 / 4 ≤ (⟪(ψ₀ : H), v⟫_ℂ).re ∧ (⟪(ψ₀ : H), v⟫_ℂ).im = 0 ∧
      (∀ ψ' : (T₀.addBounded (W t)).domain, ‖(ψ' : H)‖ = 1 →
        (T₀.addBounded (W t)) ψ' = ((T₀.addBounded (W t)).groundEnergy : ℂ) • (ψ' : H) →
        0 ≤ (⟪(ψ₀ : H), (ψ' : H)⟫_ℂ).re → (⟪(ψ₀ : H), (ψ' : H)⟫_ℂ).im = 0 → (ψ' : H) = v) ∧
      ‖v - (ψ₀ : H)‖ ≤ K₀ * ‖W t - W t₀‖ := fun t ↦ by
    by_cases ht : t ∈ Metric.ball t₀ r
    · have hWt := hW_sa t (hball_sub ht)
      have hlt := hr₂_bd (lt_of_lt_of_le (Metric.mem_ball.mp ht) (min_le_right _ _))
      rw [dist_eq_norm] at hlt
      obtain ⟨ψt, hs, hre, him, huniq, hgap, _, _, hdist⟩ := hcore
        (isSelfAdjoint_addBounded hT₀ hWt) (hdom t)
        (addBounded_coercivity_ball hc₀ (le_refl ‖W t₀‖) (lt_min_iff.mp hlt).2.le) (norm_nonneg _)
        (lt_min_iff.mp hlt).1.le (addBounded_coupling_ball hT₀ hW₀_sa)
      exact ⟨(ψt : H), fun _ ↦ ⟨(addBounded_domain T₀ (W t)) ▸ ψt.2, hWt, hs, hgap, hre, him,
        fun ψ' hn he h1 h2 ↦ congrArg Subtype.val (huniq ψ' hn he h1 h2), hdist⟩⟩
    · exact ⟨0, fun h ↦ absurd h ht⟩
  exact ⟨r, lt_min hr₁_pos hr₂_pos, hball_sub, K₀, hK₀,
    fun t ↦ Classical.choose (hex t), fun t ht ↦ Classical.choose_spec (hex t) ht⟩

private lemma hasDerivAt_unit_phase_quot {z : ℝ → ℂ} {z' : ℂ} {t₁ : ℝ}
    (hz : HasDerivAt z z' t₁) (hz_im : (z t₁).im = 0) (hz_re : 0 < (z t₁).re) :
    HasDerivAt (fun t ↦ ((Real.sqrt ((z t).re ^ 2 + (z t).im ^ 2) : ℝ) : ℂ) / z t)
      (-(Complex.I * (z'.im : ℂ)) / ((z t₁).re : ℂ)) t₁ := by
  let nrm : ℝ → ℝ := fun t ↦ Real.sqrt ((z t).re ^ 2 + (z t).im ^ 2)
  have hn_eq : nrm t₁ = (z t₁).re := by
    dsimp [nrm]; rw [hz_im, sq, sq, mul_zero, add_zero, Real.sqrt_mul_self hz_re.le]
  have hnrm_deriv : HasDerivAt nrm z'.re t₁ := by
    have hre : HasDerivAt (fun t : ℝ ↦ (z t).re ^ 2) (2 * (z t₁).re * z'.re) t₁ :=
      ((re_hasDerivAt hz).pow 2).congr_deriv (by ring)
    have him : HasDerivAt (fun t : ℝ ↦ (z t).im ^ 2) 0 t₁ :=
      ((im_hasDerivAt hz).pow 2).congr_deriv (by simp [hz_im])
    refine ((hre.add him).sqrt (show (z t₁).re ^ 2 + (z t₁).im ^ 2 ≠ 0 by
      rw [hz_im]; positivity)).congr_deriv ?_
    change (2 * (z t₁).re * z'.re + 0) / (2 * nrm t₁) = z'.re
    rw [hn_eq]; field_simp [hz_re.ne']; ring
  have hz_ne : z t₁ ≠ 0 := fun h0 ↦ by rw [h0, Complex.zero_re] at hz_re; linarith
  refine ((ofReal_hasDerivAt hnrm_deriv).div hz hz_ne).congr_deriv ?_
  have hzt₁ : z t₁ = ((z t₁).re : ℂ) := Complex.ext rfl hz_im
  rw [hn_eq, hzt₁, show z' = (z'.re : ℂ) + Complex.I * (z'.im : ℂ) from by
    simpa [mul_comm] using (Complex.re_add_im z').symm]
  have ha : ((z t₁).re : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz_re.ne'
  field_simp [ha]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    zero_mul, sub_zero, Complex.add_im, Complex.ofReal_im, Complex.mul_im, one_mul, add_zero]
  ring_nf

private lemma hasDerivAt_gaugeFixed_groundState_point [Nontrivial H] {T₀ : H →ₗ.[ℂ] H}
    (hT₀ : IsSelfAdjoint T₀) {c₀ : ℝ} (hc₀ : T₀.HasLowerBound c₀) {W : ℝ → H →L[ℂ] H}
    {U₀ : Set ℝ} (hU₀ : IsOpen U₀) (hW_sa : ∀ t ∈ U₀, IsSelfAdjoint (W t))
    (hW_diff : ∀ t ∈ U₀, HasDerivAt W (deriv W t) t) {ψ₀ : H} {Δ₀ : ℝ} (hΔ₀ : 0 < Δ₀) {φ : ℝ → H}
    (hφ_prop : ∀ t (ht : t ∈ U₀), ∃ (ht_dom : φ t ∈ T₀.domain),
      (T₀.addBounded (W t)).IsSimpleGroundState ⟨φ t, (addBounded_domain T₀ (W t)).symm ▸ ht_dom⟩ ∧
      (T₀.addBounded (W t)).HasSpectralGapAt (isSelfAdjoint_addBounded hT₀ (hW_sa t ht))
        (T₀.addBounded (W t)).groundEnergy (Δ₀ / 2) ∧
      3 / 4 ≤ (⟪ψ₀, φ t⟫_ℂ).re ∧ (⟪ψ₀, φ t⟫_ℂ).im = 0 ∧
      (∀ ψ' : (T₀.addBounded (W t)).domain, ‖(ψ' : H)‖ = 1 →
        (T₀.addBounded (W t)) ψ' = ((T₀.addBounded (W t)).groundEnergy : ℂ) • (ψ' : H) →
        0 ≤ (⟪ψ₀, (ψ' : H)⟫_ℂ).re → (⟪ψ₀, (ψ' : H)⟫_ℂ).im = 0 → (ψ' : H) = φ t))
    {t₁ : ℝ} (ht₁ : t₁ ∈ U₀) :
    let hT₁ := isSelfAdjoint_addBounded hT₀ (hW_sa t₁ ht₁)
    let R₁ := (T₀.addBounded (W t₁)).reducedResolvent hT₁
      (T₀.addBounded (W t₁)).groundEnergy (Δ₀ / 2)
    HasDerivAt φ
      ((-(Complex.I * ((⟪ψ₀, -R₁ (deriv W t₁ (φ t₁))⟫_ℂ).im : ℂ)) /
        ((⟪ψ₀, φ t₁⟫_ℂ).re : ℂ)) • φ t₁ + (-R₁ (deriv W t₁ (φ t₁)))) t₁ := by
  intro hT₁ R₁
  obtain ⟨hφ₁_dom, hsimple₁, hgap₁, hre₁, him₁, _⟩ := hφ_prop t₁ ht₁
  set v₁ : H := -R₁ (deriv W t₁ (φ t₁))
  have hW_cont₁ : ContinuousAt W t₁ := (hW_diff t₁ ht₁).continuousAt
  obtain ⟨s, hs_pos, hs_sub, K₀₁, hK₀₁, φ₁, hφ₁_prop⟩ := exists_simpleGroundState_addBounded_near
    hT₀ hc₀ hU₀ hW_sa ht₁ hW_cont₁ (ψ₀ := ⟨φ t₁, hφ₁_dom⟩) hsimple₁ (half_pos hΔ₀) hgap₁
  have hφ₁_t₁ : φ₁ t₁ = φ t₁ := sub_eq_zero.mp (norm_le_zero_iff.mp
    ((hφ₁_prop t₁ (Metric.mem_ball_self hs_pos)).2.2.2.2.2.2.2.trans_eq (by simp)))
  have hφ₁_eig : ∀ᶠ t in 𝓝 t₁, ∃ ht : φ₁ t ∈ (T₀.addBounded (W t)).domain, ‖φ₁ t‖ = 1 ∧
      (T₀.addBounded (W t)) ⟨φ₁ t, ht⟩ = ((T₀.addBounded (W t)).groundEnergy : ℂ) • φ₁ t := by
    filter_upwards [Metric.ball_mem_nhds t₁ hs_pos] with t ht
    obtain ⟨hv, _, hst, _⟩ := hφ₁_prop t ht
    exact ⟨(addBounded_domain T₀ (W t)).symm ▸ hv, hst.norm_eq, hst.apply_eq⟩
  have hφ₁_cont : ContinuousAt φ₁ t₁ := by
    rw [Metric.continuousAt_iff]; intro ε hε
    obtain ⟨δ', hδ', hbd⟩ := Metric.continuousAt_iff.mp hW_cont₁
      (ε / (K₀₁ + 1)) (div_pos hε (by linarith))
    refine ⟨min s δ', lt_min hs_pos hδ', fun {t} ht ↦ ?_⟩
    obtain ⟨_, _, _, _, _, _, _, hdist⟩ := hφ₁_prop t (lt_of_lt_of_le ht (min_le_left _ _))
    have hW_lt : ‖W t - W t₁‖ < ε / (K₀₁ + 1) := by
      simpa [dist_eq_norm] using hbd (lt_of_lt_of_le ht (min_le_right _ _))
    rw [dist_eq_norm, hφ₁_t₁]
    calc ‖φ₁ t - φ t₁‖ ≤ K₀₁ * ‖W t - W t₁‖ := hdist
      _ ≤ K₀₁ * (ε / (K₀₁ + 1)) := mul_le_mul_of_nonneg_left hW_lt.le hK₀₁.le
      _ < ε := by rw [mul_div_assoc', div_lt_iff₀ (by linarith)]; nlinarith
  have hφ₁_gauge : ∀ᶠ t in 𝓝 t₁, 0 ≤ (⟪φ t₁, φ₁ t⟫_ℂ).re ∧ (⟪φ t₁, φ₁ t⟫_ℂ).im = 0 := by
    filter_upwards [Metric.ball_mem_nhds t₁ hs_pos] with t ht
    obtain ⟨_, _, _, _, hre, him, _⟩ := hφ₁_prop t ht; exact ⟨by linarith, him⟩
  have hφ₁_bigO : (fun t ↦ φ₁ t - φ₁ t₁) =O[𝓝 t₁] (fun t ↦ t - t₁) := by
    obtain ⟨C, hC⟩ := (hW_diff t₁ ht₁).isBigO_sub.bound
    refine Asymptotics.IsBigO.of_bound (K₀₁ * C) ?_
    filter_upwards [Metric.ball_mem_nhds t₁ hs_pos, hC] with t ht hbd
    rw [hφ₁_t₁]; exact (hφ₁_prop t ht).2.2.2.2.2.2.2.trans
      ((mul_le_mul_of_nonneg_left hbd hK₀₁.le).trans_eq (by ring))
  have hφ₁_deriv : HasDerivAt φ₁ v₁ t₁ := by
    simpa [hφ₁_t₁, v₁, R₁] using hasDerivAt_groundState_addBounded_of_isBigO hT₀
      (hW_diff t₁ ht₁) (hW_sa t₁ ht₁) hφ₁_eig hφ₁_cont (half_pos hΔ₀) hgap₁
      (ψ₀ := ⟨φ t₁, (addBounded_domain T₀ (W t₁)).symm ▸ hφ₁_dom⟩) hφ₁_t₁.symm hsimple₁
      (by simpa [hφ₁_t₁] using hφ₁_gauge) hφ₁_bigO
  set z : ℝ → ℂ := fun t ↦ ⟪ψ₀, φ₁ t⟫_ℂ
  have hz_deriv : HasDerivAt z ⟪ψ₀, v₁⟫_ℂ t₁ := by
    simpa using ((hasDerivAt_const t₁ ψ₀).inner ℂ hφ₁_deriv)
  have hz_re_pos : ∀ᶠ t in 𝓝 t₁, 0 < (z t).re := (re_hasDerivAt hz_deriv).continuousAt.eventually
    (Ioi_mem_nhds (by simp only [z, hφ₁_t₁]; linarith))
  have hphase_deriv := hasDerivAt_unit_phase_quot hz_deriv (by simp [z, hφ₁_t₁, him₁])
    (by simp [z, hφ₁_t₁]; linarith)
  have hφ_eq_ev : ∀ᶠ t in 𝓝 t₁,
      (((Real.sqrt ((z t).re ^ 2 + (z t).im ^ 2) : ℝ) : ℂ) / z t) • φ₁ t = φ t := by
    filter_upwards [Metric.ball_mem_nhds t₁ hs_pos, hz_re_pos] with t ht hzpos
    obtain ⟨hv₁, _, hst₁, _⟩ := hφ₁_prop t ht
    obtain ⟨_, _, _, _, _, huniq⟩ := hφ_prop t (hs_sub ht)
    set n := Real.sqrt ((z t).re ^ 2 + (z t).im ^ 2); set c : ℂ := (n : ℂ) / z t
    have hz_ne : z t ≠ 0 := fun h0 ↦ by rw [h0, Complex.zero_re] at hzpos; linarith
    have hnz : ‖z t‖ = n := by dsimp [n]; rw [Complex.norm_def, Complex.normSq_apply]; simp [sq]
    have hc_norm : ‖c‖ = 1 := by
      dsimp [c]; rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg
        (Real.sqrt_nonneg _), hnz, div_self]
      exact fun h0 ↦ hz_ne (by rw [← norm_eq_zero, hnz]; exact h0)
    have hin_c : ⟪ψ₀, c • φ₁ t⟫_ℂ = (n : ℂ) := by
      dsimp [c]; rw [inner_smul_right]; exact div_mul_cancel₀ _ hz_ne
    refine huniq ⟨c • φ₁ t, (addBounded_domain T₀ (W t)).symm ▸ (T₀.domain.smul_mem c hv₁)⟩
      (by change ‖c • φ₁ t‖ = 1; rw [norm_smul, hc_norm, hst₁.norm_eq, mul_one]) ?_
      (by rw [hin_c, Complex.ofReal_re]; exact Real.sqrt_nonneg _)
      (by rw [hin_c, Complex.ofReal_im])
    have happ := congrArg (c • ·) hst₁.apply_eq
    change c • (T₀.addBounded (W t)) ⟨φ₁ t, (addBounded_domain T₀ (W t)).symm ▸ hv₁⟩ = _ at happ
    rw [← map_smul] at happ
    change (T₀.addBounded (W t)) (c • ⟨φ₁ t, (addBounded_domain T₀ (W t)).symm ▸ hv₁⟩) = _
    rw [happ, smul_smul, mul_comm, ← smul_smul]
  have hsm := hphase_deriv.smul hφ₁_deriv
  have hz_t₁ : z t₁ = ((⟪ψ₀, φ t₁⟫_ℂ).re : ℂ) := by
    simp only [z, hφ₁_t₁]; exact Complex.ext rfl him₁
  have h0 : ((Real.sqrt ((z t₁).re ^ 2 + (z t₁).im ^ 2) : ℝ) : ℂ) / z t₁ = 1 := by
    rw [hz_t₁, Complex.ofReal_re, Complex.ofReal_im, zero_pow two_ne_zero, add_zero,
      Real.sqrt_sq (by linarith), div_self (Complex.ofReal_ne_zero.mpr (by linarith))]
  rw [h0, one_smul, hφ₁_t₁] at hsm
  exact (hsm.congr_of_eventuallyEq (Filter.EventuallyEq.symm hφ_eq_ev)).congr_deriv (by
    simp only [z, hφ₁_t₁]; abel)

private lemma contDiffOn_gaugeFixed_groundState_addBounded [Nontrivial H] {T₀ : H →ₗ.[ℂ] H}
    (hT₀ : IsSelfAdjoint T₀) {c₀ : ℝ} (hc₀ : T₀.HasLowerBound c₀) {W : ℝ → H →L[ℂ] H}
    {U : Set ℝ} (hU : IsOpen U) (hW_sa : ∀ t ∈ U, IsSelfAdjoint (W t))
    (hW_C1 : ContDiffOn ℝ 1 W U) {t₀ : ℝ} (ht₀ : t₀ ∈ U) {ψ₀ : T₀.domain}
    (hsimple₀ : (T₀.addBounded (W t₀)).IsSimpleGroundState
      ⟨(ψ₀ : H), (addBounded_domain T₀ (W t₀)).symm ▸ ψ₀.2⟩)
    {Δ₀ : ℝ} (hΔ₀ : 0 < Δ₀)
    (hgap₀ : (T₀.addBounded (W t₀)).HasSpectralGapAt
      (isSelfAdjoint_addBounded hT₀ (hW_sa t₀ ht₀)) (T₀.addBounded (W t₀)).groundEnergy Δ₀) :
    ∃ r > 0, Metric.ball t₀ r ⊆ U ∧ ∃ φ : ℝ → H, ContDiffOn ℝ 1 φ (Metric.ball t₀ r) ∧
      ∃ R : ℝ → H →L[ℂ] H, ContinuousOn R (Metric.ball t₀ r) ∧ φ t₀ = (ψ₀ : H) ∧
      (∀ t ∈ Metric.ball t₀ r, ∃ (ht : φ t ∈ T₀.domain) (hWt : IsSelfAdjoint (W t)),
        (T₀.addBounded (W t)).IsSimpleGroundState ⟨φ t, (addBounded_domain T₀ (W t)).symm ▸ ht⟩ ∧
        (T₀.addBounded (W t)).HasSpectralGapAt (isSelfAdjoint_addBounded hT₀ hWt)
          (T₀.addBounded (W t)).groundEnergy (Δ₀ / 2) ∧
        3 / 4 ≤ (⟪(ψ₀ : H), φ t⟫_ℂ).re ∧ (⟪(ψ₀ : H), φ t⟫_ℂ).im = 0 ∧
        (∀ ψ' : (T₀.addBounded (W t)).domain, ‖(ψ' : H)‖ = 1 →
          (T₀.addBounded (W t)) ψ' = ((T₀.addBounded (W t)).groundEnergy : ℂ) • (ψ' : H) →
          0 ≤ (⟪(ψ₀ : H), (ψ' : H)⟫_ℂ).re → (⟪(ψ₀ : H), (ψ' : H)⟫_ℂ).im = 0 →
          (ψ' : H) = φ t)) ∧
      (∀ t ∈ Metric.ball t₀ r, ∀ hWt : IsSelfAdjoint (W t),
        R t = (T₀.addBounded (W t)).reducedResolvent (isSelfAdjoint_addBounded hT₀ hWt)
          (T₀.addBounded (W t)).groundEnergy (Δ₀ / 2)) := by
  obtain ⟨r, hr_pos, hU₀_sub, _, _, φ, hφ_prop⟩ := exists_simpleGroundState_addBounded_near
    hT₀ hc₀ hU hW_sa ht₀ (hW_C1.continuousOn.continuousAt (hU.mem_nhds ht₀)) hsimple₀ hΔ₀ hgap₀
  set U₀ : Set ℝ := Metric.ball t₀ r; have hU₀_open : IsOpen U₀ := Metric.isOpen_ball
  have hφ_t₀ : φ t₀ = (ψ₀ : H) := by
    obtain ⟨_, _, _, _, _, _, huniq, _⟩ := hφ_prop t₀ (Metric.mem_ball_self hr_pos)
    refine (huniq ⟨(ψ₀ : H), (addBounded_domain T₀ (W t₀)).symm ▸ ψ₀.2⟩ hsimple₀.norm_eq
      hsimple₀.apply_eq (by rw [inner_self_eq_norm_sq_to_K, hsimple₀.norm_eq]; norm_num)
      (by rw [inner_self_eq_norm_sq_to_K, hsimple₀.norm_eq]; simp)).symm
  have hW_diff_on : ∀ t ∈ U₀, HasDerivAt W (deriv W t) t := fun t ht ↦
    ((hW_C1.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds (hU₀_sub ht))).hasDerivAt
  have hφ_deriv : ∀ t₁ (ht₁ : t₁ ∈ U₀), HasDerivAt φ
      ((-(Complex.I * ((⟪(ψ₀ : H), -((T₀.addBounded (W t₁)).reducedResolvent
        (isSelfAdjoint_addBounded hT₀ (hW_sa t₁ (hU₀_sub ht₁)))
        (T₀.addBounded (W t₁)).groundEnergy (Δ₀ / 2)) (deriv W t₁ (φ t₁))⟫_ℂ).im : ℂ)) /
        ((⟪(ψ₀ : H), φ t₁⟫_ℂ).re : ℂ)) • φ t₁ +
        -((T₀.addBounded (W t₁)).reducedResolvent
          (isSelfAdjoint_addBounded hT₀ (hW_sa t₁ (hU₀_sub ht₁)))
          (T₀.addBounded (W t₁)).groundEnergy (Δ₀ / 2)) (deriv W t₁ (φ t₁))) t₁ :=
    fun t₁ ht₁ ↦ hasDerivAt_gaugeFixed_groundState_point hT₀ hc₀ hU₀_open
      (fun t ht ↦ hW_sa t (hU₀_sub ht)) hW_diff_on hΔ₀
      (fun t ht ↦ let ⟨hd, _, hs, hg, hr, hi, hu, _⟩ := hφ_prop t ht; ⟨hd, hs, hg, hr, hi, hu⟩)
      ht₁
  have hφ_contOn : ContinuousOn φ U₀ := fun t ht ↦ (hφ_deriv t ht).continuousAt.continuousWithinAt
  obtain ⟨_, R, hR_contOn, hR_spec⟩ := continuousOn_groundEnergy_and_reducedResolvent hT₀ hU₀_open
    (fun t ht ↦ hW_sa t (hU₀_sub ht)) (hW_C1.continuousOn.mono hU₀_sub) hφ_contOn hΔ₀
    (fun t ht ↦ let ⟨hd, _, hs, hg, _⟩ := hφ_prop t ht; ⟨hd, hs, hg⟩)
  have hderiv_cont : ContinuousOn (fun t ↦
      (-(Complex.I * ((⟪(ψ₀ : H), -R t (deriv W t (φ t))⟫_ℂ).im : ℂ)) /
        ((⟪(ψ₀ : H), φ t⟫_ℂ).re : ℂ)) • φ t + -R t (deriv W t (φ t))) U₀ := by
    have hRW'φ := hR_contOn.clm_apply
      (((hW_C1.continuousOn_deriv_of_isOpen hU le_rfl).mono hU₀_sub).clm_apply hφ_contOn)
    have hdiv := ((continuousOn_const (c := Complex.I)).mul
      (Complex.continuous_ofReal.comp_continuousOn <|
        Complex.continuous_im.comp_continuousOn
          ((continuousOn_const (c := (ψ₀ : H))).inner hRW'φ.neg))).neg.div
      (Complex.continuous_ofReal.comp_continuousOn <|
        Complex.continuous_re.comp_continuousOn
          ((continuousOn_const (c := (ψ₀ : H))).inner hφ_contOn))
      fun t ht ↦ by
        obtain ⟨_, _, _, _, hre, _⟩ := hφ_prop t ht
        dsimp; exact Complex.ofReal_ne_zero.mpr (by linarith)
    exact (hdiv.smul hφ_contOn).add hRW'φ.neg
  exact ⟨r, hr_pos, hU₀_sub, φ, contDiffOn_one_of_hasDerivAt hU₀_open
    (fun t ht ↦ by simpa [← hR_spec t ht (hW_sa t (hU₀_sub ht))] using hφ_deriv t ht) hderiv_cont,
    R, hR_contOn, hφ_t₀, fun t ht ↦ let ⟨hd, hWt, hs, hg, hr, hi, hu, _⟩ := hφ_prop t ht
      ⟨hd, hWt, hs, hg, hr, hi, hu⟩, hR_spec⟩

private lemma hasDerivAt_second_groundEnergy_and_state {T₀ : H →ₗ.[ℂ] H}
    (hT₀ : IsSelfAdjoint T₀) {W : ℝ → H →L[ℂ] H} {U U₀ : Set ℝ} (hU : IsOpen U)
    (hU₀ : IsOpen U₀) (hU₀_sub : U₀ ⊆ U) (hW_sa : ∀ t ∈ U, IsSelfAdjoint (W t))
    (hW_C1 : ContDiffOn ℝ 1 W U) (hW_C2 : ContDiffOn ℝ 2 W U)
    {ψ : ℝ → H} (hψ_C1 : ContDiffOn ℝ 1 ψ U₀) {R : ℝ → H →L[ℂ] H} (hR_C1 : ContDiffOn ℝ 1 R U₀)
    {Δ₀ : ℝ}
    (hR_spec : ∀ t ∈ U₀, ∀ hWt : IsSelfAdjoint (W t),
      R t = (T₀.addBounded (W t)).reducedResolvent (isSelfAdjoint_addBounded hT₀ hWt)
        (T₀.addBounded (W t)).groundEnergy (Δ₀ / 2))
    (hR_deriv : ∀ t ∈ U₀, HasDerivAt R
      (-(deriv (fun s ↦ rankOneOp (ψ s) (ψ s)) t).comp (R t) -
        (R t).comp (deriv (fun s ↦ rankOneOp (ψ s) (ψ s)) t) -
        (R t).comp ((deriv W t -
          ((deriv (fun s ↦ (T₀.addBounded (W s)).groundEnergy) t : ℝ) : ℂ) •
            (1 : H →L[ℂ] H)).comp (R t))) t)
    (hψ_all : ∀ t ∈ U₀, ∃ (ht : ψ t ∈ T₀.domain) (hWt : IsSelfAdjoint (W t)),
      (T₀.addBounded (W t)).IsSimpleGroundState ⟨ψ t, (addBounded_domain T₀ (W t)).symm ▸ ht⟩ ∧
      (T₀.addBounded (W t)).HasSpectralGapAt (isSelfAdjoint_addBounded hT₀ hWt)
        (T₀.addBounded (W t)).groundEnergy (Δ₀ / 2) ∧
      ⟪ψ t, deriv ψ t⟫_ℂ = 0 ∧
      deriv ψ t = -((T₀.addBounded (W t)).reducedResolvent (isSelfAdjoint_addBounded hT₀ hWt)
        (T₀.addBounded (W t)).groundEnergy (Δ₀ / 2)) (deriv W t (ψ t)) ∧
      deriv (fun s ↦ (T₀.addBounded (W s)).groundEnergy) t = (⟪ψ t, deriv W t (ψ t)⟫_ℂ).re)
    {t : ℝ} (ht : t ∈ U₀) :
    let e := fun s ↦ (T₀.addBounded (W s)).groundEnergy
    HasDerivAt (deriv e) ((⟪ψ t, deriv (deriv W) t (ψ t)⟫_ℂ).re -
      2 * (⟪deriv W t (ψ t), R t (deriv W t (ψ t))⟫_ℂ).re) t ∧
    HasDerivAt (deriv ψ) (-((‖deriv ψ t‖ ^ 2 : ℝ) : ℂ) • ψ t -
      R t ((2 : ℂ) • (deriv W t (deriv ψ t) - ((deriv e t : ℝ) : ℂ) • deriv ψ t) +
        deriv (deriv W) t (ψ t))) t := by
  intro e
  have hW_diff : ∀ s ∈ U₀, HasDerivAt W (deriv W s) s := fun s hs ↦
    ((hW_C1.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds (hU₀_sub hs))).hasDerivAt
  have hW'_diff : HasDerivAt (deriv W) (deriv (deriv W) t) t :=
    (((hW_C2.deriv_of_isOpen hU (by norm_num)).differentiableOn one_ne_zero).differentiableAt
      (hU.mem_nhds (hU₀_sub ht))).hasDerivAt
  have hψ_diff : ∀ s ∈ U₀, HasDerivAt ψ (deriv ψ s) s := fun s hs ↦
    ((hψ_C1.differentiableOn one_ne_zero).differentiableAt (hU₀.mem_nhds hs)).hasDerivAt
  have hW'ψ_d := clm_apply_hasDerivAt hW'_diff (hψ_diff t ht)
  obtain ⟨hds, hWt, hss, _, horth, hode, hed⟩ := hψ_all t ht
  have hW'_sa := isSelfAdjoint_deriv_of_eventually
    (Filter.eventually_iff_exists_mem.mpr ⟨U, hU.mem_nhds (hU₀_sub ht), hW_sa⟩) (hW_diff t ht)
  have hR_sa : IsSelfAdjoint (R t) := (hR_spec t ht hWt) ▸ isSelfAdjoint_reducedResolvent _ _ _
  constructor
  · have heq_ev : (fun s ↦ (⟪ψ s, deriv W s (ψ s)⟫_ℂ).re) =ᶠ[𝓝 t] deriv e :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨U₀, hU₀.mem_nhds ht,
        fun s hs ↦ (hψ_all s hs).2.2.2.2.2.2.symm⟩
    refine ((re_hasDerivAt ((hψ_diff t ht).inner ℂ hW'ψ_d)).congr_of_eventuallyEq
      heq_ev.symm).congr_deriv ?_
    rw [hode, ← hR_spec t ht hWt]
    have ht1 : (⟪-R t (deriv W t (ψ t)), deriv W t (ψ t)⟫_ℂ).re =
        -(⟪deriv W t (ψ t), R t (deriv W t (ψ t))⟫_ℂ).re := by
      rw [inner_neg_left, Complex.neg_re, clm_inner_symm hR_sa]
    have ht2 : (⟪ψ t, deriv W t (-R t (deriv W t (ψ t)))⟫_ℂ).re =
        -(⟪deriv W t (ψ t), R t (deriv W t (ψ t))⟫_ℂ).re := by
      rw [ContinuousLinearMap.map_neg, inner_neg_right, Complex.neg_re, ← clm_inner_symm hW'_sa]
    rw [inner_add_right, Complex.add_re, Complex.add_re, ht1, ht2]; ring
  · have hRd : HasDerivAt R (deriv R t) t :=
      ((hR_C1.differentiableOn one_ne_zero).differentiableAt (hU₀.mem_nhds ht)).hasDerivAt
    have hR_ev : (fun s ↦ -(R s (deriv W s (ψ s)))) =ᶠ[𝓝 t] deriv ψ :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨U₀, hU₀.mem_nhds ht, fun s hs ↦ by
        obtain ⟨_, hWs, _, _, _, hode_s, _⟩ := hψ_all s hs; rw [hode_s, ← hR_spec s hs hWs]⟩
    refine ((clm_apply_hasDerivAt hRd hW'ψ_d).neg.congr_of_eventuallyEq hR_ev.symm).congr_deriv ?_
    have hRψ : R t (ψ t) = 0 := by
      rw [hR_spec t ht hWt]
      have hP := ((isSimpleGroundState_iff_proj_singleton (isSelfAdjoint_addBounded hT₀ hWt)
        ⟨ψ t, (addBounded_domain T₀ (W t)).symm ▸ hds⟩).mp hss).2 (ψ t)
      rw [inner_self_eq_norm_sq_to_K, hss.norm_eq] at hP; norm_num at hP
      conv_lhs => rw [← hP]; exact reducedResolvent_proj_singleton_apply _ _ _ _
    have he_in : ⟪ψ t, deriv W t (ψ t)⟫_ℂ = ((deriv e t : ℝ) : ℂ) := by
      have him0 : (⟪ψ t, deriv W t (ψ t)⟫_ℂ).im = 0 := Complex.conj_eq_iff_im.mp
        (((clm_inner_symm hW'_sa (ψ t) (ψ t)).symm.trans (inner_conj_symm _ _).symm).symm)
      rw [hed]; exact Complex.ext rfl (by simp [him0])
    have hRW'ψ : R t (deriv W t (ψ t)) = -deriv ψ t := by rw [hode, ← hR_spec t ht hWt, neg_neg]
    rw [(hR_deriv t ht).deriv, (rankOneOp_hasDerivAt (hψ_diff t ht) (hψ_diff t ht)).deriv]
    simp only [_root_.sub_apply, _root_.neg_apply, ContinuousLinearMap.comp_apply,
      _root_.add_apply, _root_.smul_apply, one_apply_eq_self, rankOneOp_apply, hRW'ψ,
      horth, neg_zero, zero_smul, add_zero, inner_self_eq_norm_sq_to_K,
      ContinuousLinearMap.map_add, ContinuousLinearMap.map_sub, ContinuousLinearMap.map_neg,
      ContinuousLinearMap.map_smul, hRψ, smul_zero, zero_add, he_in, Complex.ofReal_pow]
    dsimp only [e]; module

private lemma contDiffOn_two_groundState_upgrade {T₀ : H →ₗ.[ℂ] H}
    (hT₀ : IsSelfAdjoint T₀) {W : ℝ → H →L[ℂ] H} {U U₀ : Set ℝ} (hU : IsOpen U)
    (hU₀ : IsOpen U₀) (hU₀_sub : U₀ ⊆ U) (hW_sa : ∀ t ∈ U, IsSelfAdjoint (W t))
    (hW_C1 : ContDiffOn ℝ 1 W U) (hW_C2 : ContDiffOn ℝ 2 W U)
    {ψ : ℝ → H} (hψ_C1 : ContDiffOn ℝ 1 ψ U₀)
    (he_C1 : ContDiffOn ℝ 1 (fun t ↦ (T₀.addBounded (W t)).groundEnergy) U₀)
    {R : ℝ → H →L[ℂ] H} (hR_contOn : ContinuousOn R U₀) {Δ₀ : ℝ} (hΔ₀ : 0 < Δ₀)
    (hR_spec : ∀ t ∈ U₀, ∀ hWt : IsSelfAdjoint (W t),
      R t = (T₀.addBounded (W t)).reducedResolvent (isSelfAdjoint_addBounded hT₀ hWt)
        (T₀.addBounded (W t)).groundEnergy (Δ₀ / 2))
    (hψ_all : ∀ t ∈ U₀, ∃ (ht : ψ t ∈ T₀.domain) (hWt : IsSelfAdjoint (W t)),
      (T₀.addBounded (W t)).IsSimpleGroundState ⟨ψ t, (addBounded_domain T₀ (W t)).symm ▸ ht⟩ ∧
      (T₀.addBounded (W t)).HasSpectralGapAt (isSelfAdjoint_addBounded hT₀ hWt)
        (T₀.addBounded (W t)).groundEnergy (Δ₀ / 2) ∧
      ⟪ψ t, deriv ψ t⟫_ℂ = 0 ∧
      deriv ψ t = -((T₀.addBounded (W t)).reducedResolvent (isSelfAdjoint_addBounded hT₀ hWt)
        (T₀.addBounded (W t)).groundEnergy (Δ₀ / 2)) (deriv W t (ψ t)) ∧
      deriv (fun s ↦ (T₀.addBounded (W s)).groundEnergy) t = (⟪ψ t, deriv W t (ψ t)⟫_ℂ).re) :
    let e := fun t ↦ (T₀.addBounded (W t)).groundEnergy
    ContDiffOn ℝ 2 ψ U₀ ∧ ContDiffOn ℝ 2 e U₀ ∧ ∃ R' : ℝ → H →L[ℂ] H, ContDiffOn ℝ 1 R' U₀ ∧
      ∀ t ∈ U₀, (∃ hWt : IsSelfAdjoint (W t), R' t = (T₀.addBounded (W t)).reducedResolvent
        (isSelfAdjoint_addBounded hT₀ hWt) (e t) (Δ₀ / 2)) ∧
        deriv (deriv e) t = (⟪ψ t, deriv (deriv W) t (ψ t)⟫_ℂ).re -
          2 * (⟪deriv W t (ψ t), R' t (deriv W t (ψ t))⟫_ℂ).re ∧
        deriv (deriv ψ) t = -((‖deriv ψ t‖ ^ 2 : ℝ) : ℂ) • ψ t -
          R' t ((2 : ℂ) • (deriv W t (deriv ψ t) - ((deriv e t : ℝ) : ℂ) • deriv ψ t) +
            deriv (deriv W) t (ψ t)) := by
  intro e
  have hW_diff_on : ∀ t ∈ U₀, HasDerivAt W (deriv W t) t := fun t ht ↦
    ((hW_C1.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds (hU₀_sub ht))).hasDerivAt
  have hW'_cont := (hW_C1.continuousOn_deriv_of_isOpen hU le_rfl).mono hU₀_sub
  have hW''_cont := ((hW_C2.deriv_of_isOpen hU (by norm_num)).continuousOn_deriv_of_isOpen hU
    le_rfl).mono hU₀_sub
  have hψ_deriv_on : ∀ t ∈ U₀, HasDerivAt ψ (deriv ψ t) t := fun t ht ↦
    ((hψ_C1.differentiableOn one_ne_zero).differentiableAt (hU₀.mem_nhds ht)).hasDerivAt
  have hψ'_cont : ContinuousOn (deriv ψ) U₀ := hψ_C1.continuousOn_deriv_of_isOpen hU₀ le_rfl
  have he'_cont : ContinuousOn (deriv e) U₀ := he_C1.continuousOn_deriv_of_isOpen hU₀ le_rfl
  let P : ℝ → H →L[ℂ] H := fun t ↦ rankOneOp (ψ t) (ψ t)
  have hP_deriv : ∀ t ∈ U₀, HasDerivAt P
      (rankOneOp (deriv ψ t) (ψ t) + rankOneOp (ψ t) (deriv ψ t)) t :=
    fun t ht ↦ rankOneOp_hasDerivAt (hψ_deriv_on t ht) (hψ_deriv_on t ht)
  have hR_deriv : ∀ t ∈ U₀, HasDerivAt R
      (-(deriv P t).comp (R t) - (R t).comp (deriv P t) -
        (R t).comp ((deriv W t - ((deriv e t : ℝ) : ℂ) • (1 : H →L[ℂ] H)).comp (R t))) t :=
    fun t ht ↦ by
      have hReq : ∀ᶠ s in 𝓝 t, ∃ hWs : IsSelfAdjoint (W s),
          (T₀.addBounded (W s)).HasSpectralGapAt (isSelfAdjoint_addBounded hT₀ hWs) (e s)
            (Δ₀ / 2) ∧
          P s = ((T₀.addBounded (W s)).spectralPVM (isSelfAdjoint_addBounded hT₀ hWs)).proj
            {e s} (measurableSet_singleton _) ∧
          R s = (T₀.addBounded (W s)).reducedResolvent (isSelfAdjoint_addBounded hT₀ hWs)
            (e s) (Δ₀ / 2) := by
        filter_upwards [hU₀.mem_nhds ht] with s hs
        obtain ⟨hds, hWs, hss, hgs, _⟩ := hψ_all s hs
        refine ⟨hWs, hgs, ?_, hR_spec s hs hWs⟩
        ext x; exact (((isSimpleGroundState_iff_proj_singleton (isSelfAdjoint_addBounded hT₀ hWs)
          ⟨ψ s, (addBounded_domain T₀ (W s)).symm ▸ hds⟩).mp hss).2 x).symm
      have he_d : HasDerivAt e (deriv e t) t :=
        ((he_C1.differentiableOn one_ne_zero).differentiableAt (hU₀.mem_nhds ht)).hasDerivAt
      simpa [(hP_deriv t ht).deriv] using hasDerivAt_reducedResolvent_addBounded hT₀
        (hW_diff_on t ht) (hP_deriv t ht) he_d (half_pos hΔ₀) hReq
  have hR_C1 : ContDiffOn ℝ 1 R U₀ := by
    have hP'_cont := ((rankOneOp_continuousOn hψ'_cont hψ_C1.continuousOn).add
      (rankOneOp_continuousOn hψ_C1.continuousOn hψ'_cont)).congr fun t ht ↦ (hP_deriv t ht).deriv
    exact contDiffOn_one_of_hasDerivAt hU₀ hR_deriv
      (((hP'_cont.clm_comp hR_contOn).neg.sub (hR_contOn.clm_comp hP'_cont)).sub
        (hR_contOn.clm_comp ((hW'_cont.sub ((Complex.continuous_ofReal.comp_continuousOn
          he'_cont).smul continuousOn_const)).clm_comp hR_contOn)))
  have hpt (t : ℝ) (ht : t ∈ U₀) := hasDerivAt_second_groundEnergy_and_state hT₀ hU hU₀ hU₀_sub
    hW_sa hW_C1 hW_C2 hψ_C1 hR_C1 hR_spec hR_deriv hψ_all ht
  have he_C2 : ContDiffOn ℝ 2 e U₀ :=
    contDiffOn_two_of_hasDerivAt hU₀ he_C1 (fun t ht ↦ (hpt t ht).1)
      ((Complex.continuous_re.comp_continuousOn
          (hψ_C1.continuousOn.inner (hW''_cont.clm_apply hψ_C1.continuousOn))).sub
        (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn
          ((hW'_cont.clm_apply hψ_C1.continuousOn).inner
            (hR_contOn.clm_apply (hW'_cont.clm_apply hψ_C1.continuousOn))))))
  have hψ_C2 : ContDiffOn ℝ 2 ψ U₀ :=
    contDiffOn_two_of_hasDerivAt hU₀ hψ_C1 (fun t ht ↦ (hpt t ht).2)
      ((((Complex.continuous_ofReal.comp_continuousOn
        ((continuous_norm.comp_continuousOn hψ'_cont).pow 2)).neg).smul hψ_C1.continuousOn).sub
        (hR_contOn.clm_apply ((continuousOn_const.smul ((hW'_cont.clm_apply hψ'_cont).sub
          ((Complex.continuous_ofReal.comp_continuousOn he'_cont).smul hψ'_cont))).add
          (hW''_cont.clm_apply hψ_C1.continuousOn))))
  exact ⟨hψ_C2, he_C2, R, hR_C1, fun t ht ↦
    ⟨⟨(hψ_all t ht).2.1, hR_spec t ht (hψ_all t ht).2.1⟩, (hpt t ht).1.deriv, (hpt t ht).2.deriv⟩⟩

/-- **Local `C¹` and `C²` parallel-transported ground-state curve and second-order
Rayleigh–Schrödinger formulas** for `T₀.addBounded (W t)`. -/
theorem exists_contDiffOn_groundState_addBounded [Nontrivial H] {T₀ : H →ₗ.[ℂ] H}
    (hT₀ : IsSelfAdjoint T₀) {c₀ : ℝ} (hc₀ : T₀.HasLowerBound c₀) {W : ℝ → H →L[ℂ] H}
    {U : Set ℝ} (hU : IsOpen U) (hW_sa : ∀ t ∈ U, IsSelfAdjoint (W t))
    (hW_C1 : ContDiffOn ℝ 1 W U) {t₀ : ℝ} (ht₀ : t₀ ∈ U) {ψ₀ : T₀.domain}
    (hsimple₀ : (T₀.addBounded (W t₀)).IsSimpleGroundState
      ⟨(ψ₀ : H), (addBounded_domain T₀ (W t₀)).symm ▸ ψ₀.2⟩)
    {Δ₀ : ℝ} (hΔ₀ : 0 < Δ₀)
    (hgap₀ : (T₀.addBounded (W t₀)).HasSpectralGapAt
      (isSelfAdjoint_addBounded hT₀ (hW_sa t₀ ht₀)) (T₀.addBounded (W t₀)).groundEnergy Δ₀) :
    ∃ r > 0, Metric.ball t₀ r ⊆ U ∧ ∃ ψ : ℝ → H, ContDiffOn ℝ 1 ψ (Metric.ball t₀ r) ∧
      ψ t₀ = (ψ₀ : H) ∧
      ContDiffOn ℝ 1 (fun t ↦ (T₀.addBounded (W t)).groundEnergy) (Metric.ball t₀ r) ∧
      (∀ t ∈ Metric.ball t₀ r, ∃ (ht : ψ t ∈ T₀.domain) (hWt : IsSelfAdjoint (W t)),
        (T₀.addBounded (W t)).IsSimpleGroundState ⟨ψ t, (addBounded_domain T₀ (W t)).symm ▸ ht⟩ ∧
        (T₀.addBounded (W t)).HasSpectralGapAt (isSelfAdjoint_addBounded hT₀ hWt)
          (T₀.addBounded (W t)).groundEnergy (Δ₀ / 2) ∧
        ⟪ψ t, deriv ψ t⟫_ℂ = 0 ∧
        deriv ψ t = -((T₀.addBounded (W t)).reducedResolvent (isSelfAdjoint_addBounded hT₀ hWt)
          (T₀.addBounded (W t)).groundEnergy (Δ₀ / 2)) (deriv W t (ψ t)) ∧
        deriv (fun s ↦ (T₀.addBounded (W s)).groundEnergy) t =
          (⟪ψ t, deriv W t (ψ t)⟫_ℂ).re) ∧
      (ContDiffOn ℝ 2 W U →
        ContDiffOn ℝ 2 ψ (Metric.ball t₀ r) ∧
        ContDiffOn ℝ 2 (fun t ↦ (T₀.addBounded (W t)).groundEnergy) (Metric.ball t₀ r) ∧
        ∃ R : ℝ → H →L[ℂ] H, ContDiffOn ℝ 1 R (Metric.ball t₀ r) ∧
          ∀ t ∈ Metric.ball t₀ r,
            (∃ hWt : IsSelfAdjoint (W t), R t = (T₀.addBounded (W t)).reducedResolvent
              (isSelfAdjoint_addBounded hT₀ hWt) (T₀.addBounded (W t)).groundEnergy (Δ₀ / 2)) ∧
            deriv (deriv (fun s ↦ (T₀.addBounded (W s)).groundEnergy)) t =
              (⟪ψ t, deriv (deriv W) t (ψ t)⟫_ℂ).re -
                2 * (⟪deriv W t (ψ t), R t (deriv W t (ψ t))⟫_ℂ).re ∧
            deriv (deriv ψ) t = -((‖deriv ψ t‖ ^ 2 : ℝ) : ℂ) • ψ t -
              R t ((2 : ℂ) • (deriv W t (deriv ψ t) -
                ((deriv (fun s ↦ (T₀.addBounded (W s)).groundEnergy) t : ℝ) : ℂ) • deriv ψ t) +
                deriv (deriv W) t (ψ t))) := by
  obtain ⟨r, hr_pos, hU₀_sub, φ, hφ_C1, R, hR_contOn, hφ_t₀, hφ_prop, hR_spec⟩ :=
    contDiffOn_gaugeFixed_groundState_addBounded hT₀ hc₀ hU hW_sa hW_C1 ht₀ hsimple₀ hΔ₀ hgap₀
  set U₀ : Set ℝ := Metric.ball t₀ r; have hU₀_open : IsOpen U₀ := Metric.isOpen_ball
  have hφ'_cont : ContinuousOn (deriv φ) U₀ := hφ_C1.continuousOn_deriv_of_isOpen hU₀_open le_rfl
  let α : ℝ → ℝ := fun t ↦ (⟪φ t, deriv φ t⟫_ℂ).im
  have hα_cont : ContinuousOn α U₀ :=
    Complex.continuous_im.comp_continuousOn (hφ_C1.continuousOn.inner hφ'_cont)
  let θ : ℝ → ℝ := fun t ↦ ∫ s in t₀..t, α s
  have hθ_deriv : ∀ t ∈ U₀, HasDerivAt θ (α t) t := fun t ht ↦
    intervalIntegral.integral_hasDerivAt_right ((hα_cont.mono ((convex_ball t₀ r).ordConnected
      |>.uIcc_subset (Metric.mem_ball_self hr_pos) ht)).intervalIntegrable)
      (hα_cont.stronglyMeasurableAtFilter hU₀_open t ht)
      (hα_cont.continuousAt (hU₀_open.mem_nhds ht))
  let ph : ℝ → ℂ := fun t ↦ Complex.exp (-Complex.I * (θ t : ℂ))
  have hph_deriv : ∀ t ∈ U₀, HasDerivAt ph (ph t * (-Complex.I * (α t : ℂ))) t := fun t ht ↦
    ((ofReal_hasDerivAt (hθ_deriv t ht)).const_mul (-Complex.I)).cexp
  have hph_norm (t : ℝ) : ‖ph t‖ = 1 := by dsimp [ph]; rw [Complex.norm_exp]; simp
  let ψ : ℝ → H := fun t ↦ ph t • φ t
  have hψ_deriv : ∀ t ∈ U₀, HasDerivAt ψ
      ((ph t * (-Complex.I * (α t : ℂ))) • φ t + ph t • deriv φ t) t := fun t ht ↦
    ((hph_deriv t ht).smul (((hφ_C1.differentiableOn one_ne_zero).differentiableAt
      (hU₀_open.mem_nhds ht)).hasDerivAt)).congr_deriv (add_comm _ _)
  have hψ_C1 : ContDiffOn ℝ 1 ψ U₀ := by
    have hph_cont : ContinuousOn ph U₀ := Complex.continuous_exp.comp_continuousOn
      (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
        fun t ht ↦ (hθ_deriv t ht).continuousAt.continuousWithinAt))
    exact contDiffOn_one_of_hasDerivAt hU₀_open hψ_deriv ((hph_cont.mul (continuousOn_const.mul
      (Complex.continuous_ofReal.comp_continuousOn hα_cont))).smul hφ_C1.continuousOn |>.add
      (hph_cont.smul hφ'_cont))
  let e : ℝ → ℝ := fun t ↦ (T₀.addBounded (W t)).groundEnergy
  have hW_diff_on : ∀ t ∈ U₀, HasDerivAt W (deriv W t) t := fun t ht ↦
    ((hW_C1.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds (hU₀_sub ht))).hasDerivAt
  have hψ_eig (t : ℝ) (ht : t ∈ U₀) : ∀ᶠ s in 𝓝 t, ∃ hs : ψ s ∈ (T₀.addBounded (W s)).domain,
      ‖ψ s‖ = 1 ∧ (T₀.addBounded (W s)) ⟨ψ s, hs⟩ = (e s : ℂ) • ψ s := by
    filter_upwards [hU₀_open.mem_nhds ht] with s hsU
    obtain ⟨hφs_dom, _, hss, _⟩ := hφ_prop s hsU
    refine ⟨(addBounded_domain T₀ (W s)).symm ▸ (T₀.domain.smul_mem (ph s) hφs_dom),
      by simp [ψ, norm_smul, hph_norm s, hss.norm_eq], ?_⟩
    change (T₀.addBounded (W s)) (ph s • ⟨φ s, (addBounded_domain T₀ (W s)).symm ▸ hφs_dom⟩) =
      (e s : ℂ) • (ph s • φ s)
    rw [map_smul, hss.apply_eq, smul_smul, mul_comm, ← smul_smul]
  have hψ_all : ∀ t ∈ U₀, ∃ (ht : ψ t ∈ T₀.domain) (hWt : IsSelfAdjoint (W t)),
      (T₀.addBounded (W t)).IsSimpleGroundState ⟨ψ t, (addBounded_domain T₀ (W t)).symm ▸ ht⟩ ∧
      (T₀.addBounded (W t)).HasSpectralGapAt (isSelfAdjoint_addBounded hT₀ hWt) (e t) (Δ₀ / 2) ∧
      ⟪ψ t, deriv ψ t⟫_ℂ = 0 ∧
      deriv ψ t = -((T₀.addBounded (W t)).reducedResolvent (isSelfAdjoint_addBounded hT₀ hWt)
        (e t) (Δ₀ / 2)) (deriv W t (ψ t)) ∧
      deriv e t = (⟪ψ t, deriv W t (ψ t)⟫_ℂ).re := fun t ht ↦ by
    obtain ⟨hφt_dom, hWt, hsφ, hgφ, _⟩ := hφ_prop t ht
    have hψt_dom : ψ t ∈ T₀.domain := T₀.domain.smul_mem (ph t) hφt_dom
    obtain ⟨_, hnorm_t, happ_t⟩ := (hψ_eig t ht).self_of_nhds
    have hsimple_ψ : (T₀.addBounded (W t)).IsSimpleGroundState
        ⟨ψ t, (addBounded_domain T₀ (W t)).symm ▸ hψt_dom⟩ := by
      rw [isSimpleGroundState_def]; refine ⟨hnorm_t, happ_t, fun v hv ↦ ?_⟩
      obtain ⟨c, hc⟩ := hsφ.eq_smul_of_apply_eq hv; refine ⟨c * (ph t)⁻¹, ?_⟩
      change (v : H) = (c * (ph t)⁻¹) • (ph t • φ t)
      rw [hc, smul_smul, mul_assoc, inv_mul_cancel₀
        (fun h0 ↦ by have := hph_norm t; simp [h0] at this), mul_one]
    have him0 : (⟪ψ t, deriv ψ t⟫_ℂ).im = 0 := by
      rw [(hψ_deriv t ht).deriv]; dsimp only [ψ]
      have h1 : ⟪φ t, φ t⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hsφ.norm_eq]; norm_num
      have hph2 : ph t * starRingEnd ℂ (ph t) = 1 := by
        rw [Complex.mul_conj', hph_norm t, Complex.ofReal_one, one_pow]
      simp only [inner_add_right, inner_smul_left, inner_smul_right, h1, mul_one]
      rw [show ph t * (-Complex.I * ↑(α t)) * starRingEnd ℂ (ph t) =
        (ph t * starRingEnd ℂ (ph t)) * (-Complex.I * ↑(α t)) by ring, hph2, one_mul,
        ← mul_assoc (ph t) (starRingEnd ℂ (ph t)) ⟪φ t, deriv φ t⟫_ℂ, hph2, one_mul]; simp [α]
    obtain ⟨horth, hode⟩ := hasDerivAt_groundState_addBounded hT₀ (hW_diff_on t ht) hWt
      (hψ_eig t ht) (half_pos hΔ₀) hgφ rfl hsimple_ψ
      ((hψ_deriv t ht).congr_deriv (hψ_deriv t ht).deriv.symm) him0
    exact ⟨hψt_dom, hWt, hsimple_ψ, hgφ, horth, hode, (hasDerivAt_groundEnergy_addBounded hT₀
      (hW_diff_on t ht) hWt (hψ_eig t ht) (hψ_deriv t ht).continuousAt).deriv⟩
  have he_C1 : ContDiffOn ℝ 1 e U₀ := contDiffOn_one_of_hasDerivAt hU₀_open
    (fun t ht ↦ hasDerivAt_groundEnergy_addBounded hT₀ (hW_diff_on t ht) (hφ_prop t ht).2.1
      (hψ_eig t ht) (hψ_deriv t ht).continuousAt)
    (Complex.continuous_re.comp_continuousOn (hψ_C1.continuousOn.inner
      (((hW_C1.continuousOn_deriv_of_isOpen hU le_rfl).mono hU₀_sub).clm_apply
        hψ_C1.continuousOn)))
  exact ⟨r, hr_pos, hU₀_sub, ψ, hψ_C1, by simp [ψ, ph, θ, hφ_t₀], he_C1, hψ_all, fun hW_C2 ↦
    contDiffOn_two_groundState_upgrade hT₀ hU hU₀_open hU₀_sub hW_sa hW_C1 hW_C2 hψ_C1 he_C1
      hR_contOn hΔ₀ (fun t ht hWt ↦ hR_spec t ht hWt) hψ_all⟩

end SmoothBranches

section PauliWitnesses

private abbrev H2 := EuclideanSpace ℂ (Fin 2)

private def pauliOp (a b c d : ℂ) : H2 →L[ℂ] H2 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ WithLp.toLp 2 (fun i : Fin 2 ↦
        if i = 0 then a * u 0 + b * u 1 else c * u 0 + d * u 1)
      map_add' := fun u v ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun k u ↦ by ext i; fin_cases i <;> simp <;> ring }

private lemma pauliOp_apply_zero (a b c d : ℂ) (u : H2) :
    (pauliOp a b c d u) 0 = a * u 0 + b * u 1 := rfl

private lemma pauliOp_apply_one (a b c d : ℂ) (u : H2) :
    (pauliOp a b c d u) 1 = c * u 0 + d * u 1 := rfl

private lemma pauliOp_isSelfAdjoint {a d : ℝ} {b : ℂ} :
    IsSelfAdjoint (pauliOp (a : ℂ) b (star b) (d : ℂ)) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]; intro u v
  simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, starRingEnd_apply]
  change v 0 * star (a * u 0 + b * u 1) + v 1 * star (star b * u 0 + d * u 1) =
    (a * v 0 + b * v 1) * star (u 0) + (star b * v 0 + d * v 1) * star (u 1)
  simp only [star_add, star_mul, Complex.star_def, Complex.conj_conj, Complex.conj_ofReal]; ring

private lemma pauliOp_toPMap_isSelfAdjoint {a d : ℝ} {b : ℂ} :
    IsSelfAdjoint ((pauliOp (a : ℂ) b (star b) (d : ℂ)).toLinearMap.toPMap ⊤) :=
  isSelfAdjoint_toPMap_top pauliOp_isSelfAdjoint

private lemma H2_inner (u v : H2) : ⟪u, v⟫_ℂ = star (u 0) * v 0 + star (u 1) * v 1 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, starRingEnd_apply]; ring

private lemma H2_norm_sq (u : H2) : ‖u‖ ^ 2 = ‖u 0‖ ^ 2 + ‖u 1‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]

private lemma H2_coord_norm_sq (z : ℂ) : (star z * z).re = ‖z‖ ^ 2 := by
  rw [mul_comm, ← starRingEnd_apply, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]

private lemma mem_realSpectrum_of_eigenvector {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {T : H →ₗ.[ℂ] H} {r : ℝ} {u : T.domain}
    (hu0 : (u : H) ≠ 0) (hu : T u = (r : ℂ) • (u : H)) : r ∈ T.realSpectrum := by
  by_contra hr
  have hres : (r : ℂ) ∈ T.resolventSet :=
    not_not.mp ((T.mem_spectrum_iff _).not.mp (mt mem_realSpectrum_iff.mpr hr))
  have h := LinearPMap.resolvent_smul_sub_apply hres u
  simp only [hu, sub_self] at h; exact hu0 (h.symm.trans (T.resolvent (r : ℂ)).map_zero)

private lemma pauli_gapped_groundEnergy (t : ℝ) :
    ((pauliOp 0 0 0 1 + (t : ℂ) • pauliOp 0 1 1 0).toLinearMap.toPMap ⊤).groundEnergy =
      (1 - Real.sqrt (1 + 4 * t ^ 2)) / 2 := by
  set B := pauliOp 0 0 0 1 + (t : ℂ) • pauliOp 0 1 1 0
  set Hpt : H2 →ₗ.[ℂ] H2 := B.toLinearMap.toPMap ⊤
  have hsa : IsSelfAdjoint Hpt := by
    rw [show Hpt = (pauliOp (0 : ℝ) (t : ℂ) (star (t : ℂ)) (1 : ℝ)).toLinearMap.toPMap ⊤ by
      dsimp only [Hpt, B]; congr 2; ext u i; fin_cases i <;>
        simp [pauliOp_apply_zero, pauliOp_apply_one, Complex.conj_ofReal, add_comm]]
    exact pauliOp_toPMap_isSelfAdjoint
  set s : ℝ := Real.sqrt (1 + 4 * t ^ 2); set lp : ℝ := (1 + s) / 2; set lm : ℝ := (1 - s) / 2
  have hlp_pos : 0 < lp := by have : 0 < s := Real.sqrt_pos.mpr (by positivity); positivity
  have hprod : lp * lm = -t ^ 2 := by
    have hsq : s ^ 2 = 1 + 4 * t ^ 2 := Real.sq_sqrt (by positivity)
    dsimp [lp, lm]; nlinarith [hsq]
  have hquad (u : H2) : (⟪u, Hpt ⟨u, trivial⟩⟫_ℂ).re - lm * ‖u‖ ^ 2 =
      lp * ‖u 1 + ((t / lp : ℝ) : ℂ) * u 0‖ ^ 2 := by
    rw [show Hpt ⟨u, trivial⟩ = B u from rfl, H2_inner, H2_norm_sq]
    have hre01 : (star (u 0) * u 1).re = (star (u 1) * u 0).re := by
      rw [← Complex.conj_re (star (u 0) * u 1)]; exact congrArg Complex.re (by simp [mul_comm])
    have hsq : ‖u 1 + ((t / lp : ℝ) : ℂ) * u 0‖ ^ 2 =
        ‖u 1‖ ^ 2 + 2 * (t / lp) * (star (u 0) * u 1).re + (t / lp) ^ 2 * ‖u 0‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add, Complex.normSq_mul,
        Complex.normSq_ofReal, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq,
        show (u 1 * starRingEnd ℂ (((t / lp : ℝ) : ℂ) * u 0)).re =
          (t / lp) * (star (u 0) * u 1).re by
          rw [map_mul, Complex.conj_ofReal, mul_left_comm, Complex.re_ofReal_mul, starRingEnd_apply,
            mul_comm (u 1)]]; ring
    have hre_lhs : (star (u 0) * (B u) 0 + star (u 1) * (B u) 1).re =
        ‖u 1‖ ^ 2 + 2 * t * (star (u 0) * u 1).re := by
      simp only [B, _root_.add_apply, _root_.smul_apply, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul, pauliOp_apply_zero, pauliOp_apply_one, zero_mul, one_mul, zero_add, add_zero,
        mul_add, Complex.add_re]
      rw [mul_left_comm (star (u 0)), Complex.re_ofReal_mul,
        mul_left_comm (star (u 1)), Complex.re_ofReal_mul, H2_coord_norm_sq, hre01]; ring
    have hc2 : lp * (t / lp) ^ 2 = -lm := by
      rw [show lp * (t / lp) ^ 2 = t ^ 2 / lp by field_simp [hlp_pos.ne'], div_eq_iff hlp_pos.ne']
      linarith [hprod]
    rw [hre_lhs, hsq]
    calc ‖u 1‖ ^ 2 + 2 * t * (star (u 0) * u 1).re - lm * (‖u 0‖ ^ 2 + ‖u 1‖ ^ 2)
        = (1 - lm) * ‖u 1‖ ^ 2 + 2 * (lp * (t / lp)) * (star (u 0) * u 1).re +
            (lp * (t / lp) ^ 2) * ‖u 0‖ ^ 2 := by rw [mul_div_cancel₀ t hlp_pos.ne', hc2]; ring
      _ = lp * _ := by rw [show 1 - lm = lp by dsimp [lp, lm]; ring]; ring
  have hlb : Hpt.HasLowerBound lm := fun u ↦ by
    change lm * ‖(u : H2)‖ ^ 2 ≤ RCLike.re ⟪(u : H2), Hpt u⟫_ℂ
    rw [RCLike.re_to_complex]; linarith [hquad (u : H2),
      show 0 ≤ lp * ‖(u : H2) 1 + ((t / lp : ℝ) : ℂ) * (u : H2) 0‖ ^ 2 by positivity]
  let v : H2 := WithLp.toLp 2 ![((lp : ℝ) : ℂ), -((t : ℝ) : ℂ)]
  have hv0 : v ≠ 0 := fun h ↦ by have := congrArg (fun x : H2 ↦ x 0) h; simp [v] at this; linarith
  have hv_ray : (⟪v, Hpt ⟨v, trivial⟩⟫_ℂ).re = lm * ‖v‖ ^ 2 := by
    have hz : v 1 + ((t / lp : ℝ) : ℂ) * v 0 = 0 := by simp [v]; field_simp [hlp_pos.ne']; ring
    have h := hquad v; rw [hz, norm_zero, zero_pow two_ne_zero, mul_zero] at h; linarith
  refine le_antisymm ?_ (le_groundEnergy_of_hasLowerBound hsa hlb)
  have h1 := groundEnergy_mul_norm_sq_le hlb ⟨v, trivial⟩
  dsimp only at h1; rw [hv_ray] at h1; nlinarith [sq_pos_of_pos (norm_pos_iff.mpr hv0)]

/-- **Gapped positive Pauli witness on `ℂ²`:** `H₊(t) = D₀₁ + t σ_x` has simple ground state
`e₁` with `e₀(0) = 0`, `Δ(0) = 1`, `e₀(t) = (1 - √(1 + 4 t²)) / 2`, `e₀'(0) = 0`, and
`e₀''(0) = -2`. -/
theorem pauli_gapped_witness :
    let D₀₁ : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
      LinearMap.toContinuousLinearMap
        { toFun := fun u ↦ WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then 0 else u 1)
          map_add' := fun u v ↦ by ext i; fin_cases i <;> simp
          map_smul' := fun k u ↦ by ext i; fin_cases i <;> simp }
    let σx : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
      LinearMap.toContinuousLinearMap
        { toFun := fun u ↦ WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then u 1 else u 0)
          map_add' := fun u v ↦ by ext i; fin_cases i <;> simp
          map_smul' := fun k u ↦ by ext i; fin_cases i <;> simp }
    let Hp : ℝ → EuclideanSpace ℂ (Fin 2) →ₗ.[ℂ] EuclideanSpace ℂ (Fin 2) :=
      fun t ↦ (D₀₁ + (t : ℂ) • σx).toLinearMap.toPMap ⊤
    let e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 (1 : ℂ)
    (∀ t : ℝ, IsSelfAdjoint (Hp t)) ∧ (Hp 0).IsSimpleGroundState ⟨e₁, trivial⟩ ∧
    (Hp 0).groundEnergy = 0 ∧ (∃ h0 : IsSelfAdjoint (Hp 0), (Hp 0).HasSpectralGapAt h0 0 1) ∧
    (Hp 0).spectralGap = 1 ∧
    (∀ t : ℝ, (Hp t).groundEnergy = (1 - Real.sqrt (1 + 4 * t ^ 2)) / 2) ∧
    ContDiff ℝ ⊤ (fun t ↦ (Hp t).groundEnergy) ∧
    deriv (fun t ↦ (Hp t).groundEnergy) 0 = 0 ∧
    deriv (deriv (fun t ↦ (Hp t).groundEnergy)) 0 = -2 := by
  intro D₀₁ σx Hp e₁
  have hD₀₁ : D₀₁ = pauliOp 0 0 0 1 := by
    ext u i; fin_cases i <;> simp [D₀₁, pauliOp_apply_zero, pauliOp_apply_one]
  have hσx : σx = pauliOp 0 1 1 0 := by
    ext u i; fin_cases i <;> simp [σx, pauliOp_apply_zero, pauliOp_apply_one]
  have hsa : ∀ t : ℝ, IsSelfAdjoint (Hp t) := fun t ↦ by
    rw [show Hp t = (pauliOp (0 : ℝ) (t : ℂ) (star (t : ℂ)) (1 : ℝ)).toLinearMap.toPMap ⊤ by
      dsimp only [Hp]; rw [hD₀₁, hσx]; congr 2; ext u i; fin_cases i <;>
        simp [pauliOp_apply_zero, pauliOp_apply_one, Complex.conj_ofReal, add_comm]]
    exact pauliOp_toPMap_isSelfAdjoint
  have he_eq : ∀ t : ℝ, (Hp t).groundEnergy = (1 - Real.sqrt (1 + 4 * t ^ 2)) / 2 := fun t ↦ by
    simpa [Hp, hD₀₁, hσx] using pauli_gapped_groundEnergy t
  have he0 : (Hp 0).groundEnergy = 0 := by rw [he_eq 0]; norm_num
  have hHp0 (u : (Hp 0).domain) : (Hp 0) u = D₀₁ (u : H2) := by
    change (D₀₁ + ((0 : ℝ) : ℂ) • σx) (u : H2) = D₀₁ (u : H2); simp
  have hsimple0 : (Hp 0).IsSimpleGroundState ⟨e₁, trivial⟩ := by
    rw [isSimpleGroundState_def]; refine ⟨by simp [e₁], ?_, fun v hv ↦ ⟨(v : H2) 0, ?_⟩⟩
    · rw [he0, Complex.ofReal_zero, zero_smul, hHp0 ⟨e₁, trivial⟩, hD₀₁]
      ext i; fin_cases i <;> simp [e₁, pauliOp_apply_zero, pauliOp_apply_one, EuclideanSpace.single]
    · have hv1 := congrArg (fun x : H2 ↦ x 1) hv; rw [hHp0 v, hD₀₁] at hv1
      have h1 : (v : H2) 1 = 0 := by simpa [he0, pauliOp_apply_one] using hv1
      ext i; fin_cases i <;> simp [e₁, EuclideanSpace.single, h1]
  have hgap0 : (Hp 0).HasSpectralGapAt (hsa 0) 0 1 := by
    rw [hasSpectralGapAt_iff_rayleigh (hsa 0) zero_lt_one]; refine ⟨fun u ↦ ?_, fun u hu ↦ ?_⟩
    · rw [hHp0 u, hD₀₁, H2_inner, RCLike.re_to_complex]
      simp only [pauliOp_apply_zero, pauliOp_apply_one, zero_mul, add_zero, zero_add, mul_zero,
        one_mul, H2_coord_norm_sq]; positivity
    · have hP := ((isSimpleGroundState_iff_proj_singleton (hsa 0) ⟨e₁, trivial⟩).mp
        hsimple0).2 (u : H2)
      rw [he0, hu] at hP
      have hu0 : (u : H2) 0 = 0 := by
        simpa [e₁, H2_inner, EuclideanSpace.single] using congrArg (fun x : H2 ↦ x 0) hP.symm
      rw [hHp0 u, hD₀₁, H2_inner, H2_norm_sq, hu0]
      simp only [pauliOp_apply_zero, pauliOp_apply_one, zero_mul, add_zero, zero_add, mul_zero,
        one_mul, H2_coord_norm_sq, norm_zero, zero_pow two_ne_zero]; exact le_rfl
  have hspec1 : (1 : ℝ) ∈ (Hp 0).realSpectrum := by
    let e₂ : H2 := EuclideanSpace.single 1 (1 : ℂ)
    refine mem_realSpectrum_of_eigenvector (T := Hp 0) (u := ⟨e₂, trivial⟩) (by simp [e₂]) ?_
    rw [hHp0 ⟨e₂, trivial⟩, hD₀₁]
    ext i; fin_cases i <;> simp [e₂, pauliOp_apply_zero, pauliOp_apply_one, EuclideanSpace.single]
  have hgap_val : (Hp 0).spectralGap = 1 := by
    refine le_antisymm ?_ (le_spectralGap_of_hasSpectralGapAt (hsa 0)
      (by rw [he0]; exact hgap0) ⟨1, hspec1, by simp [he0]⟩)
    rw [spectralGap_def]
    exact le_trans (csInf_le ⟨0, fun _ ⟨_, _, h⟩ ↦ h ▸ abs_nonneg _⟩
      ⟨1, ⟨hspec1, by simp [he0]⟩, abs_sub_comm _ _⟩) (by rw [he0]; norm_num)
  have hsmooth : ContDiff ℝ ⊤ (fun t ↦ (Hp t).groundEnergy) := by
    rw [show (fun t ↦ (Hp t).groundEnergy) = fun t ↦ (1 - Real.sqrt (1 + 4 * t ^ 2)) / 2 from
      funext he_eq]
    exact (contDiff_const.sub ((contDiff_const.add
      (contDiff_const.mul (contDiff_id.pow 2))).sqrt fun t ↦ by positivity)).div_const 2
  have hd_fun : ∀ t : ℝ, HasDerivAt (fun s ↦ (Hp s).groundEnergy)
      (-(2 * t / Real.sqrt (1 + 4 * t ^ 2))) t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 + 4 * s ^ 2) (8 * t) t := by
      simpa [mul_assoc] using (((hasDerivAt_pow 2 t).const_mul 4).const_add 1).congr_deriv (by ring)
    refine (((hasDerivAt_const t (1 : ℝ)).fun_sub (h1.sqrt (by positivity))).div_const
      2 |>.congr_of_eventuallyEq (Eventually.of_forall he_eq)).congr_deriv ?_
    have hne : Real.sqrt (1 + 4 * t ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    field_simp [hne]; ring
  have hd2 : deriv (deriv (fun t ↦ (Hp t).groundEnergy)) 0 = -2 := by
    rw [show deriv (fun t ↦ (Hp t).groundEnergy) =
      fun t : ℝ ↦ -(2 * t / Real.sqrt (1 + 4 * t ^ 2)) from funext fun t ↦ (hd_fun t).deriv]
    exact (((by simpa using (hasDerivAt_id (0 : ℝ)).const_mul 2 :
        HasDerivAt (fun t : ℝ ↦ 2 * t) 2 0).fun_div
      (by simpa using (((hasDerivAt_pow 2 (0 : ℝ)).const_mul 4).const_add 1).sqrt (by norm_num) :
        HasDerivAt (fun t : ℝ ↦ Real.sqrt (1 + 4 * t ^ 2)) 0 0) (by norm_num)).neg.congr_deriv
      (by norm_num)).deriv
  exact ⟨hsa, hsimple0, he0, ⟨hsa 0, hgap0⟩, hgap_val, he_eq, hsmooth,
    by simpa using (hd_fun 0).deriv, hd2⟩

private lemma pauli_zero_gap_groundEnergy (t : ℝ) :
    (((t : ℂ) • pauliOp 1 0 0 (-1)).toLinearMap.toPMap ⊤).groundEnergy = -|t| := by
  set σz := pauliOp 1 0 0 (-1); set Hmt : H2 →ₗ.[ℂ] H2 := ((t : ℂ) • σz).toLinearMap.toPMap ⊤
  have hsa : IsSelfAdjoint Hmt := by
    rw [show Hmt = (pauliOp (t : ℝ) 0 (star (0 : ℂ)) ((-t : ℝ) : ℂ)).toLinearMap.toPMap ⊤ by
      dsimp only [Hmt]; congr 2; ext u i; fin_cases i <;>
        simp [σz, pauliOp_apply_zero, pauliOp_apply_one]]
    exact pauliOp_toPMap_isSelfAdjoint
  have hlb : Hmt.HasLowerBound (-|t|) := fun u ↦ by
    rw [show Hmt u = ((t : ℂ) • σz) (u : H2) from rfl, H2_inner]
    simp only [_root_.smul_apply, PiLp.smul_apply, smul_eq_mul, σz, pauliOp_apply_zero,
      pauliOp_apply_one, one_mul, zero_mul, add_zero, zero_add, neg_one_mul]
    change -|t| * ‖(u : H2)‖ ^ 2 ≤ RCLike.re _
    rw [RCLike.re_to_complex, Complex.add_re, mul_left_comm, Complex.re_ofReal_mul, mul_neg,
      mul_neg, Complex.neg_re, mul_left_comm, Complex.re_ofReal_mul, H2_coord_norm_sq,
      H2_coord_norm_sq, H2_norm_sq]
    nlinarith [sq_nonneg ‖(u : H2) 0‖, sq_nonneg ‖(u : H2) 1‖, neg_abs_le t, le_abs_self t]
  refine le_antisymm ?_ (le_groundEnergy_of_hasLowerBound hsa hlb)
  let e : H2 := EuclideanSpace.single (if 0 ≤ t then 1 else 0) (1 : ℂ)
  have he_ray : (⟪e, Hmt ⟨e, trivial⟩⟫_ℂ).re = -|t| := by
    rw [show Hmt ⟨e, trivial⟩ = ((t : ℂ) • σz) e from rfl, H2_inner]
    by_cases ht : 0 ≤ t
    · simp [e, ht, σz, pauliOp_apply_zero, pauliOp_apply_one, EuclideanSpace.single,
        abs_of_nonneg ht]
    · simp [e, ht, σz, pauliOp_apply_zero, pauliOp_apply_one, EuclideanSpace.single,
        abs_of_neg (lt_of_not_ge ht)]
  simpa [he_ray, show ‖e‖ = 1 by simp [e]] using groundEnergy_mul_norm_sq_le hlb ⟨e, trivial⟩

/-- **Zero-gap sharpness counterexample on `ℂ²`:** `H₋(t) = t σ_z` has degenerate ground energy
`0` and spectral gap `0` at `t = 0`, `e₀(t) = -|t|` is not differentiable at `t = 0`, and no
unit eigenvector family `ψ(t)` is continuous at `t = 0`. -/
theorem pauli_zero_gap_sharpness_witness :
    let σz : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
      LinearMap.toContinuousLinearMap
        { toFun := fun u ↦ WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then u 0 else -u 1)
          map_add' := fun u v ↦ by ext i; fin_cases i <;> [simp; (simp; abel)]
          map_smul' := fun k u ↦ by ext i; fin_cases i <;> simp }
    let Hm : ℝ → EuclideanSpace ℂ (Fin 2) →ₗ.[ℂ] EuclideanSpace ℂ (Fin 2) :=
      fun t ↦ ((t : ℂ) • σz).toLinearMap.toPMap ⊤
    (∀ t : ℝ, IsSelfAdjoint (Hm t)) ∧ (Hm 0).groundEnergy = 0 ∧ (Hm 0).spectralGap = 0 ∧
    (¬ ∃ ψ₀ : (Hm 0).domain, (Hm 0).IsSimpleGroundState ψ₀) ∧
    (∀ t : ℝ, (Hm t).groundEnergy = -|t|) ∧
    (¬ DifferentiableAt ℝ (fun t ↦ (Hm t).groundEnergy) 0) ∧
    (¬ ∃ ψ : ℝ → EuclideanSpace ℂ (Fin 2), ContinuousAt ψ 0 ∧
      ∀ᶠ t in 𝓝[≠] 0, ‖ψ t‖ = 1 ∧ (Hm t) ⟨ψ t, trivial⟩ = ((Hm t).groundEnergy : ℂ) • ψ t) := by
  intro σz Hm
  have hσz : σz = pauliOp 1 0 0 (-1) := by
    ext u i; fin_cases i <;> simp [σz, pauliOp_apply_zero, pauliOp_apply_one]
  have hsa : ∀ t : ℝ, IsSelfAdjoint (Hm t) := fun t ↦ by
    rw [show Hm t = (pauliOp (t : ℝ) 0 (star (0 : ℂ)) ((-t : ℝ) : ℂ)).toLinearMap.toPMap ⊤ by
      dsimp only [Hm]; rw [hσz]; congr 2; ext u i; fin_cases i <;>
        simp [pauliOp_apply_zero, pauliOp_apply_one]]
    exact pauliOp_toPMap_isSelfAdjoint
  have he_eq : ∀ t : ℝ, (Hm t).groundEnergy = -|t| := fun t ↦ by
    simpa [Hm, hσz] using pauli_zero_gap_groundEnergy t
  have he0 : (Hm 0).groundEnergy = 0 := by rw [he_eq 0]; simp
  have hHm0 (u : (Hm 0).domain) : (Hm 0) u = 0 := by
    change (((0 : ℝ) : ℂ) • σz) (u : H2) = 0; simp
  have hspec0 : (Hm 0).realSpectrum ⊆ {0} := fun r hr ↦ by
    by_contra hr0
    exact (mem_spectrum_iff _ _).mp (mem_realSpectrum_iff.mp hr)
      ((hsa 0).mem_resolventSet_of_norm_le (abs_pos.mpr hr0) fun u ↦ by simp [hHm0 u, norm_smul])
  have hgap0 : (Hm 0).spectralGap = 0 := by
    rw [spectralGap_def, he0, Set.sdiff_eq_empty.mpr hspec0, Set.image_empty, Real.sInf_empty]
  have hnot_simple : ¬ ∃ ψ₀ : (Hm 0).domain, (Hm 0).IsSimpleGroundState ψ₀ := by
    rintro ⟨ψ₀, hsimple⟩
    obtain ⟨c₁, hc₁⟩ := hsimple.eq_smul_of_apply_eq (v := ⟨EuclideanSpace.single 0 1, trivial⟩)
      (by rw [hHm0, he0, Complex.ofReal_zero, zero_smul])
    obtain ⟨c₂, hc₂⟩ := hsimple.eq_smul_of_apply_eq (v := ⟨EuclideanSpace.single 1 1, trivial⟩)
      (by rw [hHm0, he0, Complex.ofReal_zero, zero_smul])
    have h0 : (1 : ℂ) = c₁ * (ψ₀ : H2) 0 := by
      simpa [EuclideanSpace.single] using congrArg (fun x : H2 ↦ x 0) hc₁
    have h1 : (0 : ℂ) = c₁ * (ψ₀ : H2) 1 := by
      simpa [EuclideanSpace.single] using congrArg (fun x : H2 ↦ x 1) hc₁
    have h1' : (1 : ℂ) = c₂ * (ψ₀ : H2) 1 := by
      simpa [EuclideanSpace.single] using congrArg (fun x : H2 ↦ x 1) hc₂
    have hψ1 : (ψ₀ : H2) 1 = 0 := (mul_eq_zero.mp h1.symm).resolve_left fun h ↦ by simp [h] at h0
    simp [hψ1] at h1'
  have hnot_diff : ¬ DifferentiableAt ℝ (fun t ↦ (Hm t).groundEnergy) 0 := by
    rw [show (fun t ↦ (Hm t).groundEnergy) = fun t ↦ -|t| from funext he_eq]
    exact fun hd ↦ not_differentiableAt_abs_zero (by simpa using hd.neg)
  have hnot_cont : ¬ ∃ ψ : ℝ → H2, ContinuousAt ψ 0 ∧ ∀ᶠ t in 𝓝[≠] 0,
      ‖ψ t‖ = 1 ∧ (Hm t) ⟨ψ t, trivial⟩ = ((Hm t).groundEnergy : ℂ) • ψ t := by
    rintro ⟨ψ, hcont, hev⟩
    obtain ⟨r, hr_pos, hball⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hev)
    set s : ℝ := min (r / 2) 1; have hs_pos : 0 < s := lt_min (half_pos hr_pos) one_pos
    have hnat : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    have hsub : Tendsto (fun n : ℕ ↦ ‖ψ (s / (n + 1)) - ψ (-s / (n + 1))‖) atTop (𝓝 0) := by
      simpa using ((hcont.tendsto.comp (tendsto_const_nhds.div_atTop hnat)).sub
        (hcont.tendsto.comp (tendsto_const_nhds.div_atTop hnat))).norm
    have hconst : ∀ n : ℕ, ‖ψ (s / (n + 1)) - ψ (-s / (n + 1))‖ = Real.sqrt 2 := fun n ↦ by
      set tp : ℝ := s / (n + 1); set tm : ℝ := -s / (n + 1)
      have htp_pos : 0 < tp := by positivity
      have htm_neg : tm < 0 := div_neg_of_neg_of_pos (neg_lt_zero.mpr hs_pos) (by positivity)
      have hbd : s / (n + 1) < r := (div_le_self hs_pos.le (by norm_cast; omega)).trans_lt
        ((min_le_left _ _).trans_lt (half_lt_self hr_pos))
      obtain ⟨hnp, hep⟩ := hball (by rwa [Real.dist_eq, sub_zero, abs_of_pos htp_pos]) htp_pos.ne'
      obtain ⟨hnm, hem⟩ := hball (by rwa [Real.dist_eq, sub_zero, abs_of_neg htm_neg,
        show -tm = s / (n + 1) by dsimp [tm]; ring]) htm_neg.ne
      have hp0 : (ψ tp) 0 = 0 := by
        have h := congrArg (fun x : H2 ↦ x 0) hep
        rw [show (Hm tp) ⟨ψ tp, trivial⟩ 0 = (tp : ℂ) * (ψ tp) 0 from by
          change (((tp : ℂ) • σz) (ψ tp)) 0 = _; simp [hσz, pauliOp_apply_zero],
          he_eq tp, abs_of_pos htp_pos, PiLp.smul_apply, smul_eq_mul, Complex.ofReal_neg] at h
        exact (mul_eq_zero.mp (by
          linear_combination h : (2 * (tp : ℂ)) * (ψ tp) 0 = 0)).resolve_left
          (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr htp_pos.ne'))
      have hm1 : (ψ tm) 1 = 0 := by
        have h := congrArg (fun x : H2 ↦ x 1) hem
        rw [show (Hm tm) ⟨ψ tm, trivial⟩ 1 = -(tm : ℂ) * (ψ tm) 1 from by
          change (((tm : ℂ) • σz) (ψ tm)) 1 = _; simp [hσz, pauliOp_apply_one],
          he_eq tm, abs_of_neg htm_neg, neg_neg, PiLp.smul_apply, smul_eq_mul] at h
        exact (mul_eq_zero.mp
          (by linear_combination h : (-2 * (tm : ℂ)) * (ψ tm) 1 = 0)).resolve_left
          (mul_ne_zero (neg_ne_zero.mpr two_ne_zero) (Complex.ofReal_ne_zero.mpr htm_neg.ne))
      have hsq := norm_sub_sq (𝕜 := ℂ) (ψ tp) (ψ tm)
      rw [show ⟪ψ tp, ψ tm⟫_ℂ = 0 by rw [H2_inner, hp0, hm1]; simp, hnp, hnm] at hsq
      simp only [RCLike.re_to_complex, Complex.zero_re, mul_zero, sub_zero, one_pow] at hsq
      rw [← Real.sqrt_sq (norm_nonneg _), show ‖ψ tp - ψ tm‖ ^ 2 = 2 by linarith]
    exact (Real.sqrt_pos.mpr zero_lt_two).ne' (tendsto_nhds_unique hsub (by simp [hconst])).symm
  exact ⟨hsa, he0, hgap0, hnot_simple, he_eq, hnot_diff, hnot_cont⟩

end PauliWitnesses

end LinearPMap
end
