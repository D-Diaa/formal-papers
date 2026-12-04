/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Spectral.GroundStatePerturbation.Stability
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

/-!
# Hellmann–Feynman Formulas and Differentiability of Ground States and Reduced Resolvents

First-order Hellmann–Feynman energy derivative, Kato ground-state differential equation, exact
difference identity, continuity, and differentiability of the reduced resolvent for
`A^{1/2}`-differentiable and boundedly perturbed self-adjoint operator families.

## Main declarations

* `LinearPMap.hasDerivAt_groundEnergy_of_rpow_half_tendsto`,
  `LinearPMap.hasDerivAt_groundState_of_rpow_half_tendsto`,
  `LinearPMap.hasDerivAt_groundState_of_rpow_half_isBigO`: first-order Hellmann–Feynman energy
  derivative and Kato ground-state ODE for `A^{1/2}`-differentiable operator families.
* `LinearPMap.hasDerivAt_groundEnergy_addBounded`,
  `LinearPMap.hasDerivAt_groundState_addBounded`,
  `LinearPMap.hasDerivAt_groundState_addBounded_of_isBigO`: bounded-perturbation specializations.
* `LinearPMap.reducedResolvent_addBounded_sub`,
  `LinearPMap.continuousAt_reducedResolvent_addBounded`,
  `LinearPMap.continuousOn_groundEnergy_and_reducedResolvent`,
  `LinearPMap.hasDerivAt_reducedResolvent_addBounded`: exact difference identity, continuity, and
  differentiability of `R(t)` for `T₀.addBounded (W t)`.
-/

public section
noncomputable section

open Complex MeasureTheory Filter Set Topology TauCeti
open scoped InnerProductSpace LinearPMap

namespace LinearPMap

section HellmannFeynman

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma clm_inner_symm {B : H →L[ℂ] H} (hB : IsSelfAdjoint B) (x y : H) :
    ⟪B x, y⟫_ℂ = ⟪x, B y⟫_ℂ := hB.isSymmetric x y

omit [CompleteSpace H] in
private lemma re_hasDerivAt {f : ℝ → ℂ} {f' : ℂ} {t₀ : ℝ} (hf : HasDerivAt f f' t₀) :
    HasDerivAt (fun s ↦ (f s).re) f'.re t₀ := by
  rw [hasDerivAt_iff_tendsto_slope]
  refine (Complex.continuous_re.continuousAt.tendsto.comp
    (hasDerivAt_iff_tendsto_slope.mp hf)).congr fun t ↦ ?_
  change (((t - t₀)⁻¹ : ℝ) • (f t - f t₀)).re = (t - t₀)⁻¹ * ((f t).re - (f t₀).re)
  rw [Complex.real_smul, Complex.re_ofReal_mul, Complex.sub_re]

private lemma onePMap_sa : IsSelfAdjoint ((1 : H →L[ℂ] H).toLinearMap.toPMap ⊤) :=
  isSelfAdjoint_toPMap_top (IsSelfAdjoint.one (R := H →L[ℂ] H))

omit [CompleteSpace H] in
private lemma onePMap_nn : ((1 : H →L[ℂ] H).toLinearMap.toPMap ⊤).IsNonnegative := by
  rw [isNonnegative_iff]; intro u
  change 0 ≤ RCLike.re ⟪(u : H), (u : H)⟫_ℂ
  exact inner_self_nonneg

omit [CompleteSpace H] in
private lemma onePMap_lb : ((1 : H →L[ℂ] H).toLinearMap.toPMap ⊤).HasLowerBound 1 := fun u ↦ by
  change 1 * ‖(u : H)‖ ^ 2 ≤ RCLike.re ⟪(u : H), (u : H)⟫_ℂ
  rw [one_mul, InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ)]

private lemma onePMap_mem_rpow_half (x : H) :
    x ∈ (((1 : H →L[ℂ] H).toLinearMap.toPMap ⊤).rpow onePMap_sa onePMap_nn (1 / 2)).domain := by
  have hx1 :
      x ∈ (((1 : H →L[ℂ] H).toLinearMap.toPMap ⊤).rpow onePMap_sa onePMap_nn 1).domain := by
    rw [rpow_one]; trivial
  exact rpow_domain_le_of_le onePMap_sa onePMap_nn (by norm_num) (by norm_num) hx1

private lemma onePMap_rpow_half_norm (x : H)
    (hx : x ∈ (((1 : H →L[ℂ] H).toLinearMap.toPMap ⊤).rpow
      onePMap_sa onePMap_nn (1 / 2)).domain) :
    ‖((1 : H →L[ℂ] H).toLinearMap.toPMap ⊤).rpow onePMap_sa onePMap_nn (1 / 2) ⟨x, hx⟩‖ =
      ‖x‖ := by
  have hx1 :
      x ∈ (((1 : H →L[ℂ] H).toLinearMap.toPMap ⊤).rpow onePMap_sa onePMap_nn 1).domain := by
    rw [rpow_one]; trivial
  have hsq := norm_sq_rpow_half_eq_re_inner onePMap_sa onePMap_nn zero_lt_one ⟨x, hx1⟩
  have hval :=
    (LinearPMap.ext_iff.mp (rpow_one onePMap_sa onePMap_nn)).2 (hf := hx1) (hg := trivial)
  have hval1 :
      ((1 : H →L[ℂ] H).toLinearMap.toPMap ⊤) ⟨x, trivial⟩ = x := rfl
  rw [hval, hval1,
    show (⟨x, _⟩ : ((((1 : H →L[ℂ] H).toLinearMap.toPMap ⊤).rpow onePMap_sa
      onePMap_nn (1 / 2)).domain)) = ⟨x, hx⟩ from Subtype.ext rfl] at hsq
  dsimp only at hsq
  have hsq' : ‖((1 : H →L[ℂ] H).toLinearMap.toPMap ⊤).rpow onePMap_sa onePMap_nn (1 / 2)
      ⟨x, hx⟩‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [hsq]; exact (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) x).symm
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq'

private lemma tendsto_quot_rpow_half_of_diff {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    (hA_nn : A.IsNonnegative) (hA1 : A.HasLowerBound 1) {T : ℝ → H →ₗ.[ℂ] H}
    {D : Submodule ℂ H} (hD : D ≤ (A.rpow hA hA_nn (1 / 2)).domain) {t₀ : ℝ}
    (hT_dom : ∀ᶠ t in 𝓝 t₀, (T t).domain = D)
    {W' : (A.rpow hA hA_nn (1 / 2)).domain →ₗ[ℂ] H}
    (hW'_bd : ∃ M : ℝ, ∀ u : (A.rpow hA hA_nn (1 / 2)).domain,
      ‖W' u‖ ≤ M * ‖A.rpow hA hA_nn (1 / 2) u‖)
    {ε : ℝ → ℝ} (hε : Tendsto ε (𝓝 t₀) (𝓝 0))
    (hT_diff : ∀ᶠ t in 𝓝 t₀, ∀ (u : H) (ht : u ∈ (T t).domain) (ht₀ : u ∈ (T t₀).domain)
      (huA : u ∈ (A.rpow hA hA_nn (1 / 2)).domain),
      ‖(T t ⟨u, ht⟩ - T t₀ ⟨u, ht₀⟩) - ((t - t₀ : ℝ) : ℂ) • W' ⟨u, huA⟩‖ ≤
        ε t * |t - t₀| * ‖A.rpow hA hA_nn (1 / 2) ⟨u, huA⟩‖)
    {ψ : ℝ → H} (hψ_mem : ∀ᶠ t in 𝓝 t₀, ψ t ∈ (T t).domain)
    (hψ₀_A : ψ t₀ ∈ (A.rpow hA hA_nn (1 / 2)).domain)
    (hψ_A : ∀ δ > 0, ∀ᶠ t in 𝓝 t₀, ∀ ht : ψ t ∈ (A.rpow hA hA_nn (1 / 2)).domain,
      ‖A.rpow hA hA_nn (1 / 2) ⟨ψ t, ht⟩ - A.rpow hA hA_nn (1 / 2) ⟨ψ t₀, hψ₀_A⟩‖ < δ) :
    Tendsto ψ (𝓝 t₀) (𝓝 (ψ t₀)) ∧ ∀ δ > 0, ∀ᶠ t in 𝓝[≠] t₀,
      ∀ (ht : ψ t ∈ (T t).domain) (ht₀ : ψ t ∈ (T t₀).domain),
        ‖((t - t₀ : ℝ)⁻¹ : ℂ) • (T t ⟨ψ t, ht⟩ - T t₀ ⟨ψ t, ht₀⟩) - W' ⟨ψ t₀, hψ₀_A⟩‖ < δ := by
  let Ah := A.rpow hA hA_nn (1 / 2)
  have hψ_cont : Tendsto ψ (𝓝 t₀) (𝓝 (ψ t₀)) := by
    rw [Metric.tendsto_nhds]; intro δ hδ
    filter_upwards [hψ_mem, hT_dom, hψ_A δ hδ] with t ht htD hdist
    have hAt : ψ t ∈ Ah.domain := hD (htD ▸ ht)
    rw [dist_eq_norm]
    change ‖((⟨ψ t, hAt⟩ - ⟨ψ t₀, hψ₀_A⟩ : Ah.domain) : H)‖ < δ
    exact (norm_le_rpow_half_of_hasLowerBound_one hA hA_nn hA1 _).trans_lt
      (by simpa [map_sub] using hdist hAt)
  refine ⟨hψ_cont, fun δ hδ ↦ ?_⟩
  obtain ⟨M, hW'_bd⟩ := hW'_bd; set M' := max M 0
  have hW'_bd' (u : Ah.domain) : ‖W' u‖ ≤ M' * ‖Ah u‖ :=
    (hW'_bd u).trans (mul_le_mul_of_nonneg_right (le_max_left M 0) (norm_nonneg (Ah u)))
  have hD₀ : (T t₀).domain = D := hT_dom.self_of_nhds
  set η : ℝ := δ / (2 * (‖Ah ⟨ψ t₀, hψ₀_A⟩‖ + 1 + M' + 1))
  have hη : 0 < η := by positivity
  filter_upwards [hT_dom.filter_mono nhdsWithin_le_nhds,
    hT_diff.filter_mono nhdsWithin_le_nhds, hψ_mem.filter_mono nhdsWithin_le_nhds,
    (hψ_A (min η 1) (lt_min hη one_pos)).filter_mono nhdsWithin_le_nhds,
    (Metric.tendsto_nhds.mp hε η hη).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with t htD hdiff htψ hA_dist hε_dist (hne : t ≠ t₀)
  intro ht ht₀
  have htA : ψ t ∈ Ah.domain := hD (htD ▸ htψ)
  have hAd := hA_dist htA
  have hAnorm : ‖Ah ⟨ψ t, htA⟩‖ ≤ ‖Ah ⟨ψ t₀, hψ₀_A⟩‖ + 1 := by
    have h1 := norm_sub_le (Ah ⟨ψ t, htA⟩ - Ah ⟨ψ t₀, hψ₀_A⟩) (-Ah ⟨ψ t₀, hψ₀_A⟩)
    simp only [sub_neg_eq_add, sub_add_cancel, norm_neg] at h1
    linarith [(lt_min_iff.mp hAd).2]
  have hε_abs : |ε t| < η := by simpa [Real.dist_eq] using hε_dist
  have hsplit : ((t - t₀ : ℝ)⁻¹ : ℂ) • (T t ⟨ψ t, ht⟩ - T t₀ ⟨ψ t, ht₀⟩) - W' ⟨ψ t₀, hψ₀_A⟩ =
      ((t - t₀ : ℝ)⁻¹ : ℂ) •
        ((T t ⟨ψ t, ht⟩ - T t₀ ⟨ψ t, ht₀⟩) - ((t - t₀ : ℝ) : ℂ) • W' ⟨ψ t, htA⟩) +
      W' (⟨ψ t, htA⟩ - ⟨ψ t₀, hψ₀_A⟩) := by
    simp only [W'.map_sub, smul_sub, smul_smul, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
      inv_mul_cancel₀ (sub_ne_zero.mpr hne), Complex.ofReal_one, one_smul]; abel
  have hpos : 0 < |t - t₀| := abs_pos.mpr (sub_ne_zero.mpr hne)
  have hb1 : ‖((t - t₀ : ℝ)⁻¹ : ℂ) •
      ((T t ⟨ψ t, ht⟩ - T t₀ ⟨ψ t, ht₀⟩) - ((t - t₀ : ℝ) : ℂ) • W' ⟨ψ t, htA⟩)‖ ≤
      |ε t| * ‖Ah ⟨ψ t, htA⟩‖ := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_left (hdiff (ψ t) ht ht₀ htA) (inv_nonneg.mpr hpos.le)).trans ?_
    calc |t - t₀|⁻¹ * (ε t * |t - t₀| * ‖Ah ⟨ψ t, htA⟩‖)
        = ε t * ‖Ah ⟨ψ t, htA⟩‖ := by field_simp [hpos.ne']
      _ ≤ |ε t| * ‖Ah ⟨ψ t, htA⟩‖ := mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _)
  have hb2 : ‖W' (⟨ψ t, htA⟩ - ⟨ψ t₀, hψ₀_A⟩)‖ ≤ M' * ‖Ah ⟨ψ t, htA⟩ - Ah ⟨ψ t₀, hψ₀_A⟩‖ := by
    simpa [map_sub] using hW'_bd' (⟨ψ t, htA⟩ - ⟨ψ t₀, hψ₀_A⟩)
  have h1 : |ε t| * ‖Ah ⟨ψ t, htA⟩‖ ≤ η * (‖Ah ⟨ψ t₀, hψ₀_A⟩‖ + 1) :=
    mul_le_mul hε_abs.le hAnorm (norm_nonneg _) hη.le
  have h2 : M' * ‖Ah ⟨ψ t, htA⟩ - Ah ⟨ψ t₀, hψ₀_A⟩‖ ≤ M' * η :=
    mul_le_mul_of_nonneg_left (lt_min_iff.mp hAd).1.le (le_max_right M 0)
  have hsum : η * (‖Ah ⟨ψ t₀, hψ₀_A⟩‖ + 1 + M' + 1) = δ / 2 := by
    dsimp [η]; field_simp [show (‖Ah ⟨ψ t₀, hψ₀_A⟩‖ + 1 + M' + 1 : ℝ) ≠ 0 by positivity]
  rw [hsplit]
  exact (norm_add_le _ _).trans_lt (by nlinarith [hb1, hb2, h1, h2, hsum, hδ])

/-- **First-order Hellmann–Feynman theorem** for `A^{1/2}`-differentiable self-adjoint
operator families. -/
theorem hasDerivAt_groundEnergy_of_rpow_half_tendsto {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    (hA_nn : A.IsNonnegative) (hA1 : A.HasLowerBound 1) {T : ℝ → H →ₗ.[ℂ] H}
    {D : Submodule ℂ H} (hD : D ≤ (A.rpow hA hA_nn (1 / 2)).domain) {t₀ : ℝ}
    (hT₀ : IsSelfAdjoint (T t₀)) (hT_dom : ∀ᶠ t in 𝓝 t₀, (T t).domain = D)
    {W' : (A.rpow hA hA_nn (1 / 2)).domain →ₗ[ℂ] H}
    (hW'_bd : ∃ M : ℝ, ∀ u : (A.rpow hA hA_nn (1 / 2)).domain,
      ‖W' u‖ ≤ M * ‖A.rpow hA hA_nn (1 / 2) u‖)
    {ε : ℝ → ℝ} (hε : Tendsto ε (𝓝 t₀) (𝓝 0))
    (hT_diff : ∀ᶠ t in 𝓝 t₀, ∀ (u : H) (ht : u ∈ (T t).domain) (ht₀ : u ∈ (T t₀).domain)
      (huA : u ∈ (A.rpow hA hA_nn (1 / 2)).domain),
      ‖(T t ⟨u, ht⟩ - T t₀ ⟨u, ht₀⟩) - ((t - t₀ : ℝ) : ℂ) • W' ⟨u, huA⟩‖ ≤
        ε t * |t - t₀| * ‖A.rpow hA hA_nn (1 / 2) ⟨u, huA⟩‖)
    {ψ : ℝ → H}
    (hψ_eig : ∀ᶠ t in 𝓝 t₀, ∃ ht : ψ t ∈ (T t).domain,
      ‖ψ t‖ = 1 ∧ T t ⟨ψ t, ht⟩ = ((T t).groundEnergy : ℂ) • ψ t)
    (hψ₀_A : ψ t₀ ∈ (A.rpow hA hA_nn (1 / 2)).domain)
    (hψ_A : ∀ δ > 0, ∀ᶠ t in 𝓝 t₀, ∀ ht : ψ t ∈ (A.rpow hA hA_nn (1 / 2)).domain,
      ‖A.rpow hA hA_nn (1 / 2) ⟨ψ t, ht⟩ - A.rpow hA hA_nn (1 / 2) ⟨ψ t₀, hψ₀_A⟩‖ < δ) :
    HasDerivAt (fun t ↦ (T t).groundEnergy) (⟪ψ t₀, W' ⟨ψ t₀, hψ₀_A⟩⟫_ℂ).re t₀ := by
  have hψ_mem : ∀ᶠ t in 𝓝 t₀, ψ t ∈ (T t).domain := hψ_eig.mono fun _ ⟨ht, _⟩ ↦ ht
  obtain ⟨hψ_cont, hquot⟩ := tendsto_quot_rpow_half_of_diff hA hA_nn hA1 hD hT_dom hW'_bd hε
    hT_diff hψ_mem hψ₀_A hψ_A
  obtain ⟨hψ₀_T, hψ₀_norm, hT₀_eig⟩ := hψ_eig.self_of_nhds
  have hin_lim : Tendsto (fun t ↦ ⟪ψ t₀, ψ t⟫_ℂ) (𝓝[≠] t₀) (𝓝 (1 : ℂ)) := by
    have h1 := Filter.Tendsto.inner (𝕜 := ℂ) (tendsto_const_nhds (x := ψ t₀)) hψ_cont
    rw [inner_self_eq_norm_sq_to_K, hψ₀_norm] at h1
    simpa using h1.mono_left nhdsWithin_le_nhds
  rw [hasDerivAt_iff_tendsto_slope, Metric.tendsto_nhds]; intro δ hδ
  set w₀ := W' ⟨ψ t₀, hψ₀_A⟩
  set η : ℝ := δ / (4 * (‖w₀‖ + 1))
  have hη : 0 < η := by positivity
  have hD₀ : (T t₀).domain = D := hT_dom.self_of_nhds
  filter_upwards [hT_dom.filter_mono nhdsWithin_le_nhds,
    hψ_eig.filter_mono nhdsWithin_le_nhds, hquot (min η 1) (lt_min hη one_pos),
    Metric.tendsto_nhds.mp hin_lim (min (1 / 2) η) (lt_min (by norm_num) hη),
    self_mem_nhdsWithin] with t htD ⟨htψ, _, heig⟩ hq_lt hin_lt (hne : t ≠ t₀)
  have ht₀ : ψ t ∈ (T t₀).domain := hD₀.symm ▸ htD ▸ htψ
  have hin_norm : 1 / 2 ≤ ‖⟪ψ t₀, ψ t⟫_ℂ‖ := by
    have h1 := norm_sub_le ⟪ψ t₀, ψ t⟫_ℂ (⟪ψ t₀, ψ t⟫_ℂ - 1)
    rw [sub_sub_cancel, norm_one] at h1
    rw [Complex.dist_eq] at hin_lt
    linarith [(lt_min_iff.mp hin_lt).1]
  have hin_ne : ⟪ψ t₀, ψ t⟫_ℂ ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  set q := ((t - t₀ : ℝ)⁻¹ : ℂ) • (T t ⟨ψ t, htψ⟩ - T t₀ ⟨ψ t, ht₀⟩)
  have hslope_c : ((slope (fun s ↦ (T s).groundEnergy) t₀ t : ℝ) : ℂ) =
      ⟪ψ t₀, q⟫_ℂ / ⟪ψ t₀, ψ t⟫_ℂ := by
    have h_in : ⟪ψ t₀, q⟫_ℂ = ((slope (fun s ↦ (T s).groundEnergy) t₀ t : ℝ) : ℂ) *
        ⟪ψ t₀, ψ t⟫_ℂ := by
      dsimp [q]
      rw [inner_smul_right, inner_sub_right, heig, inner_smul_right,
        ← hT₀.isFormalAdjoint ⟨ψ t₀, hψ₀_T⟩ ⟨ψ t, ht₀⟩, hT₀_eig, inner_smul_left,
        Complex.conj_ofReal]
      simp only [slope, vsub_eq_sub, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_inv,
        Complex.ofReal_sub]
      ring
    rw [h_in, mul_div_cancel_right₀ _ hin_ne]
  have hdiff_c : ((slope (fun s ↦ (T s).groundEnergy) t₀ t : ℝ) : ℂ) - ⟪ψ t₀, w₀⟫_ℂ =
      (⟪ψ t₀, q - w₀⟫_ℂ + (1 - ⟪ψ t₀, ψ t⟫_ℂ) * ⟪ψ t₀, w₀⟫_ℂ) / ⟪ψ t₀, ψ t⟫_ℂ := by
    rw [hslope_c, inner_sub_right]; field_simp [hin_ne]; ring
  have hnum : ‖⟪ψ t₀, q - w₀⟫_ℂ + (1 - ⟪ψ t₀, ψ t⟫_ℂ) * ⟪ψ t₀, w₀⟫_ℂ‖ ≤
      1 * η + η * (1 * ‖w₀‖) := by
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (norm_inner_le_norm _ _).trans ?_
      rw [hψ₀_norm]
      exact mul_le_mul_of_nonneg_left (lt_min_iff.mp (hq_lt htψ ht₀)).1.le zero_le_one
    · rw [Complex.dist_eq, norm_sub_rev] at hin_lt
      rw [norm_mul]
      refine mul_le_mul (lt_min_iff.mp hin_lt).2.le ((norm_inner_le_norm _ _).trans ?_)
        (norm_nonneg _) hη.le
      rw [hψ₀_norm]
  rw [Real.dist_eq, ← Complex.ofReal_re (slope (fun s ↦ (T s).groundEnergy) t₀ t),
    ← Complex.sub_re]
  refine (Complex.abs_re_le_norm _).trans_lt ?_
  rw [hdiff_c, norm_div]
  refine ((div_le_div_of_nonneg_right hnum (norm_nonneg _)).trans
    (div_le_div_of_nonneg_left (by positivity) (by positivity) hin_norm)).trans_lt ?_
  have hval : (1 * η + η * (1 * ‖w₀‖)) / (1 / 2 : ℝ) = 2 * η * (‖w₀‖ + 1) := by ring
  rw [hval]; dsimp [η]; field_simp; linarith

private lemma tendsto_proj_perp_slope_groundState {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    (hA_nn : A.IsNonnegative) (hA1 : A.HasLowerBound 1) {T : ℝ → H →ₗ.[ℂ] H}
    {D : Submodule ℂ H} (hD : D ≤ (A.rpow hA hA_nn (1 / 2)).domain) {t₀ : ℝ}
    (hT₀ : IsSelfAdjoint (T t₀)) (hT_dom : ∀ᶠ t in 𝓝 t₀, (T t).domain = D)
    {W' : (A.rpow hA hA_nn (1 / 2)).domain →ₗ[ℂ] H}
    (hW'_bd : ∃ M : ℝ, ∀ u : (A.rpow hA hA_nn (1 / 2)).domain,
      ‖W' u‖ ≤ M * ‖A.rpow hA hA_nn (1 / 2) u‖)
    {ε : ℝ → ℝ} (hε : Tendsto ε (𝓝 t₀) (𝓝 0))
    (hT_diff : ∀ᶠ t in 𝓝 t₀, ∀ (u : H) (ht : u ∈ (T t).domain) (ht₀ : u ∈ (T t₀).domain)
      (huA : u ∈ (A.rpow hA hA_nn (1 / 2)).domain),
      ‖(T t ⟨u, ht⟩ - T t₀ ⟨u, ht₀⟩) - ((t - t₀ : ℝ) : ℂ) • W' ⟨u, huA⟩‖ ≤
        ε t * |t - t₀| * ‖A.rpow hA hA_nn (1 / 2) ⟨u, huA⟩‖)
    {ψ : ℝ → H}
    (hψ_eig : ∀ᶠ t in 𝓝 t₀, ∃ ht : ψ t ∈ (T t).domain,
      ‖ψ t‖ = 1 ∧ T t ⟨ψ t, ht⟩ = ((T t).groundEnergy : ℂ) • ψ t)
    (hψ₀_A : ψ t₀ ∈ (A.rpow hA hA_nn (1 / 2)).domain)
    (hψ_A : ∀ δ > 0, ∀ᶠ t in 𝓝 t₀, ∀ ht : ψ t ∈ (A.rpow hA hA_nn (1 / 2)).domain,
      ‖A.rpow hA hA_nn (1 / 2) ⟨ψ t, ht⟩ - A.rpow hA hA_nn (1 / 2) ⟨ψ t₀, hψ₀_A⟩‖ < δ)
    {Δ₀ : ℝ} (hΔ₀ : 0 < Δ₀)
    (hgap₀ : (T t₀).HasSpectralGapAt hT₀ (T t₀).groundEnergy Δ₀) :
    let e₀ := (T t₀).groundEnergy
    let Q₀ := 1 - ((T t₀).spectralPVM hT₀).proj {e₀} (measurableSet_singleton e₀)
    let R₀ := (T t₀).reducedResolvent hT₀ e₀ Δ₀
    Tendsto (fun t ↦ Q₀ (slope ψ t₀ t)) (𝓝[≠] t₀) (𝓝 (-R₀ (W' ⟨ψ t₀, hψ₀_A⟩))) := by
  intro e₀ Q₀ R₀
  have hψ_mem : ∀ᶠ t in 𝓝 t₀, ψ t ∈ (T t).domain := hψ_eig.mono fun _ ⟨ht, _⟩ ↦ ht
  obtain ⟨hψ_cont, hquot⟩ := tendsto_quot_rpow_half_of_diff hA hA_nn hA1 hD hT_dom hW'_bd hε
    hT_diff hψ_mem hψ₀_A hψ_A
  set e' := (⟪ψ t₀, W' ⟨ψ t₀, hψ₀_A⟩⟫_ℂ).re
  have he_slope : Tendsto (slope (fun s ↦ (T s).groundEnergy) t₀) (𝓝[≠] t₀) (𝓝 e') :=
    hasDerivAt_iff_tendsto_slope.mp (hasDerivAt_groundEnergy_of_rpow_half_tendsto hA hA_nn hA1 hD
      hT₀ hT_dom hW'_bd hε hT_diff hψ_eig hψ₀_A hψ_A)
  obtain ⟨hψ₀_T, _, hT₀_eig⟩ := hψ_eig.self_of_nhds
  have hPψ₀ : ((T t₀).spectralPVM hT₀).proj {e₀} (measurableSet_singleton e₀) (ψ t₀) = ψ t₀ :=
    (spectralPVM_proj_singleton_eq_self_iff hT₀ e₀ (ψ t₀)).mpr ⟨hψ₀_T, hT₀_eig⟩
  have hRψ₀ : R₀ (ψ t₀) = 0 := by
    rw [← hPψ₀]; exact reducedResolvent_proj_singleton_apply hT₀ e₀ Δ₀ (ψ t₀)
  have hterm2 : Tendsto (fun t ↦ ((slope (fun s ↦ (T s).groundEnergy) t₀ t : ℝ) : ℂ) • ψ t)
      (𝓝[≠] t₀) (𝓝 ((e' : ℂ) • ψ t₀)) :=
    (Complex.continuous_ofReal.continuousAt.tendsto.comp he_slope).smul
      (hψ_cont.mono_left nhdsWithin_le_nhds)
  rw [Metric.tendsto_nhds]; intro δ hδ
  set η : ℝ := δ / (2 * (‖R₀‖ + 1))
  have hη : 0 < η := by positivity
  have hD₀ : (T t₀).domain = D := hT_dom.self_of_nhds
  filter_upwards [hT_dom.filter_mono nhdsWithin_le_nhds,
    hψ_eig.filter_mono nhdsWithin_le_nhds, hquot (η / 2) (half_pos hη),
    Metric.tendsto_nhds.mp hterm2 (η / 2) (half_pos hη),
    self_mem_nhdsWithin] with t htD ⟨htψ, _, heig⟩ hq_lt ht2_lt (hne : t ≠ t₀)
  have ht₀ : ψ t ∈ (T t₀).domain := hD₀.symm ▸ htD ▸ htψ
  have hQ_eq := reducedResolvent_apply_sub_smul hT₀ hΔ₀ hgap₀ (⟨ψ t, ht₀⟩ - ⟨ψ t₀, hψ₀_T⟩)
  have hT_eq : T t₀ (⟨ψ t, ht₀⟩ - ⟨ψ t₀, hψ₀_T⟩) - (e₀ : ℂ) • (ψ t - ψ t₀) =
      -(T t ⟨ψ t, htψ⟩ - T t₀ ⟨ψ t, ht₀⟩) + (((T t).groundEnergy - e₀ : ℝ) : ℂ) • ψ t := by
    rw [map_sub, hT₀_eig, heig, Complex.ofReal_sub, sub_smul, smul_sub]; dsimp only [e₀]; abel
  set q := ((t - t₀ : ℝ)⁻¹ : ℂ) • (T t ⟨ψ t, htψ⟩ - T t₀ ⟨ψ t, ht₀⟩)
  have hsm : ((t - t₀ : ℝ)⁻¹ : ℂ) • (T t₀ (⟨ψ t, ht₀⟩ - ⟨ψ t₀, hψ₀_T⟩) -
      (e₀ : ℂ) • (ψ t - ψ t₀)) =
      -q + ((slope (fun s ↦ (T s).groundEnergy) t₀ t : ℝ) : ℂ) • ψ t := by
    rw [hT_eq, smul_add, smul_neg, smul_smul, ← Complex.ofReal_inv, ← Complex.ofReal_mul]
    simp [q, e₀, slope, vsub_eq_sub, smul_eq_mul]
  have hQ_val : Q₀ (slope ψ t₀ t) - (-R₀ (W' ⟨ψ t₀, hψ₀_A⟩)) =
      R₀ (-(q - W' ⟨ψ t₀, hψ₀_A⟩) +
        (((slope (fun s ↦ (T s).groundEnergy) t₀ t : ℝ) : ℂ) • ψ t - (e' : ℂ) • ψ t₀)) := by
    have h1 : Q₀ (slope ψ t₀ t) =
        R₀ (-q + ((slope (fun s ↦ (T s).groundEnergy) t₀ t : ℝ) : ℂ) • ψ t) := by
      rw [slope, vsub_eq_sub, ContinuousLinearMap.map_smul_of_tower]
      change (t - t₀)⁻¹ • (1 - ((T t₀).spectralPVM hT₀).proj {(T t₀).groundEnergy} _)
        ((⟨ψ t, ht₀⟩ - ⟨ψ t₀, hψ₀_T⟩ : (T t₀).domain) : H) = _
      rw [← hQ_eq, ← ContinuousLinearMap.map_smul_of_tower, ← Complex.coe_smul,
        Complex.ofReal_inv, Submodule.coe_sub]
      change R₀ (((t - t₀ : ℝ)⁻¹ : ℂ) •
        (T t₀ (⟨ψ t, ht₀⟩ - ⟨ψ t₀, hψ₀_T⟩) - (e₀ : ℂ) • (ψ t - ψ t₀))) = _
      rw [hsm]
    rw [h1]
    simp only [R₀.map_add, R₀.map_neg, R₀.map_sub, R₀.map_smul, hRψ₀, smul_zero, sub_zero]
    abel
  rw [dist_eq_norm, hQ_val]
  refine (R₀.le_opNorm _).trans_lt ?_
  have hsum : ‖-(q - W' ⟨ψ t₀, hψ₀_A⟩) +
      (((slope (fun s ↦ (T s).groundEnergy) t₀ t : ℝ) : ℂ) • ψ t - (e' : ℂ) • ψ t₀)‖ < η := by
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_neg]; rw [dist_eq_norm] at ht2_lt
    exact (add_lt_add (hq_lt htψ ht₀) ht2_lt).trans_eq (add_halves η)
  calc ‖R₀‖ * ‖-(q - W' ⟨ψ t₀, hψ₀_A⟩) +
        (((slope (fun s ↦ (T s).groundEnergy) t₀ t : ℝ) : ℂ) • ψ t - (e' : ℂ) • ψ t₀)‖
      ≤ ‖R₀‖ * η := mul_le_mul_of_nonneg_left hsum.le (norm_nonneg _)
    _ < δ := by
      dsimp [η]; rw [mul_div_assoc', div_lt_iff₀ (by positivity : 0 < 2 * (‖R₀‖ + 1))]
      nlinarith [norm_nonneg R₀, hδ]

/-- **Kato ground-state differential equation (differentiable curve case):** if `ψ` is
differentiable at `t₀` and `Im ⟪ψ t₀, ψ'⟫ = 0`, then `⟪ψ t₀, ψ'⟫ = 0` and
`ψ' = -R₀ (W' ψ₀)`. -/
theorem hasDerivAt_groundState_of_rpow_half_tendsto {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    (hA_nn : A.IsNonnegative) (hA1 : A.HasLowerBound 1) {T : ℝ → H →ₗ.[ℂ] H}
    {D : Submodule ℂ H} (hD : D ≤ (A.rpow hA hA_nn (1 / 2)).domain) {t₀ : ℝ}
    (hT₀ : IsSelfAdjoint (T t₀)) (hT_dom : ∀ᶠ t in 𝓝 t₀, (T t).domain = D)
    {W' : (A.rpow hA hA_nn (1 / 2)).domain →ₗ[ℂ] H}
    (hW'_bd : ∃ M : ℝ, ∀ u : (A.rpow hA hA_nn (1 / 2)).domain,
      ‖W' u‖ ≤ M * ‖A.rpow hA hA_nn (1 / 2) u‖)
    {ε : ℝ → ℝ} (hε : Tendsto ε (𝓝 t₀) (𝓝 0))
    (hT_diff : ∀ᶠ t in 𝓝 t₀, ∀ (u : H) (ht : u ∈ (T t).domain) (ht₀ : u ∈ (T t₀).domain)
      (huA : u ∈ (A.rpow hA hA_nn (1 / 2)).domain),
      ‖(T t ⟨u, ht⟩ - T t₀ ⟨u, ht₀⟩) - ((t - t₀ : ℝ) : ℂ) • W' ⟨u, huA⟩‖ ≤
        ε t * |t - t₀| * ‖A.rpow hA hA_nn (1 / 2) ⟨u, huA⟩‖)
    {ψ : ℝ → H}
    (hψ_eig : ∀ᶠ t in 𝓝 t₀, ∃ ht : ψ t ∈ (T t).domain,
      ‖ψ t‖ = 1 ∧ T t ⟨ψ t, ht⟩ = ((T t).groundEnergy : ℂ) • ψ t)
    (hψ₀_A : ψ t₀ ∈ (A.rpow hA hA_nn (1 / 2)).domain)
    (hψ_A : ∀ δ > 0, ∀ᶠ t in 𝓝 t₀, ∀ ht : ψ t ∈ (A.rpow hA hA_nn (1 / 2)).domain,
      ‖A.rpow hA hA_nn (1 / 2) ⟨ψ t, ht⟩ - A.rpow hA hA_nn (1 / 2) ⟨ψ t₀, hψ₀_A⟩‖ < δ)
    {Δ₀ : ℝ} (hΔ₀ : 0 < Δ₀)
    (hgap₀ : (T t₀).HasSpectralGapAt hT₀ (T t₀).groundEnergy Δ₀)
    {ψ₀ : (T t₀).domain} (hψ₀_val : (ψ₀ : H) = ψ t₀)
    (hsimple₀ : (T t₀).IsSimpleGroundState ψ₀) {ψ' : H} (hψ_deriv : HasDerivAt ψ ψ' t₀)
    (him : (⟪ψ t₀, ψ'⟫_ℂ).im = 0) :
    ⟪ψ t₀, ψ'⟫_ℂ = 0 ∧
      ψ' = -((T t₀).reducedResolvent hT₀ (T t₀).groundEnergy Δ₀) (W' ⟨ψ t₀, hψ₀_A⟩) := by
  have h1 : HasDerivAt (fun t ↦ (⟪ψ t, ψ t⟫_ℂ).re) (2 * (⟪ψ t₀, ψ'⟫_ℂ).re) t₀ := by
    refine (re_hasDerivAt (hψ_deriv.inner ℂ hψ_deriv)).congr_deriv ?_
    rw [Complex.add_re, ← Complex.conj_re ⟪ψ', ψ t₀⟫_ℂ, inner_conj_symm]; ring
  have h0 : HasDerivAt (fun t ↦ (⟪ψ t, ψ t⟫_ℂ).re) 0 t₀ :=
    (hasDerivAt_const t₀ (1 : ℝ)).congr_of_eventuallyEq (hψ_eig.mono fun t ⟨_, hnorm, _⟩ ↦ by
      change RCLike.re ⟪ψ t, ψ t⟫_ℂ = 1
      rw [← InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), hnorm, one_pow])
  have horth : ⟪ψ t₀, ψ'⟫_ℂ = 0 :=
    Complex.ext (by simp; linarith [h1.unique h0]) (by simpa using him)
  refine ⟨horth, ?_⟩
  set P₀ := ((T t₀).spectralPVM hT₀).proj {(T t₀).groundEnergy} (measurableSet_singleton _)
  set Q₀ := 1 - P₀
  have hQ_eq := tendsto_nhds_unique
    (Q₀.continuous.continuousAt.tendsto.comp (hasDerivAt_iff_tendsto_slope.mp hψ_deriv))
    (tendsto_proj_perp_slope_groundState hA hA_nn hA1 hD hT₀ hT_dom hW'_bd hε hT_diff hψ_eig
      hψ₀_A hψ_A hΔ₀ hgap₀)
  have hPψ' : P₀ ψ' = 0 := by
    rw [((isSimpleGroundState_iff_proj_singleton hT₀ ψ₀).mp hsimple₀).2 ψ', hψ₀_val, horth,
      zero_smul]
  have hQψ' : Q₀ ψ' = ψ' := by simp [Q₀, hPψ']
  exact hQψ'.symm.trans hQ_eq

/-- **Kato ground-state differential equation (Lipschitz gauge-fixed case):** if
`Re ⟪ψ t₀, ψ t⟫ ≥ 0`, `Im ⟪ψ t₀, ψ t⟫ = 0`, and `‖ψ t - ψ t₀‖ = O(|t - t₀|)`, then `ψ` is
differentiable at `t₀` with derivative `-R₀ (W' ψ₀)`. -/
theorem hasDerivAt_groundState_of_rpow_half_isBigO {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    (hA_nn : A.IsNonnegative) (hA1 : A.HasLowerBound 1) {T : ℝ → H →ₗ.[ℂ] H}
    {D : Submodule ℂ H} (hD : D ≤ (A.rpow hA hA_nn (1 / 2)).domain) {t₀ : ℝ}
    (hT₀ : IsSelfAdjoint (T t₀)) (hT_dom : ∀ᶠ t in 𝓝 t₀, (T t).domain = D)
    {W' : (A.rpow hA hA_nn (1 / 2)).domain →ₗ[ℂ] H}
    (hW'_bd : ∃ M : ℝ, ∀ u : (A.rpow hA hA_nn (1 / 2)).domain,
      ‖W' u‖ ≤ M * ‖A.rpow hA hA_nn (1 / 2) u‖)
    {ε : ℝ → ℝ} (hε : Tendsto ε (𝓝 t₀) (𝓝 0))
    (hT_diff : ∀ᶠ t in 𝓝 t₀, ∀ (u : H) (ht : u ∈ (T t).domain) (ht₀ : u ∈ (T t₀).domain)
      (huA : u ∈ (A.rpow hA hA_nn (1 / 2)).domain),
      ‖(T t ⟨u, ht⟩ - T t₀ ⟨u, ht₀⟩) - ((t - t₀ : ℝ) : ℂ) • W' ⟨u, huA⟩‖ ≤
        ε t * |t - t₀| * ‖A.rpow hA hA_nn (1 / 2) ⟨u, huA⟩‖)
    {ψ : ℝ → H}
    (hψ_eig : ∀ᶠ t in 𝓝 t₀, ∃ ht : ψ t ∈ (T t).domain,
      ‖ψ t‖ = 1 ∧ T t ⟨ψ t, ht⟩ = ((T t).groundEnergy : ℂ) • ψ t)
    (hψ₀_A : ψ t₀ ∈ (A.rpow hA hA_nn (1 / 2)).domain)
    (hψ_A : ∀ δ > 0, ∀ᶠ t in 𝓝 t₀, ∀ ht : ψ t ∈ (A.rpow hA hA_nn (1 / 2)).domain,
      ‖A.rpow hA hA_nn (1 / 2) ⟨ψ t, ht⟩ - A.rpow hA hA_nn (1 / 2) ⟨ψ t₀, hψ₀_A⟩‖ < δ)
    {Δ₀ : ℝ} (hΔ₀ : 0 < Δ₀)
    (hgap₀ : (T t₀).HasSpectralGapAt hT₀ (T t₀).groundEnergy Δ₀)
    {ψ₀ : (T t₀).domain} (hψ₀_val : (ψ₀ : H) = ψ t₀)
    (hsimple₀ : (T t₀).IsSimpleGroundState ψ₀)
    (hgauge : ∀ᶠ t in 𝓝 t₀, 0 ≤ (⟪ψ t₀, ψ t⟫_ℂ).re ∧ (⟪ψ t₀, ψ t⟫_ℂ).im = 0)
    (hO : (fun t ↦ ψ t - ψ t₀) =O[𝓝 t₀] (fun t ↦ t - t₀)) :
    HasDerivAt ψ
      (-((T t₀).reducedResolvent hT₀ (T t₀).groundEnergy Δ₀) (W' ⟨ψ t₀, hψ₀_A⟩)) t₀ := by
  set P₀ := ((T t₀).spectralPVM hT₀).proj {(T t₀).groundEnergy} (measurableSet_singleton _)
  set Q₀ := 1 - P₀
  have hQ_lim := tendsto_proj_perp_slope_groundState hA hA_nn hA1 hD hT₀ hT_dom hW'_bd hε hT_diff
    hψ_eig hψ₀_A hψ_A hΔ₀ hgap₀
  have hP_lim : Tendsto (fun t ↦ P₀ (slope ψ t₀ t)) (𝓝[≠] t₀) (𝓝 0) := by
    obtain ⟨C, hC⟩ := hO.bound; set C' := max C 0
    have h0 : Tendsto (fun t ↦ C' ^ 2 * |t - t₀| * ‖ψ t₀‖) (𝓝[≠] t₀) (𝓝 0) := by
      have hsub : Tendsto (fun t ↦ t - t₀) (𝓝 t₀) (𝓝 0) := by
        simpa [sub_self] using (tendsto_id : Tendsto id (𝓝 t₀) (𝓝 t₀)).sub
          (tendsto_const_nhds (x := t₀))
      simpa using ((tendsto_const_nhds.mul hsub.abs).mul tendsto_const_nhds).mono_left
        nhdsWithin_le_nhds
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds h0 (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_)
    have hQ₀_norm : ‖Q₀‖ ≤ 1 := by
      rw [show Q₀ = ((T t₀).spectralPVM hT₀).proj ({(T t₀).groundEnergy}ᶜ)
          (measurableSet_singleton _).compl from
        (((T t₀).spectralPVM hT₀).proj_compl _ _).symm]
      exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
        rw [one_mul]; exact ((T t₀).spectralPVM hT₀).norm_proj_apply_le _ _ x
    filter_upwards [hψ_eig.filter_mono nhdsWithin_le_nhds,
      hgauge.filter_mono nhdsWithin_le_nhds, hC.filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with t ⟨_, hnorm_t, _⟩ ⟨hre, him⟩ hbd (hne : t ≠ t₀)
    have hP_eq (x : H) : P₀ x = ⟪ψ t₀, x⟫_ℂ • ψ t₀ := by
      rw [((isSimpleGroundState_iff_proj_singleton hT₀ ψ₀).mp hsimple₀).2 x, hψ₀_val]
    have hP_sq : (⟪ψ t₀, ψ t⟫_ℂ).re ^ 2 + ‖Q₀ (ψ t)‖ ^ 2 = 1 := by
      have horth : ⟪P₀ (ψ t), Q₀ (ψ t)⟫_ℂ = 0 := by
        rw [clm_inner_symm (((T t₀).spectralPVM hT₀).isSelfAdjoint_proj _ _) (ψ t) (Q₀ (ψ t))]
        dsimp only [Q₀, P₀]
        rw [_root_.sub_apply, one_apply_eq_self, ContinuousLinearMap.map_sub,
          ((T t₀).spectralPVM hT₀).proj_apply_proj, sub_self, inner_zero_right]
      have hsum : ‖ψ t‖ ^ 2 = ‖P₀ (ψ t)‖ ^ 2 + ‖Q₀ (ψ t)‖ ^ 2 := by
        conv_lhs => rw [show ψ t = P₀ (ψ t) + Q₀ (ψ t) by simp [Q₀]]
        simpa only [sq] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
      rw [hnorm_t, one_pow, hP_eq, norm_smul, ← hψ₀_val, hsimple₀.norm_eq, mul_one,
        hψ₀_val, show ⟪ψ t₀, ψ t⟫_ℂ = ((⟪ψ t₀, ψ t⟫_ℂ).re : ℂ) from Complex.ext rfl him,
        Complex.norm_real, Real.norm_eq_abs, sq_abs] at hsum
      exact hsum.symm
    have hQψ₀ : Q₀ (ψ t₀) = 0 := by
      rw [hψ₀_val.symm, _root_.sub_apply, one_apply_eq_self,
        (spectralPVM_proj_singleton_eq_self_iff hT₀ _ _).mpr ⟨ψ₀.2, hsimple₀.apply_eq⟩, sub_self]
    have hQ_le : ‖Q₀ (ψ t)‖ ≤ C' * |t - t₀| := by
      rw [← sub_zero (Q₀ (ψ t)), ← hQψ₀, ← ContinuousLinearMap.map_sub Q₀]
      have hbd' : ‖ψ t - ψ t₀‖ ≤ C * |t - t₀| := by simpa [Real.norm_eq_abs] using hbd
      refine (Q₀.le_opNorm _).trans ((mul_le_mul hQ₀_norm ?_ (norm_nonneg _)
        zero_le_one).trans_eq (one_mul _))
      exact hbd'.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (abs_nonneg _))
    have hre_le : (⟪ψ t₀, ψ t⟫_ℂ).re ≤ 1 := by
      nlinarith [sq_nonneg ‖Q₀ (ψ t)‖, sq_nonneg (⟪ψ t₀, ψ t⟫_ℂ).re]
    have h1_sub : 1 - (⟪ψ t₀, ψ t⟫_ℂ).re ≤ C' ^ 2 * |t - t₀| ^ 2 := by
      have hsq : (1 - (⟪ψ t₀, ψ t⟫_ℂ).re) * (1 + (⟪ψ t₀, ψ t⟫_ℂ).re) = ‖Q₀ (ψ t)‖ ^ 2 := by
        linarith
      have hle2 : 1 - (⟪ψ t₀, ψ t⟫_ℂ).re ≤ ‖Q₀ (ψ t)‖ ^ 2 := by nlinarith
      exact hle2.trans ((pow_le_pow_left₀ (norm_nonneg _) hQ_le 2).trans_eq (by ring))
    have hP_val : P₀ (slope ψ t₀ t) =
        ((((⟪ψ t₀, ψ t⟫_ℂ).re - 1) / (t - t₀) : ℝ) : ℂ) • ψ t₀ := by
      rw [slope, vsub_eq_sub, ContinuousLinearMap.map_smul_of_tower, ContinuousLinearMap.map_sub,
        hP_eq, hP_eq, inner_self_eq_norm_sq_to_K, ← hψ₀_val, hsimple₀.norm_eq,
        ← Complex.coe_smul]
      conv_lhs =>
        rw [show ⟪(ψ₀ : H), ψ t⟫_ℂ = ((⟪(ψ₀ : H), ψ t⟫_ℂ).re : ℂ) from
          Complex.ext rfl (by simpa [hψ₀_val] using him)]
      rw [← sub_smul, smul_smul]
      congr 1; push_cast; ring
    have hpos : 0 < |t - t₀| := abs_pos.mpr (sub_ne_zero.mpr hne)
    rw [hP_val, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr hre_le)]
    exact mul_le_mul_of_nonneg_right ((div_le_iff₀ hpos).mpr (by
      calc 1 - (⟪ψ t₀, ψ t⟫_ℂ).re ≤ C' ^ 2 * |t - t₀| ^ 2 := h1_sub
        _ = C' ^ 2 * |t - t₀| * |t - t₀| := by ring)) (norm_nonneg _)
  rw [hasDerivAt_iff_tendsto_slope]
  have hadd := (hP_lim.add hQ_lim).congr fun t ↦ by
    change P₀ (slope ψ t₀ t) + Q₀ (slope ψ t₀ t) = slope ψ t₀ t; simp [Q₀]
  simpa using hadd

private lemma addBounded_rpow_half_setup {T₀ : H →ₗ.[ℂ] H} {W : ℝ → H →L[ℂ] H}
    {W' : H →L[ℂ] H} {t₀ : ℝ} (hW : HasDerivAt W W' t₀) :
    let A := (1 : H →L[ℂ] H).toLinearMap.toPMap ⊤
    let Ah := A.rpow onePMap_sa onePMap_nn (1 / 2)
    let W'_lin : Ah.domain →ₗ[ℂ] H :=
      { toFun := fun u ↦ W' (u : H)
        map_add' := fun _ _ ↦ W'.map_add _ _
        map_smul' := fun _ _ ↦ W'.map_smul _ _ }
    (∃ M : ℝ, ∀ u : Ah.domain, ‖W'_lin u‖ ≤ M * ‖Ah u‖) ∧
      ∃ ε : ℝ → ℝ, Tendsto ε (𝓝 t₀) (𝓝 0) ∧
        ∀ᶠ t in 𝓝 t₀, ∀ (u : H) (ht : u ∈ (T₀.addBounded (W t)).domain)
          (ht₀ : u ∈ (T₀.addBounded (W t₀)).domain) (huA : u ∈ Ah.domain),
          ‖((T₀.addBounded (W t)) ⟨u, ht⟩ - (T₀.addBounded (W t₀)) ⟨u, ht₀⟩) -
              ((t - t₀ : ℝ) : ℂ) • W'_lin ⟨u, huA⟩‖ ≤
            ε t * |t - t₀| * ‖Ah ⟨u, huA⟩‖ := by
  intro A Ah W'_lin
  refine ⟨⟨‖W'‖, fun u ↦ by rw [onePMap_rpow_half_norm]; exact W'.le_opNorm (u : H)⟩, ?_⟩
  let ε : ℝ → ℝ := fun t ↦ if t = t₀ then 0 else ‖slope W t₀ t - W'‖
  refine ⟨ε, ?_, Eventually.of_forall fun t u ht ht₀ huA ↦ ?_⟩
  · have hlim := tendsto_iff_norm_sub_tendsto_zero.mp (hasDerivAt_iff_tendsto_slope.mp hW)
    rw [Metric.tendsto_nhds] at hlim ⊢; intro δ hδ
    filter_upwards [eventually_nhdsWithin_iff.mp (hlim δ hδ)] with t ht
    by_cases heq : t = t₀
    · simpa [ε, heq] using hδ
    · simpa [ε, heq, Real.dist_eq] using ht heq
  · have hdiff : (T₀.addBounded (W t)) ⟨u, ht⟩ - (T₀.addBounded (W t₀)) ⟨u, ht₀⟩ -
        ((t - t₀ : ℝ) : ℂ) • W'_lin ⟨u, huA⟩ =
        (W t - W t₀ - (t - t₀) • W') u := by
      simp only [addBounded_apply, W'_lin, LinearMap.coe_mk, AddHom.coe_mk,
        _root_.sub_apply, _root_.smul_apply, Complex.coe_smul]
      rw [show T₀ ⟨u, (addBounded_domain T₀ (W t)) ▸ ht⟩ =
        T₀ ⟨u, (addBounded_domain T₀ (W t₀)) ▸ ht₀⟩ from congrArg T₀ (Subtype.ext rfl)]
      abel
    rw [hdiff, onePMap_rpow_half_norm]
    by_cases heq : t = t₀
    · simp [heq, ε]
    · have hsm : W t - W t₀ - (t - t₀) • W' = (t - t₀) • (slope W t₀ t - W') := by
        rw [slope, vsub_eq_sub, smul_sub, smul_inv_smul₀ (sub_ne_zero.mpr heq)]
      rw [hsm, _root_.smul_apply, norm_smul, Real.norm_eq_abs]
      refine ((mul_le_mul_of_nonneg_left ((slope W t₀ t - W').le_opNorm u) (abs_nonneg _))).trans_eq
        ?_
      simp [ε, heq, mul_assoc, mul_left_comm]

private lemma onePMap_tendsto_rpow_half {ψ : ℝ → H} {t₀ : ℝ} (hψ : ContinuousAt ψ t₀) :
    let A := (1 : H →L[ℂ] H).toLinearMap.toPMap ⊤
    let Ah := A.rpow onePMap_sa onePMap_nn (1 / 2)
    ∀ δ > 0, ∀ᶠ t in 𝓝 t₀, ∀ ht : ψ t ∈ Ah.domain,
      ‖Ah ⟨ψ t, ht⟩ - Ah ⟨ψ t₀, onePMap_mem_rpow_half (ψ t₀)⟩‖ < δ := by
  intro A Ah δ hδ
  filter_upwards [Metric.tendsto_nhds.mp hψ.tendsto δ hδ] with t ht ht_dom
  rw [← map_sub, show (⟨ψ t, ht_dom⟩ - ⟨ψ t₀, onePMap_mem_rpow_half (ψ t₀)⟩ : Ah.domain) =
    ⟨ψ t - ψ t₀, Ah.domain.sub_mem ht_dom (onePMap_mem_rpow_half (ψ t₀))⟩ from rfl,
    onePMap_rpow_half_norm]
  simpa [dist_eq_norm] using ht

/-- **First-order Hellmann–Feynman theorem** for bounded perturbations `T₀.addBounded (W t)`. -/
theorem hasDerivAt_groundEnergy_addBounded {T₀ : H →ₗ.[ℂ] H} {W : ℝ → H →L[ℂ] H}
    {W' : H →L[ℂ] H} {t₀ : ℝ} (hT₀ : IsSelfAdjoint T₀) (hW_deriv : HasDerivAt W W' t₀)
    (hW₀_sa : IsSelfAdjoint (W t₀)) {ψ : ℝ → H}
    (hψ_eig : ∀ᶠ t in 𝓝 t₀, ∃ ht : ψ t ∈ (T₀.addBounded (W t)).domain,
      ‖ψ t‖ = 1 ∧
        (T₀.addBounded (W t)) ⟨ψ t, ht⟩ = ((T₀.addBounded (W t)).groundEnergy : ℂ) • ψ t)
    (hψ_cont : ContinuousAt ψ t₀) :
    HasDerivAt (fun t ↦ (T₀.addBounded (W t)).groundEnergy) (⟪ψ t₀, W' (ψ t₀)⟫_ℂ).re t₀ := by
  obtain ⟨hW'_bd, ε, hε, hT_diff⟩ := addBounded_rpow_half_setup (T₀ := T₀) hW_deriv
  exact hasDerivAt_groundEnergy_of_rpow_half_tendsto onePMap_sa onePMap_nn onePMap_lb
    (fun x _ ↦ onePMap_mem_rpow_half x) (isSelfAdjoint_addBounded hT₀ hW₀_sa)
    (Eventually.of_forall fun t ↦ addBounded_domain T₀ (W t)) hW'_bd hε hT_diff hψ_eig
    (onePMap_mem_rpow_half (ψ t₀)) (onePMap_tendsto_rpow_half hψ_cont)

/-- **Kato ground-state ODE (differentiable curve case)** for `T₀.addBounded (W t)`. -/
theorem hasDerivAt_groundState_addBounded {T₀ : H →ₗ.[ℂ] H} {W : ℝ → H →L[ℂ] H}
    {W' : H →L[ℂ] H} {t₀ : ℝ} (hT₀ : IsSelfAdjoint T₀) (hW_deriv : HasDerivAt W W' t₀)
    (hW₀_sa : IsSelfAdjoint (W t₀)) {ψ : ℝ → H}
    (hψ_eig : ∀ᶠ t in 𝓝 t₀, ∃ ht : ψ t ∈ (T₀.addBounded (W t)).domain,
      ‖ψ t‖ = 1 ∧
        (T₀.addBounded (W t)) ⟨ψ t, ht⟩ = ((T₀.addBounded (W t)).groundEnergy : ℂ) • ψ t)
    {Δ₀ : ℝ} (hΔ₀ : 0 < Δ₀)
    (hgap₀ : (T₀.addBounded (W t₀)).HasSpectralGapAt (isSelfAdjoint_addBounded hT₀ hW₀_sa)
      (T₀.addBounded (W t₀)).groundEnergy Δ₀)
    {ψ₀ : (T₀.addBounded (W t₀)).domain} (hψ₀_val : (ψ₀ : H) = ψ t₀)
    (hsimple₀ : (T₀.addBounded (W t₀)).IsSimpleGroundState ψ₀)
    {ψ' : H} (hψ_deriv : HasDerivAt ψ ψ' t₀) (him : (⟪ψ t₀, ψ'⟫_ℂ).im = 0) :
    ⟪ψ t₀, ψ'⟫_ℂ = 0 ∧
      ψ' = -((T₀.addBounded (W t₀)).reducedResolvent (isSelfAdjoint_addBounded hT₀ hW₀_sa)
        (T₀.addBounded (W t₀)).groundEnergy Δ₀) (W' (ψ t₀)) := by
  obtain ⟨hW'_bd, ε, hε, hT_diff⟩ := addBounded_rpow_half_setup (T₀ := T₀) hW_deriv
  exact hasDerivAt_groundState_of_rpow_half_tendsto onePMap_sa onePMap_nn onePMap_lb
    (fun x _ ↦ onePMap_mem_rpow_half x) (isSelfAdjoint_addBounded hT₀ hW₀_sa)
    (Eventually.of_forall fun t ↦ addBounded_domain T₀ (W t)) hW'_bd hε hT_diff hψ_eig
    (onePMap_mem_rpow_half (ψ t₀)) (onePMap_tendsto_rpow_half hψ_deriv.continuousAt)
    hΔ₀ hgap₀ hψ₀_val hsimple₀ hψ_deriv him

/-- **Kato ground-state ODE (Lipschitz gauge-fixed case)** for `T₀.addBounded (W t)`. -/
theorem hasDerivAt_groundState_addBounded_of_isBigO {T₀ : H →ₗ.[ℂ] H} {W : ℝ → H →L[ℂ] H}
    {W' : H →L[ℂ] H} {t₀ : ℝ} (hT₀ : IsSelfAdjoint T₀) (hW_deriv : HasDerivAt W W' t₀)
    (hW₀_sa : IsSelfAdjoint (W t₀)) {ψ : ℝ → H}
    (hψ_eig : ∀ᶠ t in 𝓝 t₀, ∃ ht : ψ t ∈ (T₀.addBounded (W t)).domain,
      ‖ψ t‖ = 1 ∧
        (T₀.addBounded (W t)) ⟨ψ t, ht⟩ = ((T₀.addBounded (W t)).groundEnergy : ℂ) • ψ t)
    (hψ_cont : ContinuousAt ψ t₀) {Δ₀ : ℝ} (hΔ₀ : 0 < Δ₀)
    (hgap₀ : (T₀.addBounded (W t₀)).HasSpectralGapAt (isSelfAdjoint_addBounded hT₀ hW₀_sa)
      (T₀.addBounded (W t₀)).groundEnergy Δ₀)
    {ψ₀ : (T₀.addBounded (W t₀)).domain} (hψ₀_val : (ψ₀ : H) = ψ t₀)
    (hsimple₀ : (T₀.addBounded (W t₀)).IsSimpleGroundState ψ₀)
    (hgauge : ∀ᶠ t in 𝓝 t₀, 0 ≤ (⟪ψ t₀, ψ t⟫_ℂ).re ∧ (⟪ψ t₀, ψ t⟫_ℂ).im = 0)
    (hO : (fun t ↦ ψ t - ψ t₀) =O[𝓝 t₀] (fun t ↦ t - t₀)) :
    HasDerivAt ψ
      (-((T₀.addBounded (W t₀)).reducedResolvent (isSelfAdjoint_addBounded hT₀ hW₀_sa)
        (T₀.addBounded (W t₀)).groundEnergy Δ₀) (W' (ψ t₀))) t₀ := by
  obtain ⟨hW'_bd, ε, hε, hT_diff⟩ := addBounded_rpow_half_setup (T₀ := T₀) hW_deriv
  exact hasDerivAt_groundState_of_rpow_half_isBigO onePMap_sa onePMap_nn onePMap_lb
    (fun x _ ↦ onePMap_mem_rpow_half x) (isSelfAdjoint_addBounded hT₀ hW₀_sa)
    (Eventually.of_forall fun t ↦ addBounded_domain T₀ (W t)) hW'_bd hε hT_diff hψ_eig
    (onePMap_mem_rpow_half (ψ t₀)) (onePMap_tendsto_rpow_half hψ_cont)
    hΔ₀ hgap₀ hψ₀_val hsimple₀ hgauge hO

/-- Exact algebraic difference identity for reduced resolvents of bounded perturbations
`T₀.addBounded W₁` and `T₀.addBounded W₂`. -/
theorem reducedResolvent_addBounded_sub {T₀ : H →ₗ.[ℂ] H} (hT₀ : IsSelfAdjoint T₀)
    {W₁ W₂ : H →L[ℂ] H} (hW₁ : IsSelfAdjoint W₁) (hW₂ : IsSelfAdjoint W₂)
    {Δ₁ Δ₂ : ℝ} (hΔ₁ : 0 < Δ₁) (hΔ₂ : 0 < Δ₂)
    (hgap₁ : (T₀.addBounded W₁).HasSpectralGapAt (isSelfAdjoint_addBounded hT₀ hW₁)
      (T₀.addBounded W₁).groundEnergy Δ₁)
    (hgap₂ : (T₀.addBounded W₂).HasSpectralGapAt (isSelfAdjoint_addBounded hT₀ hW₂)
      (T₀.addBounded W₂).groundEnergy Δ₂) :
    let T₁ := T₀.addBounded W₁; let T₂ := T₀.addBounded W₂
    let hT₁ := isSelfAdjoint_addBounded hT₀ hW₁; let hT₂ := isSelfAdjoint_addBounded hT₀ hW₂
    let e₁ := T₁.groundEnergy; let e₂ := T₂.groundEnergy
    let R₁ := T₁.reducedResolvent hT₁ e₁ Δ₁; let R₂ := T₂.reducedResolvent hT₂ e₂ Δ₂
    let P₁ := (T₁.spectralPVM hT₁).proj {e₁} (measurableSet_singleton e₁)
    let P₂ := (T₂.spectralPVM hT₂).proj {e₂} (measurableSet_singleton e₂)
    R₁ - R₂ = (P₂ - P₁).comp R₁ + R₂.comp (P₂ - P₁) -
      R₂.comp ((W₁ - W₂ - ((e₁ - e₂ : ℝ) : ℂ) • (1 : H →L[ℂ] H)).comp R₁) := by
  intro T₁ T₂ hT₁ hT₂ e₁ e₂ R₁ R₂ P₁ P₂
  ext y; refine ext_inner_left ℂ fun x ↦ ?_
  have hin := inner_reducedResolvent_sub_reducedResolvent hT₁ hT₂ hΔ₁ hΔ₂ hgap₁ hgap₂ x y
  set u₁ : T₁.domain := ⟨R₁ y, reducedResolvent_mem_domain hT₁ hΔ₁ hgap₁ y⟩
  set u₂ : T₂.domain := ⟨R₂ x, reducedResolvent_mem_domain hT₂ hΔ₂ hgap₂ x⟩
  have hcoupl : ⟪T₂ u₂, R₁ y⟫_ℂ - ⟪R₂ x, T₁ u₁⟫_ℂ = ⟪x, R₂ ((W₂ - W₁) (R₁ y))⟫_ℂ := by
    change ⟪T₂ u₂, (u₁ : H)⟫_ℂ - ⟪(u₂ : H), T₁ u₁⟫_ℂ = _
    rw [addBounded_apply, addBounded_apply, inner_add_left, inner_add_right,
      hT₀.isFormalAdjoint ⟨R₂ x, (addBounded_domain T₀ W₂) ▸ u₂.2⟩
        ⟨R₁ y, (addBounded_domain T₀ W₁) ▸ u₁.2⟩]
    dsimp only [u₁, u₂, T₂, e₂, R₂]
    rw [add_sub_add_left_eq_sub, clm_inner_symm hW₂ (R₂ x) (R₁ y)]
    rw [clm_inner_symm (isSelfAdjoint_reducedResolvent hT₂ e₂ Δ₂) x (W₂ (R₁ y)),
      clm_inner_symm (isSelfAdjoint_reducedResolvent hT₂ e₂ Δ₂) x (W₁ (R₁ y)),
      ← inner_sub_right, ← ContinuousLinearMap.map_sub R₂, _root_.sub_apply]
  rw [hin, hcoupl,
    clm_inner_symm (isSelfAdjoint_reducedResolvent hT₂ (T₀.addBounded W₂).groundEnergy Δ₂) x _]
  dsimp only [T₁, T₂, hT₁, hT₂, e₁, e₂, R₁, R₂, P₁, P₂]
  simp only [ContinuousLinearMap.comp_apply, _root_.sub_apply, _root_.add_apply,
    _root_.smul_apply, one_apply_eq_self, ContinuousLinearMap.map_sub,
    ContinuousLinearMap.map_smul, inner_add_right, Complex.ofReal_sub, inner_sub_right,
    inner_smul_right]
  ring

omit [CompleteSpace H] in
private lemma tendsto_clm_comp {α : Type*} {l : Filter α} {f g : α → H →L[ℂ] H}
    {f₀ g₀ : H →L[ℂ] H} (hf : Tendsto f l (𝓝 f₀)) (hg : Tendsto g l (𝓝 g₀)) :
    Tendsto (fun t ↦ (f t).comp (g t)) l (𝓝 (f₀.comp g₀)) := by
  have hf_bd : ∀ᶠ t in l, ‖f t‖ ≤ ‖f₀‖ + 1 := by
    filter_upwards [Metric.tendsto_nhds.mp hf 1 one_pos] with t ht
    have h1 := norm_sub_le (f t - f₀) (-f₀)
    simp only [sub_neg_eq_add, sub_add_cancel, norm_neg] at h1
    linarith [dist_eq_norm (f t) f₀ ▸ ht]
  have h0 : Tendsto (fun t ↦ (‖f₀‖ + 1) * ‖g t - g₀‖ + ‖f t - f₀‖ * ‖g₀‖) l (𝓝 0) := by
    have h1 := (tendsto_const_nhds (x := ‖f₀‖ + 1)).mul (tendsto_iff_norm_sub_tendsto_zero.mp hg)
    have h2 := (tendsto_iff_norm_sub_tendsto_zero.mp hf).mul (tendsto_const_nhds (x := ‖g₀‖))
    simpa using h1.add h2
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds h0 (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_)
  filter_upwards [hf_bd] with t hft
  rw [norm_norm]
  have hsp : (f t).comp (g t) - f₀.comp g₀ = (f t).comp (g t - g₀) + (f t - f₀).comp g₀ := by
    ext x; simp [ContinuousLinearMap.comp_apply, sub_eq_add_neg, add_assoc]
  rw [hsp]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact ((f t).opNorm_comp_le _).trans (mul_le_mul_of_nonneg_right hft (norm_nonneg _))
  · exact ((f t - f₀).opNorm_comp_le _)

/-- **Continuity of the reduced resolvent** `t ↦ R(t)` for `T₀.addBounded (W t)`. -/
theorem continuousAt_reducedResolvent_addBounded {T₀ : H →ₗ.[ℂ] H} (hT₀ : IsSelfAdjoint T₀)
    {W : ℝ → H →L[ℂ] H} {t₀ : ℝ} (hW_cont : ContinuousAt W t₀)
    {P : ℝ → H →L[ℂ] H} (hP_cont : ContinuousAt P t₀)
    (he_cont : ContinuousAt (fun t ↦ (T₀.addBounded (W t)).groundEnergy) t₀)
    {Δ₀ : ℝ} (hΔ₀ : 0 < Δ₀) {R : ℝ → H →L[ℂ] H}
    (hR_eq : ∀ᶠ t in 𝓝 t₀, ∃ hWt : IsSelfAdjoint (W t),
      (T₀.addBounded (W t)).HasSpectralGapAt (isSelfAdjoint_addBounded hT₀ hWt)
        (T₀.addBounded (W t)).groundEnergy Δ₀ ∧
      P t = ((T₀.addBounded (W t)).spectralPVM (isSelfAdjoint_addBounded hT₀ hWt)).proj
        {(T₀.addBounded (W t)).groundEnergy} (measurableSet_singleton _) ∧
      R t = (T₀.addBounded (W t)).reducedResolvent (isSelfAdjoint_addBounded hT₀ hWt)
        (T₀.addBounded (W t)).groundEnergy Δ₀) :
    ContinuousAt R t₀ := by
  obtain ⟨hW₀, hgap₀, hP₀, hR₀⟩ := hR_eq.self_of_nhds
  set e := fun t ↦ (T₀.addBounded (W t)).groundEnergy
  have hR_bd : ∀ᶠ t in 𝓝 t₀, ‖R t‖ ≤ Δ₀⁻¹ :=
    hR_eq.mono fun t ⟨hWt, hgt, _, hRt⟩ ↦ hRt ▸ norm_reducedResolvent_le _ hΔ₀ hgt
  have hR_diff : ∀ᶠ t in 𝓝 t₀, R t - R t₀ =
      (P t₀ - P t).comp (R t) + (R t₀).comp (P t₀ - P t) -
        (R t₀).comp ((W t - W t₀ - ((e t - e t₀ : ℝ) : ℂ) • (1 : H →L[ℂ] H)).comp (R t)) := by
    filter_upwards [hR_eq] with t ⟨hWt, hgt, hPt, hRt⟩
    rw [hRt, hR₀, hPt, hP₀]
    exact reducedResolvent_addBounded_sub hT₀ hWt hW₀ hΔ₀ hΔ₀ hgt hgap₀
  have h0 : Tendsto (fun t ↦ (‖P t₀ - P t‖ * Δ₀⁻¹ + ‖R t₀‖ * ‖P t₀ - P t‖) +
      ‖R t₀‖ * ((‖W t - W t₀‖ + |e t - e t₀| * ‖(1 : H →L[ℂ] H)‖) * Δ₀⁻¹))
      (𝓝 t₀) (𝓝 0) := by
    have hP0 := ((tendsto_const_nhds (x := P t₀)).sub hP_cont.tendsto).norm
    rw [sub_self, norm_zero] at hP0
    have hW0 := (hW_cont.tendsto.sub (tendsto_const_nhds (x := W t₀))).norm
    rw [sub_self, norm_zero] at hW0
    have he0 := (he_cont.tendsto.sub (tendsto_const_nhds (x := e t₀))).abs
    rw [sub_self, abs_zero] at he0
    simpa using ((hP0.mul tendsto_const_nhds).add (tendsto_const_nhds.mul hP0)).add
      (tendsto_const_nhds.mul ((hW0.add (he0.mul tendsto_const_nhds)).mul tendsto_const_nhds))
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds h0 (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_)
  filter_upwards [hR_diff, hR_bd] with t hdt hRt
  rw [norm_norm, hdt]
  refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
  · exact ((P t₀ - P t).opNorm_comp_le _).trans (mul_le_mul_of_nonneg_left hRt (norm_nonneg _))
  · exact ((R t₀).opNorm_comp_le _)
  · refine ((R t₀).opNorm_comp_le _).trans (mul_le_mul_of_nonneg_left
      (((W t - W t₀ - ((e t - e t₀ : ℝ) : ℂ) • (1 : H →L[ℂ] H)).opNorm_comp_le _).trans
        (mul_le_mul ?_ hRt (norm_nonneg _) (by positivity)))
      (norm_nonneg _))
    refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]

/-- **Differentiability of the reduced resolvent** `t ↦ R(t)` for `T₀.addBounded (W t)`. -/
theorem hasDerivAt_reducedResolvent_addBounded {T₀ : H →ₗ.[ℂ] H} (hT₀ : IsSelfAdjoint T₀)
    {W : ℝ → H →L[ℂ] H} {W' : H →L[ℂ] H} {t₀ : ℝ} (hW_deriv : HasDerivAt W W' t₀)
    {P : ℝ → H →L[ℂ] H} {P' : H →L[ℂ] H} (hP_deriv : HasDerivAt P P' t₀)
    {e' : ℝ} (he_deriv : HasDerivAt (fun t ↦ (T₀.addBounded (W t)).groundEnergy) e' t₀)
    {Δ₀ : ℝ} (hΔ₀ : 0 < Δ₀) {R : ℝ → H →L[ℂ] H}
    (hR_eq : ∀ᶠ t in 𝓝 t₀, ∃ hWt : IsSelfAdjoint (W t),
      (T₀.addBounded (W t)).HasSpectralGapAt (isSelfAdjoint_addBounded hT₀ hWt)
        (T₀.addBounded (W t)).groundEnergy Δ₀ ∧
      P t = ((T₀.addBounded (W t)).spectralPVM (isSelfAdjoint_addBounded hT₀ hWt)).proj
        {(T₀.addBounded (W t)).groundEnergy} (measurableSet_singleton _) ∧
      R t = (T₀.addBounded (W t)).reducedResolvent (isSelfAdjoint_addBounded hT₀ hWt)
        (T₀.addBounded (W t)).groundEnergy Δ₀) :
    HasDerivAt R (-(P'.comp (R t₀)) - (R t₀).comp P' -
      (R t₀).comp ((W' - ((e' : ℝ) : ℂ) • (1 : H →L[ℂ] H)).comp (R t₀))) t₀ := by
  obtain ⟨hW₀, hgap₀, hP₀, hR₀⟩ := hR_eq.self_of_nhds
  set e := fun t ↦ (T₀.addBounded (W t)).groundEnergy
  have hR_diff : ∀ᶠ t in 𝓝 t₀, R t - R t₀ =
      (P t₀ - P t).comp (R t) + (R t₀).comp (P t₀ - P t) -
        (R t₀).comp ((W t - W t₀ - ((e t - e t₀ : ℝ) : ℂ) • (1 : H →L[ℂ] H)).comp (R t)) := by
    filter_upwards [hR_eq] with t ⟨hWt, hgt, hPt, hRt⟩
    rw [hRt, hR₀, hPt, hP₀]
    exact reducedResolvent_addBounded_sub hT₀ hWt hW₀ hΔ₀ hΔ₀ hgt hgap₀
  have hR_cont : Tendsto R (𝓝 t₀) (𝓝 (R t₀)) :=
    (continuousAt_reducedResolvent_addBounded hT₀ hW_deriv.continuousAt hP_deriv.continuousAt
      he_deriv.continuousAt hΔ₀ hR_eq).tendsto
  have h1 := (tendsto_clm_comp (hasDerivAt_iff_tendsto_slope.mp hP_deriv).neg
    (hR_cont.mono_left nhdsWithin_le_nhds)).sub
    (tendsto_clm_comp (tendsto_const_nhds (x := R t₀)) (hasDerivAt_iff_tendsto_slope.mp hP_deriv))
  have hmid : Tendsto (fun t ↦ slope W t₀ t - ((slope e t₀ t : ℝ) : ℂ) • (1 : H →L[ℂ] H))
      (𝓝[≠] t₀) (𝓝 (W' - ((e' : ℝ) : ℂ) • (1 : H →L[ℂ] H))) :=
    (hasDerivAt_iff_tendsto_slope.mp hW_deriv).sub
      (((Complex.continuous_ofReal.continuousAt.tendsto.comp
        (hasDerivAt_iff_tendsto_slope.mp he_deriv)).smul_const (1 : H →L[ℂ] H)))
  have h2 := tendsto_clm_comp (tendsto_const_nhds (x := R t₀))
    (tendsto_clm_comp hmid (hR_cont.mono_left nhdsWithin_le_nhds))
  rw [hasDerivAt_iff_tendsto_slope]
  refine (h1.sub h2).congr' ?_
  filter_upwards [hR_diff.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with
    t hdt (_ : t ≠ t₀)
  simp only [slope, vsub_eq_sub, smul_eq_mul]
  rw [hdt]
  ext x
  simp only [_root_.sub_apply, _root_.add_apply, ContinuousLinearMap.comp_apply, _root_.smul_apply,
    _root_.neg_apply, one_apply_eq_self, ← Complex.coe_smul, ContinuousLinearMap.map_sub,
    ContinuousLinearMap.map_smul, Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_sub]
  module

/-- **Continuity on an open interval of the ground-state energy and reduced resolvent** for a
boundedly perturbed family `T₀.addBounded (W t)` with a continuous ground-state branch `φ`. -/
theorem continuousOn_groundEnergy_and_reducedResolvent [Nontrivial H] {T₀ : H →ₗ.[ℂ] H}
    (hT₀ : IsSelfAdjoint T₀) {W : ℝ → H →L[ℂ] H} {U₀ : Set ℝ} (hU₀ : IsOpen U₀)
    (hW_sa : ∀ t ∈ U₀, IsSelfAdjoint (W t)) (hW_cont : ContinuousOn W U₀)
    {φ : ℝ → H} (hφ_cont : ContinuousOn φ U₀) {Δ₀ : ℝ} (hΔ₀ : 0 < Δ₀)
    (hφ_eig : ∀ t (ht : t ∈ U₀), ∃ (hd : φ t ∈ T₀.domain),
      (T₀.addBounded (W t)).IsSimpleGroundState ⟨φ t, (addBounded_domain T₀ (W t)).symm ▸ hd⟩ ∧
      (T₀.addBounded (W t)).HasSpectralGapAt (isSelfAdjoint_addBounded hT₀ (hW_sa t ht))
        (T₀.addBounded (W t)).groundEnergy (Δ₀ / 2)) :
    let e : ℝ → ℝ := fun t ↦ (T₀.addBounded (W t)).groundEnergy
    ContinuousOn e U₀ ∧ ∃ R : ℝ → H →L[ℂ] H, ContinuousOn R U₀ ∧
      ∀ t ∈ U₀, ∀ (hWt : IsSelfAdjoint (W t)),
        R t = (T₀.addBounded (W t)).reducedResolvent (isSelfAdjoint_addBounded hT₀ hWt)
          (e t) (Δ₀ / 2) := by
  classical
  intro e
  have he_cont : ContinuousOn e U₀ := fun t₁ ht₁ ↦ by
    rw [Metric.continuousWithinAt_iff]; intro ε hε
    obtain ⟨δ', hδ', hbd⟩ := Metric.continuousAt_iff.mp
      (hW_cont.continuousAt (hU₀.mem_nhds ht₁)) ε hε
    refine ⟨δ', hδ', fun {t} htU ht_dist ↦ ?_⟩
    have hWt₁ := hW_sa t₁ ht₁; have hTt₁ := isSelfAdjoint_addBounded hT₀ hWt₁
    have hlb₁ := ((hasSpectralGapAt_iff_rayleigh hTt₁ (half_pos hΔ₀)).mp (hφ_eig t₁ ht₁).2.2).1
    have heq : (T₀.addBounded (W t₁)).addBounded (W t - W t₁) = T₀.addBounded (W t) := by
      ext x <;> simp [addBounded_domain, addBounded_apply, add_assoc]
    have hdiff_le := abs_groundEnergy_addBounded_sub_le hTt₁ hlb₁ ((hW_sa t htU).sub hWt₁)
    rw [heq] at hdiff_le
    exact hdiff_le.trans_lt (by simpa [e, Real.dist_eq, dist_eq_norm] using hbd ht_dist)
  let R : ℝ → H →L[ℂ] H := fun t ↦ if ht : t ∈ U₀ then (T₀.addBounded (W t)).reducedResolvent
    (isSelfAdjoint_addBounded hT₀ (hW_sa t ht)) (e t) (Δ₀ / 2) else 0
  have hR_spec : ∀ t (ht : t ∈ U₀) (hWt : IsSelfAdjoint (W t)),
      R t = (T₀.addBounded (W t)).reducedResolvent (isSelfAdjoint_addBounded hT₀ hWt)
        (e t) (Δ₀ / 2) := fun t ht _ ↦ dite_eq_left_of_eq_true (eq_true ht)
  have hR_cont : ContinuousOn R U₀ := fun t₁ ht₁ ↦ by
    let P : ℝ → H →L[ℂ] H := fun t ↦ (innerSL ℂ (φ t)).smulRight (φ t)
    have hP_cont : ContinuousOn P U₀ :=
      (isBoundedBilinearMap_smulRight (𝕜 := ℂ) (E := H) (F := H)).continuous.comp_continuousOn
        (((innerSL ℂ).continuous.comp_continuousOn hφ_cont).prodMk hφ_cont)
    have hReq : ∀ᶠ t in 𝓝 t₁, ∃ hWt : IsSelfAdjoint (W t),
        (T₀.addBounded (W t)).HasSpectralGapAt (isSelfAdjoint_addBounded hT₀ hWt) (e t) (Δ₀ / 2) ∧
        P t = ((T₀.addBounded (W t)).spectralPVM (isSelfAdjoint_addBounded hT₀ hWt)).proj
          {e t} (measurableSet_singleton _) ∧
        R t = (T₀.addBounded (W t)).reducedResolvent (isSelfAdjoint_addBounded hT₀ hWt)
          (e t) (Δ₀ / 2) := by
      filter_upwards [hU₀.mem_nhds ht₁] with t ht
      obtain ⟨hdt, hst, hgt⟩ := hφ_eig t ht
      refine ⟨hW_sa t ht, hgt, ?_, hR_spec t ht (hW_sa t ht)⟩
      ext x; exact (((isSimpleGroundState_iff_proj_singleton
        (isSelfAdjoint_addBounded hT₀ (hW_sa t ht))
        ⟨φ t, (addBounded_domain T₀ (W t)).symm ▸ hdt⟩).mp hst).2 x).symm
    exact (continuousAt_reducedResolvent_addBounded hT₀ (hW_cont.continuousAt (hU₀.mem_nhds ht₁))
      (hP_cont.continuousAt (hU₀.mem_nhds ht₁))
      (he_cont.continuousAt (hU₀.mem_nhds ht₁)) (half_pos hΔ₀) hReq).continuousWithinAt
  exact ⟨he_cont, R, hR_cont, hR_spec⟩

end HellmannFeynman

end LinearPMap
end
