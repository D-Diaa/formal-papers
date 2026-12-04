/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.PDE.MongeAmpere.Sb.SbvpBox
public import PaperLib.Analysis.PDE.MongeAmpere.Sb.SobolevUniform
public import PaperLib.Analysis.PDE.MongeAmpere.Sb.SobolevW4s
public import PaperLib.Analysis.PDE.MongeAmpere.Sb.W4sRamp

import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Topology.Sequences
import TauCeti.Analysis.Sobolev.Wkp.Classical

/-!
# Sobolev Monge–Ampère Solution Operator `S_MA` (`W^{4,s}`, `s > n`)

Constructs the compact, sequentially continuous Monge–Ampère Dirichlet solution operator
`PaperLib.PDE.exists_S_MA_wkp_operator`: mapping any `wW ∈ W^{2,s}(Ω)` whose Hölder-continuous
representative `M_hol wW` satisfies `c_w ≤ M_hol wW ≤ C_w` (for arbitrary `0 < c_w ≤ C_w`) and
`‖wW‖ ≤ R_w` to a convex `C^{3,γ}(closure Ω)` solution `S_MA wW` (living in a fixed compact `K_MA`)
with `W^{4,s}(Ω)` representative `uW_of wW` solving `det D²u = (M_hol wW)⁻¹` on `Ω` and `u = φ` on
`frontier Ω`.
-/

public section

noncomputable section

open PaperLib.PDE (DomainCkHolderSpace IsUniformlyConvexDomainOfClass det_mongeAmpereHessian
  mongeAmpereDet mongeAmpereHessian mongeAmpereHessian_apply)
open TauCeti (HolderSpace Wkp)
open TauCeti.PDE (LocalCkHolder UniformlyEllipticOn convexOn_of_tendsto_domainCk
  existsUnique_mongeAmpere_dirichlet_c4alpha exists_domainCkHolder_of_localCkHolder
  exists_global_w4s_bounds_sb exists_inv_localCkHolder_sb
  exists_mongeAmpere_c3theta_bound_ls_succ exists_smooth_approx_wkp2_inv_sb
  exists_wkp4_of_c4_cauchy_limit_sb exists_wkp_rpow_of_bounds_sb
  localCkHolder_of_contDiffOn_succ_bound mongeAmpere_dirichlet_unique
  norm_iteratedFDeriv_sub_le tendsto_det_of_tendsto_domainCk tendsto_eval_of_tendsto_domainCk
  tendsto_of_subseq_limit_unique)
open Filter InnerProductSpace Matrix MeasureTheory Metric Set TopologicalSpace Topology
open scoped ContDiff ENNReal Gradient NNReal RealInnerProductSpace

namespace PaperLib.PDE

/-! ## Section 1: Derivative Extensions and Helper Lemmas -/

section Helpers

private lemma exists_continuousOn_fderiv1_ext {m k : ℕ} (hk : 1 ≤ k)
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ_open : IsOpen Ω) {α : ℝ≥0}
    (u : DomainCkHolderSpace k α ⟨Ω, hΩ_open⟩ ℝ) :
    ∃ D1u : EuclideanSpace ℝ (Fin (m + 1)) →
        (EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ),
      ContinuousOn D1u (closure Ω) ∧
      ∀ x ∈ Ω, D1u x = fderiv ℝ u.toAmbientFun x := by
  classical
  have hk1 : 1 < k + 1 := Nat.succ_le_succ hk
  let E := EuclideanSpace ℝ (Fin (m + 1))
  let D1u : E → (E →L[ℝ] ℝ) := fun x ↦
    if hx : x ∈ closure Ω then
      continuousMultilinearCurryFin1 ℝ E ℝ (u.iteratedFDeriv ⟨1, hk1⟩ ⟨x, hx⟩)
    else 0
  refine ⟨D1u, ?_, fun x hx ↦ ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have hcont : Continuous (fun z : closure Ω ↦
        continuousMultilinearCurryFin1 ℝ E ℝ (u.iteratedFDeriv ⟨1, hk1⟩ z)) :=
      (continuousMultilinearCurryFin1 ℝ E ℝ).continuous.comp
        (u.iteratedFDeriv ⟨1, hk1⟩).continuous
    refine hcont.congr fun z ↦ ?_
    change continuousMultilinearCurryFin1 ℝ E ℝ (u.iteratedFDeriv ⟨1, hk1⟩ z) = D1u z.1
    cases z with
    | mk x hx => simp only [D1u, hx, ↓reduceDIte]
  · simp only [D1u, subset_closure hx, ↓reduceDIte]
    have h1 : u.iteratedFDeriv ⟨1, hk1⟩ ⟨x, subset_closure hx⟩ =
        iteratedFDeriv ℝ 1 u.toAmbientFun x :=
      (u.iteratedFDeriv_toAmbientFun_eq ⟨1, hk1⟩ hx).symm
    rw [h1]
    ext v
    simp only [continuousMultilinearCurryFin1_apply, iteratedFDeriv_one_apply]
    congr 1

private lemma exists_continuousOn_fderiv2_ext {m k : ℕ} (hk : 2 ≤ k)
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ_open : IsOpen Ω) {α : ℝ≥0}
    (u : DomainCkHolderSpace k α ⟨Ω, hΩ_open⟩ ℝ) :
    ∃ D2u : EuclideanSpace ℝ (Fin (m + 1)) →
        (EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ),
      ContinuousOn D2u (closure Ω) ∧
      ∀ x ∈ Ω, D2u x = fderiv ℝ (fderiv ℝ u.toAmbientFun) x := by
  classical
  have hk2 : 2 < k + 1 := Nat.succ_le_succ hk
  let E := EuclideanSpace ℝ (Fin (m + 1))
  let e1 : (E [×1]→L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) :=
    (continuousMultilinearCurryFin1 ℝ E ℝ).toLinearIsometry.toContinuousLinearMap
  let e0 : (E [×2]→L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] E [×1]→L[ℝ] ℝ) :=
    (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 2 ↦ E)
      ℝ).toLinearIsometry.toContinuousLinearMap
  let e2 : (E [×2]→L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ E (E [×1]→L[ℝ] ℝ) (E →L[ℝ] ℝ) e1).comp e0
  let D2u : E → (E →L[ℝ] E →L[ℝ] ℝ) := fun x ↦
    if hx : x ∈ closure Ω then e2 (u.iteratedFDeriv ⟨2, hk2⟩ ⟨x, hx⟩) else 0
  refine ⟨D2u, ?_, fun x hx ↦ ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    refine (e2.continuous.comp (u.iteratedFDeriv ⟨2, hk2⟩).continuous).congr fun z ↦ ?_
    change e2 (u.iteratedFDeriv ⟨2, hk2⟩ z) = D2u z.1
    cases z with
    | mk x hx =>
      have hx' : x ∈ closure Ω := hx
      simp only [D2u, hx', ↓reduceDIte]
  · simp only [D2u, subset_closure hx, ↓reduceDIte]
    have h2 : u.iteratedFDeriv ⟨2, hk2⟩ ⟨x, subset_closure hx⟩ =
        iteratedFDeriv ℝ 2 u.toAmbientFun x :=
      (u.iteratedFDeriv_toAmbientFun_eq ⟨2, hk2⟩ hx).symm
    rw [h2]
    ext v w
    change (iteratedFDeriv ℝ 2 u.toAmbientFun x) (Fin.cons v (Fin.snoc 0 w)) =
      fderiv ℝ (fderiv ℝ u.toAmbientFun) x v w
    simp [iteratedFDeriv_two_apply]

private lemma inv_fderiv_sub_norm_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {c B : ℝ} (hc : 0 < c) (_hB : 0 ≤ B) {w₁ w₂ : ℝ} {g₁ g₂ : E}
    (hw₁ : c ≤ w₁) (hw₂ : c ≤ w₂) (hg₁ : ‖g₁‖ ≤ B)
    (dw dg : ℝ) (hdw : |w₁ - w₂| ≤ dw) (hdg : ‖g₁ - g₂‖ ≤ dg) :
    ‖(-(w₁⁻¹ ^ 2) • innerSL ℝ g₁) - (-(w₂⁻¹ ^ 2) • innerSL ℝ g₂)‖ ≤
      c⁻¹ ^ 2 * dg + (2 * c⁻¹ ^ 3 * B) * dw := by
  have hw₁_pos : 0 < w₁ := hc.trans_le hw₁
  have hw₂_pos : 0 < w₂ := hc.trans_le hw₂
  have hinv_diff : |w₁⁻¹ ^ 2 - w₂⁻¹ ^ 2| ≤ 2 * c⁻¹ ^ 3 * dw := by
    have heq :
        w₁⁻¹ ^ 2 - w₂⁻¹ ^ 2 = (w₂ - w₁) * (w₁ + w₂) / (w₁ ^ 2 * w₂ ^ 2) := by
      field_simp [hw₁_pos.ne', hw₂_pos.ne']; ring
    have hden_pos : 0 < w₁ ^ 2 * w₂ ^ 2 := mul_pos (pow_pos hw₁_pos 2) (pow_pos hw₂_pos 2)
    rw [heq, abs_div, abs_mul, abs_of_pos hden_pos, abs_sub_comm]
    have hsum : |w₁ + w₂| = w₁ + w₂ := abs_of_pos (add_pos hw₁_pos hw₂_pos)
    rw [hsum]
    have hfrac : (w₁ + w₂) / (w₁ ^ 2 * w₂ ^ 2) ≤ 2 * c⁻¹ ^ 3 := by
      have h1inv : w₁⁻¹ ≤ c⁻¹ := inv_anti₀ hc hw₁
      have h2inv : w₂⁻¹ ≤ c⁻¹ := inv_anti₀ hc hw₂
      have h1inv2 : w₁⁻¹ ^ 2 ≤ c⁻¹ ^ 2 :=
        pow_le_pow_left₀ (inv_nonneg.2 hw₁_pos.le) h1inv 2
      have h2inv2 : w₂⁻¹ ^ 2 ≤ c⁻¹ ^ 2 :=
        pow_le_pow_left₀ (inv_nonneg.2 hw₂_pos.le) h2inv 2
      have h1 : w₁ / (w₁ ^ 2 * w₂ ^ 2) ≤ c⁻¹ ^ 3 := by
        rw [show w₁ / (w₁ ^ 2 * w₂ ^ 2) = w₁⁻¹ * w₂⁻¹ ^ 2 by
          field_simp [hw₁_pos.ne', hw₂_pos.ne']]
        rw [show c⁻¹ ^ 3 = c⁻¹ * c⁻¹ ^ 2 by ring]
        exact mul_le_mul h1inv h2inv2 (pow_nonneg (inv_nonneg.2 hw₂_pos.le) 2)
          (inv_nonneg.2 hc.le)
      have h2 : w₂ / (w₁ ^ 2 * w₂ ^ 2) ≤ c⁻¹ ^ 3 := by
        rw [show w₂ / (w₁ ^ 2 * w₂ ^ 2) = w₁⁻¹ ^ 2 * w₂⁻¹ by
          field_simp [hw₁_pos.ne', hw₂_pos.ne']]
        rw [show c⁻¹ ^ 3 = c⁻¹ ^ 2 * c⁻¹ by ring]
        exact mul_le_mul h1inv2 h2inv (inv_nonneg.2 hw₂_pos.le)
          (pow_nonneg (inv_nonneg.2 hc.le) 2)
      rw [add_div]; linarith
    calc |w₁ - w₂| * (w₁ + w₂) / (w₁ ^ 2 * w₂ ^ 2)
        = |w₁ - w₂| * ((w₁ + w₂) / (w₁ ^ 2 * w₂ ^ 2)) := by ring
      _ ≤ dw * (2 * c⁻¹ ^ 3) :=
          mul_le_mul hdw hfrac (div_nonneg (add_pos hw₁_pos hw₂_pos).le (by positivity))
            (by linarith [abs_nonneg (w₁ - w₂)])
      _ = 2 * c⁻¹ ^ 3 * dw := by ring
  have hsplit : (-(w₁⁻¹ ^ 2) • innerSL ℝ g₁) - (-(w₂⁻¹ ^ 2) • innerSL ℝ g₂) =
      (-(w₂⁻¹ ^ 2)) • innerSL ℝ (g₁ - g₂) -
        (w₁⁻¹ ^ 2 - w₂⁻¹ ^ 2) • innerSL ℝ g₁ := by
    ext v
    simp only [sub_apply, smul_apply, smul_eq_mul, innerSL_apply_apply, inner_sub_left]
    ring
  rw [hsplit]
  have hinner_le : ∀ z : E, ‖innerSL ℝ z‖ ≤ ‖z‖ := fun z ↦
    ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg z) fun y ↦ by
      simpa only [innerSL_apply_apply, Real.norm_eq_abs] using abs_real_inner_le_norm z y
  have ht1 : ‖(-(w₂⁻¹ ^ 2)) • innerSL ℝ (g₁ - g₂)‖ ≤ c⁻¹ ^ 2 * dg := by
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_pow, abs_of_nonneg (inv_nonneg.2 hw₂_pos.le)]
    have h2 : w₂⁻¹ ^ 2 ≤ c⁻¹ ^ 2 :=
      pow_le_pow_left₀ (inv_nonneg.2 hw₂_pos.le) (inv_anti₀ hc hw₂) 2
    exact mul_le_mul h2 ((hinner_le (g₁ - g₂)).trans hdg) (norm_nonneg _) (by positivity)
  have ht2 :
      ‖(w₁⁻¹ ^ 2 - w₂⁻¹ ^ 2) • innerSL ℝ g₁‖ ≤ (2 * c⁻¹ ^ 3 * B) * dw := by
    rw [norm_smul, Real.norm_eq_abs]
    calc |w₁⁻¹ ^ 2 - w₂⁻¹ ^ 2| * ‖innerSL ℝ g₁‖
        ≤ (2 * c⁻¹ ^ 3 * dw) * B :=
          mul_le_mul hinv_diff ((hinner_le g₁).trans hg₁) (norm_nonneg _)
            (mul_nonneg (by positivity) ((abs_nonneg _).trans hdw))
      _ = (2 * c⁻¹ ^ 3 * B) * dw := by ring
  exact (norm_sub_le _ _).trans (add_le_add ht1 ht2)

private lemma domainCk2_of_smooth_inv {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ_open : IsOpen Ω)
    (hΩ_conv : Convex ℝ Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    {θ : ℝ≥0} (hθ : 0 < θ) (hθ1 : θ < 1)
    {w : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} (hw : ContDiff ℝ ∞ w)
    {c_lo : ℝ} (hc_lo : 0 < c_lo) (hw_low : ∀ x ∈ closure Ω, c_lo ≤ w x) :
    ∃ g : DomainCkHolderSpace 2 θ ⟨Ω, hΩ_open⟩ ℝ,
      ∀ x (hx : x ∈ Ω), g ⟨x, subset_closure hx⟩ = (w x)⁻¹ := by
  let U : Set (EuclideanSpace ℝ (Fin (m + 1))) := {x | c_lo / 2 < w x}
  have hU_open : IsOpen U := isOpen_lt continuous_const hw.continuous
  have hcl_sub : closure Ω ⊆ U := fun x hx ↦ by
    change c_lo / 2 < w x; linarith [hw_low x hx]
  have hginv_cdU : ContDiffOn ℝ 3 (fun x ↦ (w x)⁻¹) U :=
    ((hw.of_le (by simp : (3 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).contDiffOn).inv
      fun x (hx : c_lo / 2 < w x) ↦ by linarith
  have hginv_cdΩ : ContDiffOn ℝ 3 (fun x ↦ (w x)⁻¹) Ω :=
    hginv_cdU.mono (subset_closure.trans hcl_sub)
  have hcl_cpt : IsCompact (closure Ω) := hΩ_bdd.isCompact_closure
  have hbm : ∀ i : Fin 4, ∃ B : ℝ,
      ∀ x ∈ Ω, ‖iteratedFDeriv ℝ i.1 (fun y ↦ (w y)⁻¹) x‖ ≤ B := fun i ↦ by
    have hc : ContinuousOn (fun x ↦ ‖iteratedFDeriv ℝ i.1 (fun y ↦ (w y)⁻¹) x‖) U :=
      (ContinuousOn.continuousOn_iteratedFDeriv hginv_cdU hU_open (by
        exact_mod_cast (Fin.is_lt i |> Nat.lt_succ_iff.mp : i.1 ≤ 3))).norm
    rcases (closure Ω).eq_empty_or_nonempty with h_emp | hne
    · refine ⟨0, fun x hx ↦ False.elim (by
        have : x ∈ closure Ω := subset_closure hx; rwa [h_emp] at this)⟩
    · obtain ⟨y₀, -, hy₀⟩ := hcl_cpt.exists_isMaxOn hne (hc.mono hcl_sub)
      exact ⟨‖iteratedFDeriv ℝ i.1 (fun y ↦ (w y)⁻¹) y₀‖,
        fun x hx ↦ hy₀ (subset_closure hx)⟩
  choose Bm hBm using hbm
  let B : ℝ := max 0 (Finset.univ.sup' Finset.univ_nonempty fun i : Fin 4 ↦ Bm i)
  have hB : ∀ r ≤ 3, ∀ x ∈ Ω,
      ‖iteratedFDeriv ℝ r (fun y ↦ (w y)⁻¹) x‖ ≤ B := fun r hr x hx ↦
    (hBm ⟨r, Nat.lt_succ_of_le hr⟩ x hx).trans
      ((Finset.le_sup' (f := fun i : Fin 4 ↦ Bm i)
        (Finset.mem_univ ⟨r, Nat.lt_succ_of_le hr⟩)).trans (le_max_right _ _))
  have hloc := localCkHolder_of_contDiffOn_succ_bound (k := 2) (γ := θ) (B := B.toNNReal)
    hΩ_open hΩ_conv hΩ_bdd hθ1.le hginv_cdΩ fun r hr x hx ↦
      (hB r hr x hx).trans (Real.le_coe_toNNReal B)
  obtain ⟨g, hg_eq, -⟩ := exists_domainCkHolder_of_localCkHolder hΩ_open hΩ_conv hθ hloc
  exact ⟨g, hg_eq⟩

private lemma lpNorm_sub_le_wkp2 {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩo : IsOpen Ω)
    {s : ℝ≥0∞} [Fact (1 ≤ s)]
    {g₁ g₂ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hg₁ : ContDiffOn ℝ 2 g₁ Ω) (hg₂ : ContDiffOn ℝ 2 g₂ Ω)
    {gW₁ gW₂ : Wkp volume ⟨Ω, hΩo⟩ s 2}
    (h1 : (Wkp.value 2 gW₁ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
      =ᵐ[volume.restrict Ω] g₁)
    (h2 : (Wkp.value 2 gW₂ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
      =ᵐ[volume.restrict Ω] g₂) :
    eLpNorm (iteratedFDeriv ℝ 2 (g₁ - g₂)) s (volume.restrict Ω) ≤
      ENNReal.ofReal ‖gW₁ - gW₂‖ := by
  have hsub_ae : (Wkp.value 2 (gW₁ - gW₂) :
      EuclideanSpace ℝ (Fin (m + 1)) → ℝ) =ᵐ[volume.restrict Ω] g₁ - g₂ := by
    have hval_sub : Wkp.value 2 (gW₁ - gW₂) = Wkp.value 2 gW₁ - Wkp.value 2 gW₂ := by
      rw [← Wkp.valueL_apply (mu := volume) (Omega := ⟨Ω, hΩo⟩) (p := s) 2, map_sub,
        Wkp.valueL_apply, Wkp.valueL_apply]
    rw [hval_sub]
    filter_upwards [Lp.coeFn_sub (Wkp.value 2 gW₁) (Wkp.value 2 gW₂), h1, h2]
      with x hxs hx1 hx2
    rw [hxs, Pi.sub_apply, hx1, hx2, Pi.sub_apply]
  have hmem :=
    Wkp.memLp_iteratedFDeriv_of_contDiffOn 2 (gW₁ - gW₂) (hg₁.sub hg₂) hsub_ae 2 le_rfl
  have hlp :=
    Wkp.lpNorm_iteratedFDeriv_le_of_contDiffOn 2 (gW₁ - gW₂) (hg₁.sub hg₂) hsub_ae 2 le_rfl
  have hcoe : ENNReal.ofReal (lpNorm (iteratedFDeriv ℝ 2 (g₁ - g₂)) s (volume.restrict Ω)) =
      eLpNorm (iteratedFDeriv ℝ 2 (g₁ - g₂)) s (volume.restrict Ω) :=
    ENNReal.ofReal_toReal hmem.eLpNorm_lt_top.ne
  rw [← hcoe]
  exact ENNReal.ofReal_le_ofReal hlp

private lemma lp_norm_le_of_eLpNorm_le_ofReal {α : Type*} {m : MeasurableSpace α}
    {μ : Measure α} {p : ℝ≥0∞} {f : α → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hf : MemLp f p μ) (hle : eLpNorm f p μ ≤ ENNReal.ofReal K) :
    ‖hf.toLp f‖ ≤ K := by
  rw [Lp.norm_def, eLpNorm_congr_ae hf.coeFn_toLp]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq (ENNReal.toReal_ofReal hK)

end Helpers

/-! ## Section 2: Monge–Ampère Solution Operator `S_MA` in `W^{4,s}(Ω)` -/

section SMAOperator

/-- Existence, compact range, and sequential continuity of the `W^{4,s}` / `C^{3,γ}`
Monge–Ampère Dirichlet solution operator `S_MA` mapping `wW ∈ W^{2,s}(Ω)` (with
Hölder-continuous representative `M_hol wW` bounded in `[c_w, C_w] ⊂ (0, ∞)` and `‖wW‖ ≤ R_w`) to
a convex `C^{3,γ}(closure Ω)` solution of `det D²u = (M_hol wW)⁻¹` on `Ω` with `u = φ` on
`frontier Ω`. -/
theorem exists_S_MA_wkp_operator {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ : IsUniformlyConvexDomainOfClass 5 Ω)
    {s : ℝ≥0∞} [Fact (1 ≤ s)] (hs : ((m + 1 : ℕ) : ℝ≥0∞) < s) (hs_top : s ≠ ⊤)
    {φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} {Mφ c_w C_w R_w : ℝ}
    (hMφ : 0 ≤ Mφ) (hcw : 0 < c_w) (hcC : c_w ≤ C_w) (hRw_nn : 0 ≤ R_w)
    (hφ_cont : ContinuousOn φ (closure Ω)) (hφ_cd : ContDiffOn ℝ 5 φ Ω)
    (hφ_bdd : ∀ j ≤ 5, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ j φ x‖ ≤ Mφ)
    {α : ℝ≥0}
    (M_hol : Wkp volume ⟨Ω, hΩ.isOpen⟩ s 2 →L[ℝ] HolderSpace α (closure Ω) ℝ)
    (hMhol_ae : ∀ wW, ∀ᵐ x ∂volume, ∀ hx : x ∈ Ω,
      M_hol wW ⟨x, subset_closure hx⟩ = Wkp.value 2 wW x) :
    ∃ (θ γ : ℝ≥0) (K_MA : Set (DomainCkHolderSpace 3 γ ⟨Ω, hΩ.isOpen⟩ ℝ))
      (S_MA : Wkp volume ⟨Ω, hΩ.isOpen⟩ s 2 →
        DomainCkHolderSpace 3 γ ⟨Ω, hΩ.isOpen⟩ ℝ)
      (uW_of : Wkp volume ⟨Ω, hΩ.isOpen⟩ s 2 → Wkp volume ⟨Ω, hΩ.isOpen⟩ s 4),
      0 < γ ∧ γ < θ ∧ θ < 1 ∧ IsCompact K_MA ∧
      (∀ wW : Wkp volume ⟨Ω, hΩ.isOpen⟩ s 2, ‖wW‖ ≤ R_w →
        (∀ z : closure Ω, c_w ≤ M_hol wW z ∧ M_hol wW z ≤ C_w) →
        S_MA wW ∈ K_MA ∧ ConvexOn ℝ Ω (S_MA wW).toAmbientFun ∧
        (∀ z (hz : z ∈ frontier Ω), S_MA wW ⟨z, frontier_subset_closure hz⟩ = φ z) ∧
        (∀ x (hx : x ∈ Ω),
          mongeAmpereDet (S_MA wW).toAmbientFun x =
            (M_hol wW ⟨x, subset_closure hx⟩)⁻¹) ∧
        (Wkp.value 4 (uW_of wW) : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) =ᵐ[volume.restrict Ω]
          (S_MA wW).toAmbientFun) ∧
      (∀ {wW_seq : ℕ → Wkp volume ⟨Ω, hΩ.isOpen⟩ s 2}
          {wW : Wkp volume ⟨Ω, hΩ.isOpen⟩ s 2},
        (∀ k, ‖wW_seq k‖ ≤ R_w ∧
          ∀ z : closure Ω, c_w ≤ M_hol (wW_seq k) z ∧ M_hol (wW_seq k) z ≤ C_w) →
        ‖wW‖ ≤ R_w →
        (∀ z : closure Ω, c_w ≤ M_hol wW z ∧ M_hol wW z ≤ C_w) →
        Tendsto wW_seq atTop (𝓝 wW) →
        Tendsto (fun k ↦ S_MA (wW_seq k)) atTop (𝓝 (S_MA wW))) := by
  have hCw_pos : 0 < C_w := hcw.trans_le hcC
  let c_g : ℝ := 1 / (2 * C_w)
  let C_g : ℝ := 2 / c_w
  have hc_g : 0 < c_g := by positivity
  have hcCg : c_g ≤ C_g := by
    dsimp only [c_g, C_g]
    rw [div_le_div_iff₀ (by positivity) hcw]
    nlinarith
  obtain ⟨αM, B_g, K_g1, hαM, hαM1, hinv_hol⟩ :=
    exists_inv_localCkHolder_sb (Nat.succ_pos m) hΩ.isOpen hΩ.isBounded hΩ.convex hs hs_top
      (c_w := c_w / 2) (C_w := 2 * C_w) (R_w := R_w + 1) (half_pos hcw) (by linarith)
      (by positivity)
  obtain ⟨C_rpow, hCrpow_pos, hrpow⟩ :=
    exists_wkp_rpow_of_bounds_sb (Nat.succ_pos m) hΩ.isOpen hΩ.isBounded hΩ.convex hs hs_top
      (c_w := c_w / 2) (M_w := 2 * C_w) (half_pos hcw) (-1 : ℝ)
  let K_g2s : ℝ := C_rpow * (1 + (R_w + 1) + (R_w + 1) ^ 2)
  have hKg2s_nn : 0 ≤ K_g2s := by positivity
  obtain ⟨θ, M₃, lam_H, Lam_H, hθ, hθα, hθ1, hM₃, hlamH, hLamH, hC3θ⟩ :=
    exists_mongeAmpere_c3theta_bound_ls_succ hΩ hs hs_top hαM hαM1 hc_g hcCg hKg2s_nn hMφ
  let γ : ℝ≥0 := θ / 2
  have hγ : 0 < γ := half_pos hθ
  have hγθ : γ < θ := NNReal.half_lt_self hθ.ne'
  have hγ1 : γ < 1 := hγθ.trans hθ1
  let incl_3θ_3γ : DomainCkHolderSpace 3 θ ⟨Ω, hΩ.isOpen⟩ ℝ →L[ℝ]
      DomainCkHolderSpace 3 γ ⟨Ω, hΩ.isOpen⟩ ℝ :=
    DomainCkHolderSpace.inclusionExponentL hΩ.isBounded hγθ.le
  let incl_3θ_2θ : DomainCkHolderSpace 3 θ ⟨Ω, hΩ.isOpen⟩ ℝ →L[ℝ]
      DomainCkHolderSpace 2 θ ⟨Ω, hΩ.isOpen⟩ ℝ :=
    DomainCkHolderSpace.inclusionOrderL (k := 2) hΩ.isBounded hΩ.convex hθ1.le
  let K2 : ℝ := ‖incl_3θ_2θ‖ * M₃
  have hK2_nn : 0 ≤ K2 := mul_nonneg (norm_nonneg _) hM₃.le
  have hcpt_3θ_3γ : IsCompactOperator
      (incl_3θ_3γ : DomainCkHolderSpace 3 θ ⟨Ω, hΩ.isOpen⟩ ℝ →ₗ[ℝ]
        DomainCkHolderSpace 3 γ ⟨Ω, hΩ.isOpen⟩ ℝ) :=
    DomainCkHolderSpace.isCompactOperator_inclusionExponentL hΩ.isBounded hΩ.convex hγθ
  let K_MA : Set (DomainCkHolderSpace 3 γ ⟨Ω, hΩ.isOpen⟩ ℝ) :=
    closure ((incl_3θ_3γ : DomainCkHolderSpace 3 θ ⟨Ω, hΩ.isOpen⟩ ℝ →ₗ[ℝ]
      DomainCkHolderSpace 3 γ ⟨Ω, hΩ.isOpen⟩ ℝ) '' closedBall 0 M₃)
  have hKMA_cpt : IsCompact K_MA := hcpt_3θ_3γ.isCompact_closure_image_closedBall M₃
  obtain ⟨C_unif, C_diff, hCunif_nn, hCdiff_nn, -, hW4s_diff⟩ :=
    exists_global_w4s_bounds_sb hΩ hs hs_top hθ hlamH hLamH (le_max_left 1 M₃) hK2_nn hMφ
      hc_g hcCg (NNReal.coe_nonneg B_g) hKg2s_nn hφ_cont (hφ_cd.of_le (by norm_num))
      fun k hk x hx ↦ hφ_bdd k (by omega) x hx
  have hMA_of : ∀ wW : Wkp volume ⟨Ω, hΩ.isOpen⟩ s 2, ‖wW‖ ≤ R_w →
      (∀ z : closure Ω, c_w ≤ M_hol wW z ∧ M_hol wW z ≤ C_w) →
      ∃ (v : DomainCkHolderSpace 3 γ ⟨Ω, hΩ.isOpen⟩ ℝ)
        (uW : Wkp volume ⟨Ω, hΩ.isOpen⟩ s 4),
        v ∈ K_MA ∧ ConvexOn ℝ Ω v.toAmbientFun ∧
        (∀ z (hz : z ∈ frontier Ω), v ⟨z, frontier_subset_closure hz⟩ = φ z) ∧
        (∀ x (hx : x ∈ Ω),
          mongeAmpereDet v.toAmbientFun x = (M_hol wW ⟨x, subset_closure hx⟩)⁻¹) ∧
        (Wkp.value 4 uW : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) =ᵐ[volume.restrict Ω]
          v.toAmbientFun := by
    intro wW hwW_norm hwW_bnd
    let w : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun x ↦
      Function.extend Subtype.val (fun y : closure Ω ↦ M_hol wW y) (fun _ ↦ 0) x
    have hw_eq : ∀ x (hx : x ∈ closure Ω), w x = M_hol wW ⟨x, hx⟩ := fun x hx ↦
      Subtype.val_injective.extend_apply
        (fun y : closure Ω ↦ M_hol wW y) (fun _ ↦ 0) ⟨x, hx⟩
    have hw_cont : ContinuousOn w (closure Ω) := by
      rw [continuousOn_iff_continuous_domRestrict]
      exact (M_hol wW).continuous.congr fun z ↦ (hw_eq z.1 z.2).symm
    have hw_bnd : ∀ x ∈ closure Ω, c_w ≤ w x ∧ w x ≤ C_w := fun x hx ↦ by
      rw [hw_eq x hx]; exact hwW_bnd ⟨x, hx⟩
    have hw_ae :
        (Wkp.value 2 wW : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) =ᵐ[volume.restrict Ω] w :=
      (ae_restrict_iff' hΩ.isOpen.measurableSet).2 ((hMhol_ae wW).mono fun x hx hxΩ ↦
        (hx hxΩ).symm.trans (hw_eq x (subset_closure hxΩ)).symm)
    obtain ⟨Dw, gW_lim, w_k_raw, wW_k_raw, gW_k_raw, B₁, hB₁, -, -, -, hw_cd, hinv_cd,
        hwW_val, hgW_val, hwk_bnd, hginv_bnd, hwk_c1, hwW_tend, hgW_tend, hwk_unif⟩ :=
      exists_smooth_approx_wkp2_inv_sb (Nat.succ_pos m) hΩ.isOpen hΩ.isBounded hΩ.convex
        hs hs_top hcw hcC wW hw_cont hw_bnd hw_ae
    obtain ⟨K₀, hK₀⟩ := Metric.tendsto_atTop.1 hwW_tend 1 one_pos
    let w_k : ℕ → EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun k ↦ w_k_raw (k + K₀)
    let wW_k : ℕ → Wkp volume ⟨Ω, hΩ.isOpen⟩ s 2 := fun k ↦ wW_k_raw (k + K₀)
    let gW_k : ℕ → Wkp volume ⟨Ω, hΩ.isOpen⟩ s 2 := fun k ↦ gW_k_raw (k + K₀)
    let g_k : ℕ → EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun k x ↦ (w_k k x)⁻¹
    have hwW_k_norm : ∀ k, ‖wW_k k‖ ≤ R_w + 1 := fun k ↦ by
      have hd : ‖wW_k k - wW‖ < 1 := by
        simpa [dist_zero_right, dist_eq_norm, wW_k] using hK₀ (k + K₀) (Nat.le_add_left K₀ k)
      have htri := norm_add_le (wW_k k - wW) wW
      simp only [sub_add_cancel] at htri
      linarith
    have hg_bounds : ∀ k, ∀ x ∈ Ω, c_g ≤ g_k k x ∧ g_k k x ≤ C_g := fun k x hx ↦
      hginv_bnd (k + K₀) x (subset_closure hx)
    have hg_hol : ∀ k, LocalCkHolder 1 αM B_g K_g1 (g_k k) Ω := fun k ↦
      hinv_hol (wW_k k) (w_k k) (hw_cd (k + K₀)) (hwW_k_norm k) (hwk_bnd (k + K₀))
        (hwW_val (k + K₀))
    have hg_elp : ∀ k, MemLp (iteratedFDeriv ℝ 2 (g_k k)) s (volume.restrict Ω) ∧
        eLpNorm (iteratedFDeriv ℝ 2 (g_k k)) s (volume.restrict Ω) ≤ ENNReal.ofReal K_g2s := by
      intro k
      have hcd2 : ContDiffOn ℝ 2 (g_k k) Ω := (hinv_cd (k + K₀)).of_le (by norm_num)
      have hmem2 : MemLp (iteratedFDeriv ℝ 2 (g_k k)) s (volume.restrict Ω) :=
        Wkp.memLp_iteratedFDeriv_of_contDiffOn 2 (gW_k k) hcd2 (hgW_val (k + K₀)) 2 le_rfl
      refine ⟨hmem2, ?_⟩
      obtain ⟨gW_b, hgW_b_ae, hgW_b_norm⟩ := hrpow (wW_k k) (w := w_k k)
        (hw_cd (k + K₀)).continuous.continuousOn
        (fun x hx ↦ hwk_bnd (k + K₀) x (subset_closure hx)) (hwW_val (k + K₀))
      have heq_wkp : gW_k k = gW_b := Wkp.ext 2 (Lp.ext (by
        filter_upwards [hgW_val (k + K₀), hgW_b_ae] with x hx1 hx2
        rw [hx1, hx2, Real.rpow_neg_one]))
      have hnorm_le : ‖gW_k k‖ ≤ K_g2s := by
        rw [heq_wkp]
        refine hgW_b_norm.trans (mul_le_mul_of_nonneg_left ?_ hCrpow_pos.le)
        have hn := hwW_k_norm k
        have hnn : 0 ≤ ‖wW_k k‖ := norm_nonneg _
        nlinarith
      have hlp := Wkp.lpNorm_iteratedFDeriv_le_of_contDiffOn 2 (gW_k k) hcd2
        (hgW_val (k + K₀)) 2 le_rfl
      have hcoe :
          ENNReal.ofReal (lpNorm (iteratedFDeriv ℝ 2 (g_k k)) s (volume.restrict Ω)) =
            eLpNorm (iteratedFDeriv ℝ 2 (g_k k)) s (volume.restrict Ω) :=
        ENNReal.ofReal_toReal hmem2.eLpNorm_lt_top.ne
      rw [← hcoe]
      exact ENNReal.ofReal_le_ofReal (hlp.trans hnorm_le)
    have hex_u : ∀ k, ∃ u_k : DomainCkHolderSpace 4 θ ⟨Ω, hΩ.isOpen⟩ ℝ,
        ConvexOn ℝ Ω u_k.toAmbientFun ∧
        (∀ z (hz : z ∈ frontier Ω), u_k ⟨z, frontier_subset_closure hz⟩ = φ z) ∧
        (∀ x (hx : x ∈ Ω), mongeAmpereDet u_k.toAmbientFun x = g_k k x) := fun k ↦ by
      obtain ⟨g_dom, hg_dom⟩ :=
        domainCk2_of_smooth_inv hΩ.isOpen hΩ.convex hΩ.isBounded hθ
          hθ1 (hw_cd (k + K₀)) (half_pos hcw) (fun x hx ↦ (hwk_bnd (k + K₀) x hx).1)
      obtain ⟨u_k, ⟨hc, hb, hd⟩, -⟩ :=
        existsUnique_mongeAmpere_dirichlet_c4alpha hΩ hθ hθ1 hMφ
          hφ_cont hφ_cd hφ_bdd g_dom hc_g fun x hx ↦ by
            rw [hg_dom x hx]; exact (hg_bounds k x hx).1
      refine ⟨u_k, hc, hb, fun x hx ↦ ?_⟩
      rw [hd x hx, hg_dom x hx]
    choose u_k hu_conv hu_bdry hu_det using hex_u
    have hu_c3θ : ∀ k, UniformlyEllipticOn Ω (mongeAmpereHessian (u_k k).toAmbientFun)
        lam_H Lam_H ∧
        ∃ u₃ : DomainCkHolderSpace 3 θ ⟨Ω, hΩ.isOpen⟩ ℝ,
          (∀ x (hx : x ∈ closure Ω),
            u₃ ⟨x, hx⟩ = (u_k k).toAmbientFun x) ∧ ‖u₃‖ ≤ M₃ := by
      intro k
      obtain ⟨D1u, hD1u_c, hD1u_eq⟩ :=
        exists_continuousOn_fderiv1_ext (by omega : 1 ≤ 4) hΩ.isOpen (u_k k)
      obtain ⟨D2u, hD2u_c, hD2u_eq⟩ :=
        exists_continuousOn_fderiv2_ext (by omega : 2 ≤ 4) hΩ.isOpen (u_k k)
      exact hC3θ (u_k k).continuousOn_closure (u_k k).contDiffOn (hu_conv k)
        hD1u_c hD1u_eq hD2u_c hD2u_eq ((hinv_cd (k + K₀)).of_le (by norm_num))
        (hg_hol k) (hg_bounds k) (hu_det k) (hg_elp k).1 (hg_elp k).2
        hφ_cont hφ_cd hφ_bdd fun z hz ↦ by
          rw [(u_k k).toAmbientFun_of_mem (frontier_subset_closure hz),
            DomainCkHolderSpace.toFun_eq_coe, hu_bdry k z hz]
    choose hu_ell hex_u₃ using hu_c3θ
    choose u₃_k hu₃_eq hu₃_norm using hex_u₃
    have hincl_mem : ∀ k, incl_3θ_3γ (u₃_k k) ∈ K_MA := fun k ↦
      subset_closure
        ⟨u₃_k k, by simpa [mem_closedBall, dist_zero_right] using hu₃_norm k, rfl⟩
    have hincl_ev : ∀ k, ∀ x ∈ Ω,
        (incl_3θ_3γ (u₃_k k)).toAmbientFun =ᶠ[𝓝 x] (u_k k).toAmbientFun := fun k x hx ↦
      Filter.eventually_of_mem (hΩ.isOpen.mem_nhds hx) fun y hy ↦ by
        rw [(incl_3θ_3γ (u₃_k k)).toAmbientFun_of_mem (subset_closure hy),
          DomainCkHolderSpace.toFun_eq_coe,
          DomainCkHolderSpace.inclusionExponentL_apply hΩ.isBounded hγθ.le (u₃_k k)
            ⟨y, subset_closure hy⟩,
          hu₃_eq k y (subset_closure hy)]
    have hprop : ∀ {p : DomainCkHolderSpace 3 γ ⟨Ω, hΩ.isOpen⟩ ℝ} {σ : ℕ → ℕ},
        StrictMono σ → Tendsto (fun k ↦ incl_3θ_3γ (u₃_k (σ k))) atTop (𝓝 p) →
        ConvexOn ℝ Ω p.toAmbientFun ∧
        (∀ z (hz : z ∈ frontier Ω), p ⟨z, frontier_subset_closure hz⟩ = φ z) ∧
        (∀ x (hx : x ∈ Ω), mongeAmpereDet p.toAmbientFun x = (w x)⁻¹) := by
      intro p σ hσ hp_lim
      have hconv_k : ∀ k, ConvexOn ℝ Ω (incl_3θ_3γ (u₃_k k)).toAmbientFun := fun k ↦
        (hu_conv k).congr fun x hx ↦ ((hincl_ev k x hx).self_of_nhds).symm
      have hp_conv : ConvexOn ℝ Ω p.toAmbientFun :=
        convexOn_of_tendsto_domainCk hΩ.isOpen hΩ.convex hp_lim fun k ↦ hconv_k (σ k)
      have hp_bdry :
          ∀ z (hz : z ∈ frontier Ω), p ⟨z, frontier_subset_closure hz⟩ = φ z := by
        intro z hz
        have h1 := tendsto_eval_of_tendsto_domainCk hΩ.isOpen hp_lim
          ⟨z, frontier_subset_closure hz⟩
        have hconst : (fun k ↦ incl_3θ_3γ (u₃_k (σ k)) ⟨z, frontier_subset_closure hz⟩) =
            fun _ ↦ φ z := funext fun k ↦ by
          rw [DomainCkHolderSpace.inclusionExponentL_apply hΩ.isBounded hγθ.le (u₃_k (σ k))
              ⟨z, frontier_subset_closure hz⟩,
            hu₃_eq (σ k) z (frontier_subset_closure hz),
            (u_k (σ k)).toAmbientFun_of_mem (frontier_subset_closure hz),
            DomainCkHolderSpace.toFun_eq_coe, hu_bdry (σ k) z hz]
        rw [hconst] at h1
        exact tendsto_nhds_unique h1 tendsto_const_nhds
      have hp_det : ∀ x (hx : x ∈ Ω), mongeAmpereDet p.toAmbientFun x = (w x)⁻¹ := by
        intro x hx
        have hL := tendsto_det_of_tendsto_domainCk (by omega) hΩ.isOpen hp_lim hx
        have hdet_eq : (fun k ↦ mongeAmpereDet (incl_3θ_3γ (u₃_k (σ k))).toAmbientFun x) =
            fun k ↦ (w_k (σ k) x)⁻¹ := funext fun k ↦ by
          have hH : mongeAmpereHessian (incl_3θ_3γ (u₃_k (σ k))).toAmbientFun x =
              mongeAmpereHessian (u_k (σ k)).toAmbientFun x := by
            ext i j
            rw [mongeAmpereHessian_apply, mongeAmpereHessian_apply,
              (hincl_ev (σ k) x hx).fderiv.fderiv_eq]
          rw [← det_mongeAmpereHessian, hH, det_mongeAmpereHessian, hu_det (σ k) x hx]
        have hwk_x : Tendsto (fun k ↦ w_k (σ k) x) atTop (𝓝 (w x)) := by
          rw [Metric.tendsto_atTop]
          intro ε hε
          obtain ⟨K₁, hK₁⟩ := hwk_unif (ε / 2) (half_pos hε)
          obtain ⟨K₂, hK₂⟩ := eventually_atTop.1
            (hσ.tendsto_atTop.eventually (eventually_ge_atTop K₁))
          refine ⟨K₂, fun k hk ↦ ?_⟩
          rw [Real.dist_eq]
          have h1 := (hK₁ (σ k + K₀) ((hK₂ k hk).trans (Nat.le_add_right _ _)) x
            (subset_closure hx)).1
          dsimp only [w_k]
          linarith [half_lt_self hε]
        have hwx_ne : w x ≠ 0 := (hcw.trans_le (hw_bnd x (subset_closure hx)).1).ne'
        have hR : Tendsto (fun k ↦ (w_k (σ k) x)⁻¹) atTop (𝓝 (w x)⁻¹) :=
          hwk_x.inv₀ hwx_ne
        change Tendsto
            (fun k ↦ mongeAmpereDet (incl_3θ_3γ (u₃_k (σ k))).toAmbientFun x) atTop
          (𝓝 (mongeAmpereDet p.toAmbientFun x)) at hL
        rw [hdet_eq] at hL
        exact tendsto_nhds_unique hL hR
      exact ⟨hp_conv, hp_bdry, hp_det⟩
    obtain ⟨v, hv_mem, σ₀, hσ₀, hv_lim0⟩ := hKMA_cpt.tendsto_subseq hincl_mem
    obtain ⟨hv_conv, hv_bdry, hv_det⟩ := hprop hσ₀ hv_lim0
    have hv_tend : Tendsto (fun k ↦ incl_3θ_3γ (u₃_k k)) atTop (𝓝 v) := by
      refine tendsto_of_subseq_limit_unique hKMA_cpt hincl_mem fun σ hσ p hp_lim ↦ ?_
      obtain ⟨hp_conv, hp_bdry, hp_det⟩ := hprop hσ hp_lim
      have heq_cl := mongeAmpere_dirichlet_unique (Nat.succ_pos m) hΩ.isOpen hΩ.isBounded
        p.continuousOn_closure v.continuousOn_closure
        (p.contDiffOn.of_le (by norm_num)) (v.contDiffOn.of_le (by norm_num))
        hp_conv hv_conv
        (fun z hz ↦ by
          rw [p.toAmbientFun_of_mem (frontier_subset_closure hz),
            v.toAmbientFun_of_mem (frontier_subset_closure hz),
            DomainCkHolderSpace.toFun_eq_coe, DomainCkHolderSpace.toFun_eq_coe,
            hp_bdry z hz, hv_bdry z hz])
        (fun x hx ↦ by rw [hp_det x hx, hv_det x hx])
      exact DomainCkHolderSpace.ext fun z ↦ by
        have h := heq_cl z.1 z.2
        rwa [p.toAmbientFun_of_mem z.2, v.toAmbientFun_of_mem z.2,
          DomainCkHolderSpace.toFun_eq_coe, DomainCkHolderSpace.toFun_eq_coe] at h
    have hu₃_ev0 :
        ∀ k, ∀ x ∈ Ω, (u_k k).toAmbientFun =ᶠ[𝓝 x] (u₃_k k).toAmbientFun :=
      fun k x hx ↦ Filter.eventually_of_mem (hΩ.isOpen.mem_nhds hx) fun y hy ↦ by
        rw [(u₃_k k).toAmbientFun_of_mem (subset_closure hy), DomainCkHolderSpace.toFun_eq_coe,
          hu₃_eq k y (subset_closure hy)]
    have hu₃_ev : ∀ k, ∀ r ≤ 3, ∀ x ∈ Ω,
        iteratedFDeriv ℝ r (u_k k).toAmbientFun x =
          iteratedFDeriv ℝ r (incl_3θ_3γ (u₃_k k)).toAmbientFun x := fun k r _hr x hx ↦
      ((hincl_ev k x hx).iteratedFDeriv ℝ r).eq_of_nhds.symm
    have hu₃_ev' : ∀ k, ∀ r ≤ 3, ∀ x ∈ Ω,
        iteratedFDeriv ℝ r (u_k k).toAmbientFun x =
          iteratedFDeriv ℝ r (u₃_k k).toAmbientFun x := fun k r _hr x hx ↦
      ((hu₃_ev0 k x hx).iteratedFDeriv ℝ r).eq_of_nhds
    have hu_k_c2θ : ∀ k, ∀ x ∈ Ω, ∀ y ∈ Ω,
        ‖iteratedFDeriv ℝ 2 (u_k k).toAmbientFun x -
          iteratedFDeriv ℝ 2 (u_k k).toAmbientFun y‖ ≤ K2 * dist x y ^ (θ : ℝ) := by
      intro k x hx y hy
      have hincl_u :
          ∀ z ∈ Ω, (incl_3θ_2θ (u₃_k k)).toAmbientFun z = (u_k k).toAmbientFun z :=
        fun z hz ↦ by
          rw [(incl_3θ_2θ (u₃_k k)).toAmbientFun_of_mem (subset_closure hz),
            DomainCkHolderSpace.toFun_eq_coe,
            DomainCkHolderSpace.inclusionOrderL_apply hΩ.isBounded hΩ.convex hθ1.le (u₃_k k)
              ⟨z, subset_closure hz⟩,
            hu₃_eq k z (subset_closure hz)]
      have hev1 : ∀ z ∈ Ω,
          (incl_3θ_2θ (u₃_k k)).toAmbientFun =ᶠ[𝓝 z] (u_k k).toAmbientFun := fun z hz ↦
        Filter.eventually_of_mem (hΩ.isOpen.mem_nhds hz) hincl_u
      have hev : ∀ z ∈ Ω, iteratedFDeriv ℝ 2 (u_k k).toAmbientFun z =
          iteratedFDeriv ℝ 2 (incl_3θ_2θ (u₃_k k)).toAmbientFun z := fun z hz ↦
        ((hev1 z hz).iteratedFDeriv ℝ 2).eq_of_nhds.symm
      rw [hev x hx, hev y hy]
      have hd := (incl_3θ_2θ (u₃_k k)).holderOnWith_iteratedFDeriv.dist_le hx hy
      rw [dist_eq_norm, coe_nnNorm] at hd
      have hnorm : ‖incl_3θ_2θ (u₃_k k)‖ ≤ K2 :=
        (incl_3θ_2θ.le_opNorm (u₃_k k)).trans
          (mul_le_mul_of_nonneg_left (hu₃_norm k) (norm_nonneg _))
      exact hd.trans (mul_le_mul_of_nonneg_right hnorm (Real.rpow_nonneg dist_nonneg _))
    have hu_bnd3 : ∀ k, ∀ r ≤ 3, ∀ x ∈ Ω,
        ‖iteratedFDeriv ℝ r (u_k k).toAmbientFun x‖ ≤ max 1 M₃ := fun k r hr x hx ↦ by
      rw [hu₃_ev' k r hr x hx]
      exact ((u₃_k k).norm_iteratedFDeriv_apply_le hr hx).trans
        ((hu₃_norm k).trans (le_max_right 1 M₃))
    have hu_bnd4 : ∀ k, ∃ M4 : ℝ,
        ∀ x ∈ Ω, ‖iteratedFDeriv ℝ 4 (u_k k).toAmbientFun x‖ ≤ M4 :=
      fun k ↦ ⟨‖u_k k‖, fun x hx ↦ (u_k k).norm_iteratedFDeriv_apply_le le_rfl hx⟩
    have hu_cauchy : CauchySeq (fun k ↦ incl_3θ_3γ (u₃_k k)) := hv_tend.cauchySeq
    have hu_cauchy3 : ∀ ε > 0, ∃ N : ℕ, ∀ j ≥ N, ∀ k ≥ N, ∀ r ≤ 3, ∀ x ∈ Ω,
        ‖iteratedFDeriv ℝ r (u_k j).toAmbientFun x -
          iteratedFDeriv ℝ r (u_k k).toAmbientFun x‖ ≤ ε := by
      intro ε hε
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hu_cauchy ε hε
      refine ⟨N, fun j hj k hk r hr x hx ↦ ?_⟩
      rw [hu₃_ev j r hr x hx, hu₃_ev k r hr x hx]
      exact (norm_iteratedFDeriv_sub_le hΩ.isOpen
        (incl_3θ_3γ (u₃_k j)) (incl_3θ_3γ (u₃_k k)) hr hx).trans
        (by simpa [dist_eq_norm] using (hN j hj k hk).le)
    have hgW_tend' : Tendsto gW_k_raw atTop (𝓝 gW_lim) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      exact hgW_tend
    have hg_unif : ∀ ε > 0, ∃ N : ℕ, ∀ j ≥ N, ∀ k ≥ N,
        (∀ x ∈ Ω, |g_k j x - g_k k x| ≤ ε) ∧
        (∀ x ∈ Ω,
          ‖iteratedFDeriv ℝ 1 (g_k j) x - iteratedFDeriv ℝ 1 (g_k k) x‖ ≤ ε) ∧
        eLpNorm (iteratedFDeriv ℝ 2 (g_k j - g_k k)) s (volume.restrict Ω) ≤
          ENNReal.ofReal ε := by
      intro ε hε
      let c_k : ℝ := c_w / 2
      have hc_k : 0 < c_k := half_pos hcw
      let K_m : ℝ := 1 + c_k⁻¹ ^ 2 + 2 * c_k⁻¹ ^ 3 * B₁
      have hKm_pos : 0 < K_m := by positivity
      let δ : ℝ := ε / (2 * K_m)
      have hδ_pos : 0 < δ := by positivity
      obtain ⟨N₁, hN₁⟩ := hwk_unif δ hδ_pos
      obtain ⟨N₂, hN₂⟩ := Metric.cauchySeq_iff.1 hgW_tend'.cauchySeq ε hε
      refine ⟨max N₁ N₂, fun j hj k hk ↦ ⟨fun x hx ↦ ?_, fun x hx ↦ ?_, ?_⟩⟩
      · have hj1 : N₁ ≤ j + K₀ :=
          ((le_max_left N₁ N₂).trans hj).trans (Nat.le_add_right _ _)
        have hk1 : N₁ ≤ k + K₀ :=
          ((le_max_left N₁ N₂).trans hk).trans (Nat.le_add_right _ _)
        have hdj : |w_k j x - w x| ≤ δ := (hN₁ (j + K₀) hj1 x (subset_closure hx)).1
        have hdk : |w_k k x - w x| ≤ δ := (hN₁ (k + K₀) hk1 x (subset_closure hx)).1
        have hd : |w_k j x - w_k k x| ≤ 2 * δ := by
          calc |w_k j x - w_k k x| = |(w_k j x - w x) - (w_k k x - w x)| := by ring_nf
            _ ≤ |w_k j x - w x| + |w_k k x - w x| := abs_sub _ _
            _ ≤ δ + δ := add_le_add hdj hdk
            _ = 2 * δ := by ring
        have hjw : c_k ≤ w_k j x := (hwk_bnd (j + K₀) x (subset_closure hx)).1
        have hkw : c_k ≤ w_k k x := (hwk_bnd (k + K₀) x (subset_closure hx)).1
        have heq : (w_k j x)⁻¹ - (w_k k x)⁻¹ = (w_k k x - w_k j x) / (w_k j x * w_k k x) := by
          field_simp [(hc_k.trans_le hjw).ne', (hc_k.trans_le hkw).ne']
        rw [show g_k j x - g_k k x = (w_k j x)⁻¹ - (w_k k x)⁻¹ from rfl, heq, abs_div,
          abs_of_pos (mul_pos (hc_k.trans_le hjw) (hc_k.trans_le hkw)), abs_sub_comm]
        have hdiv : |w_k j x - w_k k x| / (w_k j x * w_k k x) ≤ c_k⁻¹ ^ 2 * (2 * δ) := by
          rw [div_eq_mul_inv, mul_comm]
          have hinv_le : (w_k j x * w_k k x)⁻¹ ≤ c_k⁻¹ ^ 2 := by
            rw [mul_inv, show c_k⁻¹ ^ 2 = c_k⁻¹ * c_k⁻¹ by ring]
            exact mul_le_mul (inv_anti₀ hc_k hjw) (inv_anti₀ hc_k hkw)
              (inv_nonneg.2 (hc_k.trans_le hkw).le) (by positivity)
          exact mul_le_mul hinv_le hd (abs_nonneg _) (by positivity)
        have hc_le : c_k⁻¹ ^ 2 ≤ K_m := by
          dsimp only [K_m]
          linarith [show 0 ≤ 2 * c_k⁻¹ ^ 3 * B₁ by positivity]
        refine hdiv.trans ?_
        calc c_k⁻¹ ^ 2 * (2 * δ) ≤ K_m * (2 * δ) :=
              mul_le_mul_of_nonneg_right hc_le (by positivity)
          _ = ε := by dsimp only [δ]; field_simp [hKm_pos.ne']
      · have hj1 : N₁ ≤ j + K₀ :=
          ((le_max_left N₁ N₂).trans hj).trans (Nat.le_add_right _ _)
        have hk1 : N₁ ≤ k + K₀ :=
          ((le_max_left N₁ N₂).trans hk).trans (Nat.le_add_right _ _)
        have hdj_w : |w_k j x - w x| ≤ δ := (hN₁ (j + K₀) hj1 x (subset_closure hx)).1
        have hdk_w : |w_k k x - w x| ≤ δ := (hN₁ (k + K₀) hk1 x (subset_closure hx)).1
        have hdj_g :
            ‖∇ (w_k j) x - Dw x‖ ≤ δ := (hN₁ (j + K₀) hj1 x (subset_closure hx)).2
        have hdk_g :
            ‖∇ (w_k k) x - Dw x‖ ≤ δ := (hN₁ (k + K₀) hk1 x (subset_closure hx)).2
        have hdw : |w_k j x - w_k k x| ≤ 2 * δ := by
          calc |w_k j x - w_k k x| = |(w_k j x - w x) - (w_k k x - w x)| := by ring_nf
            _ ≤ |w_k j x - w x| + |w_k k x - w x| := abs_sub _ _
            _ ≤ 2 * δ := by linarith
        have hdg : ‖∇ (w_k j) x - ∇ (w_k k) x‖ ≤ 2 * δ := by
          calc ‖∇ (w_k j) x - ∇ (w_k k) x‖ =
                ‖(∇ (w_k j) x - Dw x) - (∇ (w_k k) x - Dw x)‖ := by congr 1; abel
            _ ≤ ‖∇ (w_k j) x - Dw x‖ + ‖∇ (w_k k) x - Dw x‖ := norm_sub_le _ _
            _ ≤ 2 * δ := by linarith
        have hf_eq : ∀ q : ℕ,
            iteratedFDeriv ℝ 1 (g_k q) x =
              (continuousMultilinearCurryFin1 ℝ (EuclideanSpace ℝ (Fin (m + 1))) ℝ).symm
                (-((w_k q x)⁻¹ ^ 2) • innerSL ℝ (∇ (w_k q) x)) := by
          intro q
          have hpos : w_k q x ≠ 0 :=
            (hc_k.trans_le (hwk_bnd (q + K₀) x (subset_closure hx)).1).ne'
          have hd_w : HasFDerivAt (w_k q) (innerSL ℝ (∇ (w_k q) x)) x := by
            have hd := ((hw_cd (q + K₀)).differentiable (by simp)).differentiableAt (x := x)
            refine hd.hasFDerivAt.congr_fderiv ?_
            ext y
            change fderiv ℝ (w_k q) x y = ⟪∇ (w_k q) x, y⟫_ℝ
            rw [gradient, InnerProductSpace.toDual_symm_apply]
          have hd_inv :
              HasFDerivAt (g_k q) (-((w_k q x)⁻¹ ^ 2) • innerSL ℝ (∇ (w_k q) x)) x := by
            have hd1 := (hasDerivAt_inv hpos).hasFDerivAt.comp x hd_w
            refine hd1.congr_fderiv ?_
            ext v
            simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
              smul_eq_mul, inv_pow, neg_smul, smul_apply, neg_apply]
            ring
          ext v
          simp [iteratedFDeriv_one_apply, hd_inv.fderiv]
        have hlin_sub :
            ‖iteratedFDeriv ℝ 1 (g_k j) x - iteratedFDeriv ℝ 1 (g_k k) x‖ =
              ‖(-((w_k j x)⁻¹ ^ 2) • innerSL ℝ (∇ (w_k j) x)) -
                (-((w_k k x)⁻¹ ^ 2) • innerSL ℝ (∇ (w_k k) x))‖ := by
          rw [hf_eq j, hf_eq k, ← map_sub, LinearIsometryEquiv.norm_map]
        rw [hlin_sub]
        have hbound := inv_fderiv_sub_norm_le hc_k hB₁
          (hwk_bnd (j + K₀) x (subset_closure hx)).1
          (hwk_bnd (k + K₀) x (subset_closure hx)).1
          (hwk_c1 (j + K₀) x (subset_closure hx)).2.1
          (2 * δ) (2 * δ) hdw hdg
        refine hbound.trans ?_
        calc c_k⁻¹ ^ 2 * (2 * δ) + 2 * c_k⁻¹ ^ 3 * B₁ * (2 * δ)
            ≤ K_m * (2 * δ) := by
              dsimp only [K_m]
              linarith [show 0 ≤ (2 * δ) by positivity]
          _ = ε := by dsimp only [δ]; field_simp [hKm_pos.ne']
      · have hj2 : N₂ ≤ j + K₀ :=
          ((le_max_right N₁ N₂).trans hj).trans (Nat.le_add_right _ _)
        have hk2 : N₂ ≤ k + K₀ :=
          ((le_max_right N₁ N₂).trans hk).trans (Nat.le_add_right _ _)
        have hwn : ‖gW_k j - gW_k k‖ < ε := by
          simpa [dist_eq_norm, gW_k] using hN₂ (j + K₀) hj2 (k + K₀) hk2
        exact (lpNorm_sub_le_wkp2 hΩ.isOpen ((hinv_cd (j + K₀)).of_le (by norm_num))
          ((hinv_cd (k + K₀)).of_le (by norm_num))
          (hgW_val (j + K₀)) (hgW_val (k + K₀))).trans
          (ENNReal.ofReal_le_ofReal hwn.le)
    have hu_cauchy4 : ∀ ε > 0, ∃ N : ℕ, ∀ j ≥ N, ∀ k ≥ N,
        lpNorm (iteratedFDeriv ℝ 4 ((u_k j).toAmbientFun - (u_k k).toAmbientFun)) s
          (volume.restrict Ω) ≤ ε := by
      intro ε hε
      let C_d : ℝ := C_diff + 1
      have hCd_pos : 0 < C_d := by positivity
      let δ : ℝ := ε / (4 * C_d)
      have hδ_pos : 0 < δ := by positivity
      obtain ⟨Na, hNa⟩ := hu_cauchy3 δ hδ_pos
      obtain ⟨Nb, hNb⟩ := hg_unif δ hδ_pos
      refine ⟨max Na Nb, fun j hj k hk ↦ ?_⟩
      have hjA := (le_max_left Na Nb).trans hj
      have hkA := (le_max_left Na Nb).trans hk
      have hjB := (le_max_right Na Nb).trans hj
      have hkB := (le_max_right Na Nb).trans hk
      have hstep := hW4s_diff (u₁ := (u_k j).toAmbientFun) (u₂ := (u_k k).toAmbientFun)
        (g₁ := g_k j) (g₂ := g_k k) (Mu4 := max ‖u_k j‖ ‖u_k k‖)
        (δu := δ) (δg0 := δ) (δg1 := δ) (δKg := δ)
        (by positivity) hδ_pos.le hδ_pos.le hδ_pos.le hδ_pos.le
        (u_k j).continuousOn_closure (u_k k).continuousOn_closure
        (u_k j).contDiffOn (u_k k).contDiffOn
        ((hinv_cd (j + K₀)).of_le (by norm_num)) ((hinv_cd (k + K₀)).of_le (by norm_num))
        (fun r hr x hx ↦ ((u_k j).norm_iteratedFDeriv_apply_le hr hx).trans (le_max_left _ _))
        (fun r hr x hx ↦ ((u_k k).norm_iteratedFDeriv_apply_le hr hx).trans (le_max_right _ _))
        (hu_ell j) (hu_ell k) (hu_bnd3 j) (hu_bnd3 k)
        (hu_k_c2θ j) (hu_k_c2θ k)
        (hNa j hjA k hkA)
        (hg_bounds j) (hg_bounds k)
        (fun x hx ↦ (hg_hol j).norm_le 1 le_rfl x hx)
        (fun x hx ↦ (hg_hol k).norm_le 1 le_rfl x hx)
        (hNb j hjB k hkB).1 (hNb j hjB k hkB).2.1
        (hg_elp j).2 (hg_elp k).2 (hNb j hjB k hkB).2.2
        (hu_det j) (hu_det k)
        (fun z hz ↦ by
          rw [(u_k j).toAmbientFun_of_mem (frontier_subset_closure hz),
            DomainCkHolderSpace.toFun_eq_coe, hu_bdry j z hz])
        (fun z hz ↦ by
          rw [(u_k k).toAmbientFun_of_mem (frontier_subset_closure hz),
            DomainCkHolderSpace.toFun_eq_coe, hu_bdry k z hz])
      refine hstep.trans ?_
      calc C_diff * (δ + δ + δ + δ) ≤ C_d * (4 * δ) := by
            dsimp only [C_d]; nlinarith
        _ = ε := by dsimp only [δ]; field_simp [hCd_pos.ne']
    have hu_tend_pt : ∀ x ∈ Ω, Tendsto (fun k ↦ (u_k k).toAmbientFun x) atTop
        (𝓝 (v.toAmbientFun x)) := fun x hx ↦ by
      have h1 := tendsto_eval_of_tendsto_domainCk hΩ.isOpen hv_tend ⟨x, subset_closure hx⟩
      refine h1.congr' (Eventually.of_forall fun k ↦ ?_) |>.trans_eq ?_
      · rw [DomainCkHolderSpace.inclusionExponentL_apply hΩ.isBounded hγθ.le (u₃_k k)
            ⟨x, subset_closure hx⟩,
          hu₃_eq k x (subset_closure hx)]
      · rw [v.toAmbientFun_of_mem (subset_closure hx), DomainCkHolderSpace.toFun_eq_coe]
    obtain ⟨uW, huW_ae⟩ := exists_wkp4_of_c4_cauchy_limit_sb hΩ.isOpen hΩ.isBounded hs_top
      (M3 := max 1 M₃) (by positivity)
      (fun k ↦ (u_k k).contDiffOn) hu_bnd3 hu_bnd4 hu_cauchy3 hu_cauchy4 hu_tend_pt
    have hv_det' : ∀ x (hx : x ∈ Ω),
        mongeAmpereDet v.toAmbientFun x =
          (M_hol wW ⟨x, subset_closure hx⟩)⁻¹ := fun x hx ↦ by
      rw [hv_det x hx, hw_eq x (subset_closure hx)]
    exact ⟨v, uW, hv_mem, hv_conv, hv_bdry, hv_det', huW_ae⟩
  have hex : ∀ wW : Wkp volume ⟨Ω, hΩ.isOpen⟩ s 2,
      ∃ (v : DomainCkHolderSpace 3 γ ⟨Ω, hΩ.isOpen⟩ ℝ)
        (uW : Wkp volume ⟨Ω, hΩ.isOpen⟩ s 4),
        ‖wW‖ ≤ R_w →
        (∀ z : closure Ω, c_w ≤ M_hol wW z ∧ M_hol wW z ≤ C_w) →
        v ∈ K_MA ∧ ConvexOn ℝ Ω v.toAmbientFun ∧
        (∀ z (hz : z ∈ frontier Ω), v ⟨z, frontier_subset_closure hz⟩ = φ z) ∧
        (∀ x (hx : x ∈ Ω),
          mongeAmpereDet v.toAmbientFun x = (M_hol wW ⟨x, subset_closure hx⟩)⁻¹) ∧
        (Wkp.value 4 uW : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) =ᵐ[volume.restrict Ω]
          v.toAmbientFun := fun wW ↦ by
    by_cases h : ‖wW‖ ≤ R_w ∧ ∀ z : closure Ω, c_w ≤ M_hol wW z ∧ M_hol wW z ≤ C_w
    · obtain ⟨v, uW, hvu⟩ := hMA_of wW h.1 h.2
      exact ⟨v, uW, fun _ _ ↦ hvu⟩
    · exact ⟨0, 0, fun h1 h2 ↦ absurd ⟨h1, h2⟩ h⟩
  let S_MA : Wkp volume ⟨Ω, hΩ.isOpen⟩ s 2 →
      DomainCkHolderSpace 3 γ ⟨Ω, hΩ.isOpen⟩ ℝ := fun wW ↦ (hex wW).choose
  let uW_of : Wkp volume ⟨Ω, hΩ.isOpen⟩ s 2 → Wkp volume ⟨Ω, hΩ.isOpen⟩ s 4 :=
    fun wW ↦ (hex wW).choose_spec.choose
  have hS_MA : ∀ wW, ‖wW‖ ≤ R_w →
      (∀ z : closure Ω, c_w ≤ M_hol wW z ∧ M_hol wW z ≤ C_w) →
      S_MA wW ∈ K_MA ∧ ConvexOn ℝ Ω (S_MA wW).toAmbientFun ∧
      (∀ z (hz : z ∈ frontier Ω), S_MA wW ⟨z, frontier_subset_closure hz⟩ = φ z) ∧
      (∀ x (hx : x ∈ Ω),
        mongeAmpereDet (S_MA wW).toAmbientFun x = (M_hol wW ⟨x, subset_closure hx⟩)⁻¹) ∧
      (Wkp.value 4 (uW_of wW) : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) =ᵐ[volume.restrict Ω]
        (S_MA wW).toAmbientFun :=
    fun wW h1 h2 ↦ (hex wW).choose_spec.choose_spec h1 h2
  refine ⟨θ, γ, K_MA, S_MA, uW_of, hγ, hγθ, hθ1, hKMA_cpt, hS_MA, ?_⟩
  intro wW_seq wW hseq_mem hwW_norm hwW_bnd hseq_tend
  have hM_tend : Tendsto (fun k ↦ M_hol (wW_seq k)) atTop (𝓝 (M_hol wW)) :=
    M_hol.continuous.tendsto wW |>.comp hseq_tend
  have hK_mem : ∀ k, S_MA (wW_seq k) ∈ K_MA := fun k ↦
    (hS_MA (wW_seq k) (hseq_mem k).1 (hseq_mem k).2).1
  refine tendsto_of_subseq_limit_unique hKMA_cpt hK_mem fun σ hσ p hp_lim ↦ ?_
  have hlim_props := hS_MA wW hwW_norm hwW_bnd
  have hp_conv : ConvexOn ℝ Ω p.toAmbientFun :=
    convexOn_of_tendsto_domainCk hΩ.isOpen hΩ.convex hp_lim fun k ↦
      (hS_MA (wW_seq (σ k)) (hseq_mem (σ k)).1 (hseq_mem (σ k)).2).2.1
  have hp_bdry : ∀ z (hz : z ∈ frontier Ω), p ⟨z, frontier_subset_closure hz⟩ = φ z := by
    intro z hz
    have h1 :=
      tendsto_eval_of_tendsto_domainCk hΩ.isOpen hp_lim ⟨z, frontier_subset_closure hz⟩
    have hconst : (fun k ↦ S_MA (wW_seq (σ k)) ⟨z, frontier_subset_closure hz⟩) =
        fun _ ↦ φ z := funext fun k ↦
      (hS_MA (wW_seq (σ k)) (hseq_mem (σ k)).1 (hseq_mem (σ k)).2).2.2.1 z hz
    simp only [Function.comp_apply] at h1
    rw [hconst] at h1
    exact tendsto_nhds_unique h1 tendsto_const_nhds
  have hp_det : ∀ x (hx : x ∈ Ω),
      mongeAmpereDet p.toAmbientFun x = (M_hol wW ⟨x, subset_closure hx⟩)⁻¹ := by
    intro x hx
    have hL := tendsto_det_of_tendsto_domainCk (by omega) hΩ.isOpen hp_lim hx
    have heval : Tendsto (fun k ↦ M_hol (wW_seq (σ k)) ⟨x, subset_closure hx⟩) atTop
        (𝓝 (M_hol wW ⟨x, subset_closure hx⟩)) := by
      have hcont : Continuous (fun f : HolderSpace α (closure Ω) ℝ ↦
          f ⟨x, subset_closure hx⟩) :=
        (HolderSpace.evalCLM (⟨x, subset_closure hx⟩ : closure Ω)).continuous.congr
          fun f ↦ HolderSpace.evalCLM_apply _ f
      exact (hcont.tendsto (M_hol wW)).comp (hM_tend.comp hσ.tendsto_atTop)
    have hne : M_hol wW ⟨x, subset_closure hx⟩ ≠ 0 :=
      (hcw.trans_le (hwW_bnd ⟨x, subset_closure hx⟩).1).ne'
    have hR := heval.inv₀ hne
    have hdet_eq : (fun k ↦ mongeAmpereDet (S_MA (wW_seq (σ k))).toAmbientFun x) =
        fun k ↦ (M_hol (wW_seq (σ k)) ⟨x, subset_closure hx⟩)⁻¹ := funext fun k ↦
      (hS_MA (wW_seq (σ k)) (hseq_mem (σ k)).1 (hseq_mem (σ k)).2).2.2.2.1 x hx
    change Tendsto (fun k ↦ mongeAmpereDet (S_MA (wW_seq (σ k))).toAmbientFun x) atTop
      (𝓝 (mongeAmpereDet p.toAmbientFun x)) at hL
    rw [hdet_eq] at hL
    exact tendsto_nhds_unique hL hR
  have heq_cl := mongeAmpere_dirichlet_unique (Nat.succ_pos m) hΩ.isOpen hΩ.isBounded
    p.continuousOn_closure (S_MA wW).continuousOn_closure
    (p.contDiffOn.of_le (by norm_num)) ((S_MA wW).contDiffOn.of_le (by norm_num))
    hp_conv hlim_props.2.1
    (fun z hz ↦ by
      rw [p.toAmbientFun_of_mem (frontier_subset_closure hz),
        (S_MA wW).toAmbientFun_of_mem (frontier_subset_closure hz),
        DomainCkHolderSpace.toFun_eq_coe, DomainCkHolderSpace.toFun_eq_coe,
        hp_bdry z hz, hlim_props.2.2.1 z hz])
    (fun x hx ↦ by rw [hp_det x hx, hlim_props.2.2.2.1 x hx])
  exact DomainCkHolderSpace.ext fun z ↦ by
    have h := heq_cl z.1 z.2
    rwa [p.toAmbientFun_of_mem z.2, (S_MA wW).toAmbientFun_of_mem z.2,
      DomainCkHolderSpace.toFun_eq_coe, DomainCkHolderSpace.toFun_eq_coe] at h

end SMAOperator

end PaperLib.PDE

end
