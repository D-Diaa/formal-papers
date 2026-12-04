/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.PDE.MongeAmpere.Sb.WkpAlgebra

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Directional `W^{2,s}` + Uniform `C¹` Convergence Sequences (`Dir2Seq`)

This module introduces `TauCeti.PDE.Dir2Seq`, packaging uniform `C¹` bounds `(C₁)` and `C¹`
uniform Cauchy convergence along a subsequence `σ` together with uniform `L^s` bounds `(C₂)` and
Cauchy convergence for a prescribed set `P` of second-order coordinate directional derivatives,
and closes it under:

* basic algebraic operations (`congr`, `mono`, `weaken`, `const`, `smul`, `neg`, `add`, `sub`,
  `sum`),
* products and finite products (`mul`, `finset_prod`),
* determinants, adjugates, reciprocals, and quotients (`matrixDet`, `matrixAdjugate`, `inv`,
  `div`),
* embeddings from `W^{2,s}` + `C¹` sequences (`of_w2s_c1`) and uniform `C²` sequences
  (`of_c2_uniform`).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff ENNReal Matrix Topology

namespace TauCeti.PDE

/-! ## Section 1: Second-Order Directional Product and Inverse Rules -/

section SecondDerivRules

private lemma iteratedFDeriv_two_eq_fderiv_fderiv {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {W : Set E} (hW : IsOpen W) {f : E → ℝ} (hf : ContDiffOn ℝ 2 f W)
    {z : E} (hz : z ∈ W) (u v : E) :
    iteratedFDeriv ℝ 2 f z ![u, v] = fderiv ℝ (fun x ↦ fderiv ℝ f x v) z u := by
  rw [iteratedFDeriv_two_apply]
  have hd1 : DifferentiableAt ℝ (fderiv ℝ f) z :=
    ((hf.fderiv_of_isOpen hW (m := 1) (by norm_num)).contDiffAt
      (hW.mem_nhds hz)).differentiableAt one_ne_zero
  let evv : (E →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v
  have hclm := (evv.hasFDerivAt.comp z hd1.hasFDerivAt).fderiv
  exact (congrArg (fun L : E →L[ℝ] ℝ ↦ L u) hclm).symm

/-- Second directional derivative of a product on an open `C²` set. -/
theorem iteratedFDeriv_two_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {W : Set E} (hW : IsOpen W) {f g : E → ℝ} (hf : ContDiffOn ℝ 2 f W)
    (hg : ContDiffOn ℝ 2 g W) {z : E} (hz : z ∈ W) (u v : E) :
    iteratedFDeriv ℝ 2 (f * g) z ![u, v] =
      iteratedFDeriv ℝ 2 f z ![u, v] * g z + fderiv ℝ f z v * fderiv ℝ g z u +
      fderiv ℝ f z u * fderiv ℝ g z v + f z * iteratedFDeriv ℝ 2 g z ![u, v] := by
  change iteratedFDeriv ℝ 2 (fun x ↦ f x * g x) z ![u, v] = _
  rw [iteratedFDeriv_two_eq_fderiv_fderiv hW (hf.mul hg) hz]
  have hf1 : ContDiffOn ℝ 1 (fderiv ℝ f) W := hf.fderiv_of_isOpen hW (m := 1) (by norm_num)
  have hg1 : ContDiffOn ℝ 1 (fderiv ℝ g) W := hg.fderiv_of_isOpen hW (m := 1) (by norm_num)
  let evv : (E →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v
  have hdfv : DifferentiableAt ℝ (fun x ↦ fderiv ℝ f x v) z :=
    (evv.contDiff.comp_contDiffOn hf1 |>.contDiffAt
      (hW.mem_nhds hz)).differentiableAt one_ne_zero
  have hdgv : DifferentiableAt ℝ (fun x ↦ fderiv ℝ g x v) z :=
    (evv.contDiff.comp_contDiffOn hg1 |>.contDiffAt
      (hW.mem_nhds hz)).differentiableAt one_ne_zero
  have hdf : DifferentiableAt ℝ f z :=
    ((hf.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).contDiffAt
      (hW.mem_nhds hz)).differentiableAt one_ne_zero
  have hdg : DifferentiableAt ℝ g z :=
    ((hg.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).contDiffAt
      (hW.mem_nhds hz)).differentiableAt one_ne_zero
  have heq : (fun x ↦ fderiv ℝ (fun t ↦ f t * g t) x v) =ᶠ[𝓝 z]
      (fun x ↦ fderiv ℝ f x v * g x + f x * fderiv ℝ g x v) := by
    filter_upwards [hW.mem_nhds hz] with x hx
    have hfx : DifferentiableAt ℝ f x :=
      ((hf.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).contDiffAt
        (hW.mem_nhds hx)).differentiableAt one_ne_zero
    have hgx : DifferentiableAt ℝ g x :=
      ((hg.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).contDiffAt
        (hW.mem_nhds hx)).differentiableAt one_ne_zero
    have hm := (hfx.hasFDerivAt.mul hgx.hasFDerivAt).fderiv
    change fderiv ℝ (f * g) x v = _
    rw [hm]
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  have hdrv := (hdfv.hasFDerivAt.mul hdg.hasFDerivAt).add (hdf.hasFDerivAt.mul hdgv.hasFDerivAt)
  change fderiv ℝ (fun x ↦ fderiv ℝ (fun t ↦ f t * g t) x v) z u = _
  rw [heq.fderiv_eq]
  change fderiv ℝ ((fun x ↦ fderiv ℝ f x v) * g + f * (fun x ↦ fderiv ℝ g x v)) z u = _
  rw [hdrv.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul]
  rw [← iteratedFDeriv_two_eq_fderiv_fderiv hW hf hz,
    ← iteratedFDeriv_two_eq_fderiv_fderiv hW hg hz]
  ring

/-- Second directional derivative of `x ↦ (f x)⁻¹` on an open nonvanishing `C²` set. -/
theorem iteratedFDeriv_two_inv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {W : Set E} (hW : IsOpen W) {f : E → ℝ} (hf : ContDiffOn ℝ 2 f W)
    (hne : ∀ x ∈ W, f x ≠ 0) {z : E} (hz : z ∈ W) (u v : E) :
    iteratedFDeriv ℝ 2 (fun x ↦ (f x)⁻¹) z ![u, v] =
      2 * (f z)⁻¹ ^ 3 * fderiv ℝ f z u * fderiv ℝ f z v -
      (f z)⁻¹ ^ 2 * iteratedFDeriv ℝ 2 f z ![u, v] := by
  have hf_inv : ContDiffOn ℝ 2 (fun x ↦ (f x)⁻¹) W := hf.inv hne
  rw [iteratedFDeriv_two_eq_fderiv_fderiv hW hf_inv hz]
  have hf1 : ContDiffOn ℝ 1 (fderiv ℝ f) W := hf.fderiv_of_isOpen hW (m := 1) (by norm_num)
  let evv : (E →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v
  have hdfv : DifferentiableAt ℝ (fun x ↦ fderiv ℝ f x v) z :=
    (evv.contDiff.comp_contDiffOn hf1 |>.contDiffAt
      (hW.mem_nhds hz)).differentiableAt one_ne_zero
  have hdf : DifferentiableAt ℝ f z :=
    ((hf.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).contDiffAt
      (hW.mem_nhds hz)).differentiableAt one_ne_zero
  have heq : (fun x ↦ fderiv ℝ (fun t ↦ (f t)⁻¹) x v) =ᶠ[𝓝 z]
      (fun x ↦ -((f x)⁻¹ ^ 2) * fderiv ℝ f x v) := by
    filter_upwards [hW.mem_nhds hz] with x hx
    have hfx : DifferentiableAt ℝ f x :=
      ((hf.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).contDiffAt
        (hW.mem_nhds hx)).differentiableAt one_ne_zero
    have hi := ((hasDerivAt_inv (hne x hx)).comp_hasFDerivAt x hfx.hasFDerivAt).fderiv
    change fderiv ℝ (fun t ↦ (f t)⁻¹) x = _ at hi
    rw [hi]
    simp only [smul_apply, smul_eq_mul, inv_pow, neg_mul]
  have hinv_at : HasFDerivAt (fun x ↦ (f x)⁻¹)
      ((-(f z ^ 2)⁻¹) • fderiv ℝ f z) z :=
    (hasDerivAt_inv (hne z hz)).comp_hasFDerivAt z hdf.hasFDerivAt
  have hpow_at : HasFDerivAt (fun x ↦ (f x)⁻¹ ^ 2)
      (((2 : ℝ) * (f z)⁻¹) • ((-(f z ^ 2)⁻¹) • fderiv ℝ f z)) z := by
    have hp := hinv_at.pow 2
    simpa only [Nat.add_one_sub_one, pow_one, nsmul_eq_mul, Nat.cast_ofNat] using hp
  have hneg_at : HasFDerivAt (fun x ↦ -((f x)⁻¹ ^ 2))
      (-(((2 : ℝ) * (f z)⁻¹) • ((-(f z ^ 2)⁻¹) • fderiv ℝ f z))) z := hpow_at.neg
  have hdrv := hneg_at.mul hdfv.hasFDerivAt
  rw [heq.fderiv_eq]
  change fderiv ℝ ((fun x ↦ -((f x)⁻¹ ^ 2)) * (fun x ↦ fderiv ℝ f x v)) z u = _
  rw [hdrv.fderiv]
  simp only [add_apply, neg_apply, smul_apply, smul_eq_mul]
  rw [← iteratedFDeriv_two_eq_fderiv_fderiv hW hf hz]
  have hfz : f z ≠ 0 := hne z hz
  field_simp [hfz]
  ring

end SecondDerivRules

/-! ## Section 2: `Lp` Sequence Closure Helpers -/

section LpSeqHelpers

private lemma prod_sub_abs_le (a₁ b₁ a₂ b₂ : ℝ) :
    |a₁ * b₁ - a₂ * b₂| ≤ |a₁ - a₂| * |b₂| + |a₁| * |b₁ - b₂| := by
  have hs : a₁ * b₁ - a₂ * b₂ = (a₁ - a₂) * b₂ + a₁ * (b₁ - b₂) := by ring
  rw [hs]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]

private lemma lp_c0_const {m : ℕ} {W : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hW : IsOpen W)
    (hWb : Bornology.IsBounded W) {s : ℝ≥0∞} [Fact (1 ≤ s)] (hs_top : s ≠ ⊤)
    {h : ℕ → EuclideanSpace ℝ (Fin (m + 1)) → ℝ} {σ : ℕ → ℕ} {M : ℝ} (hM : 0 ≤ M)
    (h_m : ∀ k, AEStronglyMeasurable (h k) (volume.restrict W))
    (h_bdd : ∀ k, ∀ x ∈ W, |h k x| ≤ M)
    (h_cauchy : ∀ ε > 0, ∃ N : ℕ, ∀ k ≥ N, ∀ j ≥ N, ∀ x ∈ W,
      |h (σ k) x - h (σ j) x| ≤ ε) :
    ∃ H : ℕ → Lp ℝ s (volume.restrict W),
      (∀ k, (H k : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) =ᵐ[volume.restrict W] h k) ∧
      (∀ k, ‖H k‖ ≤ M * ((volume.restrict W) univ ^ (1 / s.toReal)).toReal) ∧
      CauchySeq (fun k ↦ H (σ k)) := by
  let volPow : ℝ := ((volume.restrict W) univ ^ (1 / s.toReal)).toReal
  have hH : ∀ k, ∃ v : Lp ℝ s (volume.restrict W),
      (v : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) =ᵐ[volume.restrict W] h k ∧
      ‖v‖ ≤ M * volPow := fun k ↦
    lp_const_bound_of_ae_lp hs_top hWb (h k) hM (h_m k)
      ((ae_restrict_mem hW.measurableSet).mono fun x hx ↦
        by simpa only [Real.norm_eq_abs] using h_bdd k x hx)
  choose H hH_ae hH_norm using hH
  refine ⟨H, hH_ae, hH_norm, ?_⟩
  rw [Metric.cauchySeq_iff]
  intro ε hε
  let δ : ℝ := ε / (volPow + 1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  obtain ⟨N, hN⟩ := h_cauchy δ hδ
  refine ⟨N, fun k hk j hj ↦ ?_⟩
  obtain ⟨v, hv_ae, hv_n⟩ := lp_const_bound_of_ae_lp hs_top hWb
    (fun x ↦ h (σ k) x - h (σ j) x) hδ.le ((h_m (σ k)).sub (h_m (σ j)))
    ((ae_restrict_mem hW.measurableSet).mono fun x hx ↦
      by simpa only [Real.norm_eq_abs] using hN k hk j hj x hx)
  have heqv : H (σ k) - H (σ j) = v := by
    refine Lp.ext ?_
    filter_upwards [Lp.coeFn_sub (H (σ k)) (H (σ j)), hH_ae (σ k), hH_ae (σ j), hv_ae]
      with x hsub hk1 hj1 hv1
    rw [hsub, Pi.sub_apply, hk1, hj1, hv1]
  rw [dist_eq_norm, heqv]
  calc ‖v‖ ≤ δ * volPow := hv_n
    _ < δ * (volPow + 1) := mul_lt_mul_of_pos_left (lt_add_one volPow) hδ
    _ = ε := div_mul_cancel₀ ε (by positivity)

private lemma lp_c0_mul {m : ℕ} {W : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hW : IsOpen W)
    {s : ℝ≥0∞} [Fact (1 ≤ s)] {g : ℕ → EuclideanSpace ℝ (Fin (m + 1)) → ℝ} {σ : ℕ → ℕ}
    {M C₂ : ℝ} (hM : 0 ≤ M) (hC₂ : 0 ≤ C₂)
    (hg_m : ∀ k, AEStronglyMeasurable (g k) (volume.restrict W))
    (hg_bdd : ∀ k, ∀ x ∈ W, |g k x| ≤ M)
    (hg_cauchy : ∀ ε > 0, ∃ N : ℕ, ∀ k ≥ N, ∀ j ≥ N, ∀ x ∈ W,
      |g (σ k) x - g (σ j) x| ≤ ε)
    (F : ℕ → Lp ℝ s (volume.restrict W)) (hF_norm : ∀ k, ‖F k‖ ≤ C₂)
    (hF_cauchy : CauchySeq (fun k ↦ F (σ k))) :
    ∃ G : ℕ → Lp ℝ s (volume.restrict W),
      (∀ k, (G k : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) =ᵐ[volume.restrict W]
        fun x ↦ g k x * (F k : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x) ∧
      (∀ k, ‖G k‖ ≤ M * C₂) ∧ CauchySeq (fun k ↦ G (σ k)) := by
  have hG : ∀ k, ∃ v : Lp ℝ s (volume.restrict W),
      (v : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) =ᵐ[volume.restrict W]
        (fun x ↦ g k x * (F k : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x) ∧
      ‖v‖ ≤ M * ‖F k‖ := fun k ↦
    lp_dom_bound_of_ae_lp
      (fun x ↦ g k x * (F k : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x) (F k) hM
      ((hg_m k).mul (Lp.aestronglyMeasurable (F k)))
      ((ae_restrict_mem hW.measurableSet).mono fun x hx ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right (hg_bdd k x hx) (abs_nonneg _))
  choose G hG_ae hG_norm using hG
  refine ⟨G, hG_ae, fun k ↦ (hG_norm k).trans (mul_le_mul_of_nonneg_left (hF_norm k) hM), ?_⟩
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := Metric.cauchySeq_iff.1 hF_cauchy (ε / (2 * (M + 1))) (by positivity)
  obtain ⟨N₂, hN₂⟩ := hg_cauchy (ε / (2 * (C₂ + 1))) (by positivity)
  refine ⟨max N₁ N₂, fun k hk j hj ↦ ?_⟩
  have hk1 : N₁ ≤ k := (le_max_left N₁ N₂).trans hk
  have hj1 : N₁ ≤ j := (le_max_left N₁ N₂).trans hj
  have hk2 : N₂ ≤ k := (le_max_right N₁ N₂).trans hk
  have hj2 : N₂ ≤ j := (le_max_right N₁ N₂).trans hj
  let dF : Lp ℝ s (volume.restrict W) := F (σ k) - F (σ j)
  obtain ⟨V₁, hV₁_ae, hV₁_norm⟩ := lp_dom_bound_of_ae_lp
    (fun x ↦ g (σ k) x * (dF : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x) dF hM
    ((hg_m (σ k)).mul (Lp.aestronglyMeasurable dF))
    ((ae_restrict_mem hW.measurableSet).mono fun x hx ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (hg_bdd (σ k) x hx) (abs_nonneg _))
  let δg : ℝ := ε / (2 * (C₂ + 1))
  have hδg : 0 ≤ δg := by positivity
  obtain ⟨V₂, hV₂_ae, hV₂_norm⟩ := lp_dom_bound_of_ae_lp
    (fun x ↦ (g (σ k) x - g (σ j) x) * (F (σ j) : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x)
    (F (σ j)) hδg
    (((hg_m (σ k)).sub (hg_m (σ j))).mul (Lp.aestronglyMeasurable (F (σ j))))
    ((ae_restrict_mem hW.measurableSet).mono fun x hx ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (hN₂ k hk2 j hj2 x hx) (abs_nonneg _))
  have heq : G (σ k) - G (σ j) = V₁ + V₂ := by
    refine Lp.ext ?_
    filter_upwards [Lp.coeFn_sub (G (σ k)) (G (σ j)), Lp.coeFn_add V₁ V₂,
      Lp.coeFn_sub (F (σ k)) (F (σ j)), hG_ae (σ k), hG_ae (σ j), hV₁_ae, hV₂_ae]
      with x hGs hVa hdF hgk hgj hv1 hv2
    have hdFx : (dF : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x =
        (F (σ k) : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x -
          (F (σ j) : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x := hdF
    rw [hGs, Pi.sub_apply, hgk, hgj, hVa, Pi.add_apply, hv1, hv2, hdFx]
    ring
  rw [dist_eq_norm, heq]
  have hdF_lt : ‖dF‖ < ε / (2 * (M + 1)) := by
    simpa [dF, dist_eq_norm] using hN₁ k hk1 j hj1
  have h1 : ‖V₁‖ < ε / 2 := calc
    ‖V₁‖ ≤ M * ‖dF‖ := hV₁_norm
    _ < (M + 1) * (ε / (2 * (M + 1))) := by
        by_cases hM0 : M = 0
        · rw [hM0, zero_mul]; positivity
        · calc M * ‖dF‖ ≤ M * (ε / (2 * (M + 1))) :=
              mul_le_mul_of_nonneg_left hdF_lt.le hM
            _ < (M + 1) * (ε / (2 * (M + 1))) :=
              mul_lt_mul_of_pos_right (lt_add_one M) (by positivity)
    _ = ε / 2 := by field_simp
  have h2 : ‖V₂‖ < ε / 2 := calc
    ‖V₂‖ ≤ δg * ‖F (σ j)‖ := hV₂_norm
    _ ≤ δg * C₂ := mul_le_mul_of_nonneg_left (hF_norm (σ j)) (by positivity)
    _ < δg * (C₂ + 1) := mul_lt_mul_of_pos_left (lt_add_one C₂) (by positivity)
    _ = ε / 2 := by dsimp only [δg]; field_simp
  exact (norm_add_le V₁ V₂).trans_lt (by linarith)

private lemma lp_smul {m : ℕ} {W : Set (EuclideanSpace ℝ (Fin (m + 1)))} {s : ℝ≥0∞}
    [Fact (1 ≤ s)] {σ : ℕ → ℕ}
    (c : ℝ) {f : ℕ → EuclideanSpace ℝ (Fin (m + 1)) → ℝ} {C : ℝ}
    (F : ℕ → Lp ℝ s (volume.restrict W))
    (h_ae : ∀ k, (F k : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) =ᵐ[volume.restrict W] f k)
    (h_norm : ∀ k, ‖F k‖ ≤ C) (h_cauchy : CauchySeq (fun k ↦ F (σ k))) :
    ∃ G : ℕ → Lp ℝ s (volume.restrict W),
      (∀ k, (G k : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) =ᵐ[volume.restrict W] fun x ↦ c * f k x) ∧
      (∀ k, ‖G k‖ ≤ |c| * C) ∧ CauchySeq (fun k ↦ G (σ k)) := by
  refine ⟨fun k ↦ c • F k, fun k ↦ ?_, fun k ↦ ?_, ?_⟩
  · filter_upwards [Lp.coeFn_smul c (F k), h_ae k] with x h1 h2
    rw [h1, Pi.smul_apply, smul_eq_mul, h2]
  · rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (h_norm k) (abs_nonneg c)
  · rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 h_cauchy (ε / (|c| + 1)) (by positivity)
    refine ⟨N, fun k hk j hj ↦ ?_⟩
    rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs]
    calc |c| * ‖F (σ k) - F (σ j)‖
        ≤ |c| * (ε / (|c| + 1)) :=
          mul_le_mul_of_nonneg_left (le_of_lt (by simpa [dist_eq_norm] using hN k hk j hj))
            (abs_nonneg c)
      _ < (|c| + 1) * (ε / (|c| + 1)) :=
          mul_lt_mul_of_pos_right (lt_add_one |c|) (by positivity)
      _ = ε := mul_div_cancel₀ ε (by positivity)

private lemma lp_add {m : ℕ} {W : Set (EuclideanSpace ℝ (Fin (m + 1)))} {s : ℝ≥0∞}
    [Fact (1 ≤ s)] {σ : ℕ → ℕ}
    {f g : ℕ → EuclideanSpace ℝ (Fin (m + 1)) → ℝ} {C₁ C₂ : ℝ}
    (F : ℕ → Lp ℝ s (volume.restrict W))
    (hF_ae : ∀ k, (F k : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) =ᵐ[volume.restrict W] f k)
    (hF_norm : ∀ k, ‖F k‖ ≤ C₁) (hF_cauchy : CauchySeq (fun k ↦ F (σ k)))
    (G : ℕ → Lp ℝ s (volume.restrict W))
    (hG_ae : ∀ k, (G k : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) =ᵐ[volume.restrict W] g k)
    (hG_norm : ∀ k, ‖G k‖ ≤ C₂) (hG_cauchy : CauchySeq (fun k ↦ G (σ k))) :
    ∃ H : ℕ → Lp ℝ s (volume.restrict W),
      (∀ k, (H k : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) =ᵐ[volume.restrict W]
        fun x ↦ f k x + g k x) ∧
      (∀ k, ‖H k‖ ≤ C₁ + C₂) ∧ CauchySeq (fun k ↦ H (σ k)) := by
  refine ⟨fun k ↦ F k + G k, fun k ↦ ?_,
    fun k ↦ (norm_add_le (F k) (G k)).trans (add_le_add (hF_norm k) (hG_norm k)),
    CauchySeq.add hF_cauchy hG_cauchy⟩
  filter_upwards [Lp.coeFn_add (F k) (G k), hF_ae k, hG_ae k] with x h1 h2 h3
  rw [h1, Pi.add_apply, h2, h3]

private lemma lp_sub {m : ℕ} {W : Set (EuclideanSpace ℝ (Fin (m + 1)))} {s : ℝ≥0∞}
    [Fact (1 ≤ s)] {σ : ℕ → ℕ}
    {f g : ℕ → EuclideanSpace ℝ (Fin (m + 1)) → ℝ} {C₁ C₂ : ℝ}
    (F : ℕ → Lp ℝ s (volume.restrict W))
    (hF_ae : ∀ k, (F k : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) =ᵐ[volume.restrict W] f k)
    (hF_norm : ∀ k, ‖F k‖ ≤ C₁) (hF_cauchy : CauchySeq (fun k ↦ F (σ k)))
    (G : ℕ → Lp ℝ s (volume.restrict W))
    (hG_ae : ∀ k, (G k : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) =ᵐ[volume.restrict W] g k)
    (hG_norm : ∀ k, ‖G k‖ ≤ C₂) (hG_cauchy : CauchySeq (fun k ↦ G (σ k))) :
    ∃ H : ℕ → Lp ℝ s (volume.restrict W),
      (∀ k, (H k : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) =ᵐ[volume.restrict W]
        fun x ↦ f k x - g k x) ∧
      (∀ k, ‖H k‖ ≤ C₁ + C₂) ∧ CauchySeq (fun k ↦ H (σ k)) := by
  refine ⟨fun k ↦ F k - G k, fun k ↦ ?_,
    fun k ↦ (norm_sub_le (F k) (G k)).trans (add_le_add (hF_norm k) (hG_norm k)),
    (by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨N₁, hN₁⟩ := Metric.cauchySeq_iff.1 hF_cauchy (ε / 2) (half_pos hε)
      obtain ⟨N₂, hN₂⟩ := Metric.cauchySeq_iff.1 hG_cauchy (ε / 2) (half_pos hε)
      refine ⟨max N₁ N₂, fun k hk j hj ↦ ?_⟩
      have h1 := hN₁ k ((le_max_left _ _).trans hk) j ((le_max_left _ _).trans hj)
      have h2 := hN₂ k ((le_max_right _ _).trans hk) j ((le_max_right _ _).trans hj)
      rw [dist_eq_norm] at h1 h2 ⊢
      have hsub : (F (σ k) - G (σ k)) - (F (σ j) - G (σ j)) =
          (F (σ k) - F (σ j)) - (G (σ k) - G (σ j)) := by abel
      rw [hsub]
      exact (norm_sub_le _ _).trans_lt ((add_lt_add h1 h2).trans_eq (add_halves ε)))⟩
  filter_upwards [Lp.coeFn_sub (F k) (G k), hF_ae k, hG_ae k] with x h1 h2 h3
  rw [h1, Pi.sub_apply, h2, h3]

end LpSeqHelpers

/-! ## Section 3: `Dir2Seq` Structure and Algebraic Closure -/

section Dir2SeqDefs

/-- A sequence `seq : ℕ → EuclideanSpace ℝ (Fin (m + 1)) → ℝ` satisfies
`Dir2Seq W s σ P C₁ C₂ seq` if every `seq k` is `C²` on `W`, `(seq k)` has uniform `C¹` bound
`C₁` and `C¹` uniform Cauchy convergence along `σ`, and every second-order coordinate derivative
`(p, q) ∈ P` has `Lp ℝ s (volume.restrict W)` representatives with norm at most `C₂` and Cauchy
convergence in `L^s` along `σ`. -/
structure Dir2Seq {m : ℕ} (W : Opens (EuclideanSpace ℝ (Fin (m + 1)))) (s : ℝ≥0∞) [Fact (1 ≤ s)]
    (σ : ℕ → ℕ) (P : Set (Fin (m + 1) × Fin (m + 1))) (C₁ C₂ : ℝ)
    (seq : ℕ → EuclideanSpace ℝ (Fin (m + 1)) → ℝ) : Prop where
  /-- Nonnegativity of the `C¹` bound. -/
  c1_nonneg : 0 ≤ C₁
  /-- Nonnegativity of the `L^s` second-derivative bound. -/
  c2_nonneg : 0 ≤ C₂
  /-- Each iterate is `C²` on `W`. -/
  contDiff : ∀ k, ContDiffOn ℝ 2 (seq k) W
  /-- Uniform `C¹` bound `C₁` on `W`. -/
  c1_bound : ∀ k, ∀ i ≤ 1, ∀ x ∈ (W : Set (EuclideanSpace ℝ (Fin (m + 1)))),
    ‖iteratedFDeriv ℝ i (seq k) x‖ ≤ C₁
  /-- Uniform `C¹` Cauchy convergence on `W` along `σ`. -/
  c1_cauchy : ∀ i ≤ 1, ∀ ε > 0, ∃ N : ℕ, ∀ k ≥ N, ∀ j ≥ N,
    ∀ x ∈ (W : Set (EuclideanSpace ℝ (Fin (m + 1)))),
      ‖iteratedFDeriv ℝ i (seq (σ k)) x - iteratedFDeriv ℝ i (seq (σ j)) x‖ ≤ ε
  /-- Directional `W^{2,s}` bounds (`C₂`) and Cauchy convergence along `σ` for `(p, q) ∈ P`. -/
  lp_dir : ∀ pq ∈ P,
    ∃ F : ℕ → Lp ℝ s (volume.restrict (W : Set (EuclideanSpace ℝ (Fin (m + 1))))),
      (∀ k, (F k : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) =ᵐ[
          volume.restrict (W : Set (EuclideanSpace ℝ (Fin (m + 1))))]
        fun x ↦ iteratedFDeriv ℝ 2 (seq k) x ![eBasis m pq.1, eBasis m pq.2]) ∧
      (∀ k, ‖F k‖ ≤ C₂) ∧
      CauchySeq (fun k ↦ F (σ k))

namespace Dir2Seq

private lemma c0_bound {m : ℕ} {W : Opens (EuclideanSpace ℝ (Fin (m + 1)))} {s : ℝ≥0∞}
    [Fact (1 ≤ s)] {σ : ℕ → ℕ} {P : Set (Fin (m + 1) × Fin (m + 1))} {C₁ C₂ : ℝ}
    {seq : ℕ → EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (h : Dir2Seq W s σ P C₁ C₂ seq) :
    ∀ k, ∀ x ∈ (W : Set (EuclideanSpace ℝ (Fin (m + 1)))), |seq k x| ≤ C₁ := fun k x hx ↦ by
  simpa only [iteratedFDeriv_zero_eq_comp, Real.norm_eq_abs, Function.comp_apply,
    LinearIsometryEquiv.norm_map] using h.c1_bound k 0 (Nat.zero_le 1) x hx

private lemma c0_cauchy {m : ℕ} {W : Opens (EuclideanSpace ℝ (Fin (m + 1)))} {s : ℝ≥0∞}
    [Fact (1 ≤ s)] {σ : ℕ → ℕ} {P : Set (Fin (m + 1) × Fin (m + 1))} {C₁ C₂ : ℝ}
    {seq : ℕ → EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (h : Dir2Seq W s σ P C₁ C₂ seq) :
    ∀ ε > 0, ∃ N : ℕ, ∀ k ≥ N, ∀ j ≥ N,
      ∀ x ∈ (W : Set (EuclideanSpace ℝ (Fin (m + 1)))),
        |seq (σ k) x - seq (σ j) x| ≤ ε := by
  intro ε hε
  obtain ⟨N, hN⟩ := h.c1_cauchy 0 (Nat.zero_le 1) ε hε
  refine ⟨N, fun k hk j hj x hx ↦ ?_⟩
  have h0 : ‖iteratedFDeriv ℝ 0 (seq (σ k)) x - iteratedFDeriv ℝ 0 (seq (σ j)) x‖ =
      |seq (σ k) x - seq (σ j) x| := by
    rw [iteratedFDeriv_zero_eq_comp, iteratedFDeriv_zero_eq_comp, Function.comp_apply,
      Function.comp_apply, ← map_sub, LinearIsometryEquiv.norm_map, Real.norm_eq_abs]
  rw [← h0]
  exact hN k hk j hj x hx

private lemma d1_bound {m : ℕ} {W : Opens (EuclideanSpace ℝ (Fin (m + 1)))} {s : ℝ≥0∞}
    [Fact (1 ≤ s)] {σ : ℕ → ℕ} {P : Set (Fin (m + 1) × Fin (m + 1))} {C₁ C₂ : ℝ}
    {seq : ℕ → EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (h : Dir2Seq W s σ P C₁ C₂ seq) (p : Fin (m + 1)) :
    ∀ k, ∀ x ∈ (W : Set (EuclideanSpace ℝ (Fin (m + 1)))),
      |fderiv ℝ (seq k) x (eBasis m p)| ≤ C₁ := fun k x hx ↦ by
  have h1 := h.c1_bound k 1 le_rfl x hx
  rw [norm_iteratedFDeriv_one] at h1
  calc |fderiv ℝ (seq k) x (eBasis m p)|
      = ‖fderiv ℝ (seq k) x (eBasis m p)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖fderiv ℝ (seq k) x‖ * ‖eBasis m p‖ := ContinuousLinearMap.le_opNorm _ _
    _ = ‖fderiv ℝ (seq k) x‖ := by simp [eBasis_def, PiLp.norm_single]
    _ ≤ C₁ := h1

private lemma norm_fderiv_sub_le_iteratedFDeriv_one {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f g : E → ℝ) (x : E) :
    ‖fderiv ℝ f x - fderiv ℝ g x‖ ≤ ‖iteratedFDeriv ℝ 1 f x - iteratedFDeriv ℝ 1 g x‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
  rw [sub_apply]
  have heq : fderiv ℝ f x v - fderiv ℝ g x v =
      (iteratedFDeriv ℝ 1 f x - iteratedFDeriv ℝ 1 g x) ![v] := by
    simp [iteratedFDeriv_one_apply]
  rw [heq]
  calc ‖(iteratedFDeriv ℝ 1 f x - iteratedFDeriv ℝ 1 g x) ![v]‖
      ≤ ‖iteratedFDeriv ℝ 1 f x - iteratedFDeriv ℝ 1 g x‖ * ∏ _i : Fin 1, ‖v‖ :=
        ContinuousMultilinearMap.le_opNorm _ _
    _ = ‖iteratedFDeriv ℝ 1 f x - iteratedFDeriv ℝ 1 g x‖ * ‖v‖ := by simp

private lemma norm_iteratedFDeriv_one_sub_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f g : E → ℝ) (x : E) :
    ‖iteratedFDeriv ℝ 1 f x - iteratedFDeriv ℝ 1 g x‖ ≤ ‖fderiv ℝ f x - fderiv ℝ g x‖ := by
  refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _) fun v ↦ ?_
  have heq : (iteratedFDeriv ℝ 1 f x - iteratedFDeriv ℝ 1 g x) v =
      (fderiv ℝ f x - fderiv ℝ g x) (v 0) := by
    simp [iteratedFDeriv_one_apply]
  rw [heq]
  calc ‖(fderiv ℝ f x - fderiv ℝ g x) (v 0)‖
      ≤ ‖fderiv ℝ f x - fderiv ℝ g x‖ * ‖v 0‖ := ContinuousLinearMap.le_opNorm _ _
    _ = ‖fderiv ℝ f x - fderiv ℝ g x‖ * ∏ i : Fin 1, ‖v i‖ := by simp

private lemma d1_cauchy {m : ℕ} {W : Opens (EuclideanSpace ℝ (Fin (m + 1)))} {s : ℝ≥0∞}
    [Fact (1 ≤ s)] {σ : ℕ → ℕ} {P : Set (Fin (m + 1) × Fin (m + 1))} {C₁ C₂ : ℝ}
    {seq : ℕ → EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (h : Dir2Seq W s σ P C₁ C₂ seq) (p : Fin (m + 1)) :
    ∀ ε > 0, ∃ N : ℕ, ∀ k ≥ N, ∀ j ≥ N,
      ∀ x ∈ (W : Set (EuclideanSpace ℝ (Fin (m + 1)))),
        |fderiv ℝ (seq (σ k)) x (eBasis m p) - fderiv ℝ (seq (σ j)) x (eBasis m p)| ≤ ε := by
  intro ε hε
  obtain ⟨N, hN⟩ := h.c1_cauchy 1 le_rfl ε hε
  refine ⟨N, fun k hk j hj x hx ↦ ?_⟩
  have h1 := (norm_fderiv_sub_le_iteratedFDeriv_one (seq (σ k)) (seq (σ j)) x).trans
    (hN k hk j hj x hx)
  rw [← sub_apply, ← Real.norm_eq_abs]
  calc ‖(fderiv ℝ (seq (σ k)) x - fderiv ℝ (seq (σ j)) x) (eBasis m p)‖
      ≤ ‖fderiv ℝ (seq (σ k)) x - fderiv ℝ (seq (σ j)) x‖ * ‖eBasis m p‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ = ‖fderiv ℝ (seq (σ k)) x - fderiv ℝ (seq (σ j)) x‖ := by
        simp [eBasis_def, PiLp.norm_single]
    _ ≤ ε := h1

/-- Congruence on `W` preserves `Dir2Seq`. -/
theorem congr {m : ℕ} {W : Opens (EuclideanSpace ℝ (Fin (m + 1)))} {s : ℝ≥0∞}
    [Fact (1 ≤ s)] {σ : ℕ → ℕ} {P : Set (Fin (m + 1) × Fin (m + 1))} {C₁ C₂ : ℝ}
    {seq₁ seq₂ : ℕ → EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (h : Dir2Seq W s σ P C₁ C₂ seq₁)
    (heq : ∀ k, EqOn (seq₁ k) (seq₂ k) (W : Set (EuclideanSpace ℝ (Fin (m + 1))))) :
    Dir2Seq W s σ P C₁ C₂ seq₂ := by
  have hid : ∀ k i, ∀ x ∈ (W : Set (EuclideanSpace ℝ (Fin (m + 1)))),
      iteratedFDeriv ℝ i (seq₂ k) x = iteratedFDeriv ℝ i (seq₁ k) x := fun k i x hx ↦ by
    have hev : seq₂ k =ᶠ[𝓝 x] seq₁ k :=
      eventually_of_mem (W.isOpen.mem_nhds hx) fun y hy ↦ (heq k hy).symm
    exact (hev.iteratedFDeriv ℝ i).eq_of_nhds
  refine
    { c1_nonneg := h.c1_nonneg
      c2_nonneg := h.c2_nonneg
      contDiff := fun k ↦ (h.contDiff k).congr fun x hx ↦ (heq k hx).symm
      c1_bound := fun k i hi x hx ↦ (hid k i x hx).symm ▸ h.c1_bound k i hi x hx
      c1_cauchy := fun i hi ε hε ↦ by
        obtain ⟨N, hN⟩ := h.c1_cauchy i hi ε hε
        refine ⟨N, fun k hk j hj x hx ↦ ?_⟩
        rw [hid (σ k) i x hx, hid (σ j) i x hx]
        exact hN k hk j hj x hx
      lp_dir := fun pq hpq ↦ by
        obtain ⟨F, hF_ae, hF_norm, hF_cauchy⟩ := h.lp_dir pq hpq
        refine ⟨F, fun k ↦ ?_, hF_norm, hF_cauchy⟩
        filter_upwards [hF_ae k, ae_restrict_mem W.isOpen.measurableSet] with x hx1 hxW
        rw [hx1, hid k 2 x hxW] }

/-- Monotonicity of `Dir2Seq` in the index set `P`. -/
theorem mono {m : ℕ} {W : Opens (EuclideanSpace ℝ (Fin (m + 1)))} {s : ℝ≥0∞}
    [Fact (1 ≤ s)] {σ : ℕ → ℕ} {P₁ P₂ : Set (Fin (m + 1) × Fin (m + 1))} {C₁ C₂ : ℝ}
    {seq : ℕ → EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (h : Dir2Seq W s σ P₁ C₁ C₂ seq) (hsub : P₂ ⊆ P₁) :
    Dir2Seq W s σ P₂ C₁ C₂ seq where
  c1_nonneg := h.c1_nonneg
  c2_nonneg := h.c2_nonneg
  contDiff := h.contDiff
  c1_bound := h.c1_bound
  c1_cauchy := h.c1_cauchy
  lp_dir pq hpq := h.lp_dir pq (hsub hpq)

/-- Weakening the uniform constants `C₁, C₂` preserves `Dir2Seq`. -/
theorem weaken {m : ℕ} {W : Opens (EuclideanSpace ℝ (Fin (m + 1)))} {s : ℝ≥0∞}
    [Fact (1 ≤ s)] {σ : ℕ → ℕ} {P : Set (Fin (m + 1) × Fin (m + 1))}
    {C₁ C₂ C₁' C₂' : ℝ} {seq : ℕ → EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (h : Dir2Seq W s σ P C₁ C₂ seq) (h1 : C₁ ≤ C₁') (h2 : C₂ ≤ C₂') :
    Dir2Seq W s σ P C₁' C₂' seq where
  c1_nonneg := h.c1_nonneg.trans h1
  c2_nonneg := h.c2_nonneg.trans h2
  contDiff := h.contDiff
  c1_bound k i hi x hx := (h.c1_bound k i hi x hx).trans h1
  c1_cauchy := h.c1_cauchy
  lp_dir pq hpq := by
    obtain ⟨F, hF_ae, hF_norm, hF_cauchy⟩ := h.lp_dir pq hpq
    exact ⟨F, hF_ae, fun k ↦ (hF_norm k).trans h2, hF_cauchy⟩

/-- Constant sequences satisfy `Dir2Seq` on any index set `P`. -/
theorem const {m : ℕ} (W : Opens (EuclideanSpace ℝ (Fin (m + 1)))) (s : ℝ≥0∞)
    [Fact (1 ≤ s)] (σ : ℕ → ℕ) (P : Set (Fin (m + 1) × Fin (m + 1))) (c : ℝ) :
    Dir2Seq W s σ P |c| 0 (fun _ _ ↦ c) where
  c1_nonneg := abs_nonneg c
  c2_nonneg := le_rfl
  contDiff _ := contDiffOn_const
  c1_bound _ i hi _ _ := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hi with rfl | rfl
    · simp [iteratedFDeriv_zero_eq_comp]
    · simp
  c1_cauchy i _ ε hε := ⟨0, fun _ _ _ _ _ _ ↦ by simp only [sub_self, norm_zero]; exact hε.le⟩
  lp_dir _ _ := ⟨fun _ ↦ 0,
    fun _ ↦ by
      filter_upwards [Lp.coeFn_zero ℝ s
        (volume.restrict (W : Set (EuclideanSpace ℝ (Fin (m + 1)))))] with x hx
      rw [hx]
      simp [iteratedFDeriv_two_apply],
    fun _ ↦ by simp, cauchySeq_const 0⟩

/-- Scalar multiplication preserves `Dir2Seq`. -/
theorem smul {m : ℕ} {W : Opens (EuclideanSpace ℝ (Fin (m + 1)))} {s : ℝ≥0∞}
    [Fact (1 ≤ s)] {σ : ℕ → ℕ} {P : Set (Fin (m + 1) × Fin (m + 1))} {C₁ C₂ : ℝ}
    {seq : ℕ → EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (c : ℝ) (h : Dir2Seq W s σ P C₁ C₂ seq) :
    Dir2Seq W s σ P (|c| * C₁) (|c| * C₂) (fun k x ↦ c * seq k x) := by
  have hi_sm : ∀ k i, i ≤ 2 → ∀ x ∈ (W : Set (EuclideanSpace ℝ (Fin (m + 1)))),
      iteratedFDeriv ℝ i (fun y ↦ c * seq k y) x =
        c • iteratedFDeriv ℝ i (seq k) x := fun k i hi2 x hx ↦ by
    have hcd : ContDiffAt ℝ i (seq k) x :=
      ((h.contDiff k).of_le (by exact_mod_cast hi2)).contDiffAt (W.isOpen.mem_nhds hx)
    have hfun : (fun y ↦ c * seq k y) = c • seq k := rfl
    rw [hfun]
    exact iteratedFDeriv_const_smul_apply hcd
  refine
    { c1_nonneg := mul_nonneg (abs_nonneg c) h.c1_nonneg
      c2_nonneg := mul_nonneg (abs_nonneg c) h.c2_nonneg
      contDiff := fun k ↦ (h.contDiff k).const_smul c
      c1_bound := fun k i hi x hx ↦ ?_
      c1_cauchy := ?_
      lp_dir := ?_ }
  · rw [hi_sm k i (hi.trans (by omega : 1 ≤ 2)) x hx, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (h.c1_bound k i hi x hx) (abs_nonneg c)
  · intro i hi ε hε
    obtain ⟨N, hN⟩ := h.c1_cauchy i hi (ε / (|c| + 1)) (by positivity)
    refine ⟨N, fun k hk j hj x hx ↦ ?_⟩
    rw [hi_sm (σ k) i (hi.trans (by omega : 1 ≤ 2)) x hx,
      hi_sm (σ j) i (hi.trans (by omega : 1 ≤ 2)) x hx, ← smul_sub, norm_smul, Real.norm_eq_abs]
    calc |c| * ‖iteratedFDeriv ℝ i (seq (σ k)) x - iteratedFDeriv ℝ i (seq (σ j)) x‖
        ≤ |c| * (ε / (|c| + 1)) := mul_le_mul_of_nonneg_left (hN k hk j hj x hx) (abs_nonneg c)
      _ ≤ (|c| + 1) * (ε / (|c| + 1)) :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)
      _ = ε := mul_div_cancel₀ ε (by positivity)
  · intro pq hpq
    obtain ⟨F, hF_ae, hF_norm, hF_cauchy⟩ := h.lp_dir pq hpq
    obtain ⟨G, hG_ae, hG_norm, hG_cauchy⟩ := lp_smul c F hF_ae hF_norm hF_cauchy
    refine ⟨G, fun k ↦ ?_, hG_norm, hG_cauchy⟩
    filter_upwards [hG_ae k, ae_restrict_mem W.isOpen.measurableSet] with x hx1 hxW
    rw [hx1, hi_sm k 2 le_rfl x hxW]
    rfl

/-- Negation preserves `Dir2Seq`. -/
theorem neg {m : ℕ} {W : Opens (EuclideanSpace ℝ (Fin (m + 1)))} {s : ℝ≥0∞}
    [Fact (1 ≤ s)] {σ : ℕ → ℕ} {P : Set (Fin (m + 1) × Fin (m + 1))} {C₁ C₂ : ℝ}
    {seq : ℕ → EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (h : Dir2Seq W s σ P C₁ C₂ seq) :
    Dir2Seq W s σ P C₁ C₂ (fun k x ↦ -seq k x) := by
  have hsm := h.smul (-1)
  rw [abs_neg, abs_one, one_mul, one_mul] at hsm
  exact hsm.congr fun k x _ ↦ by ring

/-- Addition preserves `Dir2Seq`. -/
theorem add {m : ℕ} {W : Opens (EuclideanSpace ℝ (Fin (m + 1)))} {s : ℝ≥0∞}
    [Fact (1 ≤ s)] {σ : ℕ → ℕ} {P : Set (Fin (m + 1) × Fin (m + 1))} {C₁₁ C₁₂ C₂₁ C₂₂ : ℝ}
    {seq₁ seq₂ : ℕ → EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (h₁ : Dir2Seq W s σ P C₁₁ C₁₂ seq₁) (h₂ : Dir2Seq W s σ P C₂₁ C₂₂ seq₂) :
    Dir2Seq W s σ P (C₁₁ + C₂₁) (C₁₂ + C₂₂) (fun k x ↦ seq₁ k x + seq₂ k x) := by
  have hi_add : ∀ k i, i ≤ 2 → ∀ x ∈ (W : Set (EuclideanSpace ℝ (Fin (m + 1)))),
      iteratedFDeriv ℝ i (fun y ↦ seq₁ k y + seq₂ k y) x =
        iteratedFDeriv ℝ i (seq₁ k) x + iteratedFDeriv ℝ i (seq₂ k) x := fun k i hi2 x hx ↦ by
    have hc1 : ContDiffAt ℝ i (seq₁ k) x :=
      ((h₁.contDiff k).of_le (by exact_mod_cast hi2)).contDiffAt (W.isOpen.mem_nhds hx)
    have hc2 : ContDiffAt ℝ i (seq₂ k) x :=
      ((h₂.contDiff k).of_le (by exact_mod_cast hi2)).contDiffAt (W.isOpen.mem_nhds hx)
    exact iteratedFDeriv_add_apply hc1 hc2
  refine
    { c1_nonneg := add_nonneg h₁.c1_nonneg h₂.c1_nonneg
      c2_nonneg := add_nonneg h₁.c2_nonneg h₂.c2_nonneg
      contDiff := fun k ↦ (h₁.contDiff k).add (h₂.contDiff k)
      c1_bound := fun k i hi x hx ↦ ?_
      c1_cauchy := ?_
      lp_dir := ?_ }
  · rw [hi_add k i (hi.trans (by omega : 1 ≤ 2)) x hx]
    exact (norm_add_le _ _).trans (add_le_add (h₁.c1_bound k i hi x hx) (h₂.c1_bound k i hi x hx))
  · intro i hi ε hε
    obtain ⟨N₁, hN₁⟩ := h₁.c1_cauchy i hi (ε / 2) (half_pos hε)
    obtain ⟨N₂, hN₂⟩ := h₂.c1_cauchy i hi (ε / 2) (half_pos hε)
    refine ⟨max N₁ N₂, fun k hk j hj x hx ↦ ?_⟩
    rw [hi_add (σ k) i (hi.trans (by omega : 1 ≤ 2)) x hx,
      hi_add (σ j) i (hi.trans (by omega : 1 ≤ 2)) x hx]
    have hsplit : (iteratedFDeriv ℝ i (seq₁ (σ k)) x + iteratedFDeriv ℝ i (seq₂ (σ k)) x) -
        (iteratedFDeriv ℝ i (seq₁ (σ j)) x + iteratedFDeriv ℝ i (seq₂ (σ j)) x) =
        (iteratedFDeriv ℝ i (seq₁ (σ k)) x - iteratedFDeriv ℝ i (seq₁ (σ j)) x) +
        (iteratedFDeriv ℝ i (seq₂ (σ k)) x - iteratedFDeriv ℝ i (seq₂ (σ j)) x) := by abel
    rw [hsplit]
    exact (norm_add_le _ _).trans
      ((add_le_add (hN₁ k ((le_max_left _ _).trans hk) j ((le_max_left _ _).trans hj) x hx)
        (hN₂ k ((le_max_right _ _).trans hk) j ((le_max_right _ _).trans hj) x hx)).trans_eq
        (add_halves ε))
  · intro pq hpq
    obtain ⟨F₁, hF₁_ae, hF₁_norm, hF₁_cauchy⟩ := h₁.lp_dir pq hpq
    obtain ⟨F₂, hF₂_ae, hF₂_norm, hF₂_cauchy⟩ := h₂.lp_dir pq hpq
    obtain ⟨H, hH_ae, hH_norm, hH_cauchy⟩ :=
      lp_add F₁ hF₁_ae hF₁_norm hF₁_cauchy F₂ hF₂_ae hF₂_norm hF₂_cauchy
    refine ⟨H, fun k ↦ ?_, hH_norm, hH_cauchy⟩
    filter_upwards [hH_ae k, ae_restrict_mem W.isOpen.measurableSet] with x hx1 hxW
    rw [hx1, hi_add k 2 le_rfl x hxW]
    rfl

/-- Subtraction preserves `Dir2Seq`. -/
theorem sub {m : ℕ} {W : Opens (EuclideanSpace ℝ (Fin (m + 1)))} {s : ℝ≥0∞}
    [Fact (1 ≤ s)] {σ : ℕ → ℕ} {P : Set (Fin (m + 1) × Fin (m + 1))} {C₁₁ C₁₂ C₂₁ C₂₂ : ℝ}
    {seq₁ seq₂ : ℕ → EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (h₁ : Dir2Seq W s σ P C₁₁ C₁₂ seq₁) (h₂ : Dir2Seq W s σ P C₂₁ C₂₂ seq₂) :
    Dir2Seq W s σ P (C₁₁ + C₂₁) (C₁₂ + C₂₂) (fun k x ↦ seq₁ k x - seq₂ k x) :=
  (h₁.add h₂.neg).congr fun k x _ ↦ by ring

/-- Finite sums preserve `Dir2Seq` with summed bounds. -/
theorem sum {m : ℕ} {W : Opens (EuclideanSpace ℝ (Fin (m + 1)))} {s : ℝ≥0∞}
    [Fact (1 ≤ s)] {σ : ℕ → ℕ} {P : Set (Fin (m + 1) × Fin (m + 1))} {ι : Type*}
    (S : Finset ι) {C₁ C₂ : ι → ℝ}
    {seq : ι → ℕ → EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (h : ∀ a ∈ S, Dir2Seq W s σ P (C₁ a) (C₂ a) (seq a)) :
    Dir2Seq W s σ P (∑ a ∈ S, C₁ a) (∑ a ∈ S, C₂ a) (fun k x ↦ ∑ a ∈ S, seq a k x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using const W s σ P 0
  | @insert a s' ha ih =>
    have hsum : ∀ k, EqOn (fun x ↦ seq a k x + ∑ b ∈ s', seq b k x)
        (fun x ↦ ∑ b ∈ insert a s', seq b k x)
        (W : Set (EuclideanSpace ℝ (Fin (m + 1)))) := fun k x _ ↦ by
      dsimp only
      rw [Finset.sum_insert ha]
    have hadd := (h a (Finset.mem_insert_self a s')).add
      (ih fun b hb ↦ h b (Finset.mem_insert_of_mem hb))
    rw [← Finset.sum_insert ha, ← Finset.sum_insert ha] at hadd
    exact hadd.congr hsum

/-- Multiplication preserves `Dir2Seq` on bounded open sets for `1 ≤ s < ∞` with uniform
output bounds depending only on `(W, s, M₁, C₁, M₂, C₂)`. -/
theorem mul {m : ℕ} {W : Opens (EuclideanSpace ℝ (Fin (m + 1)))}
    (hWb : Bornology.IsBounded (W : Set (EuclideanSpace ℝ (Fin (m + 1)))))
    {s : ℝ≥0∞} [Fact (1 ≤ s)] (hs_top : s ≠ ⊤)
    (P : Set (Fin (m + 1) × Fin (m + 1))) {M₁ C₁ M₂ C₂ : ℝ}
    (hM₁ : 0 ≤ M₁) (hC₁ : 0 ≤ C₁) (hM₂ : 0 ≤ M₂) (hC₂ : 0 ≤ C₂) :
    ∃ M' C' : ℝ, 0 ≤ M' ∧ 0 ≤ C' ∧
      ∀ {σ : ℕ → ℕ} {seq₁ seq₂ : ℕ → EuclideanSpace ℝ (Fin (m + 1)) → ℝ},
        Dir2Seq W s σ P M₁ C₁ seq₁ → Dir2Seq W s σ P M₂ C₂ seq₂ →
        Dir2Seq W s σ P M' C' (fun k x ↦ seq₁ k x * seq₂ k x) := by
  let vp : ℝ := ((volume.restrict (W : Set (EuclideanSpace ℝ (Fin (m + 1))))) univ ^
    (1 / s.toReal)).toReal
  let M' : ℝ := max (M₁ * M₂) (2 * M₁ * M₂)
  let C' : ℝ := M₂ * C₁ + M₁ * M₂ * vp + (M₁ * M₂ * vp + M₁ * C₂)
  refine ⟨M', C', by positivity, by positivity, fun {σ seq₁ seq₂} h₁ h₂ ↦ ?_⟩
  have hb₀₁ := h₁.c0_bound
  have hb₀₂ := h₂.c0_bound
  have hc_cauchy₁ := h₁.c0_cauchy
  have hc_cauchy₂ := h₂.c0_cauchy
  have hf_diff : ∀ k x, x ∈ (W : Set (EuclideanSpace ℝ (Fin (m + 1)))) →
      fderiv ℝ (fun y ↦ seq₁ k y * seq₂ k y) x =
        seq₁ k x • fderiv ℝ (seq₂ k) x + seq₂ k x • fderiv ℝ (seq₁ k) x := fun k x hx ↦ by
    have hd1 : DifferentiableAt ℝ (seq₁ k) x :=
      (((h₁.contDiff k).of_le (by norm_num)).contDiffAt
        (W.isOpen.mem_nhds hx)).differentiableAt one_ne_zero
    have hd2 : DifferentiableAt ℝ (seq₂ k) x :=
      (((h₂.contDiff k).of_le (by norm_num)).contDiffAt
        (W.isOpen.mem_nhds hx)).differentiableAt one_ne_zero
    exact (hd1.hasFDerivAt.mul hd2.hasFDerivAt).fderiv
  refine
    { c1_nonneg := by positivity
      c2_nonneg := by positivity
      contDiff := fun k ↦ (h₁.contDiff k).mul (h₂.contDiff k)
      c1_bound := fun k i hi x hx ↦ ?_
      c1_cauchy := ?_
      lp_dir := ?_ }
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hi with rfl | rfl
    · rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul (hb₀₁ k x hx) (hb₀₂ k x hx) (abs_nonneg _) hM₁).trans
        (le_max_left _ _)
    · rw [norm_iteratedFDeriv_one, hf_diff k x hx]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        ← norm_iteratedFDeriv_one (𝕜 := ℝ), ← norm_iteratedFDeriv_one (𝕜 := ℝ)]
      have hsum : M₁ * M₂ + M₂ * M₁ = 2 * M₁ * M₂ := by ring
      exact ((add_le_add
        (mul_le_mul (hb₀₁ k x hx) (h₂.c1_bound k 1 le_rfl x hx) (norm_nonneg _) hM₁)
        (mul_le_mul (hb₀₂ k x hx) (h₁.c1_bound k 1 le_rfl x hx) (norm_nonneg _) hM₂)).trans_eq
        hsum).trans (le_max_right _ _)
  · intro i hi ε hε
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hi with rfl | rfl
    · obtain ⟨Ka, hKa⟩ := hc_cauchy₁ (ε / (2 * (M₂ + 1))) (by positivity)
      obtain ⟨Kb, hKb⟩ := hc_cauchy₂ (ε / (2 * (M₁ + 1))) (by positivity)
      refine ⟨max Ka Kb, fun k hk j hj x hx ↦ ?_⟩
      have h0 : ‖iteratedFDeriv ℝ 0 (fun y ↦ seq₁ (σ k) y * seq₂ (σ k) y) x -
          iteratedFDeriv ℝ 0 (fun y ↦ seq₁ (σ j) y * seq₂ (σ j) y) x‖ =
          |seq₁ (σ k) x * seq₂ (σ k) x - seq₁ (σ j) x * seq₂ (σ j) x| := by
        rw [iteratedFDeriv_zero_eq_comp, iteratedFDeriv_zero_eq_comp, Function.comp_apply,
          Function.comp_apply, ← map_sub, LinearIsometryEquiv.norm_map, Real.norm_eq_abs]
      rw [h0]
      refine (prod_sub_abs_le _ _ _ _).trans ?_
      have h1 := hKa k ((le_max_left _ _).trans hk) j ((le_max_left _ _).trans hj) x hx
      have h2 := hKb k ((le_max_right _ _).trans hk) j ((le_max_right _ _).trans hj) x hx
      have h1' : |seq₁ (σ k) x - seq₁ (σ j) x| * |seq₂ (σ j) x| ≤ ε / 2 := by
        have hm := mul_le_mul h1 ((hb₀₂ (σ j) x hx).trans (le_add_of_nonneg_right zero_le_one))
          (abs_nonneg _) (by positivity)
        have he : (ε / (2 * (M₂ + 1))) * (M₂ + 1) = ε / 2 := by field_simp
        exact hm.trans_eq he
      have h2' : |seq₁ (σ k) x| * |seq₂ (σ k) x - seq₂ (σ j) x| ≤ ε / 2 := by
        have hm := mul_le_mul ((hb₀₁ (σ k) x hx).trans (le_add_of_nonneg_right zero_le_one)) h2
          (abs_nonneg _) (by positivity)
        have he : (M₁ + 1) * (ε / (2 * (M₁ + 1))) = ε / 2 := by field_simp
        exact hm.trans_eq he
      linarith
    · let δ : ℝ := ε / (2 * (M₁ + M₂ + M₁ + M₂ + 1))
      have hδ : 0 < δ := by positivity
      obtain ⟨Ka, hKa⟩ := hc_cauchy₁ δ hδ
      obtain ⟨Kb, hKb⟩ := hc_cauchy₂ δ hδ
      obtain ⟨Kc, hKc⟩ := h₁.c1_cauchy 1 le_rfl δ hδ
      obtain ⟨Kd, hKd⟩ := h₂.c1_cauchy 1 le_rfl δ hδ
      refine ⟨max (max Ka Kb) (max Kc Kd), fun k hk j hj x hx ↦ ?_⟩
      refine (norm_iteratedFDeriv_one_sub_le _ _ x).trans ?_
      rw [hf_diff (σ k) x hx, hf_diff (σ j) x hx]
      have hsplit : (seq₁ (σ k) x • fderiv ℝ (seq₂ (σ k)) x +
            seq₂ (σ k) x • fderiv ℝ (seq₁ (σ k)) x) -
          (seq₁ (σ j) x • fderiv ℝ (seq₂ (σ j)) x +
            seq₂ (σ j) x • fderiv ℝ (seq₁ (σ j)) x) =
          ((seq₁ (σ k) x - seq₁ (σ j) x) • fderiv ℝ (seq₂ (σ k)) x +
            seq₁ (σ j) x • (fderiv ℝ (seq₂ (σ k)) x - fderiv ℝ (seq₂ (σ j)) x)) +
          ((seq₂ (σ k) x - seq₂ (σ j) x) • fderiv ℝ (seq₁ (σ k)) x +
            seq₂ (σ j) x • (fderiv ℝ (seq₁ (σ k)) x - fderiv ℝ (seq₁ (σ j)) x)) := by
        simp only [sub_smul, smul_sub]; abel
      rw [hsplit]
      have hka := hKa k (((le_max_left Ka Kb).trans (le_max_left _ _)).trans hk)
        j (((le_max_left Ka Kb).trans (le_max_left _ _)).trans hj) x hx
      have hkb := hKb k (((le_max_right Ka Kb).trans (le_max_left _ _)).trans hk)
        j (((le_max_right Ka Kb).trans (le_max_left _ _)).trans hj) x hx
      have hkc := (norm_fderiv_sub_le_iteratedFDeriv_one _ _ x).trans
        (hKc k (((le_max_left Kc Kd).trans (le_max_right _ _)).trans hk)
          j (((le_max_left Kc Kd).trans (le_max_right _ _)).trans hj) x hx)
      have hkd := (norm_fderiv_sub_le_iteratedFDeriv_one _ _ x).trans
        (hKd k (((le_max_right Kc Kd).trans (le_max_right _ _)).trans hk)
          j (((le_max_right Kc Kd).trans (le_max_right _ _)).trans hj) x hx)
      have hd₁ : ∀ r, ‖fderiv ℝ (seq₁ r) x‖ ≤ M₁ := fun r ↦ by
        rw [← norm_iteratedFDeriv_one]; exact h₁.c1_bound r 1 le_rfl x hx
      have hd₂ : ∀ r, ‖fderiv ℝ (seq₂ r) x‖ ≤ M₂ := fun r ↦ by
        rw [← norm_iteratedFDeriv_one]; exact h₂.c1_bound r 1 le_rfl x hx
      calc ‖((seq₁ (σ k) x - seq₁ (σ j) x) • fderiv ℝ (seq₂ (σ k)) x +
              seq₁ (σ j) x • (fderiv ℝ (seq₂ (σ k)) x - fderiv ℝ (seq₂ (σ j)) x)) +
            ((seq₂ (σ k) x - seq₂ (σ j) x) • fderiv ℝ (seq₁ (σ k)) x +
              seq₂ (σ j) x • (fderiv ℝ (seq₁ (σ k)) x - fderiv ℝ (seq₁ (σ j)) x))‖
          ≤ (‖(seq₁ (σ k) x - seq₁ (σ j) x) • fderiv ℝ (seq₂ (σ k)) x‖ +
              ‖seq₁ (σ j) x • (fderiv ℝ (seq₂ (σ k)) x - fderiv ℝ (seq₂ (σ j)) x)‖) +
            (‖(seq₂ (σ k) x - seq₂ (σ j) x) • fderiv ℝ (seq₁ (σ k)) x‖ +
              ‖seq₂ (σ j) x • (fderiv ℝ (seq₁ (σ k)) x - fderiv ℝ (seq₁ (σ j)) x)‖) :=
            (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (norm_add_le _ _))
        _ ≤ (δ * M₂ + M₁ * δ) + (δ * M₁ + M₂ * δ) := by
            simp only [norm_smul, Real.norm_eq_abs]
            exact add_le_add
              (add_le_add (mul_le_mul hka (hd₂ _) (norm_nonneg _) hδ.le)
                (mul_le_mul (hb₀₁ _ x hx) hkd (norm_nonneg _) hM₁))
              (add_le_add (mul_le_mul hkb (hd₁ _) (norm_nonneg _) hδ.le)
                (mul_le_mul (hb₀₂ _ x hx) hkc (norm_nonneg _) hM₂))
        _ ≤ 2 * (M₁ + M₂ + M₁ + M₂ + 1) * δ := by
            nlinarith [hδ.le]
        _ = ε := by dsimp only [δ]; field_simp
  · intro pq hpq
    obtain ⟨F₁, hF₁_ae, hF₁_norm, hF₁_cauchy⟩ := h₁.lp_dir pq hpq
    obtain ⟨F₂, hF₂_ae, hF₂_norm, hF₂_cauchy⟩ := h₂.lp_dir pq hpq
    have hg2_m : ∀ k, AEStronglyMeasurable (seq₂ k)
        (volume.restrict (W : Set (EuclideanSpace ℝ (Fin (m + 1))))) := fun k ↦
      (h₂.contDiff k).continuousOn.aestronglyMeasurable W.isOpen.measurableSet
    have hg1_m : ∀ k, AEStronglyMeasurable (seq₁ k)
        (volume.restrict (W : Set (EuclideanSpace ℝ (Fin (m + 1))))) := fun k ↦
      (h₁.contDiff k).continuousOn.aestronglyMeasurable W.isOpen.measurableSet
    obtain ⟨G₁, hG₁_ae, hG₁_norm, hG₁_cauchy⟩ := lp_c0_mul W.isOpen hM₂ hC₁ hg2_m hb₀₂
      hc_cauchy₂ F₁ hF₁_norm hF₁_cauchy
    obtain ⟨G₂, hG₂_ae, hG₂_norm, hG₂_cauchy⟩ := lp_c0_mul W.isOpen hM₁ hC₂ hg1_m hb₀₁
      hc_cauchy₁ F₂ hF₂_norm hF₂_cauchy
    let p1 : ℕ → EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun k x ↦
      fderiv ℝ (seq₁ k) x (eBasis m pq.2) * fderiv ℝ (seq₂ k) x (eBasis m pq.1)
    let p2 : ℕ → EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun k x ↦
      fderiv ℝ (seq₁ k) x (eBasis m pq.1) * fderiv ℝ (seq₂ k) x (eBasis m pq.2)
    have hm_d1 : ∀ (sq : ℕ → EuclideanSpace ℝ (Fin (m + 1)) → ℝ),
        (∀ k, ContDiffOn ℝ 2 (sq k) W) →
        ∀ q k, AEStronglyMeasurable (fun x ↦ fderiv ℝ (sq k) x (eBasis m q))
          (volume.restrict (W : Set (EuclideanSpace ℝ (Fin (m + 1))))) := fun sq hcd q k ↦ by
      have hfd : ContDiffOn ℝ 1 (fderiv ℝ (sq k)) W :=
        (hcd k).fderiv_of_isOpen W.isOpen (m := 1) (by norm_num)
      let ev := ContinuousLinearMap.apply ℝ ℝ (eBasis m q)
      exact (ev.contDiff.comp_contDiffOn hfd).continuousOn.aestronglyMeasurable
        W.isOpen.measurableSet
    obtain ⟨H₁, hH₁_ae, hH₁_norm, hH₁_cauchy⟩ := lp_c0_const W.isOpen hWb hs_top
      (mul_nonneg hM₁ hM₂)
      (fun k ↦ (hm_d1 seq₁ h₁.contDiff pq.2 k).mul (hm_d1 seq₂ h₂.contDiff pq.1 k))
      (fun k x hx ↦ by
        dsimp only [Pi.mul_apply]
        rw [abs_mul]
        exact mul_le_mul (h₁.d1_bound pq.2 k x hx) (h₂.d1_bound pq.1 k x hx) (abs_nonneg _) hM₁)
      (fun ε hε ↦ by
        obtain ⟨Ka, hKa⟩ := h₁.d1_cauchy pq.2 (ε / (2 * (M₂ + 1))) (by positivity)
        obtain ⟨Kb, hKb⟩ := h₂.d1_cauchy pq.1 (ε / (2 * (M₁ + 1))) (by positivity)
        refine ⟨max Ka Kb, fun k hk j hj x hx ↦ (prod_sub_abs_le _ _ _ _).trans ?_⟩
        have h1 := hKa k ((le_max_left _ _).trans hk) j ((le_max_left _ _).trans hj) x hx
        have h2 := hKb k ((le_max_right _ _).trans hk) j ((le_max_right _ _).trans hj) x hx
        have h1' : |fderiv ℝ (seq₁ (σ k)) x (eBasis m pq.2) -
              fderiv ℝ (seq₁ (σ j)) x (eBasis m pq.2)| *
              |fderiv ℝ (seq₂ (σ j)) x (eBasis m pq.1)| ≤ ε / 2 := by
          have hm := mul_le_mul h1
            ((h₂.d1_bound pq.1 (σ j) x hx).trans (le_add_of_nonneg_right zero_le_one))
            (abs_nonneg _) (by positivity)
          have he : (ε / (2 * (M₂ + 1))) * (M₂ + 1) = ε / 2 := by field_simp
          exact hm.trans_eq he
        have h2' : |fderiv ℝ (seq₁ (σ k)) x (eBasis m pq.2)| *
              |fderiv ℝ (seq₂ (σ k)) x (eBasis m pq.1) -
              fderiv ℝ (seq₂ (σ j)) x (eBasis m pq.1)| ≤ ε / 2 := by
          have hm := mul_le_mul
            ((h₁.d1_bound pq.2 (σ k) x hx).trans (le_add_of_nonneg_right zero_le_one)) h2
            (abs_nonneg _) (by positivity)
          have he : (M₁ + 1) * (ε / (2 * (M₁ + 1))) = ε / 2 := by field_simp
          exact hm.trans_eq he
        linarith)
    obtain ⟨H₂, hH₂_ae, hH₂_norm, hH₂_cauchy⟩ := lp_c0_const W.isOpen hWb hs_top
      (mul_nonneg hM₁ hM₂)
      (fun k ↦ (hm_d1 seq₁ h₁.contDiff pq.1 k).mul (hm_d1 seq₂ h₂.contDiff pq.2 k))
      (fun k x hx ↦ by
        dsimp only [Pi.mul_apply]
        rw [abs_mul]
        exact mul_le_mul (h₁.d1_bound pq.1 k x hx) (h₂.d1_bound pq.2 k x hx) (abs_nonneg _) hM₁)
      (fun ε hε ↦ by
        obtain ⟨Ka, hKa⟩ := h₁.d1_cauchy pq.1 (ε / (2 * (M₂ + 1))) (by positivity)
        obtain ⟨Kb, hKb⟩ := h₂.d1_cauchy pq.2 (ε / (2 * (M₁ + 1))) (by positivity)
        refine ⟨max Ka Kb, fun k hk j hj x hx ↦ (prod_sub_abs_le _ _ _ _).trans ?_⟩
        have h1 := hKa k ((le_max_left _ _).trans hk) j ((le_max_left _ _).trans hj) x hx
        have h2 := hKb k ((le_max_right _ _).trans hk) j ((le_max_right _ _).trans hj) x hx
        have h1' : |fderiv ℝ (seq₁ (σ k)) x (eBasis m pq.1) -
              fderiv ℝ (seq₁ (σ j)) x (eBasis m pq.1)| *
              |fderiv ℝ (seq₂ (σ j)) x (eBasis m pq.2)| ≤ ε / 2 := by
          have hm := mul_le_mul h1
            ((h₂.d1_bound pq.2 (σ j) x hx).trans (le_add_of_nonneg_right zero_le_one))
            (abs_nonneg _) (by positivity)
          have he : (ε / (2 * (M₂ + 1))) * (M₂ + 1) = ε / 2 := by field_simp
          exact hm.trans_eq he
        have h2' : |fderiv ℝ (seq₁ (σ k)) x (eBasis m pq.1)| *
              |fderiv ℝ (seq₂ (σ k)) x (eBasis m pq.2) -
              fderiv ℝ (seq₂ (σ j)) x (eBasis m pq.2)| ≤ ε / 2 := by
          have hm := mul_le_mul
            ((h₁.d1_bound pq.1 (σ k) x hx).trans (le_add_of_nonneg_right zero_le_one)) h2
            (abs_nonneg _) (by positivity)
          have he : (M₁ + 1) * (ε / (2 * (M₁ + 1))) = ε / 2 := by field_simp
          exact hm.trans_eq he
        linarith)
    obtain ⟨S₁, hS₁_ae, hS₁_norm, hS₁_cauchy⟩ :=
      lp_add G₁ hG₁_ae hG₁_norm hG₁_cauchy H₁ hH₁_ae hH₁_norm hH₁_cauchy
    obtain ⟨S₂, hS₂_ae, hS₂_norm, hS₂_cauchy⟩ :=
      lp_add H₂ hH₂_ae hH₂_norm hH₂_cauchy G₂ hG₂_ae hG₂_norm hG₂_cauchy
    obtain ⟨S, hS_ae, hS_norm, hS_cauchy⟩ :=
      lp_add S₁ hS₁_ae hS₁_norm hS₁_cauchy S₂ hS₂_ae hS₂_norm hS₂_cauchy
    refine ⟨S, fun k ↦ ?_, hS_norm, hS_cauchy⟩
    filter_upwards [hS_ae k, hF₁_ae k, hF₂_ae k, ae_restrict_mem W.isOpen.measurableSet]
      with x hSx hF1x hF2x hxW
    have hmul : (iteratedFDeriv ℝ 2 (fun y ↦ seq₁ k y * seq₂ k y) x)
        ![eBasis m pq.1, eBasis m pq.2] =
        (iteratedFDeriv ℝ 2 (seq₁ k) x) ![eBasis m pq.1, eBasis m pq.2] * seq₂ k x +
        (fderiv ℝ (seq₁ k) x) (eBasis m pq.2) * (fderiv ℝ (seq₂ k) x) (eBasis m pq.1) +
        (fderiv ℝ (seq₁ k) x) (eBasis m pq.1) * (fderiv ℝ (seq₂ k) x) (eBasis m pq.2) +
        seq₁ k x * (iteratedFDeriv ℝ 2 (seq₂ k) x) ![eBasis m pq.1, eBasis m pq.2] :=
      iteratedFDeriv_two_mul W.isOpen (h₁.contDiff k) (h₂.contDiff k) hxW
        (eBasis m pq.1) (eBasis m pq.2)
    rw [hSx, hmul, ← hF1x, ← hF2x]
    simp only [Pi.mul_apply]
    ring

/-- Finite products preserve `Dir2Seq` on bounded open sets for `1 ≤ s < ∞` with uniform
output bounds depending only on `(W, s, S, M, C)`. -/
theorem finset_prod {m : ℕ} {W : Opens (EuclideanSpace ℝ (Fin (m + 1)))}
    (hWb : Bornology.IsBounded (W : Set (EuclideanSpace ℝ (Fin (m + 1)))))
    {s : ℝ≥0∞} [Fact (1 ≤ s)] (hs_top : s ≠ ⊤)
    (P : Set (Fin (m + 1) × Fin (m + 1))) {ι : Type*} (S : Finset ι) {M C : ι → ℝ}
    (hM : ∀ a ∈ S, 0 ≤ M a) (hC : ∀ a ∈ S, 0 ≤ C a) :
    ∃ M' C' : ℝ, 0 ≤ M' ∧ 0 ≤ C' ∧
      ∀ {σ : ℕ → ℕ} {seq : ι → ℕ → EuclideanSpace ℝ (Fin (m + 1)) → ℝ},
        (∀ a ∈ S, Dir2Seq W s σ P (M a) (C a) (seq a)) →
        Dir2Seq W s σ P M' C' (fun k x ↦ ∏ a ∈ S, seq a k x) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨|1|, 0, abs_nonneg 1, le_rfl, fun h ↦ ?_⟩
    simpa using const W s _ P 1
  | @insert a s' ha ih =>
    obtain ⟨Ms, Cs, hMs, hCs, his⟩ :=
      ih (fun b hb ↦ hM b (Finset.mem_insert_of_mem hb))
        (fun b hb ↦ hC b (Finset.mem_insert_of_mem hb))
    obtain ⟨M', C', hM', hC', hmul⟩ := mul hWb hs_top P
      (hM a (Finset.mem_insert_self a s')) (hC a (Finset.mem_insert_self a s')) hMs hCs
    refine ⟨M', C', hM', hC', fun {σ seq} h ↦ ?_⟩
    have hprod : ∀ k, EqOn (fun x ↦ seq a k x * ∏ b ∈ s', seq b k x)
        (fun x ↦ ∏ b ∈ insert a s', seq b k x)
        (W : Set (EuclideanSpace ℝ (Fin (m + 1)))) := fun k x _ ↦ by
      dsimp only
      rw [Finset.prod_insert ha]
    exact (hmul (h a (Finset.mem_insert_self a s'))
      (his fun b hb ↦ h b (Finset.mem_insert_of_mem hb))).congr hprod

/-- Matrix determinants preserve `Dir2Seq` on bounded open sets for `1 ≤ s < ∞` with uniform
output bounds. -/
theorem matrixDet {m d : ℕ} {W : Opens (EuclideanSpace ℝ (Fin (m + 1)))}
    (hWb : Bornology.IsBounded (W : Set (EuclideanSpace ℝ (Fin (m + 1)))))
    {s : ℝ≥0∞} [Fact (1 ≤ s)] (hs_top : s ≠ ⊤)
    (P : Set (Fin (m + 1) × Fin (m + 1))) {M C : Fin d → Fin d → ℝ}
    (hM : ∀ i j : Fin d, 0 ≤ M i j) (hC : ∀ i j : Fin d, 0 ≤ C i j) :
    ∃ M' C' : ℝ, 0 ≤ M' ∧ 0 ≤ C' ∧
      ∀ {σ : ℕ → ℕ} {A : ℕ → EuclideanSpace ℝ (Fin (m + 1)) → Matrix (Fin d) (Fin d) ℝ},
        (∀ i j : Fin d, Dir2Seq W s σ P (M i j) (C i j) (fun k x ↦ A k x i j)) →
        Dir2Seq W s σ P M' C' (fun k x ↦ (A k x).det) := by
  have hex : ∀ τ : Equiv.Perm (Fin d),
      ∃ Mτ Cτ : ℝ, 0 ≤ Mτ ∧ 0 ≤ Cτ ∧
        ∀ {σ : ℕ → ℕ} {A : ℕ → EuclideanSpace ℝ (Fin (m + 1)) → Matrix (Fin d) (Fin d) ℝ},
          (∀ i j : Fin d, Dir2Seq W s σ P (M i j) (C i j) (fun k x ↦ A k x i j)) →
          Dir2Seq W s σ P Mτ Cτ
            (fun k x ↦ ((Equiv.Perm.sign τ : ℤ) : ℝ) * ∏ i : Fin d, A k x (τ i) i) := by
    intro τ
    obtain ⟨Mp, Cp, hMp, hCp, hprod⟩ := finset_prod hWb hs_top P Finset.univ
      (fun i _ ↦ hM (τ i) i) (fun i _ ↦ hC (τ i) i)
    refine ⟨|((Equiv.Perm.sign τ : ℤ) : ℝ)| * Mp,
      |((Equiv.Perm.sign τ : ℤ) : ℝ)| * Cp,
      mul_nonneg (abs_nonneg _) hMp, mul_nonneg (abs_nonneg _) hCp,
      fun hA ↦ (hprod fun i _ ↦ hA (τ i) i).smul _⟩
  choose Mτ Cτ hMτ hCτ hterm using hex
  refine ⟨∑ τ : Equiv.Perm (Fin d), Mτ τ, ∑ τ : Equiv.Perm (Fin d), Cτ τ,
    Finset.sum_nonneg fun τ _ ↦ hMτ τ, Finset.sum_nonneg fun τ _ ↦ hCτ τ, fun hA ↦ ?_⟩
  refine (sum Finset.univ fun τ _ ↦ hterm τ hA).congr fun k x _ ↦ ?_
  dsimp only
  rw [Matrix.det_apply]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> simp [h]

/-- Matrix adjugate entries preserve `Dir2Seq` on bounded open sets for `1 ≤ s < ∞` with uniform
output bounds. -/
theorem matrixAdjugate {m d : ℕ} {W : Opens (EuclideanSpace ℝ (Fin (m + 1)))}
    (hWb : Bornology.IsBounded (W : Set (EuclideanSpace ℝ (Fin (m + 1)))))
    {s : ℝ≥0∞} [Fact (1 ≤ s)] (hs_top : s ≠ ⊤)
    (P : Set (Fin (m + 1) × Fin (m + 1))) {M C : Fin d → Fin d → ℝ}
    (hM : ∀ r c : Fin d, 0 ≤ M r c) (hC : ∀ r c : Fin d, 0 ≤ C r c) (i j : Fin d) :
    ∃ M' C' : ℝ, 0 ≤ M' ∧ 0 ≤ C' ∧
      ∀ {σ : ℕ → ℕ} {A : ℕ → EuclideanSpace ℝ (Fin (m + 1)) → Matrix (Fin d) (Fin d) ℝ},
        (∀ r c : Fin d, Dir2Seq W s σ P (M r c) (C r c) (fun k x ↦ A k x r c)) →
        Dir2Seq W s σ P M' C' (fun k x ↦ (A k x).adjugate i j) := by
  let M' : Fin d → Fin d → ℝ := fun r c ↦
    if r = j then |(Pi.single i (1 : ℝ) : Fin d → ℝ) c| else M r c
  let C' : Fin d → Fin d → ℝ := fun r c ↦ if r = j then 0 else C r c
  have hM' : ∀ r c : Fin d, 0 ≤ M' r c := fun r c ↦ by
    dsimp only [M']; split_ifs <;> [exact abs_nonneg _; exact hM r c]
  have hC' : ∀ r c : Fin d, 0 ≤ C' r c := fun r c ↦ by
    dsimp only [C']; split_ifs <;> [exact le_rfl; exact hC r c]
  obtain ⟨Mo, Co, hMo, hCo, hdet⟩ := matrixDet hWb hs_top P hM' hC'
  refine ⟨Mo, Co, hMo, hCo, fun {σ A} hA ↦ ?_⟩
  let A' : ℕ → EuclideanSpace ℝ (Fin (m + 1)) → Matrix (Fin d) (Fin d) ℝ :=
    fun k x ↦ (A k x).updateRow j (Pi.single i (1 : ℝ) : Fin d → ℝ)
  have hA' : ∀ r c : Fin d, Dir2Seq W s σ P (M' r c) (C' r c) (fun k x ↦ A' k x r c) :=
    fun r c ↦ by
      dsimp only [M', C']
      by_cases hr : r = j
      · subst hr
        simp only [ite_true]
        exact (const W s σ P ((Pi.single i (1 : ℝ) : Fin d → ℝ) c)).congr
          fun k x _ ↦ by simp [A']
      · simp only [hr, ite_false]
        exact (hA r c).congr fun k x _ ↦ by simp [A', Matrix.updateRow_ne hr]
  exact (hdet hA').congr fun k x _ ↦ (Matrix.adjugate_apply (A k x) i j).symm

/-- Reciprocals of uniformly nonvanishing `Dir2Seq` sequences preserve `Dir2Seq` with uniform
output bounds. -/
theorem inv {m : ℕ} {W : Opens (EuclideanSpace ℝ (Fin (m + 1)))}
    (hWb : Bornology.IsBounded (W : Set (EuclideanSpace ℝ (Fin (m + 1)))))
    {s : ℝ≥0∞} [Fact (1 ≤ s)] (hs_top : s ≠ ⊤)
    (P : Set (Fin (m + 1) × Fin (m + 1))) {c₀ M₁ C₂ : ℝ}
    (hc₀ : 0 < c₀) (hM₁ : 0 ≤ M₁) (hC₂ : 0 ≤ C₂) :
    ∃ M' C' : ℝ, 0 ≤ M' ∧ 0 ≤ C' ∧
      ∀ {σ : ℕ → ℕ} {seq : ℕ → EuclideanSpace ℝ (Fin (m + 1)) → ℝ},
        Dir2Seq W s σ P M₁ C₂ seq →
        (∀ k, ∀ x ∈ (W : Set (EuclideanSpace ℝ (Fin (m + 1)))), c₀ ≤ |seq k x|) →
        Dir2Seq W s σ P M' C' (fun k x ↦ (seq k x)⁻¹) := by
  let vp : ℝ := ((volume.restrict (W : Set (EuclideanSpace ℝ (Fin (m + 1))))) univ ^
    (1 / s.toReal)).toReal
  let M' : ℝ := max c₀⁻¹ (c₀⁻¹ ^ 2 * M₁)
  let C' : ℝ := 2 * c₀⁻¹ ^ 3 * M₁ * M₁ * vp + c₀⁻¹ ^ 2 * C₂
  refine ⟨M', C', by positivity, by positivity, fun {σ seq} h hbd ↦ ?_⟩
  have hne : ∀ k, ∀ x ∈ (W : Set (EuclideanSpace ℝ (Fin (m + 1)))), seq k x ≠ 0 := fun k x hx ↦
    abs_pos.1 (lt_of_lt_of_le hc₀ (hbd k x hx))
  have hinv_le : ∀ k, ∀ x ∈ (W : Set (EuclideanSpace ℝ (Fin (m + 1)))), |(seq k x)⁻¹| ≤ c₀⁻¹ :=
    fun k x hx ↦ by rw [abs_inv]; exact inv_anti₀ hc₀ (hbd k x hx)
  have hd_le : ∀ k, ∀ x ∈ (W : Set (EuclideanSpace ℝ (Fin (m + 1)))), ‖fderiv ℝ (seq k) x‖ ≤ M₁ :=
    fun k x hx ↦ by rw [← norm_iteratedFDeriv_one]; exact h.c1_bound k 1 le_rfl x hx
  have hf_diff : ∀ k x, x ∈ (W : Set (EuclideanSpace ℝ (Fin (m + 1)))) →
      fderiv ℝ (fun y ↦ (seq k y)⁻¹) x = (-(seq k x ^ 2)⁻¹) • fderiv ℝ (seq k) x := fun k x hx ↦ by
    have hdx : DifferentiableAt ℝ (seq k) x :=
      (((h.contDiff k).of_le (by norm_num)).contDiffAt
        (W.isOpen.mem_nhds hx)).differentiableAt one_ne_zero
    exact ((hasDerivAt_inv (hne k x hx)).comp_hasFDerivAt x hdx.hasFDerivAt).fderiv
  have hinv_cauchy : ∀ ε > 0, ∃ N : ℕ, ∀ k ≥ N, ∀ j ≥ N,
      ∀ x ∈ (W : Set (EuclideanSpace ℝ (Fin (m + 1)))),
        |(seq (σ k) x)⁻¹ - (seq (σ j) x)⁻¹| ≤ ε := fun ε hε ↦ by
    obtain ⟨N, hN⟩ := h.c0_cauchy (c₀ ^ 2 * ε) (by positivity)
    refine ⟨N, fun k hk j hj x hx ↦ ?_⟩
    have hneq : (seq (σ k) x)⁻¹ - (seq (σ j) x)⁻¹ =
        (seq (σ j) x - seq (σ k) x) / (seq (σ k) x * seq (σ j) x) := by
      field_simp [hne (σ k) x hx, hne (σ j) x hx]
    rw [hneq, abs_div, abs_sub_comm, abs_mul]
    have hden : c₀ ^ 2 ≤ |seq (σ k) x| * |seq (σ j) x| := by
      rw [sq]; exact mul_le_mul (hbd _ x hx) (hbd _ x hx) hc₀.le (abs_nonneg _)
    calc |seq (σ k) x - seq (σ j) x| / (|seq (σ k) x| * |seq (σ j) x|)
        ≤ (c₀ ^ 2 * ε) / c₀ ^ 2 :=
          div_le_div₀ (by positivity) (hN k hk j hj x hx) (by positivity) hden
      _ = ε := by field_simp [hc₀.ne']
  have hinv2_cauchy : ∀ ε > 0, ∃ N : ℕ, ∀ k ≥ N, ∀ j ≥ N,
      ∀ x ∈ (W : Set (EuclideanSpace ℝ (Fin (m + 1)))),
        |(seq (σ k) x)⁻¹ ^ 2 - (seq (σ j) x)⁻¹ ^ 2| ≤ ε := fun ε hε ↦ by
    obtain ⟨N, hN⟩ := hinv_cauchy (ε / (2 * (c₀⁻¹ + 1))) (by positivity)
    refine ⟨N, fun k hk j hj x hx ↦ ?_⟩
    have heq : (seq (σ k) x)⁻¹ ^ 2 - (seq (σ j) x)⁻¹ ^ 2 =
        ((seq (σ k) x)⁻¹ - (seq (σ j) x)⁻¹) * ((seq (σ k) x)⁻¹ + (seq (σ j) x)⁻¹) := by ring
    rw [heq, abs_mul]
    have hadd : |(seq (σ k) x)⁻¹ + (seq (σ j) x)⁻¹| ≤ 2 * (c₀⁻¹ + 1) := by
      calc |(seq (σ k) x)⁻¹ + (seq (σ j) x)⁻¹|
          ≤ |(seq (σ k) x)⁻¹| + |(seq (σ j) x)⁻¹| := abs_add_le _ _
        _ ≤ c₀⁻¹ + c₀⁻¹ := add_le_add (hinv_le _ x hx) (hinv_le _ x hx)
        _ ≤ 2 * (c₀⁻¹ + 1) := by linarith
    calc |(seq (σ k) x)⁻¹ - (seq (σ j) x)⁻¹| * |(seq (σ k) x)⁻¹ + (seq (σ j) x)⁻¹|
        ≤ (ε / (2 * (c₀⁻¹ + 1))) * (2 * (c₀⁻¹ + 1)) :=
          mul_le_mul (hN k hk j hj x hx) hadd (abs_nonneg _) (by positivity)
      _ = ε := div_mul_cancel₀ ε (by positivity)
  refine
    { c1_nonneg := by positivity
      c2_nonneg := by positivity
      contDiff := fun k ↦ (h.contDiff k).inv (hne k)
      c1_bound := fun k i hi x hx ↦ ?_
      c1_cauchy := ?_
      lp_dir := ?_ }
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hi with rfl | rfl
    · rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
      exact (hinv_le k x hx).trans (le_max_left _ _)
    · rw [norm_iteratedFDeriv_one, hf_diff k x hx, norm_smul, Real.norm_eq_abs, abs_neg,
        abs_inv, abs_pow, ← inv_pow]
      exact (mul_le_mul (pow_le_pow_left₀ (by positivity) (inv_anti₀ hc₀ (hbd k x hx)) 2)
        (hd_le k x hx) (norm_nonneg _) (by positivity)).trans (le_max_right _ _)
  · intro i hi ε hε
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hi with rfl | rfl
    · obtain ⟨N, hN⟩ := hinv_cauchy ε hε
      refine ⟨N, fun k hk j hj x hx ↦ ?_⟩
      have h0 : ‖iteratedFDeriv ℝ 0 (fun y ↦ (seq (σ k) y)⁻¹) x -
          iteratedFDeriv ℝ 0 (fun y ↦ (seq (σ j) y)⁻¹) x‖ =
          |(seq (σ k) x)⁻¹ - (seq (σ j) x)⁻¹| := by
        rw [iteratedFDeriv_zero_eq_comp, iteratedFDeriv_zero_eq_comp,
          Function.comp_apply, Function.comp_apply, ← map_sub,
          LinearIsometryEquiv.norm_map, Real.norm_eq_abs]
      rw [h0]
      exact hN k hk j hj x hx
    · obtain ⟨N₁, hN₁⟩ := h.c1_cauchy 1 le_rfl (ε / (2 * (c₀⁻¹ ^ 2 + 1))) (by positivity)
      obtain ⟨N₂, hN₂⟩ := hinv2_cauchy (ε / (2 * (M₁ + 1))) (by positivity)
      refine ⟨max N₁ N₂, fun k hk j hj x hx ↦ ?_⟩
      refine (norm_iteratedFDeriv_one_sub_le _ _ x).trans ?_
      rw [hf_diff (σ k) x hx, hf_diff (σ j) x hx]
      have heq_f : ∀ r, (-(seq r x ^ 2)⁻¹) • fderiv ℝ (seq r) x =
          (-((seq r x)⁻¹ ^ 2)) • fderiv ℝ (seq r) x := fun r ↦ by rw [inv_pow]
      rw [heq_f (σ k), heq_f (σ j)]
      have hsplit : (-((seq (σ k) x)⁻¹ ^ 2) • fderiv ℝ (seq (σ k)) x) -
            (-((seq (σ j) x)⁻¹ ^ 2) • fderiv ℝ (seq (σ j)) x) =
          (-((seq (σ k) x)⁻¹ ^ 2)) • (fderiv ℝ (seq (σ k)) x - fderiv ℝ (seq (σ j)) x) +
            ((seq (σ j) x)⁻¹ ^ 2 - (seq (σ k) x)⁻¹ ^ 2) • fderiv ℝ (seq (σ j)) x := by
        simp only [smul_sub, sub_smul, neg_smul]; abel
      rw [hsplit]
      have hd_sub := (norm_fderiv_sub_le_iteratedFDeriv_one _ _ x).trans
        (hN₁ k ((le_max_left _ _).trans hk) j ((le_max_left _ _).trans hj) x hx)
      have hsq_k : |-(seq (σ k) x)⁻¹ ^ 2| ≤ c₀⁻¹ ^ 2 := by
        rw [abs_neg, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hinv_le (σ k) x hx) 2
      have hsq_sub : |(seq (σ j) x)⁻¹ ^ 2 - (seq (σ k) x)⁻¹ ^ 2| ≤ ε / (2 * (M₁ + 1)) := by
        rw [abs_sub_comm]; exact hN₂ k ((le_max_right _ _).trans hk) j
          ((le_max_right _ _).trans hj) x hx
      calc ‖(-((seq (σ k) x)⁻¹ ^ 2)) • (fderiv ℝ (seq (σ k)) x - fderiv ℝ (seq (σ j)) x) +
            ((seq (σ j) x)⁻¹ ^ 2 - (seq (σ k) x)⁻¹ ^ 2) • fderiv ℝ (seq (σ j)) x‖
          ≤ ‖(-((seq (σ k) x)⁻¹ ^ 2)) • (fderiv ℝ (seq (σ k)) x - fderiv ℝ (seq (σ j)) x)‖ +
              ‖((seq (σ j) x)⁻¹ ^ 2 - (seq (σ k) x)⁻¹ ^ 2) • fderiv ℝ (seq (σ j)) x‖ :=
            norm_add_le _ _
        _ ≤ c₀⁻¹ ^ 2 * (ε / (2 * (c₀⁻¹ ^ 2 + 1))) + (ε / (2 * (M₁ + 1))) * M₁ := by
            simp only [norm_smul, Real.norm_eq_abs]
            exact add_le_add
              (mul_le_mul hsq_k hd_sub (norm_nonneg _) (by positivity))
              (mul_le_mul hsq_sub (hd_le (σ j) x hx) (norm_nonneg _) (by positivity))
        _ ≤ (c₀⁻¹ ^ 2 + 1) * (ε / (2 * (c₀⁻¹ ^ 2 + 1))) +
              (ε / (2 * (M₁ + 1))) * (M₁ + 1) :=
            add_le_add
              (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity))
              (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (by positivity))
        _ = ε := by field_simp; ring
  · intro pq hpq
    obtain ⟨F, hF_ae, hF_norm, hF_cauchy⟩ := h.lp_dir pq hpq
    have hinv2_m : ∀ k, AEStronglyMeasurable (fun x ↦ (seq k x)⁻¹ ^ 2)
        (volume.restrict (W : Set (EuclideanSpace ℝ (Fin (m + 1))))) := fun k ↦
      (((h.contDiff k).continuousOn.inv₀ (hne k)).pow 2).aestronglyMeasurable
        W.isOpen.measurableSet
    obtain ⟨G₂, hG₂_ae, hG₂_norm, hG₂_cauchy⟩ := lp_c0_mul W.isOpen (by positivity : 0 ≤ c₀⁻¹ ^ 2)
      hC₂ hinv2_m
      (fun k x hx ↦ by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hinv_le k x hx) 2)
      hinv2_cauchy F hF_norm hF_cauchy
    let p_fst : ℕ → EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun k x ↦
      2 * (seq k x)⁻¹ ^ 3 * fderiv ℝ (seq k) x (eBasis m pq.1) *
        fderiv ℝ (seq k) x (eBasis m pq.2)
    have hp_fst_m : ∀ k, AEStronglyMeasurable (p_fst k)
        (volume.restrict (W : Set (EuclideanSpace ℝ (Fin (m + 1))))) := fun k ↦ by
      have hfd : ContDiffOn ℝ 1 (fderiv ℝ (seq k)) W :=
        (h.contDiff k).fderiv_of_isOpen W.isOpen (m := 1) (by norm_num)
      let ev1 := ContinuousLinearMap.apply ℝ ℝ (eBasis m pq.1)
      let ev2 := ContinuousLinearMap.apply ℝ ℝ (eBasis m pq.2)
      have hm1 : AEStronglyMeasurable (fun x ↦ fderiv ℝ (seq k) x (eBasis m pq.1))
          (volume.restrict (W : Set (EuclideanSpace ℝ (Fin (m + 1))))) :=
        (ev1.contDiff.comp_contDiffOn hfd).continuousOn.aestronglyMeasurable
          W.isOpen.measurableSet
      have hm2 : AEStronglyMeasurable (fun x ↦ fderiv ℝ (seq k) x (eBasis m pq.2))
          (volume.restrict (W : Set (EuclideanSpace ℝ (Fin (m + 1))))) :=
        (ev2.contDiff.comp_contDiffOn hfd).continuousOn.aestronglyMeasurable
          W.isOpen.measurableSet
      have hmi : AEStronglyMeasurable (fun x ↦ (2 : ℝ) * (seq k x)⁻¹ ^ 3)
          (volume.restrict (W : Set (EuclideanSpace ℝ (Fin (m + 1))))) :=
        (continuousOn_const.mul (((h.contDiff k).continuousOn.inv₀
          (hne k)).pow 3)).aestronglyMeasurable W.isOpen.measurableSet
      exact (hmi.mul hm1).mul hm2
    have hinv3_b : ∀ k, ∀ x ∈ (W : Set (EuclideanSpace ℝ (Fin (m + 1)))),
        |2 * (seq k x)⁻¹ ^ 3| ≤ 2 * c₀⁻¹ ^ 3 := fun k x hx ↦ by
      rw [abs_mul, abs_of_pos two_pos, abs_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hinv_le k x hx) 3)
        two_pos.le
    have hinv3_c : ∀ ε > 0, ∃ N : ℕ, ∀ k ≥ N, ∀ j ≥ N,
        ∀ x ∈ (W : Set (EuclideanSpace ℝ (Fin (m + 1)))),
          |2 * (seq (σ k) x)⁻¹ ^ 3 - 2 * (seq (σ j) x)⁻¹ ^ 3| ≤ ε := fun ε hε ↦ by
      obtain ⟨N₁, hN₁⟩ := hinv_cauchy (ε / (4 * (c₀⁻¹ ^ 2 + 1))) (by positivity)
      obtain ⟨N₂, hN₂⟩ := hinv2_cauchy (ε / (4 * (c₀⁻¹ + 1))) (by positivity)
      refine ⟨max N₁ N₂, fun k hk j hj x hx ↦ ?_⟩
      have heq : 2 * (seq (σ k) x)⁻¹ ^ 3 - 2 * (seq (σ j) x)⁻¹ ^ 3 =
          2 * ((seq (σ k) x)⁻¹ * (seq (σ k) x)⁻¹ ^ 2 -
            (seq (σ j) x)⁻¹ * (seq (σ j) x)⁻¹ ^ 2) := by ring
      rw [heq, abs_mul, abs_of_pos two_pos]
      have hm := prod_sub_abs_le ((seq (σ k) x)⁻¹) ((seq (σ k) x)⁻¹ ^ 2)
        ((seq (σ j) x)⁻¹) ((seq (σ j) x)⁻¹ ^ 2)
      have h1 := hN₁ k ((le_max_left _ _).trans hk) j ((le_max_left _ _).trans hj) x hx
      have h2 := hN₂ k ((le_max_right _ _).trans hk) j ((le_max_right _ _).trans hj) x hx
      have hsq : |(seq (σ j) x)⁻¹ ^ 2| ≤ c₀⁻¹ ^ 2 := by
        rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hinv_le (σ j) x hx) 2
      have ht1 : |(seq (σ k) x)⁻¹ - (seq (σ j) x)⁻¹| * |(seq (σ j) x)⁻¹ ^ 2| ≤ ε / 4 := by
        have hm1 := mul_le_mul h1 (hsq.trans (le_add_of_nonneg_right zero_le_one))
          (abs_nonneg _) (by positivity)
        have h1e : (ε / (4 * (c₀⁻¹ ^ 2 + 1))) * (c₀⁻¹ ^ 2 + 1) = ε / 4 := by field_simp
        exact hm1.trans_eq h1e
      have ht2 : |(seq (σ k) x)⁻¹| * |(seq (σ k) x)⁻¹ ^ 2 - (seq (σ j) x)⁻¹ ^ 2| ≤ ε / 4 := by
        have hm2 := mul_le_mul ((hinv_le (σ k) x hx).trans (le_add_of_nonneg_right zero_le_one))
          h2 (abs_nonneg _) (by positivity)
        have h2e : (c₀⁻¹ + 1) * (ε / (4 * (c₀⁻¹ + 1))) = ε / 4 := by field_simp
        exact hm2.trans_eq h2e
      linarith
    obtain ⟨H₁, hH₁_ae, hH₁_norm, hH₁_cauchy⟩ := lp_c0_const W.isOpen hWb hs_top
      (mul_nonneg (mul_nonneg (by positivity : 0 ≤ 2 * c₀⁻¹ ^ 3) hM₁) hM₁) hp_fst_m
      (fun k x hx ↦ by
        dsimp only [p_fst]
        rw [abs_mul, abs_mul]
        exact mul_le_mul (mul_le_mul (hinv3_b k x hx) (h.d1_bound pq.1 k x hx) (abs_nonneg _)
          (by positivity)) (h.d1_bound pq.2 k x hx) (abs_nonneg _) (by positivity))
      (fun ε hε ↦ by
        let M3 := 2 * c₀⁻¹ ^ 3
        let δ := ε / (3 * (M3 * M₁ + M3 * M₁ + M₁ * M₁ + 1))
        obtain ⟨Ka, hKa⟩ := hinv3_c δ (by positivity)
        obtain ⟨Kb, hKb⟩ := h.d1_cauchy pq.1 δ (by positivity)
        obtain ⟨Kc, hKc⟩ := h.d1_cauchy pq.2 δ (by positivity)
        refine ⟨max Ka (max Kb Kc), fun k hk j hj x hx ↦ ?_⟩
        have hka := hKa k ((le_max_left _ _).trans hk) j ((le_max_left _ _).trans hj) x hx
        have hkb := hKb k (((le_max_left Kb Kc).trans (le_max_right _ _)).trans hk)
          j (((le_max_left Kb Kc).trans (le_max_right _ _)).trans hj) x hx
        have hkc := hKc k (((le_max_right Kb Kc).trans (le_max_right _ _)).trans hk)
          j (((le_max_right Kb Kc).trans (le_max_right _ _)).trans hj) x hx
        dsimp only [p_fst]
        have hstep1 := prod_sub_abs_le
          (2 * (seq (σ k) x)⁻¹ ^ 3 * fderiv ℝ (seq (σ k)) x (eBasis m pq.1))
          (fderiv ℝ (seq (σ k)) x (eBasis m pq.2))
          (2 * (seq (σ j) x)⁻¹ ^ 3 * fderiv ℝ (seq (σ j)) x (eBasis m pq.1))
          (fderiv ℝ (seq (σ j)) x (eBasis m pq.2))
        have hstep2 := prod_sub_abs_le
          (2 * (seq (σ k) x)⁻¹ ^ 3) (fderiv ℝ (seq (σ k)) x (eBasis m pq.1))
          (2 * (seq (σ j) x)⁻¹ ^ 3) (fderiv ℝ (seq (σ j)) x (eBasis m pq.1))
        calc |2 * (seq (σ k) x)⁻¹ ^ 3 * fderiv ℝ (seq (σ k)) x (eBasis m pq.1) *
                fderiv ℝ (seq (σ k)) x (eBasis m pq.2) -
              2 * (seq (σ j) x)⁻¹ ^ 3 * fderiv ℝ (seq (σ j)) x (eBasis m pq.1) *
                fderiv ℝ (seq (σ j)) x (eBasis m pq.2)|
            ≤ |2 * (seq (σ k) x)⁻¹ ^ 3 * fderiv ℝ (seq (σ k)) x (eBasis m pq.1) -
                  2 * (seq (σ j) x)⁻¹ ^ 3 * fderiv ℝ (seq (σ j)) x (eBasis m pq.1)| *
                |fderiv ℝ (seq (σ j)) x (eBasis m pq.2)| +
              |2 * (seq (σ k) x)⁻¹ ^ 3 * fderiv ℝ (seq (σ k)) x (eBasis m pq.1)| *
                |fderiv ℝ (seq (σ k)) x (eBasis m pq.2) -
                  fderiv ℝ (seq (σ j)) x (eBasis m pq.2)| := hstep1
          _ ≤ (δ * M₁ + M3 * δ) * M₁ + (M3 * M₁) * δ := by
              refine add_le_add (mul_le_mul (hstep2.trans ?_) (h.d1_bound pq.2 _ x hx)
                (abs_nonneg _) (by positivity))
                (mul_le_mul (by
                  rw [abs_mul]
                  exact mul_le_mul (hinv3_b _ x hx) (h.d1_bound pq.1 _ x hx)
                    (abs_nonneg _) (by positivity)) hkc (abs_nonneg _) (by positivity))
              exact add_le_add (mul_le_mul hka (h.d1_bound pq.1 _ x hx)
                  (abs_nonneg _) (by positivity))
                (mul_le_mul (hinv3_b _ x hx) hkb (abs_nonneg _) (by positivity))
          _ = (M₁ * M₁ + 2 * M3 * M₁) * δ := by ring
          _ ≤ 3 * (M3 * M₁ + M3 * M₁ + M₁ * M₁ + 1) * δ :=
              mul_le_mul_of_nonneg_right (by
                have hM3 : 0 ≤ M3 := by positivity
                nlinarith) (by positivity)
          _ = ε := by
              dsimp only [δ]
              exact mul_div_cancel₀ ε (by positivity))
    obtain ⟨S, hS_ae, hS_norm, hS_cauchy⟩ :=
      lp_sub H₁ hH₁_ae hH₁_norm hH₁_cauchy G₂ hG₂_ae hG₂_norm hG₂_cauchy
    refine ⟨S, fun k ↦ ?_, fun k ↦ (hS_norm k).trans_eq (by ring), hS_cauchy⟩
    filter_upwards [hS_ae k, hF_ae k, ae_restrict_mem W.isOpen.measurableSet] with x hSx hFx hxW
    have hinv2 := iteratedFDeriv_two_inv W.isOpen (h.contDiff k) (hne k) hxW
      (eBasis m pq.1) (eBasis m pq.2)
    rw [hSx, hinv2, ← hFx]

/-- Quotients by uniformly nonvanishing denominators preserve `Dir2Seq` with uniform output
bounds. -/
theorem div {m : ℕ} {W : Opens (EuclideanSpace ℝ (Fin (m + 1)))}
    (hWb : Bornology.IsBounded (W : Set (EuclideanSpace ℝ (Fin (m + 1)))))
    {s : ℝ≥0∞} [Fact (1 ≤ s)] (hs_top : s ≠ ⊤)
    (P : Set (Fin (m + 1) × Fin (m + 1))) {M₁ C₁ M₂ C₂ c₀ : ℝ}
    (hM₁ : 0 ≤ M₁) (hC₁ : 0 ≤ C₁) (hM₂ : 0 ≤ M₂) (hC₂ : 0 ≤ C₂) (hc₀ : 0 < c₀) :
    ∃ M' C' : ℝ, 0 ≤ M' ∧ 0 ≤ C' ∧
      ∀ {σ : ℕ → ℕ} {num den : ℕ → EuclideanSpace ℝ (Fin (m + 1)) → ℝ},
        Dir2Seq W s σ P M₁ C₁ num → Dir2Seq W s σ P M₂ C₂ den →
        (∀ k, ∀ x ∈ (W : Set (EuclideanSpace ℝ (Fin (m + 1)))), c₀ ≤ |den k x|) →
        Dir2Seq W s σ P M' C' (fun k x ↦ num k x / den k x) := by
  obtain ⟨Mi, Ci, hMi, hCi, hinv⟩ := inv hWb hs_top P hc₀ hM₂ hC₂
  obtain ⟨M', C', hM', hC', hmul⟩ := mul hWb hs_top P hM₁ hC₁ hMi hCi
  exact ⟨M', C', hM', hC', fun hnum hden hbd ↦
    (hmul hnum (hinv hden hbd)).congr fun _ _ _ ↦ (div_eq_mul_inv _ _).symm⟩

/-- Embed a `W^{2,s}(W)` sequence with uniform `C¹` bounds `M₁` and Cauchy convergence into
`Dir2Seq W s σ Set.univ M₁ C_w seq`. -/
theorem of_w2s_c1 {m : ℕ} {W : Opens (EuclideanSpace ℝ (Fin (m + 1)))} {s : ℝ≥0∞}
    [Fact (1 ≤ s)] {σ : ℕ → ℕ} {M₁ C_w : ℝ} (hM₁ : 0 ≤ M₁) (hC_w : 0 ≤ C_w)
    {seq : ℕ → EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (h_cd : ∀ k, ContDiffOn ℝ 2 (seq k) W)
    (h_c1 : ∀ k, ∀ i ≤ 1, ∀ x ∈ (W : Set (EuclideanSpace ℝ (Fin (m + 1)))),
      ‖iteratedFDeriv ℝ i (seq k) x‖ ≤ M₁)
    (h_c1c : ∀ i ≤ 1, ∀ ε > 0, ∃ N : ℕ, ∀ k ≥ N, ∀ j ≥ N,
      ∀ x ∈ (W : Set (EuclideanSpace ℝ (Fin (m + 1)))),
        ‖iteratedFDeriv ℝ i (seq (σ k)) x - iteratedFDeriv ℝ i (seq (σ j)) x‖ ≤ ε)
    (w_lp : ℕ → Wkp volume W s 2)
    (hw_val : ∀ k, (Wkp.value 2 (w_lp k) : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
      =ᵐ[volume.restrict (W : Set (EuclideanSpace ℝ (Fin (m + 1))))] seq k)
    (hw_norm : ∀ k, ‖w_lp k‖ ≤ C_w)
    (hw_cauchy : CauchySeq (fun k ↦ w_lp (σ k))) :
    Dir2Seq W s σ Set.univ M₁ C_w seq where
  c1_nonneg := hM₁
  c2_nonneg := hC_w
  contDiff := h_cd
  c1_bound := h_c1
  c1_cauchy := h_c1c
  lp_dir pq _ := by
    let H : ℕ → Lp (IteratedGradient (EuclideanSpace ℝ (Fin (m + 1))) 1) s
        (volume.restrict (W : Set (EuclideanSpace ℝ (Fin (m + 1))))) :=
      fun k ↦ Wkp.iteratedGradient 1 (w_lp k)
    have hH_ae : ∀ k,
        (H k : EuclideanSpace ℝ (Fin (m + 1)) →
          IteratedGradient (EuclideanSpace ℝ (Fin (m + 1))) 1) =ᵐ[
            volume.restrict (W : Set (EuclideanSpace ℝ (Fin (m + 1))))]
          iteratedGradientChain (seq k) 1 := fun k ↦
      Wkp.iteratedGradient_ae_eq_of_contDiffOn 1 (w_lp k) (h_cd k) (hw_val k)
    have hH_norm : ∀ k, ‖H k‖ ≤ C_w := fun k ↦
      (Wkp.norm_iteratedGradient_le 1 (w_lp k)).trans (hw_norm k)
    have hH_cauchy : CauchySeq (fun k ↦ H (σ k)) := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hw_cauchy ε hε
      refine ⟨N, fun k hk j hj ↦ ?_⟩
      have hsub : H (σ k) - H (σ j) = Wkp.iteratedGradient 1 (w_lp (σ k) - w_lp (σ j)) := by
        dsimp only [H]
        rw [← Wkp.iteratedGradientL_apply, ← Wkp.iteratedGradientL_apply,
          ← Wkp.iteratedGradientL_apply, map_sub]
      rw [dist_eq_norm, hsub]
      exact (Wkp.norm_iteratedGradient_le 1 (w_lp (σ k) - w_lp (σ j))).trans_lt
        (by simpa [dist_eq_norm] using hN k hk j hj)
    let dir : ℕ → EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun k x ↦
      iteratedFDeriv ℝ 2 (seq k) x ![eBasis m pq.1, eBasis m pq.2]
    have hdir_m : ∀ k, AEStronglyMeasurable (dir k)
        (volume.restrict (W : Set (EuclideanSpace ℝ (Fin (m + 1))))) := fun k ↦ by
      have hc2 : ContinuousOn (iteratedFDeriv ℝ 2 (seq k)) W :=
        ContinuousOn.continuousOn_iteratedFDeriv (h_cd k) W.isOpen (by norm_num)
      let ev := ContinuousMultilinearMap.apply ℝ
        (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin (m + 1))) ℝ
        ![eBasis m pq.1, eBasis m pq.2]
      exact (ev.continuous.comp_continuousOn hc2).aestronglyMeasurable W.isOpen.measurableSet
    have hF : ∀ k, ∃ F : Lp ℝ s (volume.restrict (W : Set (EuclideanSpace ℝ (Fin (m + 1))))),
        (F : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) =ᵐ[
          volume.restrict (W : Set (EuclideanSpace ℝ (Fin (m + 1))))] dir k ∧
        ‖F‖ ≤ 1 * ‖H k‖ := fun k ↦
      lp_dom_bound_of_ae_lp (dir k) (H k) zero_le_one (hdir_m k)
        ((hH_ae k).mono fun x hx ↦ by
          rw [one_mul, hx, Real.norm_eq_abs, norm_iteratedGradientChain]
          calc |iteratedFDeriv ℝ 2 (seq k) x ![eBasis m pq.1, eBasis m pq.2]|
              = ‖iteratedFDeriv ℝ 2 (seq k) x ![eBasis m pq.1, eBasis m pq.2]‖ :=
                (Real.norm_eq_abs _).symm
            _ ≤ ‖iteratedFDeriv ℝ 2 (seq k) x‖ * ∏ _i : Fin 2, (1 : ℝ) := by
                have hle := ContinuousMultilinearMap.le_opNorm
                  (iteratedFDeriv ℝ 2 (seq k) x) ![eBasis m pq.1, eBasis m pq.2]
                refine hle.trans_eq ?_
                simp [Fin.prod_univ_two, eBasis_def, PiLp.norm_single]
            _ = ‖iteratedFDeriv ℝ 2 (seq k) x‖ := by simp)
    choose F hF_ae hF_norm using hF
    refine ⟨F, hF_ae, fun k ↦ (hF_norm k).trans (by rw [one_mul]; exact hH_norm k), ?_⟩
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hH_cauchy ε hε
    refine ⟨N, fun k hk j hj ↦ ?_⟩
    obtain ⟨V, hV_ae, hV_norm⟩ := lp_dom_bound_of_ae_lp (fun x ↦ dir (σ k) x - dir (σ j) x)
      (H (σ k) - H (σ j)) zero_le_one ((hdir_m (σ k)).sub (hdir_m (σ j)))
      (by
        filter_upwards [Lp.coeFn_sub (H (σ k)) (H (σ j)), hH_ae (σ k), hH_ae (σ j),
          ae_restrict_mem W.isOpen.measurableSet] with x hsub h1 h2 hxW
        rw [one_mul, hsub, Pi.sub_apply, h1, h2,
          norm_iteratedGradientChain_sub 1 ((h_cd (σ k)).contDiffAt (W.isOpen.mem_nhds hxW))
            ((h_cd (σ j)).contDiffAt (W.isOpen.mem_nhds hxW))]
        have hdiff : dir (σ k) x - dir (σ j) x =
            (iteratedFDeriv ℝ 2 (seq (σ k)) x - iteratedFDeriv ℝ 2 (seq (σ j)) x)
              ![eBasis m pq.1, eBasis m pq.2] := by
          simp [dir]
        rw [Real.norm_eq_abs, hdiff]
        calc ‖(iteratedFDeriv ℝ 2 (seq (σ k)) x - iteratedFDeriv ℝ 2 (seq (σ j)) x)
                ![eBasis m pq.1, eBasis m pq.2]‖
            ≤ ‖iteratedFDeriv ℝ 2 (seq (σ k)) x - iteratedFDeriv ℝ 2 (seq (σ j)) x‖ *
                ∏ _i : Fin 2, (1 : ℝ) := by
                have hle := ContinuousMultilinearMap.le_opNorm
                  (iteratedFDeriv ℝ 2 (seq (σ k)) x - iteratedFDeriv ℝ 2 (seq (σ j)) x)
                  ![eBasis m pq.1, eBasis m pq.2]
                refine hle.trans_eq ?_
                simp [Fin.prod_univ_two, eBasis_def, PiLp.norm_single]
          _ = ‖iteratedFDeriv ℝ 2 (seq (σ k)) x - iteratedFDeriv ℝ 2 (seq (σ j)) x‖ := by simp)
    have heqv : F (σ k) - F (σ j) = V := by
      refine Lp.ext ?_
      filter_upwards [Lp.coeFn_sub (F (σ k)) (F (σ j)), hF_ae (σ k), hF_ae (σ j), hV_ae]
        with x hsub h1 h2 hv
      rw [hsub, Pi.sub_apply, h1, h2, hv]
    rw [dist_eq_norm, heqv]
    calc ‖V‖ ≤ 1 * ‖H (σ k) - H (σ j)‖ := hV_norm
      _ = dist (H (σ k)) (H (σ j)) := by rw [one_mul, dist_eq_norm]
      _ < ε := hN k hk j hj

/-- Embed a uniformly `C²`-bounded and `C²`-Cauchy sequence on bounded `W` into `Dir2Seq`. -/
theorem of_c2_uniform {m : ℕ} {W : Opens (EuclideanSpace ℝ (Fin (m + 1)))}
    (hWb : Bornology.IsBounded (W : Set (EuclideanSpace ℝ (Fin (m + 1)))))
    {s : ℝ≥0∞} [Fact (1 ≤ s)] (hs_top : s ≠ ⊤) {σ : ℕ → ℕ} {M : ℝ} (hM : 0 ≤ M)
    {seq : ℕ → EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (h_cd : ∀ k, ContDiffOn ℝ 2 (seq k) W)
    (h_bdd : ∀ k, ∀ i ≤ 2, ∀ x ∈ (W : Set (EuclideanSpace ℝ (Fin (m + 1)))),
      ‖iteratedFDeriv ℝ i (seq k) x‖ ≤ M)
    (h_cauchy : ∀ i ≤ 2, ∀ ε > 0, ∃ N : ℕ, ∀ k ≥ N, ∀ j ≥ N,
      ∀ x ∈ (W : Set (EuclideanSpace ℝ (Fin (m + 1)))),
        ‖iteratedFDeriv ℝ i (seq (σ k)) x - iteratedFDeriv ℝ i (seq (σ j)) x‖ ≤ ε) :
    Dir2Seq W s σ Set.univ M
      (M * ((volume.restrict (W : Set (EuclideanSpace ℝ (Fin (m + 1))))) univ ^
        (1 / s.toReal)).toReal) seq where
  c1_nonneg := hM
  c2_nonneg := mul_nonneg hM ENNReal.toReal_nonneg
  contDiff := h_cd
  c1_bound k i hi := h_bdd k i (hi.trans (by omega))
  c1_cauchy i hi := h_cauchy i (hi.trans (by omega))
  lp_dir pq _ := by
    let dir : ℕ → EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun k x ↦
      iteratedFDeriv ℝ 2 (seq k) x ![eBasis m pq.1, eBasis m pq.2]
    have hdir_m : ∀ k, AEStronglyMeasurable (dir k)
        (volume.restrict (W : Set (EuclideanSpace ℝ (Fin (m + 1))))) := fun k ↦ by
      have hc2 : ContinuousOn (iteratedFDeriv ℝ 2 (seq k)) W :=
        ContinuousOn.continuousOn_iteratedFDeriv (h_cd k) W.isOpen (by norm_num)
      let ev := ContinuousMultilinearMap.apply ℝ
        (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin (m + 1))) ℝ
        ![eBasis m pq.1, eBasis m pq.2]
      exact (ev.continuous.comp_continuousOn hc2).aestronglyMeasurable W.isOpen.measurableSet
    refine lp_c0_const W.isOpen hWb hs_top hM hdir_m
      (fun k x hx ↦ by
        rw [← Real.norm_eq_abs]
        calc ‖iteratedFDeriv ℝ 2 (seq k) x ![eBasis m pq.1, eBasis m pq.2]‖
            ≤ ‖iteratedFDeriv ℝ 2 (seq k) x‖ * ∏ _i : Fin 2, (1 : ℝ) := by
                have hle := ContinuousMultilinearMap.le_opNorm
                  (iteratedFDeriv ℝ 2 (seq k) x) ![eBasis m pq.1, eBasis m pq.2]
                refine hle.trans_eq ?_
                simp [Fin.prod_univ_two, eBasis_def, PiLp.norm_single]
          _ ≤ M := by simpa using h_bdd k 2 le_rfl x hx)
      (fun ε hε ↦ by
        obtain ⟨N, hN⟩ := h_cauchy 2 le_rfl ε hε
        refine ⟨N, fun k hk j hj x hx ↦ ?_⟩
        have hdiff : dir (σ k) x - dir (σ j) x =
            (iteratedFDeriv ℝ 2 (seq (σ k)) x - iteratedFDeriv ℝ 2 (seq (σ j)) x)
              ![eBasis m pq.1, eBasis m pq.2] := by
          simp [dir]
        rw [← Real.norm_eq_abs, hdiff]
        calc ‖(iteratedFDeriv ℝ 2 (seq (σ k)) x - iteratedFDeriv ℝ 2 (seq (σ j)) x)
                ![eBasis m pq.1, eBasis m pq.2]‖
            ≤ ‖iteratedFDeriv ℝ 2 (seq (σ k)) x - iteratedFDeriv ℝ 2 (seq (σ j)) x‖ *
                ∏ _i : Fin 2, (1 : ℝ) := by
                have hle := ContinuousMultilinearMap.le_opNorm
                  (iteratedFDeriv ℝ 2 (seq (σ k)) x - iteratedFDeriv ℝ 2 (seq (σ j)) x)
                  ![eBasis m pq.1, eBasis m pq.2]
                refine hle.trans_eq ?_
                simp [Fin.prod_univ_two, eBasis_def, PiLp.norm_single]
          _ ≤ ε := by simpa using hN k hk j hj x hx)

end Dir2Seq

end Dir2SeqDefs

end TauCeti.PDE

end
