/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Complex.CRHypersurface.AffineLinearGraphing
public import PaperLib.Geometry.Complex.CRHypersurface.HermitianHyperquadric

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

/-!
# Projective Rigidity of Hyperplane Segre Families

This module completes the projective rigidity theorem (`isSomePseudoSphericalAt_of_affineLinearZ`)
for hyperplane Segre families in positive CR dimension (`1 ≤ n`): combining the normalized slope
relation from `PaperLib.Geometry.Complex.CRHypersurface.AffineLinearGraphing` with separation of
variables for `g(u) = u / B₀(0, u)` shows `M + Mᴴ = 0` and `g(u) = 1 - γ u` (`star γ = -γ`),
reducing `Γ_{n, Θ}(U₀)` near `0` to `isSomePseudoSphericalAt_of_bilinear_hermitian`.

## Main results

* `PaperLib.Geometry.Complex.CRHypersurface.isSomePseudoSphericalAt_of_affineLinearZ`: local
  pseudosphericity at `0` of `TauCeti.graphedHypersurfaceTBar n Θ U₀` (`1 ≤ n`) whenever `Θ` is
  affine-linear in `Z`, complex-analytic, intrinsically real, and Segre–Levi nondegenerate at `0`.

## References

* É. Cartan, *Sur la géométrie pseudo-conforme des hypersurfaces de l'espace de deux variables
  complexes*, Ann. Mat. Pura Appl. (4) 11 (1932), 17–90.
* S. S. Chern and J. K. Moser, *Real hypersurfaces in complex manifolds*, Acta Math. 133 (1974),
  219–271.
-/

public section

open Complex Filter Function Matrix Metric Set Topology

namespace PaperLib.Geometry.Complex.CRHypersurface

section HyperplaneSegreRigidity

private noncomputable def holoOneVarDiv (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  dslope f 0 z

private lemma analyticAt_holoOneVarDiv {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) :
    AnalyticAt ℂ (holoOneVarDiv f) 0 := by
  obtain ⟨U, hU_nhds, hfU⟩ := hf.exists_mem_nhds_analyticOnNhd
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hU_nhds
  have hdiff : DifferentiableOn ℂ f (ball 0 r) := (hfU.mono hball).differentiableOn
  have hd : DifferentiableOn ℂ (dslope f 0) (ball 0 r) :=
    (differentiableOn_dslope (isOpen_ball.mem_nhds (mem_ball_self hr))).mpr hdiff
  exact _root_.DifferentiableOn.analyticAt_of_finiteDimensional hd (Metric.ball_mem_nhds 0 hr)

private lemma mul_holoOneVarDiv {f : ℂ → ℂ} (hf0 : f 0 = 0) (z : ℂ) :
    z * holoOneVarDiv f z = f z := by
  simpa [holoOneVarDiv, hf0, smul_eq_mul] using sub_smul_dslope f 0 z

private lemma holoOneVarDiv_zero (f : ℂ → ℂ) :
    holoOneVarDiv f 0 = deriv f 0 := by
  simp [holoOneVarDiv, dslope_same]

/-- **Projective rigidity of hyperplane Segre families (`1 ≤ n`).** If `U₀ ⊆ (Fin n → ℂ) × ℂ` is
open, `0 ∈ graphedHypersurfaceTBar n Θ U₀`, `Θ(Z, t̲) = b₀(t̲) + ∑ j, b_j(t̲) Z_j` with `b₀` and
each `b_j` complex-analytic at `0`, and `Θ` satisfies `IsRealGraphingFunCn1At` and
`IsLeviNondegenerateCn1At` at `0`, then `graphedHypersurfaceTBar n Θ U₀` is locally pseudospherical
at `0`. -/
theorem isSomePseudoSphericalAt_of_affineLinearZ {n : ℕ} (hn : 1 ≤ n)
    {U₀ : Set ((Fin n → ℂ) × ℂ)} {Θ : (Fin n → ℂ) × (Fin (n + 1) → ℂ) → ℂ}
    {b₀ : (Fin (n + 1) → ℂ) → ℂ} {b : Fin n → (Fin (n + 1) → ℂ) → ℂ}
    (hU₀ : IsOpen U₀) (h0 : (0 : (Fin n → ℂ) × ℂ) ∈ TauCeti.graphedHypersurfaceTBar n Θ U₀)
    (hb₀ : AnalyticAt ℂ b₀ 0) (hb : ∀ j : Fin n, AnalyticAt ℂ (b j) 0)
    (hΘ_eq : ∀ x, Θ x = b₀ x.2 + ∑ j : Fin n, b j x.2 * x.1 j)
    (hreal : TauCeti.IsRealGraphingFunCn1At n Θ 0)
    (hlevi : TauCeti.IsLeviNondegenerateCn1At n Θ 0) :
    TauCeti.IsSomePseudoSphericalAt n (TauCeti.graphedHypersurfaceTBar n Θ U₀) 0 := by
  obtain ⟨U₁, Θ₁, b₁₀, b₁, hU₁, h0₁, hb₁₀_an, hb₁_an, hΘ₁_eq, hb₁₀_0, hb₁_0, hfd_last,
    hreal₁, hlevi₁, hback⟩ :=
    exists_normalized_affineLinearZ hU₀ h0 hb₀ hb hΘ_eq hreal hlevi
  apply hback
  let snocE := snocLinearEquivComplex n
  let β₀ : (Fin n → ℂ) × ℂ → ℂ := fun p ↦ b₁₀ (snocE p)
  let β : Fin n → (Fin n → ℂ) × ℂ → ℂ := fun j p ↦ b₁ j (snocE p)
  let B₀ : (Fin n → ℂ) × ℂ → ℂ := star ∘ β₀ ∘ star
  let B : Fin n → (Fin n → ℂ) × ℂ → ℂ := fun k ↦ star ∘ β k ∘ star
  have hβ₀_an : AnalyticAt ℂ β₀ 0 := hb₁₀_an.comp_of_eq (snocE.analyticAt 0) (map_zero _)
  have hβ_an : ∀ j, AnalyticAt ℂ (β j) 0 := fun j ↦
    (hb₁_an j).comp_of_eq (snocE.analyticAt 0) (map_zero _)
  have hB₀_an : AnalyticAt ℂ B₀ 0 := analyticAt_star_comp_star_cn hβ₀_an
  have hB_an : ∀ k, AnalyticAt ℂ (B k) 0 := fun k ↦ analyticAt_star_comp_star_cn (hβ_an k)
  have hβ₀_0 : β₀ 0 = 0 := by simp [β₀, map_zero, hb₁₀_0]
  have hβ_0 : ∀ j, β j 0 = 0 := fun j ↦ by simp [β, map_zero, hb₁_0]
  have hB₀_0 : B₀ 0 = 0 := by simp [B₀, hβ₀_0]
  have hB_0 : ∀ k, B k 0 = 0 := fun k ↦ by simp [B, hβ_0 k]
  obtain ⟨N_mat, M_mat, d_vec, hN_det_ne, hM_det_ne, hN_apply, hfd_β₀_uz, hfd_B₀_Z, hfd_B₀_W,
    hB₀_zero_ev, hdual_ev, hWB_rel⟩ :=
    exists_affineLinearZ_slope_relation hn hb₁₀_an hb₁_an hΘ₁_eq hb₁₀_0 hb₁_0 hfd_last hreal₁
      hlevi₁
  let fB₀ : ℂ → ℂ := fun u ↦ B₀ (0, u)
  have hfB₀_an : AnalyticAt ℂ fB₀ 0 :=
    hB₀_an.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
  have hfB₀_0 : fB₀ 0 = 0 := hB₀_0
  have hfB₀_deriv : deriv fB₀ 0 = 1 := by
    let c0 : ℂ → (Fin n → ℂ) × ℂ := fun u ↦ (0, u)
    have hc0 : HasDerivAt c0 (0, 1) 0 :=
      ((ContinuousLinearMap.inr ℂ (Fin n → ℂ) ℂ).hasDerivAt (x := 0)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)
    have hd0 : HasFDerivAt B₀ (fderiv ℂ B₀ 0) (c0 0) := hB₀_an.differentiableAt.hasFDerivAt
    exact ((hd0.comp_hasDerivAt 0 hc0).congr_deriv hfd_B₀_W).deriv
  let q₀ : ℂ → ℂ := holoOneVarDiv fB₀
  have hq₀_an : AnalyticAt ℂ q₀ 0 := analyticAt_holoOneVarDiv hfB₀_an
  have hq₀_0 : q₀ 0 = 1 := (holoOneVarDiv_zero fB₀).trans hfB₀_deriv
  let g : ℂ → ℂ := fun u ↦ (q₀ u)⁻¹
  have hg_an : AnalyticAt ℂ g 0 := hq₀_an.inv (by rw [hq₀_0]; exact one_ne_zero)
  have hg_0 : g 0 = 1 := by simp [g, hq₀_0]
  let g_bar : ℂ → ℂ := star ∘ g ∘ star
  have hg_bar_an : AnalyticAt ℂ g_bar 0 := analyticAt_star_comp_star_one hg_an
  have hg_bar_0 : g_bar 0 = 1 := by simp [g_bar, hg_0]
  -- Conjugate of `hWB_rel` in `(uz, uw)` coordinates near `0`.
  have hωβ_rel : ∀ᶠ p : (Fin n → ℂ) × ℂ in 𝓝 0, ∀ j : Fin n,
      p.2 * β j p = β₀ p * (star (d_vec j) * p.2 + (M_matᴴ.mulVec p.1) j) := by
    have hst : Tendsto (star : (Fin n → ℂ) × ℂ → (Fin n → ℂ) × ℂ) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_star (R := (Fin n → ℂ) × ℂ)).tendsto 0
    filter_upwards [hst.eventually hWB_rel] with p hp j
    have hj := congr_arg star (hp j)
    have hB_p : star (B j (star p)) = β j p := by simp [B]
    have hB0_p : star (B₀ (star p)) = β₀ p := by simp [B₀]
    have hMT_star : star ((M_matᵀ.mulVec (star p.1)) j) = (M_matᴴ.mulVec p.1) j := by
      simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.conjTranspose_apply,
        star_sum, star_mul']
    simpa [star_mul', star_add, hB_p, hB0_p, hMT_star] using hj
  -- Show `fB₀ (β₀ (0, w)) = w` near `0` and dual primal reality `hprimal_ev`.
  have hfB₀_inv : ∀ᶠ w : ℂ in 𝓝 0, fB₀ (β₀ (0, w)) = w := by
    have ht : Tendsto (fun w : ℂ ↦ ((0 : Fin n → ℂ), ((0 : Fin n → ℂ), w))) (𝓝 0) (𝓝 0) :=
      ((continuousAt_const (y := (0 : Fin n → ℂ))).prodMk
        ((continuousAt_const (y := (0 : Fin n → ℂ))).prodMk continuousAt_id)).tendsto
    filter_upwards [ht.eventually hdual_ev] with w hw
    change B₀ (0, β₀ (0, w) + ∑ j : Fin n, β j (0, w) * (0 : Fin n → ℂ) j) +
      ∑ k : Fin n, B k (0, β₀ (0, w) + ∑ j : Fin n, β j (0, w) * (0 : Fin n → ℂ) j) *
        (0 : Fin n → ℂ) k = w at hw
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero] at hw
    exact hw
  have hprimal_ev : ∀ᶠ q : (Fin n → ℂ) × (Fin n → ℂ) × ℂ in 𝓝 0,
      let uw := B₀ (q.1, q.2.2) + ∑ k : Fin n, B k (q.1, q.2.2) * q.2.1 k
      β₀ (q.2.1, uw) + ∑ j : Fin n, β j (q.2.1, uw) * q.1 j = q.2.2 := by
    let swapMap : (Fin n → ℂ) × (Fin n → ℂ) × ℂ → (Fin n → ℂ) × (Fin n → ℂ) × ℂ :=
      fun q ↦ (star q.2.1, (star q.1, star q.2.2))
    have hsw_cont : Continuous swapMap :=
      (continuous_star.comp (continuous_fst.comp continuous_snd)).prodMk
        ((continuous_star.comp continuous_fst).prodMk
          (continuous_star.comp (continuous_snd.comp continuous_snd)))
    have hlim_sw : Tendsto swapMap (𝓝 0) (𝓝 0) := by
      have h := hsw_cont.tendsto 0; have hsw0 : swapMap 0 = 0 := by simp [swapMap]
      rwa [hsw0] at h
    filter_upwards [hlim_sw.eventually hdual_ev] with q hq
    let S := β₀ (star q.1, star q.2.2) + ∑ j : Fin n, β j (star q.1, star q.2.2) * star (q.2.1 j)
    change B₀ (star q.2.1, S) + ∑ k : Fin n, B k (star q.2.1, S) * star (q.1 k) = star q.2.2 at hq
    have hst := congr_arg star hq
    rw [star_add, star_sum, star_star] at hst
    let uw := B₀ (q.1, q.2.2) + ∑ k : Fin n, B k (q.1, q.2.2) * q.2.1 k
    have hinner : star S = uw := by
      dsimp only [S, uw]
      rw [star_add, star_sum]
      congr 1
      exact Finset.sum_congr rfl fun k _ ↦ by rw [star_mul', star_star]; rfl
    have hpt_eq : (star q.2.1, S) = star (q.2.1, uw) :=
      Prod.ext rfl (by change S = star uw; rw [← hinner, star_star])
    have hβ0_s : star (B₀ (star q.2.1, S)) = β₀ (q.2.1, uw) := by rw [hpt_eq]; simp [B₀]
    have hβk_s : ∀ j : Fin n, star (B j (star q.2.1, S) * star (q.1 j)) = β j (q.2.1, uw) * q.1 j :=
      fun j ↦ by rw [star_mul', star_star, hpt_eq]; simp [B]
    rw [hβ0_s] at hst
    simp_rw [hβk_s] at hst
    exact hst
  -- Evaluate `hprimal_ev` at `uz = 0`: `B₀ p * p.2 = B₀ p * (β₀ (0, B₀ p) * (1 + star d · p.1))`.
  have hprimal_uz0 : ∀ᶠ p : (Fin n → ℂ) × ℂ in 𝓝 0,
      B₀ p * p.2 = B₀ p * (β₀ (0, B₀ p) * (1 + ∑ j : Fin n, star (d_vec j) * p.1 j)) := by
    have hc1 : ContinuousAt (fun p : (Fin n → ℂ) × ℂ ↦ (p.1, ((0 : Fin n → ℂ), p.2))) 0 :=
      continuousAt_fst.prodMk ((continuousAt_const (y := (0 : Fin n → ℂ))).prodMk continuousAt_snd)
    have hlim_c2 : Tendsto (fun p : (Fin n → ℂ) × ℂ ↦ ((0 : Fin n → ℂ), B₀ p)) (𝓝 0) (𝓝 0) := by
      have hc2 : ContinuousAt (fun p : (Fin n → ℂ) × ℂ ↦ ((0 : Fin n → ℂ), B₀ p)) 0 :=
        (continuousAt_const (y := (0 : Fin n → ℂ))).prodMk hB₀_an.continuousAt
      have hc2_0 : ((0 : Fin n → ℂ), B₀ 0) = 0 := by rw [hB₀_0]; rfl
      have h := hc2.tendsto; rwa [hc2_0] at h
    filter_upwards [hc1.tendsto.eventually hprimal_ev, hlim_c2.eventually hωβ_rel]
      with p hp1 hp2
    change β₀ (0, B₀ p + ∑ k : Fin n, B k p * (0 : Fin n → ℂ) k) +
      ∑ j : Fin n, β j (0, B₀ p + ∑ k : Fin n, B k p * (0 : Fin n → ℂ) k) * p.1 j = p.2 at hp1
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero] at hp1
    have hmul := congr_arg (B₀ p * ·) hp1.symm
    rw [mul_add, Finset.mul_sum] at hmul
    have hj_eq : ∀ j : Fin n,
        B₀ p * (β j (0, B₀ p) * p.1 j) = β₀ (0, B₀ p) * (star (d_vec j) * B₀ p) * p.1 j :=
      fun j ↦ by
        have h2 := hp2 j
        simp only [Matrix.mulVec_zero, Pi.zero_apply, add_zero] at h2
        calc B₀ p * (β j (0, B₀ p) * p.1 j) = (B₀ p * β j (0, B₀ p)) * p.1 j := by ring
          _ = β₀ (0, B₀ p) * (star (d_vec j) * B₀ p) * p.1 j := by rw [h2]
    simp_rw [hj_eq] at hmul
    calc B₀ p * p.2 = B₀ p * β₀ (0, B₀ p) +
          ∑ j : Fin n, β₀ (0, B₀ p) * (star (d_vec j) * B₀ p) * p.1 j := hmul
      _ = B₀ p * (β₀ (0, B₀ p) * (1 + ∑ j : Fin n, star (d_vec j) * p.1 j)) := by
          simp only [mul_add, mul_one, Finset.mul_sum]
          congr 1; exact Finset.sum_congr rfl fun j _ ↦ by ring
  -- Cancel `B₀ p` via local injectivity of `Ψ_B p = (p.1, B₀ p)` at `0`.
  have hcancel : ∀ᶠ p : (Fin n → ℂ) × ℂ in 𝓝 0,
      p.2 = β₀ (0, B₀ p) * (1 + ∑ j : Fin n, star (d_vec j) * p.1 j) := by
    let Ψ_B : (Fin n → ℂ) × ℂ → (Fin n → ℂ) × ℂ := fun p ↦ (p.1, B₀ p)
    have hΨ_B_an : AnalyticAt ℂ Ψ_B 0 := analyticAt_fst.prod hB₀_an
    have hfd_Ψ_B : fderiv ℂ Ψ_B 0 =
        (ContinuousLinearEquiv.refl ℂ ((Fin n → ℂ) × ℂ) :
          ((Fin n → ℂ) × ℂ) →L[ℂ] ((Fin n → ℂ) × ℂ)) := by
      have hd := (hasFDerivAt_fst (𝕜 := ℂ) (E := Fin n → ℂ) (F := ℂ)).prodMk
        hB₀_an.differentiableAt.hasFDerivAt
      rw [hd.fderiv]
      refine ContinuousLinearMap.ext fun v ↦ Prod.ext rfl ?_
      have hv : v = (v.1, 0) + v.2 • (0, 1) := by ext <;> simp
      change fderiv ℂ B₀ 0 v = v.2
      conv_lhs => rw [hv]
      rw [map_add, hfd_B₀_Z v.1, zero_add, map_smul, hfd_B₀_W, smul_eq_mul, mul_one]
    obtain ⟨eB, heB_coe, h0_eB_src, _, _, _⟩ :=
      hΨ_B_an.exists_openPartialHomeomorph hfd_Ψ_B univ_mem
    have hc_p10 : ContinuousAt (fun p : (Fin n → ℂ) × ℂ ↦ (p.1, (0 : ℂ))) 0 :=
      continuousAt_fst.prodMk (continuousAt_const (y := (0 : ℂ)))
    filter_upwards [eB.open_source.mem_nhds h0_eB_src,
      hc_p10.preimage_mem_nhds (eB.open_source.mem_nhds h0_eB_src),
      continuousAt_fst.tendsto.eventually hB₀_zero_ev, hprimal_uz0]
      with p hp_src hp10_src hB0_p1 hp_uz0
    by_cases hp2 : p.2 = 0
    · have hp_eq : p = (p.1, 0) := Prod.ext rfl hp2
      have hBp0 : B₀ p = 0 := hp_eq ▸ hB0_p1
      have hβ00 : β₀ (0, 0) = 0 := hβ₀_0
      rw [hp2, hBp0, hβ00, zero_mul]
    · have hBp_ne : B₀ p ≠ 0 := fun h0 ↦ hp2 <| by
        have heq : eB p = eB (p.1, 0) := by
          rw [heB_coe]
          exact Prod.ext rfl (h0.trans hB0_p1.symm)
        exact congr_arg Prod.snd (eB.injOn hp_src hp10_src heq)
      exact mul_left_cancel₀ hBp_ne hp_uz0
  let s_Z : (Fin n → ℂ) → ℂ := fun Z ↦ 1 + ∑ j : Fin n, star (d_vec j) * Z j
  let s_uz : (Fin n → ℂ) → ℂ := fun uz ↦ 1 + ∑ k : Fin n, d_vec k * uz k
  have hsZ_an : ∀ Z : Fin n → ℂ, AnalyticAt ℂ s_Z Z := fun Z ↦
    analyticAt_const.add (Finset.analyticAt_fun_sum Finset.univ fun j _ ↦
      analyticAt_const.mul
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) j).analyticAt Z))
  have hsuz_an : ∀ uz : Fin n → ℂ, AnalyticAt ℂ s_uz uz := fun uz ↦
    analyticAt_const.add (Finset.analyticAt_fun_sum Finset.univ fun k _ ↦
      analyticAt_const.mul
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) k).analyticAt uz))
  have hsZ_0 : s_Z 0 = 1 := by simp [s_Z]
  have hsuz_0 : s_uz 0 = 1 := by simp [s_uz]
  let U_val : (Fin n → ℂ) × ℂ → ℂ := fun p ↦ p.2 / s_Z p.1
  let V_val : (Fin n → ℂ) × ℂ → ℂ := fun q ↦ q.2 / s_uz q.1
  have hU_an : AnalyticAt ℂ U_val 0 :=
    analyticAt_snd.div ((hsZ_an 0).comp_of_eq analyticAt_fst rfl) (by simp [hsZ_0])
  have hU_0 : U_val 0 = 0 := by simp [U_val, hsZ_0]
  have hsZ_fst_ne : ∀ᶠ p : (Fin n → ℂ) × ℂ in 𝓝 0, s_Z p.1 ≠ 0 :=
    ((hsZ_an 0).continuousAt.comp_of_eq continuousAt_fst rfl).eventually_ne
      (by dsimp; rw [hsZ_0]; exact one_ne_zero)
  have hB₀_scale : ∀ᶠ p : (Fin n → ℂ) × ℂ in 𝓝 0, B₀ p = U_val p * q₀ (U_val p) := by
    have hlim_B0 : Tendsto B₀ (𝓝 0) (𝓝 0) := by
      have h := hB₀_an.continuousAt.tendsto; rwa [hB₀_0] at h
    filter_upwards [hcancel, hsZ_fst_ne, hlim_B0.eventually hfB₀_inv] with p hp_can hsZ_ne hfinv
    have hdiv : β₀ (0, B₀ p) = U_val p := (eq_div_iff hsZ_ne).mpr hp_can.symm
    calc B₀ p = fB₀ (β₀ (0, B₀ p)) := hfinv.symm
      _ = fB₀ (U_val p) := by rw [hdiv]
      _ = U_val p * q₀ (U_val p) := (mul_holoOneVarDiv hfB₀_0 (U_val p)).symm
  let F_Bk : Fin n → (Fin n → ℂ) × ℂ → ℂ := fun k p ↦
    (q₀ (U_val p) / s_Z p.1) * (d_vec k * p.2 + (M_matᵀ.mulVec p.1) k)
  have hFBk_an : ∀ k : Fin n, AnalyticAt ℂ (F_Bk k) 0 := fun k ↦ by
    have hqU : AnalyticAt ℂ (fun p ↦ q₀ (U_val p)) 0 := hq₀_an.comp_of_eq hU_an hU_0
    have hlin : AnalyticAt ℂ (fun p : (Fin n → ℂ) × ℂ ↦
        d_vec k * p.2 + (M_matᵀ.mulVec p.1) k) 0 := by
      refine (analyticAt_const.mul analyticAt_snd).add ?_
      simp only [Matrix.mulVec, dotProduct]
      refine Finset.analyticAt_fun_sum Finset.univ fun j _ ↦ analyticAt_const.mul ?_
      exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) j).analyticAt
        0).comp_of_eq analyticAt_fst rfl
    exact (hqU.div ((hsZ_an 0).comp_of_eq analyticAt_fst rfl) (by simp [hsZ_0])).mul hlin
  have hBk_eq : ∀ᶠ p : (Fin n → ℂ) × ℂ in 𝓝 0, ∀ k : Fin n, B k p = F_Bk k p := by
    have hmul_ev : ∀ᶠ p : (Fin n → ℂ) × ℂ in 𝓝 0, ∀ k : Fin n, p.2 * B k p = p.2 * F_Bk k p := by
      filter_upwards [hWB_rel, hB₀_scale] with p hpWB hpB0 k
      have hpWBk : p.2 * B k p = B₀ p * (d_vec k * p.2 + (M_matᵀ.mulVec p.1) k) := hpWB k
      rw [hpWBk, hpB0]
      dsimp [U_val, F_Bk]
      ring
    have hdiff_an : ∀ k : Fin n, AnalyticAt ℂ (fun p ↦ B k p - F_Bk k p) 0 :=
      fun k ↦ (hB_an k).sub (hFBk_an k)
    choose Uk hUk hUkan using fun k ↦ (hdiff_an k).exists_mem_nhds_analyticOnNhd
    obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.mem_nhds_iff.mp
      (inter_mem hmul_ev (Filter.iInter_mem.mpr hUk))
    filter_upwards [Metric.ball_mem_nhds (0 : (Fin n → ℂ) × ℂ) hδ₁] with p hp k
    by_cases hp2 : p.2 = 0
    · let ψ : ℝ → ℂ := fun t ↦ B k (p.1, (t : ℂ)) - F_Bk k (p.1, (t : ℂ))
      have hψ_cont : ContinuousAt ψ 0 := by
        have hpUk : p ∈ Uk k := Set.mem_iInter.mp (hball₁ hp).2 k
        have hp_eq : ((p.1, ((0 : ℝ) : ℂ)) : (Fin n → ℂ) × ℂ) = p :=
          Prod.ext rfl (by simp [hp2])
        have hct : ContinuousAt (fun t : ℝ ↦ (p.1, (t : ℂ))) 0 :=
          continuousAt_const.prodMk Complex.continuous_ofReal.continuousAt
        exact (hUkan k p hpUk).continuousAt.comp_of_eq hct hp_eq
      have hψ_freq : ∀ᶠ t : ℝ in 𝓝[≠] 0, ψ t = 0 := by
        filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0 : ℝ) hδ₁),
          self_mem_nhdsWithin] with t ht_ball ht_ne
        have hpt_ball : (p.1, (t : ℂ)) ∈ ball (0 : (Fin n → ℂ) × ℂ) δ₁ := by
          rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff] at hp ⊢
          rw [mem_ball_zero_iff] at ht_ball
          exact ⟨hp.1, by simpa using ht_ball⟩
        have ht_c : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht_ne
        exact sub_eq_zero.mpr (mul_left_cancel₀ ht_c ((hball₁ hpt_ball).1 k))
      have hlim0 : Tendsto ψ (𝓝[≠] 0) (𝓝 0) :=
        tendsto_const_nhds.congr' (hψ_freq.mono fun _ h ↦ h.symm)
      have h0_eq : ψ 0 = 0 :=
        tendsto_nhds_unique (hψ_cont.tendsto.mono_left nhdsWithin_le_nhds) hlim0
      have hp_eq : (p.1, ((0 : ℝ) : ℂ)) = p := Prod.ext rfl (by simp [hp2])
      dsimp only [ψ] at h0_eq; rw [hp_eq] at h0_eq
      exact sub_eq_zero.mp h0_eq
    · exact mul_left_cancel₀ hp2 ((hball₁ hp).1 k)
  -- Establish the normalized bilinear incidence equivalences `hstar1` and `hstar2`.
  let σ₁ : (Fin n → ℂ) → (Fin n → ℂ) → ℂ := fun Z uz ↦
    (∑ j : Fin n, ∑ k : Fin n, M_mat j k * Z j * uz k) / (s_Z Z * s_uz uz)
  let σ₂ : (Fin n → ℂ) → (Fin n → ℂ) → ℂ := fun Z uz ↦
    (∑ j : Fin n, ∑ k : Fin n, M_matᴴ j k * Z j * uz k) / (s_Z Z * s_uz uz)
  let goodP : (Fin n → ℂ) × ℂ → Prop := fun p ↦
    s_Z p.1 ≠ 0 ∧ q₀ (U_val p) ≠ 0 ∧ B₀ p = U_val p * q₀ (U_val p) ∧
      ∀ k : Fin n, B k p = F_Bk k p
  have hgoodP_ev : ∀ᶠ p : (Fin n → ℂ) × ℂ in 𝓝 0, goodP p := by
    have hq0_ev : ∀ᶠ p : (Fin n → ℂ) × ℂ in 𝓝 0, q₀ (U_val p) ≠ 0 :=
      (hq₀_an.continuousAt.comp_of_eq hU_an.continuousAt hU_0).eventually_ne
        (by dsimp; rw [hU_0, hq₀_0]; exact one_ne_zero)
    filter_upwards [hsZ_fst_ne, hq0_ev, hB₀_scale, hBk_eq] with p h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  have hstar1 : ∀ {p q : (Fin n → ℂ) × ℂ}, goodP p → s_uz q.1 ≠ 0 →
      (B₀ p + ∑ k : Fin n, B k p * q.1 k = q.2 ↔
        g (U_val p) * V_val q = U_val p + σ₁ p.1 q.1) := by
    intro p q ⟨hsZ_ne, hq0_ne, hB0_p, hBk_p⟩ hsuz_ne
    have hMT_sum : (∑ k : Fin n, (M_matᵀ.mulVec p.1) k * q.1 k) =
        ∑ j : Fin n, ∑ k : Fin n, M_mat j k * p.1 j * q.1 k := by
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
    have hlhs : B₀ p + ∑ k : Fin n, B k p * q.1 k =
        q₀ (U_val p) * s_uz q.1 * (U_val p + σ₁ p.1 q.1) := by
      rw [hB0_p]
      simp_rw [hBk_p]
      dsimp only [F_Bk]
      have hpull : (∑ k : Fin n,
          q₀ (U_val p) / s_Z p.1 * (d_vec k * p.2 + (M_matᵀ.mulVec p.1) k) * q.1 k) =
          (q₀ (U_val p) / s_Z p.1) *
            (p.2 * ∑ k : Fin n, d_vec k * q.1 k +
              ∑ k : Fin n, (M_matᵀ.mulVec p.1) k * q.1 k) := by
        rw [mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hpull, hMT_sum]
      set Q := q₀ (U_val p)
      set SM := ∑ j : Fin n, ∑ k : Fin n, M_mat j k * p.1 j * q.1 k
      have hU_def : U_val p = p.2 / s_Z p.1 := rfl
      have hσ_def : σ₁ p.1 q.1 = SM / (s_Z p.1 * s_uz q.1) := rfl
      have hsuz_def : p.2 * ∑ k : Fin n, d_vec k * q.1 k = p.2 * (s_uz q.1 - 1) := by
        simp [s_uz]
      rw [hU_def, hσ_def, hsuz_def]
      field_simp [hsZ_ne, hsuz_ne]
      ring
    rw [hlhs]
    dsimp only [g, V_val]
    simp only [inv_eq_one_div]
    constructor
    · intro heq
      rw [← heq]
      field_simp [hq0_ne, hsuz_ne]
    · intro heq
      rw [← heq]
      field_simp [hq0_ne, hsuz_ne]
  have hstar2 : ∀ {p q : (Fin n → ℂ) × ℂ}, goodP (star q) → s_uz (star p.1) ≠ 0 →
      (β₀ q + ∑ j : Fin n, β j q * p.1 j = p.2 ↔
        g_bar (V_val q) * U_val p = V_val q + σ₂ p.1 q.1) := by
    intro p q hgood_sq hsuz_sp
    have hsZ_sq : s_Z (star q.1) = star (s_uz q.1) := by
      simp [s_Z, s_uz, star_add, star_sum, star_mul']
    have hsuz_sp_eq : s_uz (star p.1) = star (s_Z p.1) := by
      simp [s_Z, s_uz, star_add, star_sum, star_mul']
    have hU_sq : U_val (star q) = star (V_val q) := by
      simp [U_val, V_val, hsZ_sq, star_div₀]
    have hV_sp : V_val (star p) = star (U_val p) := by
      simp [U_val, V_val, hsuz_sp_eq, star_div₀]
    have hg_sq : g (U_val (star q)) = star (g_bar (V_val q)) := by
      rw [hU_sq]; simp [g_bar]
    have hM_entry : ∀ j k, star (M_matᴴ j k) = M_mat k j := fun j k ↦ by
      rw [Matrix.conjTranspose_apply, star_star]
    have hσ_sq : σ₁ (star q.1) (star p.1) = star (σ₂ p.1 q.1) := by
      simp only [σ₁, σ₂, hsZ_sq, hsuz_sp_eq, star_div₀, star_mul', star_sum, Pi.star_apply,
        hM_entry]
      refine congr_arg₂ (· / ·) ?_ (by ring)
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    have hlhs_star : (β₀ q + ∑ j : Fin n, β j q * p.1 j = p.2) ↔
        (B₀ (star q) + ∑ j : Fin n, B j (star q) * (star p).1 j = (star p).2) := by
      rw [← star_inj, star_add, star_sum]
      have h0s : star (β₀ q) = B₀ (star q) := by simp [B₀]
      have hjs : ∀ j : Fin n, star (β j q * p.1 j) = B j (star q) * (star p).1 j :=
        fun j ↦ by rw [star_mul']; simp [B]
      rw [h0s]; simp_rw [hjs]; rfl
    have hst1 := hstar1 hgood_sq (show s_uz (star p).1 ≠ 0 from hsuz_sp)
    change (B₀ (star q) + ∑ j : Fin n, B j (star q) * (star p).1 j = (star p).2 ↔
      g (U_val (star q)) * V_val (star p) = U_val (star q) + σ₁ (star q.1) (star p.1)) at hst1
    rw [hlhs_star, hst1, hg_sq, hV_sp, hU_sq, hσ_sq, ← star_mul', ← star_add, star_inj]
  -- Deduce `M_mat + M_matᴴ = 0` by evaluating `hprimal_ev` at `W = 0`.
  have hM_skew : M_mat + M_matᴴ = 0 := by
    have hσ_sum : ∀ᶠ x : (Fin n → ℂ) × (Fin n → ℂ) in 𝓝 0,
        ∑ j : Fin n, ∑ k : Fin n, (M_mat j k + M_matᴴ j k) * x.1 j * x.2 k = 0 := by
      let mapP : (Fin n → ℂ) × (Fin n → ℂ) → (Fin n → ℂ) × ℂ := fun x ↦ (x.1, 0)
      let mapPr : (Fin n → ℂ) × (Fin n → ℂ) → (Fin n → ℂ) × (Fin n → ℂ) × ℂ :=
        fun x ↦ (x.1, (x.2, 0))
      let mapQ : (Fin n → ℂ) × (Fin n → ℂ) → (Fin n → ℂ) × ℂ :=
        fun x ↦ (x.2, B₀ (x.1, 0) + ∑ k : Fin n, B k (x.1, 0) * x.2 k)
      have hcP : ContinuousAt mapP 0 :=
        continuousAt_fst.prodMk (continuousAt_const (y := (0 : ℂ)))
      have hcPr : ContinuousAt mapPr 0 :=
        continuousAt_fst.prodMk (continuousAt_snd.prodMk (continuousAt_const (y := (0 : ℂ))))
      have hcQ : ContinuousAt mapQ 0 := by
        refine continuousAt_snd.prodMk ?_
        have hB0_c : ContinuousAt (fun x : (Fin n → ℂ) × (Fin n → ℂ) ↦ B₀ (x.1, 0)) 0 :=
          hB₀_an.continuousAt.comp_of_eq hcP rfl
        refine hB0_c.add (continuousAt_finset_sum_aux _ fun k _ ↦ ?_)
        exact ((hB_an k).continuousAt.comp_of_eq hcP rfl).mul
          ((continuous_apply k).continuousAt.comp continuousAt_snd)
      have hQ0 : mapQ 0 = 0 :=
        Prod.ext rfl (by change B₀ 0 + ∑ k, B k 0 * (0 : Fin n → ℂ) k = 0; simp [hB₀_0])
      have hlim_starQ : Tendsto (fun x ↦ star (mapQ x)) (𝓝 0) (𝓝 0) := by
        have hstarQ : ContinuousAt (fun x ↦ star (mapQ x)) 0 :=
          continuous_star.continuousAt.comp hcQ
        have hstarQ0 : star (mapQ 0) = 0 := by simp [hQ0]
        have h := hstarQ.tendsto; rwa [hstarQ0] at h
      have hsuz_ev : ∀ᶠ x : (Fin n → ℂ) × (Fin n → ℂ) in 𝓝 0,
          s_Z x.1 ≠ 0 ∧ s_uz x.2 ≠ 0 ∧ s_uz (star x.1) ≠ 0 := by
        have h1 : ∀ᶠ x : (Fin n → ℂ) × (Fin n → ℂ) in 𝓝 0, s_Z x.1 ≠ 0 :=
          ((hsZ_an 0).continuousAt.comp_of_eq continuousAt_fst rfl).eventually_ne
            (by dsimp; rw [hsZ_0]; exact one_ne_zero)
        have h2 : ∀ᶠ x : (Fin n → ℂ) × (Fin n → ℂ) in 𝓝 0, s_uz x.2 ≠ 0 :=
          ((hsuz_an 0).continuousAt.comp_of_eq continuousAt_snd rfl).eventually_ne
            (by dsimp; rw [hsuz_0]; exact one_ne_zero)
        have h3 : ∀ᶠ x : (Fin n → ℂ) × (Fin n → ℂ) in 𝓝 0, s_uz (star x.1) ≠ 0 :=
          ((hsuz_an 0).continuousAt.comp_of_eq
            (continuous_star.continuousAt.comp continuousAt_fst) (by simp)).eventually_ne
            (by dsimp; rw [star_zero, hsuz_0]; exact one_ne_zero)
        exact h1.and (h2.and h3)
      filter_upwards [hcP.tendsto.eventually hgoodP_ev,
        hlim_starQ.eventually hgoodP_ev,
        hcPr.tendsto.eventually hprimal_ev, hsuz_ev]
        with x hgp hgsq hpr ⟨hsZ_ne, hsuz_ne, hsuz_sp⟩
      have h1 := (hstar1 hgp hsuz_ne).mp (rfl : B₀ (mapP x) +
        ∑ k : Fin n, B k (mapP x) * (mapQ x).1 k = (mapQ x).2)
      have hpr' : β₀ (mapQ x) + ∑ j : Fin n, β j (mapQ x) * (mapP x).1 j = (mapP x).2 := hpr
      have h2 := (hstar2 hgsq hsuz_sp).mp hpr'
      have hU0 : U_val (mapP x) = 0 := by simp [mapP, U_val]
      rw [hU0, hg_0, one_mul, zero_add] at h1
      rw [hU0, mul_zero] at h2
      have hσ0 : σ₁ x.1 x.2 + σ₂ x.1 x.2 = 0 := by
        have h1' : V_val (mapQ x) = σ₁ x.1 x.2 := h1
        have h2' : 0 = V_val (mapQ x) + σ₂ x.1 x.2 := h2
        linear_combination -h1' - h2'
      dsimp only [σ₁, σ₂] at hσ0
      have hcomb : (∑ j : Fin n, ∑ k : Fin n, (M_mat j k + M_matᴴ j k) * x.1 j * x.2 k) /
          (s_Z x.1 * s_uz x.2) = 0 := by
        rw [← add_div] at hσ0
        convert hσ0 using 2
        simp only [add_mul, Finset.sum_add_distrib]
      exact (div_eq_zero_iff.mp hcomb).resolve_right (mul_ne_zero hsZ_ne hsuz_ne)
    obtain ⟨r_m, hr_m, hball_m⟩ := Metric.mem_nhds_iff.mp hσ_sum
    ext j₀ k₀
    simp only [Matrix.add_apply, Matrix.zero_apply]
    let ε : ℂ := ((r_m / 2 : ℝ) : ℂ)
    have hε_ne : ε ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
    let Z_e : Fin n → ℂ := ε • Pi.single j₀ 1
    let uz_e : Fin n → ℂ := ε • Pi.single k₀ 1
    have hx_ball : (Z_e, uz_e) ∈ ball (0 : (Fin n → ℂ) × (Fin n → ℂ)) r_m := by
      rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff]
      refine ⟨?_, ?_⟩ <;>
      · rw [norm_smul, Pi.norm_single, norm_one, mul_one]
        simp only [ε, Complex.norm_real, Real.norm_of_nonneg (half_pos hr_m).le]
        exact half_lt_self hr_m
    have heval : ∑ j : Fin n, ∑ k : Fin n, (M_mat j k + M_matᴴ j k) * Z_e j * uz_e k = 0 :=
      hball_m hx_ball
    rw [Finset.sum_eq_single j₀
      (fun j _ hjj₀ ↦ Finset.sum_eq_zero fun k _ ↦ by
        have h0j : Z_e j = 0 := by simp [Z_e, Pi.single_eq_of_ne hjj₀]
        rw [h0j, mul_zero, zero_mul])
      (fun hj ↦ False.elim (hj (Finset.mem_univ j₀))),
      Finset.sum_eq_single k₀
      (fun k _ hkk₀ ↦ by
        have h0k : uz_e k = 0 := by simp [uz_e, Pi.single_eq_of_ne hkk₀]
        rw [h0k, mul_zero])
      (fun hk ↦ False.elim (hk (Finset.mem_univ k₀)))] at heval
    simp only [Z_e, uz_e, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one] at heval
    exact ((mul_eq_zero.mp ((mul_eq_zero.mp heval).resolve_right hε_ne)).resolve_right hε_ne)
  have hσ₂_eq : ∀ Z uz : Fin n → ℂ, σ₂ Z uz = -σ₁ Z uz := fun Z uz ↦ by
    dsimp only [σ₁, σ₂]
    rw [← neg_div, ← Finset.sum_neg_distrib]
    refine congr_arg₂ (· / ·) (Finset.sum_congr rfl fun j _ ↦ ?_) rfl
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hjk : M_mat j k + M_matᴴ j k = 0 := by
      simpa using congr_fun (congr_fun hM_skew j) k
    have hneg : M_matᴴ j k = -M_mat j k := eq_neg_of_add_eq_zero_right hjk
    rw [hneg]; ring
  -- Add `hstar1` and `hstar2` along `W = β₀ q + ∑ j, β j q * Z j` to eliminate `σ₁`.
  have hstar3 : ∀ᶠ r : (Fin n → ℂ) × (Fin n → ℂ) × ℂ in 𝓝 0,
      let W := β₀ r.2 + ∑ j : Fin n, β j r.2 * r.1 j
      (g (U_val (r.1, W)) - 1) * V_val r.2 +
        (g_bar (V_val r.2) - 1) * U_val (r.1, W) = 0 := by
    let mapPW : (Fin n → ℂ) × (Fin n → ℂ) × ℂ → (Fin n → ℂ) × ℂ :=
      fun r ↦ (r.1, β₀ r.2 + ∑ j : Fin n, β j r.2 * r.1 j)
    have hlim_PW : Tendsto mapPW (𝓝 0) (𝓝 0) := by
      have hcPW : ContinuousAt mapPW 0 := by
        refine continuousAt_fst.prodMk ?_
        refine (hβ₀_an.continuousAt.comp_of_eq continuousAt_snd rfl).add
          (continuousAt_finset_sum_aux _ fun j _ ↦ ?_)
        exact ((hβ_an j).continuousAt.comp_of_eq continuousAt_snd rfl).mul
          ((continuous_apply j).continuousAt.comp_of_eq continuousAt_fst rfl)
      have hPW0 : mapPW 0 = 0 :=
        Prod.ext rfl (by change β₀ 0 + ∑ j, β j 0 * (0 : Fin n → ℂ) j = 0; simp [hβ₀_0])
      have h := hcPW.tendsto; rwa [hPW0] at h
    have hlim_SQ : Tendsto (fun r : (Fin n → ℂ) × (Fin n → ℂ) × ℂ ↦ star r.2) (𝓝 0) (𝓝 0) := by
      have hcSQ : ContinuousAt (fun r : (Fin n → ℂ) × (Fin n → ℂ) × ℂ ↦ star r.2) 0 :=
        continuous_star.continuousAt.comp continuousAt_snd
      have hSQ0 : star ((0 : (Fin n → ℂ) × (Fin n → ℂ) × ℂ).2) = 0 := by simp
      have h := hcSQ.tendsto; rwa [hSQ0] at h
    have hsuz_ev3 : ∀ᶠ r : (Fin n → ℂ) × (Fin n → ℂ) × ℂ in 𝓝 0,
        s_uz r.2.1 ≠ 0 ∧ s_uz (star r.1) ≠ 0 := by
      have h1 : ∀ᶠ r : (Fin n → ℂ) × (Fin n → ℂ) × ℂ in 𝓝 0, s_uz r.2.1 ≠ 0 :=
        ((hsuz_an 0).continuousAt.comp_of_eq (continuousAt_fst.comp continuousAt_snd)
          rfl).eventually_ne (by dsimp; rw [hsuz_0]; exact one_ne_zero)
      have h2 : ∀ᶠ r : (Fin n → ℂ) × (Fin n → ℂ) × ℂ in 𝓝 0, s_uz (star r.1) ≠ 0 :=
        ((hsuz_an 0).continuousAt.comp_of_eq
          (continuous_star.continuousAt.comp continuousAt_fst) (by simp)).eventually_ne
          (by dsimp; rw [star_zero, hsuz_0]; exact one_ne_zero)
      exact h1.and h2
    filter_upwards [hlim_PW.eventually hgoodP_ev,
      hlim_SQ.eventually hgoodP_ev, hdual_ev, hsuz_ev3]
      with r hgp hgsq hdu ⟨hsuz_q, hsuz_sp⟩
    have h1 := (hstar1 hgp hsuz_q).mp hdu
    have h2 := (hstar2 hgsq hsuz_sp).mp
      (rfl : β₀ r.2 + ∑ j : Fin n, β j r.2 * (mapPW r).1 j = (mapPW r).2)
    dsimp only [mapPW] at h1 h2 ⊢
    rw [hσ₂_eq] at h2
    linear_combination h1 + h2
  -- Differentiate `hstar3` wrt `uw` at `uw = 0` to prove `g u = 1 - γ * u` (`1 ≤ n`).
  let γ : ℂ := deriv g_bar 0
  have hg_lin : ∀ᶠ u : ℂ in 𝓝 0, g u = 1 - γ * u := by
    obtain ⟨O₃, hO₃_sub, hO₃_open, h0_O₃⟩ := _root_.mem_nhds_iff.mp hstar3
    obtain ⟨r₃, hr₃, hball₃⟩ := Metric.mem_nhds_iff.mp (hO₃_open.mem_nhds h0_O₃)
    obtain ⟨r_sZ, hr_sZ, hball_sZ⟩ := Metric.mem_nhds_iff.mp
      ((hsZ_an 0).continuousAt.eventually_ne (by rw [hsZ_0]; exact one_ne_zero))
    let δ₀ : ℝ := min (r₃ / 2) (r_sZ / 2)
    have hδ₀ : 0 < δ₀ := lt_min (half_pos hr₃) (half_pos hr_sZ)
    let a₀ : Fin n := ⟨0, hn⟩
    let Z₀ : Fin n → ℂ := (δ₀ : ℂ) • Pi.single a₀ 1
    have hZ₀_ne : Z₀ ≠ 0 := fun h0 ↦ hδ₀.ne' <| Complex.ofReal_eq_zero.mp
      (by simpa [Z₀] using congr_fun h0 a₀)
    have hZ₀_r3 : Z₀ ∈ ball (0 : Fin n → ℂ) r₃ := by
      rw [mem_ball_zero_iff, norm_smul, Pi.norm_single, norm_one, mul_one]
      simp only [Complex.norm_real, Real.norm_of_nonneg hδ₀.le]
      exact (min_le_left _ _).trans_lt (half_lt_self hr₃)
    have hsZ₀_ne : s_Z Z₀ ≠ 0 := hball_sZ <| by
      rw [mem_ball_zero_iff, norm_smul, Pi.norm_single, norm_one, mul_one]
      simp only [Complex.norm_real, Real.norm_of_nonneg hδ₀.le]
      exact (min_le_right _ _).trans_lt (half_lt_self hr_sZ)
    have hNT_unit : IsUnit N_matᵀ :=
      (Matrix.isUnit_iff_isUnit_det _).mpr
        (by rw [Matrix.det_transpose]; exact isUnit_iff_ne_zero.mpr hN_det_ne)
    have hNZ₀_ne : N_matᵀ.mulVec Z₀ ≠ 0 := fun h0 ↦ hZ₀_ne
      (Matrix.mulVec_injective_of_isUnit hNT_unit (h0.trans (Matrix.mulVec_zero _).symm))
    obtain ⟨k₀, hk₀⟩ := Function.ne_iff.mp hNZ₀_ne
    let u_curve : ℂ → ℂ := fun s ↦
      (β₀ (s • Pi.single k₀ 1, 0) + ∑ j : Fin n, β j (s • Pi.single k₀ 1, 0) * Z₀ j) / s_Z Z₀
    have hu_an : AnalyticAt ℂ u_curve 0 := by
      have hlin_s : AnalyticAt ℂ (fun s : ℂ ↦ (s • Pi.single (M := fun _ ↦ ℂ) k₀ 1, (0 : ℂ))) 0 :=
        (analyticAt_id.smul analyticAt_const).prod analyticAt_const
      have h0s : ((0 : ℂ) • Pi.single (M := fun _ ↦ ℂ) k₀ 1, (0 : ℂ)) = 0 := by simp
      refine ((hβ₀_an.comp_of_eq hlin_s h0s).add ?_).div analyticAt_const hsZ₀_ne
      exact Finset.analyticAt_fun_sum Finset.univ fun j _ ↦
        ((hβ_an j).comp_of_eq hlin_s h0s).mul analyticAt_const
    have hu_0 : u_curve 0 = 0 := by
      change (β₀ ((0 : ℂ) • Pi.single k₀ 1, 0) +
        ∑ j : Fin n, β j ((0 : ℂ) • Pi.single k₀ 1, 0) * Z₀ j) / s_Z Z₀ = 0
      simp only [zero_smul, Prod.mk_zero_zero, hβ₀_0, hβ_0, zero_mul, Finset.sum_const_zero,
        add_zero, zero_div]
    let c_u : ℂ := (N_matᵀ.mulVec Z₀) k₀ / s_Z Z₀
    have hc_u_ne : c_u ≠ 0 := div_ne_zero hk₀ hsZ₀_ne
    have hdu_0 : HasDerivAt u_curve c_u 0 := by
      let γs : ℂ → (Fin n → ℂ) × ℂ := fun s ↦ (s • Pi.single k₀ 1, 0)
      have hlin_s : HasDerivAt γs (Pi.single k₀ 1, 0) 0 := by
        let ls : ℂ →L[ℂ] (Fin n → ℂ) × ℂ :=
          (ContinuousLinearMap.id ℂ ℂ).smulRight (Pi.single k₀ 1, (0 : ℂ))
        have h1 : HasDerivAt ls (Pi.single k₀ 1, 0) 0 := by
          simpa [ls] using ls.hasDerivAt (x := 0)
        exact h1.congr_of_eventuallyEq
          (Eventually.of_forall fun s ↦ Prod.ext (by simp [ls, γs]) (by simp [ls, γs]))
      have hd0 : HasDerivAt (fun s : ℂ ↦ β₀ (γs s)) 0 0 := by
        have hf0 : HasFDerivAt β₀ (fderiv ℂ β₀ 0) (γs 0) := by
          simp only [γs, zero_smul, Prod.mk_zero_zero]
          exact hβ₀_an.differentiableAt.hasFDerivAt
        exact (hf0.comp_hasDerivAt 0 hlin_s).congr_deriv (hfd_β₀_uz _)
      have hdj : ∀ j : Fin n, HasDerivAt (fun s : ℂ ↦ β j (γs s) * Z₀ j)
          (N_mat j k₀ * Z₀ j) 0 := fun j ↦ by
        have hf0 : HasFDerivAt (β j) (fderiv ℂ (β j) 0) (γs 0) := by
          simp only [γs, zero_smul, Prod.mk_zero_zero]
          exact (hβ_an j).differentiableAt.hasFDerivAt
        rw [hN_apply j k₀]
        exact (hf0.comp_hasDerivAt 0 hlin_s).mul_const (Z₀ j)
      have hsum : HasDerivAt (fun s : ℂ ↦ ∑ j : Fin n, β j (γs s) * Z₀ j)
          (∑ j : Fin n, N_mat j k₀ * Z₀ j) 0 := by
        refine (HasDerivAt.sum fun j (_ : j ∈ Finset.univ) ↦ hdj j).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ ?_)
        simp
      refine ((hd0.add hsum).div_const (s_Z Z₀)).congr_deriv ?_
      simp [c_u, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    have hs_eq : ∀ᶠ s : ℂ in 𝓝 0, g (u_curve s) = 1 - γ * u_curve s := by
      have hlim_sk : Tendsto (fun s : ℂ ↦ (s • Pi.single (M := fun _ ↦ ℂ) k₀ 1, (0 : ℂ)))
          (𝓝 0) (𝓝 0) := by
        have hc_sk : ContinuousAt (fun s : ℂ ↦ (s • Pi.single (M := fun _ ↦ ℂ) k₀ 1, (0 : ℂ))) 0 :=
          (continuousAt_id.smul continuousAt_const).prodMk (continuousAt_const (y := (0 : ℂ)))
        have h0s : ((0 : ℂ) • Pi.single (M := fun _ ↦ ℂ) k₀ 1, (0 : ℂ)) = 0 := by simp
        have h := hc_sk.tendsto; rwa [h0s] at h
      have hlim_u : Tendsto u_curve (𝓝 0) (𝓝 0) := by
        have h := hu_an.continuousAt.tendsto; rwa [hu_0] at h
      have hd_ne_s : ∀ᶠ s : ℂ in 𝓝 0, 1 + d_vec k₀ * s ≠ 0 :=
        (continuousAt_const.add (continuousAt_const.mul continuousAt_id)).eventually_ne (by simp)
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr₃, hd_ne_s,
        hlim_u.eventually hg_an.eventually_analyticAt,
        hlim_sk.eventually hβ₀_an.eventually_analyticAt,
        hlim_sk.eventually
          (Filter.eventually_all.mpr fun j ↦ (hβ_an j).eventually_analyticAt)]
        with s hs_ball hs_d hg_us hβ0_s hβj_s
      let uz_s : Fin n → ℂ := s • Pi.single k₀ 1
      have huz_s_ball : uz_s ∈ ball (0 : Fin n → ℂ) r₃ := by
        rw [mem_ball_zero_iff] at hs_ball ⊢
        rw [norm_smul, Pi.norm_single, norm_one, mul_one]
        exact hs_ball
      have hsuz_s : s_uz uz_s = 1 + d_vec k₀ * s := by
        dsimp [s_uz, uz_s]
        rw [Finset.sum_eq_single k₀
          (fun k _ hkk₀ ↦ by simp [Pi.single_eq_of_ne hkk₀])
          (fun hk ↦ False.elim (hk (Finset.mem_univ k₀)))]
        simp
      let U_t : ℂ → ℂ := fun t ↦
        (β₀ (uz_s, t) + ∑ j : Fin n, β j (uz_s, t) * Z₀ j) / s_Z Z₀
      let V_t : ℂ → ℂ := fun t ↦ t * (1 + d_vec k₀ * s)⁻¹
      have hUt_0 : U_t 0 = u_curve s := rfl
      have hUt_diff : DifferentiableAt ℂ U_t 0 := by
        have hlin_t : DifferentiableAt ℂ (fun t : ℂ ↦ (uz_s, t)) 0 :=
          (differentiableAt_const uz_s).prodMk differentiableAt_id
        have hd0 : DifferentiableAt ℂ (fun t : ℂ ↦ β₀ (uz_s, t)) 0 :=
          hβ0_s.differentiableAt.comp 0 hlin_t
        have hdj : DifferentiableAt ℂ (fun t : ℂ ↦ ∑ j : Fin n, β j (uz_s, t) * Z₀ j) 0 :=
          DifferentiableAt.fun_sum fun j _ ↦
            ((hβj_s j).differentiableAt.comp 0 hlin_t).mul (differentiableAt_const _)
        exact (hd0.add hdj).div_const (s_Z Z₀)
      have hd_Vt : HasDerivAt V_t (1 + d_vec k₀ * s)⁻¹ 0 := by
        simpa [V_t] using (hasDerivAt_id (0 : ℂ)).mul_const (1 + d_vec k₀ * s)⁻¹
      have hgUt_diff : DifferentiableAt ℂ (fun t : ℂ ↦ g (U_t t) - 1) 0 :=
        (hg_us.differentiableAt.comp 0 hUt_diff).sub (differentiableAt_const 1)
      have hd_term1 : HasDerivAt (fun t : ℂ ↦ (g (U_t t) - 1) * V_t t)
          ((g (u_curve s) - 1) * (1 + d_vec k₀ * s)⁻¹) 0 := by
        refine (hgUt_diff.hasDerivAt.mul hd_Vt).congr_deriv ?_
          |>.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
        have hVt0 : V_t 0 = 0 := by simp [V_t]
        simp [hVt0, hUt_0]
      have hd_gbar : HasDerivAt (fun t : ℂ ↦ g_bar (V_t t) - 1)
          (γ * (1 + d_vec k₀ * s)⁻¹) 0 := by
        have hVt0 : V_t 0 = 0 := by simp [V_t]
        have hf_gb : HasDerivAt g_bar γ (V_t 0) := by
          rw [hVt0]; exact hg_bar_an.differentiableAt.hasDerivAt
        exact (hf_gb.comp 0 hd_Vt).sub_const 1
      have hd_term2 : HasDerivAt (fun t : ℂ ↦ (g_bar (V_t t) - 1) * U_t t)
          ((γ * (1 + d_vec k₀ * s)⁻¹) * u_curve s) 0 := by
        refine (hd_gbar.mul hUt_diff.hasDerivAt).congr_deriv ?_
          |>.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
        have hgb0 : g_bar (V_t 0) - 1 = 0 := by simp [V_t, hg_bar_0]
        simp [hgb0, hUt_0]
      have hev_t0 : (fun t : ℂ ↦ (g (U_t t) - 1) * V_t t + (g_bar (V_t t) - 1) * U_t t) =ᶠ[𝓝 0]
          fun _ ↦ 0 := by
        filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr₃] with t ht_ball
        have hr_mem : (Z₀, (uz_s, t)) ∈ ball (0 : (Fin n → ℂ) × (Fin n → ℂ) × ℂ) r₃ := by
          rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff, Prod.norm_def, max_lt_iff]
          exact ⟨mem_ball_zero_iff.mp hZ₀_r3, mem_ball_zero_iff.mp huz_s_ball,
            mem_ball_zero_iff.mp ht_ball⟩
        have hsub := hO₃_sub (hball₃ hr_mem)
        simpa [U_val, V_val, hsuz_s, div_eq_mul_inv, U_t, V_t] using hsub
      have hzero_d := (hd_term1.add hd_term2).unique
        ((hasDerivAt_const (0 : ℂ) (0 : ℂ)).congr_of_eventuallyEq hev_t0)
      have hfac : ((g (u_curve s) - 1 + γ * u_curve s) * (1 + d_vec k₀ * s)⁻¹) = 0 := by
        linear_combination hzero_d
      have hlin0 := (mul_eq_zero.mp hfac).resolve_right (inv_ne_zero hs_d)
      linear_combination hlin0
    let L_u : ℂ ≃L[ℂ] ℂ :=
      LinearEquiv.toContinuousLinearEquiv
        { toFun := fun w ↦ w * c_u
          map_add' := fun x y ↦ add_mul x y c_u
          map_smul' := fun r x ↦ by simp [smul_eq_mul, mul_assoc]
          invFun := fun w ↦ w * c_u⁻¹
          left_inv := fun x ↦ by field_simp [hc_u_ne]
          right_inv := fun x ↦ by field_simp [hc_u_ne] }
    have hfd_u : fderiv ℂ u_curve 0 = (L_u : ℂ →L[ℂ] ℂ) := by
      rw [hdu_0.hasFDerivAt.fderiv]
      refine ContinuousLinearMap.ext fun w ↦ ?_
      simp [L_u]
    obtain ⟨eu, heu_coe, h0_eu_src, heu_sub, _, _⟩ :=
      hu_an.exists_openPartialHomeomorph hfd_u hs_eq
    have heu_0 : eu 0 = 0 := by rw [heu_coe]; exact hu_0
    have h0_eu_tgt : (0 : ℂ) ∈ eu.target := heu_0 ▸ eu.map_source h0_eu_src
    filter_upwards [eu.open_target.mem_nhds h0_eu_tgt] with u hu
    have hs_src : eu.symm u ∈ eu.source := eu.map_target hu
    have hsub : g (u_curve (eu.symm u)) = 1 - γ * u_curve (eu.symm u) := heu_sub hs_src
    have hright : u_curve (eu.symm u) = u := by rw [← heu_coe, eu.right_inv hu]
    rwa [hright] at hsub
  -- Prove `star γ = -γ` by substituting `g` and `g_bar` into `hstar3` at `Z = 0, uz = 0`.
  have hγ_skew : star γ = -γ := by
    have hg_bar_lin : ∀ᶠ v : ℂ in 𝓝 0, g_bar v = 1 - star γ * v := by
      have hst0 : Tendsto (star : ℂ → ℂ) (𝓝 0) (𝓝 0) := by
        simpa using (continuous_star (R := ℂ)).tendsto 0
      filter_upwards [hst0.eventually hg_lin] with v hv
      change star (g (star v)) = 1 - star γ * v
      rw [hv, star_sub, star_one, star_mul', star_star]
    have hc_t3 : ContinuousAt
        (fun t : ℂ ↦ ((0 : Fin n → ℂ), ((0 : Fin n → ℂ), t))) 0 :=
      (continuousAt_const (y := (0 : Fin n → ℂ))).prodMk
        ((continuousAt_const (y := (0 : Fin n → ℂ))).prodMk continuousAt_id)
    have hlim_βt : Tendsto (fun t : ℂ ↦ β₀ (0, t)) (𝓝 0) (𝓝 0) := by
      have hc_βt : ContinuousAt (fun t : ℂ ↦ β₀ (0, t)) 0 :=
        hβ₀_an.continuousAt.comp_of_eq
          ((continuousAt_const (y := (0 : Fin n → ℂ))).prodMk continuousAt_id) rfl
      have hβt0 : β₀ (0, 0) = 0 := hβ₀_0
      have h := hc_βt.tendsto; rwa [hβt0] at h
    have hev_γ : ∀ᶠ t : ℂ in 𝓝 0,
        (γ + star γ) * β₀ (0, t) * t = 0 ∧ fB₀ (β₀ (0, t)) = t := by
      filter_upwards [hc_t3.tendsto.eventually hstar3,
        hlim_βt.eventually hg_lin, hg_bar_lin, hfB₀_inv]
        with t ht3 hgt hgbt hfinv
      change (g (U_val (0, β₀ (0, t) + ∑ j, β j (0, t) * (0 : Fin n → ℂ) j)) - 1) * V_val (0, t) +
        (g_bar (V_val (0, t)) - 1) *
          U_val (0, β₀ (0, t) + ∑ j, β j (0, t) * (0 : Fin n → ℂ) j) = 0 at ht3
      simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero, U_val, V_val, hsZ_0,
        hsuz_0, div_one] at ht3
      rw [hgt, hgbt] at ht3
      exact ⟨by linear_combination -ht3, hfinv⟩
    obtain ⟨δ_γ, hδ_γ, hball_γ⟩ := Metric.mem_nhds_iff.mp hev_γ
    let t₀ : ℂ := ((δ_γ / 2 : ℝ) : ℂ)
    have ht₀_ne : t₀ ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
    have ht₀_ball : t₀ ∈ ball (0 : ℂ) δ_γ := by
      rw [mem_ball_zero_iff]
      simp only [t₀, Complex.norm_real, Real.norm_of_nonneg (half_pos hδ_γ).le]
      exact half_lt_self hδ_γ
    obtain ⟨hmul0, hfinv0⟩ := hball_γ ht₀_ball
    have hβt₀_ne : β₀ (0, t₀) ≠ 0 := fun h0 ↦ ht₀_ne (by rw [← hfinv0, h0, hfB₀_0])
    have hsum0 : γ + star γ = 0 :=
      ((mul_eq_zero.mp ((mul_eq_zero.mp hmul0).resolve_right ht₀_ne)).resolve_right hβt₀_ne)
    linear_combination hsum0
  -- Conclude via `isSomePseudoSphericalAt_of_bilinear_hermitian` with `H = (I / 2) • M_mat`.
  let H : Matrix (Fin n) (Fin n) ℂ := ((Complex.I / 2) : ℂ) • M_mat
  let c : Fin n → ℂ := fun j ↦ star (d_vec j)
  have hH_symm : ∀ i j : Fin n, H j i = star (H i j) := fun i j ↦ by
    have hij : M_mat i j + star (M_mat j i) = 0 := by
      simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun hM_skew i) j
    have hst : star (M_mat i j) = -M_mat j i := by
      have h1 := congr_arg star hij
      rw [star_add, star_star, star_zero] at h1
      exact eq_neg_of_add_eq_zero_left h1
    simp only [H, Matrix.smul_apply, smul_eq_mul, star_mul', star_div₀, Complex.star_def,
      Complex.conj_I, star_ofNat]
    rw [← Complex.star_def, hst]
    ring
  have hH_unit : IsUnit H := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_smul, Fintype.card_fin, isUnit_iff_ne_zero]
    exact mul_ne_zero (pow_ne_zero n (div_ne_zero Complex.I_ne_zero two_ne_zero)) hM_det_ne
  have hloc : ∀ᶠ p : (Fin n → ℂ) × ℂ in 𝓝 0,
      p ∈ TauCeti.graphedHypersurfaceTBar n Θ₁ U₁ ↔
        p.2 * (1 + (∑ m : Fin n, star (c m) * star (p.1 m)) + (γ / 2) * star p.2) -
          star p.2 * (1 + (∑ j : Fin n, c j * p.1 j) - (γ / 2) * p.2) =
            2 * Complex.I * hermitianSesqForm H p.1 p.1 := by
    have hsuz_sp_ev : ∀ᶠ p : (Fin n → ℂ) × ℂ in 𝓝 0, s_uz (star p.1) ≠ 0 :=
      ((hsuz_an 0).continuousAt.comp_of_eq
        (continuous_star.continuousAt.comp continuousAt_fst) (by simp)).eventually_ne
        (by dsimp; rw [star_zero, hsuz_0]; exact one_ne_zero)
    have hlim_U : Tendsto U_val (𝓝 0) (𝓝 0) := by
      have h := hU_an.continuousAt.tendsto; rwa [hU_0] at h
    filter_upwards [hU₁.mem_nhds h0₁.1, hgoodP_ev, hsuz_sp_ev,
      hlim_U.eventually hg_lin]
      with p hpU₁ hgp hsuz_sp hgp_lin
    have hsZ_ne : s_Z p.1 ≠ 0 := hgp.1
    have hstar_sZ : star (s_Z p.1) = 1 + ∑ m : Fin n, star (c m) * star (p.1 m) := by
      simp [s_Z, c, star_add, star_sum, star_mul']
    have hsZ_c : s_Z p.1 = 1 + ∑ j : Fin n, c j * p.1 j := rfl
    have hsuz_eq : s_uz (star p.1) = star (s_Z p.1) := by
      simp [s_Z, s_uz, star_add, star_sum, star_mul']
    have hconj_snoc : TauCeti.conjTBar n p = (p.1, snocE (star p)) :=
      Prod.ext rfl (funext fun μ ↦ Fin.lastCases (by simp [snocE]) (fun _ ↦ by simp [snocE]) μ)
    have hmem_iff : p ∈ TauCeti.graphedHypersurfaceTBar n Θ₁ U₁ ↔
        B₀ p + ∑ k : Fin n, B k p * (star p).1 k = (star p).2 := by
      rw [TauCeti.mem_graphedHypersurfaceTBar_iff, and_iff_right hpU₁, hconj_snoc, hΘ₁_eq]
      change (p.2 = β₀ (star p) + ∑ j : Fin n, β j (star p) * p.1 j) ↔ _
      rw [← star_inj, eq_comm, star_add, star_sum]
      have h0s : star (β₀ (star p)) = B₀ p := by simp [B₀]
      have hjs : ∀ k : Fin n, star (β k (star p) * p.1 k) = B k p * (star p).1 k :=
        fun k ↦ by rw [star_mul']; simp [B]
      rw [h0s]; simp_rw [hjs]; rfl
    rw [hmem_iff, hstar1 hgp hsuz_sp, hgp_lin]
    have hV_sp : V_val (star p) = star p.2 / star (s_Z p.1) := by
      simp [V_val, hsuz_eq]
    have h2IH : 2 * Complex.I * hermitianSesqForm H p.1 p.1 =
        -(∑ j : Fin n, ∑ k : Fin n, M_mat j k * p.1 j * star (p.1 k)) := by
      rw [hermitianSesqForm_def]
      simp only [H, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum,
        ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      ring_nf; rw [Complex.I_sq]; ring
    rw [hV_sp, ← hstar_sZ, ← hsZ_c, h2IH]
    dsimp only [U_val, σ₁]
    have hsuz_eq' : s_uz (star p).1 = star (s_Z p.1) := hsuz_eq
    rw [hsuz_eq']
    have hst_ne : star (s_Z p.1) ≠ 0 := star_ne_zero.mpr hsZ_ne
    set S := s_Z p.1
    set Sb := star (s_Z p.1)
    set SM := ∑ j : Fin n, ∑ k : Fin n, M_mat j k * p.1 j * (star p).1 k
    change (1 - γ * (p.2 / S)) * (star p.2 / Sb) = p.2 / S + SM / (S * Sb) ↔
      p.2 * (Sb + γ / 2 * star p.2) - star p.2 * (S - γ / 2 * p.2) = -SM
    constructor
    · intro heq
      field_simp [hsZ_ne, hst_ne] at heq
      linear_combination -heq
    · intro heq
      field_simp [hsZ_ne, hst_ne]
      linear_combination -heq
  exact isSomePseudoSphericalAt_of_bilinear_hermitian h0₁ hH_symm hH_unit hγ_skew hloc

end HyperplaneSegreRigidity

end PaperLib.Geometry.Complex.CRHypersurface
