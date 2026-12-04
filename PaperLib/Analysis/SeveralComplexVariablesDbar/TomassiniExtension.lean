/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.SeveralComplexVariablesDbar.HoloFrobenius
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Analytic.Complexification.Basic
import TauCeti.Analysis.Analytic.Inverse

/-!
# Tomassini CR Extension for Tangential Real-Analytic `3`-Manifolds

This module proves the Tomassini CR extension step (`exists_holo_graph_of_cr3`): a real-analytic
`3`-manifold `M_S` inside a graph hypersurface `M = {graphDefFn φ = 0} ⊂ ℂ³` everywhere tangent to
the complex tangent bundle `H_ℝ(M)` is locally a holomorphic graph `z₀ = G₀(z₁, z₂)` over a
real-analytic hypersurface `N = {x₂ = g₂(x₁, y₁, y₂)} ⊂ ℂ²`.
-/

@[expose] public section

open Complex Filter Function Metric Real Set Topology
open scoped ComplexConjugate

namespace Complex

/-- Derivative of the real-analytic hypersurface graph map
`p ↦ (p 0 + I * p 1, g₂ p + I * p 2) : (Fin 3 → ℝ) → ℂ × ℂ`. -/
theorem fderiv_graphPhi_apply {g₂ : (Fin 3 → ℝ) → ℝ} {p : Fin 3 → ℝ}
    (hg₂ : DifferentiableAt ℝ g₂ p) (w : Fin 3 → ℝ) :
    fderiv ℝ (fun x : Fin 3 → ℝ ↦ ((x 0 : ℂ) + I * (x 1 : ℂ), (g₂ x : ℂ) + I * (x 2 : ℂ))) p w =
      ((w 0 : ℂ) + I * (w 1 : ℂ), (fderiv ℝ g₂ p w : ℂ) + I * (w 2 : ℂ)) := by
  let mulI : ℂ →L[ℝ] ℂ := (ContinuousLinearMap.mul ℂ ℂ I).restrictScalars ℝ
  let e0 : (Fin 3 → ℝ) →L[ℝ] ℂ := Complex.ofRealCLM.comp (ContinuousLinearMap.proj 0)
  let e1 : (Fin 3 → ℝ) →L[ℝ] ℂ :=
    mulI.comp (Complex.ofRealCLM.comp (ContinuousLinearMap.proj 1))
  let e2 : (Fin 3 → ℝ) →L[ℝ] ℂ :=
    mulI.comp (Complex.ofRealCLM.comp (ContinuousLinearMap.proj 2))
  have h1 : HasFDerivAt (fun x : Fin 3 → ℝ ↦ (x 0 : ℂ) + I * (x 1 : ℂ)) (e0 + e1) p :=
    e0.hasFDerivAt.add e1.hasFDerivAt
  have h2 : HasFDerivAt (fun x : Fin 3 → ℝ ↦ (g₂ x : ℂ) + I * (x 2 : ℂ))
      (Complex.ofRealCLM.comp (fderiv ℝ g₂ p) + e2) p :=
    (Complex.ofRealCLM.hasFDerivAt.comp p hg₂.hasFDerivAt).add e2.hasFDerivAt
  rw [(h1.prodMk h2).fderiv]
  apply Prod.ext <;> simp [mulI, e0, e1, e2]

/-! ### Section 3: Graph Reparametrization and Tomassini CR Extension -/

section TomassiniExtension

/-- Given an `ℝ`-linear map `L : (Fin 3 → ℝ) →L[ℝ] ℂ²`, there exists a `ℂ`-linear equivalence
`A : ℂ × ℂ ≃L[ℂ] ℂ²` such that `(A.symm (L w)).2.re = 0` for all `w : Fin 3 → ℝ`. -/
private lemma exists_complexFrame_normal_re_zero
    (L : (Fin 3 → ℝ) →L[ℝ] EuclideanSpace ℂ (Fin 2)) :
    ∃ A : (ℂ × ℂ) ≃L[ℂ] EuclideanSpace ℂ (Fin 2),
      ∀ w : Fin 3 → ℝ, (A.symm (L w)).2.re = 0 := by
  let M : EuclideanSpace ℂ (Fin 2) →ₗ[ℝ] (Fin 3 → ℝ) :=
    { toFun := fun v i ↦
        (conj (v.ofLp 0) * (L (Pi.single i 1)).ofLp 0 +
          conj (v.ofLp 1) * (L (Pi.single i 1)).ofLp 1).re
      map_add' := fun v w ↦ by
        ext i; simp only [PiLp.add_apply, map_add, add_mul, Complex.add_re, Pi.add_apply]; ring
      map_smul' := fun c v ↦ by
        ext i
        simp only [PiLp.smul_apply, Complex.real_smul, map_mul, Complex.conj_ofReal, mul_assoc,
          ← mul_add, Complex.re_ofReal_mul, RingHom.id_apply, Pi.smul_apply, smul_eq_mul] }
  have hlt : Module.finrank ℝ (Fin 3 → ℝ) < Module.finrank ℝ (EuclideanSpace ℂ (Fin 2)) := by
    have h1 : Module.finrank ℝ (Fin 3 → ℝ) = 3 := by simp
    have h2 : Module.finrank ℝ (EuclideanSpace ℂ (Fin 2)) = 4 := by
      rw [← Module.finrank_mul_finrank ℝ ℂ (EuclideanSpace ℂ (Fin 2)),
        finrank_euclideanSpace_fin, Complex.finrank_real_complex]
    omega
  have hker : ∃ n₀ : EuclideanSpace ℂ (Fin 2), n₀ ≠ 0 ∧ M n₀ = 0 := by
    by_contra h
    push Not at h
    have hinj : Function.Injective M := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro x hx
      by_contra hx0
      exact h x hx0 hx
    exact absurd (LinearMap.finrank_le_finrank_of_injective hinj) (not_le.mpr hlt)
  obtain ⟨n₀, hn₀_ne, hn₀_M⟩ := hker
  set a : ℂ := n₀.ofLp 0
  set b : ℂ := n₀.ofLp 1
  have hab_pos : 0 < Complex.normSq a + Complex.normSq b := by
    by_contra h
    push Not at h
    have ha0 : Complex.normSq a = 0 := by
      linarith [Complex.normSq_nonneg a, Complex.normSq_nonneg b]
    have hb0 : Complex.normSq b = 0 := by
      linarith [Complex.normSq_nonneg a, Complex.normSq_nonneg b]
    exact hn₀_ne (by
      ext i; fin_cases i
      · exact Complex.normSq_eq_zero.mp ha0
      · exact Complex.normSq_eq_zero.mp hb0)
  have hab_ne : ((Complex.normSq a + Complex.normSq b : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hab_pos.ne'
  set c : ℝ := (Complex.normSq a + Complex.normSq b)⁻¹
  let v₁ : EuclideanSpace ℂ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℂ).symm ![-conj b, conj a]
  let A_lin : (ℂ × ℂ) ≃ₗ[ℂ] EuclideanSpace ℂ (Fin 2) :=
    { toFun := fun z ↦ z.1 • v₁ + z.2 • n₀
      invFun := fun w ↦
        ((c : ℂ) * (-b * w.ofLp 0 + a * w.ofLp 1),
          (c : ℂ) * (conj a * w.ofLp 0 + conj b * w.ofLp 1))
      map_add' := fun z w ↦ by simp only [Prod.fst_add, Prod.snd_add, add_smul]; abel
      map_smul' := fun r z ↦ by
        simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, smul_add, smul_smul,
          smul_eq_mul]
      left_inv := fun z ↦ by
        have hma : a * conj a = (Complex.normSq a : ℂ) := Complex.mul_conj a
        have hmb : b * conj b = (Complex.normSq b : ℂ) := Complex.mul_conj b
        have hc_eq : (c : ℂ) * ((Complex.normSq a : ℂ) + (Complex.normSq b : ℂ)) = 1 := by
          rw [← Complex.ofReal_add, ← Complex.ofReal_mul, inv_mul_cancel₀ hab_pos.ne',
            Complex.ofReal_one]
        apply Prod.ext
        · change (c : ℂ) * (-b * (z.1 * (-conj b) + z.2 * a) +
            a * (z.1 * conj a + z.2 * b)) = z.1
          linear_combination z.1 * hc_eq + (c : ℂ) * z.1 * (hma + hmb)
        · change (c : ℂ) * (conj a * (z.1 * (-conj b) + z.2 * a) +
            conj b * (z.1 * conj a + z.2 * b)) = z.2
          linear_combination z.2 * hc_eq + (c : ℂ) * z.2 * (hma + hmb)
      right_inv := fun w ↦ by
        have hma : a * conj a = (Complex.normSq a : ℂ) := Complex.mul_conj a
        have hmb : b * conj b = (Complex.normSq b : ℂ) := Complex.mul_conj b
        have hc_eq : (c : ℂ) * ((Complex.normSq a : ℂ) + (Complex.normSq b : ℂ)) = 1 := by
          rw [← Complex.ofReal_add, ← Complex.ofReal_mul, inv_mul_cancel₀ hab_pos.ne',
            Complex.ofReal_one]
        ext i; fin_cases i
        · change ((c : ℂ) * (-b * w.ofLp 0 + a * w.ofLp 1)) * (-conj b) +
            ((c : ℂ) * (conj a * w.ofLp 0 + conj b * w.ofLp 1)) * a = w.ofLp 0
          linear_combination w.ofLp 0 * hc_eq + (c : ℂ) * w.ofLp 0 * (hma + hmb)
        · change ((c : ℂ) * (-b * w.ofLp 0 + a * w.ofLp 1)) * conj a +
            ((c : ℂ) * (conj a * w.ofLp 0 + conj b * w.ofLp 1)) * b = w.ofLp 1
          linear_combination w.ofLp 1 * hc_eq + (c : ℂ) * w.ofLp 1 * (hma + hmb) }
  refine ⟨A_lin.toContinuousLinearEquiv, fun w ↦ ?_⟩
  have hw : w = ∑ i : Fin 3, w i • Pi.single i (1 : ℝ) := by
    ext k; simp [Finset.sum_apply, Pi.single_apply]
  have hre : (conj a * (L w).ofLp 0 + conj b * (L w).ofLp 1).re = 0 := by
    rw [hw, map_sum]
    have h0 : (∑ i : Fin 3, L (w i • Pi.single i (1 : ℝ))).ofLp 0 =
        ∑ i : Fin 3, (w i : ℂ) * (L (Pi.single i (1 : ℝ))).ofLp 0 := by
      simp [map_smul, Complex.real_smul]
    have h1 : (∑ i : Fin 3, L (w i • Pi.single i (1 : ℝ))).ofLp 1 =
        ∑ i : Fin 3, (w i : ℂ) * (L (Pi.single i (1 : ℝ))).ofLp 1 := by
      simp [map_smul, Complex.real_smul]
    rw [h0, h1, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Complex.re_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hi : (conj a * (L (Pi.single i 1)).ofLp 0 +
        conj b * (L (Pi.single i 1)).ofLp 1).re = 0 := congrFun hn₀_M i
    rw [show conj a * ((w i : ℂ) * (L (Pi.single i 1)).ofLp 0) +
        conj b * ((w i : ℂ) * (L (Pi.single i 1)).ofLp 1) =
        (w i : ℂ) * (conj a * (L (Pi.single i 1)).ofLp 0 +
          conj b * (L (Pi.single i 1)).ofLp 1) by ring,
      Complex.re_ofReal_mul, hi, mul_zero]
  change ((c : ℂ) * (conj a * (L w).ofLp 0 + conj b * (L w).ofLp 1)).re = 0
  rw [Complex.re_ofReal_mul, hre, mul_zero]

/-- **Tomassini CR Extension**: given a real-analytic `3`-manifold `γ_M(u) = graphLift φ (γ u)`
in `M = {graphDefFn φ = 0} ⊂ ℂ³` with `T M_S ⊆ H_ℝ(M)` everywhere, there exist a `ℂ`-linear
equivalence `A : ℂ × ℂ ≃L[ℂ] ℂ²`, a real-analytic reparametrization `P_inv` near `0`, a
real-analytic graph `g₂ : (Fin 3 → ℝ) → ℝ` with `g₂ 0 = 0, D g₂ 0 = 0`, and a **holomorphic**
function `G₀ : ℂ × ℂ → ℂ` at `(0, 0)` with `G₀ 0 = 0` such that near `p = 0`:
`γ_M (P_inv p) = γ_M 0 + G₀ (Φ p) • e₀ + tailEmb 1 (A (Φ p))`,
where `Φ p = (p 0 + I * p 1, g₂ p + I * p 2)`. -/
theorem exists_holo_graph_of_cr3 {ρ η : ℝ} (hρ : 0 < ρ) (hη : 0 < η)
    {φ : ℝ × EuclideanSpace ℂ (Fin 2) → ℝ}
    (hφ : AnalyticOnNhd ℝ φ (ball (0 : ℝ × EuclideanSpace ℂ (Fin 2)) ρ))
    {γ : (Fin 3 → ℝ) → ℝ × EuclideanSpace ℂ (Fin 2)}
    (hγ : AnalyticOnNhd ℝ γ (ball 0 η))
    (hγ_ball : ∀ u ∈ ball (0 : Fin 3 → ℝ) η, γ u ∈ ball 0 (ρ / 2))
    (hinj : Function.Injective (fderiv ℝ γ 0))
    (hT : ∀ u ∈ ball (0 : Fin 3 → ℝ) η, ∀ w : Fin 3 → ℝ,
      cdiff (graphDefFn φ) (graphLift φ (γ u))
        (fderiv ℝ (fun v ↦ graphLift φ (γ v)) u w) = 0) :
    ∃ (A : (ℂ × ℂ) ≃L[ℂ] EuclideanSpace ℂ (Fin 2))
      (P_inv : (Fin 3 → ℝ) → (Fin 3 → ℝ))
      (g₂ : (Fin 3 → ℝ) → ℝ)
      (G₀ : (ℂ × ℂ) → ℂ),
      AnalyticAt ℝ P_inv 0 ∧ P_inv 0 = 0 ∧
      AnalyticAt ℝ g₂ 0 ∧ g₂ 0 = 0 ∧ fderiv ℝ g₂ 0 = 0 ∧
      AnalyticAt ℂ G₀ (0, 0) ∧ G₀ (0, 0) = 0 ∧
      (∀ᶠ p in 𝓝 (0 : Fin 3 → ℝ), P_inv p ∈ ball 0 η ∧
        graphLift φ (γ (P_inv p)) = graphLift φ (γ 0) +
          G₀ ((p 0 : ℂ) + I * (p 1 : ℂ), (g₂ p : ℂ) + I * (p 2 : ℂ)) •
            EuclideanSpace.single (0 : Fin 3) (1 : ℂ) +
          tailEmb 1 (A ((p 0 : ℂ) + I * (p 1 : ℂ), (g₂ p : ℂ) + I * (p 2 : ℂ)))) := by
  let γ_M : (Fin 3 → ℝ) → EuclideanSpace ℂ (Fin 3) := fun u ↦ graphLift φ (γ u)
  have hγM_an : AnalyticOnNhd ℝ γ_M (ball 0 η) := fun u hu ↦ by
    have hq := hγ_ball u hu
    have hgl : AnalyticAt ℝ (graphLift φ) (γ u) :=
      ((liftZeroCLM 1).analyticAt (γ u)).sub
        (((Complex.ofRealCLM.analyticAt _).comp
          (hφ (γ u) (ball_subset_ball (by linarith) hq))).smul analyticAt_const)
    exact hgl.comp (hγ u hu)
  -- Step 1: `u ↦ (γ u).2` has injective derivative at `0`.
  let γ_tail : (Fin 3 → ℝ) → EuclideanSpace ℂ (Fin 2) := fun u ↦ (γ u).2
  have hγt_an : AnalyticOnNhd ℝ γ_tail (ball 0 η) := fun u hu ↦
    (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℂ (Fin 2))).analyticAt _ |>.comp (hγ u hu)
  have hγt_inj : Function.Injective (fderiv ℝ γ_tail 0) := by
    intro w₁ w₂ h
    have hsub : fderiv ℝ γ_tail 0 (w₁ - w₂) = 0 := by rw [map_sub, h, sub_self]
    have h0 : (0 : Fin 3 → ℝ) ∈ ball 0 η := mem_ball_self hη
    have hγMd : DifferentiableAt ℝ γ_M 0 := (hγM_an 0 h0).differentiableAt
    have hcomp_im : fderiv ℝ γ 0 (w₁ - w₂) = imTailCLM 1 (fderiv ℝ γ_M 0 (w₁ - w₂)) := by
      have heq : imTailCLM 1 ∘ γ_M = γ := funext fun u ↦ imTailCLM_graphLift φ (γ u)
      have hd := ((imTailCLM 1).hasFDerivAt.comp 0 hγMd.hasFDerivAt).fderiv
      rw [heq] at hd
      rw [hd, ContinuousLinearMap.comp_apply]
    have hcomp_t : fderiv ℝ γ_tail 0 (w₁ - w₂) = euclideanTail (fderiv ℝ γ_M 0 (w₁ - w₂)) := by
      have heq : (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℂ (Fin 2))) ∘ γ = γ_tail := rfl
      have hd := ((ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℂ (Fin 2))).hasFDerivAt.comp 0
        (hγ 0 h0).differentiableAt.hasFDerivAt).fderiv
      rw [heq] at hd
      rw [hd, ContinuousLinearMap.comp_apply, hcomp_im]
      rfl
    have htail0 : euclideanTail (fderiv ℝ γ_M 0 (w₁ - w₂)) = 0 := hcomp_t.symm.trans hsub
    have hcd0 : cdiff (graphDefFn φ) (γ_M 0) (fderiv ℝ γ_M 0 (w₁ - w₂)) = 0 := hT 0 h0 (w₁ - w₂)
    have hq0 : imTailCLM 1 (γ_M 0) ∈ ball 0 (ρ / 2) := by
      rw [imTailCLM_graphLift]; exact hγ_ball 0 h0
    have hM0 : fderiv ℝ γ_M 0 (w₁ - w₂) = 0 := by
      rw [eq_tangLift_of_cdiff_eq_zero hφ hq0 hcd0, htail0, map_zero]
    rw [hM0, map_zero] at hcomp_im
    exact sub_eq_zero.mp (hinj (hcomp_im.trans (map_zero _).symm))
  -- Step 2: Choose complex frame `A : ℂ × ℂ ≃L[ℂ] ℂ²` with `(A⁻¹ (D γ_tail 0 w)).2.re = 0`.
  obtain ⟨A, hA_re0⟩ := exists_complexFrame_normal_re_zero (fderiv ℝ γ_tail 0)
  let z_map : (Fin 3 → ℝ) → ℂ × ℂ := fun u ↦ A.symm (γ_tail u - γ_tail 0)
  have hz_an : AnalyticOnNhd ℝ z_map (ball 0 η) := fun u hu ↦
    ((A.symm.toContinuousLinearMap.restrictScalars ℝ).analyticAt _).comp
      ((hγt_an u hu).sub analyticAt_const)
  have hDz0 : fderiv ℝ z_map 0 =
      (A.symm.toContinuousLinearMap.restrictScalars ℝ).comp (fderiv ℝ γ_tail 0) := by
    have hd1 : HasFDerivAt (fun u ↦ γ_tail u - γ_tail 0) (fderiv ℝ γ_tail 0) 0 := by
      have h := (hγt_an 0 (mem_ball_self hη)).differentiableAt.hasFDerivAt.sub
        (hasFDerivAt_const (γ_tail 0) (0 : Fin 3 → ℝ))
      rwa [sub_zero] at h
    exact ((A.symm.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp 0 hd1).fderiv
  let π₃ : (ℂ × ℂ) →L[ℝ] (Fin 3 → ℝ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun z ↦ ![z.1.re, z.1.im, z.2.im]
        map_add' := fun z w ↦ by ext i; fin_cases i <;> simp
        map_smul' := fun c z ↦ by ext i; fin_cases i <;> simp }
  let P : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun u ↦ π₃ (z_map u)
  have hP_an : AnalyticAt ℝ P 0 := (π₃.analyticAt _).comp (hz_an 0 (mem_ball_self hη))
  have hP0 : P 0 = 0 := by
    ext i; fin_cases i <;> simp [P, π₃, z_map]
  have hDP_inj : Function.Injective (fderiv ℝ P 0) := by
    intro w₁ w₂ h
    have hsub : fderiv ℝ P 0 (w₁ - w₂) = 0 := by rw [map_sub, h, sub_self]
    have hDP : fderiv ℝ P 0 = π₃.comp (fderiv ℝ z_map 0) :=
      (π₃.hasFDerivAt.comp 0 (hz_an 0 (mem_ball_self hη)).differentiableAt.hasFDerivAt).fderiv
    rw [hDP, ContinuousLinearMap.comp_apply] at hsub
    set v : ℂ × ℂ := fderiv ℝ z_map 0 (w₁ - w₂)
    have hv1r : v.1.re = 0 := congrFun hsub 0
    have hv1i : v.1.im = 0 := congrFun hsub 1
    have hv2i : v.2.im = 0 := congrFun hsub 2
    have hv2r : v.2.re = 0 := by
      dsimp only [v]; rw [hDz0, ContinuousLinearMap.comp_apply]; exact hA_re0 (w₁ - w₂)
    have hv0 : v = 0 := Prod.ext (Complex.ext hv1r hv1i) (Complex.ext hv2r hv2i)
    dsimp only [v] at hv0
    rw [hDz0, ContinuousLinearMap.comp_apply] at hv0
    have hgt0 : fderiv ℝ γ_tail 0 (w₁ - w₂) = 0 := A.symm.injective (hv0.trans (map_zero _).symm)
    exact sub_eq_zero.mp (hγt_inj (hgt0.trans (map_zero _).symm))
  have hDP_bij : Function.Bijective (fderiv ℝ P 0) :=
    ⟨hDP_inj, LinearMap.injective_iff_surjective.mp hDP_inj⟩
  let DP_equiv : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ) :=
    (LinearEquiv.ofBijective (fderiv ℝ P 0).toLinearMap hDP_bij).toContinuousLinearEquiv
  obtain ⟨Θ, hΘ_coe, h0_src, hsrc_sub, _, hΘ_symm_an⟩ :=
    hP_an.exists_openPartialHomeomorph (L := DP_equiv) (by ext x; rfl) (ball_mem_nhds 0 hη)
  let P_inv : (Fin 3 → ℝ) → (Fin 3 → ℝ) := Θ.symm
  have h0_tgt : (0 : Fin 3 → ℝ) ∈ Θ.target := by
    have := Θ.map_source h0_src; rwa [hΘ_coe, hP0] at this
  have hPinv_an : AnalyticAt ℝ P_inv 0 := hΘ_symm_an 0 h0_tgt
  have hPinv0 : P_inv 0 = 0 := by
    have := Θ.left_inv h0_src; rwa [hΘ_coe, hP0] at this
  -- Define `g₂` and `g₀` in the graph coordinates `p = (x₁, y₁, y₂)`.
  let g₂ : (Fin 3 → ℝ) → ℝ := fun p ↦ (z_map (P_inv p)).2.re
  let g₀ : (Fin 3 → ℝ) → ℂ := fun p ↦ (γ_M (P_inv p) - γ_M 0).ofLp 0
  have hg₂_an : AnalyticAt ℝ g₂ 0 := by
    have h1 : AnalyticAt ℝ (fun p ↦ z_map (P_inv p)) 0 :=
      (hz_an 0 (mem_ball_self hη)).comp_of_eq hPinv_an hPinv0
    exact (Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)).analyticAt _ |>.comp h1
  have hg₀_an : AnalyticAt ℝ g₀ 0 := by
    have h1 : AnalyticAt ℝ (fun p ↦ γ_M (P_inv p) - γ_M 0) 0 :=
      ((hγM_an 0 (mem_ball_self hη)).comp_of_eq hPinv_an hPinv0).sub analyticAt_const
    exact ((EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 3)).restrictScalars ℝ).analyticAt _ |>.comp h1
  have hg₂0 : g₂ 0 = 0 := by simp [g₂, hPinv0, z_map]
  have hg₀0 : g₀ 0 = 0 := by simp [g₀, hPinv0]
  have hDg₂0 : fderiv ℝ g₂ 0 = 0 := by
    have hz0 : HasFDerivAt z_map (fderiv ℝ z_map 0) (P_inv 0) := by
      rw [hPinv0]
      exact (hz_an 0 (mem_ball_self hη)).differentiableAt.hasFDerivAt
    have h1 : HasFDerivAt (fun p ↦ z_map (P_inv p))
        ((fderiv ℝ z_map 0).comp (fderiv ℝ P_inv 0)) 0 :=
      hz0.comp 0 hPinv_an.differentiableAt.hasFDerivAt
    have h2 : HasFDerivAt g₂
        ((Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)).comp
          ((fderiv ℝ z_map 0).comp (fderiv ℝ P_inv 0))) 0 :=
      (Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)).hasFDerivAt.comp 0 h1
    rw [h2.fderiv]
    ext w
    simp only [ContinuousLinearMap.comp_apply, Complex.reCLM_apply,
      ContinuousLinearMap.coe_snd', zero_apply, hDz0]
    exact hA_re0 (fderiv ℝ P_inv 0 w)
  -- Graph identity near `0`.
  let Φ : (Fin 3 → ℝ) → ℂ × ℂ := fun p ↦ ((p 0 : ℂ) + I * (p 1 : ℂ), (g₂ p : ℂ) + I * (p 2 : ℂ))
  have hgraph_ev : ∀ᶠ p in 𝓝 (0 : Fin 3 → ℝ),
      P_inv p ∈ ball 0 η ∧ z_map (P_inv p) = Φ p ∧
      γ_M (P_inv p) = γ_M 0 + g₀ p • EuclideanSpace.single (0 : Fin 3) (1 : ℂ) +
        tailEmb 1 (A (Φ p)) := by
    filter_upwards [Θ.open_target.mem_nhds h0_tgt] with p hp
    have hmem_src : P_inv p ∈ Θ.source := Θ.map_target hp
    have hmem_η : P_inv p ∈ ball 0 η := hsrc_sub hmem_src
    have hPp : P (P_inv p) = p := by
      have := Θ.right_inv hp; rwa [hΘ_coe] at this
    have hzΦ : z_map (P_inv p) = Φ p := by
      have h0 : (z_map (P_inv p)).1.re = p 0 := congrFun hPp 0
      have h1 : (z_map (P_inv p)).1.im = p 1 := congrFun hPp 1
      have h2 : (z_map (P_inv p)).2.im = p 2 := congrFun hPp 2
      apply Prod.ext
      · apply Complex.ext
        · simp [Φ, h0]
        · simp [Φ, h1]
      · apply Complex.ext
        · simp [Φ, g₂]
        · simp [Φ, h2]
    refine ⟨hmem_η, hzΦ, ?_⟩
    have hsplit := eq_single_zero_add_tailEmb (γ_M (P_inv p) - γ_M 0)
    have htail_eq : euclideanTail (γ_M (P_inv p) - γ_M 0) = A (Φ p) := by
      rw [← hzΦ, euclideanTail_sub]
      have ht_u : ∀ u, euclideanTail (γ_M u) = γ_tail u := fun u ↦ by
        have := congrArg Prod.snd (imTailCLM_graphLift φ (γ u))
        exact this
      rw [ht_u (P_inv p), ht_u 0]
      exact (A.apply_symm_apply _).symm
    rw [htail_eq] at hsplit
    change γ_M (P_inv p) = γ_M 0 + (γ_M (P_inv p) - γ_M 0).ofLp 0 •
      EuclideanSpace.single (0 : Fin 3) (1 : ℂ) + tailEmb 1 (A (Φ p))
    rw [add_assoc, ← hsplit, add_sub_cancel]
  -- Step 3: Automatic CR equation for `g₀` along `v₁(p), v₂(p)`.
  let gx : (Fin 3 → ℝ) → ℝ := fun p ↦ fderiv ℝ g₂ p ![1, 0, 0]
  let gy : (Fin 3 → ℝ) → ℝ := fun p ↦ fderiv ℝ g₂ p ![0, 1, 0]
  let gt : (Fin 3 → ℝ) → ℝ := fun p ↦ fderiv ℝ g₂ p ![0, 0, 1]
  let c₁ : (Fin 3 → ℝ) → ℝ := fun p ↦ -(gy p + gt p * gx p) / (1 + (gt p) ^ 2)
  let c₂ : (Fin 3 → ℝ) → ℝ := fun p ↦ (gx p - gt p * gy p) / (1 + (gt p) ^ 2)
  let v₁ : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun p ↦ ![1, 0, c₁ p]
  let v₂ : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun p ↦ ![0, 1, c₂ p]
  have hCR : ∀ᶠ p in 𝓝 (0 : Fin 3 → ℝ),
      fderiv ℝ g₀ p (v₂ p) = I * fderiv ℝ g₀ p (v₁ p) ∧
      fderiv ℝ Φ p (v₂ p) = I • fderiv ℝ Φ p (v₁ p) := by
    have hopen := (hgraph_ev.eventually_nhds.and (hg₂_an.eventually_analyticAt.and
      (hg₀_an.eventually_analyticAt.and hPinv_an.eventually_analyticAt)))
    filter_upwards [hopen] with p ⟨hgr_nhds, hg₂p, hg₀p, hPinvp⟩
    have hgr := hgr_nhds.self_of_nhds
    have hdenom : 1 + (gt p) ^ 2 ≠ 0 := by positivity
    have hΦ_d : ∀ w : Fin 3 → ℝ, fderiv ℝ Φ p w =
        ((w 0 : ℂ) + I * (w 1 : ℂ), (fderiv ℝ g₂ p w : ℂ) + I * (w 2 : ℂ)) :=
      fderiv_graphPhi_apply hg₂p.differentiableAt
    have hDg₂_v1 : fderiv ℝ g₂ p (v₁ p) = gx p + c₁ p * gt p := by
      have hv : v₁ p = ![1, 0, 0] + c₁ p • ![0, 0, 1] := by ext i; fin_cases i <;> simp [v₁]
      rw [hv, map_add, map_smul, smul_eq_mul]
    have hDg₂_v2 : fderiv ℝ g₂ p (v₂ p) = gy p + c₂ p * gt p := by
      have hv : v₂ p = ![0, 1, 0] + c₂ p • ![0, 0, 1] := by ext i; fin_cases i <;> simp [v₂]
      rw [hv, map_add, map_smul, smul_eq_mul]
    have hΦ_J : fderiv ℝ Φ p (v₂ p) = I • fderiv ℝ Φ p (v₁ p) := by
      rw [hΦ_d (v₂ p), hΦ_d (v₁ p), hDg₂_v1, hDg₂_v2]
      apply Prod.ext
      · simp [v₁, v₂]
      · apply Complex.ext
        · simp only [Prod.smul_snd, smul_eq_mul, v₁, v₂, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val, Complex.add_re, Complex.ofReal_re,
            Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im, zero_mul, sub_zero,
            add_zero, Complex.add_im, Complex.mul_im, one_mul, zero_add]
          dsimp only [c₁, c₂]; field_simp [hdenom]; ring
        · simp only [Prod.smul_snd, smul_eq_mul, v₁, v₂, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val, Complex.add_im, Complex.ofReal_im,
            Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, zero_mul, one_mul,
            zero_add, Complex.add_re, Complex.mul_re, sub_zero, add_zero]
          dsimp only [c₁, c₂]; field_simp [hdenom]; ring
    refine ⟨?_, hΦ_J⟩
    -- Compare `D(γ_M ∘ P_inv)(p)(v₂ p)` and `I • D(γ_M ∘ P_inv)(p)(v₁ p)` via `tangLift`.
    have hcomp_d : ∀ w : Fin 3 → ℝ,
        fderiv ℝ (fun x ↦ γ_M (P_inv x)) p w =
          fderiv ℝ g₀ p w • EuclideanSpace.single (0 : Fin 3) (1 : ℂ) +
          tailEmb 1 (A (fderiv ℝ Φ p w)) := fun w ↦ by
      have hev : (fun x ↦ γ_M (P_inv x)) =ᶠ[𝓝 p]
          fun x ↦ γ_M 0 + g₀ x • EuclideanSpace.single (0 : Fin 3) (1 : ℂ) +
            tailEmb 1 (A (Φ x)) := hgr_nhds.mono fun _ hx ↦ hx.2.2
      rw [hev.fderiv_eq]
      have hd1 : HasFDerivAt (fun x ↦ g₀ x • EuclideanSpace.single (0 : Fin 3) (1 : ℂ))
          (((ContinuousLinearMap.id ℂ ℂ).smulRight
            (EuclideanSpace.single (0 : Fin 3) (1 : ℂ))).restrictScalars ℝ |>.comp
              (fderiv ℝ g₀ p)) p :=
        (((ContinuousLinearMap.id ℂ ℂ).smulRight
          (EuclideanSpace.single (0 : Fin 3) (1 : ℂ))).restrictScalars ℝ).hasFDerivAt.comp p
            hg₀p.differentiableAt.hasFDerivAt
      have hΦ_diff : DifferentiableAt ℝ Φ p := by
        have h1 : DifferentiableAt ℝ (fun x : Fin 3 → ℝ ↦ (x 0 : ℂ) + I * (x 1 : ℂ)) p := by
          fun_prop
        have h2 : DifferentiableAt ℝ (fun x : Fin 3 → ℝ ↦ (g₂ x : ℂ) + I * (x 2 : ℂ)) p :=
          (Complex.ofRealCLM.differentiableAt.comp p hg₂p.differentiableAt).add (by fun_prop)
        exact h1.prodMk h2
      have hd2 : HasFDerivAt (fun x ↦ tailEmb 1 (A (Φ x)))
          (((tailEmb 1).comp A.toContinuousLinearMap).restrictScalars ℝ |>.comp
            (fderiv ℝ Φ p)) p :=
        (((tailEmb 1).comp A.toContinuousLinearMap).restrictScalars ℝ).hasFDerivAt.comp p
          hΦ_diff.hasFDerivAt
      have hd : HasFDerivAt
          (fun x ↦ γ_M 0 + g₀ x • EuclideanSpace.single (0 : Fin 3) (1 : ℂ) +
            tailEmb 1 (A (Φ x)))
          (((0 : (Fin 3 → ℝ) →L[ℝ] EuclideanSpace ℂ (Fin 3)) +
            (((ContinuousLinearMap.id ℂ ℂ).smulRight
              (EuclideanSpace.single (0 : Fin 3) (1 : ℂ))).restrictScalars ℝ |>.comp
                (fderiv ℝ g₀ p))) +
            (((tailEmb 1).comp A.toContinuousLinearMap).restrictScalars ℝ |>.comp
              (fderiv ℝ Φ p))) p :=
        ((hasFDerivAt_const (γ_M 0) p).add hd1).add hd2
      rw [hd.fderiv]
      simp [add_apply, ContinuousLinearMap.comp_apply]
    have hcd_p : ∀ w : Fin 3 → ℝ,
        cdiff (graphDefFn φ) (γ_M (P_inv p)) (fderiv ℝ (fun x ↦ γ_M (P_inv x)) p w) = 0 :=
      fun w ↦ by
        have hcd := ((hγM_an (P_inv p) hgr.1).differentiableAt.hasFDerivAt.comp p
          hPinvp.differentiableAt.hasFDerivAt).fderiv
        change cdiff (graphDefFn φ) (γ_M (P_inv p))
          (fderiv ℝ (γ_M ∘ P_inv) p w) = 0
        rw [hcd, ContinuousLinearMap.comp_apply]
        exact hT (P_inv p) hgr.1 (fderiv ℝ P_inv p w)
    have hqp : imTailCLM 1 (γ_M (P_inv p)) ∈ ball 0 (ρ / 2) := by
      rw [imTailCLM_graphLift]; exact hγ_ball (P_inv p) hgr.1
    have ht1 := eq_tangLift_of_cdiff_eq_zero hφ hqp (hcd_p (v₁ p))
    have ht2 := eq_tangLift_of_cdiff_eq_zero hφ hqp (hcd_p (v₂ p))
    have het : ∀ w : Fin 3 → ℝ,
        euclideanTail (fderiv ℝ (fun x ↦ γ_M (P_inv x)) p w) = A (fderiv ℝ Φ p w) := fun w ↦ by
      rw [hcomp_d w, euclideanTail_add, euclideanTail_smul, euclideanTail_single_zero, smul_zero,
        zero_add, euclideanTail_tailEmb]
    rw [het (v₁ p)] at ht1
    rw [het (v₂ p), hΦ_J, map_smul, map_smul, ← ht1] at ht2
    have h0_eq := congrArg (fun x : EuclideanSpace ℂ (Fin 3) ↦ x.ofLp 0) ht2
    rw [hcomp_d (v₂ p), hcomp_d (v₁ p)] at h0_eq
    simpa [tailEmb_apply_zero] using h0_eq
  -- Step 4: Complexify `g₂`, `g₀.re`, `g₀.im` and solve `h₂ + I * W₂ = Z₂` via holomorphic IFT.
  obtain ⟨r₂, hr₂, G₂_c, hG₂_an, hG₂_real, _⟩ := hg₂_an.exists_complexification
  obtain ⟨r₀r, hr₀r, G₀r_c, hG₀r_an, hG₀r_real, _⟩ :=
    (Complex.reCLM.analyticAt _ |>.comp hg₀_an).exists_complexification
  obtain ⟨r₀i, hr₀i, G₀i_c, hG₀i_an, hG₀i_real, _⟩ :=
    (Complex.imCLM.analyticAt _ |>.comp hg₀_an).exists_complexification
  let g₀_c : (Fin 3 → ℂ) → ℂ := fun z ↦ G₀r_c z + I * G₀i_c z
  have hg₀c_an : AnalyticAt ℂ g₀_c 0 :=
    (hG₀r_an 0 (by simpa using hr₀r)).add
      (analyticAt_const.mul (hG₀i_an 0 (by simpa using hr₀i)))
  have hG₂c_an : AnalyticAt ℂ G₂_c 0 := hG₂_an 0 (by simpa using hr₂)
  have hg₀c_real : ∀ᶠ p in 𝓝 (0 : Fin 3 → ℝ), g₀_c (fun i ↦ (p i : ℂ)) = g₀ p := by
    filter_upwards [ball_mem_nhds (0 : Fin 3 → ℝ) (lt_min hr₀r hr₀i)] with p hp
    dsimp only [g₀_c]
    rw [hG₀r_real p (ball_subset_ball (min_le_left _ _) hp),
      hG₀i_real p (ball_subset_ball (min_le_right _ _) hp)]
    rw [Function.comp_apply, Function.comp_apply, Complex.reCLM_apply, Complex.imCLM_apply,
      mul_comm I]
    exact Complex.re_add_im (g₀ p)
  have hG₂c_real : ∀ᶠ p in 𝓝 (0 : Fin 3 → ℝ), G₂_c (fun i ↦ (p i : ℂ)) = (g₂ p : ℂ) := by
    filter_upwards [ball_mem_nhds (0 : Fin 3 → ℝ) hr₂] with p hp
    exact hG₂_real p hp
  have hG₂c0 : G₂_c 0 = 0 := by
    have h0 := hG₂_real 0 (mem_ball_self hr₂)
    have harg : (fun i : Fin 3 ↦ ((0 : Fin 3 → ℝ) i : ℂ)) = (0 : Fin 3 → ℂ) := by
      ext i; simp
    rw [harg, hg₂0, Complex.ofReal_zero] at h0
    exact h0
  -- Complex coordinate change `C_coord (Z₁, W₁, W₂) = ![(Z₁ + W₁)/2, (Z₁ - W₁)/(2*I), W₂]`.
  let C_coord : (ℂ × ℂ × ℂ) × ℂ →L[ℂ] (Fin 3 → ℂ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun q ↦ ![(q.1.1 + q.1.2.1) / 2, (q.1.1 - q.1.2.1) / (2 * I), q.2]
        map_add' := fun a b ↦ by ext i; fin_cases i <;> simp <;> ring
        map_smul' := fun c a ↦ by ext i; fin_cases i <;> simp <;> ring }
  let E_fn : (ℂ × ℂ × ℂ) × ℂ → ℂ := fun q ↦ G₂_c (C_coord q) + I * q.2 - q.1.2.2
  have hE_an : AnalyticAt ℂ E_fn ((0, 0, 0), 0) :=
    ((hG₂c_an.comp_of_eq (C_coord.analyticAt _) (map_zero C_coord)).add
      (analyticAt_const.mul analyticAt_snd)).sub
      (analyticAt_snd.comp (analyticAt_snd.comp analyticAt_fst))
  have hE0 : E_fn ((0, 0, 0), 0) = 0 := by
    have hC0 : C_coord ((0, 0, 0), 0) = 0 := map_zero C_coord
    change G₂_c (C_coord ((0, 0, 0), 0)) + I * 0 - 0 = 0
    rw [hC0, hG₂c0]; simp
  have hE_der : deriv (fun w : ℂ ↦ E_fn ((0, 0, 0), w)) 0 = I := by
    let l : ℂ →L[ℂ] (Fin 3 → ℂ) :=
      (ContinuousLinearMap.id ℂ ℂ).smulRight (![0, 0, 1] : Fin 3 → ℂ)
    have hl_eq : (fun w : ℂ ↦ G₂_c ![0, 0, w]) = fun w ↦ G₂_c (l w) := by
      funext w; congr 1; ext i; fin_cases i <;> simp [l]
    have hd_l : HasDerivAt (fun w : ℂ ↦ G₂_c (l w)) (fderiv ℂ G₂_c 0 ![0, 0, 1]) 0 := by
      have hG0 : HasFDerivAt G₂_c (fderiv ℂ G₂_c 0) (l 0) := by
        rw [map_zero]; exact hG₂c_an.differentiableAt.hasFDerivAt
      have hcomp := hG0.comp (0 : ℂ) l.hasFDerivAt
      have hval : ((fderiv ℂ G₂_c 0).comp l) 1 = fderiv ℂ G₂_c 0 ![0, 0, 1] := by
        simp [l]
      rw [← hval]
      exact hcomp.hasDerivAt
    have hG₂_d0 : deriv (fun w : ℂ ↦ G₂_c ![0, 0, w]) 0 = 0 := by
      rw [hl_eq, hd_l.deriv]
      -- Match complex partial derivative with real derivative `fderiv ℝ g₂ 0 ![0, 0, 1] = 0`.
      have hreal_d : HasDerivAt (fun t : ℝ ↦ G₂_c (l (t : ℂ)))
          (fderiv ℂ G₂_c 0 ![0, 0, 1]) 0 := hd_l.comp_ofReal
      have hreal_eq : (fun t : ℝ ↦ G₂_c (l (t : ℂ))) =ᶠ[𝓝 (0 : ℝ)]
          fun t ↦ (g₂ ![0, 0, t] : ℂ) := by
        filter_upwards [ball_mem_nhds (0 : ℝ) hr₂] with t ht
        have hmem : (![0, 0, t] : Fin 3 → ℝ) ∈ ball (0 : Fin 3 → ℝ) r₂ := by
          rw [mem_ball_zero_iff, pi_norm_lt_iff hr₂]
          intro i; fin_cases i
          · simpa using hr₂
          · simpa using hr₂
          · simpa using mem_ball_zero_iff.mp ht
        have hr := hG₂_real ![0, 0, t] hmem
        convert hr using 2; ext i; fin_cases i <;> simp [l]
      have hreal_d0 : HasDerivAt (fun t : ℝ ↦ (g₂ ![0, 0, t] : ℂ)) 0 0 := by
        let lR : ℝ →L[ℝ] (Fin 3 → ℝ) :=
          (ContinuousLinearMap.id ℝ ℝ).smulRight (![0, 0, 1] : Fin 3 → ℝ)
        have hlR : (fun t : ℝ ↦ (g₂ ![0, 0, t] : ℂ)) = fun t ↦ (g₂ (lR t) : ℂ) := by
          funext t; congr 2; ext i; fin_cases i <;> simp [lR]
        rw [hlR]
        have hg0 : HasFDerivAt g₂ (fderiv ℝ g₂ 0) (lR 0) := by
          rw [map_zero]; exact hg₂_an.differentiableAt.hasFDerivAt
        have hcomp : HasDerivAt (fun t : ℝ ↦ g₂ (lR t)) 0 0 := by
          have hval : ((fderiv ℝ g₂ 0).comp lR) 1 = 0 := by simp [hDg₂0]
          have hd : HasDerivAt (fun t : ℝ ↦ g₂ (lR t)) (((fderiv ℝ g₂ 0).comp lR) 1) 0 :=
            (hg0.comp (0 : ℝ) lR.hasFDerivAt).hasDerivAt
          rwa [hval] at hd
        simpa using hcomp.ofReal_comp
      exact hreal_d.unique (hreal_d0.congr_of_eventuallyEq hreal_eq)
    have hfun : (fun w : ℂ ↦ E_fn ((0, 0, 0), w)) = fun w ↦ G₂_c ![0, 0, w] + I * w := by
      funext w
      change G₂_c ![(0 + 0) / 2, (0 - 0) / (2 * I), w] + I * w - 0 = _
      simp
    rw [hfun]
    have h1 : HasDerivAt (fun w : ℂ ↦ G₂_c ![0, 0, w]) 0 0 := by
      rw [hl_eq] at hG₂_d0 ⊢
      rwa [← hd_l.deriv, hG₂_d0] at hd_l
    have h2 : HasDerivAt (fun w : ℂ ↦ I * w) I 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).const_mul I
    have hadd : HasDerivAt (fun w : ℂ ↦ G₂_c ![0, 0, w] + I * w) (0 + I) 0 := h1.add h2
    simpa using hadd.deriv
  obtain ⟨ψ, hψ_an, hψ0, hψ_sol, hψ_iff⟩ :=
    hE_an.exists_analyticAt_eventually_eq_zero_iff hE0 (by rw [hE_der]; exact Complex.I_ne_zero)
  let G : (ℂ × ℂ × ℂ) → ℂ := fun w ↦ g₀_c (C_coord (w, ψ w))
  have hG_an : AnalyticAt ℂ G (0, 0, 0) :=
    hg₀c_an.comp_of_eq ((C_coord.analyticAt _).comp (analyticAt_id.prod hψ_an))
      (by rw [hψ0]; exact map_zero C_coord)
  -- Check `G(x₁ + i y₁, x₁ - i y₁, g₂(p) + i y₂) = g₀(p)` for real `p` near `0`.
  let μ : (Fin 3 → ℝ) → ℂ × ℂ × ℂ :=
    fun p ↦ ((p 0 : ℂ) + I * (p 1 : ℂ), (p 0 : ℂ) - I * (p 1 : ℂ), (g₂ p : ℂ) + I * (p 2 : ℂ))
  have hμ0 : μ 0 = (0, 0, 0) := by simp [μ, hg₂0]
  have hμ_cont : ContinuousAt μ 0 := by
    have h1 : ContinuousAt (fun p : Fin 3 → ℝ ↦ (p 0 : ℂ) + I * (p 1 : ℂ)) 0 :=
      (Complex.continuous_ofReal.continuousAt.comp (continuous_apply 0).continuousAt).add
        (continuousAt_const.mul
          (Complex.continuous_ofReal.continuousAt.comp (continuous_apply 1).continuousAt))
    have h2 : ContinuousAt (fun p : Fin 3 → ℝ ↦ (p 0 : ℂ) - I * (p 1 : ℂ)) 0 :=
      (Complex.continuous_ofReal.continuousAt.comp (continuous_apply 0).continuousAt).sub
        (continuousAt_const.mul
          (Complex.continuous_ofReal.continuousAt.comp (continuous_apply 1).continuousAt))
    have h3 : ContinuousAt (fun p : Fin 3 → ℝ ↦ (g₂ p : ℂ) + I * (p 2 : ℂ)) 0 :=
      (Complex.continuous_ofReal.continuousAt.comp hg₂_an.continuousAt).add
        (continuousAt_const.mul
          (Complex.continuous_ofReal.continuousAt.comp (continuous_apply 2).continuousAt))
    exact h1.prodMk (h2.prodMk h3)
  have hC_μ : ∀ p : Fin 3 → ℝ, C_coord (μ p, (p 2 : ℂ)) = fun i ↦ (p i : ℂ) := fun p ↦ by
    ext i; fin_cases i
    · change ((p 0 : ℂ) + I * (p 1 : ℂ) + ((p 0 : ℂ) - I * (p 1 : ℂ))) / 2 = (p 0 : ℂ); ring
    · change ((p 0 : ℂ) + I * (p 1 : ℂ) - ((p 0 : ℂ) - I * (p 1 : ℂ))) / (2 * I) = (p 1 : ℂ)
      field_simp [Complex.I_ne_zero]; ring
    · rfl
  have hψ_μ : ∀ᶠ p in 𝓝 (0 : Fin 3 → ℝ), ψ (μ p) = (p 2 : ℂ) := by
    have hpair : ContinuousAt (fun p : Fin 3 → ℝ ↦ (μ p, (p 2 : ℂ))) 0 :=
      hμ_cont.prodMk (Complex.continuous_ofReal.continuousAt.comp
        (continuous_apply (2 : Fin 3)).continuousAt)
    have hpre : ∀ᶠ p in 𝓝 (0 : Fin 3 → ℝ),
        E_fn (μ p, (p 2 : ℂ)) = 0 ↔ ψ (μ p) = (p 2 : ℂ) :=
      hpair.eventually (p := fun v ↦ E_fn v = 0 ↔ ψ v.1 = v.2) (by
        dsimp only
        have hval : (μ 0, ((0 : Fin 3 → ℝ) 2 : ℂ)) = ((0, 0, 0), 0) := by
          rw [hμ0]; simp
        rw [hval]
        exact hψ_iff)
    filter_upwards [hpre, hG₂c_real] with p hp hG2p
    refine hp.mp ?_
    change G₂_c (C_coord (μ p, (p 2 : ℂ))) + I * (p 2 : ℂ) - ((g₂ p : ℂ) + I * (p 2 : ℂ)) = 0
    rw [hC_μ p, hG2p]; ring
  have hG_μ : ∀ᶠ p in 𝓝 (0 : Fin 3 → ℝ), G (μ p) = g₀ p := by
    filter_upwards [hψ_μ, hg₀c_real] with p hψp hg0p
    dsimp only [G]
    rw [hψp, hC_μ p, hg0p]
  -- Differentiate `G ∘ μ = g₀` along `v₂ - I • v₁` to show `∂G/∂W₁ = 0` on `μ(ball)`.
  have hdG_W1_real : ∀ᶠ p in 𝓝 (0 : Fin 3 → ℝ),
      fderiv ℂ G (μ p) (0, 1, 0) = 0 := by
    have hG_nhds := hμ_cont.eventually (by rw [hμ0]; exact hG_an.eventually_analyticAt)
    filter_upwards [hG_μ.eventually_nhds, hCR, hg₂_an.eventually_analyticAt, hG_nhds]
      with p hGμ_p ⟨hCR_g0, hCR_Φ⟩ hg₂p hGp
    have hμ_d : ∀ w : Fin 3 → ℝ, fderiv ℝ μ p w =
        ((w 0 : ℂ) + I * (w 1 : ℂ), (w 0 : ℂ) - I * (w 1 : ℂ),
          (fderiv ℝ g₂ p w : ℂ) + I * (w 2 : ℂ)) := fun w ↦ by
      let mulI : ℂ →L[ℝ] ℂ := (ContinuousLinearMap.mul ℂ ℂ I).restrictScalars ℝ
      let e0 : (Fin 3 → ℝ) →L[ℝ] ℂ := Complex.ofRealCLM.comp (ContinuousLinearMap.proj 0)
      let e1 : (Fin 3 → ℝ) →L[ℝ] ℂ :=
        mulI.comp (Complex.ofRealCLM.comp (ContinuousLinearMap.proj 1))
      let e2 : (Fin 3 → ℝ) →L[ℝ] ℂ :=
        mulI.comp (Complex.ofRealCLM.comp (ContinuousLinearMap.proj 2))
      have h1 : HasFDerivAt (fun x : Fin 3 → ℝ ↦ (x 0 : ℂ) + I * (x 1 : ℂ)) (e0 + e1) p :=
        e0.hasFDerivAt.add e1.hasFDerivAt
      have h2 : HasFDerivAt (fun x : Fin 3 → ℝ ↦ (x 0 : ℂ) - I * (x 1 : ℂ)) (e0 - e1) p :=
        e0.hasFDerivAt.sub e1.hasFDerivAt
      have h3 : HasFDerivAt (fun x : Fin 3 → ℝ ↦ (g₂ x : ℂ) + I * (x 2 : ℂ))
          (Complex.ofRealCLM.comp (fderiv ℝ g₂ p) + e2) p :=
        (Complex.ofRealCLM.hasFDerivAt.comp p hg₂p.differentiableAt.hasFDerivAt).add e2.hasFDerivAt
      rw [(h1.prodMk (h2.prodMk h3)).fderiv]
      apply Prod.ext
      · simp [mulI, e0, e1]
      · apply Prod.ext <;> simp [mulI, e0, e1, e2]
    have hμ_diff : DifferentiableAt ℝ μ p := by
      have h1 : DifferentiableAt ℝ (fun x : Fin 3 → ℝ ↦ (x 0 : ℂ) + I * (x 1 : ℂ)) p := by fun_prop
      have h2 : DifferentiableAt ℝ (fun x : Fin 3 → ℝ ↦ (x 0 : ℂ) - I * (x 1 : ℂ)) p := by fun_prop
      have h3 : DifferentiableAt ℝ (fun x : Fin 3 → ℝ ↦ (g₂ x : ℂ) + I * (x 2 : ℂ)) p :=
        (Complex.ofRealCLM.differentiableAt.comp p hg₂p.differentiableAt).add (by fun_prop)
      exact h1.prodMk (h2.prodMk h3)
    have hchain : ∀ w : Fin 3 → ℝ, fderiv ℝ g₀ p w = fderiv ℂ G (μ p) (fderiv ℝ μ p w) := fun w ↦ by
      rw [← Filter.EventuallyEq.fderiv_eq hGμ_p]
      have hd : HasFDerivAt (fun x ↦ G (μ x))
          (((fderiv ℂ G (μ p)).restrictScalars ℝ).comp (fderiv ℝ μ p)) p :=
        (hGp.differentiableAt.hasFDerivAt.restrictScalars ℝ).comp p hμ_diff.hasFDerivAt
      rw [hd.fderiv]; rfl
    have hμ_2_eq : (fderiv ℝ μ p (v₂ p)).2.2 = I * (fderiv ℝ μ p (v₁ p)).2.2 := by
      have hΦ_d := fderiv_graphPhi_apply hg₂p.differentiableAt
      have hΦ_2 : ∀ w : Fin 3 → ℝ, (fderiv ℝ Φ p w).2 = (fderiv ℝ g₂ p w : ℂ) + I * (w 2 : ℂ) :=
        fun w ↦ by rw [hΦ_d w]
      rw [hμ_d (v₂ p), hμ_d (v₁ p), ← hΦ_2 (v₂ p), ← hΦ_2 (v₁ p), hCR_Φ]; rfl
    have hdiff_vec : fderiv ℝ μ p (v₂ p) - I • fderiv ℝ μ p (v₁ p) =
        (-2 * I : ℂ) • ((0, 1, 0) : ℂ × ℂ × ℂ) := by
      apply Prod.ext
      · rw [Prod.fst_sub, Prod.smul_fst, hμ_d (v₂ p), hμ_d (v₁ p)]
        simp [v₁, v₂]
      · apply Prod.ext
        · rw [Prod.snd_sub, Prod.fst_sub, Prod.smul_snd, Prod.smul_fst, hμ_d (v₂ p), hμ_d (v₁ p)]
          simp [v₁, v₂]; ring
        · rw [Prod.snd_sub, Prod.snd_sub, Prod.smul_snd, Prod.smul_snd, hμ_2_eq]
          simp [smul_eq_mul]
    have h0 : (-2 * I : ℂ) * fderiv ℂ G (μ p) (0, 1, 0) = 0 := by
      calc (-2 * I : ℂ) * fderiv ℂ G (μ p) (0, 1, 0)
          = fderiv ℂ G (μ p) ((-2 * I : ℂ) • ((0, 1, 0) : ℂ × ℂ × ℂ)) := by
            rw [map_smul, smul_eq_mul]
        _ = fderiv ℂ G (μ p) (fderiv ℝ μ p (v₂ p) - I • fderiv ℝ μ p (v₁ p)) := by rw [hdiff_vec]
        _ = fderiv ℂ G (μ p) (fderiv ℝ μ p (v₂ p)) -
              I * fderiv ℂ G (μ p) (fderiv ℝ μ p (v₁ p)) := by rw [map_sub, map_smul, smul_eq_mul]
        _ = fderiv ℝ g₀ p (v₂ p) - I * fderiv ℝ g₀ p (v₁ p) := by
            rw [← hchain (v₂ p), ← hchain (v₁ p)]
        _ = 0 := sub_eq_zero.mpr hCR_g0
    exact (mul_eq_zero.mp h0).resolve_left (mul_ne_zero (by norm_num) Complex.I_ne_zero)
  -- Pull back `∂G/∂W₁` by `Θ_c(X₁, Y₁, W₂) = (X₁ + I Y₁, X₁ - I Y₁, G₂_c(X₁, Y₁, W₂) + I W₂)`.
  let Θ_c : (Fin 3 → ℂ) → ℂ × ℂ × ℂ :=
    fun z ↦ (z 0 + I * z 1, z 0 - I * z 1, G₂_c z + I * z 2)
  have hΘc_an : AnalyticAt ℂ Θ_c 0 := by
    have h0 : AnalyticAt ℂ (fun z : Fin 3 → ℂ ↦ z 0) 0 :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 ↦ ℂ) (0 : Fin 3)).analyticAt 0
    have h1 : AnalyticAt ℂ (fun z : Fin 3 → ℂ ↦ z 1) 0 :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 ↦ ℂ) (1 : Fin 3)).analyticAt 0
    have h2 : AnalyticAt ℂ (fun z : Fin 3 → ℂ ↦ z 2) 0 :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 ↦ ℂ) (2 : Fin 3)).analyticAt 0
    exact (h0.add (analyticAt_const.mul h1)).prod
      ((h0.sub (analyticAt_const.mul h1)).prod (hG₂c_an.add (analyticAt_const.mul h2)))
  have hΘc0 : Θ_c 0 = (0, 0, 0) := by
    simp [Θ_c, hG₂c0]
  have hdG_W1_an : AnalyticAt ℂ (fun w ↦ fderiv ℂ G w (0, 1, 0)) (0, 0, 0) :=
    ((ContinuousLinearMap.apply ℂ ℂ ((0, 1, 0) : ℂ × ℂ × ℂ)).analyticAt _).comp hG_an.fderiv
  have hdG_Θc_zero : ∀ᶠ z in 𝓝 (0 : Fin 3 → ℂ), fderiv ℂ G (Θ_c z) (0, 1, 0) = 0 := by
    have hcomp : AnalyticAt ℂ (fun z ↦ fderiv ℂ G (Θ_c z) (0, 1, 0)) 0 :=
      hdG_W1_an.comp_of_eq hΘc_an hΘc0
    have hreal : ∀ᶠ p in 𝓝 (0 : Fin 3 → ℝ),
        fderiv ℂ G (Θ_c (fun i ↦ (p i : ℂ))) (0, 1, 0) = 0 := by
      filter_upwards [hdG_W1_real, hG₂c_real] with p hp hG2p
      have heq : Θ_c (fun i ↦ (p i : ℂ)) = μ p := by
        dsimp only [Θ_c, μ]; rw [hG2p]
      rwa [heq]
    have hres := hcomp.eventually_eq_zero_of_eventually_real hreal
    have h0eq : (fun _ : Fin 3 ↦ ((0 : ℝ) : ℂ)) = (0 : Fin 3 → ℂ) := by
      ext i; simp
    rwa [h0eq] at hres
  -- Substitute `z = C_coord (w, ψ w)` where `Θ_c (C_coord (w, ψ w)) = w` near `0`!
  have hdG_W1_zero : ∀ᶠ w in 𝓝 ((0, 0, 0) : ℂ × ℂ × ℂ), fderiv ℂ G w (0, 1, 0) = 0 := by
    have hmap : ContinuousAt (fun w : ℂ × ℂ × ℂ ↦ C_coord (w, ψ w)) (0, 0, 0) :=
      C_coord.continuous.continuousAt.comp (continuousAt_id.prodMk hψ_an.continuousAt)
    have hpre : ∀ᶠ w in 𝓝 ((0, 0, 0) : ℂ × ℂ × ℂ),
        fderiv ℂ G (Θ_c (C_coord (w, ψ w))) (0, 1, 0) = 0 :=
      hmap.eventually (p := fun z ↦ fderiv ℂ G (Θ_c z) (0, 1, 0) = 0) (by
        dsimp only
        have hval : C_coord ((0, 0, 0), ψ (0, 0, 0)) = 0 := by
          have hψ0' : ψ (0, 0, 0) = 0 := hψ0
          rw [hψ0']
          exact map_zero C_coord
        rw [hval]
        exact hdG_Θc_zero)
    filter_upwards [hpre, hψ_sol] with w hw hsol
    have hinv : Θ_c (C_coord (w, ψ w)) = w := by
      have hsol' : G₂_c (C_coord (w, ψ w)) + I * ψ w = w.2.2 := sub_eq_zero.mp hsol
      apply Prod.ext
      · change (w.1 + w.2.1) / 2 + I * ((w.1 - w.2.1) / (2 * I)) = w.1
        field_simp [Complex.I_ne_zero]; ring
      · apply Prod.ext
        · change (w.1 + w.2.1) / 2 - I * ((w.1 - w.2.1) / (2 * I)) = w.2.1
          field_simp [Complex.I_ne_zero]; ring
        · exact hsol'
    rwa [hinv] at hw
  -- Integrate in `W₁` to get `G (Z₁, W₁, Z₂) = G (Z₁, 0, Z₂)` near `(0, 0, 0)`.
  let G₀ : ℂ × ℂ → ℂ := fun z ↦ G (z.1, 0, z.2)
  have hG₀_an : AnalyticAt ℂ G₀ (0, 0) :=
    hG_an.comp_of_eq (analyticAt_fst.prod (analyticAt_const.prod analyticAt_snd)) rfl
  have hG₀0 : G₀ (0, 0) = 0 := by
    have := hG_μ.self_of_nhds
    rw [hμ0, hg₀0] at this
    exact this
  have hG_indep : ∀ᶠ w in 𝓝 ((0, 0, 0) : ℂ × ℂ × ℂ), G w = G₀ (w.1, w.2.2) := by
    obtain ⟨ε, hε, hε_prop⟩ := Metric.eventually_nhds_iff_ball.mp
      (hdG_W1_zero.and hG_an.eventually_analyticAt)
    filter_upwards [ball_mem_nhds ((0, 0, 0) : ℂ × ℂ × ℂ) hε] with w hw
    have hw_n : ‖w‖ < ε := by
      rw [Metric.mem_ball, dist_eq_norm, show ((0, 0, 0) : ℂ × ℂ × ℂ) = 0 from rfl, sub_zero] at hw
      exact hw
    rw [Prod.norm_def, Prod.norm_def, max_lt_iff, max_lt_iff] at hw_n
    let slice : ℂ → ℂ := fun s ↦ G (w.1, s, w.2.2)
    have hmem : ∀ s ∈ ball (0 : ℂ) ε, (w.1, s, w.2.2) ∈ ball ((0, 0, 0) : ℂ × ℂ × ℂ) ε :=
      fun s hs ↦ by
        rw [Metric.mem_ball, dist_eq_norm, Prod.mk_sub_mk, Prod.mk_sub_mk, sub_zero, sub_zero,
          sub_zero, Prod.norm_def, Prod.norm_def, max_lt_iff, max_lt_iff]
        exact ⟨hw_n.1, mem_ball_zero_iff.mp hs, hw_n.2.2⟩
    have hdiff : DifferentiableOn ℂ slice (ball 0 ε) := fun s hs ↦ by
      have hGs := (hε_prop _ (hmem s hs)).2.differentiableAt
      have h1 : DifferentiableAt ℂ (fun r : ℂ ↦ (w.1, r, w.2.2)) s := by fun_prop
      exact (hGs.comp s h1).differentiableWithinAt
    have hfd0 : ∀ s ∈ ball (0 : ℂ) ε, fderivWithin ℂ slice (ball 0 ε) s = 0 := fun s hs ↦ by
      rw [fderivWithin_of_isOpen isOpen_ball hs]
      have hGs := (hε_prop _ (hmem s hs)).2.differentiableAt.hasFDerivAt
      let l : ℂ →L[ℂ] (ℂ × ℂ × ℂ) :=
        (ContinuousLinearMap.id ℂ ℂ).smulRight ((0, 1, 0) : ℂ × ℂ × ℂ)
      have hl : HasFDerivAt (fun r : ℂ ↦ (w.1, r, w.2.2)) l s := by
        have h_eq : (fun r : ℂ ↦ (w.1, r, w.2.2)) = fun r ↦ (w.1, 0, w.2.2) + l r := by
          funext r; apply Prod.ext <;> simp [l]
        rw [h_eq]
        have hadd := (hasFDerivAt_const ((w.1, 0, w.2.2) : ℂ × ℂ × ℂ) s).add l.hasFDerivAt
        rw [zero_add] at hadd
        exact hadd
      have hcomp : HasFDerivAt slice ((fderiv ℂ G (w.1, s, w.2.2)).comp l) s := hGs.comp s hl
      rw [hcomp.fderiv]
      ext
      simp only [ContinuousLinearMap.comp_apply, l, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.id_apply, map_smul, (hε_prop _ (hmem s hs)).1, smul_zero, zero_apply]
    have hconst := (convex_ball (0 : ℂ) ε).is_const_of_fderivWithin_eq_zero hdiff hfd0
      (mem_ball_zero_iff.mpr hw_n.2.1) (mem_ball_self hε)
    exact hconst
  refine ⟨A, P_inv, g₂, G₀, hPinv_an, hPinv0, hg₂_an, hg₂0, hDg₂0, hG₀_an, hG₀0, ?_⟩
  have hG_indep_p := hμ_cont.eventually (by rw [hμ0]; exact hG_indep)
  filter_upwards [hgraph_ev, hG_μ, hG_indep_p] with p hgr hGμ hGind
  refine ⟨hgr.1, ?_⟩
  have hg0_eq : g₀ p = G₀ ((p 0 : ℂ) + I * (p 1 : ℂ), (g₂ p : ℂ) + I * (p 2 : ℂ)) :=
    hGμ.symm.trans hGind
  rw [← hg0_eq]
  exact hgr.2.2

end TomassiniExtension

end Complex
