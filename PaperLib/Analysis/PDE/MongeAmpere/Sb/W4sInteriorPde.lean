/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.PDE.MongeAmpere.Sb.FlattenedChart
public import PaperLib.Analysis.PDE.MongeAmpere.Sb.SobolevGlobal
public import TauCeti.Analysis.PDE.Regularity.Hessian.Interior
public import TauCeti.Analysis.Sobolev.Wkp.Classical

import PaperLib.Analysis.PDE.MongeAmpere.Sb.MongeAmpereC1
import TauCeti.Analysis.Calculus.CoordinateDeriv
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.Topology.Instances.Matrix

/-!
# Twice-Differentiated Interior Monge–Ampère PDE and Helper Estimates

Provides the foundational twice-differentiated interior Monge–Ampère PDE identity,
multilinear `D⁴` comparison estimates, cofactor derivative bounds, and `L^s` comparison
utilities used by `W4sInterior`.
-/

public section

noncomputable section

open PaperLib.PDE (det_mongeAmpereHessian mongeAmpereCofactor mongeAmpereCofactor_def mongeAmpereDet
  mongeAmpereHessian mongeAmpereHessian_apply mongeAmpereHessian_isSymm)
open Filter InnerProductSpace Matrix MeasureTheory Metric Set Topology
open scoped ENNReal NNReal RealInnerProductSpace Gradient

namespace TauCeti.PDE

/-! ## Section 1: Multilinear `D⁴` norm comparison and second-order weak Hessian identity -/

section MultilinearHelpers

/-- Directional derivative of `D²f(·)(e_q, e_r)` along `e_p` equals
`D²(∂_p f)(y)(e_q, e_r)`. -/
theorem hasDerivAt_snd_partial_eq_gen {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiffOn ℝ 3 f Ω)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ Ω) (p q r : Fin n) :
    HasDerivAt
      (fun t : ℝ ↦ fderiv ℝ (fderiv ℝ f) (y + t • EuclideanSpace.single p 1)
        (EuclideanSpace.single q 1) (EuclideanSpace.single r 1))
      (fderiv ℝ (fderiv ℝ (fun w ↦ fderiv ℝ f w (EuclideanSpace.single p 1))) y
        (EuclideanSpace.single q 1) (EuclideanSpace.single r 1)) 0 := by
  let ep : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single p 1
  let eq_ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single q 1
  let er : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single r 1
  have hf2 : ContDiffOn ℝ 2 (fderiv ℝ f) Ω := hf.fderiv_of_isOpen (m := 2) hΩ (by norm_num)
  have hf1 : ContDiffOn ℝ 1 (fderiv ℝ (fderiv ℝ f)) Ω :=
    hf2.fderiv_of_isOpen (m := 1) hΩ (by norm_num)
  have hd_f2 :
      HasFDerivAt (fderiv ℝ (fderiv ℝ f)) (fderiv ℝ (fderiv ℝ (fderiv ℝ f)) y) y :=
    ((hf1.contDiffAt (hΩ.mem_nhds hy)).differentiableAt one_ne_zero).hasFDerivAt
  let ev_q :
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) →L[ℝ]
        (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
    ContinuousLinearMap.apply ℝ _ eq_
  let ev_r : (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.apply ℝ ℝ er
  let ev_qr := ev_r.comp ev_q
  have hγ : HasDerivAt (fun t : ℝ ↦ y + t • ep) ep 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ep).const_add y
  have hγ0 : y + (0 : ℝ) • ep = y := by simp
  have hd_lhs : HasDerivAt (fun t : ℝ ↦ fderiv ℝ (fderiv ℝ f) (y + t • ep) eq_ er)
      (fderiv ℝ (fderiv ℝ (fderiv ℝ f)) y ep eq_ er) 0 := by
    have hcomp : HasFDerivAt (ev_qr ∘ fderiv ℝ (fderiv ℝ f))
        (ev_qr.comp (fderiv ℝ (fderiv ℝ (fderiv ℝ f)) y)) (y + (0 : ℝ) • ep) := by
      rw [hγ0]; exact ev_qr.hasFDerivAt.comp y hd_f2
    simpa only [Function.comp_def, ev_qr, ev_q, ev_r, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.apply_apply] using hcomp.comp_hasDerivAt 0 hγ
  refine hd_lhs.congr_deriv ?_
  let ev_p : (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.apply ℝ ℝ ep
  have h1 : fderiv ℝ (fun w ↦ fderiv ℝ f w ep) =ᶠ[𝓝 y]
      fun w ↦ ev_p.comp (fderiv ℝ (fderiv ℝ f) w) := by
    filter_upwards [hΩ.mem_nhds hy] with w hw
    have hd : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) w) w :=
      ((hf2.contDiffAt (hΩ.mem_nhds hw)).differentiableAt two_ne_zero).hasFDerivAt
    exact (ev_p.hasFDerivAt.comp w hd).fderiv
  have h2 : fderiv ℝ (fderiv ℝ (fun w ↦ fderiv ℝ f w ep)) y =
      (ContinuousLinearMap.compL ℝ _ _ ℝ ev_p).comp
        (fderiv ℝ (fderiv ℝ (fderiv ℝ f)) y) := by
    rw [h1.fderiv_eq (𝕜 := ℝ)]
    exact ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) ℝ ev_p).hasFDerivAt.comp y hd_f2).fderiv
  rw [h2]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply, ev_p,
    ContinuousLinearMap.apply_apply]
  have hs1 : fderiv ℝ (fderiv ℝ (fderiv ℝ f)) y ep eq_ er =
      fderiv ℝ (fderiv ℝ (fderiv ℝ f)) y eq_ ep er := by
    have hsym := (hf2.contDiffAt (hΩ.mem_nhds hy)).isSymmSndFDerivAt (by norm_num)
    exact congrArg (fun L ↦ L er) (hsym.eq ep eq_)
  have hs2 : fderiv ℝ (fderiv ℝ (fderiv ℝ f)) y eq_ ep er =
      fderiv ℝ (fderiv ℝ (fderiv ℝ f)) y eq_ er ep := by
    have hf_2 : ContDiffOn ℝ 2 f Ω := hf.of_le (by norm_num)
    have hsym_ev : (fun w ↦ fderiv ℝ (fderiv ℝ f) w ep er) =ᶠ[𝓝 y]
        fun w ↦ fderiv ℝ (fderiv ℝ f) w er ep := by
      filter_upwards [hΩ.mem_nhds hy] with w hw
      exact (hf_2.contDiffAt (hΩ.mem_nhds hw)).isSymmSndFDerivAt (by norm_num) ep er
    let ev_ep_er :=
      (ContinuousLinearMap.apply ℝ ℝ er).comp (ContinuousLinearMap.apply ℝ _ ep)
    let ev_er_ep :=
      (ContinuousLinearMap.apply ℝ ℝ ep).comp (ContinuousLinearMap.apply ℝ _ er)
    have hd1 : HasFDerivAt (fun w ↦ fderiv ℝ (fderiv ℝ f) w ep er)
        (ev_ep_er.comp (fderiv ℝ (fderiv ℝ (fderiv ℝ f)) y)) y :=
      ev_ep_er.hasFDerivAt.comp y hd_f2
    have hd2 : HasFDerivAt (fun w ↦ fderiv ℝ (fderiv ℝ f) w er ep)
        (ev_er_ep.comp (fderiv ℝ (fderiv ℝ (fderiv ℝ f)) y)) y :=
      ev_er_ep.hasFDerivAt.comp y hd_f2
    have heq := hsym_ev.fderiv_eq (𝕜 := ℝ)
    rw [hd1.fderiv, hd2.fderiv] at heq
    simpa [ev_ep_er, ev_er_ep] using DFunLike.congr_fun heq eq_
  exact hs1.trans hs2

/-- Inner product of `iteratedGradientChain f 1 x e_i` with `e_j` equals `D²f(x)(e_i, e_j)`. -/
theorem snd_partial_inner_iteratedGradientChain {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiffOn ℝ 2 f Ω)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) (i j : Fin n) :
    ⟪iteratedGradientChain f 1 x (EuclideanSpace.single i 1),
        EuclideanSpace.single j 1⟫_ℝ =
      fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
  let ej : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single j 1
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := innerSL ℝ ej
  have hf1 : ContDiffOn ℝ 1 (∇ f) Ω := by
    have hgrad_eq :
        ∇ f = fun y ↦ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
          (fderiv ℝ f y) := rfl
    rw [hgrad_eq]
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.contDiff.comp_contDiffOn
      (hf.fderiv_of_isOpen (m := 1) hΩ (by norm_num))
  have hdg : HasFDerivAt (∇ f) (fderiv ℝ (∇ f) x) x :=
    ((hf1.contDiffAt (hΩ.mem_nhds hx)).differentiableAt one_ne_zero).hasFDerivAt
  have h1 : HasFDerivAt (L ∘ ∇ f) (L.comp (fderiv ℝ (∇ f) x)) x :=
    L.hasFDerivAt.comp x hdg
  have heq : (L ∘ ∇ f) =ᶠ[𝓝 x] fun y ↦ fderiv ℝ f y ej := by
    refine Eventually.of_forall fun y ↦ ?_
    change ⟪ej, (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
        (fderiv ℝ f y)⟫_ℝ = fderiv ℝ f y ej
    rw [real_inner_comm]
    exact InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin n))
  have hf_1 : ContDiffOn ℝ 1 (fderiv ℝ f) Ω := hf.fderiv_of_isOpen (m := 1) hΩ (by norm_num)
  have hdf : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) x) x :=
    ((hf_1.contDiffAt (hΩ.mem_nhds hx)).differentiableAt one_ne_zero).hasFDerivAt
  have h2 : HasFDerivAt (fun y ↦ fderiv ℝ f y ej)
      ((ContinuousLinearMap.apply ℝ ℝ ej).comp (fderiv ℝ (fderiv ℝ f) x)) x :=
    (ContinuousLinearMap.apply ℝ ℝ ej).hasFDerivAt.comp x hdf
  have hfeq := (h1.congr_of_eventuallyEq heq.symm).fderiv.symm.trans h2.fderiv
  have hfeq_i := congrArg (fun M : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ ↦
    M (EuclideanSpace.single i 1)) hfeq
  simpa [L, ej, iteratedGradientChain_succ, iteratedGradientChain_zero,
    innerSL_apply_apply, real_inner_comm] using hfeq_i

/-- Evaluates `iteratedFDeriv ℝ 4 u x ![e_s, e_r, e_q, e_p]` as
`D²(∂_q ∂_p u)(x)(e_s, e_r)`. -/
theorem iteratedFDeriv_four_eval_eq_snd_partial {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiffOn ℝ 4 u Ω)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) (p q r s : Fin n) :
    iteratedFDeriv ℝ 4 u x
        ![EuclideanSpace.single s 1, EuclideanSpace.single r 1,
          EuclideanSpace.single q 1, EuclideanSpace.single p 1] =
      fderiv ℝ (fderiv ℝ (fun z ↦ fderiv ℝ
        (fun w ↦ fderiv ℝ u w (EuclideanSpace.single p 1)) z
        (EuclideanSpace.single q 1)))
        x (EuclideanSpace.single s 1) (EuclideanSpace.single r 1) := by
  let ep := EuclideanSpace.single p (1 : ℝ)
  let eq_ := EuclideanSpace.single q (1 : ℝ)
  let er := EuclideanSpace.single r (1 : ℝ)
  let es := EuclideanSpace.single s (1 : ℝ)
  let vp : EuclideanSpace ℝ (Fin n) → ℝ := fun w ↦ fderiv ℝ u w ep
  let vpq : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ fderiv ℝ vp z eq_
  have hu3 : ContDiffOn ℝ 3 (fderiv ℝ u) Ω := hu.fderiv_of_isOpen (m := 3) hΩ (by norm_num)
  have hvp_fd : ∀ z ∈ Ω, fderiv ℝ vp z =
      (ContinuousLinearMap.apply ℝ ℝ ep).comp (fderiv ℝ (fderiv ℝ u) z) := fun z hz ↦ by
    have hd := ((hu3.contDiffAt (hΩ.mem_nhds hz)).differentiableAt (by norm_num)).hasFDerivAt
    exact ((ContinuousLinearMap.apply ℝ ℝ ep).hasFDerivAt.comp z hd).fderiv
  have hvp_cd : ContDiffOn ℝ 3 vp Ω :=
    (ContinuousLinearMap.apply ℝ ℝ ep).contDiff.comp_contDiffOn hu3
  have hvpq_cd : ContDiffOn ℝ 2 vpq Ω :=
    (ContinuousLinearMap.apply ℝ ℝ eq_).contDiff.comp_contDiffOn
      (hvp_cd.fderiv_of_isOpen (m := 2) hΩ (by norm_num))
  have hvpq1 : HasFDerivAt (fderiv ℝ vpq) (fderiv ℝ (fderiv ℝ vpq) x) x :=
    (((hvpq_cd.fderiv_of_isOpen (m := 1) hΩ (by norm_num)).contDiffAt
      (hΩ.mem_nhds hx)).differentiableAt one_ne_zero).hasFDerivAt
  have h_er : fderiv ℝ (fun z ↦ fderiv ℝ vpq z er) x es =
      fderiv ℝ (fderiv ℝ vpq) x es er := by
    have hd : fderiv ℝ (fun z ↦ fderiv ℝ vpq z er) x =
        (ContinuousLinearMap.apply ℝ ℝ er).comp (fderiv ℝ (fderiv ℝ vpq) x) :=
      ((ContinuousLinearMap.apply ℝ ℝ er).hasFDerivAt.comp x hvpq1).fderiv
    rw [hd]; rfl
  rw [← h_er, iteratedFDeriv_succ_apply_left]
  let ev3 : ContinuousMultilinearMap ℝ
      (fun _ : Fin 3 ↦ EuclideanSpace ℝ (Fin n)) ℝ →L[ℝ] ℝ :=
    ContinuousMultilinearMap.apply ℝ (fun _ : Fin 3 ↦ EuclideanSpace ℝ (Fin n)) ℝ
      ![er, eq_, ep]
  let ev2 : ContinuousMultilinearMap ℝ
      (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin n)) ℝ →L[ℝ] ℝ :=
    ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin n)) ℝ
      ![eq_, ep]
  have hu3_cd : ContDiffAt ℝ 1 (iteratedFDeriv ℝ 3 u) x := by
    have h4c : ContDiffAt ℝ ((1 : ℕ) + 3 : ℕ) u x := by
      simpa using hu.contDiffAt (hΩ.mem_nhds hx)
    exact h4c.iteratedFDeriv_right (m := 1) le_rfl
  have hev3_fd : fderiv ℝ (ev3 ∘ iteratedFDeriv ℝ 3 u) x es =
      fderiv ℝ (iteratedFDeriv ℝ 3 u) x es ![er, eq_, ep] := by
    have hd := (ev3.hasFDerivAt.comp x
      (hu3_cd.differentiableAt one_ne_zero).hasFDerivAt).fderiv
    rw [hd]; rfl
  have htail3 : Fin.tail ![es, er, eq_, ep] = ![er, eq_, ep] := rfl
  have hhead3 : ![es, er, eq_, ep] 0 = es := rfl
  rw [htail3, hhead3, ← hev3_fd]
  have h3_ev : (ev3 ∘ iteratedFDeriv ℝ 3 u) =ᶠ[𝓝 x] fun z ↦ fderiv ℝ vpq z er := by
    filter_upwards [hΩ.mem_nhds hx] with z hz
    have hu2_cd : ContDiffAt ℝ 1 (iteratedFDeriv ℝ 2 u) z := by
      have h3c : ContDiffAt ℝ ((1 : ℕ) + 2 : ℕ) u z := by
        simpa using (hu.of_le (by norm_num)).contDiffAt (hΩ.mem_nhds hz)
      exact h3c.iteratedFDeriv_right (m := 1) le_rfl
    have hev2_fd : fderiv ℝ (ev2 ∘ iteratedFDeriv ℝ 2 u) z er =
        fderiv ℝ (iteratedFDeriv ℝ 2 u) z er ![eq_, ep] := by
      have hd := (ev2.hasFDerivAt.comp z
        (hu2_cd.differentiableAt one_ne_zero).hasFDerivAt).fderiv
      rw [hd]; rfl
    have h2_ev : (ev2 ∘ iteratedFDeriv ℝ 2 u) =ᶠ[𝓝 z] vpq := by
      filter_upwards [hΩ.mem_nhds hz] with w hw
      simp only [Function.comp_apply, ev2, ContinuousMultilinearMap.apply_apply,
        vpq, hvp_fd w hw, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.apply_apply, iteratedFDeriv_two_apply]
      rfl
    have htail2 : Fin.tail ![er, eq_, ep] = ![eq_, ep] := rfl
    have hhead2 : ![er, eq_, ep] 0 = er := rfl
    change iteratedFDeriv ℝ 3 u z ![er, eq_, ep] = fderiv ℝ vpq z er
    rw [iteratedFDeriv_succ_apply_left, htail2, hhead2, ← hev2_fd, h2_ev.fderiv_eq]
  rw [h3_ev.fderiv_eq]

/-- Pointwise norm bound `‖D⁴ u x‖ ≤ n² ∑_{p,q} ‖D²(∂_q ∂_p u) x‖`. -/
theorem norm_iteratedFDeriv_four_le_sum {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiffOn ℝ 4 u Ω)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) :
    ‖iteratedFDeriv ℝ 4 u x‖ ≤
      ∑ p : Fin n, ∑ q : Fin n,
        ‖iteratedFDeriv ℝ 2 (fun z ↦
          fderiv ℝ (fun w ↦ fderiv ℝ u w (EuclideanSpace.single p 1)) z
            (EuclideanSpace.single q 1)) x‖ * (n : ℝ) ^ 2 := by
  have hle := (iteratedFDeriv ℝ 4 u x).norm_le_sum_single
  refine hle.trans ?_
  have hr : ∀ r : Fin 4 → Fin n,
      ‖iteratedFDeriv ℝ 4 u x (fun i ↦ EuclideanSpace.single (r i) 1)‖ ≤
        ‖iteratedFDeriv ℝ 2 (fun z ↦
          fderiv ℝ (fun w ↦ fderiv ℝ u w (EuclideanSpace.single (r 3) 1)) z
            (EuclideanSpace.single (r 2) 1)) x‖ := fun r ↦ by
    have heq : (fun i : Fin 4 ↦ EuclideanSpace.single (r i) (1 : ℝ)) =
        ![EuclideanSpace.single (r 0) 1, EuclideanSpace.single (r 1) 1,
          EuclideanSpace.single (r 2) 1, EuclideanSpace.single (r 3) 1] := by
      ext i; fin_cases i <;> rfl
    rw [heq, iteratedFDeriv_four_eval_eq_snd_partial hΩ hu hx (r 3) (r 2) (r 1) (r 0)]
    let vpq : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦
      fderiv ℝ (fun w ↦ fderiv ℝ u w (EuclideanSpace.single (r 3) 1)) z
        (EuclideanSpace.single (r 2) 1)
    have heq2 : fderiv ℝ (fderiv ℝ vpq) x
          (EuclideanSpace.single (r 0) 1) (EuclideanSpace.single (r 1) 1) =
        iteratedFDeriv ℝ 2 vpq x
          ![EuclideanSpace.single (r 0) 1, EuclideanSpace.single (r 1) 1] := by
      simp [iteratedFDeriv_two_apply]
    change |fderiv ℝ (fderiv ℝ vpq) x
        (EuclideanSpace.single (r 0) 1) (EuclideanSpace.single (r 1) 1)| ≤
      ‖iteratedFDeriv ℝ 2 vpq x‖
    rw [heq2]
    refine (ContinuousMultilinearMap.le_opNorm (iteratedFDeriv ℝ 2 vpq x)
      ![EuclideanSpace.single (r 0) 1, EuclideanSpace.single (r 1) 1]).trans_eq ?_
    simp [Fin.prod_univ_two, PiLp.norm_single]
  let e : (Fin 4 → Fin n) ≃ (Fin n × Fin n) × (Fin n × Fin n) :=
    { toFun := fun r ↦ ((r 3, r 2), (r 0, r 1))
      invFun := fun p k ↦ match k with
        | 0 => p.2.1
        | 1 => p.2.2
        | 2 => p.1.2
        | 3 => p.1.1
      left_inv := fun r ↦ by ext i; fin_cases i <;> rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl }
  calc ∑ r : Fin 4 → Fin n,
          ‖iteratedFDeriv ℝ 4 u x (fun i ↦ EuclideanSpace.single (r i) 1)‖
      ≤ ∑ r : Fin 4 → Fin n,
          ‖iteratedFDeriv ℝ 2 (fun z ↦
            fderiv ℝ (fun w ↦ fderiv ℝ u w (EuclideanSpace.single (r 3) 1)) z
              (EuclideanSpace.single (r 2) 1)) x‖ := Finset.sum_le_sum fun r _ ↦ hr r
    _ = ∑ ab : (Fin n × Fin n) × (Fin n × Fin n),
          ‖iteratedFDeriv ℝ 2 (fun z ↦
            fderiv ℝ (fun w ↦ fderiv ℝ u w (EuclideanSpace.single ab.1.1 1)) z
              (EuclideanSpace.single ab.1.2 1)) x‖ :=
        Fintype.sum_equiv e _ _ (fun _ ↦ rfl)
    _ = ∑ p : Fin n, ∑ q : Fin n,
          ‖iteratedFDeriv ℝ 2 (fun z ↦
            fderiv ℝ (fun w ↦ fderiv ℝ u w (EuclideanSpace.single p 1)) z
              (EuclideanSpace.single q 1)) x‖ * (n : ℝ) ^ 2 := by
        simp only [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ,
          Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
        refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
        ring

end MultilinearHelpers

/-! ## Section 2: Twice-differentiated Monge–Ampère PDE and cofactor derivative bounds -/

section TwiceDiffPDE

/-- First directional derivative of `mongeAmpereDet u = g`:
`∑ i j, mongeAmpereCofactor u y i j * ∂_{ij}(∂_p u)(y) = ∂_p g(y)`. -/
theorem fderiv_mongeAmpereDet_eq_sum_cofactor_snd_partial {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {u g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContDiffOn ℝ 3 u Ω) (hg : ContDiffOn ℝ 1 g Ω)
    (hdet : ∀ x ∈ Ω, mongeAmpereDet u x = g x)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ Ω) (p : Fin n) :
    let vp : EuclideanSpace ℝ (Fin n) → ℝ :=
      fun z ↦ fderiv ℝ u z (EuclideanSpace.single p 1)
    ∑ i : Fin n, ∑ j : Fin n,
      mongeAmpereCofactor u y i j *
        fderiv ℝ (fderiv ℝ vp) y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
      fderiv ℝ g y (EuclideanSpace.single p 1) := by
  intro vp
  let ep : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single p 1
  have hγ : HasDerivAt (fun t : ℝ ↦ y + t • ep) ep 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ep).const_add y
  have hγ0 : y + (0 : ℝ) • ep = y := by simp
  have hnhds : ∀ᶠ t in 𝓝 (0 : ℝ), y + t • ep ∈ Ω :=
    hγ.continuousAt.eventually_mem (hΩ.mem_nhds (by simpa using hy))
  let H' : Matrix (Fin n) (Fin n) ℝ := fun i j ↦
    fderiv ℝ (fderiv ℝ vp) y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
  have hH_deriv : ∀ i j : Fin n,
      HasDerivAt (fun t : ℝ ↦ mongeAmpereHessian u (y + t • ep) i j) (H' i j) 0 :=
    fun i j ↦ by
      simpa only [mongeAmpereHessian_apply] using hasDerivAt_snd_partial_eq_gen hΩ hu hy p i j
  have hdet_L := hasDerivAt_det_curve hH_deriv
  have hg_d : HasDerivAt (fun t : ℝ ↦ g (y + t • ep)) (fderiv ℝ g y ep) 0 := by
    have hfd : HasFDerivAt g (fderiv ℝ g y) (y + (0 : ℝ) • ep) := by
      rw [hγ0]
      exact ((hg.contDiffAt (hΩ.mem_nhds hy)).differentiableAt one_ne_zero).hasFDerivAt
    simpa only [Function.comp_def] using hfd.comp_hasDerivAt 0 hγ
  have hdet_ev : (fun t : ℝ ↦ (mongeAmpereHessian u (y + t • ep)).det) =ᶠ[𝓝 0]
      fun t ↦ g (y + t • ep) := by
    filter_upwards [hnhds] with t ht
    rw [det_mongeAmpereHessian, hdet _ ht]
  have heq := (hdet_L.congr_of_eventuallyEq hdet_ev.symm).unique hg_d
  have hsym : (mongeAmpereHessian u y).adjugate.IsSymm :=
    (mongeAmpereHessian_isSymm (hu.of_le (by norm_num) |>.contDiffAt (hΩ.mem_nhds hy))).adjugate
  have htr : ((mongeAmpereHessian u y).adjugate * H').trace =
      ∑ i : Fin n, ∑ j : Fin n, mongeAmpereCofactor u y i j * H' i j := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, mongeAmpereCofactor_def]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    have hij := congr_fun (congr_fun hsym.eq i) j
    simp only [Matrix.transpose_apply] at hij
    exact congrArg (· * H' j i) hij.symm
  rw [← htr]
  simpa only [zero_smul, add_zero] using heq

private lemma mongeAmpereCofactor_hasDerivAt_entry {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiffOn ℝ 3 u Ω)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ Ω) (i j q : Fin n) :
    let eq_ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single q 1
    let vq : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ fderiv ℝ u z eq_
    let U' : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun r c ↦
      if r = j then 0 else fderiv ℝ (fderiv ℝ vq) y
        (EuclideanSpace.single r 1) (EuclideanSpace.single c 1)
    HasDerivAt (fun t : ℝ ↦ mongeAmpereCofactor u (y + t • eq_) i j)
      (((mongeAmpereHessian u y).updateRow j (Pi.single i 1)).adjugate * U').trace 0 := by
  intro eq_ vq U'
  have hU : ∀ r c : Fin n,
      HasDerivAt (fun t : ℝ ↦
        ((mongeAmpereHessian u (y + t • eq_)).updateRow j (Pi.single i 1)) r c)
        (U' r c) 0 := fun r c ↦ by
    by_cases hr : r = j
    · subst hr
      simp only [Matrix.updateRow_self, U', Matrix.of_apply, ↓reduceIte]
      exact hasDerivAt_const 0 _
    · simp only [Matrix.updateRow_ne hr, U', Matrix.of_apply, ite_eq_right hr]
      simpa only [mongeAmpereHessian_apply] using hasDerivAt_snd_partial_eq_gen hΩ hu hy q r c
  have hdet := hasDerivAt_det_curve hU
  have heq : (fun t : ℝ ↦
      ((mongeAmpereHessian u (y + t • eq_)).updateRow j (Pi.single i 1)).det) =
      fun t ↦ mongeAmpereCofactor u (y + t • eq_) i j := by
    ext t
    rw [mongeAmpereCofactor_def, Matrix.adjugate_apply]
  rw [heq] at hdet
  simpa only [zero_smul, add_zero] using hdet

/-- Bound on directional derivative of a cofactor entry using `D² u` and `D³ u` bounds. -/
theorem mongeAmpereCofactor_deriv_abs_le {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiffOn ℝ 3 u Ω)
    {M2 M3 : ℝ} (hM2 : 1 ≤ M2) (hM3 : 0 ≤ M3)
    (hu2 : ∀ x ∈ Ω, ‖iteratedFDeriv ℝ 2 u x‖ ≤ M2)
    (hu3 : ∀ x ∈ Ω, ‖iteratedFDeriv ℝ 3 u x‖ ≤ M3)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ Ω) (i j q : Fin n) :
    let eq_ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single q 1
    let vq : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ fderiv ℝ u z eq_
    let U' : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun r c ↦
      if r = j then 0 else fderiv ℝ (fderiv ℝ vq) y
        (EuclideanSpace.single r 1) (EuclideanSpace.single c 1)
    |(((mongeAmpereHessian u y).updateRow j (Pi.single i 1)).adjugate * U').trace| ≤
      (n : ℝ) ^ 2 * ((Nat.factorial n : ℝ) * M2 ^ n) * M3 := by
  intro eq_ vq U'
  have hH_bnd : ∀ r c : Fin n, |mongeAmpereHessian u y r c| ≤ M2 := fun r c ↦ by
    rw [mongeAmpereHessian_apply]
    have heq : fderiv ℝ (fderiv ℝ u) y (EuclideanSpace.single r 1) (EuclideanSpace.single c 1) =
        iteratedFDeriv ℝ 2 u y ![EuclideanSpace.single r 1, EuclideanSpace.single c 1] := by
      simp [iteratedFDeriv_two_apply]
    rw [heq]
    calc |iteratedFDeriv ℝ 2 u y ![EuclideanSpace.single r 1, EuclideanSpace.single c 1]|
        ≤ ‖iteratedFDeriv ℝ 2 u y‖ * ∏ k : Fin 2,
            ‖![EuclideanSpace.single r (1 : ℝ), EuclideanSpace.single c 1] k‖ :=
          (iteratedFDeriv ℝ 2 u y).le_opNorm _
      _ = ‖iteratedFDeriv ℝ 2 u y‖ := by simp [Fin.prod_univ_two, PiLp.norm_single]
      _ ≤ M2 := hu2 y hy
  have hupd_bnd : ∀ r c : Fin n,
      |((mongeAmpereHessian u y).updateRow j (Pi.single i 1)) r c| ≤ M2 := fun r c ↦ by
    by_cases hr : r = j
    · subst hr
      simp only [Matrix.updateRow_self, Pi.single_apply]
      split_ifs <;> simp [hM2, zero_le_one.trans hM2]
    · simp [Matrix.updateRow_ne hr, hH_bnd r c]
  have hadj_bnd : ∀ r c : Fin n,
      |((mongeAmpereHessian u y).updateRow j (Pi.single i 1)).adjugate r c| ≤
        (Nat.factorial n : ℝ) * M2 ^ n :=
    fun r c ↦ abs_adjugate_le_of_entry_le hM2 hupd_bnd r c
  have hU'_bnd : ∀ r c : Fin n, |U' r c| ≤ M3 := fun r c ↦ by
    dsimp only [U', Matrix.of_apply]
    split_ifs
    · simpa using hM3
    · have hu3_y := hu3 y hy
      have h3 :
          fderiv ℝ (fderiv ℝ vq) y (EuclideanSpace.single r 1) (EuclideanSpace.single c 1) =
            iteratedFDeriv ℝ 3 u y
              ![eq_, EuclideanSpace.single r 1, EuclideanSpace.single c 1] := by
        have h := hasDerivAt_snd_partial_eq_gen hΩ hu hy q r c
        have hγ0 : y + (0 : ℝ) • eq_ = y := by simp
        have h2_eq : ∀ z, fderiv ℝ (fderiv ℝ u) z
            (EuclideanSpace.single r 1) (EuclideanSpace.single c 1) =
            iteratedFDeriv ℝ 2 u z ![EuclideanSpace.single r 1, EuclideanSpace.single c 1] :=
          fun z ↦ by simp [iteratedFDeriv_two_apply]
        have h' : HasDerivAt (fun t : ℝ ↦
            fderiv ℝ (fderiv ℝ u) (y + t • eq_)
              (EuclideanSpace.single r 1) (EuclideanSpace.single c 1))
            (iteratedFDeriv ℝ 3 u y ![eq_,
              EuclideanSpace.single r 1, EuclideanSpace.single c 1]) 0 := by
          simp_rw [h2_eq]
          have hu2_cd : ContDiffAt ℝ 1 (iteratedFDeriv ℝ 2 u) y := by
            have h3c : ContDiffAt ℝ ((1 : ℕ) + 2 : ℕ) u y := by
              simpa using hu.contDiffAt (hΩ.mem_nhds hy)
            exact h3c.iteratedFDeriv_right (m := 1) le_rfl
          have hfd := (hu2_cd.differentiableAt one_ne_zero).hasFDerivAt
          let ev2 : ContinuousMultilinearMap ℝ
              (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin n)) ℝ →L[ℝ] ℝ :=
            ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin n)) ℝ
              ![EuclideanSpace.single r 1, EuclideanSpace.single c 1]
          have hfd0 : HasFDerivAt (ev2 ∘ iteratedFDeriv ℝ 2 u)
              (ev2.comp (fderiv ℝ (iteratedFDeriv ℝ 2 u) y)) (y + (0 : ℝ) • eq_) := by
            rw [hγ0]; exact ev2.hasFDerivAt.comp y hfd
          have hγ : HasDerivAt (fun t : ℝ ↦ y + t • eq_) eq_ 0 := by
            simpa using ((hasDerivAt_id (0 : ℝ)).smul_const eq_).const_add y
          refine ((hfd0.comp_hasDerivAt 0 hγ).congr_deriv ?_).congr_of_eventuallyEq
            (Eventually.of_forall fun _ ↦ rfl)
          rw [iteratedFDeriv_succ_apply_left]
          have htail : Fin.tail ![eq_, EuclideanSpace.single r (1 : ℝ),
              EuclideanSpace.single c 1] =
              ![EuclideanSpace.single r (1 : ℝ), EuclideanSpace.single c 1] := rfl
          change (ev2.comp (fderiv ℝ (iteratedFDeriv ℝ 2 u) y)) eq_ = _
          simp [ev2, htail]
        exact h.unique h'
      rw [h3]
      calc |iteratedFDeriv ℝ 3 u y
              ![eq_, EuclideanSpace.single r 1, EuclideanSpace.single c 1]|
          ≤ ‖iteratedFDeriv ℝ 3 u y‖ * ∏ k : Fin 3,
              ‖![eq_, EuclideanSpace.single r (1 : ℝ),
                EuclideanSpace.single c 1] k‖ := (iteratedFDeriv ℝ 3 u y).le_opNorm _
        _ = ‖iteratedFDeriv ℝ 3 u y‖ := by simp [eq_, Fin.prod_univ_three, PiLp.norm_single]
        _ ≤ M3 := hu3_y
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  calc |∑ r : Fin n, ∑ c : Fin n,
          ((mongeAmpereHessian u y).updateRow j (Pi.single i 1)).adjugate r c * U' c r|
      ≤ ∑ r : Fin n, ∑ c : Fin n,
          |((mongeAmpereHessian u y).updateRow j (Pi.single i 1)).adjugate r c * U' c r| :=
        (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ _r : Fin n, ∑ _c : Fin n, ((Nat.factorial n : ℝ) * M2 ^ n) * M3 := by
        refine Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun c _ ↦ ?_
        rw [abs_mul]
        exact mul_le_mul (hadj_bnd r c) (hU'_bnd c r) (abs_nonneg _) (by positivity)
    _ = (n : ℝ) ^ 2 * ((Nat.factorial n : ℝ) * M2 ^ n) * M3 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- Twice-differentiated interior Monge–Ampère PDE for `v_{pq} = ∂_q(∂_p u)`. -/
theorem mongeAmpere_twice_differentiated_interior_pde {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {u g : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiffOn ℝ 4 u Ω)
    (hg : ContDiffOn ℝ 2 g Ω) (hdet : ∀ x ∈ Ω, mongeAmpereDet u x = g x)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ Ω) (p q : Fin n) :
    let ep : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single p 1
    let eq_ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single q 1
    let vp : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ fderiv ℝ u z ep
    let vq : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ fderiv ℝ u z eq_
    let vpq : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ fderiv ℝ vp z eq_
    let U' : Fin n → Matrix (Fin n) (Fin n) ℝ := fun j ↦ Matrix.of fun r c ↦
      if r = j then 0 else
        fderiv ℝ (fderiv ℝ vq) y (EuclideanSpace.single r 1) (EuclideanSpace.single c 1)
    let C' : Matrix (Fin n) (Fin n) ℝ → Fin n → Fin n → ℝ := fun H i j ↦
      ((H.updateRow j (Pi.single i 1)).adjugate * U' j).trace
    ∑ i : Fin n, ∑ j : Fin n,
      mongeAmpereCofactor u y i j *
        fderiv ℝ (fderiv ℝ vpq) y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
      fderiv ℝ (fun z ↦ fderiv ℝ g z ep) y eq_ -
        ∑ i : Fin n, ∑ j : Fin n,
          C' (mongeAmpereHessian u y) i j *
            fderiv ℝ (fderiv ℝ vp) y (EuclideanSpace.single i 1)
              (EuclideanSpace.single j 1) := by
  intro ep eq_ vp vq vpq U' C'
  have hγ : HasDerivAt (fun t : ℝ ↦ y + t • eq_) eq_ 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const eq_).const_add y
  have hγ0 : y + (0 : ℝ) • eq_ = y := by simp
  have hnhds : ∀ᶠ t in 𝓝 (0 : ℝ), y + t • eq_ ∈ Ω :=
    hγ.continuousAt.eventually_mem (hΩ.mem_nhds (by simpa using hy))
  have hvp_cd : ContDiffOn ℝ 3 vp Ω :=
    (ContinuousLinearMap.apply ℝ ℝ ep).contDiff.comp_contDiffOn
      (hu.fderiv_of_isOpen (m := 3) hΩ (by norm_num))
  have hterm : ∀ i j : Fin n,
      HasDerivAt
        (fun t : ℝ ↦ mongeAmpereCofactor u (y + t • eq_) i j *
          fderiv ℝ (fderiv ℝ vp) (y + t • eq_)
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
        (C' (mongeAmpereHessian u y) i j *
            fderiv ℝ (fderiv ℝ vp) y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
          mongeAmpereCofactor u y i j *
            fderiv ℝ (fderiv ℝ vpq) y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
        0 := fun i j ↦ by
    have hd1 := mongeAmpereCofactor_hasDerivAt_entry hΩ (hu.of_le (by norm_num)) hy i j q
    have hd2 := hasDerivAt_snd_partial_eq_gen hΩ hvp_cd hy q i j
    simpa only [Pi.mul_def, zero_smul, add_zero] using hd1.mul hd2
  have hsum_j : ∀ i : Fin n, HasDerivAt (fun t : ℝ ↦ ∑ j : Fin n,
      mongeAmpereCofactor u (y + t • eq_) i j *
        fderiv ℝ (fderiv ℝ vp) (y + t • eq_)
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
      (∑ j : Fin n, (C' (mongeAmpereHessian u y) i j *
          fderiv ℝ (fderiv ℝ vp) y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
        mongeAmpereCofactor u y i j *
          fderiv ℝ (fderiv ℝ vpq) y (EuclideanSpace.single i 1)
            (EuclideanSpace.single j 1))) 0 :=
    fun i ↦ HasDerivAt.fun_sum fun j _ ↦ hterm i j
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ hsum_j i
  have hsum_ev : (fun t : ℝ ↦ ∑ i : Fin n, ∑ j : Fin n,
      mongeAmpereCofactor u (y + t • eq_) i j *
        fderiv ℝ (fderiv ℝ vp) (y + t • eq_)
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) =ᶠ[𝓝 0]
      fun t : ℝ ↦ fderiv ℝ g (y + t • eq_) ep := by
    filter_upwards [hnhds] with t ht
    exact fderiv_mongeAmpereDet_eq_sum_cofactor_snd_partial hΩ (hu.of_le (by norm_num))
      (hg.of_le (by norm_num)) hdet ht p
  have hg1 : ContDiffOn ℝ 1 (fun z ↦ fderiv ℝ g z ep) Ω :=
    (ContinuousLinearMap.apply ℝ ℝ ep).contDiff.comp_contDiffOn
      (hg.fderiv_of_isOpen (m := 1) hΩ (by norm_num))
  have hg_d : HasDerivAt (fun t : ℝ ↦ fderiv ℝ g (y + t • eq_) ep)
      (fderiv ℝ (fun z ↦ fderiv ℝ g z ep) y eq_) 0 := by
    have hfd : HasFDerivAt (fun z ↦ fderiv ℝ g z ep)
        (fderiv ℝ (fun z ↦ fderiv ℝ g z ep) y) (y + (0 : ℝ) • eq_) := by
      rw [hγ0]
      exact ((hg1.contDiffAt (hΩ.mem_nhds hy)).differentiableAt one_ne_zero).hasFDerivAt
    simpa only [Function.comp_def] using hfd.comp_hasDerivAt 0 hγ
  have heq := (hsum.congr_of_eventuallyEq hsum_ev.symm).unique hg_d
  simp only [Finset.sum_add_distrib] at heq
  linarith

end TwiceDiffPDE

/-! ## Section 3: Difference bounds, covering, and Monge–Ampère cofactor properties -/

section InteriorHelpers

/-- Difference bound on directional cofactor derivatives between two `C³` functions. -/
theorem mongeAmpereCofactor_deriv_sub_abs_le {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {u₁ u₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu₁ : ContDiffOn ℝ 3 u₁ Ω) (hu₂ : ContDiffOn ℝ 3 u₂ Ω)
    {M2 M3 δ2 δ3 : ℝ} (hM2 : 1 ≤ M2) (hM3 : 0 ≤ M3) (hδ2 : 0 ≤ δ2) (hδ3 : 0 ≤ δ3)
    (hu₁2 : ∀ x ∈ Ω, ‖iteratedFDeriv ℝ 2 u₁ x‖ ≤ M2)
    (hu₂2 : ∀ x ∈ Ω, ‖iteratedFDeriv ℝ 2 u₂ x‖ ≤ M2)
    (hu₁3 : ∀ x ∈ Ω, ‖iteratedFDeriv ℝ 3 u₁ x‖ ≤ M3)
    (hdiff2 : ∀ x ∈ Ω, ‖iteratedFDeriv ℝ 2 u₁ x - iteratedFDeriv ℝ 2 u₂ x‖ ≤ δ2)
    (hdiff3 : ∀ x ∈ Ω, ‖iteratedFDeriv ℝ 3 u₁ x - iteratedFDeriv ℝ 3 u₂ x‖ ≤ δ3)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ Ω) (i j q : Fin n) :
    let eq_ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single q 1
    let vq : (EuclideanSpace ℝ (Fin n) → ℝ) → EuclideanSpace ℝ (Fin n) → ℝ :=
      fun u z ↦ fderiv ℝ u z eq_
    let U' : (EuclideanSpace ℝ (Fin n) → ℝ) → Matrix (Fin n) (Fin n) ℝ := fun u r c ↦
      if r = j then 0 else fderiv ℝ (fderiv ℝ (vq u)) y
        (EuclideanSpace.single r 1) (EuclideanSpace.single c 1)
    |(((mongeAmpereHessian u₁ y).updateRow j (Pi.single i 1)).adjugate * U' u₁).trace -
        (((mongeAmpereHessian u₂ y).updateRow j (Pi.single i 1)).adjugate * U' u₂).trace| ≤
      (n : ℝ) ^ 2 * ((Nat.factorial n : ℝ) * (n : ℝ) * M2 ^ (n - 1) * δ2 * M3 +
        (Nat.factorial n : ℝ) * M2 ^ n * δ3) := by
  intro eq_ vq U'
  have hH_bnd : ∀ {u : EuclideanSpace ℝ (Fin n) → ℝ},
      (∀ x ∈ Ω, ‖iteratedFDeriv ℝ 2 u x‖ ≤ M2) →
      ∀ r c : Fin n, |mongeAmpereHessian u y r c| ≤ M2 := fun {u} hu r c ↦ by
    rw [mongeAmpereHessian_apply]
    have heq : fderiv ℝ (fderiv ℝ u) y (EuclideanSpace.single r 1) (EuclideanSpace.single c 1) =
        iteratedFDeriv ℝ 2 u y ![EuclideanSpace.single r 1, EuclideanSpace.single c 1] := by
      simp [iteratedFDeriv_two_apply]
    rw [heq]
    calc |iteratedFDeriv ℝ 2 u y ![EuclideanSpace.single r 1, EuclideanSpace.single c 1]|
        ≤ ‖iteratedFDeriv ℝ 2 u y‖ * ∏ k : Fin 2,
            ‖![EuclideanSpace.single r (1 : ℝ), EuclideanSpace.single c 1] k‖ :=
          (iteratedFDeriv ℝ 2 u y).le_opNorm _
      _ = ‖iteratedFDeriv ℝ 2 u y‖ := by simp [Fin.prod_univ_two, PiLp.norm_single]
      _ ≤ M2 := hu y hy
  have hH_diff : ∀ r c : Fin n,
      |mongeAmpereHessian u₁ y r c - mongeAmpereHessian u₂ y r c| ≤ δ2 := fun r c ↦ by
    rw [mongeAmpereHessian_apply, mongeAmpereHessian_apply]
    have heq :
        fderiv ℝ (fderiv ℝ u₁) y (EuclideanSpace.single r 1) (EuclideanSpace.single c 1) -
          fderiv ℝ (fderiv ℝ u₂) y (EuclideanSpace.single r 1) (EuclideanSpace.single c 1) =
        (iteratedFDeriv ℝ 2 u₁ y - iteratedFDeriv ℝ 2 u₂ y)
          ![EuclideanSpace.single r 1, EuclideanSpace.single c 1] := by
      simp [iteratedFDeriv_two_apply]
    rw [heq]
    calc |(iteratedFDeriv ℝ 2 u₁ y - iteratedFDeriv ℝ 2 u₂ y)
            ![EuclideanSpace.single r 1, EuclideanSpace.single c 1]|
        ≤ ‖iteratedFDeriv ℝ 2 u₁ y - iteratedFDeriv ℝ 2 u₂ y‖ * ∏ k : Fin 2,
            ‖![EuclideanSpace.single r (1 : ℝ), EuclideanSpace.single c 1] k‖ :=
          (iteratedFDeriv ℝ 2 u₁ y - iteratedFDeriv ℝ 2 u₂ y).le_opNorm _
      _ = ‖iteratedFDeriv ℝ 2 u₁ y - iteratedFDeriv ℝ 2 u₂ y‖ := by
          simp [Fin.prod_univ_two, PiLp.norm_single]
      _ ≤ δ2 := hdiff2 y hy
  let A₁ := (mongeAmpereHessian u₁ y).updateRow j (Pi.single i 1)
  let A₂ := (mongeAmpereHessian u₂ y).updateRow j (Pi.single i 1)
  have hA₁ : ∀ r c, |A₁ r c| ≤ M2 := fun r c ↦ by
    dsimp only [A₁]
    by_cases hr : r = j
    · subst hr; simp only [Matrix.updateRow_self, Pi.single_apply]
      split_ifs <;> simp [hM2, zero_le_one.trans hM2]
    · simp [Matrix.updateRow_ne hr, hH_bnd hu₁2 r c]
  have hA₂ : ∀ r c, |A₂ r c| ≤ M2 := fun r c ↦ by
    dsimp only [A₂]
    by_cases hr : r = j
    · subst hr; simp only [Matrix.updateRow_self, Pi.single_apply]
      split_ifs <;> simp [hM2, zero_le_one.trans hM2]
    · simp [Matrix.updateRow_ne hr, hH_bnd hu₂2 r c]
  have hA_diff : ∀ r c, |A₁ r c - A₂ r c| ≤ δ2 := fun r c ↦ by
    dsimp only [A₁, A₂]
    by_cases hr : r = j
    · subst hr; simp [hδ2]
    · simp [Matrix.updateRow_ne hr, hH_diff r c]
  have hadj₂ := fun r c ↦ abs_adjugate_le_of_entry_le hM2 hA₂ r c
  have hadj_diff := fun r c ↦ abs_sub_adjugate_le hM2 hδ2 hA₁ hA₂ hA_diff r c
  have h3eq : ∀ {u : EuclideanSpace ℝ (Fin n) → ℝ}, ContDiffOn ℝ 3 u Ω →
      ∀ r c : Fin n,
        fderiv ℝ (fderiv ℝ (vq u)) y (EuclideanSpace.single r 1) (EuclideanSpace.single c 1) =
          iteratedFDeriv ℝ 3 u y
            ![eq_, EuclideanSpace.single r 1, EuclideanSpace.single c 1] := fun {u} hu r c ↦ by
    have h := hasDerivAt_snd_partial_eq_gen hΩ hu hy q r c
    have hγ0 : y + (0 : ℝ) • eq_ = y := by simp
    have h2_eq : ∀ z, fderiv ℝ (fderiv ℝ u) z
        (EuclideanSpace.single r 1) (EuclideanSpace.single c 1) =
        iteratedFDeriv ℝ 2 u z ![EuclideanSpace.single r 1, EuclideanSpace.single c 1] :=
      fun z ↦ by simp [iteratedFDeriv_two_apply]
    have h' : HasDerivAt (fun t : ℝ ↦ fderiv ℝ (fderiv ℝ u) (y + t • eq_)
        (EuclideanSpace.single r 1) (EuclideanSpace.single c 1))
        (iteratedFDeriv ℝ 3 u y
          ![eq_, EuclideanSpace.single r 1, EuclideanSpace.single c 1]) 0 := by
      simp_rw [h2_eq]
      have hu2_cd : ContDiffAt ℝ 1 (iteratedFDeriv ℝ 2 u) y := by
        have h3c : ContDiffAt ℝ ((1 : ℕ) + 2 : ℕ) u y := by
          simpa using hu.contDiffAt (hΩ.mem_nhds hy)
        exact h3c.iteratedFDeriv_right (m := 1) le_rfl
      have hfd := (hu2_cd.differentiableAt one_ne_zero).hasFDerivAt
      let ev2 : ContinuousMultilinearMap ℝ
          (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin n)) ℝ →L[ℝ] ℝ :=
        ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin n)) ℝ
          ![EuclideanSpace.single r 1, EuclideanSpace.single c 1]
      have hfd0 : HasFDerivAt (ev2 ∘ iteratedFDeriv ℝ 2 u)
          (ev2.comp (fderiv ℝ (iteratedFDeriv ℝ 2 u) y)) (y + (0 : ℝ) • eq_) := by
        rw [hγ0]; exact ev2.hasFDerivAt.comp y hfd
      have hγ : HasDerivAt (fun t : ℝ ↦ y + t • eq_) eq_ 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const eq_).const_add y
      refine ((hfd0.comp_hasDerivAt 0 hγ).congr_deriv ?_).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)
      rw [iteratedFDeriv_succ_apply_left]
      have htail : Fin.tail ![eq_, EuclideanSpace.single r (1 : ℝ), EuclideanSpace.single c 1] =
          ![EuclideanSpace.single r (1 : ℝ), EuclideanSpace.single c 1] := rfl
      change (ev2.comp (fderiv ℝ (iteratedFDeriv ℝ 2 u) y)) eq_ = _
      simp [ev2, htail]
    exact h.unique h'
  have hU₁ : ∀ r c, |U' u₁ r c| ≤ M3 := fun r c ↦ by
    dsimp only [U']
    split_ifs
    · simpa using hM3
    · rw [h3eq hu₁ r c]
      calc |iteratedFDeriv ℝ 3 u₁ y
              ![eq_, EuclideanSpace.single r 1, EuclideanSpace.single c 1]|
          ≤ ‖iteratedFDeriv ℝ 3 u₁ y‖ * ∏ k : Fin 3,
              ‖![eq_, EuclideanSpace.single r (1 : ℝ), EuclideanSpace.single c 1] k‖ :=
            (iteratedFDeriv ℝ 3 u₁ y).le_opNorm _
        _ = ‖iteratedFDeriv ℝ 3 u₁ y‖ := by
            simp [eq_, Fin.prod_univ_three, PiLp.norm_single]
        _ ≤ M3 := hu₁3 y hy
  have hU_diff : ∀ r c, |U' u₁ r c - U' u₂ r c| ≤ δ3 := fun r c ↦ by
    dsimp only [U']
    split_ifs
    · simpa using hδ3
    · rw [h3eq hu₁ r c, h3eq hu₂ r c]
      have heq : iteratedFDeriv ℝ 3 u₁ y
              ![eq_, EuclideanSpace.single r 1, EuclideanSpace.single c 1] -
            iteratedFDeriv ℝ 3 u₂ y
              ![eq_, EuclideanSpace.single r 1, EuclideanSpace.single c 1] =
          (iteratedFDeriv ℝ 3 u₁ y - iteratedFDeriv ℝ 3 u₂ y)
            ![eq_, EuclideanSpace.single r 1, EuclideanSpace.single c 1] := rfl
      rw [heq]
      calc |(iteratedFDeriv ℝ 3 u₁ y - iteratedFDeriv ℝ 3 u₂ y)
              ![eq_, EuclideanSpace.single r 1, EuclideanSpace.single c 1]|
          ≤ ‖iteratedFDeriv ℝ 3 u₁ y - iteratedFDeriv ℝ 3 u₂ y‖ * ∏ k : Fin 3,
              ‖![eq_, EuclideanSpace.single r (1 : ℝ), EuclideanSpace.single c 1] k‖ :=
            (iteratedFDeriv ℝ 3 u₁ y - iteratedFDeriv ℝ 3 u₂ y).le_opNorm _
        _ = ‖iteratedFDeriv ℝ 3 u₁ y - iteratedFDeriv ℝ 3 u₂ y‖ := by
            simp [eq_, Fin.prod_univ_three, PiLp.norm_single]
        _ ≤ δ3 := hdiff3 y hy
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, ← Finset.sum_sub_distrib]
  calc |∑ r : Fin n, ∑ c : Fin n,
          (A₁.adjugate r c * U' u₁ c r - A₂.adjugate r c * U' u₂ c r)|
      ≤ ∑ r : Fin n, ∑ c : Fin n,
          |A₁.adjugate r c * U' u₁ c r - A₂.adjugate r c * U' u₂ c r| :=
        (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ _r : Fin n, ∑ _c : Fin n,
          ((Nat.factorial n : ℝ) * (n : ℝ) * M2 ^ (n - 1) * δ2 * M3 +
            (Nat.factorial n : ℝ) * M2 ^ n * δ3) := by
        refine Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun c _ ↦ ?_
        have hsp : A₁.adjugate r c * U' u₁ c r - A₂.adjugate r c * U' u₂ c r =
            (A₁.adjugate r c - A₂.adjugate r c) * U' u₁ c r +
              A₂.adjugate r c * (U' u₁ c r - U' u₂ c r) := by ring
        rw [hsp]
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul]
          exact mul_le_mul (hadj_diff r c) (hU₁ c r) (abs_nonneg _) (by positivity)
        · rw [abs_mul]
          exact mul_le_mul (hadj₂ r c) (hU_diff c r) (abs_nonneg _) (by positivity)
    _ = (n : ℝ) ^ 2 * ((Nat.factorial n : ℝ) * (n : ℝ) * M2 ^ (n - 1) * δ2 * M3 +
          (Nat.factorial n : ℝ) * M2 ^ n * δ3) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- Bounds `‖D⁴(u₁ - u₂)‖_{L^s(S)}` by `n⁴` times the maximum
`‖D²(∂_q ∂_p u₁ - ∂_q ∂_p u₂)‖`. -/
theorem lpNorm_sub_ball_le_sum_iteratedGradient_sb {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {s : ℝ≥0∞} [Fact (1 ≤ s)]
    {S K_S : Set (EuclideanSpace ℝ (Fin n))} (hSm : MeasurableSet S)
    (hKS : IsCompact K_S) (hS_K : S ⊆ K_S) (hKS_Ω : K_S ⊆ Ω)
    {u₁ u₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu₁ : ContDiffOn ℝ 4 u₁ Ω) (hu₂ : ContDiffOn ℝ 4 u₂ Ω)
    {K : ℝ} (_hK : 0 ≤ K)
    (hb : ∀ p q : Fin n,
      lpNorm (iteratedFDeriv ℝ 2 (fun z ↦
        fderiv ℝ (fun w ↦ fderiv ℝ u₁ w (EuclideanSpace.single p 1)) z
          (EuclideanSpace.single q 1) -
        fderiv ℝ (fun w ↦ fderiv ℝ u₂ w (EuclideanSpace.single p 1)) z
          (EuclideanSpace.single q 1)))
        s (volume.restrict S) ≤ K) :
    lpNorm (iteratedFDeriv ℝ 4 (u₁ - u₂)) s (volume.restrict S) ≤
      (n : ℝ) ^ 4 * K := by
  have hS : S ⊆ Ω := hS_K.trans hKS_Ω
  have hu_sub : ContDiffOn ℝ 4 (u₁ - u₂) Ω := hu₁.sub hu₂
  let G : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ := fun p q z ↦
    ‖iteratedFDeriv ℝ 2 (fun z ↦
      fderiv ℝ (fun w ↦ fderiv ℝ u₁ w (EuclideanSpace.single p 1)) z
        (EuclideanSpace.single q 1) -
      fderiv ℝ (fun w ↦ fderiv ℝ u₂ w (EuclideanSpace.single p 1)) z
        (EuclideanSpace.single q 1))
      z‖ * (n : ℝ) ^ 2
  have hcd_diff : ∀ p q : Fin n, ContDiffOn ℝ 2 (fun z ↦
      fderiv ℝ (fun w ↦ fderiv ℝ u₁ w (EuclideanSpace.single p 1)) z
        (EuclideanSpace.single q 1) -
      fderiv ℝ (fun w ↦ fderiv ℝ u₂ w (EuclideanSpace.single p 1)) z
        (EuclideanSpace.single q 1)) Ω := fun p q ↦ by
    let evp := ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single p (1 : ℝ))
    let evq := ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single q (1 : ℝ))
    have hcd1 : ContDiffOn ℝ 2 (fun z ↦
        fderiv ℝ (fun w ↦ fderiv ℝ u₁ w (EuclideanSpace.single p 1)) z
          (EuclideanSpace.single q 1)) Ω :=
      evq.contDiff.comp_contDiffOn
        ((evp.contDiff.comp_contDiffOn
          (hu₁.fderiv_of_isOpen (m := 3) hΩ (by norm_num))).fderiv_of_isOpen (m := 2) hΩ
            (by norm_num))
    have hcd2 : ContDiffOn ℝ 2 (fun z ↦
        fderiv ℝ (fun w ↦ fderiv ℝ u₂ w (EuclideanSpace.single p 1)) z
          (EuclideanSpace.single q 1)) Ω :=
      evq.contDiff.comp_contDiffOn
        ((evp.contDiff.comp_contDiffOn
          (hu₂.fderiv_of_isOpen (m := 3) hΩ (by norm_num))).fderiv_of_isOpen (m := 2) hΩ
            (by norm_num))
    exact hcd1.sub hcd2
  have hG_meas : ∀ p q : Fin n, AEStronglyMeasurable (G p q) (volume.restrict S) := fun p q ↦
    (((ContinuousOn.continuousOn_iteratedFDeriv (hcd_diff p q) hΩ
      (by simp)).mono hS).norm.mul continuousOn_const).aestronglyMeasurable hSm
  have hsub_meas : AEStronglyMeasurable (iteratedFDeriv ℝ 4 (u₁ - u₂)) (volume.restrict S) :=
    ((ContinuousOn.continuousOn_iteratedFDeriv hu_sub hΩ (by simp)).mono hS).aestronglyMeasurable
      hSm
  have hpt : ∀ᵐ x ∂volume.restrict S,
      ‖iteratedFDeriv ℝ 4 (u₁ - u₂) x‖ ≤ ∑ p : Fin n, ∑ q : Fin n, G p q x := by
    refine (ae_restrict_mem hSm).mono fun x hxS ↦ ?_
    have hxΩ : x ∈ Ω := hS hxS
    refine (norm_iteratedFDeriv_four_le_sum hΩ hu_sub hxΩ).trans (Finset.sum_le_sum fun p _ ↦
      Finset.sum_le_sum fun q _ ↦ ?_)
    have hev : (fun z ↦ fderiv ℝ (fun w ↦ fderiv ℝ (u₁ - u₂) w
          (EuclideanSpace.single p 1)) z (EuclideanSpace.single q 1)) =ᶠ[𝓝 x]
        (fun z ↦ fderiv ℝ (fun w ↦ fderiv ℝ u₁ w (EuclideanSpace.single p 1)) z
            (EuclideanSpace.single q 1) -
          fderiv ℝ (fun w ↦ fderiv ℝ u₂ w (EuclideanSpace.single p 1)) z
            (EuclideanSpace.single q 1)) := by
      filter_upwards [hΩ.mem_nhds hxΩ] with z hz
      have hd1 := (((hu₁.fderiv_of_isOpen (m := 3) hΩ (by norm_num)).contDiffAt
        (hΩ.mem_nhds hz)).differentiableAt (by norm_num)).hasFDerivAt
      have hd2 := (((hu₂.fderiv_of_isOpen (m := 3) hΩ (by norm_num)).contDiffAt
        (hΩ.mem_nhds hz)).differentiableAt (by norm_num)).hasFDerivAt
      have hfd12 : fderiv ℝ (u₁ - u₂) =ᶠ[𝓝 z]
          fun w ↦ fderiv ℝ u₁ w - fderiv ℝ u₂ w := by
        filter_upwards [hΩ.mem_nhds hz] with w hw
        have d1 := ((hu₁.contDiffAt (hΩ.mem_nhds hw)).differentiableAt (by norm_num)).hasFDerivAt
        have d2 := ((hu₂.contDiffAt (hΩ.mem_nhds hw)).differentiableAt (by norm_num)).hasFDerivAt
        exact (d1.sub d2).fderiv
      have hsub1 : (fun w ↦ fderiv ℝ (u₁ - u₂) w (EuclideanSpace.single p 1)) =ᶠ[𝓝 z]
          fun w ↦ fderiv ℝ u₁ w (EuclideanSpace.single p 1) -
            fderiv ℝ u₂ w (EuclideanSpace.single p 1) := by
        filter_upwards [hfd12] with w hw
        rw [hw, sub_apply]
      let evp := ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single p (1 : ℝ))
      have dp1 := evp.hasFDerivAt.comp z hd1
      have dp2 := evp.hasFDerivAt.comp z hd2
      have h_sub_ev : (fun w ↦ fderiv ℝ u₁ w (EuclideanSpace.single p 1) -
            fderiv ℝ u₂ w (EuclideanSpace.single p 1)) =
          (evp ∘ fderiv ℝ u₁) - (evp ∘ fderiv ℝ u₂) := rfl
      have hd_eq1 : fderiv ℝ (fun w ↦ fderiv ℝ u₁ w (EuclideanSpace.single p 1)) z =
          evp.comp (fderiv ℝ (fderiv ℝ u₁) z) := dp1.fderiv
      have hd_eq2 : fderiv ℝ (fun w ↦ fderiv ℝ u₂ w (EuclideanSpace.single p 1)) z =
          evp.comp (fderiv ℝ (fderiv ℝ u₂) z) := dp2.fderiv
      rw [hsub1.fderiv_eq, h_sub_ev, (dp1.sub dp2).fderiv, hd_eq1, hd_eq2]
      simp [evp]
    rw [(hev.iteratedFDeriv ℝ 2).self_of_nhds]
  have h1 : eLpNorm (iteratedFDeriv ℝ 4 (u₁ - u₂)) s (volume.restrict S) ≤
      eLpNorm (fun x ↦ ∑ p : Fin n, ∑ q : Fin n, G p q x) s (volume.restrict S) :=
    eLpNorm_mono_ae hsub_meas
      (hpt.mono fun x hx ↦ hx.trans_eq
        (Real.norm_of_nonneg (Finset.sum_nonneg fun p _ ↦ Finset.sum_nonneg fun q _ ↦ by
          dsimp [G]; positivity)).symm)
  have h2 : eLpNorm (fun x ↦ ∑ p : Fin n, ∑ q : Fin n, G p q x) s (volume.restrict S) ≤
      ∑ p : Fin n, ∑ q : Fin n, eLpNorm (G p q) s (volume.restrict S) := by
    have hfun1 : (fun x ↦ ∑ p : Fin n, ∑ q : Fin n, G p q x) =
        ∑ p : Fin n, fun x ↦ ∑ q : Fin n, G p q x := by ext x; simp
    rw [hfun1]
    have houter :
        eLpNorm (∑ p : Fin n, fun x ↦ ∑ q : Fin n, G p q x) s (volume.restrict S) ≤
          ∑ p : Fin n, eLpNorm (fun x ↦ ∑ q : Fin n, G p q x) s (volume.restrict S) :=
      eLpNorm_sum_le Fact.out
    refine houter.trans (Finset.sum_le_sum fun p _ ↦ ?_)
    have hfun2 : (fun x ↦ ∑ q : Fin n, G p q x) = ∑ q : Fin n, G p q := by ext x; simp
    rw [hfun2]
    exact eLpNorm_sum_le (s := Finset.univ) (f := G p) Fact.out
  have hbase_meas : ∀ p q : Fin n, AEStronglyMeasurable (iteratedFDeriv ℝ 2 (fun z ↦
      fderiv ℝ (fun w ↦ fderiv ℝ u₁ w (EuclideanSpace.single p 1)) z
        (EuclideanSpace.single q 1) -
      fderiv ℝ (fun w ↦ fderiv ℝ u₂ w (EuclideanSpace.single p 1)) z
        (EuclideanSpace.single q 1))) (volume.restrict S) := fun p q ↦
    ((ContinuousOn.continuousOn_iteratedFDeriv (hcd_diff p q) hΩ
      (by simp)).mono hS).aestronglyMeasurable hSm
  have hsm : ∀ p q : Fin n, G p q = ((n : ℝ) ^ 2) • fun z ↦
      ‖iteratedFDeriv ℝ 2 (fun z ↦
        fderiv ℝ (fun w ↦ fderiv ℝ u₁ w (EuclideanSpace.single p 1)) z
          (EuclideanSpace.single q 1) -
        fderiv ℝ (fun w ↦ fderiv ℝ u₂ w (EuclideanSpace.single p 1)) z
          (EuclideanSpace.single q 1)) z‖ := fun p q ↦ by
    ext z; simp [G, Pi.smul_apply, smul_eq_mul, mul_comm]
  have h3 : ∀ p q : Fin n,
      (eLpNorm (G p q) s (volume.restrict S)).toReal ≤ K * (n : ℝ) ^ 2 := fun p q ↦ by
    rw [hsm p q, eLpNorm_const_smul, ENNReal.toReal_mul, Real.eNorm_of_nonneg (by positivity),
      ENNReal.toReal_ofReal (by positivity), eLpNorm_norm _ (hbase_meas p q)]
    exact (mul_le_mul_of_nonneg_left (hb p q) (by positivity)).trans_eq (mul_comm _ _)
  have hs_fin : ∀ p q : Fin n, eLpNorm (G p q) s (volume.restrict S) ≠ ⊤ := fun p q ↦ by
    have hcont : ContinuousOn (iteratedFDeriv ℝ 2 (fun z ↦
        fderiv ℝ (fun w ↦ fderiv ℝ u₁ w (EuclideanSpace.single p 1)) z
          (EuclideanSpace.single q 1) -
        fderiv ℝ (fun w ↦ fderiv ℝ u₂ w (EuclideanSpace.single p 1)) z
          (EuclideanSpace.single q 1))) K_S :=
      (ContinuousOn.continuousOn_iteratedFDeriv (hcd_diff p q) hΩ (by simp)).mono hKS_Ω
    have hmem := ContinuousOn.memLp_restrict_of_subset_isCompact (μ := volume) hcont hKS hSm hS_K s
    rw [hsm p q, eLpNorm_const_smul, eLpNorm_norm _ (hbase_meas p q)]
    have hc_ne : ‖(n : ℝ) ^ 2‖ₑ ≠ ⊤ := by simp
    exact ENNReal.mul_ne_top hc_ne hmem.eLpNorm_ne_top
  have hsum_ne_top : ∑ p : Fin n, ∑ q : Fin n, eLpNorm (G p q) s (volume.restrict S) ≠ ⊤ :=
    ENNReal.sum_ne_top.2 fun p _ ↦ ENNReal.sum_ne_top.2 fun q _ ↦ hs_fin p q
  calc lpNorm (iteratedFDeriv ℝ 4 (u₁ - u₂)) s (volume.restrict S)
      ≤ (∑ p : Fin n, ∑ q : Fin n, eLpNorm (G p q) s (volume.restrict S)).toReal :=
        ENNReal.toReal_mono hsum_ne_top (h1.trans h2)
    _ = ∑ p : Fin n, ∑ q : Fin n, (eLpNorm (G p q) s (volume.restrict S)).toReal := by
        rw [ENNReal.toReal_sum fun p _ ↦ ENNReal.sum_ne_top.2 fun q _ ↦ hs_fin p q]
        exact Finset.sum_congr rfl fun p _ ↦ ENNReal.toReal_sum fun q _ ↦ hs_fin p q
    _ ≤ ∑ _p : Fin n, ∑ _q : Fin n, K * (n : ℝ) ^ 2 :=
        Finset.sum_le_sum fun p _ ↦ Finset.sum_le_sum fun q _ ↦ h3 p q
    _ = (n : ℝ) ^ 4 * K := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- Subadditivity of `lpNorm` over a finite measurable cover. -/
theorem lpNorm_le_sum_of_subset_biUnion {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    {ι : Type*} {t : Finset ι} {B : ι → Set (EuclideanSpace ℝ (Fin n))}
    {K : Set (EuclideanSpace ℝ (Fin n))} {s : ℝ≥0∞} [Fact (1 ≤ s)]
    {f : EuclideanSpace ℝ (Fin n) → E}
    (hKm : MeasurableSet K) (hBm : ∀ i ∈ t, MeasurableSet (B i))
    (hcov : K ⊆ ⋃ i ∈ t, B i) (hf_meas : AEStronglyMeasurable f (volume.restrict K))
    (hf_meas_B : ∀ i ∈ t, AEStronglyMeasurable f (volume.restrict (B i)))
    (hfin : ∀ i ∈ t, eLpNorm f s (volume.restrict (B i)) ≠ ⊤) :
    lpNorm f s (volume.restrict K) ≤ ∑ i ∈ t, lpNorm f s (volume.restrict (B i)) := by
  let g : ι → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun i ↦ Set.indicator (B i) (fun x ↦ ‖f x‖)
  have hg_meas : ∀ i ∈ t, AEStronglyMeasurable (g i) (volume.restrict K) := fun i hi ↦
    hf_meas.norm.indicator (hBm i hi)
  have hg_nn : ∀ i (x : EuclideanSpace ℝ (Fin n)), 0 ≤ g i x := fun i x ↦
    Set.indicator_nonneg (fun _ _ ↦ norm_nonneg _) x
  have hpt : ∀ᵐ x ∂volume.restrict K, ‖f x‖ ≤ ∑ i ∈ t, g i x := by
    refine (ae_restrict_mem hKm).mono fun x hxK ↦ ?_
    obtain ⟨i, hi, hxBi⟩ := mem_iUnion₂.1 (hcov hxK)
    have hgi : ‖f x‖ = g i x := by simp [g, hxBi]
    rw [hgi]
    exact Finset.single_le_sum (fun j _ ↦ hg_nn j x) hi
  have h1 : eLpNorm f s (volume.restrict K) ≤
      eLpNorm (fun x ↦ ∑ i ∈ t, g i x) s (volume.restrict K) :=
    eLpNorm_mono_ae hf_meas
      (hpt.mono fun x hx ↦ hx.trans_eq
        (Real.norm_of_nonneg (Finset.sum_nonneg fun i _ ↦ hg_nn i x)).symm)
  have h2 : eLpNorm (fun x ↦ ∑ i ∈ t, g i x) s (volume.restrict K) ≤
      ∑ i ∈ t, eLpNorm (g i) s (volume.restrict K) := by
    have hfun : (fun x ↦ ∑ i ∈ t, g i x) = ∑ i ∈ t, g i := by ext x; simp
    rw [hfun]
    exact eLpNorm_sum_le Fact.out
  have h3 : ∀ i ∈ t, eLpNorm (g i) s (volume.restrict K) ≤
      eLpNorm f s (volume.restrict (B i)) := fun i hi ↦ by
    calc eLpNorm (g i) s (volume.restrict K)
        ≤ eLpNorm (g i) s volume := eLpNorm_mono_measure _ Measure.restrict_le_self
      _ = eLpNorm (fun x ↦ ‖f x‖) s (volume.restrict (B i)) :=
          eLpNorm_indicator_eq_eLpNorm_restrict (hBm i hi).nullMeasurableSet
      _ = eLpNorm f s (volume.restrict (B i)) := eLpNorm_norm f (hf_meas_B i hi)
  have hsum_ne_top : ∑ i ∈ t, eLpNorm f s (volume.restrict (B i)) ≠ ⊤ :=
    ENNReal.sum_ne_top.2 hfin
  calc lpNorm f s (volume.restrict K)
      ≤ (∑ i ∈ t, eLpNorm f s (volume.restrict (B i))).toReal :=
        ENNReal.toReal_mono hsum_ne_top (h1.trans (h2.trans (Finset.sum_le_sum h3)))
    _ = ∑ i ∈ t, lpNorm f s (volume.restrict (B i)) :=
        ENNReal.toReal_sum hfin

/-- Uniform ellipticity of `mongeAmpereCofactor u` derived from `mongeAmpereHessian u` and `g`. -/
theorem uniformlyEllipticOn_cofactor_of_hessian {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {u g : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiffOn ℝ 2 u Ω)
    {lam_H Lam_H c_g C_g : ℝ}
    (hH : UniformlyEllipticOn Ω (mongeAmpereHessian u) lam_H Lam_H)
    (hc_g : 0 < c_g) (hcC : c_g ≤ C_g) (hg : ∀ x ∈ Ω, c_g ≤ g x ∧ g x ≤ C_g)
    (hdet : ∀ x ∈ Ω, mongeAmpereDet u x = g x) :
    UniformlyEllipticOn Ω (mongeAmpereCofactor u) (c_g * Lam_H⁻¹) (C_g * lam_H⁻¹) := by
  have hlam : 0 < lam_H := hH.pos
  have hLam : 0 < Lam_H := lt_of_lt_of_le hlam hH.le
  have hC_g : 0 < C_g := lt_of_lt_of_le hc_g hcC
  have hSymm : ∀ x ∈ Ω, (mongeAmpereHessian u x).IsSymm := fun x hx ↦
    mongeAmpereHessian_isSymm (hu.contDiffAt (hΩ.mem_nhds hx))
  have hinv := uniformlyEllipticOn_inv_of_symm hH hSymm
  rw [uniformlyEllipticOn_iff]
  refine ⟨mul_pos hc_g (inv_pos.2 hLam),
    mul_le_mul hcC (inv_anti₀ hlam hH.le) (by positivity) hC_g.le, fun x hx ↦ ?_⟩
  have hpd : (mongeAmpereHessian u x).PosDef := hH.posDef hx (hSymm x hx)
  have hdet_ne : (mongeAmpereHessian u x).det ≠ 0 := hpd.det_pos.ne'
  have hcof_eq : mongeAmpereCofactor u x = g x • (mongeAmpereHessian u x)⁻¹ := by
    rw [mongeAmpereCofactor_def, adjugate_eq_det_smul_inv hdet_ne,
      det_mongeAmpereHessian, hdet x hx]
  have hgx := hg x hx
  refine ⟨fun ξ ↦ ?_, fun η ξ ↦ ?_⟩
  · have hq_lo := hinv.lower_bound hx ξ
    have hquad : (mongeAmpereCofactor u x).toQuadraticForm' ξ =
        g x * (mongeAmpereHessian u x)⁻¹.toQuadraticForm' ξ := by
      simp only [hcof_eq, Matrix.toQuadraticForm'_apply, Matrix.smul_mulVec, dotProduct_smul,
        smul_eq_mul]
    rw [hquad]
    calc (c_g * Lam_H⁻¹) * ‖ξ‖ ^ 2
        = c_g * (Lam_H⁻¹ * ‖ξ‖ ^ 2) := by ring
      _ ≤ g x * (mongeAmpereHessian u x)⁻¹.toQuadraticForm' ξ :=
          mul_le_mul hgx.1 hq_lo (mul_nonneg (inv_nonneg.2 hLam.le) (sq_nonneg _)) (by linarith)
  · have hup := hinv.upper_bound hx η ξ
    have hmv : dotProduct (WithLp.ofLp η) (mongeAmpereCofactor u x *ᵥ WithLp.ofLp ξ) =
        g x * dotProduct (WithLp.ofLp η) ((mongeAmpereHessian u x)⁻¹ *ᵥ WithLp.ofLp ξ) := by
      simp only [hcof_eq, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    rw [hmv, abs_mul, abs_of_nonneg (le_trans hc_g.le hgx.1)]
    calc g x * |dotProduct (WithLp.ofLp η) ((mongeAmpereHessian u x)⁻¹ *ᵥ WithLp.ofLp ξ)|
        ≤ C_g * (lam_H⁻¹ * ‖η‖ * ‖ξ‖) :=
          mul_le_mul hgx.2 hup (abs_nonneg _) hC_g.le
      _ = C_g * lam_H⁻¹ * ‖η‖ * ‖ξ‖ := by ring

/-- Continuity of `mongeAmpereHessian u` on open `Ω` for `u ∈ C²(Ω)`. -/
theorem continuousOn_mongeAmpereHessian {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiffOn ℝ 2 u Ω) :
    ContinuousOn (mongeAmpereHessian u) Ω := by
  have hu2 : ContinuousOn (fderiv ℝ (fderiv ℝ u)) Ω :=
    (hu.fderiv_of_isOpen (m := 1) hΩ (by norm_num)).continuousOn_fderiv_of_isOpen hΩ le_rfl
  rw [continuousOn_iff_continuous_domRestrict]
  refine continuous_matrix fun i j ↦ ?_
  have hcomp : Continuous (fun x : Ω ↦ ((fderiv ℝ (fderiv ℝ u) x.1)
      (EuclideanSpace.single i 1)) (EuclideanSpace.single j 1)) :=
    ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)).comp
      (ContinuousLinearMap.apply ℝ _ (EuclideanSpace.single i 1))).continuous.comp
        (continuousOn_iff_continuous_domRestrict.1 hu2)
  exact hcomp.congr fun x ↦ (mongeAmpereHessian_apply u x.1 i j).symm

/-- Continuity of `mongeAmpereCofactor u` on open `Ω` for `u ∈ C²(Ω)`. -/
theorem continuousOn_mongeAmpereCofactor {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiffOn ℝ 2 u Ω) :
    ContinuousOn (mongeAmpereCofactor u) Ω := by
  have hhess := continuousOn_mongeAmpereHessian hΩ hu
  have hcof_eq : mongeAmpereCofactor u = fun x ↦ (mongeAmpereHessian u x).adjugate := by
    ext x i j; rw [mongeAmpereCofactor_def]
  rw [hcof_eq]
  exact (Continuous.matrix_adjugate continuous_id).comp_continuousOn hhess

/-- Oscillation estimate for `mongeAmpereCofactor u` entries from `C^{2,θ}` bounds on `u`. -/
theorem mongeAmpereCofactor_abs_sub_le_of_holder {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {M2 K2 : ℝ} {θ : ℝ≥0} (hM2 : 1 ≤ M2)
    (hu2 : ∀ x ∈ Ω, ‖iteratedFDeriv ℝ 2 u x‖ ≤ M2)
    (hhol2 : ∀ x ∈ Ω, ∀ y ∈ Ω,
      ‖iteratedFDeriv ℝ 2 u x - iteratedFDeriv ℝ 2 u y‖ ≤ K2 * dist x y ^ (θ : ℝ))
    {x x₀ : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) (hx₀ : x₀ ∈ Ω) (i j : Fin n) :
    |mongeAmpereCofactor u x i j - mongeAmpereCofactor u x₀ i j| ≤
      (Nat.factorial n : ℝ) * (n : ℝ) * M2 ^ (n - 1) * (K2 * dist x x₀ ^ (θ : ℝ)) := by
  rw [mongeAmpereCofactor_def, mongeAmpereCofactor_def]
  have hA : ∀ z ∈ Ω, ∀ r c : Fin n, |mongeAmpereHessian u z r c| ≤ M2 :=
    fun z hz r c ↦ by
      rw [mongeAmpereHessian_apply]
      have heq : fderiv ℝ (fderiv ℝ u) z
            (EuclideanSpace.single r 1) (EuclideanSpace.single c 1) =
          iteratedFDeriv ℝ 2 u z ![EuclideanSpace.single r 1, EuclideanSpace.single c 1] := by
        simp [iteratedFDeriv_two_apply]
      rw [heq]
      calc |iteratedFDeriv ℝ 2 u z ![EuclideanSpace.single r 1, EuclideanSpace.single c 1]|
          ≤ ‖iteratedFDeriv ℝ 2 u z‖ * ∏ k : Fin 2,
              ‖![EuclideanSpace.single r (1 : ℝ), EuclideanSpace.single c 1] k‖ :=
            (iteratedFDeriv ℝ 2 u z).le_opNorm _
        _ = ‖iteratedFDeriv ℝ 2 u z‖ := by simp [Fin.prod_univ_two, PiLp.norm_single]
        _ ≤ M2 := hu2 z hz
  have hdiff : ∀ r c : Fin n,
      |mongeAmpereHessian u x r c - mongeAmpereHessian u x₀ r c| ≤
        K2 * dist x x₀ ^ (θ : ℝ) := fun r c ↦ by
    rw [mongeAmpereHessian_apply, mongeAmpereHessian_apply]
    have heq :
        fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single r 1) (EuclideanSpace.single c 1) -
          fderiv ℝ (fderiv ℝ u) x₀ (EuclideanSpace.single r 1) (EuclideanSpace.single c 1) =
        (iteratedFDeriv ℝ 2 u x - iteratedFDeriv ℝ 2 u x₀)
          ![EuclideanSpace.single r 1, EuclideanSpace.single c 1] := by
      simp [iteratedFDeriv_two_apply]
    rw [heq]
    calc |(iteratedFDeriv ℝ 2 u x - iteratedFDeriv ℝ 2 u x₀)
            ![EuclideanSpace.single r 1, EuclideanSpace.single c 1]|
        ≤ ‖iteratedFDeriv ℝ 2 u x - iteratedFDeriv ℝ 2 u x₀‖ * ∏ k : Fin 2,
            ‖![EuclideanSpace.single r (1 : ℝ), EuclideanSpace.single c 1] k‖ :=
          (iteratedFDeriv ℝ 2 u x - iteratedFDeriv ℝ 2 u x₀).le_opNorm _
      _ = ‖iteratedFDeriv ℝ 2 u x - iteratedFDeriv ℝ 2 u x₀‖ := by
          simp [Fin.prod_univ_two, PiLp.norm_single]
      _ ≤ K2 * dist x x₀ ^ (θ : ℝ) := hhol2 x hx x₀ hx₀
  have hδ_nn : 0 ≤ K2 * dist x x₀ ^ (θ : ℝ) :=
    (abs_nonneg _).trans (hdiff ⟨0, Fin.pos i⟩ ⟨0, Fin.pos i⟩)
  exact abs_sub_adjugate_le hM2 hδ_nn (hA x hx) (hA x₀ hx₀) hdiff i j

/-- `L^s` bound on a ball by `C * |B(x₀, R)|^{1/s}` for a pointwise-bounded function. -/
theorem lpNorm_const_le_of_measure_ball {n : ℕ}
    {s : ℝ≥0∞} (hs : 1 ≤ s) (_hs_top : s ≠ ⊤)
    {x₀ : EuclideanSpace ℝ (Fin n)} {R C : ℝ} (hC : 0 ≤ C)
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_meas : AEStronglyMeasurable f (volume.restrict (ball x₀ R)))
    (hf_bnd : ∀ z ∈ ball x₀ R, |f z| ≤ C) :
    lpNorm f s (volume.restrict (ball x₀ R)) ≤
      C * (volume.real (ball x₀ R)) ^ (s.toReal)⁻¹ := by
  have hs0 : s ≠ 0 := (zero_lt_one.trans_le hs).ne'
  have hae : ∀ᵐ z ∂volume.restrict (ball x₀ R), ‖f z‖ ≤ C :=
    (ae_restrict_mem measurableSet_ball).mono fun z hz ↦ by
      simpa [Real.norm_eq_abs] using hf_bnd z hz
  have h1 : eLpNorm f s (volume.restrict (ball x₀ R)) ≤
      ENNReal.ofReal C * (volume (ball x₀ R)) ^ s.toReal⁻¹ := by
    refine (eLpNorm_le_of_ae_bound hf_meas hae).trans_eq ?_
    rw [Measure.restrict_apply_univ, mul_comm]
  have hvol_top : volume (ball x₀ R) ≠ ⊤ := measure_ball_lt_top.ne
  have h2 : (ENNReal.ofReal C * (volume (ball x₀ R)) ^ s.toReal⁻¹).toReal =
      C * (volume.real (ball x₀ R)) ^ (s.toReal)⁻¹ := by
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC, ← ENNReal.toReal_rpow]
    rfl
  exact (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by positivity) hvol_top)) h1).trans_eq h2

end InteriorHelpers

end TauCeti.PDE

end
