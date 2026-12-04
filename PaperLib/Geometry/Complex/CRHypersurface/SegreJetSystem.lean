/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.CRHypersurface.SegreCurvature
public import PaperLib.Geometry.CRHypersurface.SegreLevi

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Maximally-Real Uniqueness and the Segre 1-Jet PDE System

This module develops two foundational bridges between the complexified graphing geometry of a
Levi-nondegenerate real-analytic CR hypersurface `Γ_{n, Θ}(U₀)` at `0` and its 2-jet Segre PDE
system in 1-jet coordinates `(z, (w, p))`:

1. **Maximally-real holomorphic uniqueness** (`eventuallyEq_zero_of_graphedHypersurfaceTBar`): any
   holomorphic map `H` at `0 ∈ (Fin n → ℂ) × (Fin (n + 1) → ℂ)` vanishing at `conjTBar n q` for all
   `q ∈ graphedHypersurfaceTBar n Θ U₀` near `0` vanishes on a full complex neighborhood of `0`.
2. **Segre 1-jet local biholomorphism and cofactor intertwining**
   (`exists_segreJetOpenPartialHomeomorph`, `segreCofactorDerivCn1_eq_jetPartialP`,
   `jetTotalDerivZ_comm_of_segreJet`): at any Segre–Levi nondegenerate origin, the 1-jet map
   `segreJetMap n Θ (z, t̲) = (z, (Θ(z, t̲), ∂_z Θ(z, t̲)))` is a local biholomorphism intertwining
   `PaperLib.Geometry.CRHypersurface.segreCofactorDerivCn1 n Θ l` with the coordinate derivative
   `∂_{p_l}` (`jetPartialP l`)
   and transporting mixed `z`-partial symmetry into total-derivative integrability
   `D_{z_c} (Φ a b) = D_{z_b} (Φ a c)`.

## Main definitions

* `PaperLib.Geometry.Complex.CRHypersurface.segreJetMap`: the holomorphic 1-jet map
  `(z, t̲) ↦ (z, (Θ(z, t̲), fun k ↦ ∂_{z_k} Θ(z, t̲)))`.
* `PaperLib.Geometry.Complex.CRHypersurface.jetPartialP`: coordinate partial derivative along `p_l`
  on `(Fin n → ℂ) × ℂ × (Fin n → ℂ)`.
* `PaperLib.Geometry.Complex.CRHypersurface.jetTotalDerivZ`: total `z_c`-derivative operator
  `∂_{z_c} + p_c ∂_w + ∑ m, Φ c m ∂_{p_m}` on `(Fin n → ℂ) × ℂ × (Fin n → ℂ)`.

## Main results

* `PaperLib.Geometry.Complex.CRHypersurface.eventuallyEq_zero_of_graphedHypersurfaceTBar`:
  identity
  principle for holomorphic functions vanishing along
  `conjTBar n '' graphedHypersurfaceTBar n Θ U₀`.
* `PaperLib.Geometry.Complex.CRHypersurface.exists_segreJetOpenPartialHomeomorph`: local
  biholomorphic invertibility of `segreJetMap n Θ` at `0` under `IsLeviNondegenerateCn1At`.
* `PaperLib.Geometry.Complex.CRHypersurface.segreCofactorDerivCn1_eq_jetPartialP`: intertwining of
  `segreCofactorDerivCn1` with `jetPartialP`.
* `PaperLib.Geometry.Complex.CRHypersurface.jetTotalDerivZ_comm_of_segreJet`: integrability
  `D_{z_c} (Φ a b) = D_{z_b} (Φ a c)` of the Segre 2-jet system.

## References

* É. Cartan, *Sur la géométrie pseudo-conforme des hypersurfaces de l'espace de deux variables
  complexes*, Ann. Mat. Pura Appl. (4) 11 (1932), 17–90.
* M. Hachtroudi, *Les espaces d'éléments à connexion projective normale*, Hermann, Paris (1937).
* J. Merker, *Lie symmetries and CR geometry*, J. Math. Sci. (N.Y.) 154 (2008), 817–922.
-/

public section

open Complex Filter Function Matrix Metric Set Topology

namespace PaperLib.Geometry.Complex.CRHypersurface

/-! ### Part 1: Maximally-Real Uniqueness on `conjTBar '' graphedHypersurfaceTBar` -/

section MaximallyRealUniqueness

private abbrev RealParamIdx (n : ℕ) := (Fin n ⊕ Fin n) ⊕ Unit

/-- **Maximally-real holomorphic identity theorem along a complexified CR graph.**
Let `U₀ ⊆ (Fin n → ℂ) × ℂ` be open with `0 ∈ graphedHypersurfaceTBar n Θ U₀`, where `Θ` is
complex-analytic and satisfies `IsRealGraphingFunCn1At` at `0`. If a complex-analytic map
`H : (Fin n → ℂ) × (Fin (n + 1) → ℂ) → E` at `0` vanishes at `conjTBar n q` for all
`q ∈ graphedHypersurfaceTBar n Θ U₀` near `0`, then `H =ᶠ[𝓝 0] 0`. -/
theorem eventuallyEq_zero_of_graphedHypersurfaceTBar {n : ℕ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {U₀ : Set ((Fin n → ℂ) × ℂ)} {Θ : (Fin n → ℂ) × (Fin (n + 1) → ℂ) → ℂ}
    {H : (Fin n → ℂ) × (Fin (n + 1) → ℂ) → E}
    (hU₀ : IsOpen U₀) (h0 : (0 : (Fin n → ℂ) × ℂ) ∈ TauCeti.graphedHypersurfaceTBar n Θ U₀)
    (hΘ : AnalyticAt ℂ Θ 0) (hreal : TauCeti.IsRealGraphingFunCn1At n Θ 0)
    (hH : AnalyticAt ℂ H 0)
    (hvan : ∀ᶠ q : (Fin n → ℂ) × ℂ in 𝓝 0,
      q ∈ TauCeti.graphedHypersurfaceTBar n Θ U₀ → H (TauCeti.conjTBar n q) = 0) :
    H =ᶠ[𝓝 0] 0 := by
  let _ : FiniteDimensional ℝ ((Fin n → ℂ) × ℂ) :=
    FiniteDimensional.trans ℝ ℂ ((Fin n → ℂ) × ℂ)
  have hΘ0 : Θ 0 = 0 := by
    have hp := (TauCeti.mem_graphedHypersurfaceTBar_iff.mp h0).2
    rwa [TauCeti.conjTBar_zero, eq_comm] at hp
  set u : ℂ := TauCeti.partialDerivTBarCn1 (Fin.last n) Θ 0
  have hu_norm : ‖u‖ = 1 := by
    simpa [u, TauCeti.conjTBar_zero] using
      TauCeti.norm_partialDerivTBarCn1_last_eq_one h0
        (by simpa [TauCeti.conjTBar_zero] using hΘ)
        (by simpa [TauCeti.conjTBar_zero] using hreal)
  have hu_unit : u * star u = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu_norm]
    norm_num
  let c₀ : ℂ := @ite _ (u = 1) (Classical.propDecidable _) (-Complex.I) (1 - star u)
  have hc₀_ne : c₀ ≠ 0 := by
    dsimp [c₀]; split_ifs with h1
    · exact neg_ne_zero.mpr Complex.I_ne_zero
    · intro h0c
      have hst : star u = 1 := (sub_eq_zero.mp h0c).symm
      exact h1 (by simpa using congr_arg star hst)
  have hc₀_mul : c₀ * u = -star c₀ := by
    dsimp only [c₀]; split_ifs with h1
    · rw [h1]; simp
    · rw [sub_mul, one_mul, mul_comm (star u) u, hu_unit, star_sub, star_one, star_star, neg_sub]
  -- Step 1: Real defining function `ρ_gr` whose zero set near `0` lies in `Γ_{n, Θ}(U₀)`.
  let κR : ((Fin n → ℂ) × ℂ) →L[ℝ] ((Fin n → ℂ) × (Fin (n + 1) → ℂ)) :=
    LinearMap.toContinuousLinearMap
      { toFun := TauCeti.conjTBar n
        map_add' := TauCeti.conjTBar_add n
        map_smul' := fun r q ↦ Prod.ext rfl (funext fun μ ↦ Fin.lastCases
          (by simp [Complex.real_smul, star_mul'])
          (fun _ ↦ by simp [Complex.real_smul, star_mul']) μ) }
  have hκR_apply : ∀ q, κR q = TauCeti.conjTBar n q := fun _ ↦ rfl
  let σ : (Fin n → ℂ) × ℂ → (Fin n → ℂ) × ℂ := fun q ↦ (q.1, Θ (κR q))
  have hσ_0 : σ 0 = 0 := by simp [σ, map_zero, hΘ0]
  have hσ_an : AnalyticAt ℝ σ 0 :=
    analyticAt_fst.prod (hΘ.restrictScalars.comp_of_eq (κR.analyticAt 0) (map_zero κR))
  let L₀ : ((Fin n → ℂ) × ℂ) →L[ℝ] ((Fin n → ℂ) × ℂ) :=
    (ContinuousLinearMap.fst ℝ (Fin n → ℂ) ℂ).prod (((fderiv ℂ Θ 0).restrictScalars ℝ).comp κR)
  have hd_σ : HasFDerivAt σ L₀ 0 := by
    have h1 : HasFDerivAt Θ ((fderiv ℂ Θ 0).restrictScalars ℝ) (κR 0) := by
      rw [map_zero]; exact hΘ.differentiableAt.hasFDerivAt.restrictScalars ℝ
    exact (ContinuousLinearMap.fst ℝ (Fin n → ℂ) ℂ).hasFDerivAt.prodMk (h1.comp 0 κR.hasFDerivAt)
  have hσσ_ev : (σ ∘ σ) =ᶠ[𝓝 0] id := by
    have ht : Tendsto (TauCeti.conjTBar n) (𝓝 0) (𝓝 0) := by
      simpa [TauCeti.conjTBar_zero] using (TauCeti.continuous_conjTBar n).tendsto 0
    filter_upwards [ht.eventually (TauCeti.isRealGraphingFunCn1At_iff.mp hreal)] with q hq
    have harg : ((fun j ↦ star ((TauCeti.conjTBar n q).2 (Fin.castSucc j)),
        fun μ ↦ star (Fin.snoc (α := fun _ ↦ ℂ) (TauCeti.conjTBar n q).1
          (Θ (TauCeti.conjTBar n q)) μ)) : (Fin n → ℂ) × (Fin (n + 1) → ℂ)) =
        TauCeti.conjTBar n (σ q) :=
      Prod.ext (funext fun _ ↦ by simp [σ, hκR_apply])
        (funext fun μ ↦ Fin.lastCases (by simp [σ, hκR_apply])
          (fun _ ↦ by simp [σ, hκR_apply]) μ)
    rw [TauCeti.conjGraphingFunCn1_def, harg, TauCeti.conjTBar_snd_last] at hq
    exact Prod.ext rfl (star_inj.mp hq)
  have hL₀_sq : L₀.comp L₀ = ContinuousLinearMap.id ℝ ((Fin n → ℂ) × ℂ) := by
    have hd_σ' : HasFDerivAt σ L₀ (σ 0) := hσ_0.symm ▸ hd_σ
    exact (hd_σ'.comp 0 hd_σ).unique ((hasFDerivAt_id 0).congr_of_eventuallyEq hσσ_ev)
  have hL₀_snd : ∀ δ : ℂ, L₀ (0, δ) = (0, u * star δ) := fun δ ↦ by
    have hκ_δ : κR (0, δ) = star δ • TauCeti.dirTBarCn1 (Fin.last n) := by
      rw [hκR_apply]
      exact Prod.ext (funext fun _ ↦ by simp [TauCeti.dirTBarCn1_def])
        (funext fun μ ↦ Fin.lastCases (by simp [TauCeti.dirTBarCn1_def])
          (fun j ↦ by simp [TauCeti.dirTBarCn1_def]) μ)
    change ((0 : Fin n → ℂ), fderiv ℂ Θ 0 (κR (0, δ))) = (0, u * star δ)
    rw [hκ_δ, map_smul, smul_eq_mul, mul_comm]
    rfl
  let Ψ_σ : (Fin n → ℂ) × ℂ → (Fin n → ℂ) × ℂ := fun q ↦ q + L₀ (σ q)
  have hΨ_σ_an : AnalyticAt ℝ Ψ_σ 0 := analyticAt_id.add ((L₀.analyticAt (σ 0)).comp hσ_an)
  let twoEquiv : ((Fin n → ℂ) × ℂ) ≃L[ℝ] ((Fin n → ℂ) × ℂ) :=
    Units.mk0 (2 : ℝ) two_ne_zero • ContinuousLinearEquiv.refl ℝ ((Fin n → ℂ) × ℂ)
  have hfd_Ψ_σ : fderiv ℝ Ψ_σ 0 = (twoEquiv : ((Fin n → ℂ) × ℂ) →L[ℝ] ((Fin n → ℂ) × ℂ)) := by
    have hd : HasFDerivAt (𝕜 := ℝ) Ψ_σ _ 0 :=
      ((hasFDerivAt_id 0).add (L₀.hasFDerivAt.comp 0 hd_σ)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)
    rw [hd.fderiv, hL₀_sq]
    ext v <;> simp [twoEquiv, two_smul]
  obtain ⟨eσ, heσ_coe, h0_eσ_src, _, _, _⟩ :=
    hΨ_σ_an.exists_openPartialHomeomorph hfd_Ψ_σ univ_mem
  let ρ_gr : (Fin n → ℂ) × ℂ → ℝ := fun q ↦ (c₀ * (q.2 - Θ (κR q))).re
  have hρ_imp_mem : ∀ᶠ q : (Fin n → ℂ) × ℂ in 𝓝 0,
      ρ_gr q = 0 → q ∈ TauCeti.graphedHypersurfaceTBar n Θ U₀ := by
    have hσ0_src : σ 0 ∈ eσ.source := hσ_0.symm ▸ h0_eσ_src
    filter_upwards [hU₀.mem_nhds h0.1, eσ.open_source.mem_nhds h0_eσ_src,
      hσ_an.continuousAt.preimage_mem_nhds (eσ.open_source.mem_nhds hσ0_src), hσσ_ev]
      with q hqU hq_src hσq_src hσσq hρ0
    refine ⟨hqU, ?_⟩
    set δ : ℂ := q.2 - Θ (κR q)
    have hq_sub : q - σ q = (0, δ) := Prod.ext (sub_self q.1) rfl
    have hdiff : Ψ_σ q - Ψ_σ (σ q) = (0, δ - u * star δ) := by
      have h1 : Ψ_σ q - Ψ_σ (σ q) = (q - σ q) - L₀ (q - σ q) := by
        dsimp [Ψ_σ]; rw [Function.comp_apply] at hσσq; rw [hσσq, map_sub]; abel
      rw [h1, hq_sub, hL₀_snd]
      exact Prod.ext (sub_zero 0) rfl
    have hc_prod : c₀ * (δ - u * star δ) = 2 * (ρ_gr q : ℂ) := by
      have hre2 : c₀ * δ + star (c₀ * δ) = 2 * ((c₀ * δ).re : ℂ) := by
        rw [Complex.star_def, Complex.add_conj]; push_cast; ring
      have hlin : c₀ * (δ - u * star δ) = c₀ * δ + star (c₀ * δ) := by
        rw [star_mul']; linear_combination -(hc₀_mul * star δ)
      exact hlin.trans hre2
    rw [hρ0, Complex.ofReal_zero, mul_zero] at hc_prod
    have hδ0 : δ - u * star δ = 0 := (mul_eq_zero.mp hc_prod).resolve_left hc₀_ne
    have heq : eσ q = eσ (σ q) := by
      rw [heσ_coe]; exact sub_eq_zero.mp (hdiff.trans (by rw [hδ0]; rfl))
    exact (Prod.ext_iff.mp (eσ.injOn hq_src hσq_src heq)).2
  -- Step 2: Real-analytic graph parametrization `φ` and its complexification.
  let embR : ((RealParamIdx n → ℝ) × ℝ) →L[ℝ] ((Fin n → ℂ) × ℂ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun p ↦
          (fun j ↦ (p.1 (Sum.inl (Sum.inl j)) : ℂ) +
              (p.1 (Sum.inl (Sum.inr j)) : ℂ) * Complex.I,
            star c₀ * ((p.2 : ℂ) + Complex.I * (p.1 (Sum.inr ()) : ℂ)))
        map_add' := fun p q ↦ Prod.ext (funext fun j ↦ by simp; ring) (by simp; ring)
        map_smul' := fun r p ↦ Prod.ext
          (funext fun j ↦ by simp [Complex.real_smul]; ring)
          (by simp [Complex.real_smul]; ring) }
  let R : (RealParamIdx n → ℝ) × ℝ → ℝ := fun p ↦ ρ_gr (embR p)
  have hρ_an : AnalyticAt ℝ ρ_gr 0 := by
    have hc_an : AnalyticAt ℝ (fun q : (Fin n → ℂ) × ℂ ↦ c₀ * (q.2 - Θ (κR q))) 0 :=
      analyticAt_const.mul
        (analyticAt_snd.sub (hΘ.restrictScalars.comp_of_eq (κR.analyticAt 0) (map_zero κR)))
    exact (Complex.reCLM.analyticAt _).comp hc_an
  have hR_an : AnalyticAt ℝ R (0, 0) :=
    hρ_an.comp_of_eq (embR.analyticAt (0, 0)) (map_zero embR)
  have hR_0 : R (0, 0) = 0 := by
    change ρ_gr (embR 0) = 0
    rw [map_zero]
    simp [ρ_gr, map_zero, hΘ0]
  have hR_deriv : deriv (fun t : ℝ ↦ R (0, t)) 0 ≠ 0 := by
    let γt : ℝ →L[ℝ] (RealParamIdx n → ℝ) × ℝ :=
      (0 : ℝ →L[ℝ] RealParamIdx n → ℝ).prod (ContinuousLinearMap.id ℝ ℝ)
    have hρ_fd : HasFDerivAt ρ_gr
        (Complex.reCLM.comp ((ContinuousLinearMap.mulLeftRight ℝ ℂ c₀ 1).comp
          ((ContinuousLinearMap.snd ℝ (Fin n → ℂ) ℂ).comp
            (ContinuousLinearMap.id ℝ ((Fin n → ℂ) × ℂ) - L₀)))) 0 := by
      have hd1 : HasFDerivAt (fun q ↦ (q - σ q).2)
          ((ContinuousLinearMap.snd ℝ (Fin n → ℂ) ℂ).comp
            (ContinuousLinearMap.id ℝ ((Fin n → ℂ) × ℂ) - L₀)) 0 :=
        (ContinuousLinearMap.snd ℝ (Fin n → ℂ) ℂ).hasFDerivAt.comp 0
          ((hasFDerivAt_id (𝕜 := ℝ) 0).sub hd_σ)
      have hd2 := (ContinuousLinearMap.mulLeftRight ℝ ℂ c₀ 1).hasFDerivAt.comp 0 hd1
      exact (Complex.reCLM.hasFDerivAt.comp 0 hd2).congr_of_eventuallyEq
        (Eventually.of_forall fun q ↦ by simp [ρ_gr, σ])
    have hd_all : HasFDerivAt (fun t : ℝ ↦ R (0, t))
        ((Complex.reCLM.comp ((ContinuousLinearMap.mulLeftRight ℝ ℂ c₀ 1).comp
          ((ContinuousLinearMap.snd ℝ (Fin n → ℂ) ℂ).comp
            (ContinuousLinearMap.id ℝ ((Fin n → ℂ) × ℂ) - L₀)))).comp
          (embR.toContinuousLinearMap.comp γt)) 0 := by
      have h0_pt : (embR.toContinuousLinearMap.comp γt) 0 = 0 := by rw [map_zero]
      have h1 := (h0_pt.symm ▸ hρ_fd).comp 0
        ((embR.toContinuousLinearMap.comp γt).hasFDerivAt (x := 0))
      exact h1.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    rw [hd_all.hasDerivAt.deriv]
    have hemb01 : embR (γt 1) = (0, star c₀) :=
      Prod.ext (funext fun _ ↦ by simp [embR, γt]) (by simp [embR, γt])
    change (c₀ * (embR (γt 1) - L₀ (embR (γt 1))).2 * 1).re ≠ 0
    rw [hemb01, hL₀_snd, star_star, mul_one]
    have hval : c₀ * ((0, star c₀) - ((0 : Fin n → ℂ), u * c₀)).2 = 2 * (c₀ * star c₀) := by
      change c₀ * (star c₀ - u * c₀) = 2 * (c₀ * star c₀)
      linear_combination -(hc₀_mul * c₀)
    rw [hval, Complex.star_def, Complex.mul_conj]
    have hpos : 0 < Complex.normSq c₀ := Complex.normSq_pos.mpr hc₀_ne
    simp only [Complex.mul_re, Complex.re_ofNat, Complex.ofReal_re, Complex.im_ofNat,
      Complex.ofReal_im, mul_zero, sub_zero]
    linarith
  obtain ⟨φ, hφ_an_raw, hφ_0_raw, hR_gr_raw, _⟩ :=
    hR_an.exists_analyticAt_eventually_eq_zero_iff hR_0 hR_deriv
  have hφ_an : AnalyticAt ℝ φ 0 := hφ_an_raw
  have hφ_0 : φ 0 = 0 := hφ_0_raw
  have hR_gr : ∀ᶠ x : RealParamIdx n → ℝ in 𝓝 0, R (x, φ x) = 0 := hR_gr_raw
  obtain ⟨r_φ, hr_φ, Φ, hΦ_ball, hΦ_real, _⟩ := hφ_an.exists_complexification
  have h0_c : (fun _ : RealParamIdx n ↦ ((0 : ℝ) : ℂ)) = 0 := by ext; simp
  have hΦ_an0 : AnalyticAt ℂ Φ 0 := by
    rw [← h0_c]; exact hΦ_ball _ (mem_ball_self hr_φ)
  have hΦ_0 : Φ 0 = 0 := by
    have h := hΦ_real 0 (mem_ball_self hr_φ)
    have h0' : (fun i : RealParamIdx n ↦ ((0 : RealParamIdx n → ℝ) i : ℂ)) = 0 := h0_c
    rw [h0', hφ_0, Complex.ofReal_zero] at h
    exact h
  -- Step 3: Holomorphic lift `Ψ_C` of `x ↦ conjTBar n (embR (x, φ x))` is invertible at `0`.
  let projRP (i : RealParamIdx n) : (RealParamIdx n → ℂ) →L[ℂ] ℂ :=
    ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : RealParamIdx n ↦ ℂ) i
  let Ψ_C : (RealParamIdx n → ℂ) → (Fin n → ℂ) × (Fin (n + 1) → ℂ) := fun ζ ↦
    (fun j ↦ ζ (Sum.inl (Sum.inl j)) + Complex.I * ζ (Sum.inl (Sum.inr j)),
      Fin.snoc
        (fun j ↦ ζ (Sum.inl (Sum.inl j)) - Complex.I * ζ (Sum.inl (Sum.inr j)))
        (c₀ * (Φ ζ - Complex.I * ζ (Sum.inr ()))))
  have hΨ_C_0 : Ψ_C 0 = 0 := by
    refine Prod.ext (funext fun _ ↦ by simp [Ψ_C])
      (funext fun μ ↦ Fin.lastCases (by simp [Ψ_C, hΦ_0]) (fun _ ↦ by simp [Ψ_C]) μ)
  have hΨ_C_an : AnalyticAt ℂ Ψ_C 0 := by
    refine (AnalyticAt.pi fun j ↦ ?_).prod (AnalyticAt.pi fun μ ↦ Fin.lastCases ?_ (fun j ↦ ?_) μ)
    · exact ((projRP (Sum.inl (Sum.inl j))).analyticAt 0).add
        (analyticAt_const.mul ((projRP (Sum.inl (Sum.inr j))).analyticAt 0))
    · have hlast : (fun ζ : RealParamIdx n → ℂ ↦ (Ψ_C ζ).2 (Fin.last n)) =
          fun ζ ↦ c₀ * (Φ ζ - Complex.I * ζ (Sum.inr ())) := by
        ext ζ; dsimp only [Ψ_C]; exact Fin.snoc_last _ _
      rw [hlast]
      exact analyticAt_const.mul
        (hΦ_an0.sub (analyticAt_const.mul ((projRP (Sum.inr ())).analyticAt 0)))
    · have hcs : (fun ζ : RealParamIdx n → ℂ ↦ (Ψ_C ζ).2 (Fin.castSucc j)) =
          fun ζ ↦ ζ (Sum.inl (Sum.inl j)) - Complex.I * ζ (Sum.inl (Sum.inr j)) := by
        ext ζ; dsimp only [Ψ_C]; exact Fin.snoc_castSucc _ _ j
      rw [hcs]
      exact ((projRP (Sum.inl (Sum.inl j))).analyticAt 0).sub
        (analyticAt_const.mul ((projRP (Sum.inl (Sum.inr j))).analyticAt 0))
  let e_lastC : RealParamIdx n → ℂ := Pi.single (Sum.inr ()) 1
  let e_lastR : RealParamIdx n → ℝ := Pi.single (Sum.inr ()) 1
  have him_LΦ : (fderiv ℂ Φ 0 e_lastC).im = 0 := by
    have hev_s : (fun s : ℝ ↦ Φ ((s : ℂ) • e_lastC)) =ᶠ[𝓝 0]
        fun s : ℝ ↦ (φ (s • e_lastR) : ℂ) := by
      have hlim : Tendsto (fun s : ℝ ↦ s • e_lastR) (𝓝 0) (𝓝 0) := by
        have hc : ContinuousAt (fun s : ℝ ↦ s • e_lastR) 0 :=
          continuousAt_id.smul continuousAt_const
        simpa using hc.tendsto
      filter_upwards [hlim.eventually (Metric.ball_mem_nhds 0 hr_φ)] with s hs
      have harg : ((s : ℂ) • e_lastC) = fun i ↦ (((s • e_lastR) i : ℝ) : ℂ) := by
        ext i; simp [e_lastC, e_lastR, Pi.single_apply, apply_ite Complex.ofReal]
      rw [harg, hΦ_real _ hs]
    have hd_l : HasDerivAt (fun s : ℝ ↦ Φ ((s : ℂ) • e_lastC)) (fderiv ℂ Φ 0 e_lastC) 0 := by
      have hlin : HasDerivAt (fun s : ℝ ↦ (s : ℂ) • e_lastC) e_lastC 0 := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := 0)).smul_const e_lastC
      have h0s : ((0 : ℝ) : ℂ) • e_lastC = 0 := by simp
      have hΦ0' : HasFDerivAt Φ ((fderiv ℂ Φ 0).restrictScalars ℝ)
          (((0 : ℝ) : ℂ) • e_lastC) := by
        rw [h0s]; exact hΦ_an0.differentiableAt.hasFDerivAt.restrictScalars ℝ
      exact (hΦ0'.comp_hasDerivAt 0 hlin).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    have hd_r : HasDerivAt (fun s : ℝ ↦ (φ (s • e_lastR) : ℂ))
        ((fderiv ℝ φ 0 e_lastR : ℝ) : ℂ) 0 := by
      have hlin : HasDerivAt (fun s : ℝ ↦ s • e_lastR) e_lastR 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const e_lastR
      have h0s : (0 : ℝ) • e_lastR = 0 := by simp
      have hφ0' : HasFDerivAt φ (fderiv ℝ φ 0) ((0 : ℝ) • e_lastR) := by
        rw [h0s]; exact hφ_an.differentiableAt.hasFDerivAt
      have h1 : HasDerivAt (fun s : ℝ ↦ φ (s • e_lastR)) (fderiv ℝ φ 0 e_lastR) 0 :=
        (hφ0'.comp_hasDerivAt 0 hlin).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
      exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 h1).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)
    have heq := hd_l.unique (hd_r.congr_of_eventuallyEq hev_s)
    rw [heq]; simp
  let L_Φ : (RealParamIdx n → ℂ) →L[ℂ] ℂ := fderiv ℂ Φ 0
  let a_s : ℂ := L_Φ e_lastC - Complex.I
  have ha_s_ne : a_s ≠ 0 := fun h0a ↦ by
    have him := congr_arg Complex.im h0a
    simp [a_s, L_Φ, him_LΦ] at him
  let baseVec : (Fin n → ℂ) × (Fin (n + 1) → ℂ) → (RealParamIdx n → ℂ) := fun y i ↦
    match i with
    | Sum.inl (Sum.inl j) => (y.1 j + y.2 (Fin.castSucc j)) / 2
    | Sum.inl (Sum.inr j) => (y.1 j - y.2 (Fin.castSucc j)) / (2 * Complex.I)
    | Sum.inr () => 0
  let L_Ψ : (RealParamIdx n → ℂ) ≃L[ℂ] ((Fin n → ℂ) × (Fin (n + 1) → ℂ)) :=
    LinearEquiv.toContinuousLinearEquiv
      { toFun := fun ζ ↦
          (fun j ↦ ζ (Sum.inl (Sum.inl j)) + Complex.I * ζ (Sum.inl (Sum.inr j)),
            Fin.snoc (fun j ↦ ζ (Sum.inl (Sum.inl j)) - Complex.I * ζ (Sum.inl (Sum.inr j)))
              (c₀ * (L_Φ ζ - Complex.I * ζ (Sum.inr ()))))
        map_add' := fun x y ↦ Prod.ext (funext fun _ ↦ by simp; ring)
          (funext fun μ ↦ Fin.lastCases (by simp [map_add]; ring) (fun _ ↦ by simp; ring) μ)
        map_smul' := fun r x ↦ Prod.ext (funext fun _ ↦ by simp; ring)
          (funext fun μ ↦ Fin.lastCases (by simp [map_smul]; ring) (fun _ ↦ by simp; ring) μ)
        invFun := fun y ↦
          baseVec y + ((c₀⁻¹ * y.2 (Fin.last n) - L_Φ (baseVec y)) / a_s) • e_lastC
        left_inv := fun ζ ↦ by
          dsimp only
          have h2I : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
          set y : (Fin n → ℂ) × (Fin (n + 1) → ℂ) :=
            (fun j ↦ ζ (Sum.inl (Sum.inl j)) + Complex.I * ζ (Sum.inl (Sum.inr j)),
              Fin.snoc (fun j ↦ ζ (Sum.inl (Sum.inl j)) - Complex.I * ζ (Sum.inl (Sum.inr j)))
                (c₀ * (L_Φ ζ - Complex.I * ζ (Sum.inr ()))))
          have hbv_eq : baseVec y = ζ - ζ (Sum.inr ()) • e_lastC := by
            ext i
            rcases i with (j | j) | ⟨⟩
            · simp [baseVec, y, e_lastC]
            · simp only [baseVec, y, Fin.snoc_castSucc, Pi.sub_apply, Pi.smul_apply, e_lastC]
              rw [Pi.single_eq_of_ne Sum.inl_ne_inr, smul_zero, sub_zero]
              field_simp [h2I]; ring
            · simp [baseVec, e_lastC]
          have hcoeff : (c₀⁻¹ * y.2 (Fin.last n) - L_Φ (baseVec y)) / a_s = ζ (Sum.inr ()) := by
            have hlast_y : c₀⁻¹ * y.2 (Fin.last n) = L_Φ ζ - Complex.I * ζ (Sum.inr ()) := by
              simp only [y, Fin.snoc_last]; field_simp [hc₀_ne]
            rw [hlast_y, hbv_eq, map_sub, map_smul, smul_eq_mul,
              show L_Φ ζ - Complex.I * ζ (Sum.inr ()) - (L_Φ ζ - ζ (Sum.inr ()) * L_Φ e_lastC) =
                ζ (Sum.inr ()) * a_s by dsimp [a_s]; ring,
              mul_div_cancel_right₀ _ ha_s_ne]
          rw [hcoeff, hbv_eq, sub_add_cancel]
        right_inv := fun y ↦ by
          dsimp only
          have h2I : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
          set s : ℂ := (c₀⁻¹ * y.2 (Fin.last n) - L_Φ (baseVec y)) / a_s
          set ζ : RealParamIdx n → ℂ := baseVec y + s • e_lastC
          have hζ_inl1 : ∀ j, ζ (Sum.inl (Sum.inl j)) = (y.1 j + y.2 (Fin.castSucc j)) / 2 :=
            fun j ↦ by simp [ζ, baseVec, e_lastC]
          have hζ_inl2 : ∀ j,
              ζ (Sum.inl (Sum.inr j)) = (y.1 j - y.2 (Fin.castSucc j)) / (2 * Complex.I) :=
            fun j ↦ by simp [ζ, baseVec, e_lastC]
          have hζ_inr : ζ (Sum.inr ()) = s := by simp [ζ, baseVec, e_lastC]
          refine Prod.ext (funext fun j ↦ ?_) (funext fun μ ↦ Fin.lastCases ?_ (fun j ↦ ?_) μ)
          · dsimp only; rw [hζ_inl1, hζ_inl2]; field_simp [h2I]; ring
          · simp only [Fin.snoc_last]
            have hLζ : L_Φ ζ = L_Φ (baseVec y) + s * L_Φ e_lastC := by
              simp [ζ, map_add, map_smul, smul_eq_mul]
            rw [hLζ, hζ_inr]
            have hs_mul : s * a_s = c₀⁻¹ * y.2 (Fin.last n) - L_Φ (baseVec y) :=
              div_mul_cancel₀ _ ha_s_ne
            have hlin : L_Φ (baseVec y) + s * L_Φ e_lastC - Complex.I * s =
                L_Φ (baseVec y) + s * a_s := by dsimp [a_s]; ring
            rw [hlin, hs_mul, add_sub_cancel, mul_inv_cancel_left₀ hc₀_ne]
          · simp only [Fin.snoc_castSucc, hζ_inl1, hζ_inl2]
            field_simp [h2I]; ring }
  have hfd_Ψ_C : fderiv ℂ Ψ_C 0 = (L_Ψ : (RealParamIdx n → ℂ) →L[ℂ] _) := by
    have hd_fst : HasFDerivAt (𝕜 := ℂ) (fun ζ ↦ (Ψ_C ζ).1) _ 0 :=
      hasFDerivAt_pi.mpr fun j ↦
        ((projRP (Sum.inl (Sum.inl j))).hasFDerivAt (x := 0)).add
          (((projRP (Sum.inl (Sum.inr j))).hasFDerivAt (x := 0)).const_mul Complex.I)
    have hd_snd : HasFDerivAt (fun ζ ↦ (Ψ_C ζ).2)
        (ContinuousLinearMap.pi fun μ ↦ Fin.lastCases
          (c₀ • (fderiv ℂ Φ 0 - Complex.I • projRP (Sum.inr ())))
          (fun j ↦ projRP (Sum.inl (Sum.inl j)) -
            Complex.I • projRP (Sum.inl (Sum.inr j))) μ) 0 :=
      hasFDerivAt_pi.mpr fun μ ↦ Fin.lastCases
        (by
          have hlast : (fun ζ : RealParamIdx n → ℂ ↦ (Ψ_C ζ).2 (Fin.last n)) =
              fun ζ ↦ c₀ * (Φ ζ - Complex.I * ζ (Sum.inr ())) := by
            ext ζ; dsimp only [Ψ_C]; exact Fin.snoc_last _ _
          rw [hlast, Fin.lastCases_last]
          exact ((hΦ_an0.differentiableAt.hasFDerivAt.sub
            (((projRP (Sum.inr ())).hasFDerivAt (x := 0)).const_mul Complex.I)).const_mul
            c₀).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl))
        (fun j ↦ by
          have hcs : (fun ζ : RealParamIdx n → ℂ ↦ (Ψ_C ζ).2 (Fin.castSucc j)) =
              fun ζ ↦ ζ (Sum.inl (Sum.inl j)) - Complex.I * ζ (Sum.inl (Sum.inr j)) := by
            ext ζ; dsimp only [Ψ_C]; exact Fin.snoc_castSucc _ _ j
          rw [hcs, Fin.lastCases_castSucc]
          exact (((projRP (Sum.inl (Sum.inl j))).hasFDerivAt (x := 0)).sub
            (((projRP (Sum.inl (Sum.inr j))).hasFDerivAt (x := 0)).const_mul
              Complex.I)).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)) μ
    rw [(hd_fst.prodMk hd_snd).fderiv]
    refine ContinuousLinearMap.ext fun ζ ↦ Prod.ext (funext fun j ↦ ?_) (funext fun μ ↦ ?_)
    · simp [L_Ψ, projRP]
    · exact Fin.lastCases (by simp [L_Ψ, L_Φ, projRP]) (fun j ↦ by simp [L_Ψ, projRP]) μ
  obtain ⟨eΨ, heΨ_coe, h0_eΨ_src, _, _, _⟩ :=
    hΨ_C_an.exists_openPartialHomeomorph hfd_Ψ_C univ_mem
  -- Step 4: Vanishing of `H ∘ Ψ_C` on real parameters implies `H =ᶠ[𝓝 0] 0`.
  have hHΨ_an0 : AnalyticAt ℂ (H ∘ Ψ_C) 0 := hH.comp_of_eq hΨ_C_an hΨ_C_0
  have hHΨ_real : ∀ᶠ x : RealParamIdx n → ℝ in 𝓝 0,
      (H ∘ Ψ_C) (fun i ↦ (x i : ℂ)) = 0 := by
    have hlim_emb : Tendsto (fun x : RealParamIdx n → ℝ ↦ embR (x, φ x)) (𝓝 0) (𝓝 0) := by
      have hc_emb : ContinuousAt (fun x : RealParamIdx n → ℝ ↦ embR (x, φ x)) 0 :=
        embR.continuous.continuousAt.comp (continuousAt_id.prodMk hφ_an.continuousAt)
      have hemb0 : embR (0, φ 0) = 0 := by rw [hφ_0]; exact map_zero embR
      have h := hc_emb.tendsto
      rwa [hemb0] at h
    filter_upwards [Metric.ball_mem_nhds (0 : RealParamIdx n → ℝ) hr_φ, hR_gr,
      hlim_emb.eventually hρ_imp_mem, hlim_emb.eventually hvan] with x hx_ball hx_R hx_mem hx_van
    have hΨ_eq : Ψ_C (fun i ↦ (x i : ℂ)) = TauCeti.conjTBar n (embR (x, φ x)) := by
      refine Prod.ext (funext fun j ↦ ?_) (funext fun μ ↦ Fin.lastCases ?_ (fun j ↦ ?_) μ)
      · change _ + Complex.I * _ = _ + _ * Complex.I
        ring
      · rw [TauCeti.conjTBar_snd_last]
        dsimp [Ψ_C]
        rw [Fin.snoc_last, hΦ_real x hx_ball]
        change c₀ * ((φ x : ℂ) - Complex.I * (x (Sum.inr ()) : ℂ)) =
          star (star c₀ * ((φ x : ℂ) + Complex.I * (x (Sum.inr ()) : ℂ)))
        rw [star_mul', star_star, star_add, star_mul', Complex.star_def,
          Complex.conj_ofReal, Complex.conj_I, Complex.conj_ofReal]
        ring
      · rw [TauCeti.conjTBar_snd_castSucc]
        dsimp [Ψ_C]
        rw [Fin.snoc_castSucc]
        change (x (Sum.inl (Sum.inl j)) : ℂ) - Complex.I * (x (Sum.inl (Sum.inr j)) : ℂ) =
          star ((x (Sum.inl (Sum.inl j)) : ℂ) + (x (Sum.inl (Sum.inr j)) : ℂ) * Complex.I)
        rw [star_add, star_mul', Complex.star_def, Complex.conj_ofReal, Complex.conj_ofReal,
          Complex.conj_I]
        ring
    rw [Function.comp_apply, hΨ_eq]
    exact hx_van (hx_mem hx_R)
  have hHΨ_zero : ∀ᶠ ζ : RealParamIdx n → ℂ in 𝓝 0, (H ∘ Ψ_C) ζ = 0 := by
    have ha : AnalyticAt ℂ (H ∘ Ψ_C) (fun _ : RealParamIdx n ↦ ((0 : ℝ) : ℂ)) := by
      rwa [h0_c]
    have hz := ha.eventually_eq_zero_of_eventually_real hHΨ_real
    rwa [h0_c] at hz
  obtain ⟨O_ζ, hO_ζ_sub, hO_ζ_open, h0_Oζ⟩ := _root_.mem_nhds_iff.mp hHΨ_zero
  have heΨ_0 : eΨ 0 = 0 := by rw [heΨ_coe]; exact hΨ_C_0
  have h0_eΨ_tgt : (0 : (Fin n → ℂ) × (Fin (n + 1) → ℂ)) ∈ eΨ.target :=
    heΨ_0 ▸ eΨ.map_source h0_eΨ_src
  have heΨ_symm_0 : eΨ.symm 0 = 0 :=
    calc eΨ.symm 0 = eΨ.symm (eΨ 0) := congr_arg _ heΨ_0.symm
      _ = 0 := eΨ.left_inv h0_eΨ_src
  have hsymm_cont : ContinuousAt eΨ.symm 0 :=
    (eΨ.continuousOn_invFun 0 h0_eΨ_tgt).continuousAt (eΨ.open_target.mem_nhds h0_eΨ_tgt)
  filter_upwards [eΨ.open_target.mem_nhds h0_eΨ_tgt,
    hsymm_cont.preimage_mem_nhds (hO_ζ_open.mem_nhds (heΨ_symm_0.symm ▸ h0_Oζ))]
    with y hy_tgt hy_Oζ
  have hzero := hO_ζ_sub hy_Oζ
  have hright : Ψ_C (eΨ.symm y) = y := by rw [← heΨ_coe, eΨ.right_inv hy_tgt]
  simpa [Function.comp_apply, hright] using hzero

end MaximallyRealUniqueness

/-! ### Part 2: Segre 1-Jet Local Biholomorphism, Cofactor Intertwining, and Integrability -/

section SegreJetBiholomorphism

/-- Mixed `z`-coordinate partial derivatives `∂_{z_a}` and `∂_{z_b}` commute at any complex-analytic
point of `Θ`. -/
theorem partialDerivZCn1_comm {n : ℕ} {Θ : (Fin n → ℂ) × (Fin (n + 1) → ℂ) → ℂ}
    {x : (Fin n → ℂ) × (Fin (n + 1) → ℂ)} (hΘ : AnalyticAt ℂ Θ x) (a b : Fin n) :
    TauCeti.partialDerivZCn1 a (TauCeti.partialDerivZCn1 b Θ) x =
      TauCeti.partialDerivZCn1 b (TauCeti.partialDerivZCn1 a Θ) x :=
  TauCeti.dirDeriv_comm_of_analyticAt hΘ (TauCeti.dirZCn1 a) (TauCeti.dirZCn1 b)

/-- Holomorphic Segre 1-jet map `(z, t̲) ↦ (z, (Θ(z, t̲), fun k ↦ ∂_{z_k} Θ(z, t̲)))` from
`(Fin n → ℂ) × (Fin (n + 1) → ℂ)` into `(Fin n → ℂ) × ℂ × (Fin n → ℂ)`. -/
noncomputable def segreJetMap (n : ℕ) (Θ : (Fin n → ℂ) × (Fin (n + 1) → ℂ) → ℂ)
    (x : (Fin n → ℂ) × (Fin (n + 1) → ℂ)) : (Fin n → ℂ) × ℂ × (Fin n → ℂ) :=
  (x.1, (Θ x, fun k ↦ TauCeti.partialDerivZCn1 k Θ x))

/-- Explicit tuple formula for `segreJetMap`. -/
theorem segreJetMap_def (n : ℕ) (Θ : (Fin n → ℂ) × (Fin (n + 1) → ℂ) → ℂ)
    (x : (Fin n → ℂ) × (Fin (n + 1) → ℂ)) :
    segreJetMap n Θ x = (x.1, (Θ x, fun k ↦ TauCeti.partialDerivZCn1 k Θ x)) := by rfl

/-- First projection of `segreJetMap`. -/
@[simp]
theorem segreJetMap_fst (n : ℕ) (Θ : (Fin n → ℂ) × (Fin (n + 1) → ℂ) → ℂ)
    (x : (Fin n → ℂ) × (Fin (n + 1) → ℂ)) :
    (segreJetMap n Θ x).1 = x.1 := by rfl

/-- Normal value projection of `segreJetMap`. -/
@[simp]
theorem segreJetMap_snd_fst (n : ℕ) (Θ : (Fin n → ℂ) × (Fin (n + 1) → ℂ) → ℂ)
    (x : (Fin n → ℂ) × (Fin (n + 1) → ℂ)) :
    (segreJetMap n Θ x).2.1 = Θ x := by rfl

/-- Coordinate partial derivative `∂_{p_l} G` on `(Fin n → ℂ) × ℂ × (Fin n → ℂ)`. -/
noncomputable def jetPartialP {n : ℕ} (l : Fin n) (G : (Fin n → ℂ) × ℂ × (Fin n → ℂ) → ℂ)
    (y : (Fin n → ℂ) × ℂ × (Fin n → ℂ)) : ℂ :=
  fderiv ℂ G y (0, (0, Pi.single l 1))

/-- Explicit Fréchet-derivative formula for `jetPartialP`. -/
theorem jetPartialP_def {n : ℕ} (l : Fin n) (G : (Fin n → ℂ) × ℂ × (Fin n → ℂ) → ℂ)
    (y : (Fin n → ℂ) × ℂ × (Fin n → ℂ)) :
    jetPartialP l G y = fderiv ℂ G y (0, (0, Pi.single l 1)) := by rfl

/-- Vanishing of `jetPartialP` on constant functions. -/
@[simp]
theorem jetPartialP_const {n : ℕ} (l : Fin n) (c : ℂ) (y : (Fin n → ℂ) × ℂ × (Fin n → ℂ)) :
    jetPartialP l (fun _ ↦ c) y = 0 := by
  simp [jetPartialP]

/-- Analyticity of `jetPartialP l G` wherever `G` is complex-analytic. -/
@[fun_prop]
theorem analyticAt_jetPartialP {n : ℕ} (l : Fin n) {G : (Fin n → ℂ) × ℂ × (Fin n → ℂ) → ℂ}
    {y : (Fin n → ℂ) × ℂ × (Fin n → ℂ)} (hG : AnalyticAt ℂ G y) :
    AnalyticAt ℂ (jetPartialP l G) y := by
  let evalP : (((Fin n → ℂ) × ℂ × (Fin n → ℂ)) →L[ℂ] ℂ) →L[ℂ] ℂ :=
    ContinuousLinearMap.apply ℂ ℂ (0, (0, Pi.single l 1))
  exact (evalP.analyticAt _).comp hG.fderiv

/-- Local germ congruence of `jetPartialP`. -/
theorem jetPartialP_eventuallyEq {n : ℕ} (l : Fin n)
    {G₁ G₂ : (Fin n → ℂ) × ℂ × (Fin n → ℂ) → ℂ} {y₀ : (Fin n → ℂ) × ℂ × (Fin n → ℂ)}
    (h : G₁ =ᶠ[𝓝 y₀] G₂) :
    jetPartialP l G₁ =ᶠ[𝓝 y₀] jetPartialP l G₂ := by
  filter_upwards [h.fderiv (𝕜 := ℂ)] with y hy
  rw [jetPartialP_def, jetPartialP_def, hy]

/-- Total `z_c`-derivative operator `D_{z_c} G (y) = fderiv ℂ G y (e_c, (p_c, fun m ↦ Φ c m y))`
on 1-jet space `(Fin n → ℂ) × ℂ × (Fin n → ℂ)`. -/
noncomputable def jetTotalDerivZ {n : ℕ}
    (Φ : Fin n → Fin n → (Fin n → ℂ) × ℂ × (Fin n → ℂ) → ℂ)
    (c : Fin n) (G : (Fin n → ℂ) × ℂ × (Fin n → ℂ) → ℂ)
    (y : (Fin n → ℂ) × ℂ × (Fin n → ℂ)) : ℂ :=
  fderiv ℂ G y (Pi.single c 1, (y.2.2 c, fun m ↦ Φ c m y))

/-- Explicit Fréchet-derivative formula for `jetTotalDerivZ`. -/
theorem jetTotalDerivZ_def {n : ℕ}
    (Φ : Fin n → Fin n → (Fin n → ℂ) × ℂ × (Fin n → ℂ) → ℂ)
    (c : Fin n) (G : (Fin n → ℂ) × ℂ × (Fin n → ℂ) → ℂ)
    (y : (Fin n → ℂ) × ℂ × (Fin n → ℂ)) :
    jetTotalDerivZ Φ c G y = fderiv ℂ G y (Pi.single c 1, (y.2.2 c, fun m ↦ Φ c m y)) := by rfl

/-- Vanishing of `jetTotalDerivZ` on constant functions. -/
@[simp]
theorem jetTotalDerivZ_const {n : ℕ}
    (Φ : Fin n → Fin n → (Fin n → ℂ) × ℂ × (Fin n → ℂ) → ℂ)
    (c : Fin n) (a : ℂ) (y : (Fin n → ℂ) × ℂ × (Fin n → ℂ)) :
    jetTotalDerivZ Φ c (fun _ ↦ a) y = 0 := by
  simp [jetTotalDerivZ]

private lemma fderiv_graphDom_decomp {n : ℕ} {F : (Fin n → ℂ) × (Fin (n + 1) → ℂ) → ℂ}
    {x : (Fin n → ℂ) × (Fin (n + 1) → ℂ)} (hF : DifferentiableAt ℂ F x)
    (v : (Fin n → ℂ) × (Fin (n + 1) → ℂ)) :
    fderiv ℂ F x v = (∑ j : Fin n, v.1 j * TauCeti.partialDerivZCn1 j F x) +
      ∑ μ : Fin (n + 1), v.2 μ * TauCeti.partialDerivTBarCn1 μ F x := by
  have hv : v = (∑ j : Fin n, v.1 j • TauCeti.dirZCn1 j) +
      ∑ μ : Fin (n + 1), v.2 μ • TauCeti.dirTBarCn1 μ := by
    refine Prod.ext (funext fun k ↦ ?_) (funext fun ν ↦ ?_)
    · rw [Prod.fst_add, Prod.fst_sum, Prod.fst_sum, Pi.add_apply, Finset.sum_apply,
        Finset.sum_apply]
      simp only [Prod.smul_fst, Pi.smul_apply, TauCeti.dirTBarCn1_fst, smul_eq_mul,
        mul_zero, Finset.sum_const_zero, add_zero]
      rw [Finset.sum_eq_single k
        (fun j _ hjk ↦ by simp [TauCeti.dirZCn1_fst, Pi.single_eq_of_ne hjk.symm])
        (fun hk ↦ False.elim (hk (Finset.mem_univ k)))]
      simp [TauCeti.dirZCn1_fst]
    · rw [Prod.snd_add, Prod.snd_sum, Prod.snd_sum, Pi.add_apply, Finset.sum_apply,
        Finset.sum_apply]
      simp only [Prod.smul_snd, Pi.smul_apply, TauCeti.dirZCn1_snd, smul_eq_mul,
        mul_zero, Finset.sum_const_zero, zero_add]
      rw [Finset.sum_eq_single ν
        (fun μ _ hμν ↦ by simp [TauCeti.dirTBarCn1_snd, Pi.single_eq_of_ne hμν.symm])
        (fun hν ↦ False.elim (hν (Finset.mem_univ ν)))]
      simp [TauCeti.dirTBarCn1_snd]
  conv_lhs => rw [hv]
  rw [map_add, map_sum, map_sum]
  congr 1
  · exact Finset.sum_congr rfl fun j _ ↦ by
      rw [map_smul, smul_eq_mul, TauCeti.partialDerivZCn1_def,
        TauCeti.dirDeriv_of_hasFDerivAt hF.hasFDerivAt]
  · exact Finset.sum_congr rfl fun μ _ ↦ by
      rw [map_smul, smul_eq_mul, TauCeti.partialDerivTBarCn1_def,
        TauCeti.dirDeriv_of_hasFDerivAt hF.hasFDerivAt]

/-- **Local biholomorphic invertibility of `segreJetMap` at a Segre–Levi nondegenerate point.**
If `Θ` is complex-analytic at `0` with `Θ 0 = 0` and `IsLeviNondegenerateCn1At n Θ 0`, there exists
an `OpenPartialHomeomorph` `eJ` equal to `segreJetMap n Θ` containing `0` in its source such that
`Θ` is complex-analytic and Segre–Levi nondegenerate at every point of `eJ.source`, and both `eJ`
and `eJ.symm` are complex-analytic on `eJ.source` and `eJ.target`. -/
theorem exists_segreJetOpenPartialHomeomorph {n : ℕ}
    {Θ : (Fin n → ℂ) × (Fin (n + 1) → ℂ) → ℂ}
    (hΘ0 : Θ 0 = 0) (hΘ : AnalyticAt ℂ Θ 0) (hlevi : TauCeti.IsLeviNondegenerateCn1At n Θ 0) :
    ∃ eJ : OpenPartialHomeomorph ((Fin n → ℂ) × (Fin (n + 1) → ℂ))
        ((Fin n → ℂ) × ℂ × (Fin n → ℂ)),
      (eJ : _ → _) = segreJetMap n Θ ∧
      (0 : (Fin n → ℂ) × (Fin (n + 1) → ℂ)) ∈ eJ.source ∧
      eJ 0 = (0, (0, fun k ↦ TauCeti.partialDerivZCn1 k Θ 0)) ∧
      (∀ x ∈ eJ.source, AnalyticAt ℂ Θ x ∧ TauCeti.IsLeviNondegenerateCn1At n Θ x) ∧
      AnalyticOnNhd ℂ eJ eJ.source ∧
      AnalyticOnNhd ℂ eJ.symm eJ.target := by
  have hJ_an : AnalyticAt ℂ (segreJetMap n Θ) 0 :=
    analyticAt_fst.prod (hΘ.prod (AnalyticAt.pi fun k ↦ TauCeti.analyticAt_partialDerivZCn1 hΘ k))
  let L₀ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := TauCeti.leviMatrixCn1 n Θ 0
  have hL₀_det : IsUnit L₀.det :=
    isUnit_iff_ne_zero.mpr (TauCeti.isLeviNondegenerateCn1At_iff.mp hlevi)
  let p₀ : Fin n → ℂ := fun j ↦ TauCeti.partialDerivZCn1 j Θ 0
  let q₀ : Fin n → Fin n → ℂ := fun k j ↦
    TauCeti.partialDerivZCn1 j (TauCeti.partialDerivZCn1 k Θ) 0
  let L_J : ((Fin n → ℂ) × (Fin (n + 1) → ℂ)) ≃L[ℂ] ((Fin n → ℂ) × ℂ × (Fin n → ℂ)) :=
    LinearEquiv.toContinuousLinearEquiv
      { toFun := fun v ↦
          (v.1, ((∑ j : Fin n, v.1 j * p₀ j) + (L₀.mulVec v.2) 0,
            fun k ↦ (∑ j : Fin n, v.1 j * q₀ k j) + (L₀.mulVec v.2) k.succ))
        map_add' := fun u v ↦ Prod.ext rfl (Prod.ext
          (by
            simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, Matrix.mulVec_add]
            have hs : (∑ j : Fin n, (u.1 j + v.1 j) * p₀ j) =
                (∑ j : Fin n, u.1 j * p₀ j) + ∑ j : Fin n, v.1 j * p₀ j := by
              rw [← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun _ _ ↦ by ring
            rw [hs]; ring)
          (funext fun k ↦ by
            simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, Matrix.mulVec_add]
            have hs : (∑ j : Fin n, (u.1 j + v.1 j) * q₀ k j) =
                (∑ j : Fin n, u.1 j * q₀ k j) + ∑ j : Fin n, v.1 j * q₀ k j := by
              rw [← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun _ _ ↦ by ring
            rw [hs]; ring))
        map_smul' := fun c v ↦ Prod.ext rfl (Prod.ext
          (by
            simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, Matrix.mulVec_smul,
              smul_eq_mul, RingHom.id_apply]
            have hs : (∑ j : Fin n, c * v.1 j * p₀ j) = c * ∑ j : Fin n, v.1 j * p₀ j := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun _ _ ↦ by ring
            rw [hs]; ring)
          (funext fun k ↦ by
            simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, Matrix.mulVec_smul,
              smul_eq_mul, RingHom.id_apply]
            have hs : (∑ j : Fin n, c * v.1 j * q₀ k j) = c * ∑ j : Fin n, v.1 j * q₀ k j := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun _ _ ↦ by ring
            rw [hs]; ring))
        invFun := fun w ↦
          (w.1, L₀⁻¹.mulVec (Fin.cons (α := fun _ : Fin (n + 1) ↦ ℂ)
            (w.2.1 - ∑ j : Fin n, w.1 j * p₀ j)
            (fun k ↦ w.2.2 k - ∑ j : Fin n, w.1 j * q₀ k j)))
        left_inv := fun v ↦ by
          dsimp only
          refine Prod.ext rfl ?_
          have hcons : Fin.cons (α := fun _ : Fin (n + 1) ↦ ℂ)
              (((∑ j : Fin n, v.1 j * p₀ j) + (L₀.mulVec v.2) 0) - ∑ j : Fin n, v.1 j * p₀ j)
              (fun k ↦ ((∑ j : Fin n, v.1 j * q₀ k j) + (L₀.mulVec v.2) k.succ) -
                ∑ j : Fin n, v.1 j * q₀ k j) = L₀.mulVec v.2 := by
            ext i; exact Fin.cases (by simp) (fun k ↦ by simp) i
          rw [hcons, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hL₀_det, Matrix.one_mulVec]
        right_inv := fun w ↦ by
          dsimp only
          refine Prod.ext rfl ?_
          set rhs := Fin.cons (α := fun _ : Fin (n + 1) ↦ ℂ) (w.2.1 - ∑ j : Fin n, w.1 j * p₀ j)
            (fun k ↦ w.2.2 k - ∑ j : Fin n, w.1 j * q₀ k j)
          have hmul : L₀.mulVec (L₀⁻¹.mulVec rhs) = rhs := by
            rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hL₀_det, Matrix.one_mulVec]
          rw [hmul]
          exact Prod.ext (by simp [rhs]) (funext fun k ↦ by simp [rhs]) }
  have hfd_J : fderiv ℂ (segreJetMap n Θ) 0 = (L_J : _ →L[ℂ] _) := by
    have hd_all := (hasFDerivAt_fst (𝕜 := ℂ)).prodMk
      (hΘ.differentiableAt.hasFDerivAt.prodMk
        (hasFDerivAt_pi.mpr fun k ↦
          (TauCeti.analyticAt_partialDerivZCn1 hΘ k).differentiableAt.hasFDerivAt))
    have hd_seg : HasFDerivAt (𝕜 := ℂ) (segreJetMap n Θ) _ 0 :=
      hd_all.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    rw [hd_seg.fderiv]
    refine ContinuousLinearMap.ext fun v ↦ Prod.ext rfl (Prod.ext ?_ (funext fun k ↦ ?_))
    · change fderiv ℂ Θ 0 v = (∑ j : Fin n, v.1 j * p₀ j) + (L₀.mulVec v.2) 0
      rw [fderiv_graphDom_decomp hΘ.differentiableAt v]
      congr 1
      simp only [L₀, Matrix.mulVec, dotProduct, TauCeti.leviMatrixCn1_zero]
      exact Finset.sum_congr rfl fun μ _ ↦ mul_comm _ _
    · change fderiv ℂ (TauCeti.partialDerivZCn1 k Θ) 0 v =
        (∑ j : Fin n, v.1 j * q₀ k j) + (L₀.mulVec v.2) k.succ
      rw [fderiv_graphDom_decomp (TauCeti.analyticAt_partialDerivZCn1 hΘ k).differentiableAt v]
      congr 1
      simp only [L₀, Matrix.mulVec, dotProduct, TauCeti.leviMatrixCn1_succ]
      exact Finset.sum_congr rfl fun μ _ ↦ by
        rw [TauCeti.partialDerivZCn1_partialDerivTBarCn1_comm hΘ k μ, mul_comm]
  have hs_good : {x | AnalyticAt ℂ Θ x ∧ TauCeti.IsLeviNondegenerateCn1At n Θ x} ∈ 𝓝 0 :=
    hΘ.eventually_analyticAt.and (TauCeti.eventually_isLeviNondegenerateCn1At hΘ hlevi)
  obtain ⟨eJ, heJ_coe, h0_src, hsrc_sub, heJ_an, heJ_symm_an⟩ :=
    hJ_an.exists_openPartialHomeomorph hfd_J hs_good
  refine ⟨eJ, heJ_coe, h0_src, ?_, hsrc_sub, heJ_coe.symm ▸ heJ_an, heJ_symm_an⟩
  rw [heJ_coe, segreJetMap_def, hΘ0]
  rfl

/-- **Intertwining of `segreCofactorDerivCn1` with `jetPartialP` under `segreJetMap`.** -/
theorem segreCofactorDerivCn1_eq_jetPartialP {n : ℕ}
    {Θ : (Fin n → ℂ) × (Fin (n + 1) → ℂ) → ℂ}
    {eJ : OpenPartialHomeomorph ((Fin n → ℂ) × (Fin (n + 1) → ℂ))
      ((Fin n → ℂ) × ℂ × (Fin n → ℂ))}
    (heJ_coe : (eJ : _ → _) = segreJetMap n Θ)
    (hsrc : ∀ x ∈ eJ.source, AnalyticAt ℂ Θ x ∧ TauCeti.IsLeviNondegenerateCn1At n Θ x)
    (heJ_symm_an : AnalyticOnNhd ℂ eJ.symm eJ.target)
    {F : (Fin n → ℂ) × (Fin (n + 1) → ℂ) → ℂ} {y : (Fin n → ℂ) × ℂ × (Fin n → ℂ)}
    (hy : y ∈ eJ.target) (hF : AnalyticAt ℂ F (eJ.symm y)) (l : Fin n) :
    PaperLib.Geometry.CRHypersurface.segreCofactorDerivCn1 n Θ l F (eJ.symm y) =
      jetPartialP l (F ∘ eJ.symm) y := by
  let x := eJ.symm y
  have hx_src : x ∈ eJ.source := eJ.map_target hy
  obtain ⟨hΘx, hΔx⟩ := hsrc x hx_src
  have hJ_an_x : AnalyticAt ℂ (segreJetMap n Θ) x :=
    analyticAt_fst.prod
      (hΘx.prod (AnalyticAt.pi fun k ↦ TauCeti.analyticAt_partialDerivZCn1 hΘx k))
  have hcomp_id : (segreJetMap n Θ ∘ eJ.symm) =ᶠ[𝓝 y] id := by
    filter_upwards [eJ.open_target.mem_nhds hy] with y' hy'
    rw [Function.comp_apply, ← heJ_coe, eJ.right_inv hy', id_eq]
  have hd_id : ((fderiv ℂ (segreJetMap n Θ) x).comp (fderiv ℂ eJ.symm y)) =
      ContinuousLinearMap.id ℂ _ := by
    have hc := hJ_an_x.differentiableAt.hasFDerivAt.comp y
      (heJ_symm_an y hy).differentiableAt.hasFDerivAt
    exact hc.unique ((hasFDerivAt_id y).congr_of_eventuallyEq hcomp_id)
  let dirP : (Fin n → ℂ) × ℂ × (Fin n → ℂ) := (0, (0, Pi.single l 1))
  let v : (Fin n → ℂ) × (Fin (n + 1) → ℂ) := fderiv ℂ eJ.symm y dirP
  have hJv : fderiv ℂ (segreJetMap n Θ) x v = dirP := by
    simpa [v] using ContinuousLinearMap.ext_iff.mp hd_id dirP
  have hd_J_x : HasFDerivAt (segreJetMap n Θ)
      ((ContinuousLinearMap.fst ℂ _ _).prod
        ((fderiv ℂ Θ x).prod
          (ContinuousLinearMap.pi fun k ↦ fderiv ℂ (TauCeti.partialDerivZCn1 k Θ) x))) x :=
    (hasFDerivAt_fst (𝕜 := ℂ)).prodMk
      (hΘx.differentiableAt.hasFDerivAt.prodMk
        (hasFDerivAt_pi.mpr fun k ↦
          (TauCeti.analyticAt_partialDerivZCn1 hΘx k).differentiableAt.hasFDerivAt))
  rw [hd_J_x.fderiv] at hJv
  have hv1 : v.1 = 0 := congr_arg Prod.fst hJv
  have hv_row0 : (TauCeti.leviMatrixCn1 n Θ x).mulVec v.2 0 = 0 := by
    have h0 : fderiv ℂ Θ x v = 0 := congr_arg (Prod.fst ∘ Prod.snd) hJv
    rw [fderiv_graphDom_decomp hΘx.differentiableAt v, hv1] at h0
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add] at h0
    simpa [Matrix.mulVec, dotProduct, TauCeti.leviMatrixCn1_zero, mul_comm] using h0
  have hv_rows : ∀ k : Fin n,
      (TauCeti.leviMatrixCn1 n Θ x).mulVec v.2 k.succ = Pi.single (M := fun _ ↦ ℂ) l 1 k :=
    fun k ↦ by
      have hk : fderiv ℂ (TauCeti.partialDerivZCn1 k Θ) x v =
          Pi.single (M := fun _ : Fin n ↦ ℂ) l 1 k :=
        congr_fun (congr_arg (Prod.snd ∘ Prod.snd) hJv) k
      rw [fderiv_graphDom_decomp (TauCeti.analyticAt_partialDerivZCn1 hΘx k).differentiableAt v,
        hv1] at hk
      simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add] at hk
      have hcomm : (∑ μ : Fin (n + 1),
          v.2 μ * TauCeti.partialDerivTBarCn1 μ (TauCeti.partialDerivZCn1 k Θ) x) =
          (TauCeti.leviMatrixCn1 n Θ x).mulVec v.2 k.succ := by
        simp only [Matrix.mulVec, dotProduct, TauCeti.leviMatrixCn1_succ]
        exact Finset.sum_congr rfl fun μ _ ↦ by
          rw [TauCeti.partialDerivZCn1_partialDerivTBarCn1_comm hΘx k μ, mul_comm]
      rwa [← hcomm]
  have hmv : (TauCeti.leviMatrixCn1 n Θ x).mulVec v.2 = Pi.single l.succ 1 := by
    ext i
    refine Fin.cases ?_ (fun k ↦ ?_) i
    · rw [hv_row0, Pi.single_eq_of_ne (Fin.succ_ne_zero l).symm]
    · rw [hv_rows k]; simp [Pi.single_apply, Fin.succ_inj]
  have hadj := congr_arg (TauCeti.leviMatrixCn1 n Θ x).adjugate.mulVec hmv
  rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec] at hadj
  have hΔ_ne : TauCeti.leviDetCn1 n Θ x ≠ 0 := TauCeti.isLeviNondegenerateCn1At_iff.mp hΔx
  have hv2_eq : ∀ μ : Fin (n + 1),
      v.2 μ = PaperLib.Geometry.CRHypersurface.leviCofactor n Θ l μ x /
        TauCeti.leviDetCn1 n Θ x := fun μ ↦ by
    have hμ := congr_fun hadj μ
    rw [Pi.smul_apply, smul_eq_mul, Matrix.mulVec_single_one, Matrix.col_apply,
      ← TauCeti.leviDetCn1_def, ← PaperLib.Geometry.CRHypersurface.leviCofactor_def] at hμ
    exact (eq_div_iff hΔ_ne).mpr (by linear_combination hμ)
  have hd_F : HasFDerivAt (F ∘ eJ.symm)
      ((fderiv ℂ F x).comp (fderiv ℂ eJ.symm y)) y :=
    hF.differentiableAt.hasFDerivAt.comp y (heJ_symm_an y hy).differentiableAt.hasFDerivAt
  rw [jetPartialP_def, hd_F.fderiv, ContinuousLinearMap.comp_apply]
  change _ = fderiv ℂ F x v
  rw [fderiv_graphDom_decomp hF.differentiableAt v, hv1]
  dsimp only [x] at hv2_eq ⊢
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add, hv2_eq,
    PaperLib.Geometry.CRHypersurface.segreCofactorDerivCn1_def, div_mul_eq_mul_div,
    Finset.sum_div]

/-- **Total-derivative intertwining and Segre 2-jet integrability
`D_{z_c}(Φ a b) = D_{z_b}(Φ a c)`.**
For `Φ a b y := ∂_{z_a} ∂_{z_b} Θ (eJ.symm y)` on `eJ.target`, `Φ a b = Φ b a` on `eJ.target` and
`jetTotalDerivZ Φ c (Φ a b) y = jetTotalDerivZ Φ b (Φ a c) y` for every `y ∈ eJ.target`. -/
theorem jetTotalDerivZ_comm_of_segreJet {n : ℕ}
    {Θ : (Fin n → ℂ) × (Fin (n + 1) → ℂ) → ℂ}
    {eJ : OpenPartialHomeomorph ((Fin n → ℂ) × (Fin (n + 1) → ℂ))
      ((Fin n → ℂ) × ℂ × (Fin n → ℂ))}
    (heJ_coe : (eJ : _ → _) = segreJetMap n Θ)
    (hsrc : ∀ x ∈ eJ.source, AnalyticAt ℂ Θ x ∧ TauCeti.IsLeviNondegenerateCn1At n Θ x)
    (heJ_symm_an : AnalyticOnNhd ℂ eJ.symm eJ.target) :
    let Φ : Fin n → Fin n → (Fin n → ℂ) × ℂ × (Fin n → ℂ) → ℂ :=
      fun a b y ↦ TauCeti.partialDerivZCn1 a (TauCeti.partialDerivZCn1 b Θ) (eJ.symm y)
    (∀ a b : Fin n, AnalyticOnNhd ℂ (Φ a b) eJ.target) ∧
    (∀ y ∈ eJ.target, ∀ a b : Fin n, Φ a b y = Φ b a y) ∧
    (∀ y ∈ eJ.target, ∀ a b c : Fin n,
      jetTotalDerivZ Φ c (Φ a b) y = jetTotalDerivZ Φ b (Φ a c) y) := by
  intro Φ
  have hΦ_an : ∀ a b : Fin n, AnalyticOnNhd ℂ (Φ a b) eJ.target := fun a b y hy ↦ by
    have hΘx := (hsrc (eJ.symm y) (eJ.map_target hy)).1
    exact (TauCeti.analyticAt_partialDerivZCn1
      (TauCeti.analyticAt_partialDerivZCn1 hΘx b) a).comp (heJ_symm_an y hy)
  have hΦ_symm : ∀ y ∈ eJ.target, ∀ a b : Fin n, Φ a b y = Φ b a y := fun y hy a b ↦
    partialDerivZCn1_comm (hsrc (eJ.symm y) (eJ.map_target hy)).1 a b
  refine ⟨hΦ_an, hΦ_symm, fun y hy a b c ↦ ?_⟩
  let x := eJ.symm y
  have hx_src : x ∈ eJ.source := eJ.map_target hy
  have hΘx : AnalyticAt ℂ Θ x := (hsrc x hx_src).1
  have hy_eq : segreJetMap n Θ x = y := by rw [← heJ_coe, eJ.right_inv hy]
  have hchain : ∀ (d : Fin n) (G : (Fin n → ℂ) × ℂ × (Fin n → ℂ) → ℂ),
      AnalyticAt ℂ G y →
      TauCeti.partialDerivZCn1 d (G ∘ segreJetMap n Θ) x = jetTotalDerivZ Φ d G y := by
    intro d G hGy
    have hd_J : HasFDerivAt (segreJetMap n Θ)
        ((ContinuousLinearMap.fst ℂ _ _).prod
          ((fderiv ℂ Θ x).prod
            (ContinuousLinearMap.pi fun m ↦ fderiv ℂ (TauCeti.partialDerivZCn1 m Θ) x))) x :=
      (hasFDerivAt_fst (𝕜 := ℂ)).prodMk
        (hΘx.differentiableAt.hasFDerivAt.prodMk
          (hasFDerivAt_pi.mpr fun m ↦
            (TauCeti.analyticAt_partialDerivZCn1 hΘx m).differentiableAt.hasFDerivAt))
    have hGy' : HasFDerivAt G (fderiv ℂ G y) (segreJetMap n Θ x) := by
      rw [hy_eq]; exact hGy.differentiableAt.hasFDerivAt
    have hd_comp : HasFDerivAt (𝕜 := ℂ) (G ∘ segreJetMap n Θ) _ x := hGy'.comp x hd_J
    rw [TauCeti.partialDerivZCn1_def, TauCeti.dirDeriv_of_hasFDerivAt hd_comp,
      ContinuousLinearMap.comp_apply, jetTotalDerivZ_def]
    congr 1
    refine Prod.ext (funext (TauCeti.dirZCn1_fst d)) (Prod.ext ?_ (funext fun m ↦ ?_))
    · change fderiv ℂ Θ x (TauCeti.dirZCn1 d) = y.2.2 d
      have h1 : fderiv ℂ Θ x (TauCeti.dirZCn1 d) = TauCeti.partialDerivZCn1 d Θ x := by
        rw [TauCeti.partialDerivZCn1_def,
          TauCeti.dirDeriv_of_hasFDerivAt hΘx.differentiableAt.hasFDerivAt]
      have h2 : y.2.2 d = TauCeti.partialDerivZCn1 d Θ x := by
        rw [← hy_eq, segreJetMap_def]
      exact h1.trans h2.symm
    · change fderiv ℂ (TauCeti.partialDerivZCn1 m Θ) x (TauCeti.dirZCn1 d) = Φ d m y
      rw [← TauCeti.dirDeriv_of_hasFDerivAt
          (TauCeti.analyticAt_partialDerivZCn1 hΘx m).differentiableAt.hasFDerivAt,
        ← TauCeti.partialDerivZCn1_def]
  have hev_ab : (Φ a b ∘ segreJetMap n Θ) =ᶠ[𝓝 x]
      TauCeti.partialDerivZCn1 a (TauCeti.partialDerivZCn1 b Θ) := by
    filter_upwards [eJ.open_source.mem_nhds hx_src] with x' hx'
    change Φ a b (segreJetMap n Θ x') = _
    rw [← heJ_coe]
    dsimp [Φ]
    rw [eJ.left_inv hx']
  have hev_ac : (Φ a c ∘ segreJetMap n Θ) =ᶠ[𝓝 x]
      TauCeti.partialDerivZCn1 a (TauCeti.partialDerivZCn1 c Θ) := by
    filter_upwards [eJ.open_source.mem_nhds hx_src] with x' hx'
    change Φ a c (segreJetMap n Θ x') = _
    rw [← heJ_coe]
    dsimp [Φ]
    rw [eJ.left_inv hx']
  rw [← hchain c (Φ a b) (hΦ_an a b y hy), ← hchain b (Φ a c) (hΦ_an a c y hy)]
  conv_lhs =>
    rw [TauCeti.partialDerivZCn1_def, TauCeti.dirDeriv_eventuallyEq_eq hev_ab,
      ← TauCeti.partialDerivZCn1_def]
  conv_rhs =>
    rw [TauCeti.partialDerivZCn1_def, TauCeti.dirDeriv_eventuallyEq_eq hev_ac,
      ← TauCeti.partialDerivZCn1_def]
  have hΘ_ab : AnalyticAt ℂ (TauCeti.partialDerivZCn1 b Θ) x :=
    TauCeti.analyticAt_partialDerivZCn1 hΘx b
  calc TauCeti.partialDerivZCn1 c (TauCeti.partialDerivZCn1 a (TauCeti.partialDerivZCn1 b Θ)) x
      = TauCeti.partialDerivZCn1 a (TauCeti.partialDerivZCn1 c (TauCeti.partialDerivZCn1 b Θ)) x :=
        partialDerivZCn1_comm hΘ_ab c a
    _ = TauCeti.partialDerivZCn1 a (TauCeti.partialDerivZCn1 b (TauCeti.partialDerivZCn1 c Θ)) x :=
        by
          have hev : TauCeti.partialDerivZCn1 c (TauCeti.partialDerivZCn1 b Θ) =ᶠ[𝓝 x]
              TauCeti.partialDerivZCn1 b (TauCeti.partialDerivZCn1 c Θ) :=
            hΘx.eventually_analyticAt.mono fun _ hx' ↦ partialDerivZCn1_comm hx' c b
          rw [TauCeti.partialDerivZCn1_def, TauCeti.dirDeriv_eventuallyEq_eq hev,
            ← TauCeti.partialDerivZCn1_def]
    _ = TauCeti.partialDerivZCn1 b (TauCeti.partialDerivZCn1 a (TauCeti.partialDerivZCn1 c Θ)) x :=
        (partialDerivZCn1_comm (TauCeti.analyticAt_partialDerivZCn1 hΘx c) b a).symm

/-- **Equivalence of `IsSegreHachtroudiFlatAt` at `0` with Hachtroudi flatness of `∂_p^2 Φ`.** -/
theorem isSegreHachtroudiFlatAt_iff_jetPartialP {n : ℕ}
    {Θ : (Fin n → ℂ) × (Fin (n + 1) → ℂ) → ℂ}
    {eJ : OpenPartialHomeomorph ((Fin n → ℂ) × (Fin (n + 1) → ℂ))
      ((Fin n → ℂ) × ℂ × (Fin n → ℂ))}
    (heJ_coe : (eJ : _ → _) = segreJetMap n Θ)
    (h0_src : (0 : (Fin n → ℂ) × (Fin (n + 1) → ℂ)) ∈ eJ.source)
    (hsrc : ∀ x ∈ eJ.source, AnalyticAt ℂ Θ x ∧ TauCeti.IsLeviNondegenerateCn1At n Θ x)
    (heJ_an : AnalyticOnNhd ℂ eJ eJ.source)
    (heJ_symm_an : AnalyticOnNhd ℂ eJ.symm eJ.target) :
    let Φ : Fin n → Fin n → (Fin n → ℂ) × ℂ × (Fin n → ℂ) → ℂ :=
      fun a b y ↦ TauCeti.partialDerivZCn1 a (TauCeti.partialDerivZCn1 b Θ) (eJ.symm y)
    PaperLib.Geometry.CRHypersurface.IsSegreHachtroudiFlatAt n Θ 0 ↔
      ∀ k₁ k₂ l₁ l₂ : Fin n,
        (fun y ↦ PaperLib.Geometry.CRHypersurface.hachtroudiOperator
          (fun a b c d ↦ jetPartialP c (jetPartialP d (Φ a b)) y) k₁ k₂ l₁ l₂) =ᶠ[𝓝 (eJ 0)] 0 := by
  intro Φ
  have hy₀_tgt : eJ 0 ∈ eJ.target := eJ.map_source h0_src
  have hsymm_y₀ : eJ.symm (eJ 0) = 0 := eJ.left_inv h0_src
  have h2nd_eq : ∀ y ∈ eJ.target, ∀ a b c d : Fin n,
      PaperLib.Geometry.CRHypersurface.segreCofactorDerivCn1 n Θ c
        (PaperLib.Geometry.CRHypersurface.segreCofactorDerivCn1 n Θ d
          (TauCeti.partialDerivZCn1 a (TauCeti.partialDerivZCn1 b Θ))) (eJ.symm y) =
        jetPartialP c (jetPartialP d (Φ a b)) y := by
    intro y hy a b c d
    let F_ab := TauCeti.partialDerivZCn1 a (TauCeti.partialDerivZCn1 b Θ)
    have h1_ev : ((PaperLib.Geometry.CRHypersurface.segreCofactorDerivCn1 n Θ d F_ab) ∘ eJ.symm)
        =ᶠ[𝓝 y] jetPartialP d (Φ a b) := by
      filter_upwards [eJ.open_target.mem_nhds hy] with y' hy'
      have hΘx' := (hsrc (eJ.symm y') (eJ.map_target hy')).1
      have hFab_x' : AnalyticAt ℂ F_ab (eJ.symm y') :=
        TauCeti.analyticAt_partialDerivZCn1 (TauCeti.analyticAt_partialDerivZCn1 hΘx' b) a
      exact segreCofactorDerivCn1_eq_jetPartialP heJ_coe hsrc heJ_symm_an hy' hFab_x' d
    obtain ⟨hΘx, hΔx⟩ := hsrc (eJ.symm y) (eJ.map_target hy)
    have hFab_x : AnalyticAt ℂ F_ab (eJ.symm y) :=
      TauCeti.analyticAt_partialDerivZCn1 (TauCeti.analyticAt_partialDerivZCn1 hΘx b) a
    have hD1_an : AnalyticAt ℂ
        (PaperLib.Geometry.CRHypersurface.segreCofactorDerivCn1 n Θ d F_ab) (eJ.symm y) :=
      PaperLib.Geometry.CRHypersurface.analyticAt_segreCofactorDerivCn1 hΘx hFab_x hΔx d
    rw [segreCofactorDerivCn1_eq_jetPartialP heJ_coe hsrc heJ_symm_an hy hD1_an c]
    exact (jetPartialP_eventuallyEq c h1_ev).self_of_nhds
  rw [PaperLib.Geometry.CRHypersurface.isSegreHachtroudiFlatAt_iff]
  refine ⟨fun hflat k₁ k₂ l₁ l₂ ↦ ?_, fun hjet ↦ ?_⟩
  · have hlim : Tendsto eJ.symm (𝓝 (eJ 0)) (𝓝 0) := by
      have hc : ContinuousAt eJ.symm (eJ 0) := (heJ_symm_an (eJ 0) hy₀_tgt).continuousAt
      have h := hc.tendsto
      rwa [hsymm_y₀] at h
    filter_upwards [eJ.open_target.mem_nhds hy₀_tgt, hlim.eventually (hflat.2.2 k₁ k₂ l₁ l₂)]
      with y hy hfy
    have hfun : (fun a b c d : Fin n ↦ jetPartialP c (jetPartialP d (Φ a b)) y) =
        fun a b c d ↦ PaperLib.Geometry.CRHypersurface.segreCofactorDerivCn1 n Θ c
          (PaperLib.Geometry.CRHypersurface.segreCofactorDerivCn1 n Θ d
            (TauCeti.partialDerivZCn1 a (TauCeti.partialDerivZCn1 b Θ))) (eJ.symm y) := by
      ext a b c d; exact (h2nd_eq y hy a b c d).symm
    rw [hfun, ← PaperLib.Geometry.CRHypersurface.segreHachtroudiCurvature_def]
    exact hfy
  · refine ⟨(hsrc 0 h0_src).1, (hsrc 0 h0_src).2, fun k₁ k₂ l₁ l₂ ↦ ?_⟩
    have hc : ContinuousAt eJ 0 := (heJ_an 0 h0_src).continuousAt
    filter_upwards [eJ.open_source.mem_nhds h0_src, hc.eventually (hjet k₁ k₂ l₁ l₂)]
      with x hx hfx
    have hy : eJ x ∈ eJ.target := eJ.map_source hx
    have hleft : eJ.symm (eJ x) = x := eJ.left_inv hx
    have hfun : (fun a b c d : Fin n ↦
        PaperLib.Geometry.CRHypersurface.segreCofactorDerivCn1 n Θ c
          (PaperLib.Geometry.CRHypersurface.segreCofactorDerivCn1 n Θ d
            (TauCeti.partialDerivZCn1 a (TauCeti.partialDerivZCn1 b Θ))) x) =
        fun a b c d ↦ jetPartialP c (jetPartialP d (Φ a b)) (eJ x) := by
      ext a b c d
      simpa [hleft] using h2nd_eq (eJ x) hy a b c d
    rw [PaperLib.Geometry.CRHypersurface.segreHachtroudiCurvature_def, hfun]
    exact hfx

/-- **Scalar `n = 1` equivalence of `IsSegreSphericalAt` at `0` with `∂_p^4 (Φ 0 0) =ᶠ 0`.** -/
theorem isSegreSphericalAt_iff_jetPartialP_four
    {Θ₂ : ℂ × ℂ × ℂ → ℂ}
    {eJ : OpenPartialHomeomorph ((Fin 1 → ℂ) × (Fin 2 → ℂ))
      ((Fin 1 → ℂ) × ℂ × (Fin 1 → ℂ))}
    (heJ_coe : (eJ : _ → _) = segreJetMap 1 (Θ₂ ∘ TauCeti.equivFinOneGraphArg))
    (h0_src : (0 : (Fin 1 → ℂ) × (Fin 2 → ℂ)) ∈ eJ.source)
    (hsrc : ∀ x ∈ eJ.source,
      AnalyticAt ℂ (Θ₂ ∘ TauCeti.equivFinOneGraphArg) x ∧
        TauCeti.IsLeviNondegenerateCn1At 1 (Θ₂ ∘ TauCeti.equivFinOneGraphArg) x)
    (heJ_an : AnalyticOnNhd ℂ eJ eJ.source)
    (heJ_symm_an : AnalyticOnNhd ℂ eJ.symm eJ.target) :
    let Θ := Θ₂ ∘ TauCeti.equivFinOneGraphArg
    let Φ : Fin 1 → Fin 1 → (Fin 1 → ℂ) × ℂ × (Fin 1 → ℂ) → ℂ :=
      fun a b y ↦ TauCeti.partialDerivZCn1 a (TauCeti.partialDerivZCn1 b Θ) (eJ.symm y)
    PaperLib.Geometry.CRHypersurface.IsSegreSphericalAt Θ₂ 0 ↔
      jetPartialP 0 (jetPartialP 0 (jetPartialP 0 (jetPartialP 0 (Φ 0 0)))) =ᶠ[𝓝 (eJ 0)] 0 := by
  intro Θ Φ
  have hy₀_tgt : eJ 0 ∈ eJ.target := eJ.map_source h0_src
  have hsymm_y₀ : eJ.symm (eJ 0) = 0 := eJ.left_inv h0_src
  have hdirZ : TauCeti.equivFinOneGraphArg (TauCeti.dirZCn1 0) = TauCeti.dirZ := by
    rw [TauCeti.equivFinOneGraphArg_apply, TauCeti.dirZ_def]; simp
  have hzz_eq : TauCeti.partialDerivZCn1 0 (TauCeti.partialDerivZCn1 0 Θ) =
      (TauCeti.partialDerivC3 2 0 0 Θ₂) ∘ TauCeti.equivFinOneGraphArg := by
    have h1 : TauCeti.partialDerivZCn1 0 Θ =
        (TauCeti.partialDerivC3 1 0 0 Θ₂) ∘ TauCeti.equivFinOneGraphArg := by
      ext x
      rw [TauCeti.partialDerivZCn1_def, Function.comp_apply,
        TauCeti.partialDerivC3_one_zero_zero_eq,
        TauCeti.dirDeriv_comp_equivFinOneGraphArg, hdirZ]
    ext x
    rw [h1, TauCeti.partialDerivZCn1_def, Function.comp_apply,
      congr_fun (TauCeti.partialDerivC3_succ_z 1 0 0 Θ₂) (TauCeti.equivFinOneGraphArg x),
      TauCeti.dirDeriv_comp_equivFinOneGraphArg, hdirZ]
  let F₀ := TauCeti.partialDerivZCn1 0 (TauCeti.partialDerivZCn1 0 Θ)
  let F₁ := PaperLib.Geometry.CRHypersurface.segreCofactorDerivCn1 1 Θ 0 F₀
  let F₂ := PaperLib.Geometry.CRHypersurface.segreCofactorDerivCn1 1 Θ 0 F₁
  let F₃ := PaperLib.Geometry.CRHypersurface.segreCofactorDerivCn1 1 Θ 0 F₂
  let F₄ := PaperLib.Geometry.CRHypersurface.segreCofactorDerivCn1 1 Θ 0 F₃
  have hF₄_c2 : ∀ x : (Fin 1 → ℂ) × (Fin 2 → ℂ),
      F₄ x = PaperLib.Geometry.CRHypersurface.segreDerivC2 Θ₂
        (PaperLib.Geometry.CRHypersurface.segreDerivC2 Θ₂
          (PaperLib.Geometry.CRHypersurface.segreDerivC2 Θ₂
            (PaperLib.Geometry.CRHypersurface.segreDerivC2 Θ₂
              (TauCeti.partialDerivC3 2 0 0 Θ₂)))) (TauCeti.equivFinOneGraphArg x) := by
    have h1 : F₁ = (PaperLib.Geometry.CRHypersurface.segreDerivC2 Θ₂
        (TauCeti.partialDerivC3 2 0 0 Θ₂)) ∘ TauCeti.equivFinOneGraphArg := by
      ext x
      change PaperLib.Geometry.CRHypersurface.segreCofactorDerivCn1 1 Θ 0 F₀ x = _
      rw [show F₀ = _ from hzz_eq,
        PaperLib.Geometry.CRHypersurface.segreCofactorDerivCn1_one_comp_equivFinOneGraphArg,
        Function.comp_apply, TauCeti.equivFinOneGraphArg_apply]
    have h2 : F₂ = (PaperLib.Geometry.CRHypersurface.segreDerivC2 Θ₂
        (PaperLib.Geometry.CRHypersurface.segreDerivC2 Θ₂
          (TauCeti.partialDerivC3 2 0 0 Θ₂))) ∘ TauCeti.equivFinOneGraphArg := by
      ext x
      change PaperLib.Geometry.CRHypersurface.segreCofactorDerivCn1 1 Θ 0 F₁ x = _
      rw [h1, PaperLib.Geometry.CRHypersurface.segreCofactorDerivCn1_one_comp_equivFinOneGraphArg,
        Function.comp_apply, TauCeti.equivFinOneGraphArg_apply]
    have h3 : F₃ = (PaperLib.Geometry.CRHypersurface.segreDerivC2 Θ₂
        (PaperLib.Geometry.CRHypersurface.segreDerivC2 Θ₂
          (PaperLib.Geometry.CRHypersurface.segreDerivC2 Θ₂
            (TauCeti.partialDerivC3 2 0 0 Θ₂)))) ∘ TauCeti.equivFinOneGraphArg := by
      ext x
      change PaperLib.Geometry.CRHypersurface.segreCofactorDerivCn1 1 Θ 0 F₂ x = _
      rw [h2, PaperLib.Geometry.CRHypersurface.segreCofactorDerivCn1_one_comp_equivFinOneGraphArg,
        Function.comp_apply, TauCeti.equivFinOneGraphArg_apply]
    intro x
    change PaperLib.Geometry.CRHypersurface.segreCofactorDerivCn1 1 Θ 0 F₃ x = _
    rw [h3, PaperLib.Geometry.CRHypersurface.segreCofactorDerivCn1_one_comp_equivFinOneGraphArg,
      TauCeti.equivFinOneGraphArg_apply]
  have hF_an : ∀ x ∈ eJ.source,
      AnalyticAt ℂ F₀ x ∧ AnalyticAt ℂ F₁ x ∧ AnalyticAt ℂ F₂ x ∧ AnalyticAt ℂ F₃ x := by
    intro x hx
    obtain ⟨hΘx, hΔx⟩ := hsrc x hx
    have h0' : AnalyticAt ℂ F₀ x :=
      TauCeti.analyticAt_partialDerivZCn1 (TauCeti.analyticAt_partialDerivZCn1 hΘx 0) 0
    have h1' : AnalyticAt ℂ F₁ x :=
      PaperLib.Geometry.CRHypersurface.analyticAt_segreCofactorDerivCn1 hΘx h0' hΔx 0
    have h2' : AnalyticAt ℂ F₂ x :=
      PaperLib.Geometry.CRHypersurface.analyticAt_segreCofactorDerivCn1 hΘx h1' hΔx 0
    have h3' : AnalyticAt ℂ F₃ x :=
      PaperLib.Geometry.CRHypersurface.analyticAt_segreCofactorDerivCn1 hΘx h2' hΔx 0
    exact ⟨h0', h1', h2', h3'⟩
  have h4_jet : ∀ y ∈ eJ.target,
      F₄ (eJ.symm y) = jetPartialP 0 (jetPartialP 0 (jetPartialP 0 (jetPartialP 0 (Φ 0 0)))) y := by
    have h1_ev : ∀ y ∈ eJ.target, (F₁ ∘ eJ.symm) y = jetPartialP 0 (Φ 0 0) y := fun y hy ↦
      segreCofactorDerivCn1_eq_jetPartialP heJ_coe hsrc heJ_symm_an hy
        (hF_an _ (eJ.map_target hy)).1 0
    have h2_ev : ∀ y ∈ eJ.target, (F₂ ∘ eJ.symm) y = jetPartialP 0 (jetPartialP 0 (Φ 0 0)) y :=
      fun y hy ↦ by
        change PaperLib.Geometry.CRHypersurface.segreCofactorDerivCn1 1 Θ 0 F₁ (eJ.symm y) = _
        rw [segreCofactorDerivCn1_eq_jetPartialP heJ_coe hsrc heJ_symm_an hy
          (hF_an _ (eJ.map_target hy)).2.1 0]
        exact (jetPartialP_eventuallyEq 0
          (Filter.eventually_of_mem (eJ.open_target.mem_nhds hy) h1_ev)).self_of_nhds
    have h3_ev : ∀ y ∈ eJ.target,
        (F₃ ∘ eJ.symm) y = jetPartialP 0 (jetPartialP 0 (jetPartialP 0 (Φ 0 0))) y :=
      fun y hy ↦ by
        change PaperLib.Geometry.CRHypersurface.segreCofactorDerivCn1 1 Θ 0 F₂ (eJ.symm y) = _
        rw [segreCofactorDerivCn1_eq_jetPartialP heJ_coe hsrc heJ_symm_an hy
          (hF_an _ (eJ.map_target hy)).2.2.1 0]
        exact (jetPartialP_eventuallyEq 0
          (Filter.eventually_of_mem (eJ.open_target.mem_nhds hy) h2_ev)).self_of_nhds
    intro y hy
    change PaperLib.Geometry.CRHypersurface.segreCofactorDerivCn1 1 Θ 0 F₃ (eJ.symm y) = _
    rw [segreCofactorDerivCn1_eq_jetPartialP heJ_coe hsrc heJ_symm_an hy
      (hF_an _ (eJ.map_target hy)).2.2.2 0]
    exact (jetPartialP_eventuallyEq 0
      (Filter.eventually_of_mem (eJ.open_target.mem_nhds hy) h3_ev)).self_of_nhds
  rw [PaperLib.Geometry.CRHypersurface.isSegreSphericalAt_iff]
  refine ⟨fun hsph ↦ ?_, fun hjet ↦ ?_⟩
  · have hlim : Tendsto (TauCeti.equivFinOneGraphArg ∘ eJ.symm) (𝓝 (eJ 0)) (𝓝 0) := by
      have hc : ContinuousAt (TauCeti.equivFinOneGraphArg ∘ eJ.symm) (eJ 0) :=
        TauCeti.equivFinOneGraphArg.continuous.continuousAt.comp
          (heJ_symm_an (eJ 0) hy₀_tgt).continuousAt
      have h0_pt : (TauCeti.equivFinOneGraphArg ∘ eJ.symm) (eJ 0) = 0 := by simp [hsymm_y₀]
      have h := hc.tendsto
      rwa [h0_pt] at h
    filter_upwards [eJ.open_target.mem_nhds hy₀_tgt, hlim.eventually hsph.2.2]
      with y hy hy_s
    rw [← h4_jet y hy, hF₄_c2]
    exact hy_s
  · obtain ⟨hΘ0_an, hΘ0_levi⟩ := hsrc 0 h0_src
    have hΘ₂_an : AnalyticAt ℂ Θ₂ 0 :=
      (hΘ0_an.comp_of_eq (TauCeti.equivFinOneGraphArg.symm.analyticAt 0) (map_zero _)).congr
        (Eventually.of_forall fun z ↦ by simp)
    have hΘ₂_levi : TauCeti.IsLeviNondegenerateC2At Θ₂ 0 := by
      have h := (TauCeti.isLeviNondegenerateCn1At_one_comp_equivFinOneGraphArg_iff Θ₂ 0).mp
        hΘ0_levi
      rwa [map_zero] at h
    refine ⟨hΘ₂_an, hΘ₂_levi, ?_⟩
    have hlim : Tendsto (eJ ∘ TauCeti.equivFinOneGraphArg.symm) (𝓝 0) (𝓝 (eJ 0)) := by
      have hc : ContinuousAt (eJ ∘ TauCeti.equivFinOneGraphArg.symm) 0 :=
        (heJ_an 0 h0_src).continuousAt.comp_of_eq
          TauCeti.equivFinOneGraphArg.symm.continuous.continuousAt (map_zero _)
      have h0_pt : (eJ ∘ TauCeti.equivFinOneGraphArg.symm) 0 = eJ 0 := by simp
      have h := hc.tendsto
      rwa [h0_pt] at h
    have hsrc_c3 : ∀ᶠ z : ℂ × ℂ × ℂ in 𝓝 0, TauCeti.equivFinOneGraphArg.symm z ∈ eJ.source := by
      have hlim_symm : Tendsto TauCeti.equivFinOneGraphArg.symm (𝓝 0) (𝓝 0) := by
        simpa using TauCeti.equivFinOneGraphArg.symm.continuous.tendsto 0
      exact hlim_symm.eventually (eJ.open_source.mem_nhds h0_src)
    filter_upwards [hsrc_c3, hlim.eventually hjet] with z hz_src hz_jet
    let x := TauCeti.equivFinOneGraphArg.symm z
    have hxz : TauCeti.equivFinOneGraphArg x = z :=
      TauCeti.equivFinOneGraphArg.apply_symm_apply z
    have hy : eJ x ∈ eJ.target := eJ.map_source hz_src
    have hleft : eJ.symm (eJ x) = x := eJ.left_inv hz_src
    have hval := h4_jet (eJ x) hy
    rw [hleft, hF₄_c2, hxz] at hval
    exact hval.trans hz_jet

end SegreJetBiholomorphism

end PaperLib.Geometry.Complex.CRHypersurface
