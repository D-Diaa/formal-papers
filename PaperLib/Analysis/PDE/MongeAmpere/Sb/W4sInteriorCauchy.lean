/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.PDE.MongeAmpere.Sb.W4sInterior

import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.Topology.Instances.Matrix

/-!
# Interior `W^{4,s}` (`s > n`) Difference Estimate and Cauchy Convergence

Proves:
1. `exists_lpNorm_iteratedFDeriv_four_compact_sub_le_sb`: quantitative interior `L^s(K)`
   difference bound for `D⁴(u₁ - u₂)` in terms of `‖D²(g₁ - g₂)‖_{L^s(Ω)}` and
   `‖u₁ - u₂‖_{C³(Ω)}`.
2. `tendsto_lpNorm_iteratedFDeriv_four_compact_sub_sb`: interior `L^s(K)` Cauchy convergence of
   `D⁴ u_k` when `u_k` is Cauchy in `C³(Ω)` and `g_k` is Cauchy in `W^{2,s}(Ω)`.
-/

public section

noncomputable section

open PaperLib.PDE (mongeAmpereCofactor mongeAmpereCofactor_def mongeAmpereDet mongeAmpereHessian
  mongeAmpereHessian_apply)
open Filter InnerProductSpace Matrix MeasureTheory Metric Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace TauCeti.PDE

section DifferenceAndCauchy

private lemma abs_fderiv_fderiv_vp_sub_le {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {u₁ u₂ : EuclideanSpace ℝ (Fin n) → ℝ} (hu₁ : ContDiffOn ℝ 3 u₁ Ω)
    (hu₂ : ContDiffOn ℝ 3 u₂ Ω)
    {δ3 : ℝ}
    (hdiff3 : ∀ x ∈ Ω, ‖iteratedFDeriv ℝ 3 u₁ x - iteratedFDeriv ℝ 3 u₂ x‖ ≤ δ3)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ Ω) (p i j : Fin n) :
    let ep : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single p 1
    let vp₁ : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ fderiv ℝ u₁ z ep
    let vp₂ : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ fderiv ℝ u₂ z ep
    |fderiv ℝ (fderiv ℝ vp₁) y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) -
      fderiv ℝ (fderiv ℝ vp₂) y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)| ≤
      δ3 := by
  intro ep vp₁ vp₂
  have h3eq : ∀ {u : EuclideanSpace ℝ (Fin n) → ℝ}, ContDiffOn ℝ 3 u Ω →
      fderiv ℝ (fderiv ℝ (fun z ↦ fderiv ℝ u z ep)) y
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
        iteratedFDeriv ℝ 3 u y ![ep, EuclideanSpace.single i 1, EuclideanSpace.single j 1] :=
    fun {u} hu ↦ by
      have h := hasDerivAt_snd_partial_eq_gen hΩ hu hy p i j
      have hγ0 : y + (0 : ℝ) • ep = y := by simp
      have h2_eq : ∀ z, fderiv ℝ (fderiv ℝ u) z
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
          iteratedFDeriv ℝ 2 u z ![EuclideanSpace.single i 1, EuclideanSpace.single j 1] :=
        fun z ↦ by simp [iteratedFDeriv_two_apply]
      have h' : HasDerivAt (fun t : ℝ ↦ fderiv ℝ (fderiv ℝ u) (y + t • ep)
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
          (iteratedFDeriv ℝ 3 u y ![ep, EuclideanSpace.single i 1, EuclideanSpace.single j 1])
          0 := by
        simp_rw [h2_eq]
        have hu2_cd : ContDiffAt ℝ 1 (iteratedFDeriv ℝ 2 u) y := by
          have h3c : ContDiffAt ℝ ((1 : ℕ) + 2 : ℕ) u y := by
            simpa using hu.contDiffAt (hΩ.mem_nhds hy)
          exact h3c.iteratedFDeriv_right (m := 1) le_rfl
        have hfd := (hu2_cd.differentiableAt one_ne_zero).hasFDerivAt
        let ev2 : ContinuousMultilinearMap ℝ
            (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin n)) ℝ →L[ℝ] ℝ :=
          ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin n)) ℝ
            ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]
        have hfd0 : HasFDerivAt (ev2 ∘ iteratedFDeriv ℝ 2 u)
            (ev2.comp (fderiv ℝ (iteratedFDeriv ℝ 2 u) y)) (y + (0 : ℝ) • ep) := by
          rw [hγ0]; exact ev2.hasFDerivAt.comp y hfd
        have hγ : HasDerivAt (fun t : ℝ ↦ y + t • ep) ep 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ep).const_add y
        refine ((hfd0.comp_hasDerivAt 0 hγ).congr_deriv ?_).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ rfl)
        rw [iteratedFDeriv_succ_apply_left]
        have htail : Fin.tail ![ep, EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single j 1] =
            ![EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single j 1] := rfl
        change (ev2.comp (fderiv ℝ (iteratedFDeriv ℝ 2 u) y)) ep = _
        simp [ev2, htail]
      exact h.unique h'
  rw [h3eq hu₁, h3eq hu₂]
  have heq :
      iteratedFDeriv ℝ 3 u₁ y ![ep, EuclideanSpace.single i 1, EuclideanSpace.single j 1] -
        iteratedFDeriv ℝ 3 u₂ y ![ep, EuclideanSpace.single i 1, EuclideanSpace.single j 1] =
      (iteratedFDeriv ℝ 3 u₁ y - iteratedFDeriv ℝ 3 u₂ y)
        ![ep, EuclideanSpace.single i 1, EuclideanSpace.single j 1] := rfl
  rw [heq]
  calc |(iteratedFDeriv ℝ 3 u₁ y - iteratedFDeriv ℝ 3 u₂ y)
          ![ep, EuclideanSpace.single i 1, EuclideanSpace.single j 1]|
      ≤ ‖iteratedFDeriv ℝ 3 u₁ y - iteratedFDeriv ℝ 3 u₂ y‖ * ∏ k : Fin 3,
          ‖![ep, EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single j 1] k‖ :=
        (iteratedFDeriv ℝ 3 u₁ y - iteratedFDeriv ℝ 3 u₂ y).le_opNorm _
    _ = ‖iteratedFDeriv ℝ 3 u₁ y - iteratedFDeriv ℝ 3 u₂ y‖ := by
        simp [ep, Fin.prod_univ_three, PiLp.norm_single]
    _ ≤ δ3 := hdiff3 y hy

private lemma mongeAmpereCofactor_sub_abs_le {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u₁ u₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    {M2 δ2 : ℝ} (hM2 : 1 ≤ M2) (hδ2 : 0 ≤ δ2)
    (hu₁2 : ∀ x ∈ Ω, ‖iteratedFDeriv ℝ 2 u₁ x‖ ≤ M2)
    (hu₂2 : ∀ x ∈ Ω, ‖iteratedFDeriv ℝ 2 u₂ x‖ ≤ M2)
    (hdiff2 : ∀ x ∈ Ω, ‖iteratedFDeriv ℝ 2 u₁ x - iteratedFDeriv ℝ 2 u₂ x‖ ≤ δ2)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ Ω) (i j : Fin n) :
    |mongeAmpereCofactor u₁ y i j - mongeAmpereCofactor u₂ y i j| ≤
      (Nat.factorial n : ℝ) * (n : ℝ) * M2 ^ (n - 1) * δ2 := by
  rw [mongeAmpereCofactor_def, mongeAmpereCofactor_def]
  have hA : ∀ {u : EuclideanSpace ℝ (Fin n) → ℝ},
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
  have hdiff : ∀ r c : Fin n,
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
  exact abs_sub_adjugate_le hM2 hδ2 (hA hu₁2) (hA hu₂2) hdiff i j

private lemma f_diff_rhs_lpNorm_le_sb {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {s : ℝ≥0∞} [Fact (1 ≤ s)] (hs_top : s ≠ ⊤)
    {x₀ : EuclideanSpace ℝ (Fin n)} {R : ℝ} (hball : closedBall x₀ R ⊆ Ω)
    {u₁ u₂ g₁ g₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu₁ : ContDiffOn ℝ 4 u₁ Ω) (hu₂ : ContDiffOn ℝ 4 u₂ Ω)
    (hg₁ : ContDiffOn ℝ 2 g₁ Ω) (hg₂ : ContDiffOn ℝ 2 g₂ Ω)
    {M2 M3 M_u2_4 δ2 δ3 δg2 : ℝ}
    (hM2 : 1 ≤ M2) (hM3 : 0 ≤ M3) (_hMu2 : 0 ≤ M_u2_4) (hδ2 : 0 ≤ δ2) (hδ3 : 0 ≤ δ3)
    (hδg2 : 0 ≤ δg2)
    (hu₁2 : ∀ x ∈ Ω, ‖iteratedFDeriv ℝ 2 u₁ x‖ ≤ M2)
    (hu₂2 : ∀ x ∈ Ω, ‖iteratedFDeriv ℝ 2 u₂ x‖ ≤ M2)
    (hu₁3 : ∀ x ∈ Ω, ‖iteratedFDeriv ℝ 3 u₁ x‖ ≤ M3)
    (hu₂3 : ∀ x ∈ Ω, ‖iteratedFDeriv ℝ 3 u₂ x‖ ≤ M3)
    (hdiff2 : ∀ x ∈ Ω, ‖iteratedFDeriv ℝ 2 u₁ x - iteratedFDeriv ℝ 2 u₂ x‖ ≤ δ2)
    (hdiff3 : ∀ x ∈ Ω, ‖iteratedFDeriv ℝ 3 u₁ x - iteratedFDeriv ℝ 3 u₂ x‖ ≤ δ3)
    (hu₂4_lp : lpNorm (iteratedFDeriv ℝ 4 u₂) s (volume.restrict (ball x₀ R)) ≤ M_u2_4)
    (hg_diff :
      eLpNorm (iteratedFDeriv ℝ 2 (g₁ - g₂)) s (volume.restrict Ω) ≤ ENNReal.ofReal δg2)
    (p q : Fin n) :
    let ep : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single p 1
    let eq_ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single q 1
    let vp : (EuclideanSpace ℝ (Fin n) → ℝ) → EuclideanSpace ℝ (Fin n) → ℝ :=
      fun u z ↦ fderiv ℝ u z ep
    let vq : (EuclideanSpace ℝ (Fin n) → ℝ) → EuclideanSpace ℝ (Fin n) → ℝ :=
      fun u z ↦ fderiv ℝ u z eq_
    let vpq : (EuclideanSpace ℝ (Fin n) → ℝ) → EuclideanSpace ℝ (Fin n) → ℝ :=
      fun u z ↦ fderiv ℝ (vp u) z eq_
    let C' : (EuclideanSpace ℝ (Fin n) → ℝ) →
        EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ :=
      fun u y i j ↦
        (((mongeAmpereHessian u y).updateRow j (Pi.single i 1)).adjugate *
          Matrix.of (fun r c ↦ if r = j then 0 else fderiv ℝ (fderiv ℝ (vq u)) y
            (EuclideanSpace.single r 1) (EuclideanSpace.single c 1))).trace
    let f_diff : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦
      (fderiv ℝ (fun z ↦ fderiv ℝ g₁ z ep) y eq_ -
        fderiv ℝ (fun z ↦ fderiv ℝ g₂ z ep) y eq_) -
      ∑ i : Fin n, ∑ j : Fin n,
        (mongeAmpereCofactor u₁ y i j - mongeAmpereCofactor u₂ y i j) *
          fderiv ℝ (fderiv ℝ (vpq u₂)) y
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) -
      ∑ i : Fin n, ∑ j : Fin n,
        (C' u₁ y i j * fderiv ℝ (fderiv ℝ (vp u₁)) y
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) -
          C' u₂ y i j * fderiv ℝ (fderiv ℝ (vp u₂)) y
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
    let C_cof : ℝ := (n : ℝ) ^ 2 * ((Nat.factorial n : ℝ) * (n : ℝ) * M2 ^ (n - 1))
    let C_der : ℝ := (n : ℝ) ^ 2 * ((n : ℝ) ^ 2 * ((Nat.factorial n : ℝ) *
      ((n : ℝ) * M2 ^ (n - 1) * M3 * M3 + 2 * M2 ^ n * M3)))
    lpNorm f_diff s (volume.restrict (ball x₀ R)) ≤
      δg2 + C_cof * δ2 * M_u2_4 +
        C_der * (δ2 + δ3) * (volume.real (ball x₀ R)) ^ (s.toReal)⁻¹ := by
  intro ep eq_ vp vq vpq C' f_diff C_cof C_der
  have hball_Ω : ball x₀ R ⊆ Ω := ball_subset_closedBall.trans hball
  let d1 : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦
    fderiv ℝ (fun z ↦ fderiv ℝ g₁ z ep) y eq_ -
      fderiv ℝ (fun z ↦ fderiv ℝ g₂ z ep) y eq_
  let d2 : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦
    -∑ i : Fin n, ∑ j : Fin n,
      (mongeAmpereCofactor u₁ y i j - mongeAmpereCofactor u₂ y i j) *
        fderiv ℝ (fderiv ℝ (vpq u₂)) y
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
  let d3 : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦
    -∑ i : Fin n, ∑ j : Fin n,
      (C' u₁ y i j * fderiv ℝ (fderiv ℝ (vp u₁)) y
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) -
        C' u₂ y i j * fderiv ℝ (fderiv ℝ (vp u₂)) y
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
  have hf_split : f_diff = d1 + (d2 + d3) := by
    ext y; simp [f_diff, d1, d2, d3, sub_eq_add_neg, add_assoc]
  have hd1_eq : ∀ y ∈ Ω, d1 y = iteratedFDeriv ℝ 2 (g₁ - g₂) y ![eq_, ep] :=
    fun y hy ↦ by
    have hg1_2 := (hg₁.fderiv_of_isOpen (m := 1) hΩ (by norm_num)).contDiffAt (hΩ.mem_nhds hy)
    have hg2_2 := (hg₂.fderiv_of_isOpen (m := 1) hΩ (by norm_num)).contDiffAt (hΩ.mem_nhds hy)
    have hdiff_g : ContDiffOn ℝ 2 (g₁ - g₂) Ω := hg₁.sub hg₂
    have hdg_2 :=
      (hdiff_g.fderiv_of_isOpen (m := 1) hΩ (by norm_num)).contDiffAt (hΩ.mem_nhds hy)
    have ev12 : (fun z ↦ fderiv ℝ (g₁ - g₂) z ep) =ᶠ[𝓝 y]
        fun z ↦ fderiv ℝ g₁ z ep - fderiv ℝ g₂ z ep := by
      filter_upwards [hΩ.mem_nhds hy] with z hz
      have a1 := ((hg₁.contDiffAt (hΩ.mem_nhds hz)).differentiableAt (by norm_num)).hasFDerivAt
      have a2 := ((hg₂.contDiffAt (hΩ.mem_nhds hz)).differentiableAt (by norm_num)).hasFDerivAt
      rw [(a1.sub a2).fderiv]; simp
    have hdp1 := ((ContinuousLinearMap.apply ℝ ℝ ep).hasFDerivAt.comp y
      (hg1_2.differentiableAt one_ne_zero).hasFDerivAt)
    have hdp2 := ((ContinuousLinearMap.apply ℝ ℝ ep).hasFDerivAt.comp y
      (hg2_2.differentiableAt one_ne_zero).hasFDerivAt)
    have hdp := ((ContinuousLinearMap.apply ℝ ℝ ep).hasFDerivAt.comp y
      (hdg_2.differentiableAt one_ne_zero).hasFDerivAt)
    have hsub : fderiv ℝ (fun z ↦ fderiv ℝ (g₁ - g₂) z ep) y eq_ =
        fderiv ℝ (fun z ↦ fderiv ℝ g₁ z ep) y eq_ -
          fderiv ℝ (fun z ↦ fderiv ℝ g₂ z ep) y eq_ := by
      rw [ev12.fderiv_eq]
      have hd_sub : fderiv ℝ (fun z ↦ fderiv ℝ g₁ z ep - fderiv ℝ g₂ z ep) y =
          (ContinuousLinearMap.apply ℝ ℝ ep).comp (fderiv ℝ (fderiv ℝ g₁) y) -
            (ContinuousLinearMap.apply ℝ ℝ ep).comp (fderiv ℝ (fderiv ℝ g₂) y) :=
        (hdp1.sub hdp2).fderiv
      rw [hd_sub]
      change ((ContinuousLinearMap.apply ℝ ℝ ep).comp (fderiv ℝ (fderiv ℝ g₁) y) eq_ -
        (ContinuousLinearMap.apply ℝ ℝ ep).comp (fderiv ℝ (fderiv ℝ g₂) y) eq_) =
        fderiv ℝ (⇑(ContinuousLinearMap.apply ℝ ℝ ep) ∘ fderiv ℝ g₁) y eq_ -
          fderiv ℝ (⇑(ContinuousLinearMap.apply ℝ ℝ ep) ∘ fderiv ℝ g₂) y eq_
      rw [hdp1.fderiv, hdp2.fderiv]
    have heq_i : fderiv ℝ (fun z ↦ fderiv ℝ (g₁ - g₂) z ep) y eq_ =
        iteratedFDeriv ℝ 2 (g₁ - g₂) y ![eq_, ep] := by
      change fderiv ℝ (⇑(ContinuousLinearMap.apply ℝ ℝ ep) ∘ fderiv ℝ (g₁ - g₂)) y eq_ = _
      rw [hdp.fderiv]
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
        iteratedFDeriv_two_apply]
      rfl
    exact hsub.symm.trans heq_i
  have hd1_cd : ContinuousOn d1 Ω := by
    have hcd : ContDiffOn ℝ 0 (fun y ↦ iteratedFDeriv ℝ 2 (g₁ - g₂) y ![eq_, ep]) Ω :=
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin n)) ℝ
        ![eq_, ep]).contDiff.comp_contDiffOn
          ((ContinuousOn.continuousOn_iteratedFDeriv (hg₁.sub hg₂) hΩ (by simp)) |> fun h ↦
            contDiffOn_zero.2 h)
    exact hcd.continuousOn.congr fun y hy ↦ hd1_eq y hy
  have hd1_meas : AEStronglyMeasurable d1 (volume.restrict (ball x₀ R)) :=
    (hd1_cd.mono hball_Ω).aestronglyMeasurable measurableSet_ball
  have hd1_e : eLpNorm d1 s (volume.restrict (ball x₀ R)) ≤ ENNReal.ofReal δg2 := by
    have hle : ∀ᵐ y ∂volume.restrict (ball x₀ R),
        ‖d1 y‖ ≤ ‖iteratedFDeriv ℝ 2 (g₁ - g₂) y‖ :=
      (ae_restrict_mem measurableSet_ball).mono fun y hy ↦ by
        rw [hd1_eq y (hball_Ω hy), Real.norm_eq_abs]
        calc |iteratedFDeriv ℝ 2 (g₁ - g₂) y ![eq_, ep]|
            ≤ ‖iteratedFDeriv ℝ 2 (g₁ - g₂) y‖ * ∏ k : Fin 2, ‖![eq_, ep] k‖ :=
              (iteratedFDeriv ℝ 2 (g₁ - g₂) y).le_opNorm _
          _ = ‖iteratedFDeriv ℝ 2 (g₁ - g₂) y‖ := by
              simp [eq_, ep, Fin.prod_univ_two, PiLp.norm_single]
    exact (eLpNorm_mono_ae hd1_meas hle).trans
      ((eLpNorm_mono_measure _ (Measure.restrict_mono hball_Ω le_rfl)).trans hg_diff)
  have hd1_ne : eLpNorm d1 s (volume.restrict (ball x₀ R)) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hd1_e
  have hd1_lp : lpNorm d1 s (volume.restrict (ball x₀ R)) ≤ δg2 :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hd1_e).trans_eq (ENNReal.toReal_ofReal hδg2)
  have hvpq2_cd : ContDiffOn ℝ 2 (vpq u₂) Ω :=
    (ContinuousLinearMap.apply ℝ ℝ eq_).contDiff.comp_contDiffOn
      (((ContinuousLinearMap.apply ℝ ℝ ep).contDiff.comp_contDiffOn
        (hu₂.fderiv_of_isOpen (m := 3) hΩ (by norm_num))).fderiv_of_isOpen (m := 2) hΩ
          (by norm_num))
  have hvpq2_c : ∀ i j : Fin n, ContinuousOn (fun y ↦ fderiv ℝ (fderiv ℝ (vpq u₂)) y
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) Ω := fun i j ↦ by
    have hfd := hvpq2_cd.fderiv_of_isOpen (m := 1) hΩ (by norm_num)
    exact (ContinuousLinearMap.apply ℝ ℝ
        (EuclideanSpace.single j (1 : ℝ))).continuous.comp_continuousOn
      ((ContinuousLinearMap.apply ℝ _
          (EuclideanSpace.single i (1 : ℝ))).continuous.comp_continuousOn
        (hfd.continuousOn_fderiv_of_isOpen hΩ le_rfl))
  have hcof1_c := continuousOn_mongeAmpereCofactor hΩ (hu₁.of_le (by norm_num))
  have hcof2_c := continuousOn_mongeAmpereCofactor hΩ (hu₂.of_le (by norm_num))
  have hd2_cont : ContinuousOn d2 Ω := by
    refine (continuousOn_sum_sb Finset.univ fun i _ ↦
      continuousOn_sum_sb Finset.univ fun j _ ↦ ContinuousOn.mul ?_ (hvpq2_c i j)).neg
    exact ((continuous_id.matrix_elem i j).comp_continuousOn hcof1_c).sub
      ((continuous_id.matrix_elem i j).comp_continuousOn hcof2_c)
  have hd2_meas : AEStronglyMeasurable d2 (volume.restrict (ball x₀ R)) :=
    (hd2_cont.mono hball_Ω).aestronglyMeasurable measurableSet_ball
  have hd2_pt : ∀ᵐ y ∂volume.restrict (ball x₀ R),
      ‖d2 y‖ ≤ C_cof * δ2 * ‖iteratedFDeriv ℝ 4 u₂ y‖ :=
    (ae_restrict_mem measurableSet_ball).mono fun y hy ↦ by
      have hyΩ : y ∈ Ω := hball_Ω hy
      dsimp only [d2]
      rw [Real.norm_eq_abs, abs_neg]
      calc |∑ i : Fin n, ∑ j : Fin n,
              (mongeAmpereCofactor u₁ y i j - mongeAmpereCofactor u₂ y i j) *
                fderiv ℝ (fderiv ℝ (vpq u₂)) y
                  (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)|
          ≤ ∑ i : Fin n, ∑ j : Fin n,
              |(mongeAmpereCofactor u₁ y i j - mongeAmpereCofactor u₂ y i j) *
                fderiv ℝ (fderiv ℝ (vpq u₂)) y
                  (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)| :=
            (Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _)
        _ ≤ ∑ _i : Fin n, ∑ _j : Fin n,
              ((Nat.factorial n : ℝ) * (n : ℝ) * M2 ^ (n - 1) * δ2) *
                ‖iteratedFDeriv ℝ 4 u₂ y‖ := by
            refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
            rw [abs_mul]
            have hc := mongeAmpereCofactor_sub_abs_le hM2 hδ2 hu₁2 hu₂2 hdiff2 hyΩ i j
            have h4 : |fderiv ℝ (fderiv ℝ (vpq u₂)) y
                (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)| ≤
                ‖iteratedFDeriv ℝ 4 u₂ y‖ := by
              rw [← iteratedFDeriv_four_eval_eq_snd_partial hΩ hu₂ hyΩ p q j i]
              calc |iteratedFDeriv ℝ 4 u₂ y
                      ![EuclideanSpace.single i 1, EuclideanSpace.single j 1, eq_, ep]|
                  ≤ ‖iteratedFDeriv ℝ 4 u₂ y‖ * ∏ k : Fin 4,
                      ‖![EuclideanSpace.single i (1 : ℝ),
                        EuclideanSpace.single j 1, eq_, ep] k‖ :=
                    (iteratedFDeriv ℝ 4 u₂ y).le_opNorm _
                _ = ‖iteratedFDeriv ℝ 4 u₂ y‖ := by
                    simp [eq_, ep, Fin.prod_univ_four, PiLp.norm_single]
            exact mul_le_mul hc h4 (abs_nonneg _) (by positivity)
        _ = C_cof * δ2 * ‖iteratedFDeriv ℝ 4 u₂ y‖ := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              C_cof]; ring
  have hd2_lp : lpNorm d2 s (volume.restrict (ball x₀ R)) ≤ C_cof * δ2 * M_u2_4 := by
    have hmeas4 :
        AEStronglyMeasurable (iteratedFDeriv ℝ 4 u₂) (volume.restrict (ball x₀ R)) :=
      ((ContinuousOn.continuousOn_iteratedFDeriv hu₂ hΩ (by simp)).mono
        hball_Ω).aestronglyMeasurable measurableSet_ball
    have hsm : (fun y ↦ C_cof * δ2 * ‖iteratedFDeriv ℝ 4 u₂ y‖) =
        (C_cof * δ2) • fun y ↦ ‖iteratedFDeriv ℝ 4 u₂ y‖ := by
      ext y; simp [Pi.smul_apply, smul_eq_mul]
    have h1 : eLpNorm d2 s (volume.restrict (ball x₀ R)) ≤
        ENNReal.ofReal (C_cof * δ2) *
          eLpNorm (iteratedFDeriv ℝ 4 u₂) s (volume.restrict (ball x₀ R)) := by
      refine (eLpNorm_mono_ae hd2_meas (hd2_pt.mono fun y hy ↦ hy.trans_eq
        (Real.norm_of_nonneg (by positivity)).symm)).trans_eq ?_
      rw [hsm, eLpNorm_const_smul, Real.eNorm_of_nonneg (by positivity), eLpNorm_norm _ hmeas4]
    have h4_ne : eLpNorm (iteratedFDeriv ℝ 4 u₂) s (volume.restrict (ball x₀ R)) ≠ ⊤ :=
      (ContinuousOn.memLp_restrict_of_subset_isCompact (μ := volume)
        ((ContinuousOn.continuousOn_iteratedFDeriv hu₂ hΩ (by simp)).mono hball)
        (isCompact_closedBall x₀ R) measurableSet_ball ball_subset_closedBall s).eLpNorm_ne_top
    calc lpNorm d2 s (volume.restrict (ball x₀ R))
        ≤ (ENNReal.ofReal (C_cof * δ2) *
            eLpNorm (iteratedFDeriv ℝ 4 u₂) s (volume.restrict (ball x₀ R))).toReal :=
          ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top h4_ne) h1
      _ = C_cof * δ2 * lpNorm (iteratedFDeriv ℝ 4 u₂) s (volume.restrict (ball x₀ R)) := by
          rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]; rfl
      _ ≤ C_cof * δ2 * M_u2_4 := mul_le_mul_of_nonneg_left hu₂4_lp (by positivity)
  have hd2_ne : eLpNorm d2 s (volume.restrict (ball x₀ R)) ≠ ⊤ :=
    (ContinuousOn.memLp_restrict_of_subset_isCompact (μ := volume) (hd2_cont.mono hball)
      (isCompact_closedBall x₀ R) measurableSet_ball ball_subset_closedBall s).eLpNorm_ne_top
  have hC'_cont : ∀ {u : EuclideanSpace ℝ (Fin n) → ℝ}, ContDiffOn ℝ 4 u Ω →
      ∀ i j : Fin n, ContinuousOn (fun y ↦ C' u y i j) Ω := fun {u} hu i j ↦ by
    have hhess := continuousOn_mongeAmpereHessian hΩ (hu.of_le (by norm_num))
    have hvq_cd : ContDiffOn ℝ 3 (vq u) Ω :=
      (ContinuousLinearMap.apply ℝ ℝ eq_).contDiff.comp_contDiffOn
        (hu.fderiv_of_isOpen (m := 3) hΩ (by norm_num))
    have hvq2_c : ∀ r c : Fin n, ContinuousOn (fun y ↦ fderiv ℝ (fderiv ℝ (vq u)) y
        (EuclideanSpace.single r 1) (EuclideanSpace.single c 1)) Ω := fun r c ↦ by
      have hfd := hvq_cd.fderiv_of_isOpen (m := 2) hΩ (by norm_num)
      exact (ContinuousLinearMap.apply ℝ ℝ
          (EuclideanSpace.single c (1 : ℝ))).continuous.comp_continuousOn
        ((ContinuousLinearMap.apply ℝ _
            (EuclideanSpace.single r (1 : ℝ))).continuous.comp_continuousOn
          (hfd.continuousOn_fderiv_of_isOpen hΩ (by norm_num)))
    simp only [C', Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply]
    refine continuousOn_sum_sb Finset.univ fun r _ ↦
      continuousOn_sum_sb Finset.univ fun c _ ↦ ContinuousOn.mul ?_ ?_
    · have hupd : ContinuousOn (fun y ↦
          ((mongeAmpereHessian u y).updateRow j (Pi.single i 1)).adjugate) Ω := by
        refine (Continuous.matrix_adjugate continuous_id).comp_continuousOn ?_
        rw [continuousOn_iff_continuous_domRestrict]
        refine continuous_matrix fun a b ↦ ?_
        by_cases ha : a = j
        · have h_eq : (fun y : Ω ↦
              ((mongeAmpereHessian u y).updateRow j (Pi.single i 1)) a b) =
              fun _ ↦ (Pi.single i (1 : ℝ) : Fin n → ℝ) b := by
            ext y; simp [Matrix.updateRow_apply, ha]
          change Continuous (fun y : Ω ↦
            ((mongeAmpereHessian u y).updateRow j (Pi.single i 1)) a b)
          rw [h_eq]; exact continuous_const
        · have h_eq : (fun y : Ω ↦
              ((mongeAmpereHessian u y).updateRow j (Pi.single i 1)) a b) =
              fun y : Ω ↦ mongeAmpereHessian u y a b := by
            ext y; simp [Matrix.updateRow_apply, ha]
          change Continuous (fun y : Ω ↦
            ((mongeAmpereHessian u y).updateRow j (Pi.single i 1)) a b)
          rw [h_eq]
          exact (continuous_id.matrix_elem a b).comp
            (continuousOn_iff_continuous_domRestrict.1 hhess)
      exact (continuous_id.matrix_elem r c).comp_continuousOn hupd
    · by_cases hc : c = j
      · simp [hc, continuousOn_const]
      · simpa [hc] using hvq2_c c r
  have hvp_c : ∀ {u : EuclideanSpace ℝ (Fin n) → ℝ}, ContDiffOn ℝ 4 u Ω →
      ∀ i j : Fin n, ContinuousOn (fun y ↦ fderiv ℝ (fderiv ℝ (vp u)) y
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) Ω := fun {u} hu i j ↦ by
    have hvp_cd : ContDiffOn ℝ 3 (vp u) Ω :=
      (ContinuousLinearMap.apply ℝ ℝ ep).contDiff.comp_contDiffOn
        (hu.fderiv_of_isOpen (m := 3) hΩ (by norm_num))
    have hfd := hvp_cd.fderiv_of_isOpen (m := 2) hΩ (by norm_num)
    exact (ContinuousLinearMap.apply ℝ ℝ
        (EuclideanSpace.single j (1 : ℝ))).continuous.comp_continuousOn
      ((ContinuousLinearMap.apply ℝ _
          (EuclideanSpace.single i (1 : ℝ))).continuous.comp_continuousOn
        (hfd.continuousOn_fderiv_of_isOpen hΩ (by norm_num)))
  have hd3_cont : ContinuousOn d3 Ω :=
    (continuousOn_sum_sb Finset.univ fun i _ ↦
      continuousOn_sum_sb Finset.univ fun j _ ↦
        ((hC'_cont hu₁ i j).mul (hvp_c hu₁ i j)).sub
          ((hC'_cont hu₂ i j).mul (hvp_c hu₂ i j))).neg
  have hd3_meas : AEStronglyMeasurable d3 (volume.restrict (ball x₀ R)) :=
    (hd3_cont.mono hball_Ω).aestronglyMeasurable measurableSet_ball
  have hd3_bnd : ∀ y ∈ ball x₀ R, |d3 y| ≤ C_der * (δ2 + δ3) := fun y hy ↦ by
    have hyΩ : y ∈ Ω := hball_Ω hy
    dsimp only [d3]
    rw [abs_neg]
    calc |∑ i : Fin n, ∑ j : Fin n,
            (C' u₁ y i j * fderiv ℝ (fderiv ℝ (vp u₁)) y
                (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) -
              C' u₂ y i j * fderiv ℝ (fderiv ℝ (vp u₂)) y
                (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))|
        ≤ ∑ i : Fin n, ∑ j : Fin n,
            |C' u₁ y i j * fderiv ℝ (fderiv ℝ (vp u₁)) y
                (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) -
              C' u₂ y i j * fderiv ℝ (fderiv ℝ (vp u₂)) y
                (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)| :=
          (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ _i : Fin n, ∑ _j : Fin n,
            ((n : ℝ) ^ 2 * ((Nat.factorial n : ℝ) *
              ((n : ℝ) * M2 ^ (n - 1) * M3 * M3 + 2 * M2 ^ n * M3))) * (δ2 + δ3) := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
          have hsp :
              C' u₁ y i j * fderiv ℝ (fderiv ℝ (vp u₁)) y
                  (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) -
                C' u₂ y i j * fderiv ℝ (fderiv ℝ (vp u₂)) y
                  (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
              (C' u₁ y i j - C' u₂ y i j) * fderiv ℝ (fderiv ℝ (vp u₁)) y
                  (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
                C' u₂ y i j * (fderiv ℝ (fderiv ℝ (vp u₁)) y
                    (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) -
                  fderiv ℝ (fderiv ℝ (vp u₂)) y
                    (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) := by ring
          have hCd : |C' u₁ y i j - C' u₂ y i j| ≤
              (n : ℝ) ^ 2 * ((Nat.factorial n : ℝ) * (n : ℝ) * M2 ^ (n - 1) * δ2 * M3 +
                (Nat.factorial n : ℝ) * M2 ^ n * δ3) :=
            mongeAmpereCofactor_deriv_sub_abs_le hΩ (hu₁.of_le (by norm_num))
              (hu₂.of_le (by norm_num)) hM2 hM3 hδ2 hδ3 hu₁2 hu₂2 hu₁3 hdiff2 hdiff3
              hyΩ i j q
          have hC2 : |C' u₂ y i j| ≤ (n : ℝ) ^ 2 * ((Nat.factorial n : ℝ) * M2 ^ n) * M3 :=
            mongeAmpereCofactor_deriv_abs_le hΩ (hu₂.of_le (by norm_num)) hM2 hM3
              hu₂2 hu₂3 hyΩ i j q
          have hv1 : |fderiv ℝ (fderiv ℝ (vp u₁)) y
              (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)| ≤ M3 :=
            abs_fderiv_fderiv_vp_le hΩ (hu₁.of_le (by norm_num)) hu₁3 hyΩ p i j
          have hvd : |fderiv ℝ (fderiv ℝ (vp u₁)) y
                (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) -
              fderiv ℝ (fderiv ℝ (vp u₂)) y
                (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)| ≤ δ3 :=
            abs_fderiv_fderiv_vp_sub_le hΩ (hu₁.of_le (by norm_num)) (hu₂.of_le (by norm_num))
              hdiff3 hyΩ p i j
          rw [hsp]
          calc |(C' u₁ y i j - C' u₂ y i j) * fderiv ℝ (fderiv ℝ (vp u₁)) y
                    (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
                  C' u₂ y i j * (fderiv ℝ (fderiv ℝ (vp u₁)) y
                      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) -
                    fderiv ℝ (fderiv ℝ (vp u₂)) y
                      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))|
              ≤ |(C' u₁ y i j - C' u₂ y i j) * fderiv ℝ (fderiv ℝ (vp u₁)) y
                    (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)| +
                  |C' u₂ y i j * (fderiv ℝ (fderiv ℝ (vp u₁)) y
                      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) -
                    fderiv ℝ (fderiv ℝ (vp u₂)) y
                      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))| :=
                abs_add_le _ _
            _ = |C' u₁ y i j - C' u₂ y i j| * |fderiv ℝ (fderiv ℝ (vp u₁)) y
                    (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)| +
                  |C' u₂ y i j| * |fderiv ℝ (fderiv ℝ (vp u₁)) y
                      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) -
                    fderiv ℝ (fderiv ℝ (vp u₂)) y
                      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)| := by
                rw [abs_mul, abs_mul]
            _ ≤ ((n : ℝ) ^ 2 * ((Nat.factorial n : ℝ) * (n : ℝ) * M2 ^ (n - 1) * δ2 * M3 +
                    (Nat.factorial n : ℝ) * M2 ^ n * δ3)) * M3 +
                  ((n : ℝ) ^ 2 * ((Nat.factorial n : ℝ) * M2 ^ n) * M3) * δ3 :=
                add_le_add (mul_le_mul hCd hv1 (abs_nonneg _) (by positivity))
                  (mul_le_mul hC2 hvd (abs_nonneg _) (by positivity))
            _ ≤ ((n : ℝ) ^ 2 * ((Nat.factorial n : ℝ) *
                  ((n : ℝ) * M2 ^ (n - 1) * M3 * M3 + 2 * M2 ^ n * M3))) * (δ2 + δ3) := by
                have hA : 0 ≤ (n : ℝ) ^ 2 * (Nat.factorial n : ℝ) * (n : ℝ) *
                    M2 ^ (n - 1) * M3 * M3 := by positivity
                have hB : 0 ≤ (n : ℝ) ^ 2 * (Nat.factorial n : ℝ) * M2 ^ n * M3 := by
                  positivity
                nlinarith
      _ = C_der * (δ2 + δ3) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            C_der]; ring
  have hd3_lp : lpNorm d3 s (volume.restrict (ball x₀ R)) ≤
      C_der * (δ2 + δ3) * (volume.real (ball x₀ R)) ^ (s.toReal)⁻¹ :=
    lpNorm_const_le_of_measure_ball Fact.out hs_top (by positivity) hd3_meas hd3_bnd
  have hd3_ne : eLpNorm d3 s (volume.restrict (ball x₀ R)) ≠ ⊤ :=
    (ContinuousOn.memLp_restrict_of_subset_isCompact (μ := volume) (hd3_cont.mono hball)
      (isCompact_closedBall x₀ R) measurableSet_ball ball_subset_closedBall s).eLpNorm_ne_top
  have h23_e : eLpNorm (d2 + d3) s (volume.restrict (ball x₀ R)) ≤
      eLpNorm d2 s (volume.restrict (ball x₀ R)) + eLpNorm d3 s (volume.restrict (ball x₀ R)) :=
    eLpNorm_add_le Fact.out
  have h123_e : eLpNorm f_diff s (volume.restrict (ball x₀ R)) ≤
      eLpNorm d1 s (volume.restrict (ball x₀ R)) +
        (eLpNorm d2 s (volume.restrict (ball x₀ R)) +
          eLpNorm d3 s (volume.restrict (ball x₀ R))) := by
    rw [hf_split]
    exact (eLpNorm_add_le Fact.out).trans (by gcongr)
  have hsum_ne : eLpNorm d1 s (volume.restrict (ball x₀ R)) +
      (eLpNorm d2 s (volume.restrict (ball x₀ R)) +
        eLpNorm d3 s (volume.restrict (ball x₀ R))) ≠ ⊤ :=
    ENNReal.add_ne_top.2 ⟨hd1_ne, ENNReal.add_ne_top.2 ⟨hd2_ne, hd3_ne⟩⟩
  calc lpNorm f_diff s (volume.restrict (ball x₀ R))
      ≤ (eLpNorm d1 s (volume.restrict (ball x₀ R)) +
          (eLpNorm d2 s (volume.restrict (ball x₀ R)) +
            eLpNorm d3 s (volume.restrict (ball x₀ R)))).toReal :=
        ENNReal.toReal_mono hsum_ne h123_e
    _ = lpNorm d1 s (volume.restrict (ball x₀ R)) +
          (lpNorm d2 s (volume.restrict (ball x₀ R)) +
            lpNorm d3 s (volume.restrict (ball x₀ R))) := by
        rw [ENNReal.toReal_add hd1_ne (ENNReal.add_ne_top.2 ⟨hd2_ne, hd3_ne⟩),
          ENNReal.toReal_add hd2_ne hd3_ne]; rfl
    _ ≤ δg2 + (C_cof * δ2 * M_u2_4 +
          C_der * (δ2 + δ3) * (volume.real (ball x₀ R)) ^ (s.toReal)⁻¹) :=
        add_le_add hd1_lp (add_le_add hd2_lp hd3_lp)
    _ = δg2 + C_cof * δ2 * M_u2_4 +
          C_der * (δ2 + δ3) * (volume.real (ball x₀ R)) ^ (s.toReal)⁻¹ := by ring

private lemma ball_vpq_sub_lpNorm_le_sb {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {s : ℝ≥0∞} [Fact (1 ≤ s)] (hs_top : s ≠ ⊤)
    {C_ell : ℝ≥0} {δ_ell : ℝ}
    (h_ell : ∀ {A : Matrix (Fin n) (Fin n) ℝ} {lam : ℝ}, 0 < lam →
      (∀ ξ : EuclideanSpace ℝ (Fin n), lam * ‖ξ‖ ^ 2 ≤ A.toQuadraticForm' ξ) →
      ∀ {Omega : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
        {x₀ : EuclideanSpace ℝ (Fin n)} {r R : ℝ}, r < R →
        ball x₀ R ⊆ (Omega : Set (EuclideanSpace ℝ (Fin n))) →
        ∀ {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
          {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
          {c : EuclideanSpace ℝ (Fin n) → ℝ} {ε Λ β γ : ℝ},
          AEStronglyMeasurable a (volume.restrict (ball x₀ R)) →
          ε ≤ δ_ell * lam →
          (∀ᵐ x, x ∈ ball x₀ R → ∀ i j : Fin n, |a x i j - A i j| ≤ ε) →
          (∀ᵐ x, x ∈ ball x₀ R → ∀ i j : Fin n, |a x i j| ≤ Λ) →
          AEStronglyMeasurable b (volume.restrict (ball x₀ R)) →
          (∀ᵐ x, x ∈ ball x₀ R → ‖b x‖ ≤ β) →
          AEStronglyMeasurable c (volume.restrict (ball x₀ R)) →
          (∀ᵐ x, x ∈ ball x₀ R → |c x| ≤ γ) →
          ∀ (u : Wkp volume Omega s 2) (f : EuclideanSpace ℝ (Fin n) → ℝ),
            (∀ᵐ x ∂volume.restrict (ball x₀ R),
              ∑ i : Fin n, ∑ j : Fin n, a x i j *
                ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
                  EuclideanSpace.single j 1⟫_ℝ +
                ⟪b x, Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) x⟫_ℝ +
                c x * Wkp.value 2 u x = f x) →
            (R - r) ^ 2 * lpNorm (Wkp.iteratedGradient 1 u) s (volume.restrict (ball x₀ r)) ≤
              (C_ell : ℝ) *
                ((R ^ 2 / lam) * lpNorm f s (volume.restrict (ball x₀ R)) +
                  (1 + (Λ + β * R + γ * R ^ 2) / lam) ^ 2 *
                    lpNorm (Wkp.value 2 u) s (volume.restrict (ball x₀ R))))
    {x₀ : EuclideanSpace ℝ (Fin n)} {R : ℝ} (hR_pos : 0 < R)
    (hball : closedBall x₀ R ⊆ Ω)
    {M2 M3 M_u2_4 δ2 δ3 δg2 lam_cof Λ : ℝ}
    (hM2 : 1 ≤ M2) (hM3 : 0 ≤ M3) (hMu2 : 0 ≤ M_u2_4) (hδ2 : 0 ≤ δ2) (hδ3 : 0 ≤ δ3)
    (hδg2 : 0 ≤ δg2) (hlam_cof : 0 < lam_cof)
    {u₁ u₂ g₁ g₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu₁ : ContDiffOn ℝ 4 u₁ Ω) (hu₂ : ContDiffOn ℝ 4 u₂ Ω)
    (hg₁ : ContDiffOn ℝ 2 g₁ Ω) (hg₂ : ContDiffOn ℝ 2 g₂ Ω)
    (hdet₁ : ∀ x ∈ Ω, mongeAmpereDet u₁ x = g₁ x)
    (hdet₂ : ∀ x ∈ Ω, mongeAmpereDet u₂ x = g₂ x)
    (hu₁2 : ∀ x ∈ Ω, ‖iteratedFDeriv ℝ 2 u₁ x‖ ≤ M2)
    (hu₂2 : ∀ x ∈ Ω, ‖iteratedFDeriv ℝ 2 u₂ x‖ ≤ M2)
    (hu₁3 : ∀ x ∈ Ω, ‖iteratedFDeriv ℝ 3 u₁ x‖ ≤ M3)
    (hu₂3 : ∀ x ∈ Ω, ‖iteratedFDeriv ℝ 3 u₂ x‖ ≤ M3)
    (hdiff2 : ∀ x ∈ Ω, ‖iteratedFDeriv ℝ 2 u₁ x - iteratedFDeriv ℝ 2 u₂ x‖ ≤ δ2)
    (hdiff3 : ∀ x ∈ Ω, ‖iteratedFDeriv ℝ 3 u₁ x - iteratedFDeriv ℝ 3 u₂ x‖ ≤ δ3)
    (hu₂4_lp : lpNorm (iteratedFDeriv ℝ 4 u₂) s (volume.restrict (ball x₀ R)) ≤ M_u2_4)
    (hg_diff :
      eLpNorm (iteratedFDeriv ℝ 2 (g₁ - g₂)) s (volume.restrict Ω) ≤ ENNReal.ofReal δg2)
    (hA_quad : ∀ ξ : EuclideanSpace ℝ (Fin n),
      lam_cof * ‖ξ‖ ^ 2 ≤ (mongeAmpereCofactor u₁ x₀).toQuadraticForm' ξ)
    (ha_meas : AEStronglyMeasurable (mongeAmpereCofactor u₁) (volume.restrict (ball x₀ R)))
    (ha_osc : ∀ᵐ x, x ∈ ball x₀ R → ∀ i j : Fin n,
      |mongeAmpereCofactor u₁ x i j - mongeAmpereCofactor u₁ x₀ i j| ≤ δ_ell * lam_cof)
    (ha_bnd : ∀ᵐ x, x ∈ ball x₀ R → ∀ i j : Fin n,
      |mongeAmpereCofactor u₁ x i j| ≤ Λ)
    (p q : Fin n) :
    let V_R : ℝ := (volume.real (ball x₀ R)) ^ (s.toReal)⁻¹
    let C_cof : ℝ := (n : ℝ) ^ 2 * ((Nat.factorial n : ℝ) * (n : ℝ) * M2 ^ (n - 1))
    let C_der : ℝ := (n : ℝ) ^ 2 * ((n : ℝ) ^ 2 * ((Nat.factorial n : ℝ) *
      ((n : ℝ) * M2 ^ (n - 1) * M3 * M3 + 2 * M2 ^ n * M3)))
    let F_diff : ℝ := δg2 + C_cof * δ2 * M_u2_4 + C_der * (δ2 + δ3) * V_R
    let Z_diff : ℝ := δ2 * V_R
    let M_pq_diff : ℝ := (C_ell : ℝ) *
      ((R ^ 2 / lam_cof) * F_diff + (1 + Λ / lam_cof) ^ 2 * Z_diff) / (R / 2) ^ 2
    lpNorm (iteratedFDeriv ℝ 2 (fun z ↦
      fderiv ℝ (fun w ↦ fderiv ℝ u₁ w (EuclideanSpace.single p 1)) z
        (EuclideanSpace.single q 1) -
      fderiv ℝ (fun w ↦ fderiv ℝ u₂ w (EuclideanSpace.single p 1)) z
        (EuclideanSpace.single q 1)))
      s (volume.restrict (ball x₀ (R / 2))) ≤ M_pq_diff := by
  intro V_R C_cof C_der F_diff Z_diff M_pq_diff
  have hball_Ω : ball x₀ R ⊆ Ω := ball_subset_closedBall.trans hball
  have hrR : R / 2 < R := by linarith
  have hball_half : ball x₀ (R / 2) ⊆ ball x₀ R := ball_subset_ball hrR.le
  let ep := EuclideanSpace.single p (1 : ℝ)
  let eq_ := EuclideanSpace.single q (1 : ℝ)
  let vp : (EuclideanSpace ℝ (Fin n) → ℝ) → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun u z ↦ fderiv ℝ u z ep
  let vq : (EuclideanSpace ℝ (Fin n) → ℝ) → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun u z ↦ fderiv ℝ u z eq_
  let vpq : (EuclideanSpace ℝ (Fin n) → ℝ) → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun u z ↦ fderiv ℝ (vp u) z eq_
  let w : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ vpq u₁ z - vpq u₂ z
  have hvp_cd : ∀ {u}, ContDiffOn ℝ 4 u Ω → ContDiffOn ℝ 3 (vp u) Ω := fun {u} hu ↦
    (ContinuousLinearMap.apply ℝ ℝ ep).contDiff.comp_contDiffOn
      (hu.fderiv_of_isOpen (m := 3) hΩ (by norm_num))
  have hvpq_cd : ∀ {u}, ContDiffOn ℝ 4 u Ω → ContDiffOn ℝ 2 (vpq u) Ω := fun {u} hu ↦
    (ContinuousLinearMap.apply ℝ ℝ eq_).contDiff.comp_contDiffOn
      ((hvp_cd hu).fderiv_of_isOpen (m := 2) hΩ (by norm_num))
  have hw_cd : ContDiffOn ℝ 2 w Ω := (hvpq_cd hu₁).sub (hvpq_cd hu₂)
  let Omega' : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) := ⟨ball x₀ R, isOpen_ball⟩
  have hW_ex : ∃ W : Wkp volume Omega' s 2,
      (Wkp.value 2 W : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict (ball x₀ R)] w :=
    Wkp.exists_value_ae_eq_of_contDiffOn_of_isCompact 2 hΩ hw_cd
      (isCompact_closedBall x₀ R) ball_subset_closedBall hball
  obtain ⟨W, hW⟩ := hW_ex
  have hW_grad : (Wkp.iteratedGradient 1 W :
        EuclideanSpace ℝ (Fin n) → IteratedGradient (EuclideanSpace ℝ (Fin n)) 1) =ᵐ[
      volume.restrict (ball x₀ R)] iteratedGradientChain w 1 :=
    Wkp.iteratedGradient_ae_eq_of_contDiffOn 1 W (hw_cd.mono hball_Ω) hW
  let C' : (EuclideanSpace ℝ (Fin n) → ℝ) →
      EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ :=
    fun u y i j ↦
      (((mongeAmpereHessian u y).updateRow j (Pi.single i 1)).adjugate *
        Matrix.of (fun r c ↦ if r = j then 0 else fderiv ℝ (fderiv ℝ (vq u)) y
          (EuclideanSpace.single r 1) (EuclideanSpace.single c 1))).trace
  let f_diff : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦
    (fderiv ℝ (fun z ↦ fderiv ℝ g₁ z ep) y eq_ -
      fderiv ℝ (fun z ↦ fderiv ℝ g₂ z ep) y eq_) -
    ∑ i : Fin n, ∑ j : Fin n,
      (mongeAmpereCofactor u₁ y i j - mongeAmpereCofactor u₂ y i j) *
        fderiv ℝ (fderiv ℝ (vpq u₂)) y
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) -
    ∑ i : Fin n, ∑ j : Fin n,
      (C' u₁ y i j * fderiv ℝ (fderiv ℝ (vp u₁)) y
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) -
        C' u₂ y i j * fderiv ℝ (fderiv ℝ (vp u₂)) y
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
  have hpde_ae : ∀ᵐ y ∂volume.restrict (ball x₀ R),
      ∑ i : Fin n, ∑ j : Fin n, mongeAmpereCofactor u₁ y i j *
        ⟪Wkp.iteratedGradient 1 W y (EuclideanSpace.single i 1),
          EuclideanSpace.single j 1⟫_ℝ +
        ⟪(0 : EuclideanSpace ℝ (Fin n)),
          Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 W) y⟫_ℝ +
        (0 : ℝ) * Wkp.value 2 W y = f_diff y := by
    filter_upwards [ae_restrict_mem measurableSet_ball, hW_grad] with y hy hgy
    have hyΩ : y ∈ Ω := hball_Ω hy
    simp only [inner_zero_left, zero_mul, add_zero]
    have hinner : ∀ i j : Fin n,
        ⟪Wkp.iteratedGradient 1 W y (EuclideanSpace.single i 1),
          EuclideanSpace.single j 1⟫_ℝ =
        fderiv ℝ (fderiv ℝ (vpq u₁)) y
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) -
          fderiv ℝ (fderiv ℝ (vpq u₂)) y
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
      intro i j
      rw [hgy, snd_partial_inner_iteratedGradientChain hΩ hw_cd hyΩ i j]
      have hd1 := (((hvpq_cd hu₁).fderiv_of_isOpen (m := 1) hΩ (by norm_num)).contDiffAt
        (hΩ.mem_nhds hyΩ)).differentiableAt one_ne_zero |>.hasFDerivAt
      have hd2 := (((hvpq_cd hu₂).fderiv_of_isOpen (m := 1) hΩ (by norm_num)).contDiffAt
        (hΩ.mem_nhds hyΩ)).differentiableAt one_ne_zero |>.hasFDerivAt
      have hw_ev : fderiv ℝ w =ᶠ[𝓝 y]
          fun z ↦ fderiv ℝ (vpq u₁) z - fderiv ℝ (vpq u₂) z := by
        filter_upwards [hΩ.mem_nhds hyΩ] with z hz
        have a1 := (((hvpq_cd hu₁).contDiffAt (hΩ.mem_nhds hz)).differentiableAt
          (by norm_num)).hasFDerivAt
        have a2 := (((hvpq_cd hu₂).contDiffAt (hΩ.mem_nhds hz)).differentiableAt
          (by norm_num)).hasFDerivAt
        exact (a1.sub a2).fderiv
      rw [hw_ev.fderiv_eq]
      change ((fderiv ℝ (fderiv ℝ (vpq u₁) - fderiv ℝ (vpq u₂)) y)
        (EuclideanSpace.single i 1)) (EuclideanSpace.single j 1) = _
      rw [(hd1.sub hd2).fderiv]
      simp
    simp_rw [hinner, mul_sub, Finset.sum_sub_distrib]
    have h1 := mongeAmpere_twice_differentiated_interior_pde hΩ hu₁ hg₁ hdet₁ hyΩ p q
    have h2 := mongeAmpere_twice_differentiated_interior_pde hΩ hu₂ hg₂ hdet₂ hyΩ p q
    dsimp only at h1 h2
    have hsub12 :
        ∑ i : Fin n, ∑ j : Fin n,
          mongeAmpereCofactor u₁ y i j * fderiv ℝ (fderiv ℝ (vpq u₁)) y
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) -
        ∑ i : Fin n, ∑ j : Fin n,
          mongeAmpereCofactor u₁ y i j * fderiv ℝ (fderiv ℝ (vpq u₂)) y
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
        (∑ i : Fin n, ∑ j : Fin n,
          mongeAmpereCofactor u₁ y i j * fderiv ℝ (fderiv ℝ (vpq u₁)) y
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) -
        ∑ i : Fin n, ∑ j : Fin n,
          mongeAmpereCofactor u₂ y i j * fderiv ℝ (fderiv ℝ (vpq u₂)) y
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) -
        ∑ i : Fin n, ∑ j : Fin n,
          (mongeAmpereCofactor u₁ y i j - mongeAmpereCofactor u₂ y i j) *
            fderiv ℝ (fderiv ℝ (vpq u₂)) y
              (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
      simp only [sub_mul, Finset.sum_sub_distrib]; ring
    rw [hsub12, h1, h2]
    dsimp only [f_diff, C']
    simp only [Finset.sum_sub_distrib]; ring
  have h_ell_res := h_ell (A := mongeAmpereCofactor u₁ x₀) hlam_cof hA_quad
    (Omega := Omega') (x₀ := x₀) (r := R / 2) (R := R) hrR Subset.rfl
    (a := mongeAmpereCofactor u₁) (b := fun _ ↦ 0) (c := fun _ ↦ 0)
    (ε := δ_ell * lam_cof) (Λ := Λ) (β := 0) (γ := 0)
    ha_meas le_rfl ha_osc ha_bnd aestronglyMeasurable_const
    (Eventually.of_forall fun _ _ ↦ by simp) aestronglyMeasurable_const
    (Eventually.of_forall fun _ _ ↦ by simp) W f_diff hpde_ae
  have hW_lp_eq : lpNorm (iteratedFDeriv ℝ 2 w) s (volume.restrict (ball x₀ (R / 2))) =
      lpNorm (Wkp.iteratedGradient 1 W) s (volume.restrict (ball x₀ (R / 2))) := by
    have hgrad_half : (Wkp.iteratedGradient 1 W :
          EuclideanSpace ℝ (Fin n) → IteratedGradient (EuclideanSpace ℝ (Fin n)) 1) =ᵐ[
        volume.restrict (ball x₀ (R / 2))] iteratedGradientChain w 1 :=
      ae_mono (Measure.restrict_mono hball_half le_rfl) hW_grad
    have hnorm_ae : ∀ᵐ z ∂volume.restrict (ball x₀ (R / 2)),
        ‖iteratedFDeriv ℝ 2 w z‖ = ‖Wkp.iteratedGradient 1 W z‖ :=
      hgrad_half.mono fun z hz ↦ by rw [hz, norm_iteratedGradientChain w 1 z]
    have h1_meas :
        AEStronglyMeasurable (iteratedFDeriv ℝ 2 w) (volume.restrict (ball x₀ (R / 2))) :=
      ((ContinuousOn.continuousOn_iteratedFDeriv hw_cd hΩ (by simp)).mono
        (hball_half.trans hball_Ω)).aestronglyMeasurable measurableSet_ball
    have h2_meas : AEStronglyMeasurable (Wkp.iteratedGradient 1 W)
        (volume.restrict (ball x₀ (R / 2))) :=
      (Lp.aestronglyMeasurable (Wkp.iteratedGradient 1 W)).mono_measure
        (Measure.restrict_mono hball_half le_rfl)
    refine congrArg ENNReal.toReal ?_
    rw [← eLpNorm_norm _ h1_meas, eLpNorm_congr_ae hnorm_ae, eLpNorm_norm _ h2_meas]
  have hval_lp : lpNorm (Wkp.value 2 W) s (volume.restrict (ball x₀ R)) ≤ Z_diff := by
    have h_eq : lpNorm (Wkp.value 2 W) s (volume.restrict (ball x₀ R)) =
        lpNorm w s (volume.restrict (ball x₀ R)) :=
      congrArg ENNReal.toReal (eLpNorm_congr_ae hW)
    rw [h_eq]
    have hw_meas : AEStronglyMeasurable w (volume.restrict (ball x₀ R)) :=
      (hw_cd.continuousOn.mono hball_Ω).aestronglyMeasurable measurableSet_ball
    refine lpNorm_const_le_of_measure_ball Fact.out hs_top hδ2 hw_meas fun z hz ↦ ?_
    have hzΩ : z ∈ Ω := hball_Ω hz
    have heq : ∀ {u : EuclideanSpace ℝ (Fin n) → ℝ}, ContDiffOn ℝ 4 u Ω →
        vpq u z = iteratedFDeriv ℝ 2 u z ![eq_, ep] := fun {u} hu ↦ by
      have hfd := (hu.fderiv_of_isOpen (m := 1) hΩ (by norm_num)).contDiffAt
        (hΩ.mem_nhds hzΩ)
      have h1 : fderiv ℝ (vp u) z =
          (ContinuousLinearMap.apply ℝ ℝ ep).comp (fderiv ℝ (fderiv ℝ u) z) := by
        have hd := (hfd.differentiableAt one_ne_zero).hasFDerivAt
        exact ((ContinuousLinearMap.apply ℝ ℝ ep).hasFDerivAt.comp z hd).fderiv
      simp only [vpq, vp, h1, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
        iteratedFDeriv_two_apply]
      rfl
    have hw_eval :
        w z = (iteratedFDeriv ℝ 2 u₁ z - iteratedFDeriv ℝ 2 u₂ z) ![eq_, ep] := by
      dsimp only [w]
      rw [heq hu₁, heq hu₂]
      rfl
    rw [hw_eval]
    calc |(iteratedFDeriv ℝ 2 u₁ z - iteratedFDeriv ℝ 2 u₂ z) ![eq_, ep]|
        ≤ ‖iteratedFDeriv ℝ 2 u₁ z - iteratedFDeriv ℝ 2 u₂ z‖ *
            ∏ k : Fin 2, ‖![eq_, ep] k‖ :=
          (iteratedFDeriv ℝ 2 u₁ z - iteratedFDeriv ℝ 2 u₂ z).le_opNorm _
      _ = ‖iteratedFDeriv ℝ 2 u₁ z - iteratedFDeriv ℝ 2 u₂ z‖ := by
          simp [eq_, ep, Fin.prod_univ_two, PiLp.norm_single]
      _ ≤ δ2 := hdiff2 z hzΩ
  have hf_lp : lpNorm f_diff s (volume.restrict (ball x₀ R)) ≤ F_diff :=
    f_diff_rhs_lpNorm_le_sb hΩ hs_top hball hu₁ hu₂ hg₁ hg₂ hM2 hM3 hMu2 hδ2 hδ3 hδg2
      hu₁2 hu₂2 hu₁3 hu₂3 hdiff2 hdiff3 hu₂4_lp hg_diff p q
  change lpNorm (iteratedFDeriv ℝ 2 w) s (volume.restrict (ball x₀ (R / 2))) ≤ M_pq_diff
  rw [hW_lp_eq]
  have hdiv : 0 < (R / 2) ^ 2 := by positivity
  rw [le_div_iff₀' hdiv]
  have h_ell_res' :
      (R / 2) ^ 2 * lpNorm (Wkp.iteratedGradient 1 W) s (volume.restrict (ball x₀ (R / 2))) ≤
        (C_ell : ℝ) * ((R ^ 2 / lam_cof) * lpNorm f_diff s (volume.restrict (ball x₀ R)) +
          (1 + Λ / lam_cof) ^ 2 * lpNorm (Wkp.value 2 W) s (volume.restrict (ball x₀ R))) := by
    simpa only [show R - R / 2 = R / 2 by ring, zero_mul, add_zero] using h_ell_res
  exact h_ell_res'.trans (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left hf_lp (by positivity))
    (mul_le_mul_of_nonneg_left hval_lp (by positivity))) C_ell.coe_nonneg)

/-- **Quantitative interior `W^{4,s}(K)` (`s > n`) difference estimate**: for two convex `C⁴`
solutions `u₁, u₂` of `mongeAmpereDet u_i = g_i` sharing uniform `C^{2,θ}`, `C³`, determinant,
and `W^{2,s}` bounds,
`‖D⁴(u₁ - u₂)‖_{L^s(K)} ≤ C_K * (‖D²(g₁ - g₂)‖_{L^s(Ω)} + δ2 + δ3)`. -/
theorem exists_lpNorm_iteratedFDeriv_four_compact_sub_le_sb {n : ℕ} (hn : 0 < n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {s : ℝ≥0∞} [Fact (1 ≤ s)] (hs : 1 < s) (hs_top : s ≠ ⊤)
    {θ : ℝ≥0} (hθ : 0 < θ)
    {M2 K2 M3 c_g C_g lam_H Lam_H K_g2s : ℝ}
    (hM2 : 1 ≤ M2) (hK2 : 0 ≤ K2) (hM3 : 0 ≤ M3)
    (hc_g : 0 < c_g) (hcC : c_g ≤ C_g) (hlamH : 0 < lam_H) (hlamLam : lam_H ≤ Lam_H)
    (hKg2s : 0 ≤ K_g2s)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K) (hK_sub : K ⊆ Ω) :
    ∃ C_K ≥ 0,
      ∀ {u₁ u₂ g₁ g₂ : EuclideanSpace ℝ (Fin n) → ℝ} {δ2 δ3 δg2 : ℝ},
      0 ≤ δ2 → 0 ≤ δ3 → 0 ≤ δg2 →
      ContDiffOn ℝ 4 u₁ Ω → ContDiffOn ℝ 4 u₂ Ω →
      ContDiffOn ℝ 2 g₁ Ω → ContDiffOn ℝ 2 g₂ Ω →
      (∀ x ∈ Ω, c_g ≤ g₁ x ∧ g₁ x ≤ C_g) →
      (∀ x ∈ Ω, c_g ≤ g₂ x ∧ g₂ x ≤ C_g) →
      (∀ x ∈ Ω, mongeAmpereDet u₁ x = g₁ x) →
      (∀ x ∈ Ω, mongeAmpereDet u₂ x = g₂ x) →
      UniformlyEllipticOn Ω (mongeAmpereHessian u₁) lam_H Lam_H →
      UniformlyEllipticOn Ω (mongeAmpereHessian u₂) lam_H Lam_H →
      (∀ x ∈ Ω, ‖iteratedFDeriv ℝ 2 u₁ x‖ ≤ M2) →
      (∀ x ∈ Ω, ‖iteratedFDeriv ℝ 2 u₂ x‖ ≤ M2) →
      (∀ x ∈ Ω, ∀ y ∈ Ω,
        ‖iteratedFDeriv ℝ 2 u₁ x - iteratedFDeriv ℝ 2 u₁ y‖ ≤
          K2 * dist x y ^ (θ : ℝ)) →
      (∀ x ∈ Ω, ∀ y ∈ Ω,
        ‖iteratedFDeriv ℝ 2 u₂ x - iteratedFDeriv ℝ 2 u₂ y‖ ≤
          K2 * dist x y ^ (θ : ℝ)) →
      (∀ x ∈ Ω, ‖iteratedFDeriv ℝ 3 u₁ x‖ ≤ M3) →
      (∀ x ∈ Ω, ‖iteratedFDeriv ℝ 3 u₂ x‖ ≤ M3) →
      eLpNorm (iteratedFDeriv ℝ 2 g₁) s (volume.restrict Ω) ≤ ENNReal.ofReal K_g2s →
      eLpNorm (iteratedFDeriv ℝ 2 g₂) s (volume.restrict Ω) ≤ ENNReal.ofReal K_g2s →
      (∀ x ∈ Ω, ‖iteratedFDeriv ℝ 2 u₁ x - iteratedFDeriv ℝ 2 u₂ x‖ ≤ δ2) →
      (∀ x ∈ Ω, ‖iteratedFDeriv ℝ 3 u₁ x - iteratedFDeriv ℝ 3 u₂ x‖ ≤ δ3) →
      eLpNorm (iteratedFDeriv ℝ 2 (g₁ - g₂)) s (volume.restrict Ω) ≤
        ENNReal.ofReal δg2 →
      lpNorm (iteratedFDeriv ℝ 4 (u₁ - u₂)) s (volume.restrict K) ≤
        C_K * (δg2 + δ2 + δ3) := by
  obtain ⟨C_ell, δ_ell, hδ_ell, h_ell⟩ :=
    exists_mul_lpNorm_iteratedGradient_ball_le_of_sum_mul_inner_add_inner_add_mul_eq (n := n)
      hs hs_top
  have hLam_pos : 0 < Lam_H := lt_of_lt_of_le hlamH hlamLam
  let lam_cof : ℝ := c_g * Lam_H⁻¹
  have hlam_cof : 0 < lam_cof := mul_pos hc_g (inv_pos.2 hLam_pos)
  let C_osc : ℝ := (Nat.factorial n : ℝ) * (n : ℝ) * M2 ^ (n - 1) * K2 + 1
  have hC_osc : 0 < C_osc := by positivity
  let R₀ : ℝ := (δ_ell * lam_cof / C_osc) ^ ((θ : ℝ)⁻¹)
  have hR₀ : 0 < R₀ := Real.rpow_pos_of_pos (div_pos (mul_pos hδ_ell hlam_cof) hC_osc) _
  have hrad : ∀ x : EuclideanSpace ℝ (Fin n), ∃ r > 0,
      x ∈ Ω → r ≤ R₀ ∧ closedBall x r ⊆ Ω := fun x ↦ by
    rcases Classical.em (x ∈ Ω) with hx | hx
    · obtain ⟨δ, hδ, hd_sub⟩ := Metric.isOpen_iff.1 hΩ x hx
      refine ⟨min (δ / 2) R₀, lt_min (half_pos hδ) hR₀, fun _ ↦
        ⟨min_le_right _ _, (closedBall_subset_ball
          (by linarith [min_le_left (δ / 2) R₀, hδ])).trans hd_sub⟩⟩
    · exact ⟨1, one_pos, fun hx' ↦ absurd hx' hx⟩
  let r : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ (hrad x).choose
  have hr_pos : ∀ x, 0 < r x := fun x ↦ (hrad x).choose_spec.1
  have hr_spec : ∀ x ∈ Ω, r x ≤ R₀ ∧ closedBall x (r x) ⊆ Ω := fun x hx ↦
    (hrad x).choose_spec.2 hx
  obtain ⟨t, ht_sub, ht_fin, ht_cov⟩ := hK.elim_finite_subcover_image
    (fun x _ ↦ isOpen_ball) (fun x hx ↦ mem_biUnion hx (mem_ball_self (half_pos (hr_pos x))))
  let ts : Finset (EuclideanSpace ℝ (Fin n)) := ht_fin.toFinset
  have hts_sub : ∀ x ∈ ts, x ∈ K := fun x hx ↦ ht_sub (ht_fin.mem_toFinset.1 hx)
  have hts_cov : K ⊆ ⋃ x ∈ ts, ball x (r x / 2) := fun z hz ↦ by
    obtain ⟨x, hx, hzx⟩ := mem_iUnion₂.1 (ht_cov hz)
    exact mem_iUnion₂.2 ⟨x, ht_fin.mem_toFinset.2 hx, hzx⟩
  let K' : Set (EuclideanSpace ℝ (Fin n)) := ⋃ x ∈ ts, closedBall x (r x)
  have hK'_comp : IsCompact K' := ts.isCompact_biUnion fun x _ ↦ isCompact_closedBall x (r x)
  have hK'_sub : K' ⊆ Ω := iUnion₂_subset fun x hx ↦ (hr_spec x (hK_sub (hts_sub x hx))).2
  obtain ⟨M_K', hMK'_nn, hMK'⟩ := exists_lpNorm_iteratedFDeriv_four_compact_bound_sb hn hΩ hs
    hs_top hθ hM2 hK2 hM3 hc_g hcC hlamH hlamLam hKg2s hK'_comp hK'_sub
  let Λ : ℝ := (Nat.factorial n : ℝ) * M2 ^ n
  let C_cof : ℝ := (n : ℝ) ^ 2 * ((Nat.factorial n : ℝ) * (n : ℝ) * M2 ^ (n - 1))
  let C_der : ℝ := (n : ℝ) ^ 2 * ((n : ℝ) ^ 2 * ((Nat.factorial n : ℝ) *
    ((n : ℝ) * M2 ^ (n - 1) * M3 * M3 + 2 * M2 ^ n * M3)))
  let C_x : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦
    let R := r x
    let V_R := (volume.real (ball x R)) ^ (s.toReal)⁻¹
    let C_F := max 1 (C_cof * M_K' + C_der * V_R)
    (n : ℝ) ^ 4 * ((C_ell : ℝ) * ((R ^ 2 / lam_cof) * C_F + (1 + Λ / lam_cof) ^ 2 * V_R) /
      (R / 2) ^ 2)
  have hCx_nn : ∀ x, 0 ≤ C_x x := fun x ↦ by dsimp [C_x]; positivity
  refine ⟨∑ x ∈ ts, C_x x, Finset.sum_nonneg fun x _ ↦ hCx_nn x, ?_⟩
  intro u₁ u₂ g₁ g₂ δ2 δ3 δg2 hδ2 hδ3 hδg2 hu₁ hu₂ hg₁ hg₂ hg₁_bnd hg₂_bnd
    hdet₁ hdet₂ hu₁_ell hu₂_ell hu₁2 hu₂2 hhol₁2 hhol₂2 hu₁3 hu₂3 hg₁_2s hg₂_2s
    hdiff2 hdiff3 hg_diff
  have hmeas : AEStronglyMeasurable (iteratedFDeriv ℝ 4 (u₁ - u₂)) (volume.restrict K) :=
    ((ContinuousOn.continuousOn_iteratedFDeriv (hu₁.sub hu₂) hΩ
      (by simp)).mono hK_sub).aestronglyMeasurable hK.measurableSet
  have hmeas_B : ∀ x ∈ ts, AEStronglyMeasurable (iteratedFDeriv ℝ 4 (u₁ - u₂))
      (volume.restrict (ball x (r x / 2))) := fun x hx ↦
    ((ContinuousOn.continuousOn_iteratedFDeriv (hu₁.sub hu₂) hΩ (by simp)).mono
      (ball_subset_closedBall.trans ((closedBall_subset_closedBall
        (by linarith [hr_pos x])).trans
          (hr_spec x (hK_sub (hts_sub x hx))).2))).aestronglyMeasurable measurableSet_ball
  have hfin : ∀ x ∈ ts,
      eLpNorm (iteratedFDeriv ℝ 4 (u₁ - u₂)) s (volume.restrict (ball x (r x / 2))) ≠ ⊤ :=
    fun x hx ↦ by
      have hxΩ : x ∈ Ω := hK_sub (hts_sub x hx)
      have hsub_cl : ball x (r x / 2) ⊆ closedBall x (r x) :=
        ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith [hr_pos x]))
      exact (ContinuousOn.memLp_restrict_of_subset_isCompact (μ := volume)
        ((ContinuousOn.continuousOn_iteratedFDeriv (hu₁.sub hu₂) hΩ (by simp)).mono
          (hr_spec x hxΩ).2)
        (isCompact_closedBall x (r x)) measurableSet_ball hsub_cl s).eLpNorm_ne_top
  refine (lpNorm_le_sum_of_subset_biUnion hK.measurableSet (fun _ _ ↦ measurableSet_ball)
    hts_cov hmeas hmeas_B hfin).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun x hx ↦ ?_
  have hxΩ : x ∈ Ω := hK_sub (hts_sub x hx)
  have hR_pos : 0 < r x := hr_pos x
  have hR_le : r x ≤ R₀ := (hr_spec x hxΩ).1
  have hball : closedBall x (r x) ⊆ Ω := (hr_spec x hxΩ).2
  have hball_Ω : ball x (r x) ⊆ Ω := ball_subset_closedBall.trans hball
  have hrR : r x / 2 < r x := by linarith
  have hcof_ell := uniformlyEllipticOn_cofactor_of_hessian hΩ (hu₁.of_le (by norm_num)) hu₁_ell
    hc_g hcC hg₁_bnd hdet₁
  have hA_quad : ∀ ξ : EuclideanSpace ℝ (Fin n),
      lam_cof * ‖ξ‖ ^ 2 ≤ (mongeAmpereCofactor u₁ x).toQuadraticForm' ξ :=
    hcof_ell.lower_bound (hball (mem_closedBall_self hR_pos.le))
  have hosc_R : C_osc * (r x) ^ (θ : ℝ) ≤ δ_ell * lam_cof := by
    have h1 : (r x) ^ (θ : ℝ) ≤ R₀ ^ (θ : ℝ) :=
      Real.rpow_le_rpow hR_pos.le hR_le (NNReal.coe_nonneg θ)
    have h2 : R₀ ^ (θ : ℝ) = δ_ell * lam_cof / C_osc := by
      simp only [R₀]
      rw [← Real.rpow_mul (div_pos (mul_pos hδ_ell hlam_cof) hC_osc).le,
        inv_mul_cancel₀ (NNReal.coe_ne_zero.2 hθ.ne'), Real.rpow_one]
    calc C_osc * (r x) ^ (θ : ℝ)
        ≤ C_osc * R₀ ^ (θ : ℝ) := mul_le_mul_of_nonneg_left h1 hC_osc.le
      _ = δ_ell * lam_cof := by rw [h2]; field_simp [hC_osc.ne']
  have ha_meas :
      AEStronglyMeasurable (mongeAmpereCofactor u₁) (volume.restrict (ball x (r x))) :=
    ((continuousOn_mongeAmpereCofactor hΩ (hu₁.of_le (by norm_num))).mono
      hball_Ω).aestronglyMeasurable measurableSet_ball
  have ha_osc : ∀ᵐ z, z ∈ ball x (r x) → ∀ i j : Fin n,
      |mongeAmpereCofactor u₁ z i j - mongeAmpereCofactor u₁ x i j| ≤ δ_ell * lam_cof :=
    Eventually.of_forall fun z hz i j ↦ by
      have hzΩ : z ∈ Ω := hball_Ω hz
      have hdist : dist z x ^ (θ : ℝ) ≤ (r x) ^ (θ : ℝ) :=
        Real.rpow_le_rpow dist_nonneg (mem_ball.1 hz).le (NNReal.coe_nonneg θ)
      calc |mongeAmpereCofactor u₁ z i j - mongeAmpereCofactor u₁ x i j|
          ≤ (Nat.factorial n : ℝ) * (n : ℝ) * M2 ^ (n - 1) * (K2 * dist z x ^ (θ : ℝ)) :=
            mongeAmpereCofactor_abs_sub_le_of_holder hM2 hu₁2 hhol₁2 hzΩ hxΩ i j
        _ ≤ C_osc * dist z x ^ (θ : ℝ) := by
            have h0 : 0 ≤ dist z x ^ (θ : ℝ) := by positivity
            have hle : (Nat.factorial n : ℝ) * (n : ℝ) * M2 ^ (n - 1) * K2 ≤ C_osc := by
              dsimp [C_osc]; linarith
            nlinarith
        _ ≤ C_osc * (r x) ^ (θ : ℝ) := mul_le_mul_of_nonneg_left hdist hC_osc.le
        _ ≤ δ_ell * lam_cof := hosc_R
  have ha_bnd :
      ∀ᵐ z, z ∈ ball x (r x) → ∀ i j : Fin n, |mongeAmpereCofactor u₁ z i j| ≤ Λ :=
    Eventually.of_forall fun z hz i j ↦ by
      rw [mongeAmpereCofactor_def]
      refine abs_adjugate_le_of_entry_le hM2 (fun r' c' ↦ ?_) i j
      rw [mongeAmpereHessian_apply]
      have heq : fderiv ℝ (fderiv ℝ u₁) z
            (EuclideanSpace.single r' 1) (EuclideanSpace.single c' 1) =
          iteratedFDeriv ℝ 2 u₁ z
            ![EuclideanSpace.single r' 1, EuclideanSpace.single c' 1] := by
        simp [iteratedFDeriv_two_apply]
      rw [heq]
      calc |iteratedFDeriv ℝ 2 u₁ z ![EuclideanSpace.single r' 1, EuclideanSpace.single c' 1]|
          ≤ ‖iteratedFDeriv ℝ 2 u₁ z‖ * ∏ k : Fin 2,
              ‖![EuclideanSpace.single r' (1 : ℝ), EuclideanSpace.single c' 1] k‖ :=
            (iteratedFDeriv ℝ 2 u₁ z).le_opNorm _
        _ = ‖iteratedFDeriv ℝ 2 u₁ z‖ := by simp [Fin.prod_univ_two, PiLp.norm_single]
        _ ≤ M2 := hu₁2 z (hball_Ω hz)
  have hu₂4_K' : lpNorm (iteratedFDeriv ℝ 4 u₂) s (volume.restrict K') ≤ M_K' :=
    hMK' hu₂ hg₂ hg₂_bnd hdet₂ hu₂_ell hu₂2 hhol₂2 hu₂3 hg₂_2s
  have hu₂4_lp :
      lpNorm (iteratedFDeriv ℝ 4 u₂) s (volume.restrict (ball x (r x))) ≤ M_K' := by
    have hsub_K' : ball x (r x) ⊆ K' :=
      ball_subset_closedBall.trans (subset_biUnion_of_mem (u := fun z ↦ closedBall z (r z)) hx)
    have he_ne : eLpNorm (iteratedFDeriv ℝ 4 u₂) s (volume.restrict K') ≠ ⊤ :=
      (ContinuousOn.memLp_restrict_of_subset_isCompact (μ := volume)
        ((ContinuousOn.continuousOn_iteratedFDeriv hu₂ hΩ (by simp)).mono hK'_sub)
        hK'_comp hK'_comp.measurableSet Subset.rfl s).eLpNorm_ne_top
    exact (ENNReal.toReal_mono he_ne
      (eLpNorm_mono_measure _ (Measure.restrict_mono hsub_K' le_rfl))).trans hu₂4_K'
  have hsub_lp := lpNorm_sub_ball_le_sum_iteratedGradient_sb hΩ measurableSet_ball
    (isCompact_closedBall x (r x / 2)) ball_subset_closedBall
    ((closedBall_subset_closedBall hrR.le).trans hball) hu₁ hu₂ (by positivity)
    (fun p q ↦ ball_vpq_sub_lpNorm_le_sb hΩ hs_top h_ell hR_pos hball hM2 hM3 hMK'_nn
      hδ2 hδ3 hδg2 hlam_cof hu₁ hu₂ hg₁ hg₂ hdet₁ hdet₂ hu₁2 hu₂2 hu₁3 hu₂3
      hdiff2 hdiff3 hu₂4_lp hg_diff hA_quad ha_meas ha_osc ha_bnd p q)
  refine hsub_lp.trans ?_
  dsimp [C_x]
  let VR : ℝ := (volume.real (ball x (r x))) ^ (s.toReal)⁻¹
  let CF : ℝ := max 1 (C_cof * M_K' + C_der * VR)
  have hVR : 0 ≤ VR := by dsimp [VR]; positivity
  have hCF1 : 1 ≤ CF := le_max_left _ _
  have hCF23 : C_cof * M_K' + C_der * VR ≤ CF := le_max_right _ _
  have hCF3 : C_der * VR ≤ CF :=
    (le_add_of_nonneg_left (mul_nonneg (by positivity) hMK'_nn)).trans hCF23
  have hF_le : δg2 + C_cof * δ2 * M_K' + C_der * (δ2 + δ3) * VR ≤
      CF * (δg2 + δ2 + δ3) := by
    have t1 : δg2 ≤ CF * δg2 := le_mul_of_one_le_left hδg2 hCF1
    have t2 : C_cof * δ2 * M_K' + C_der * δ2 * VR ≤ CF * δ2 := by
      calc C_cof * δ2 * M_K' + C_der * δ2 * VR
          = (C_cof * M_K' + C_der * VR) * δ2 := by ring
        _ ≤ CF * δ2 := mul_le_mul_of_nonneg_right hCF23 hδ2
    have t3 : C_der * δ3 * VR ≤ CF * δ3 := by
      calc C_der * δ3 * VR = (C_der * VR) * δ3 := by ring
        _ ≤ CF * δ3 := mul_le_mul_of_nonneg_right hCF3 hδ3
    nlinarith
  have hZ_le : δ2 * VR ≤ VR * (δg2 + δ2 + δ3) := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (by linarith) hVR
  have hnum_le : ((r x) ^ 2 / lam_cof) *
        (δg2 + C_cof * δ2 * M_K' + C_der * (δ2 + δ3) * VR) +
      (1 + Λ / lam_cof) ^ 2 * (δ2 * VR) ≤
      ((r x) ^ 2 / lam_cof * CF + (1 + Λ / lam_cof) ^ 2 * VR) * (δg2 + δ2 + δ3) := by
    refine (add_le_add
      (mul_le_mul_of_nonneg_left hF_le (by positivity : 0 ≤ (r x) ^ 2 / lam_cof))
      (mul_le_mul_of_nonneg_left hZ_le (by positivity : 0 ≤ (1 + Λ / lam_cof) ^ 2))).trans_eq
      ?_
    ring
  have hdiv_le := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hnum_le (NNReal.coe_nonneg C_ell))
    (by positivity : 0 ≤ (r x / 2) ^ 2)
  have hmul_le := mul_le_mul_of_nonneg_left hdiv_le (by positivity : 0 ≤ (n : ℝ) ^ 4)
  refine hmul_le.trans_eq ?_
  ring

/-- **Interior `W^{4,s}(K)` (`s > n`) Cauchy convergence** on any compact subset `K ⊆ Ω` for a
sequence of classical convex `C⁴` solutions `u_k` of `mongeAmpereDet u_k = g_k` when `u_k` is
uniformly Cauchy in `C³(Ω)` and `g_k` is Cauchy in `W^{2,s}(Ω)`. -/
theorem tendsto_lpNorm_iteratedFDeriv_four_compact_sub_sb {n : ℕ} (hn : 0 < n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {s : ℝ≥0∞} [Fact (1 ≤ s)] (hs : 1 < s) (hs_top : s ≠ ⊤)
    {θ : ℝ≥0} (hθ : 0 < θ)
    {M2 K2 M3 c_g C_g lam_H Lam_H K_g2s : ℝ}
    (hM2 : 1 ≤ M2) (hK2 : 0 ≤ K2) (hM3 : 0 ≤ M3)
    (hc_g : 0 < c_g) (hcC : c_g ≤ C_g) (hlamH : 0 < lam_H) (hlamLam : lam_H ≤ Lam_H)
    (hKg2s : 0 ≤ K_g2s)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K) (hK_sub : K ⊆ Ω)
    {u g : ℕ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_cd : ∀ k, ContDiffOn ℝ 4 (u k) Ω) (hg_cd : ∀ k, ContDiffOn ℝ 2 (g k) Ω)
    (hg_bnd : ∀ k, ∀ x ∈ Ω, c_g ≤ g k x ∧ g k x ≤ C_g)
    (hdet : ∀ k, ∀ x ∈ Ω, mongeAmpereDet (u k) x = g k x)
    (hu_ell : ∀ k, UniformlyEllipticOn Ω (mongeAmpereHessian (u k)) lam_H Lam_H)
    (hu2 : ∀ k, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ 2 (u k) x‖ ≤ M2)
    (hhol2 : ∀ k, ∀ x ∈ Ω, ∀ y ∈ Ω,
      ‖iteratedFDeriv ℝ 2 (u k) x - iteratedFDeriv ℝ 2 (u k) y‖ ≤
        K2 * dist x y ^ (θ : ℝ))
    (hu3 : ∀ k, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ 3 (u k) x‖ ≤ M3)
    (hg_2s :
      ∀ k, eLpNorm (iteratedFDeriv ℝ 2 (g k)) s (volume.restrict Ω) ≤ ENNReal.ofReal K_g2s)
    (hu_cauchy2 : ∀ δ > 0, ∃ N : ℕ, ∀ j ≥ N, ∀ k ≥ N,
      ∀ x ∈ Ω, ‖iteratedFDeriv ℝ 2 (u j) x - iteratedFDeriv ℝ 2 (u k) x‖ ≤ δ)
    (hu_cauchy3 : ∀ δ > 0, ∃ N : ℕ, ∀ j ≥ N, ∀ k ≥ N,
      ∀ x ∈ Ω, ‖iteratedFDeriv ℝ 3 (u j) x - iteratedFDeriv ℝ 3 (u k) x‖ ≤ δ)
    (hg_cauchy : ∀ δ > 0, ∃ N : ℕ, ∀ j ≥ N, ∀ k ≥ N,
      eLpNorm (iteratedFDeriv ℝ 2 (g j - g k)) s (volume.restrict Ω) ≤ ENNReal.ofReal δ) :
    ∀ ε > 0, ∃ N : ℕ, ∀ j ≥ N, ∀ k ≥ N,
      lpNorm (iteratedFDeriv ℝ 4 (u j - u k)) s (volume.restrict K) ≤ ε := by
  obtain ⟨C_K, hCK_nn, hCK⟩ :=
    exists_lpNorm_iteratedFDeriv_four_compact_sub_le_sb hn hΩ hs hs_top
      hθ hM2 hK2 hM3 hc_g hcC hlamH hlamLam hKg2s hK hK_sub
  intro ε hε
  let C' := max C_K 1
  have hC'_pos : 0 < C' := by positivity
  let δ := ε / (3 * C')
  have hδ_pos : 0 < δ := by positivity
  obtain ⟨N2, hN2⟩ := hu_cauchy2 δ hδ_pos
  obtain ⟨N3, hN3⟩ := hu_cauchy3 δ hδ_pos
  obtain ⟨Ng, hNg⟩ := hg_cauchy δ hδ_pos
  refine ⟨max N2 (max N3 Ng), fun j hj k hk ↦ ?_⟩
  have hbound := hCK hδ_pos.le hδ_pos.le hδ_pos.le (hu_cd j) (hu_cd k) (hg_cd j) (hg_cd k)
    (hg_bnd j) (hg_bnd k) (hdet j) (hdet k) (hu_ell j) (hu_ell k) (hu2 j) (hu2 k)
    (hhol2 j) (hhol2 k) (hu3 j) (hu3 k) (hg_2s j) (hg_2s k)
    (hN2 j (le_trans (le_max_left _ _) hj) k (le_trans (le_max_left _ _) hk))
    (hN3 j (le_trans ((le_max_left _ _).trans (le_max_right _ _)) hj)
      k (le_trans ((le_max_left _ _).trans (le_max_right _ _)) hk))
    (hNg j (le_trans ((le_max_right _ _).trans (le_max_right _ _)) hj)
      k (le_trans ((le_max_right _ _).trans (le_max_right _ _)) hk))
  refine hbound.trans ?_
  calc C_K * (δ + δ + δ) ≤ C' * (3 * δ) :=
        mul_le_mul (le_max_left _ _) (by linarith) (by linarith) hC'_pos.le
    _ = ε := by dsimp [δ]; field_simp [hC'_pos.ne']

end DifferenceAndCauchy

end TauCeti.PDE

end
