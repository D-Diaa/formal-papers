/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.EllipticBoundarySystems.HelmholtzLeray

import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Unit-Ball Witnesses and Sharpness Counterexamples for the Stokes Pressure Commutator

This companion module to `PaperLib.Analysis.EllipticBoundarySystems.StokesPressureCommutator`
provides (under standard Lean axioms) unit-ball non-vacuity witnesses and zero-Dirichlet-trace
sharpness counterexamples
in arbitrary dimension `2 ≤ d`:

1. `stokes_pressure_commutator_ball_witness`: constructs the explicit nonzero field
   `u(x) = (1 - ‖x‖²) e₀ ∈ H² ∩ H¹₀(B₁(0); ℝ^d)` and computes its exact Laplacian `-2 d e₀` and
   Stokes pressure gradient `-2(d - 1) e₀ ≠ 0`.
2. `not_stokes_pressure_commutator_without_dirichlet_ball`: uses the harmonic polynomial family
   `u_n(x) = Re((x₀ + i x₁)^n) e₀` on `B₁(0)` (`2 ≤ d`) to refute any inequality of the form
   `‖stokesPressureGradL u‖² ≤ α * ‖vecRealLaplacianL u‖² + C * ‖sobolevGradL u₁‖²` without the
   zero Dirichlet trace hypothesis.

## Main declarations

* `TauCeti.PDE.stokes_pressure_commutator_ball_witness`
* `TauCeti.PDE.not_stokes_pressure_commutator_without_dirichlet_ball`
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Set TopologicalSpace Topology
open scoped ContDiff ENNReal Gradient InnerProductSpace NNReal

namespace TauCeti.PDE

section BallWitnesses

private lemma stokesPressureGradL_eq_of_divGradSubLaplacianL_eq {d : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hLip : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (u : SobolevHkVec Ω 2) (p : W1p volume Ω 2)
    (hdiv : divGradSubLaplacianL u = W1p.gradientL p) :
    stokesPressureGradL hd hLip u = W1p.gradientL p := by
  obtain ⟨φ, hφ⟩ := gradProjectionL_mem_range hd hLip (divGradSubLaplacianL u)
  have hperp : ⟪stokesPressureGradL hd hLip u - W1p.gradientL p,
      stokesPressureGradL hd hLip u - W1p.gradientL p⟫_ℝ = 0 := by
    have hq : stokesPressureGradL hd hLip u - W1p.gradientL p = W1p.gradientL (φ - p) := by
      rw [map_sub, hφ, stokesPressureGradL_apply]
    calc ⟪stokesPressureGradL hd hLip u - W1p.gradientL p,
            stokesPressureGradL hd hLip u - W1p.gradientL p⟫_ℝ
        = ⟪stokesPressureGradL hd hLip u - W1p.gradientL p, W1p.gradientL (φ - p)⟫_ℝ :=
          congrArg (⟪stokesPressureGradL hd hLip u - W1p.gradientL p, ·⟫_ℝ) hq
      _ = 0 := by rw [inner_sub_left, inner_stokesPressureGradL_gradient, hdiv, sub_self]
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (by
    rw [← real_inner_self_eq_norm_sq]; exact hperp)))

private lemma value_wkpLineDerivL_zero_one_ae' {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    {Ω : Opens F} (v₁ v₂ : F) (u : Wkp (volume : Measure F) Ω 2 2) :
    (Wkp.value 0 (wkpLineDerivL (Ω := Ω) 0 v₁ (wkpLineDerivL (Ω := Ω) 1 v₂ u)) : F → ℝ) =ᵐ[
      volume.restrict (Ω : Set F)] fun x ↦ ⟪Wkp.iteratedGradient 1 u x v₁, v₂⟫_ℝ := by
  obtain ⟨d₂, hd₂, hgrad₂⟩ := Wkp.exists_hasWeakLineDerivOn_value_and_inner_gradient_ae_eq u v₂
  have hveq : Wkp.value 1 (d₂ : Wkp volume Ω 2 1) = W1p.value d₂ := Wkp.value_one _
  have hd₂' : HasWeakLineDerivOn volume Ω (Wkp.value 2 u)
      (Wkp.value 1 (d₂ : Wkp volume Ω 2 1)) v₂ := hveq.symm ▸ hd₂
  have heq : (d₂ : Wkp volume Ω 2 1) = wkpLineDerivL (Ω := Ω) 1 v₂ u :=
    eq_wkpLineDerivL_of_hasWeakLineDerivOn (k := 1) hd₂'
  rw [← heq, Wkp.value_zero]
  exact (wkpLineDerivL_zero_ae v₁ (d₂ : Wkp volume Ω 2 1)).trans (hgrad₂ v₁)

private lemma w1p_gradient_single0_ae {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (w : Wkp volume Ω 2 2) {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ ∞ f)
    (hw : (Wkp.value 2 w : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict (Ω : Set _)] f) :
    (W1p.gradient (Wkp.firstOrder 1 w) : EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d)) =ᵐ[volume.restrict (Ω : Set _)] _root_.gradient f := by
  have hlo : (Wkp.lowerOrder 1 w : W1p volume Ω 2) = Wkp.firstOrder 1 w :=
    W1p.ext_value (by rw [Wkp.value_lowerOrder_one, Wkp.value_firstOrder])
  rw [← hlo, ← Wkp.iteratedGradient_zero]
  have h0 := Wkp.iteratedGradient_ae_eq_of_contDiffOn 0 (Wkp.lowerOrder 1 w)
    ((hf.of_le (by simp)).contDiffOn) (by simpa only [Wkp.value_succ] using hw)
  filter_upwards [h0] with x hx
  rwa [iteratedGradientChain_zero] at hx

private lemma norm_gradient_single0_sq_eq {d : ℕ} [NeZero d]
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (w : Wkp volume Ω 2 2) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ ∞ f)
    (hw : (Wkp.value 2 w : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict (Ω : Set _)] f) :
    let u : SobolevHkVec Ω 2 := WithLp.toLp 2 fun i : Fin d ↦ if i = 0 then w else 0
    ‖sobolevGradL (sobolevHkVecCastLEL (show 1 ≤ 2 by omega) u)‖ ^ 2 =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), ‖_root_.gradient f x‖ ^ 2 := by
  intro u
  let u₁ : SobolevH1Vec Ω := sobolevHkVecCastLEL (show 1 ≤ 2 by omega) u
  have hu1_0 : u₁ 0 = Wkp.firstOrder 1 w := by
    change sobolevHkVecCastLEL (show 1 ≤ 2 by omega) u 0 = _
    rw [sobolevHkVecCastLEL_apply, wkpCastLEL_one_eq_firstOrderL, Wkp.firstOrderL_apply]
    simp [u]
  have hu1_ne : ∀ i : Fin d, i ≠ 0 → u₁ i = 0 := fun i hi ↦ by
    change sobolevHkVecCastLEL (show 1 ≤ 2 by omega) u i = 0
    rw [sobolevHkVecCastLEL_apply, show u i = 0 from by simp [u, hi], map_zero]
  change ‖sobolevGradL u₁‖ ^ 2 = _
  rw [norm_sobolevGradL_sq_eq]
  have hsum : ∑ i : Fin d, ‖W1p.gradient (u₁ i)‖ ^ 2 = ‖W1p.gradient (Wkp.firstOrder 1 w)‖ ^ 2 := by
    rw [← hu1_0]
    refine Finset.sum_eq_single 0 (fun i _ hi ↦ ?_) (fun h ↦ (h (Finset.mem_univ 0)).elim)
    rw [hu1_ne i hi, ← W1p.gradientL_apply, map_zero, norm_zero, zero_pow two_ne_zero]
  rw [hsum, ← Lp.integral_norm_sq_eq_norm_sq]
  refine integral_congr_ae ?_
  filter_upwards [w1p_gradient_single0_ae w hf hw] with x hx
  rw [hx]

private lemma wkpWeakLaplacian_ae_eq_classical {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (w : Wkp volume Ω 2 2) {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ ∞ f)
    (hw : (Wkp.value 2 w : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict (Ω : Set _)] f) :
    (wkpWeakLaplacian w : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict (Ω : Set _)]
      fun x ↦ ∑ j : Fin d,
        ⟪fderiv ℝ (_root_.gradient f) x (EuclideanSpace.single j (1 : ℝ)),
          EuclideanSpace.single j (1 : ℝ)⟫_ℝ := by
  let e : Fin d → EuclideanSpace ℝ (Fin d) := fun j ↦ EuclideanSpace.single j (1 : ℝ)
  have hlap_val : wkpWeakLaplacian w = Wkp.value 0 (wkpLaplacianL (Ω := Ω) 0 w) :=
    (value_wkpLaplacianL_eq_wkpWeakLaplacian w).symm
  have hsum_val : Wkp.value 0 (wkpLaplacianL (Ω := Ω) 0 w) =
      ∑ j : Fin d, Wkp.value 0 (wkpLineDerivL (Ω := Ω) 0 (e j)
        (wkpLineDerivL (Ω := Ω) 1 (e j) w)) := by
    rw [wkpLaplacianL_apply, ← Wkp.valueL_apply, map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ Wkp.valueL_apply 0 _
  have h1 := Lp.coeFn_finsetSum Finset.univ fun j : Fin d ↦
    Wkp.value 0 (wkpLineDerivL (Ω := Ω) 0 (e j) (wkpLineDerivL (Ω := Ω) 1 (e j) w))
  have h2 := ae_all_iff.2 fun j : Fin d ↦ value_wkpLineDerivL_zero_one_ae' (e j) (e j) w
  have h3 := Wkp.iteratedGradient_ae_eq_of_contDiffOn 1 w ((hf.of_le (by simp)).contDiffOn) hw
  rw [hlap_val, hsum_val]
  filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
  rw [hx1, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hx2 j, hx3, iteratedGradientChain_succ, iteratedGradientChain_zero]

private lemma vecRealLaplacianL_single0_ae {d : ℕ} [NeZero d]
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (w : Wkp volume Ω 2 2) {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ ∞ f)
    (hw : (Wkp.value 2 w : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict (Ω : Set _)] f) :
    let u : SobolevHkVec Ω 2 := WithLp.toLp 2 fun i : Fin d ↦ if i = 0 then w else 0
    (vecRealLaplacianL u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =ᵐ[
      volume.restrict (Ω : Set _)]
      fun x ↦ (∑ j : Fin d, ⟪fderiv ℝ (_root_.gradient f) x (EuclideanSpace.single j (1 : ℝ)),
        EuclideanSpace.single j (1 : ℝ)⟫_ℝ) • EuclideanSpace.single (0 : Fin d) (1 : ℝ) := by
  intro u
  let μ := (volume : Measure (EuclideanSpace ℝ (Fin d))).restrict (Ω : Set _)
  have heq : vecRealLaplacianL u =
      piLpLpEquiv μ (WithLp.toLp 2 fun i : Fin d ↦
        if i = 0 then wkpWeakLaplacian w else 0) := by
    refine (piLpLpEquiv μ).symm.injective ?_
    rw [LinearIsometryEquiv.symm_apply_apply]
    refine PiLp.ext fun i ↦ ?_
    rw [symm_piLpLpEquiv_vecRealLaplacianL_eq]
    by_cases hi : i = 0
    · subst hi
      simpa [u] using value_wkpLaplacianL_eq_wkpWeakLaplacian w
    · simp [u, hi, map_zero]
  rw [heq]
  have hae := piLpLpEquiv_apply_ae (WithLp.toLp 2 fun i : Fin d ↦
    if i = 0 then wkpWeakLaplacian w else (0 : Lp ℝ 2 μ))
  filter_upwards [hae, wkpWeakLaplacian_ae_eq_classical w hf hw,
    Lp.coeFn_zero ℝ 2 μ] with x hx1 hx2 hz0
  rw [hx1]
  ext k
  by_cases hk : k = 0
  · subst hk; simp [hx2]
  · have hzero : ((0 : Lp ℝ 2 μ) : EuclideanSpace ℝ (Fin d) → ℝ) x = 0 := by
      rw [hz0, Pi.zero_apply]
    change (WithLp.toLp 2 fun i : Fin d ↦
        (if i = 0 then wkpWeakLaplacian w else (0 : Lp ℝ 2 μ)) x) k =
      ((∑ j : Fin d, _) • EuclideanSpace.single (0 : Fin d) (1 : ℝ)) k
    rw [PiLp.toLp_apply, ite_eq_right hk, hzero, PiLp.smul_apply, smul_eq_mul,
      EuclideanSpace.single, PiLp.single_apply, ite_eq_right hk, mul_zero]

private lemma div_single0_ae {d : ℕ} [NeZero d] {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (w : Wkp volume Ω 2 2) {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ ∞ f)
    (hw : (Wkp.value 2 w : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict (Ω : Set _)] f) :
    let u : SobolevHkVec Ω 2 := WithLp.toLp 2 fun i : Fin d ↦ if i = 0 then w else 0
    (W1p.value (wkpCastLEL (le_refl 1) (sobolevDivHkL (Ω := Ω) 1 u)) :
      EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict (Ω : Set _)]
      fun x ↦ ⟪_root_.gradient f x, EuclideanSpace.single (0 : Fin d) (1 : ℝ)⟫_ℝ := by
  intro u
  let u₁ : SobolevH1Vec Ω := sobolevHkVecCastLEL (show 1 ≤ 2 by omega) u
  have hdiv_val : W1p.value (wkpCastLEL (le_refl 1) (sobolevDivHkL (Ω := Ω) 1 u)) =
      sobolevDivL u₁ := by
    have h1 := value_wkpCastLEL (le_refl 1) (sobolevDivHkL (Ω := Ω) 1 u)
    have h2 := value_wkpCastLEL (Nat.zero_le 1) (sobolevDivHkL (Ω := Ω) 1 u)
    rw [Wkp.value_one] at h1
    rw [Wkp.value_zero] at h2
    rw [h1, ← h2]
    exact value_sobolevDivHkL_eq_sobolevDivL 1 u
  have hu1_0 : u₁ 0 = Wkp.firstOrder 1 w := by
    change sobolevHkVecCastLEL (show 1 ≤ 2 by omega) u 0 = _
    rw [sobolevHkVecCastLEL_apply, wkpCastLEL_one_eq_firstOrderL, Wkp.firstOrderL_apply]
    simp [u]
  have hu1_ne : ∀ i : Fin d, i ≠ 0 → u₁ i = 0 := fun i hi ↦ by
    change sobolevHkVecCastLEL (show 1 ≤ 2 by omega) u i = 0
    rw [sobolevHkVecCastLEL_apply, show u i = 0 from by simp [u, hi], map_zero]
  have hsum : sobolevDivL u₁ = w1pPartialDerivL 0 (Wkp.firstOrder 1 w) := by
    rw [sobolevDivL_apply, ← hu1_0]
    refine Finset.sum_eq_single 0 (fun i _ hi ↦ ?_) (fun h ↦ (h (Finset.mem_univ 0)).elim)
    rw [hu1_ne i hi, map_zero]
  rw [hdiv_val, hsum]
  filter_upwards [w1pPartialDerivL_apply_ae 0 (Wkp.firstOrder 1 w),
    w1p_gradient_single0_ae w hf hw] with x hx1 hx2
  rw [hx1, hx2, real_inner_comm]

private lemma w1p_gradient_ae_eq_of_contDiff {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (p : W1p volume Ω 2) {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : ContDiff ℝ ∞ g)
    (hp : (W1p.value p : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict (Ω : Set _)] g) :
    (W1p.gradient p : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =ᵐ[
      volume.restrict (Ω : Set _)] _root_.gradient g := by
  let p1 : Wkp volume Ω 2 1 := p
  rw [← Wkp.iteratedGradient_zero p1]
  have h0 := Wkp.iteratedGradient_ae_eq_of_contDiffOn 0 p1
    ((hg.of_le (by simp)).contDiffOn)
    (by change (Wkp.value 1 p1 : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[_] g; rwa [Wkp.value_one])
  filter_upwards [h0] with x hx
  rwa [iteratedGradientChain_zero] at hx

/-- **Under standard Lean axioms, unit-ball witness for the Stokes pressure commutator (`2 ≤
d`)**:
on `B₁(0) ⊆ ℝ^d`, the smooth field `u(x) = (1 - ‖x‖²) e₀` is nonzero in `H² ∩ H¹₀(B₁(0); ℝ^d)`
and has `Δ u = -2 d e₀` and nontrivial Stokes pressure gradient `∇ p_s(u) = -2(d - 1) e₀ ≠ 0`. -/
theorem stokes_pressure_commutator_ball_witness {d : ℕ} (hd2 : 2 ≤ d) :
    let Ω : Opens (EuclideanSpace ℝ (Fin d)) := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
    let hLip : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))) :=
      (isBoundedCkHolderDomain_ball hd2 (show 1 ≤ 2 by omega) zero_le_one le_rfl one_pos
        0).isBoundedLipschitzDomain
    let i₀ : Fin d := ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hd2⟩
    let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i₀ (1 : ℝ)
    ∃ u : SobolevHkVec Ω 2,
      u ≠ 0 ∧
      (∀ i : Fin d, HasZeroDirichletTrace (u i)) ∧
      (Wkp.value 2 (u i₀) : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict (Ω : Set _)]
        (fun x ↦ 1 - ‖x‖ ^ 2) ∧
      (∀ i : Fin d, i ≠ i₀ → u i = 0) ∧
      (vecRealLaplacianL u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =ᵐ[
        volume.restrict (Ω : Set _)] (fun _ ↦ (-2 * (d : ℝ)) • e₀) ∧
      (stokesPressureGradL (Nat.lt_of_lt_of_le Nat.zero_lt_two hd2) hLip u :
        EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =ᵐ[
          volume.restrict (Ω : Set _)] (fun _ ↦ (-2 * ((d : ℝ) - 1)) • e₀) ∧
      stokesPressureGradL (Nat.lt_of_lt_of_le Nat.zero_lt_two hd2) hLip u ≠ 0 := by
  intro Ω hLip i₀ e₀
  have hd : 0 < d := Nat.lt_of_lt_of_le Nat.zero_lt_two hd2
  have : NeZero d := ⟨hd.ne'⟩
  have hi₀_eq : i₀ = (0 : Fin d) := rfl
  let μ := (volume : Measure (EuclideanSpace ℝ (Fin d))).restrict (Ω : Set _)
  let f : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ 1 - ‖x‖ ^ 2
  have hf_eq : ∀ x : EuclideanSpace ℝ (Fin d), f x = 1 - ∑ k : Fin d, (x k) ^ 2 := fun x ↦ by
    dsimp only [f]
    rw [EuclideanSpace.norm_sq_eq]
    simp_rw [Real.norm_eq_abs, sq_abs]
  have hf_cd : ContDiff ℝ ∞ f := by
    rw [show f = fun x ↦ 1 - ∑ k : Fin d, (x k) ^ 2 from funext hf_eq]
    exact contDiff_const.sub (ContDiff.sum fun k _ ↦
      ((EuclideanSpace.proj (𝕜 := ℝ) k : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).contDiff).pow 2)
  have hf_grad : ∀ x : EuclideanSpace ℝ (Fin d), _root_.gradient f x = (-2 : ℝ) • x := fun x ↦ by
    have hsq : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 2)
        ((2 : ℕ) • (innerSL ℝ x).comp (ContinuousLinearMap.id ℝ _)) x :=
      (hasFDerivAt_id x).norm_sq
    have hfd : HasFDerivAt f (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))
        ((-2 : ℝ) • x)) x := by
      have h1 := (hasFDerivAt_const (1 : ℝ) x).sub hsq
      convert h1 using 1
      ext v
      simp
    exact (hasGradientAt_iff_hasFDerivAt.mpr hfd).gradient
  have hf_hess : ∀ x : EuclideanSpace ℝ (Fin d),
      fderiv ℝ (_root_.gradient f) x = (-2 : ℝ) • ContinuousLinearMap.id ℝ _ := fun x ↦ by
    rw [show _root_.gradient f = fun y ↦ (-2 : ℝ) • y from funext hf_grad]
    exact (((-2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)))).hasFDerivAt.fderiv
  obtain ⟨w₀, hw₀⟩ := Wkp.exists_value_ae_eq_of_contDiffOn_of_isCompact (mu := volume) (Omega := Ω)
    (p := 2) 2 isOpen_univ (hf_cd.of_le (by simp)).contDiffOn (isCompact_closedBall 0 1)
    Metric.ball_subset_closedBall (subset_univ _)
  let u : SobolevHkVec Ω 2 := WithLp.toLp 2 fun i : Fin d ↦ if i = 0 then w₀ else 0
  have hu_dir : ∀ i : Fin d, HasZeroDirichletTrace (u i) := fun i ↦ by
    rw [hasZeroDirichletTrace_iff]
    by_cases hi : i = 0
    · subst hi
      change Wkp.firstOrder 1 w₀ ∈ w1p0Submodule volume Ω 2
      rw [mem_w1p0Submodule_iff_frontierTraceEuclidL_eq_zero hd hLip]
      refine Lp.eq_zero_iff_ae_eq_zero.2 ?_
      have htr := frontierTraceEuclidL_ae_eq_of_continuousOn hd hLip
        hf_cd.continuous.continuousOn (by rw [Wkp.value_firstOrder]; exact hw₀)
      have hmem : ∀ᵐ x ∂euclideanSurfaceMeasure (Ω : Set _),
          x ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
        rw [euclideanSurfaceMeasure_def]
        exact ae_restrict_mem isClosed_frontier.measurableSet
      filter_upwards [htr, hmem] with x hx1 hxfr
      rw [hx1]
      have hsp : x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := by
        simpa [Ω, frontier_ball (0 : EuclideanSpace ℝ (Fin d)) one_ne_zero] using hxfr
      rw [mem_sphere_zero_iff_norm] at hsp
      simp [f, hsp]
    · have hu0 : u i = 0 := by simp [u, hi]
      rw [hu0, ← Wkp.firstOrderL_apply, map_zero]
      exact Submodule.zero_mem _
  have hu_ne : u ≠ 0 := fun h0 ↦ by
    have hw0_eq : Wkp.value 2 w₀ = 0 := by
      have h := congrArg (fun v : SobolevHkVec Ω 2 ↦ v 0) h0
      simp only [u, PiLp.zero_apply] at h
      have hw0' : w₀ = 0 := by simpa using h
      rw [hw0', ← Wkp.valueL_apply, map_zero]
    have hae0 : (fun x : EuclideanSpace ℝ (Fin d) ↦ f x) =ᵐ[μ] 0 := by
      refine hw₀.symm.trans ?_
      rw [hw0_eq]
      exact Lp.coeFn_zero ℝ 2 μ
    have hsub : Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2) ⊆ (Ω : Set _) :=
      Metric.ball_subset_ball (by norm_num)
    have hae_ball : ∀ᵐ x ∂volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2)),
        x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2) ∧ f x = 0 :=
      (ae_restrict_mem measurableSet_ball).and (ae_restrict_of_ae_restrict_of_subset hsub hae0)
    have : NeZero (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2))) :=
      ⟨fun h ↦ by
        have hpos' : 0 < volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2)) :=
          Metric.measure_ball_pos volume 0 (by norm_num)
        have h0' : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2)) = 0 := by
          simpa [Measure.restrict_apply' isOpen_ball.measurableSet] using
            congrArg (fun ν : Measure _ ↦ ν (Metric.ball 0 (1 / 2))) h
        exact hpos'.ne' h0'⟩
    obtain ⟨x, hxm, hx0⟩ := hae_ball.exists
    rw [mem_ball_zero_iff] at hxm
    have hlt : ‖x‖ ^ 2 < 1 := by nlinarith [norm_nonneg x]
    have hfpos : 0 < f x := sub_pos.mpr hlt
    exact hfpos.ne' hx0
  have hlap_ae : (vecRealLaplacianL u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =ᵐ[μ]
      fun _ ↦ (-2 * (d : ℝ)) • e₀ := by
    filter_upwards [vecRealLaplacianL_single0_ae w₀ hf_cd hw₀] with x hx
    rw [hx]
    have he0_eq : EuclideanSpace.single (0 : Fin d) (1 : ℝ) = e₀ := rfl
    rw [he0_eq]
    congr 1
    have hsum : ∑ j : Fin d, ⟪fderiv ℝ (_root_.gradient f) x (EuclideanSpace.single j (1 : ℝ)),
        EuclideanSpace.single j (1 : ℝ)⟫_ℝ = ∑ _j : Fin d, (-2 : ℝ) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hf_hess x, smul_apply, ContinuousLinearMap.id_apply, inner_smul_left,
        EuclideanSpace.inner_single_left]
      simp
    rw [hsum, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_comm]
  let div1 : W1p volume Ω 2 := wkpCastLEL (le_refl 1) (sobolevDivHkL (Ω := Ω) 1 u)
  have hdiv_ae : (W1p.value div1 : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[μ] fun x ↦ -2 * x 0 := by
    filter_upwards [div_single0_ae w₀ hf_cd hw₀] with x hx
    rw [hx, hf_grad, inner_smul_left, EuclideanSpace.inner_single_right]
    simp
  let g_div : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ -2 * x 0
  have hg_cd : ContDiff ℝ ∞ g_div :=
    contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin d) :
      EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).contDiff
  have hg_grad : ∀ x : EuclideanSpace ℝ (Fin d), _root_.gradient g_div x = (-2 : ℝ) • e₀ :=
    fun x ↦ by
    have hfd : HasFDerivAt g_div (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))
        ((-2 : ℝ) • e₀)) x := by
      have h0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ y 0)
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin d) :
            EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) x :=
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin d) :
          EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).hasFDerivAt
      have h1 := h0.const_mul (-2 : ℝ)
      convert h1 using 1
      ext v
      simp [e₀, hi₀_eq, EuclideanSpace.inner_single_left]
    exact (hasGradientAt_iff_hasFDerivAt.mpr hfd).gradient
  have hgrad_div_ae : (W1p.gradient div1 :
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =ᵐ[μ] fun _ ↦ (-2 : ℝ) • e₀ := by
    filter_upwards [w1p_gradient_ae_eq_of_contDiff div1 hg_cd hdiv_ae] with x hx
    rw [hx, hg_grad]
  let p₀ : W1p volume Ω 2 := (-2 * ((d : ℝ) - 1)) • coordW1pBall (1 : ℝ) (0 : Fin d)
  have hp₀_val : (W1p.value p₀ : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[μ]
      fun x ↦ (-2 * ((d : ℝ) - 1)) * x 0 := by
    have hv : W1p.value p₀ =
        (-2 * ((d : ℝ) - 1)) • W1p.value (coordW1pBall (1 : ℝ) (0 : Fin d)) := by
      dsimp only [p₀]
      rw [← W1p.valueL_apply, map_smul, W1p.valueL_apply]
    rw [hv]
    filter_upwards [Lp.coeFn_smul (-2 * ((d : ℝ) - 1))
        (W1p.value (coordW1pBall (1 : ℝ) (0 : Fin d))),
      value_coordW1pBall_ae (1 : ℝ) (0 : Fin d)] with x h1 h2
    rw [h1, Pi.smul_apply, smul_eq_mul, h2]
  have hp₀_cd : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin d) ↦ (-2 * ((d : ℝ) - 1)) * x 0) :=
    contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin d) :
      EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).contDiff
  have hp₀_grad_ae : (W1p.gradient p₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =ᵐ[μ]
      fun _ ↦ (-2 * ((d : ℝ) - 1)) • e₀ := by
    filter_upwards [w1p_gradient_ae_eq_of_contDiff p₀ hp₀_cd hp₀_val] with x hx
    rw [hx]
    have hfd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ (-2 * ((d : ℝ) - 1)) * y 0)
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))
          ((-2 * ((d : ℝ) - 1)) • e₀)) x := by
      have h0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ y 0)
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin d) :
            EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) x :=
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin d) :
          EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).hasFDerivAt
      have h1 := h0.const_mul (-2 * ((d : ℝ) - 1))
      convert h1 using 1
      ext v
      simp [e₀, hi₀_eq, EuclideanSpace.inner_single_left]
    exact (hasGradientAt_iff_hasFDerivAt.mpr hfd).gradient
  have hdivSub_eq : divGradSubLaplacianL u = W1p.gradientL p₀ := by
    refine Lp.ext ?_
    filter_upwards [Lp.coeFn_sub (vecRealLaplacianL u) (W1p.gradientL div1),
      hlap_ae, hgrad_div_ae, hp₀_grad_ae] with x hsub h1 h2 h3
    rw [divGradSubLaplacianL_apply]
    change (vecRealLaplacianL u - W1p.gradientL div1) x = _
    rw [hsub, Pi.sub_apply, h1, W1p.gradientL_apply, h2, W1p.gradientL_apply, h3, ← sub_smul]
    congr 1
    ring
  have hsp_eq := stokesPressureGradL_eq_of_divGradSubLaplacianL_eq hd hLip u p₀ hdivSub_eq
  have hsp_ae : (stokesPressureGradL hd hLip u :
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =ᵐ[μ]
      fun _ ↦ (-2 * ((d : ℝ) - 1)) • e₀ := by
    rw [hsp_eq, W1p.gradientL_apply]
    exact hp₀_grad_ae
  have hsp_ne : stokesPressureGradL hd hLip u ≠ 0 := fun h0 ↦ by
    have hae0 : ∀ᵐ _x ∂μ, (-2 * ((d : ℝ) - 1)) • e₀ = (0 : EuclideanSpace ℝ (Fin d)) := by
      filter_upwards [hsp_ae, Lp.coeFn_zero (EuclideanSpace ℝ (Fin d)) 2 μ] with x h1 h2
      have h0x : (stokesPressureGradL hd hLip u :
          EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) x = 0 := by
        rw [h0, h2, Pi.zero_apply]
      exact h1.symm.trans h0x
    have hpos : 0 < μ (Ω : Set _) := by
      rw [Measure.restrict_apply' Ω.isOpen.measurableSet, inter_self]
      exact Ω.isOpen.measure_pos volume ⟨0, mem_ball_self one_pos⟩
    have : NeZero μ := ⟨fun h ↦ by simp [h] at hpos⟩
    obtain ⟨_x, hzero⟩ := hae0.exists
    have hsc : (-2 * ((d : ℝ) - 1)) = 0 := by
      have h0e : e₀ ≠ 0 := by
        intro h
        have := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v 0) h
        simp [e₀, hi₀_eq] at this
      exact (smul_eq_zero.mp hzero).resolve_right h0e
    have hd1 : (d : ℝ) - 1 ≠ 0 := by
      have : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
      linarith
    exact absurd hsc (mul_ne_zero (by norm_num) hd1)
  refine ⟨u, hu_ne, hu_dir, ?_, fun i hi ↦ by simp [u, show i ≠ 0 from hi],
    hlap_ae, hsp_ae, hsp_ne⟩
  simpa [u, hi₀_eq] using hw₀

private def hpI0 {d : ℕ} (hd2 : 2 ≤ d) : Fin d :=
  ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hd2⟩

private def hpI1 {d : ℕ} (hd2 : 2 ≤ d) : Fin d :=
  ⟨1, by omega⟩

private lemma hpI0_ne_hpI1 {d : ℕ} (hd2 : 2 ≤ d) : hpI0 hd2 ≠ hpI1 hd2 := by
  intro h
  have := congrArg Fin.val h
  simp [hpI0, hpI1] at this

private def hpZMap {d : ℕ} (hd2 : 2 ≤ d) : EuclideanSpace ℝ (Fin d) →L[ℝ] ℂ :=
  (EuclideanSpace.proj (𝕜 := ℝ) (hpI0 hd2)).smulRight (1 : ℂ) +
    (EuclideanSpace.proj (𝕜 := ℝ) (hpI1 hd2)).smulRight Complex.I

private lemma hpZMap_single_zero {d : ℕ} (hd2 : 2 ≤ d) :
    hpZMap hd2 (EuclideanSpace.single (hpI0 hd2) (1 : ℝ)) = 1 := by
  simp [hpZMap, hpI0_ne_hpI1 hd2]

private lemma hpZMap_single_one {d : ℕ} (hd2 : 2 ≤ d) :
    hpZMap hd2 (EuclideanSpace.single (hpI1 hd2) (1 : ℝ)) = Complex.I := by
  simp [hpZMap, (hpI0_ne_hpI1 hd2).symm]

private lemma hpZMap_single_of_ne {d : ℕ} (hd2 : 2 ≤ d) {j : Fin d}
    (hj0 : j ≠ hpI0 hd2) (hj1 : j ≠ hpI1 hd2) :
    hpZMap hd2 (EuclideanSpace.single j (1 : ℝ)) = 0 := by
  simp [hpZMap, hj0, hj1]

private lemma harmonicPoly_grad {d : ℕ} (hd2 : 2 ≤ d) (n : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) :
    _root_.gradient (fun y ↦ (hpZMap hd2 y ^ n).re) x =
      ((n : ℝ) * (hpZMap hd2 x ^ (n - 1)).re) • EuclideanSpace.single (hpI0 hd2) (1 : ℝ) -
        ((n : ℝ) * (hpZMap hd2 x ^ (n - 1)).im) • EuclideanSpace.single (hpI1 hd2) (1 : ℝ) := by
  let φ : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ (hpZMap hd2 y ^ n).re
  have hi_ne : hpI0 hd2 ≠ hpI1 hd2 := hpI0_ne_hpI1 hd2
  have hfd : HasFDerivAt φ (Complex.reCLM.comp
      (((n : ℂ) * hpZMap hd2 x ^ (n - 1)) •
        (hpZMap hd2 : EuclideanSpace ℝ (Fin d) →L[ℝ] ℂ))) x := by
    have hp := (hasDerivAt_pow n (hpZMap hd2 x)).comp_hasFDerivAt x (hpZMap hd2).hasFDerivAt
    exact Complex.reCLM.hasFDerivAt.comp x hp
  have hcomp : ∀ j : Fin d,
      ⟪_root_.gradient φ x, EuclideanSpace.single j (1 : ℝ)⟫_ℝ =
        ((n : ℂ) * hpZMap hd2 x ^ (n - 1) * hpZMap hd2 (EuclideanSpace.single j (1 : ℝ))).re :=
    fun j ↦ by
    rw [inner_gradient_left, hfd.fderiv]
    simp [mul_assoc]
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  refine ext_inner_right ℝ fun w ↦ ?_
  rw [← b.sum_repr' w, inner_sum, inner_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [inner_smul_right, inner_smul_right]
  congr 1
  simp only [b, EuclideanSpace.basisFun_apply]
  rw [hcomp j]
  by_cases hj0 : j = hpI0 hd2
  · subst hj0
    rw [hpZMap_single_zero hd2, mul_one,
      show ((n : ℂ) * hpZMap hd2 x ^ (n - 1)).re = (n : ℝ) * (hpZMap hd2 x ^ (n - 1)).re from
        by simp,
      inner_sub_left, inner_smul_left, inner_smul_left,
      EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_left]
    simp [hi_ne.symm]
  · by_cases hj1 : j = hpI1 hd2
    · subst hj1
      rw [hpZMap_single_one hd2, Complex.mul_I_re,
        show ((n : ℂ) * hpZMap hd2 x ^ (n - 1)).im = (n : ℝ) * (hpZMap hd2 x ^ (n - 1)).im from
          by simp,
        inner_sub_left, inner_smul_left, inner_smul_left,
        EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_left]
      simp [hi_ne]
    · rw [hpZMap_single_of_ne hd2 hj0 hj1, mul_zero, Complex.zero_re, inner_sub_left,
        inner_smul_left, inner_smul_left, EuclideanSpace.inner_single_left,
        EuclideanSpace.inner_single_left]
      simp [hj0, hj1]

private lemma harmonicPoly_laplacian_zero {d : ℕ} (hd2 : 2 ≤ d) (n : ℕ) (hn2 : 2 ≤ n)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∑ j : Fin d, ⟪fderiv ℝ (_root_.gradient (fun y ↦ (hpZMap hd2 y ^ n).re)) x
        (EuclideanSpace.single j (1 : ℝ)),
      EuclideanSpace.single j (1 : ℝ)⟫_ℝ = 0 := by
  let φ : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ (hpZMap hd2 y ^ n).re
  have hi_ne : hpI0 hd2 ≠ hpI1 hd2 := hpI0_ne_hpI1 hd2
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single (hpI0 hd2) (1 : ℝ)
  let e₁ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single (hpI1 hd2) (1 : ℝ)
  let φ₁ : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ (hpZMap hd2 y ^ (n - 1)).re
  let ψ₁ : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ (hpZMap hd2 y ^ (n - 1)).im
  have hgrad_fun : _root_.gradient φ = fun y ↦ ((n : ℝ) * φ₁ y) • e₀ - ((n : ℝ) * ψ₁ y) • e₁ :=
    funext (harmonicPoly_grad hd2 n)
  let L_d : EuclideanSpace ℝ (Fin d) →L[ℝ] ℂ :=
    (((n - 1 : ℕ) : ℂ) * hpZMap hd2 x ^ (n - 2)) • hpZMap hd2
  have hpow_d :
      HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ hpZMap hd2 y ^ (n - 1)) L_d x := by
    have hp := (hasDerivAt_pow (n - 1) (hpZMap hd2 x)).comp_hasFDerivAt x (hpZMap hd2).hasFDerivAt
    have hL : ((↑(n - 1) : ℂ) * hpZMap hd2 x ^ (n - 1 - 1)) •
        (hpZMap hd2 : EuclideanSpace ℝ (Fin d) →L[ℝ] ℂ) = L_d := by
      rw [show n - 1 - 1 = n - 2 by omega]
    exact hL ▸ hp
  have hfd_φ : HasFDerivAt φ₁ (Complex.reCLM.comp L_d) x :=
    (Complex.reCLM.hasFDerivAt (x := hpZMap hd2 x ^ (n - 1))).comp x hpow_d
  have hfd_ψ : HasFDerivAt ψ₁ (Complex.imCLM.comp L_d) x :=
    (Complex.imCLM.hasFDerivAt (x := hpZMap hd2 x ^ (n - 1))).comp x hpow_d
  have hfd_g : HasFDerivAt (_root_.gradient φ)
      (((n : ℝ) • (Complex.reCLM.comp L_d)).smulRight e₀ -
        ((n : ℝ) • (Complex.imCLM.comp L_d)).smulRight e₁) x := by
    rw [hgrad_fun]
    exact ((hfd_φ.const_mul (n : ℝ)).smul_const e₀).sub ((hfd_ψ.const_mul (n : ℝ)).smul_const e₁)
  have he0_eq : ⟪e₀, e₀⟫_ℝ = 1 := by simp [e₀]
  have he1_eq : ⟪e₁, e₁⟫_ℝ = 1 := by simp [e₁]
  have he01_eq : ⟪e₀, e₁⟫_ℝ = 0 := by simp [e₀, e₁, EuclideanSpace.inner_single_left, hi_ne]
  have he10_eq : ⟪e₁, e₀⟫_ℝ = 0 := by rw [real_inner_comm, he01_eq]
  have hLe0 : L_d e₀ = ((n - 1 : ℕ) : ℂ) * hpZMap hd2 x ^ (n - 2) := by
    dsimp only [L_d, e₀]
    rw [smul_apply, smul_eq_mul, hpZMap_single_zero hd2, mul_one]
  have hLe1 : L_d e₁ = (((n - 1 : ℕ) : ℂ) * hpZMap hd2 x ^ (n - 2)) * Complex.I := by
    dsimp only [L_d, e₁]
    rw [smul_apply, smul_eq_mul, hpZMap_single_one hd2]
  have hterm : ∀ j : Fin d,
      ⟪fderiv ℝ (_root_.gradient φ) x (EuclideanSpace.single j (1 : ℝ)),
        EuclideanSpace.single j (1 : ℝ)⟫_ℝ =
        if j = hpI0 hd2 then (n : ℝ) * ((n - 1 : ℕ) : ℝ) * (hpZMap hd2 x ^ (n - 2)).re
        else if j = hpI1 hd2 then -((n : ℝ) * ((n - 1 : ℕ) : ℝ) * (hpZMap hd2 x ^ (n - 2)).re)
        else 0 := fun j ↦ by
    rw [hfd_g.fderiv, sub_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.smulRight_apply, smul_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul,
      smul_eq_mul, inner_sub_left, inner_smul_left, inner_smul_left]
    by_cases hj0 : j = hpI0 hd2
    · subst hj0
      have hj_eq : EuclideanSpace.single (hpI0 hd2) (1 : ℝ) = e₀ := rfl
      rw [hj_eq, hLe0, he0_eq, he10_eq]
      simp [mul_assoc]
    · by_cases hj1 : j = hpI1 hd2
      · subst hj1
        have hj_eq : EuclideanSpace.single (hpI1 hd2) (1 : ℝ) = e₁ := rfl
        rw [hj_eq, hLe1, he01_eq, he1_eq]
        simp [hj0, mul_assoc]
      · have hLj : L_d (EuclideanSpace.single j (1 : ℝ)) = 0 := by
          dsimp only [L_d]
          rw [smul_apply, hpZMap_single_of_ne hd2 hj0 hj1, smul_zero]
        rw [hLj]
        simp [hj0, hj1]
  simp_rw [show (fun y ↦ (hpZMap hd2 y ^ n).re) = φ from rfl, hterm]
  have hsplit : ∀ j : Fin d,
      (if j = hpI0 hd2 then (n : ℝ) * ((n - 1 : ℕ) : ℝ) * (hpZMap hd2 x ^ (n - 2)).re
        else if j = hpI1 hd2 then -((n : ℝ) * ((n - 1 : ℕ) : ℝ) * (hpZMap hd2 x ^ (n - 2)).re)
        else 0) =
      (if j = hpI0 hd2 then (n : ℝ) * ((n - 1 : ℕ) : ℝ) * (hpZMap hd2 x ^ (n - 2)).re else 0) +
        (if j = hpI1 hd2 then -((n : ℝ) * ((n - 1 : ℕ) : ℝ) * (hpZMap hd2 x ^ (n - 2)).re)
        else 0) :=
    fun j ↦ by
    by_cases hj0 : j = hpI0 hd2
    · subst hj0; simp [hi_ne]
    · by_cases hj1 : j = hpI1 hd2
      · subst hj1; simp [hi_ne.symm]
      · simp [hj0, hj1]
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib]
  have h1 : (∑ j : Fin d, if j = hpI0 hd2 then
      (n : ℝ) * ((n - 1 : ℕ) : ℝ) * (hpZMap hd2 x ^ (n - 2)).re else 0) =
      (n : ℝ) * ((n - 1 : ℕ) : ℝ) * (hpZMap hd2 x ^ (n - 2)).re := by
    simp
  have h2 : (∑ j : Fin d, if j = hpI1 hd2 then
      -((n : ℝ) * ((n - 1 : ℕ) : ℝ) * (hpZMap hd2 x ^ (n - 2)).re) else 0) =
      -((n : ℝ) * ((n - 1 : ℕ) : ℝ) * (hpZMap hd2 x ^ (n - 2)).re) := by
    simp
  rw [h1, h2, add_neg_cancel]

private lemma harmonicPoly_grad_norm_sq {d : ℕ} (hd2 : 2 ≤ d) (k : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖_root_.gradient (fun y ↦ (hpZMap hd2 y ^ k).re) x‖ ^ 2 =
      (k : ℝ) ^ 2 * ‖hpZMap hd2 x‖ ^ (2 * (k - 1)) := by
  have hi_ne : hpI0 hd2 ≠ hpI1 hd2 := hpI0_ne_hpI1 hd2
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single (hpI0 hd2) (1 : ℝ)
  let e₁ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single (hpI1 hd2) (1 : ℝ)
  have he0 : ‖e₀‖ = 1 := by simp [e₀]
  have he1 : ‖e₁‖ = 1 := by simp [e₁]
  have he01 : ⟪e₀, e₁⟫_ℝ = 0 := by simp [e₀, e₁, EuclideanSpace.inner_single_left, hi_ne]
  rw [harmonicPoly_grad hd2 k x, norm_sub_sq_real, norm_smul, norm_smul, he0, he1,
    mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
    inner_smul_left, inner_smul_right, he01, mul_zero, mul_zero, mul_zero, sub_zero]
  have hc : (hpZMap hd2 x ^ (k - 1)).re ^ 2 + (hpZMap hd2 x ^ (k - 1)).im ^ 2 =
      ‖hpZMap hd2 x‖ ^ (2 * (k - 1)) := by
    have hpow : ‖hpZMap hd2 x ^ (k - 1)‖ ^ 2 = ‖hpZMap hd2 x‖ ^ (2 * (k - 1)) := by
      rw [norm_pow, ← pow_mul, mul_comm]
    rw [← hpow, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
  calc ((k : ℝ) * (hpZMap hd2 x ^ (k - 1)).re) ^ 2 +
        ((k : ℝ) * (hpZMap hd2 x ^ (k - 1)).im) ^ 2
      = (k : ℝ) ^ 2 *
          ((hpZMap hd2 x ^ (k - 1)).re ^ 2 + (hpZMap hd2 x ^ (k - 1)).im ^ 2) := by ring
    _ = (k : ℝ) ^ 2 * ‖hpZMap hd2 x‖ ^ (2 * (k - 1)) := by rw [hc]

private lemma harmonicPoly_grad_pos {d : ℕ} (hd2 : 2 ≤ d) (n : ℕ) (hn2 : 2 ≤ n)
    (hgrad_int : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      ‖_root_.gradient (fun y ↦ (hpZMap hd2 y ^ n).re) x‖ ^ 2)
      (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1))) :
    0 < ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1,
      ‖_root_.gradient (fun y ↦ (hpZMap hd2 y ^ n).re) x‖ ^ 2 := by
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single (hpI0 hd2) (1 : ℝ)
  let x₀ : EuclideanSpace ℝ (Fin d) := (1 / 2 : ℝ) • e₀
  let B : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball x₀ (1 / 4)
  have he0 : ‖e₀‖ = 1 := by simp [e₀]
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hB_sub : B ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 := fun x hx ↦ by
    rw [mem_ball] at hx
    rw [mem_ball_zero_iff]
    have hx0_norm : ‖x₀‖ = 1 / 2 := by simp [x₀, norm_smul, he0]
    calc ‖x‖ = ‖(x - x₀) + x₀‖ := by rw [sub_add_cancel]
      _ ≤ ‖x - x₀‖ + ‖x₀‖ := norm_add_le _ _
      _ < 1 / 4 + 1 / 2 := add_lt_add_of_lt_of_le hx hx0_norm.le
      _ < 1 := by norm_num
  have hB_lb : ∀ x ∈ B, (n : ℝ) ^ 2 * (1 / 4 : ℝ) ^ (2 * (n - 1)) ≤
      ‖_root_.gradient (fun y ↦ (hpZMap hd2 y ^ n).re) x‖ ^ 2 := fun x hx ↦ by
    rw [harmonicPoly_grad_norm_sq hd2 n x]
    have hx_dist : |x (hpI0 hd2) - 1 / 2| < 1 / 4 := by
      have h1 : |x (hpI0 hd2) - x₀ (hpI0 hd2)| ≤ ‖x - x₀‖ := by
        simpa only [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (x - x₀) (hpI0 hd2)
      have hx0_i : x₀ (hpI0 hd2) = 1 / 2 := by simp [x₀, e₀]
      rw [hx0_i] at h1
      exact h1.trans_lt (mem_ball.1 hx)
    have hx_i0 : 1 / 4 ≤ x (hpI0 hd2) := by linarith [(abs_lt.1 hx_dist).1]
    have hz_lb : 1 / 4 ≤ ‖hpZMap hd2 x‖ := by
      have hre : (hpZMap hd2 x).re = x (hpI0 hd2) := by simp [hpZMap]
      exact hx_i0.trans (hre ▸ Complex.re_le_norm (hpZMap hd2 x))
    gcongr
  let c : ℝ := (n : ℝ) ^ 2 * (1 / 4 : ℝ) ^ (2 * (n - 1))
  have hc_pos : 0 < c := by positivity
  have hB_lt_top : volume B < ⊤ := isBounded_ball.measure_lt_top
  have hB_meas : 0 < (volume B).toReal :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume x₀ (by norm_num)).ne' hB_lt_top.ne
  have hset_le : ∫ _x in B, c ≤
      ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1,
        ‖_root_.gradient (fun y ↦ (hpZMap hd2 y ^ n).re) x‖ ^ 2 := by
    refine (setIntegral_mono_on (integrableOn_const (hs := hB_lt_top.ne))
      (hgrad_int.mono_measure (Measure.restrict_mono hB_sub le_rfl))
      measurableSet_ball hB_lb).trans ?_
    exact setIntegral_mono_set hgrad_int (Eventually.of_forall fun x ↦ sq_nonneg _)
      hB_sub.eventuallySubset
  rw [setIntegral_const, smul_eq_mul, Measure.real_def] at hset_le
  exact (mul_pos hB_meas hc_pos).trans_le hset_le

private lemma harmonicPoly_zMap_norm_le_one {d : ℕ} (hd2 : 2 ≤ d)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) :
    ‖hpZMap hd2 x‖ ≤ 1 := by
  have hi_ne : hpI0 hd2 ≠ hpI1 hd2 := hpI0_ne_hpI1 hd2
  rw [mem_ball_zero_iff] at hx
  have hz_sq : ‖hpZMap hd2 x‖ ^ 2 = x (hpI0 hd2) ^ 2 + x (hpI1 hd2) ^ 2 := by
    have hz_eq : hpZMap hd2 x = (x (hpI0 hd2) : ℂ) + (x (hpI1 hd2) : ℂ) * Complex.I := by
      simp [hpZMap, mul_comm]
    rw [hz_eq, ← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I, sq, sq]
  have hsum_le : x (hpI0 hd2) ^ 2 + x (hpI1 hd2) ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm : ∀ j : Fin d, (if j = hpI0 hd2 then x j ^ 2 else 0) +
        (if j = hpI1 hd2 then x j ^ 2 else 0) ≤ ‖x j‖ ^ 2 := fun j ↦ by
      rw [Real.norm_eq_abs, sq_abs]
      by_cases hj0 : j = hpI0 hd2
      · subst hj0; simp [hi_ne]
      · by_cases hj1 : j = hpI1 hd2
        · subst hj1; simp [hi_ne.symm]
        · simp [hj0, hj1, sq_nonneg]
    calc x (hpI0 hd2) ^ 2 + x (hpI1 hd2) ^ 2
        = (∑ j : Fin d, if j = hpI0 hd2 then x j ^ 2 else 0) +
            (∑ j : Fin d, if j = hpI1 hd2 then x j ^ 2 else 0) := by simp
      _ = ∑ j : Fin d, ((if j = hpI0 hd2 then x j ^ 2 else 0) +
            (if j = hpI1 hd2 then x j ^ 2 else 0)) := by rw [← Finset.sum_add_distrib]
      _ ≤ ∑ j : Fin d, ‖x j‖ ^ 2 := Finset.sum_le_sum fun j _ ↦ hterm j
  have hsq1 : ‖hpZMap hd2 x‖ ^ 2 ≤ 1 ^ 2 := by
    have hx1 : ‖x‖ ^ 2 ≤ 1 ^ 2 := by
      rw [one_pow]
      nlinarith [norm_nonneg x]
    exact hz_sq ▸ hsum_le.trans hx1
  exact le_of_sq_le_sq hsq1 zero_le_one

private lemma harmonicPoly_pointwise_grad_le {d : ℕ} (hd2 : 2 ≤ d) (n : ℕ) (hn2 : 2 ≤ n)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) :
    ((n : ℝ) - 1) ^ 2 * ‖_root_.gradient (fun y ↦ (hpZMap hd2 y ^ n).re) x‖ ^ 2 ≤
      (n : ℝ) ^ 2 * ‖_root_.gradient (fun y ↦ (hpZMap hd2 y ^ (n - 1)).re) x‖ ^ 2 := by
  let zMap := hpZMap hd2
  rw [harmonicPoly_grad_norm_sq hd2 n x, harmonicPoly_grad_norm_sq hd2 (n - 1) x]
  have hpow_le : ‖zMap x‖ ^ (2 * (n - 1)) ≤ ‖zMap x‖ ^ (2 * (n - 1 - 1)) := by
    have h1 : 2 * (n - 1) = 2 * (n - 1 - 1) + 2 := by omega
    rw [h1, pow_add]
    exact mul_le_of_le_one_right (pow_nonneg (norm_nonneg _) _)
      (pow_le_one₀ (norm_nonneg _) (harmonicPoly_zMap_norm_le_one hd2 hx))
  have hn1_cast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  calc ((n : ℝ) - 1) ^ 2 * ((n : ℝ) ^ 2 * ‖zMap x‖ ^ (2 * (n - 1)))
      ≤ ((n : ℝ) - 1) ^ 2 * ((n : ℝ) ^ 2 * ‖zMap x‖ ^ (2 * (n - 1 - 1))) := by gcongr
    _ = (n : ℝ) ^ 2 * (((n - 1 : ℕ) : ℝ) ^ 2 * ‖zMap x‖ ^ (2 * (n - 1 - 1))) := by
        rw [hn1_cast]; ring

/-- **Sharpness of zero Dirichlet trace (`2 ≤ d`)**: without `HasZeroDirichletTrace`, the
harmonic polynomial family `u_n(x) = Re((x₀ + i x₁)^n) e₀` on `B₁(0)` has `Δ u_n = 0` and
`‖∇ p_s(u_n)‖² ≥ (n - 1)² ‖∇ u_n‖² > 0`, refuting any bound of the form
`‖stokesPressureGradL u‖² ≤ α * ‖vecRealLaplacianL u‖² + C * ‖sobolevGradL u₁‖²`. -/
theorem not_stokes_pressure_commutator_without_dirichlet_ball {d : ℕ} (hd2 : 2 ≤ d) :
    let Ω : Opens (EuclideanSpace ℝ (Fin d)) := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
    let hLip : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))) :=
      (isBoundedCkHolderDomain_ball hd2 (show 1 ≤ 2 by omega) zero_le_one le_rfl one_pos
        0).isBoundedLipschitzDomain
    ∀ α C : ℝ, ∃ u : SobolevHkVec Ω 2,
      vecRealLaplacianL u = 0 ∧
      0 < ‖sobolevGradL (sobolevHkVecCastLEL (show 1 ≤ 2 by omega) u)‖ ^ 2 ∧
      α * ‖vecRealLaplacianL u‖ ^ 2 +
        C * ‖sobolevGradL (sobolevHkVecCastLEL (show 1 ≤ 2 by omega) u)‖ ^ 2 <
        ‖stokesPressureGradL (Nat.lt_of_lt_of_le Nat.zero_lt_two hd2) hLip u‖ ^ 2 := by
  intro Ω hLip α C
  have hd : 0 < d := Nat.lt_of_lt_of_le Nat.zero_lt_two hd2
  have : NeZero d := ⟨hd.ne'⟩
  let μ := (volume : Measure (EuclideanSpace ℝ (Fin d))).restrict (Ω : Set _)
  let i₀ := hpI0 hd2
  let i₁ := hpI1 hd2
  have hi_ne : i₀ ≠ i₁ := hpI0_ne_hpI1 hd2
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i₀ (1 : ℝ)
  let e₁ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i₁ (1 : ℝ)
  let zMap := hpZMap hd2
  have hz_cd : ContDiff ℝ ∞ zMap := zMap.contDiff
  obtain ⟨m, hm⟩ := exists_nat_gt (max C 0 + 1)
  let n : ℕ := m + 2
  have hn2 : 2 ≤ n := by omega
  have hC_lt : C < ((n : ℝ) - 1) ^ 2 := by
    have hm1 : max C 0 + 1 < m := hm
    have h1 : 1 ≤ (m : ℝ) := by
      have : (0 : ℝ) ≤ max C 0 := le_max_right _ _
      linarith
    have h2 : (m : ℝ) < ((n : ℝ) - 1) ^ 2 := by
      have hn_eq : (n : ℝ) - 1 = (m : ℝ) + 1 := by simp [n]; ring
      rw [hn_eq]
      nlinarith
    exact (lt_of_le_of_lt (le_max_left C 0) (by linarith)).trans h2
  let φ : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun k x ↦ (zMap x ^ k).re
  let ψ : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun k x ↦ (zMap x ^ k).im
  have hφ_cd : ∀ k, ContDiff ℝ ∞ (φ k) := fun k ↦
    Complex.reCLM.contDiff.comp ((contDiff_id.pow k).comp hz_cd)
  obtain ⟨w, hw⟩ := Wkp.exists_value_ae_eq_of_contDiffOn_of_isCompact (mu := volume) (Omega := Ω)
    (p := 2) 2 isOpen_univ ((hφ_cd n).of_le (by simp)).contDiffOn (isCompact_closedBall 0 1)
    Metric.ball_subset_closedBall (subset_univ _)
  let u : SobolevHkVec Ω 2 := WithLp.toLp 2 fun i : Fin d ↦ if i = 0 then w else 0
  have hgrad_φ : ∀ k (x : EuclideanSpace ℝ (Fin d)),
      _root_.gradient (φ k) x =
        ((k : ℝ) * φ (k - 1) x) • e₀ - ((k : ℝ) * ψ (k - 1) x) • e₁ := fun k x ↦
    harmonicPoly_grad hd2 k x
  have hlap_zero : vecRealLaplacianL u = 0 := by
    refine Lp.ext ?_
    filter_upwards [vecRealLaplacianL_single0_ae w (hφ_cd n) hw,
      Lp.coeFn_zero (EuclideanSpace ℝ (Fin d)) 2 μ] with x hx1 hx2
    rw [hx1, harmonicPoly_laplacian_zero hd2 n hn2 x, zero_smul, hx2, Pi.zero_apply]
  have he0_norm : ‖e₀‖ = 1 := by simp [e₀]
  have he01_inner : ⟪e₁, e₀⟫_ℝ = 0 := by
    simp [e₀, e₁, EuclideanSpace.inner_single_left, hi_ne.symm]
  have hu_grad_sq :
      ‖sobolevGradL (sobolevHkVecCastLEL (show 1 ≤ 2 by omega) u)‖ ^ 2 =
        ∫ x in (Ω : Set _), ‖_root_.gradient (φ n) x‖ ^ 2 :=
    norm_gradient_single0_sq_eq w (hφ_cd n) hw
  let div1 : W1p volume Ω 2 := wkpCastLEL (le_refl 1) (sobolevDivHkL (Ω := Ω) 1 u)
  have hdiv_ae : (W1p.value div1 : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[μ]
      fun x ↦ (n : ℝ) * φ (n - 1) x := by
    filter_upwards [div_single0_ae w (hφ_cd n) hw] with x hx
    have he0_eq : EuclideanSpace.single (0 : Fin d) (1 : ℝ) = e₀ := rfl
    rw [hx, he0_eq, hgrad_φ n x, inner_sub_left, inner_smul_left, inner_smul_left,
      real_inner_self_eq_norm_sq, he0_norm, one_pow, mul_one, he01_inner, mul_zero, sub_zero,
      RCLike.conj_to_real]
  let g_div : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ (n : ℝ) * φ (n - 1) x
  have hg_cd : ContDiff ℝ ∞ g_div := contDiff_const.mul (hφ_cd (n - 1))
  have hg_grad : ∀ x : EuclideanSpace ℝ (Fin d),
      _root_.gradient g_div x = (n : ℝ) • _root_.gradient (φ (n - 1)) x := fun x ↦ by
    have h1 : HasFDerivAt g_div ((n : ℝ) • fderiv ℝ (φ (n - 1)) x) x :=
      ((hφ_cd (n - 1)).differentiable (by simp)).differentiableAt.hasFDerivAt.const_mul (n : ℝ)
    have h2 : HasGradientAt g_div ((n : ℝ) • _root_.gradient (φ (n - 1)) x) x := by
      rw [hasGradientAt_iff_hasFDerivAt, map_smul, toDual_gradient]
      exact h1
    exact h2.gradient
  have hgrad_div_ae : (W1p.gradient div1 :
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =ᵐ[μ]
      fun x ↦ (n : ℝ) • _root_.gradient (φ (n - 1)) x := by
    filter_upwards [w1p_gradient_ae_eq_of_contDiff div1 hg_cd hdiv_ae] with x hx
    rw [hx, hg_grad]
  have hsp_eq : stokesPressureGradL hd hLip u = W1p.gradientL (-div1) := by
    refine stokesPressureGradL_eq_of_divGradSubLaplacianL_eq hd hLip u _ ?_
    rw [divGradSubLaplacianL_apply, hlap_zero, zero_sub, map_neg]
  have hsp_norm_sq : ‖stokesPressureGradL hd hLip u‖ ^ 2 =
      ∫ x in (Ω : Set _), (n : ℝ) ^ 2 * ‖_root_.gradient (φ (n - 1)) x‖ ^ 2 := by
    rw [hsp_eq, map_neg, norm_neg, W1p.gradientL_apply, ← Lp.integral_norm_sq_eq_norm_sq]
    refine integral_congr_ae ?_
    filter_upwards [hgrad_div_ae] with x hx
    rw [hx, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hgrad_int_grad : Integrable (fun x ↦ ‖_root_.gradient (φ n) x‖ ^ 2) μ := by
    have hint : Integrable (fun x ↦ ‖W1p.gradient (Wkp.firstOrder 1 w) x‖ ^ 2) μ :=
      (Lp.memLp _).norm.integrable_sq
    refine hint.congr ?_
    filter_upwards [w1p_gradient_single0_ae w (hφ_cd n) hw] with x hx
    rw [hx]
  have hgrad_int_sp : Integrable (fun x ↦ (n : ℝ) ^ 2 * ‖_root_.gradient (φ (n - 1)) x‖ ^ 2) μ := by
    have hint : Integrable (fun x ↦ ‖W1p.gradient div1 x‖ ^ 2) μ := (Lp.memLp _).norm.integrable_sq
    refine hint.congr ?_
    filter_upwards [hgrad_div_ae] with x hx
    rw [hx, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hcomp_ineq : ((n : ℝ) - 1) ^ 2 *
        ‖sobolevGradL (sobolevHkVecCastLEL (show 1 ≤ 2 by omega) u)‖ ^ 2 ≤
      ‖stokesPressureGradL hd hLip u‖ ^ 2 := by
    rw [hu_grad_sq, hsp_norm_sq, ← integral_const_mul]
    refine integral_mono_ae (hgrad_int_grad.const_mul _) hgrad_int_sp ?_
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hxΩ
    exact harmonicPoly_pointwise_grad_le hd2 n hn2 hxΩ
  have hgrad_pos : 0 < ‖sobolevGradL (sobolevHkVecCastLEL (show 1 ≤ 2 by omega) u)‖ ^ 2 := by
    rw [hu_grad_sq]
    exact harmonicPoly_grad_pos hd2 n hn2 hgrad_int_grad
  refine ⟨u, hlap_zero, hgrad_pos, ?_⟩
  rw [hlap_zero, norm_zero, zero_pow two_ne_zero, mul_zero, zero_add]
  exact (mul_lt_mul_of_pos_right hC_lt hgrad_pos).trans_le hcomp_ineq

end BallWitnesses

end TauCeti.PDE
