/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.IsometricEmbedding
public import TauCeti.Geometry.Manifold.Riemannian.Hyperbolic.UpperHalfSpace.Basic
import PaperLib.Geometry.Riemannian.RectGreen
import PaperLib.Geometry.Riemannian.HartmanWintner
import PaperLib.Analysis.Calculus.HadamardInverse
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Function.Jacobian
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic

/-!
# Hilbert's Non-Immersion Theorem for the Hyperbolic Plane

Proves that the complete hyperbolic plane `ℍ²` (modeled as
`TauCeti.UpperHalfSpace (EuclideanSpace ℝ (Fin 1))`) admits no `C²` isometric immersion into `ℝ³`
(`EuclideanSpace ℝ (Fin 3)`), following the modern Hartman–Wintner (1951) `C²` proof of Hilbert's
(1901) and Holmgren's (1902) theorem:

1. Parametrize `ℍ²` globally by `ι (x, t) = (x, e^t)`, giving a `C²` map `F = f ∘ ι : ℝ² → ℝ³`
   with `C¹` orthonormal moving frame `e₁ = e^t F₁`, `e₂ = F₂`, `e₃ = e₁ × e₂`.
2. Apply `rectCirc_inner_fderiv` (the `C¹` Green's identity from `RectGreen.lean`) to the pairs
   `(e₂, e₁)`, `(e₃, e₁)`, `(e₃, e₂)` to obtain the Gauss equation `b² - a c = 1` and the two
   integral Codazzi equations without taking third derivatives of `f`.
3. Extract global continuous asymptotic direction angles `θ₁, θ₂ : ℝ² → ℝ` with angle
   `ω = θ₂ - θ₁ ∈ (0, π)` using `Complex.exists_continuousOn_eqOn_exp_comp` on `ℝ²`.
4. Apply the global Hartman–Wintner theorem (`exists_contDiff_one_potential_and_angle_deriv`) to
   both asymptotic Pfaffian 1-forms to obtain global `C¹` asymptotic coordinates `S = (s₁, s₂)`
   together with angle derivatives along asymptotic curves.
5. Invert `S` globally via the Hadamard diffeomorphism theorem
   (`exists_global_c1_inverse_of_exp_bound`), obtaining a global `C¹` Chebyshev net `Φ = S⁻¹`.
6. Prove Hazzidakis's area bound `∬_{[a,b]×[c,d]} sin(ω ∘ Φ) < 2π` using only 1D FTC and Fubini,
   and derive a contradiction against the unbounded hyperbolic area `∬ e^{-t} dx dt` of `ℍ²`.

## Main results

* `TauCeti.UpperHalfSpace.hilbert_not_exists_isIsometricImmersion_two_euclideanSpace_three`:
  `ℍ²` admits no `C²` isometric immersion into `ℝ³`.
-/

open Bundle Filter Manifold MeasureTheory Metric Set Topology
open PaperLib.Geometry.Riemannian
open scoped ContDiff Manifold RealInnerProductSpace

noncomputable section

namespace TauCeti

/-! ### 1. `ℝ³` cross product, orthonormal expansion, and zero-integral lemma -/

private abbrev R3 := EuclideanSpace ℝ (Fin 3)

private def cross3 (u v : R3) : R3 :=
  WithLp.toLp 2 (crossProduct u.ofLp v.ofLp)

private lemma inner_r3_eq_dotProduct (u v : R3) : inner ℝ u v = dotProduct u.ofLp v.ofLp := by
  simp [PiLp.inner_apply, dotProduct, Fin.sum_univ_three, mul_comm]

private lemma inner_cross3_left (u v : R3) : inner ℝ (cross3 u v) u = 0 := by
  rw [inner_r3_eq_dotProduct]
  simp [cross3, cross_apply, dotProduct, Fin.sum_univ_three]
  ring

private lemma inner_cross3_right (u v : R3) : inner ℝ (cross3 u v) v = 0 := by
  rw [inner_r3_eq_dotProduct]
  simp [cross3, cross_apply, dotProduct, Fin.sum_univ_three]
  ring

private lemma inner_cross3_self (u v : R3) :
    inner ℝ (cross3 u v) (cross3 u v) = inner ℝ u u * inner ℝ v v - (inner ℝ u v) ^ 2 := by
  simp only [inner_r3_eq_dotProduct]
  simp [cross3, cross_apply, dotProduct, Fin.sum_univ_three]
  ring

private lemma orthonormal_expand (e₁ e₂ e₃ w : R3)
    (h11 : inner ℝ e₁ e₁ = 1) (h22 : inner ℝ e₂ e₂ = 1) (h33 : inner ℝ e₃ e₃ = 1)
    (h12 : inner ℝ e₁ e₂ = 0) (h13 : inner ℝ e₁ e₃ = 0) (h23 : inner ℝ e₂ e₃ = 0) :
    w = inner ℝ w e₁ • e₁ + inner ℝ w e₂ • e₂ + inner ℝ w e₃ • e₃ := by
  let E : Fin 3 → R3 := fun i ↦ match i with | 0 => e₁ | 1 => e₂ | 2 => e₃
  let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦ E i j
  have h21 : inner ℝ e₂ e₁ = 0 := by rw [real_inner_comm, h12]
  have h31 : inner ℝ e₃ e₁ = 0 := by rw [real_inner_comm, h13]
  have h32 : inner ℝ e₃ e₂ = 0 := by rw [real_inner_comm, h23]
  have hMMt : M * M.transpose = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, M, Matrix.of_apply, Matrix.one_apply,
      Fin.sum_univ_three]
    have hinner : ∀ a b : R3, a 0 * b 0 + a 1 * b 1 + a 2 * b 2 = inner ℝ a b := fun a b ↦ by
      rw [inner_r3_eq_dotProduct]; simp [dotProduct, Fin.sum_univ_three]
    rw [hinner]
    fin_cases i <;> fin_cases j <;> dsimp only [E] <;>
      simp only [h11, h22, h33, h12, h13, h23, h21, h31, h32] <;>
      split_ifs with h <;> first | rfl | exact absurd h (by decide)
  have hMtM : M.transpose * M = 1 := by rwa [mul_eq_one_comm] at hMMt
  ext i
  have hrow := fun j : Fin 3 ↦ congrFun (congrFun hMtM i) j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, M, Matrix.of_apply, Matrix.one_apply,
    Fin.sum_univ_three, E] at hrow
  have hw_eq : w i =
      (e₁ i * e₁ 0 + e₂ i * e₂ 0 + e₃ i * e₃ 0) * w 0 +
      (e₁ i * e₁ 1 + e₂ i * e₂ 1 + e₃ i * e₃ 1) * w 1 +
      (e₁ i * e₁ 2 + e₂ i * e₂ 2 + e₃ i * e₃ 2) * w 2 := by
    rw [hrow 0, hrow 1, hrow 2]
    fin_cases i <;> simp
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, inner_r3_eq_dotProduct, dotProduct,
    Fin.sum_univ_three]
  linarith [hw_eq]

private lemma contDiff_cross3 {n : ℕ∞ω} {u v : ℝ × ℝ → R3}
    (hu : ContDiff ℝ n u) (hv : ContDiff ℝ n v) :
    ContDiff ℝ n (fun z ↦ cross3 (u z) (v z)) := by
  let eqv := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)
  have hu' : ∀ i : Fin 3, ContDiff ℝ n (fun z ↦ u z i) := fun i ↦
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).comp
      eqv.toContinuousLinearMap).contDiff.comp hu
  have hv' : ∀ i : Fin 3, ContDiff ℝ n (fun z ↦ v z i) := fun i ↦
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).comp
      eqv.toContinuousLinearMap).contDiff.comp hv
  have hcoords : ContDiff ℝ n (fun z ↦ crossProduct (u z).ofLp (v z).ofLp) := by
    rw [contDiff_pi]
    intro i
    fin_cases i
    · change ContDiff ℝ n (fun z ↦ u z 1 * v z 2 - u z 2 * v z 1)
      exact ((hu' 1).mul (hv' 2)).sub ((hu' 2).mul (hv' 1))
    · change ContDiff ℝ n (fun z ↦ u z 2 * v z 0 - u z 0 * v z 2)
      exact ((hu' 2).mul (hv' 0)).sub ((hu' 0).mul (hv' 2))
    · change ContDiff ℝ n (fun z ↦ u z 0 * v z 1 - u z 1 * v z 0)
      exact ((hu' 0).mul (hv' 1)).sub ((hu' 1).mul (hv' 0))
  exact eqv.symm.contDiff.comp hcoords

private lemma continuous_eq_zero_of_rect_integral_zero {f : ℝ × ℝ → ℝ} (hf : Continuous f)
    (h0 : ∀ a b c d : ℝ, ∫ x in a..b, ∫ y in c..d, f (x, y) = 0) (z : ℝ × ℝ) : f z = 0 := by
  by_contra hne
  have hpos_of : ∀ {g : ℝ × ℝ → ℝ}, Continuous g →
      (∀ a b c d, ∫ x in a..b, ∫ y in c..d, g (x, y) = 0) → 0 < g z → False :=
    fun {g} hg hg0 hgz ↦ by
      obtain ⟨δ, hδ, hball⟩ :=
        Metric.continuousAt_iff.mp (hg.continuousAt (x := z)) (g z / 2) (half_pos hgz)
      let η : ℝ := δ / 2
      have hη_eq : η = δ / 2 := rfl
      have hη : 0 < η := half_pos hδ
      have hlower : ∀ x ∈ Icc (z.1 - η) (z.1 + η), ∀ y ∈ Icc (z.2 - η) (z.2 + η),
          g z / 2 ≤ g (x, y) := fun x hx y hy ↦ by
        have hdst : dist (x, y) z < δ := by
          rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
          dsimp only
          exact max_lt
            (abs_lt.mpr ⟨by linarith [hx.1, hη_eq, hδ], by linarith [hx.2, hη_eq, hδ]⟩)
            (abs_lt.mpr ⟨by linarith [hy.1, hη_eq, hδ], by linarith [hy.2, hη_eq, hδ]⟩)
        have h1 := hball hdst
        rw [Real.dist_eq] at h1
        linarith [(abs_lt.mp h1).1]
      have hinner : ∀ x ∈ Icc (z.1 - η) (z.1 + η),
          g z * η ≤ ∫ y in (z.2 - η)..(z.2 + η), g (x, y) := fun x hx ↦ by
        have hle : z.2 - η ≤ z.2 + η := by linarith
        have hc : IntervalIntegrable (fun y ↦ g (x, y)) volume (z.2 - η) (z.2 + η) :=
          (hg.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
        have h1 := intervalIntegral.integral_mono_on hle intervalIntegrable_const hc
          (fun y hy ↦ hlower x hx y hy)
        simp only [intervalIntegral.integral_const, smul_eq_mul] at h1
        linarith
      have houter : g z * η * (2 * η) ≤
          ∫ x in (z.1 - η)..(z.1 + η), ∫ y in (z.2 - η)..(z.2 + η), g (x, y) := by
        have hle : z.1 - η ≤ z.1 + η := by linarith
        have hcont_x : Continuous (fun x ↦ ∫ y in (z.2 - η)..(z.2 + η), g (x, y)) :=
          intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
            (f := fun x y ↦ g (x, y)) hg _ _
        have h1 := intervalIntegral.integral_mono_on hle (intervalIntegrable_const (μ := volume))
          (hcont_x.intervalIntegrable _ _) hinner
        simp only [intervalIntegral.integral_const, smul_eq_mul] at h1
        linarith
      have hzero := hg0 (z.1 - η) (z.1 + η) (z.2 - η) (z.2 + η)
      have hprod_pos : 0 < g z * η * (2 * η) := by positivity
      linarith
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hpos_of hf.neg (fun a b c d ↦ by
      simp only [Pi.neg_apply, intervalIntegral.integral_neg, h0 a b c d, neg_zero])
      (neg_pos.mpr hlt)
  · exact hpos_of hf h0 hgt

/-! ### 2. Moving frame and weak Gauss–Codazzi equations for a `C²` immersion `ℍ² → ℝ³` -/

private lemma rectCirc_exp_neg_zero (a b c d : ℝ) :
    rectCirc (fun p ↦ Real.exp (-p.2)) (fun _ ↦ 0) a b c d =
      ∫ _ in a..b, ∫ y in c..d, Real.exp (-y) := by
  have hy : ∫ y in c..d, Real.exp (-y) = Real.exp (-c) - Real.exp (-d) := by
    have hd : ∀ y ∈ uIcc c d, HasDerivAt (fun t ↦ -Real.exp (-t)) (Real.exp (-y)) y :=
      fun y _ ↦ by
        have h1 := ((Real.hasDerivAt_exp (-y)).comp y (hasDerivAt_neg y)).fun_neg
        simpa [Function.comp_def] using h1
    have hi : IntervalIntegrable (fun y ↦ Real.exp (-y)) volume c d :=
      (Real.continuous_exp.comp continuous_neg).intervalIntegrable c d
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]; ring
  simp only [rectCirc_def, hy, intervalIntegral.integral_const, intervalIntegral.integral_zero,
    smul_eq_mul]
  ring

private lemma rectCirc_zero_const (K a b c d : ℝ) :
    rectCirc (fun _ ↦ (0 : ℝ)) (fun _ ↦ K) a b c d = 0 := by
  simp only [rectCirc_def, intervalIntegral.integral_const, intervalIntegral.integral_zero,
    smul_eq_mul]
  ring

private lemma exists_shape_entries_of_isIsometricImmersion
    {f : UpperHalfSpace (EuclideanSpace ℝ (Fin 1)) → R3}
    (hf : IsIsometricImmersion 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 1) × ℝ)) 𝓘(ℝ, R3) 2 f) :
    ∃ a b c : ℝ × ℝ → ℝ,
      Continuous a ∧ Continuous b ∧ Continuous c ∧
      (∀ z, b z ^ 2 - a z * c z = 1) ∧
      (∀ x₁ x₂ y₁ y₂,
        rectCirc (fun p ↦ Real.exp (-p.2) * a p) b x₁ x₂ y₁ y₂ =
          ∫ x in x₁..x₂, ∫ y in y₁..y₂, Real.exp (-y) * c (x, y)) ∧
      (∀ x₁ x₂ y₁ y₂,
        rectCirc (fun p ↦ Real.exp (-p.2) * b p) c x₁ x₂ y₁ y₂ =
          -∫ x in x₁..x₂, ∫ y in y₁..y₂, Real.exp (-y) * b (x, y)) := by
  let E1 := EuclideanSpace ℝ (Fin 1)
  let P := WithLp 2 (E1 × ℝ)
  let e1L : ℝ →L[ℝ] E1 :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 ↦ ℝ)).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun _ : Fin 1 ↦ ContinuousLinearMap.id ℝ ℝ)
  have he1L_apply : ∀ x : ℝ, e1L x = WithLp.toLp 2 ![x] := fun x ↦ by
    ext i; fin_cases i; rfl
  let toP : (E1 × ℝ) ≃L[ℝ] P := (WithLp.prodContinuousLinearEquiv 2 ℝ E1 ℝ).symm
  let ψ : ℝ × ℝ → P := fun z ↦ toP (e1L z.1, Real.exp z.2)
  have hψ_snd : ∀ z : ℝ × ℝ, (ψ z).snd = Real.exp z.2 := fun _ ↦ rfl
  let ι : ℝ × ℝ → UpperHalfSpace E1 := fun z ↦ UpperHalfSpace.mk (ψ z) (Real.exp_pos z.2)
  have hcoe_ι : (UpperHalfSpace.coe : UpperHalfSpace E1 → P) ∘ ι = ψ :=
    funext fun z ↦ UpperHalfSpace.coe_mk (ψ z) (Real.exp_pos z.2)
  have hψ_c2 : ContDiff ℝ 2 ψ :=
    toP.contDiff.comp
      ((e1L.contDiff.comp contDiff_fst).prodMk (Real.contDiff_exp.comp contDiff_snd))
  have hψ_fd : ∀ z : ℝ × ℝ, HasFDerivAt ψ
      (toP.toContinuousLinearMap.comp
        ((e1L.comp (ContinuousLinearMap.fst ℝ ℝ ℝ)).prod
          (Real.exp z.2 • ContinuousLinearMap.snd ℝ ℝ ℝ))) z := fun z ↦ by
    have h1 : HasFDerivAt (fun w : ℝ × ℝ ↦ e1L w.1)
        (e1L.comp (ContinuousLinearMap.fst ℝ ℝ ℝ)) z :=
      e1L.hasFDerivAt.comp z (hasFDerivAt_fst (𝕜 := ℝ) (p := z))
    have h2 : HasFDerivAt (fun w : ℝ × ℝ ↦ Real.exp w.2)
        (Real.exp z.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) z := by
      have h := (Real.hasDerivAt_exp z.2).comp_hasFDerivAt z (hasFDerivAt_snd (𝕜 := ℝ) (p := z))
      simpa [Function.comp_def] using h
    exact toP.hasFDerivAt.comp z (h1.prodMk h2)
  have hι_c2 : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, P) 2 ι := by
    rw [← UpperHalfSpace.contMDiff_coe_comp_iff, hcoe_ι]
    exact contMDiff_iff_contDiff.mpr hψ_c2
  have hι_mdiff : MDifferentiable 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, P) ι :=
    hι_c2.mdifferentiable two_ne_zero
  let F : ℝ × ℝ → R3 := f ∘ ι
  have hF_c2 : ContDiff ℝ 2 F :=
    contMDiff_iff_contDiff.mp (hf.contMDiff.comp hι_c2)
  -- Pullback metric on ℝ × ℝ: ⟪dF(z) v, dF(z) w⟫ = ⟪dψ(z) v, dψ(z) w⟫ / e^{2 z.2}.
  have hmetric : ∀ z v w : ℝ × ℝ,
      inner ℝ (fderiv ℝ F z v) (fderiv ℝ F z w) =
        inner ℝ (fderiv ℝ ψ z v) (fderiv ℝ ψ z w) / (Real.exp z.2) ^ 2 := fun z v w ↦ by
    let uT : ℝ × ℝ → TangentSpace 𝓘(ℝ, ℝ × ℝ) z :=
      fun u ↦ (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm u
    have hF_fd : ∀ u : ℝ × ℝ,
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) (F z)).symm (fderiv ℝ F z u) =
          mfderiv 𝓘(ℝ, P) 𝓘(ℝ, R3) f (ι z) (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, P) ι z (uT u)) := fun u ↦ by
      have hcomp := mfderiv_comp_apply z (hf.mdifferentiableAt two_ne_zero (ι z))
        (hι_mdiff z) (v := uT u)
      change mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, R3) F z (uT u) = _ at hcomp
      rw [mfderiv_eq_fderiv] at hcomp
      simpa [uT] using hcomp
    have hcoe_fd : ∀ u : ℝ × ℝ,
        fderiv ℝ ψ z u =
          tangentSpaceCastModel 𝓘(ℝ, P) (ι z) (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, P) ι z (uT u)) :=
      fun u ↦ by
        rw [(hι_mdiff z).tangentSpaceCastModel_mfderiv_apply (uT u)]
        have hwr : writtenInExtChartAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, P) z ι = ψ := funext fun y ↦ by
          dsimp only [writtenInExtChartAt, Function.comp_apply]
          rw [extChartAt_model_space_eq_id, PartialEquiv.refl_symm, PartialEquiv.refl_coe, id_eq]
          change (chartAt P (ι z)).extend 𝓘(ℝ, P) (ι y) = ψ y
          rw [OpenPartialHomeomorph.extend_coe, modelWithCornersSelf_coe, Function.id_comp,
            UpperHalfSpace.chartAt_apply]
          exact congrFun hcoe_ι y
        rw [hwr, extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_eq]
        simp only [uT, NormedSpace.fromTangentSpace, ContinuousLinearEquiv.apply_symm_apply]
    have hinner_eq : inner ℝ (fderiv ℝ F z v) (fderiv ℝ F z w) =
        inner ℝ (mfderiv 𝓘(ℝ, P) 𝓘(ℝ, R3) f (ι z) (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, P) ι z (uT v)))
          (mfderiv 𝓘(ℝ, P) 𝓘(ℝ, R3) f (ι z) (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, P) ι z (uT w))) := by
      rw [← hF_fd v, ← hF_fd w]; rfl
    have hheight : (ι z).height = Real.exp z.2 := by
      have hcoe_z : (ι z : P) = ψ z := congrFun hcoe_ι z
      rw [← UpperHalfSpace.snd_coe, hcoe_z, hψ_snd]
    rw [hinner_eq, hf.inner_mfderiv, UpperHalfSpace.inner_def, ← hcoe_fd v, ← hcoe_fd w, hheight]
  let F₁ : ℝ × ℝ → R3 := fun z ↦ fderiv ℝ F z (1, 0)
  let F₂ : ℝ × ℝ → R3 := fun z ↦ fderiv ℝ F z (0, 1)
  have hF₁_c1 : ContDiff ℝ 1 F₁ :=
    (hF_c2.fderiv_right (by norm_num)).clm_apply contDiff_const
  have hF₂_c1 : ContDiff ℝ 1 F₂ :=
    (hF_c2.fderiv_right (by norm_num)).clm_apply contDiff_const
  have htoP_inner : ∀ (a b : E1) (s t : ℝ),
      inner ℝ (toP (a, s)) (toP (b, t)) = inner ℝ a b + s * t := fun a b s t ↦ by
    change inner ℝ (WithLp.toLp 2 (a, s)) (WithLp.toLp 2 (b, t)) = _
    rw [WithLp.prod_inner_apply]; simp [mul_comm]
  have he1L_inner : ∀ x y : ℝ, inner ℝ (e1L x) (e1L y) = x * y := fun x y ↦ by
    rw [he1L_apply, he1L_apply, PiLp.inner_apply]; simp [mul_comm]
  have hF₁₁ : ∀ z, inner ℝ (F₁ z) (F₁ z) = (Real.exp z.2 ^ 2)⁻¹ := fun z ↦ by
    dsimp only [F₁]
    rw [hmetric z (1, 0) (1, 0), (hψ_fd z).fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_apply,
      smul_eq_mul, mul_zero, ContinuousLinearEquiv.coe_coe, htoP_inner, he1L_inner, mul_one,
      add_zero, one_div]
  have hF₁₂ : ∀ z, inner ℝ (F₁ z) (F₂ z) = 0 := fun z ↦ by
    dsimp only [F₁, F₂]
    rw [hmetric z (1, 0) (0, 1), (hψ_fd z).fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_apply,
      smul_eq_mul, mul_zero, mul_one, ContinuousLinearEquiv.coe_coe, htoP_inner, he1L_inner,
      zero_mul, add_zero, zero_div]
  have hF₂₂ : ∀ z, inner ℝ (F₂ z) (F₂ z) = 1 := fun z ↦ by
    dsimp only [F₂]
    rw [hmetric z (0, 1) (0, 1), (hψ_fd z).fderiv]
    have hexp : Real.exp z.2 ≠ 0 := (Real.exp_pos z.2).ne'
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_apply,
      smul_eq_mul, mul_one, ContinuousLinearEquiv.coe_coe, htoP_inner, he1L_inner, zero_mul,
      zero_add]
    rw [← sq, div_self (pow_ne_zero 2 hexp)]
  -- Symmetry of mixed second derivatives: ∂₂ F₁ = ∂₁ F₂.
  have hsymm : ∀ z, fderiv ℝ F₁ z (0, 1) = fderiv ℝ F₂ z (1, 0) := fun z ↦ by
    have hs : fderiv ℝ (fderiv ℝ F) z (0, 1) (1, 0) = fderiv ℝ (fderiv ℝ F) z (1, 0) (0, 1) :=
      ((hF_c2.contDiffAt (x := z)).isSymmSndFDerivAt (by simp)).eq (0, 1) (1, 0)
    have h1 : fderiv ℝ F₁ z (0, 1) = fderiv ℝ (fderiv ℝ F) z (0, 1) (1, 0) := by
      have hd := (ContinuousLinearMap.apply ℝ R3 (1, 0)).hasFDerivAt.comp z
        (((hF_c2.fderiv_right (by norm_num)).differentiable one_ne_zero z).hasFDerivAt)
      exact congrArg (fun L : (ℝ × ℝ) →L[ℝ] R3 ↦ L (0, 1)) hd.fderiv
    have h2 : fderiv ℝ F₂ z (1, 0) = fderiv ℝ (fderiv ℝ F) z (1, 0) (0, 1) := by
      have hd := (ContinuousLinearMap.apply ℝ R3 (0, 1)).hasFDerivAt.comp z
        (((hF_c2.fderiv_right (by norm_num)).differentiable one_ne_zero z).hasFDerivAt)
      exact congrArg (fun L : (ℝ × ℝ) →L[ℝ] R3 ↦ L (1, 0)) hd.fderiv
    rw [h1, h2, hs]
  -- Orthonormal C¹ moving frame e₁, e₂, e₃.
  let e₁ : ℝ × ℝ → R3 := fun z ↦ Real.exp z.2 • F₁ z
  let e₂ : ℝ × ℝ → R3 := F₂
  let e₃ : ℝ × ℝ → R3 := fun z ↦ cross3 (e₁ z) (e₂ z)
  have he₁_c1 : ContDiff ℝ 1 e₁ :=
    ((Real.contDiff_exp.of_le le_top).comp contDiff_snd).smul hF₁_c1
  have he₂_c1 : ContDiff ℝ 1 e₂ := hF₂_c1
  have he₃_c1 : ContDiff ℝ 1 e₃ := contDiff_cross3 he₁_c1 he₂_c1
  have he11 : ∀ z, inner ℝ (e₁ z) (e₁ z) = 1 := fun z ↦ by
    dsimp only [e₁]
    rw [real_inner_smul_left, real_inner_smul_right, hF₁₁ z]
    have hne := (Real.exp_pos z.2).ne'
    field_simp [hne]
  have he12 : ∀ z, inner ℝ (e₁ z) (e₂ z) = 0 := fun z ↦ by
    dsimp only [e₁, e₂]; rw [real_inner_smul_left, hF₁₂ z, mul_zero]
  have he22 : ∀ z, inner ℝ (e₂ z) (e₂ z) = 1 := hF₂₂
  have he31 : ∀ z, inner ℝ (e₃ z) (e₁ z) = 0 := fun z ↦ inner_cross3_left _ _
  have he32 : ∀ z, inner ℝ (e₃ z) (e₂ z) = 0 := fun z ↦ inner_cross3_right _ _
  have he13 : ∀ z, inner ℝ (e₁ z) (e₃ z) = 0 := fun z ↦ by rw [real_inner_comm, he31]
  have he23 : ∀ z, inner ℝ (e₂ z) (e₃ z) = 0 := fun z ↦ by rw [real_inner_comm, he32]
  have he33 : ∀ z, inner ℝ (e₃ z) (e₃ z) = 1 := fun z ↦ by
    dsimp only [e₃]; rw [inner_cross3_self, he11 z, he22 z, he12 z]; ring
  -- Skew-symmetry from differentiating constant inner products.
  have hskew : ∀ {u v : ℝ × ℝ → R3}, ContDiff ℝ 1 u → ContDiff ℝ 1 v →
      (∀ z, inner ℝ (u z) (v z) = inner ℝ (u 0) (v 0)) →
      ∀ z d, inner ℝ (fderiv ℝ u z d) (v z) + inner ℝ (u z) (fderiv ℝ v z d) = 0 :=
    fun {u v} hu hv hc z d ↦ by
      have hd1 := ((isBoundedBilinearMap_inner (𝕜 := ℝ) (E := R3)).hasFDerivAt
        (u z, v z)).comp z
        (((hu.differentiable one_ne_zero z).hasFDerivAt).prodMk
          ((hv.differentiable one_ne_zero z).hasFDerivAt))
      have hfun : ((fun p : R3 × R3 ↦ inner ℝ p.1 p.2) ∘ fun w ↦ (u w, v w)) =
          fun _ ↦ inner ℝ (u 0) (v 0) := funext hc
      rw [hfun] at hd1
      have h0 := hd1.unique (hasFDerivAt_const _ z)
      have hval := congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ ↦ L d) h0
      simpa [add_comm] using hval
  -- Key structure relation: ∂₂ e₁ = e₁ + e^t • ∂₁ e₂.
  have hd2_e1 : ∀ z, fderiv ℝ e₁ z (0, 1) = e₁ z + Real.exp z.2 • fderiv ℝ e₂ z (1, 0) := fun z ↦ by
    have h1 : HasFDerivAt (fun w : ℝ × ℝ ↦ Real.exp w.2)
        (Real.exp z.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) z := by
      have h := (Real.hasDerivAt_exp z.2).comp_hasFDerivAt z (hasFDerivAt_snd (𝕜 := ℝ) (p := z))
      simpa [Function.comp_def] using h
    have h2 : HasFDerivAt F₁ (fderiv ℝ F₁ z) z :=
      (hF₁_c1.differentiable one_ne_zero z).hasFDerivAt
    have hprod := h1.fun_smul h2
    have hval := congrArg (fun L : (ℝ × ℝ) →L[ℝ] R3 ↦ L (0, 1)) hprod.fderiv
    simpa [e₁, e₂, hsymm z, add_comm] using hval
  -- Shape entries a, b, c.
  let a : ℝ × ℝ → ℝ := fun z ↦ Real.exp z.2 * inner ℝ (fderiv ℝ e₁ z (1, 0)) (e₃ z)
  let b : ℝ × ℝ → ℝ := fun z ↦ Real.exp z.2 * inner ℝ (fderiv ℝ e₂ z (1, 0)) (e₃ z)
  let c : ℝ × ℝ → ℝ := fun z ↦ inner ℝ (fderiv ℝ e₂ z (0, 1)) (e₃ z)
  have ha_cont : Continuous a :=
    (Real.continuous_exp.comp continuous_snd).mul
      (((he₁_c1.continuous_fderiv one_ne_zero).clm_apply continuous_const).inner he₃_c1.continuous)
  have hb_cont : Continuous b :=
    (Real.continuous_exp.comp continuous_snd).mul
      (((he₂_c1.continuous_fderiv one_ne_zero).clm_apply continuous_const).inner he₃_c1.continuous)
  have hc_cont : Continuous c :=
    ((he₂_c1.continuous_fderiv one_ne_zero).clm_apply continuous_const).inner he₃_c1.continuous
  -- Compute all frame inner products.
  have h11_d : ∀ z d, inner ℝ (fderiv ℝ e₁ z d) (e₁ z) = 0 := fun z d ↦ by
    have h := hskew he₁_c1 he₁_c1 (fun w ↦ by rw [he11 w, he11 0]) z d
    rw [real_inner_comm _ (e₁ z)] at h; linarith
  have h22_d : ∀ z d, inner ℝ (fderiv ℝ e₂ z d) (e₂ z) = 0 := fun z d ↦ by
    have h := hskew he₂_c1 he₂_c1 (fun w ↦ by rw [he22 w, he22 0]) z d
    rw [real_inner_comm _ (e₂ z)] at h; linarith
  have h33_d : ∀ z d, inner ℝ (fderiv ℝ e₃ z d) (e₃ z) = 0 := fun z d ↦ by
    have h := hskew he₃_c1 he₃_c1 (fun w ↦ by rw [he33 w, he33 0]) z d
    rw [real_inner_comm _ (e₃ z)] at h; linarith
  have h12_d : ∀ z d, inner ℝ (fderiv ℝ e₁ z d) (e₂ z) = -inner ℝ (fderiv ℝ e₂ z d) (e₁ z) :=
    fun z d ↦ by
      have h := hskew he₁_c1 he₂_c1 (fun w ↦ by rw [he12 w, he12 0]) z d
      rw [real_inner_comm _ (e₁ z)] at h; linarith
  have h13_d : ∀ z d, inner ℝ (fderiv ℝ e₃ z d) (e₁ z) = -inner ℝ (fderiv ℝ e₁ z d) (e₃ z) :=
    fun z d ↦ by
      have h := hskew he₃_c1 he₁_c1 (fun w ↦ by rw [he31 w, he31 0]) z d
      rw [real_inner_comm _ (e₃ z)] at h; linarith
  have h23_d : ∀ z d, inner ℝ (fderiv ℝ e₃ z d) (e₂ z) = -inner ℝ (fderiv ℝ e₂ z d) (e₃ z) :=
    fun z d ↦ by
      have h := hskew he₃_c1 he₂_c1 (fun w ↦ by rw [he32 w, he32 0]) z d
      rw [real_inner_comm _ (e₃ z)] at h; linarith
  have hd1e2_e1 : ∀ z, inner ℝ (fderiv ℝ e₂ z (1, 0)) (e₁ z) = -Real.exp (-z.2) := fun z ↦ by
    have h := h11_d z (0, 1)
    rw [hd2_e1 z, inner_add_left, he11 z, real_inner_smul_left] at h
    have hexp : Real.exp z.2 ≠ 0 := (Real.exp_pos z.2).ne'
    rw [Real.exp_neg]; field_simp [hexp]; linarith
  have hd1e1_e2 : ∀ z, inner ℝ (fderiv ℝ e₁ z (1, 0)) (e₂ z) = Real.exp (-z.2) := fun z ↦ by
    rw [h12_d, hd1e2_e1, neg_neg]
  have hd2e1_e2 : ∀ z, inner ℝ (fderiv ℝ e₁ z (0, 1)) (e₂ z) = 0 := fun z ↦ by
    rw [hd2_e1 z, inner_add_left, he12 z, real_inner_smul_left, h22_d z (1, 0)]; ring
  have hd2e2_e1 : ∀ z, inner ℝ (fderiv ℝ e₂ z (0, 1)) (e₁ z) = 0 := fun z ↦ by
    have h := h12_d z (0, 1); rw [hd2e1_e2 z] at h; linarith
  have hd1e1_e3 : ∀ z, inner ℝ (fderiv ℝ e₁ z (1, 0)) (e₃ z) = Real.exp (-z.2) * a z := fun z ↦ by
    dsimp only [a]; rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  have hd1e2_e3 : ∀ z, inner ℝ (fderiv ℝ e₂ z (1, 0)) (e₃ z) = Real.exp (-z.2) * b z := fun z ↦ by
    dsimp only [b]; rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  have hd2e1_e3 : ∀ z, inner ℝ (fderiv ℝ e₁ z (0, 1)) (e₃ z) = b z := fun z ↦ by
    rw [hd2_e1 z, inner_add_left, he13 z, real_inner_smul_left]; dsimp only [b]; ring
  -- Expand all 6 frame derivatives in the orthonormal basis (e₁, e₂, e₃).
  have hde1_1 : ∀ z, fderiv ℝ e₁ z (1, 0) =
      Real.exp (-z.2) • e₂ z + (Real.exp (-z.2) * a z) • e₃ z := fun z ↦ by
    have h := orthonormal_expand (e₁ z) (e₂ z) (e₃ z) (fderiv ℝ e₁ z (1, 0))
      (he11 z) (he22 z) (he33 z) (he12 z) (he13 z) (he23 z)
    rw [h11_d, hd1e1_e2, hd1e1_e3, zero_smul, zero_add] at h; exact h
  have hde1_2 : ∀ z, fderiv ℝ e₁ z (0, 1) = b z • e₃ z := fun z ↦ by
    have h := orthonormal_expand (e₁ z) (e₂ z) (e₃ z) (fderiv ℝ e₁ z (0, 1))
      (he11 z) (he22 z) (he33 z) (he12 z) (he13 z) (he23 z)
    rw [h11_d, hd2e1_e2, hd2e1_e3, zero_smul, zero_smul, add_zero, zero_add] at h; exact h
  have hde2_1 : ∀ z, fderiv ℝ e₂ z (1, 0) =
      (-Real.exp (-z.2)) • e₁ z + (Real.exp (-z.2) * b z) • e₃ z := fun z ↦ by
    have h := orthonormal_expand (e₁ z) (e₂ z) (e₃ z) (fderiv ℝ e₂ z (1, 0))
      (he11 z) (he22 z) (he33 z) (he12 z) (he13 z) (he23 z)
    rw [hd1e2_e1, h22_d, hd1e2_e3, zero_smul, add_zero] at h; exact h
  have hde2_2 : ∀ z, fderiv ℝ e₂ z (0, 1) = c z • e₃ z := fun z ↦ by
    have h := orthonormal_expand (e₁ z) (e₂ z) (e₃ z) (fderiv ℝ e₂ z (0, 1))
      (he11 z) (he22 z) (he33 z) (he12 z) (he13 z) (he23 z)
    rw [hd2e2_e1, h22_d, zero_smul, zero_smul, add_zero, zero_add] at h; exact h
  have hde3_1 : ∀ z, fderiv ℝ e₃ z (1, 0) =
      (-(Real.exp (-z.2) * a z)) • e₁ z + (-(Real.exp (-z.2) * b z)) • e₂ z := fun z ↦ by
    have h := orthonormal_expand (e₁ z) (e₂ z) (e₃ z) (fderiv ℝ e₃ z (1, 0))
      (he11 z) (he22 z) (he33 z) (he12 z) (he13 z) (he23 z)
    rw [h13_d, hd1e1_e3, h23_d, hd1e2_e3, h33_d, zero_smul, add_zero] at h; exact h
  have hde3_2 : ∀ z, fderiv ℝ e₃ z (0, 1) = (-b z) • e₁ z + (-c z) • e₂ z := fun z ↦ by
    have h := orthonormal_expand (e₁ z) (e₂ z) (e₃ z) (fderiv ℝ e₃ z (0, 1))
      (he11 z) (he22 z) (he33 z) (he12 z) (he13 z) (he23 z)
    rw [h13_d, hd2e1_e3, h23_d, h33_d, zero_smul, add_zero] at h; exact h
  -- Gauss equation via rectCirc_inner_fderiv on (e₂, e₁).
  have hgauss : ∀ z, b z ^ 2 - a z * c z = 1 := by
    have hint0 : ∀ x₁ x₂ y₁ y₂,
        ∫ x in x₁..x₂, ∫ y in y₁..y₂, Real.exp (-y) * (b (x, y) ^ 2 - a (x, y) * c (x, y) - 1) =
          0 := fun x₁ x₂ y₁ y₂ ↦ by
      have hg := rectCirc_inner_fderiv he₂_c1 he₁_c1 x₁ x₂ y₁ y₂
      have hp_eq : (fun p ↦ inner ℝ (e₂ p) (fderiv ℝ e₁ p (1, 0))) = fun p ↦ Real.exp (-p.2) :=
        funext fun p ↦ by rw [real_inner_comm, hd1e1_e2]
      have hq_eq : (fun p ↦ inner ℝ (e₂ p) (fderiv ℝ e₁ p (0, 1))) = fun _ ↦ 0 :=
        funext fun p ↦ by rw [real_inner_comm, hd2e1_e2]
      have hrhs_eq : ∀ p, inner ℝ (fderiv ℝ e₂ p (1, 0)) (fderiv ℝ e₁ p (0, 1)) -
          inner ℝ (fderiv ℝ e₂ p (0, 1)) (fderiv ℝ e₁ p (1, 0)) =
            Real.exp (-p.2) * (b p ^ 2 - a p * c p) := fun p ↦ by
        rw [hde2_1 p, hde1_2 p, hde2_2 p, hde1_1 p]
        simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
          he13 p, he32 p, he33 p]
        ring
      rw [hp_eq, hq_eq, rectCirc_exp_neg_zero] at hg
      simp only [hrhs_eq] at hg
      have hsub : ∀ x,
          (∫ y in y₁..y₂, Real.exp (-y) * (b (x, y) ^ 2 - a (x, y) * c (x, y) - 1)) =
            (∫ y in y₁..y₂, Real.exp (-y) * (b (x, y) ^ 2 - a (x, y) * c (x, y))) -
              (∫ y in y₁..y₂, Real.exp (-y)) := fun x ↦ by
        have h1 : IntervalIntegrable
            (fun y ↦ Real.exp (-y) * (b (x, y) ^ 2 - a (x, y) * c (x, y))) volume y₁ y₂ :=
          (((Real.continuous_exp.comp continuous_snd.neg).mul
            ((hb_cont.pow 2).sub (ha_cont.mul hc_cont))).comp
            (continuous_const.prodMk continuous_id)).intervalIntegrable y₁ y₂
        have h2 : IntervalIntegrable (fun y ↦ Real.exp (-y)) volume y₁ y₂ :=
          (Real.continuous_exp.comp continuous_neg).intervalIntegrable y₁ y₂
        rw [← intervalIntegral.integral_sub h1 h2]
        congr 1; ext y; ring
      simp only [hsub]
      have hi1 : IntervalIntegrable
          (fun x ↦ ∫ y in y₁..y₂, Real.exp (-y) * (b (x, y) ^ 2 - a (x, y) * c (x, y)))
          volume x₁ x₂ :=
        (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          ((Real.continuous_exp.comp continuous_snd.neg).mul
            ((hb_cont.pow 2).sub (ha_cont.mul hc_cont))) y₁ y₂).intervalIntegrable x₁ x₂
      have hi2 : IntervalIntegrable (fun _ : ℝ ↦ ∫ y in y₁..y₂, Real.exp (-y)) volume x₁ x₂ :=
        intervalIntegrable_const
      rw [intervalIntegral.integral_sub hi1 hi2, ← hg, sub_self]
    intro z
    have hfz := continuous_eq_zero_of_rect_integral_zero
      ((Real.continuous_exp.comp continuous_snd.neg).mul
        (((hb_cont.pow 2).sub (ha_cont.mul hc_cont)).sub continuous_const)) hint0 z
    have h0 := (mul_eq_zero.mp hfz).resolve_left (Real.exp_pos (-z.2)).ne'
    dsimp only [Pi.sub_apply, Pi.pow_apply, Pi.mul_apply] at h0
    linarith
  -- Codazzi 1 via rectCirc_inner_fderiv on (e₃, e₁).
  have hcod1 : ∀ x₁ x₂ y₁ y₂,
      rectCirc (fun p ↦ Real.exp (-p.2) * a p) b x₁ x₂ y₁ y₂ =
        ∫ x in x₁..x₂, ∫ y in y₁..y₂, Real.exp (-y) * c (x, y) := fun x₁ x₂ y₁ y₂ ↦ by
    have h := rectCirc_inner_fderiv he₃_c1 he₁_c1 x₁ x₂ y₁ y₂
    have hp_eq : (fun p ↦ inner ℝ (e₃ p) (fderiv ℝ e₁ p (1, 0))) =
        fun p ↦ Real.exp (-p.2) * a p := funext fun p ↦ by rw [real_inner_comm, hd1e1_e3]
    have hq_eq : (fun p ↦ inner ℝ (e₃ p) (fderiv ℝ e₁ p (0, 1))) = b :=
      funext fun p ↦ by rw [real_inner_comm, hd2e1_e3]
    have hrhs_eq : ∀ p, inner ℝ (fderiv ℝ e₃ p (1, 0)) (fderiv ℝ e₁ p (0, 1)) -
        inner ℝ (fderiv ℝ e₃ p (0, 1)) (fderiv ℝ e₁ p (1, 0)) = Real.exp (-p.2) * c p := fun p ↦ by
      rw [hde3_1 p, hde1_2 p, hde3_2 p, hde1_1 p]
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        he12 p, he13 p, he22 p, he23 p]
      ring
    rw [hp_eq, hq_eq] at h
    simpa only [hrhs_eq] using h
  -- Codazzi 2 via rectCirc_inner_fderiv on (e₃, e₂).
  have hcod2 : ∀ x₁ x₂ y₁ y₂,
      rectCirc (fun p ↦ Real.exp (-p.2) * b p) c x₁ x₂ y₁ y₂ =
        -∫ x in x₁..x₂, ∫ y in y₁..y₂, Real.exp (-y) * b (x, y) := fun x₁ x₂ y₁ y₂ ↦ by
    have h := rectCirc_inner_fderiv he₃_c1 he₂_c1 x₁ x₂ y₁ y₂
    have hp_eq : (fun p ↦ inner ℝ (e₃ p) (fderiv ℝ e₂ p (1, 0))) =
        fun p ↦ Real.exp (-p.2) * b p := funext fun p ↦ by rw [real_inner_comm, hd1e2_e3]
    have hq_eq : (fun p ↦ inner ℝ (e₃ p) (fderiv ℝ e₂ p (0, 1))) = c :=
      funext fun p ↦ by rw [real_inner_comm]
    have hrhs_eq : ∀ p, inner ℝ (fderiv ℝ e₃ p (1, 0)) (fderiv ℝ e₂ p (0, 1)) -
        inner ℝ (fderiv ℝ e₃ p (0, 1)) (fderiv ℝ e₂ p (1, 0)) = -(Real.exp (-p.2) * b p) :=
      fun p ↦ by
        rw [hde3_1 p, hde2_2 p, hde3_2 p, hde2_1 p]
        simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
          he11 p, he13 p, he23 p, real_inner_comm (e₁ p) (e₂ p), he12 p]
        ring
    rw [hp_eq, hq_eq] at h
    simpa only [hrhs_eq, intervalIntegral.integral_neg] using h
  exact ⟨a, b, c, ha_cont, hb_cont, hc_cont, hgauss, hcod1, hcod2⟩

/-! ### 3. Global continuous asymptotic direction angles -/

private lemma isSimplyConnected_univ_prod : IsSimplyConnected (Set.univ : Set (ℝ × ℝ)) :=
  @SimplyConnectedSpace.ofContractible _ _ (convex_univ.contractibleSpace ⟨0, trivial⟩)

private lemma exists_asymptotic_angles {a b c : ℝ × ℝ → ℝ}
    (ha : Continuous a) (hb : Continuous b) (hc : Continuous c)
    (hdet : ∀ z, b z ^ 2 - a z * c z = 1) :
    ∃ θ₁ θ₂ Ω : ℝ × ℝ → ℝ,
      Continuous θ₁ ∧ Continuous θ₂ ∧ Continuous Ω ∧
      (∀ z, Ω z ∈ Ioo 0 Real.pi) ∧
      (∀ z, θ₂ z - θ₁ z = Ω z) ∧
      (∀ z, a z = 2 * Real.sin (θ₁ z) * Real.sin (θ₂ z) / Real.sin (Ω z)) ∧
      (∀ z, b z = -Real.sin (θ₁ z + θ₂ z) / Real.sin (Ω z)) ∧
      (∀ z, c z = 2 * Real.cos (θ₁ z) * Real.cos (θ₂ z) / Real.sin (Ω z)) := by
  let H : ℝ × ℝ → ℝ := fun z ↦ (a z + c z) / 2
  let R : ℝ × ℝ → ℝ := fun z ↦ Real.sqrt (H z ^ 2 + 1)
  have hH_cont : Continuous H := (ha.add hc).div_const 2
  have hR_cont : Continuous R := ((hH_cont.pow 2).add continuous_const).sqrt
  have hR_sq : ∀ z, R z ^ 2 = H z ^ 2 + 1 := fun z ↦ Real.sq_sqrt (by positivity)
  have hR_pos : ∀ z, 0 < R z := fun z ↦ Real.sqrt_pos.mpr (by positivity)
  have hZ_norm_sq : ∀ z, ((a z - c z) / 2) ^ 2 + b z ^ 2 = R z ^ 2 := fun z ↦ by
    rw [hR_sq z]; dsimp only [H]; nlinarith [hdet z]
  let Z : ℝ × ℝ → ℂ := fun z ↦ Complex.equivRealProdCLM.symm ((a z - c z) / 2, b z)
  have hZ_cont : Continuous Z :=
    Complex.equivRealProdCLM.symm.continuous.comp (((ha.sub hc).div_const 2).prodMk hb)
  have hZ_re : ∀ z, (Z z).re = (a z - c z) / 2 := fun _ ↦ rfl
  have hZ_im : ∀ z, (Z z).im = b z := fun _ ↦ rfl
  have hZ_ne : ∀ z, Z z ≠ 0 := fun z h0 ↦ by
    have hre : (a z - c z) / 2 = 0 := by rw [← hZ_re z, h0]; rfl
    have him : b z = 0 := by rw [← hZ_im z, h0]; rfl
    have h1 := hZ_norm_sq z
    rw [hre, him, hR_sq z] at h1
    nlinarith [sq_nonneg (H z)]
  obtain ⟨logZ, hlogZ_cont, hlogZ_exp⟩ :=
    Complex.exists_continuousOn_eqOn_exp_comp isSimplyConnected_univ_prod isOpen_univ
      hZ_cont.continuousOn (by rintro ⟨z, -, hz⟩; exact hZ_ne z hz)
  let φ : ℝ × ℝ → ℝ := fun z ↦ (logZ z).im
  have hφ_cont : Continuous φ :=
    Complex.continuous_im.comp (continuousOn_univ.mp hlogZ_cont)
  have hR_exp : ∀ z, Real.exp (logZ z).re = R z := fun z ↦ by
    have hexp := hlogZ_exp (mem_univ z)
    have hre := congrArg Complex.re hexp
    have him := congrArg Complex.im hexp
    simp only [Function.comp_apply, Complex.exp_re, Complex.exp_im, hZ_re, hZ_im] at hre him
    have hsq : Real.exp (logZ z).re ^ 2 = R z ^ 2 := by
      rw [← hZ_norm_sq z, ← hre, ← him]
      have hsc := Real.sin_sq_add_cos_sq (logZ z).im
      nlinarith
    exact (sq_eq_sq₀ (Real.exp_pos _).le (hR_pos z).le).mp hsq
  have hRcos : ∀ z, R z * Real.cos (φ z) = (a z - c z) / 2 := fun z ↦ by
    have hre := congrArg Complex.re (hlogZ_exp (mem_univ z))
    simp only [Function.comp_apply, Complex.exp_re, hZ_re, hR_exp z] at hre
    exact hre
  have hRsin : ∀ z, R z * Real.sin (φ z) = b z := fun z ↦ by
    have him := congrArg Complex.im (hlogZ_exp (mem_univ z))
    simp only [Function.comp_apply, Complex.exp_im, hZ_im, hR_exp z] at him
    exact him
  let Ω : ℝ × ℝ → ℝ := fun z ↦ Real.arccos (H z / R z)
  have hΩ_cont : Continuous Ω :=
    Real.continuous_arccos.comp (hH_cont.div hR_cont fun z ↦ (hR_pos z).ne')
  have hHR_lt : ∀ z, |H z / R z| < 1 := fun z ↦ by
    rw [abs_div, abs_of_pos (hR_pos z), div_lt_one (hR_pos z)]
    have h1 : |H z| ^ 2 < R z ^ 2 := by rw [sq_abs, hR_sq z]; linarith
    nlinarith [abs_nonneg (H z), hR_pos z]
  have hΩ_mem : ∀ z, Ω z ∈ Ioo 0 Real.pi := fun z ↦ by
    have habs := abs_lt.mp (hHR_lt z)
    refine ⟨?_, ?_⟩
    · exact Real.arccos_pos.mpr habs.2
    · exact Real.arccos_lt_pi.mpr habs.1
  have hcos_Ω : ∀ z, Real.cos (Ω z) = H z / R z := fun z ↦ by
    have habs := abs_lt.mp (hHR_lt z)
    exact Real.cos_arccos habs.1.le habs.2.le
  have hsin_Ω : ∀ z, Real.sin (Ω z) = (R z)⁻¹ := fun z ↦ by
    dsimp only [Ω]
    rw [Real.sin_arccos]
    have h1 : 1 - (H z / R z) ^ 2 = ((R z)⁻¹) ^ 2 := by
      have hne := (hR_pos z).ne'
      have hsq := hR_sq z
      field_simp [hne]; linarith
    rw [h1, Real.sqrt_sq (inv_nonneg.mpr (hR_pos z).le)]
  let θ₁ : ℝ × ℝ → ℝ := fun z ↦ φ z / 2 + (Real.pi - Ω z) / 2
  let θ₂ : ℝ × ℝ → ℝ := fun z ↦ φ z / 2 + (Real.pi + Ω z) / 2
  have hθ₁_cont : Continuous θ₁ :=
    (hφ_cont.div_const 2).add ((continuous_const.sub hΩ_cont).div_const 2)
  have hθ₂_cont : Continuous θ₂ :=
    (hφ_cont.div_const 2).add ((continuous_const.add hΩ_cont).div_const 2)
  have hdiff : ∀ z, θ₂ z - θ₁ z = Ω z := fun z ↦ by dsimp only [θ₁, θ₂]; ring
  have hsum : ∀ z, θ₁ z + θ₂ z = φ z + Real.pi := fun z ↦ by dsimp only [θ₁, θ₂]; ring
  refine ⟨θ₁, θ₂, Ω, hθ₁_cont, hθ₂_cont, hΩ_cont, hΩ_mem, hdiff, ?_, ?_, ?_⟩
  · intro z
    have hprod : 2 * Real.sin (θ₁ z) * Real.sin (θ₂ z) =
        Real.cos (θ₂ z - θ₁ z) - Real.cos (θ₁ z + θ₂ z) := by
      rw [Real.cos_sub (θ₂ z) (θ₁ z), Real.cos_add (θ₁ z) (θ₂ z)]; ring
    rw [hprod, hdiff z, hsum z, Real.cos_add_pi, hcos_Ω z, hsin_Ω z]
    have hne := (hR_pos z).ne'
    have hc := hRcos z
    dsimp only [H]
    field_simp [hne]; linarith
  · intro z
    rw [hsum z, Real.sin_add_pi, hsin_Ω z]
    have hne := (hR_pos z).ne'
    have hs := hRsin z
    field_simp [hne]; linarith
  · intro z
    have hprod : 2 * Real.cos (θ₁ z) * Real.cos (θ₂ z) =
        Real.cos (θ₂ z - θ₁ z) + Real.cos (θ₁ z + θ₂ z) := by
      rw [Real.cos_sub (θ₂ z) (θ₁ z), Real.cos_add (θ₁ z) (θ₂ z)]; ring
    rw [hprod, hdiff z, hsum z, Real.cos_add_pi, hcos_Ω z, hsin_Ω z]
    have hne := (hR_pos z).ne'
    have hc := hRcos z
    dsimp only [H]
    field_simp [hne]; linarith

/-! ### 4. Asymptotic Jacobian equivalence and 2D determinant -/

private def asympEquiv (t θ₁ θ₂ : ℝ) (hsin : Real.sin (θ₂ - θ₁) ≠ 0) :
    (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) where
  toLinearEquiv :=
    { toFun := fun v ↦
        (Real.exp (-t) * Real.sin θ₂ / Real.sin (θ₂ - θ₁) * v.1 +
            (-Real.cos θ₂ / Real.sin (θ₂ - θ₁)) * v.2,
          (-Real.exp (-t) * Real.sin θ₁ / Real.sin (θ₂ - θ₁)) * v.1 +
            (Real.cos θ₁ / Real.sin (θ₂ - θ₁)) * v.2)
      map_add' := fun u v ↦ by
        ext
        · dsimp; ring
        · dsimp; ring
      map_smul' := fun c v ↦ by
        ext
        · dsimp; ring
        · dsimp; ring
      invFun := fun v ↦
        (Real.exp t * Real.cos θ₁ * v.1 + Real.exp t * Real.cos θ₂ * v.2,
          Real.sin θ₁ * v.1 + Real.sin θ₂ * v.2)
      left_inv := fun v ↦ by
        have hexp : Real.exp t ≠ 0 := (Real.exp_pos t).ne'
        ext
        · dsimp; rw [Real.exp_neg]; field_simp [hsin, hexp]; rw [Real.sin_sub]; ring
        · dsimp; rw [Real.exp_neg]; field_simp [hsin, hexp]; rw [Real.sin_sub]; ring
      right_inv := fun v ↦ by
        have hexp : Real.exp t ≠ 0 := (Real.exp_pos t).ne'
        ext
        · dsimp; rw [Real.exp_neg]; field_simp [hsin, hexp]; rw [Real.sin_sub]; ring
        · dsimp; rw [Real.exp_neg]; field_simp [hsin, hexp]; rw [Real.sin_sub]; ring }
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private lemma asympEquiv_symm_apply (t θ₁ θ₂ : ℝ) (hsin : Real.sin (θ₂ - θ₁) ≠ 0) (v : ℝ × ℝ) :
    (asympEquiv t θ₁ θ₂ hsin).symm v =
      (Real.exp t * Real.cos θ₁ * v.1 + Real.exp t * Real.cos θ₂ * v.2,
        Real.sin θ₁ * v.1 + Real.sin θ₂ * v.2) := rfl

private lemma det_prod_clm (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) :
    LinearMap.det (L : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) =
      (L (1, 0)).1 * (L (0, 1)).2 - (L (0, 1)).1 * (L (1, 0)).2 := by
  let b : Module.Basis (Fin 2) ℝ (ℝ × ℝ) :=
    (Pi.basisFun ℝ (Fin 2)).map (LinearEquiv.finTwoArrow ℝ ℝ)
  rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two]
  have hb0 : b 0 = (1, 0) := by simp [b, LinearEquiv.finTwoArrow]
  have hb1 : b 1 = (0, 1) := by simp [b, LinearEquiv.finTwoArrow]
  have hrep : ∀ v : ℝ × ℝ, b.repr v 0 = v.1 ∧ b.repr v 1 = v.2 := fun v ↦ by
    simp [b, LinearEquiv.finTwoArrow]
  simp only [LinearMap.toMatrix_apply, hb0, hb1, (hrep _).1, (hrep _).2]
  rfl

private lemma det_asympEquiv_symm (t θ₁ θ₂ : ℝ) (hsin : Real.sin (θ₂ - θ₁) ≠ 0) :
    LinearMap.det (((asympEquiv t θ₁ θ₂ hsin).symm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) :
      (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) = Real.exp t * Real.sin (θ₂ - θ₁) := by
  rw [det_prod_clm]
  simp only [ContinuousLinearEquiv.coe_coe, asympEquiv_symm_apply, mul_one, mul_zero, add_zero,
    zero_add]
  rw [Real.sin_sub]; ring

/-! ### 5. Hazzidakis area bound and rectangle integral bridge -/

private lemma hazzidakis_area_lt_two_pi {α β : ℝ × ℝ → ℝ}
    (hα : Continuous α) (hβ : Continuous β)
    (hΩ : ∀ w, β w - α w ∈ Ioo 0 Real.pi)
    (hα₂ : ∀ w, HasDerivAt (fun v ↦ α (w.1, v)) (-Real.cos (β w)) w.2)
    (hβ₁ : ∀ w, HasDerivAt (fun u ↦ β (u, w.2)) (-Real.cos (α w)) w.1)
    (a b c d : ℝ) :
    ∫ u in a..b, ∫ v in c..d, Real.sin (β (u, v) - α (u, v)) < 2 * Real.pi := by
  have hI1 : ∫ u in a..b, ∫ v in c..d, -(Real.sin (α (u, v)) * Real.cos (β (u, v))) =
      (β (b, d) - β (a, d)) - (β (b, c) - β (a, c)) := by
    have hinner : ∀ u, (∫ v in c..d, -(Real.sin (α (u, v)) * Real.cos (β (u, v)))) =
        (-Real.cos (α (u, d))) - (-Real.cos (α (u, c))) := fun u ↦ by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun v ↦ -Real.cos (α (u, v)))
      · intro v _
        have h1 := ((Real.hasDerivAt_cos (α (u, v))).comp v (hα₂ (u, v))).fun_neg
        simpa [Function.comp_def] using h1
      · exact ((((Real.continuous_sin.comp hα).mul (Real.continuous_cos.comp hβ)).neg).comp
          (continuous_const.prodMk continuous_id)).intervalIntegrable c d
    simp only [hinner]
    have hia : ∀ y, IntervalIntegrable (fun u ↦ -Real.cos (α (u, y))) volume a b := fun y ↦
      ((Real.continuous_cos.comp hα).neg.comp
        (continuous_id.prodMk continuous_const)).intervalIntegrable a b
    have hca : ∀ y, (∫ u in a..b, -Real.cos (α (u, y))) = β (b, y) - β (a, y) := fun y ↦
      intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun u ↦ β (u, y))
        (fun u _ ↦ hβ₁ (u, y)) (hia y)
    rw [intervalIntegral.integral_sub (hia d) (hia c), hca d, hca c]
  have hI2 : ∫ u in a..b, ∫ v in c..d, -(Real.sin (β (u, v)) * Real.cos (α (u, v))) =
      (α (b, d) - α (b, c)) - (α (a, d) - α (a, c)) := by
    have hcont2 : Continuous (fun w : ℝ × ℝ ↦ -(Real.sin (β w) * Real.cos (α w))) :=
      ((Real.continuous_sin.comp hβ).mul (Real.continuous_cos.comp hα)).neg
    rw [intervalIntegral_swap_continuous hcont2 a b c d]
    have hinner : ∀ v, (∫ u in a..b, -(Real.sin (β (u, v)) * Real.cos (α (u, v)))) =
        (-Real.cos (β (b, v))) - (-Real.cos (β (a, v))) := fun v ↦ by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun u ↦ -Real.cos (β (u, v)))
      · intro u _
        have h1 := ((Real.hasDerivAt_cos (β (u, v))).comp u (hβ₁ (u, v))).fun_neg
        simpa [Function.comp_def] using h1
      · exact (hcont2.comp (continuous_id.prodMk continuous_const)).intervalIntegrable a b
    simp only [hinner]
    have hib : ∀ x, IntervalIntegrable (fun v ↦ -Real.cos (β (x, v))) volume c d := fun x ↦
      ((Real.continuous_cos.comp hβ).neg.comp
        (continuous_const.prodMk continuous_id)).intervalIntegrable c d
    have hcb : ∀ x, (∫ v in c..d, -Real.cos (β (x, v))) = α (x, d) - α (x, c) := fun x ↦
      intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun v ↦ α (x, v))
        (fun v _ ↦ hα₂ (x, v)) (hib x)
    rw [intervalIntegral.integral_sub (hib b) (hib a), hcb b, hcb a]
  have hdiff_eq : (∫ u in a..b, ∫ v in c..d, Real.sin (β (u, v) - α (u, v))) =
      (∫ u in a..b, ∫ v in c..d, -(Real.sin (α (u, v)) * Real.cos (β (u, v)))) -
        (∫ u in a..b, ∫ v in c..d, -(Real.sin (β (u, v)) * Real.cos (α (u, v)))) := by
    have hf1 : Continuous (fun w : ℝ × ℝ ↦ -(Real.sin (α w) * Real.cos (β w))) :=
      ((Real.continuous_sin.comp hα).mul (Real.continuous_cos.comp hβ)).neg
    have hf2 : Continuous (fun w : ℝ × ℝ ↦ -(Real.sin (β w) * Real.cos (α w))) :=
      ((Real.continuous_sin.comp hβ).mul (Real.continuous_cos.comp hα)).neg
    have hsub : ∀ u, (∫ v in c..d, Real.sin (β (u, v) - α (u, v))) =
        (∫ v in c..d, -(Real.sin (α (u, v)) * Real.cos (β (u, v)))) -
          (∫ v in c..d, -(Real.sin (β (u, v)) * Real.cos (α (u, v)))) := fun u ↦ by
      have hi1 : IntervalIntegrable (fun v ↦ -(Real.sin (α (u, v)) * Real.cos (β (u, v))))
          volume c d :=
        (hf1.comp (continuous_const.prodMk continuous_id)).intervalIntegrable c d
      have hi2 : IntervalIntegrable (fun v ↦ -(Real.sin (β (u, v)) * Real.cos (α (u, v))))
          volume c d :=
        (hf2.comp (continuous_const.prodMk continuous_id)).intervalIntegrable c d
      rw [← intervalIntegral.integral_sub hi1 hi2]
      congr 1; ext v; rw [Real.sin_sub]; ring
    simp only [hsub]
    have hi1 : Continuous (fun u ↦ ∫ v in c..d, -(Real.sin (α (u, v)) * Real.cos (β (u, v)))) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun u v ↦ -(Real.sin (α (u, v)) * Real.cos (β (u, v)))) hf1 c d
    have hi2 : Continuous (fun u ↦ ∫ v in c..d, -(Real.sin (β (u, v)) * Real.cos (α (u, v)))) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun u v ↦ -(Real.sin (β (u, v)) * Real.cos (α (u, v)))) hf2 c d
    exact intervalIntegral.integral_sub (hi1.intervalIntegrable a b) (hi2.intervalIntegrable a b)
  rw [hdiff_eq, hI1, hI2]
  have h1 := hΩ (b, d); have h2 := hΩ (a, c); have h3 := hΩ (a, d); have h4 := hΩ (b, c)
  linarith [h1.2, h2.2, h3.1, h4.1]

private lemma setIntegral_Icc_prod_eq_iterated {f : ℝ × ℝ → ℝ} (hf : Continuous f)
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    ∫ p in Icc a b ×ˢ Icc c d, f p ∂volume = ∫ x in a..b, ∫ y in c..d, f (x, y) := by
  have hint : IntegrableOn f (Icc a b ×ˢ Icc c d) (volume.prod volume) :=
    hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  change ∫ p in Icc a b ×ˢ Icc c d, f p ∂(volume.prod volume) = _
  rw [MeasureTheory.setIntegral_prod f hint]
  simp only [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hcd,
    ← intervalIntegral.integral_of_le hab]

/-! ### 6. Main non-immersion theorem -/

namespace UpperHalfSpace

/-- **Hilbert's Non-Immersion Theorem** (Hilbert 1901; Holmgren 1902; Hartman–Wintner 1951):
the complete hyperbolic plane `ℍ²` admits no `C²` isometric immersion into `ℝ³`. -/
public theorem hilbert_not_exists_isIsometricImmersion_two_euclideanSpace_three :
    ¬ ∃ f : UpperHalfSpace (EuclideanSpace ℝ (Fin 1)) → EuclideanSpace ℝ (Fin 3),
      IsIsometricImmersion 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 1) × ℝ))
        𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 2 f := by
  rintro ⟨f, hf⟩
  obtain ⟨a, b, c, ha, hb, hc, hgauss, hcod1, hcod2⟩ :=
    exists_shape_entries_of_isIsometricImmersion hf
  obtain ⟨θ₁, θ₂, Ω, hθ₁, hθ₂, hΩ, hΩ_mem, hdiff, ha_eq, hb_eq, hc_eq⟩ :=
    exists_asymptotic_angles ha hb hc hgauss
  have hsin_Ω_pos : ∀ z, 0 < Real.sin (Ω z) := fun z ↦
    Real.sin_pos_of_pos_of_lt_pi (hΩ_mem z).1 (hΩ_mem z).2
  -- Define the two asymptotic Pfaffian systems (p₁, q₁, θ₁, g₁) and (p₂, q₂, θ₂, g₂).
  let p₁ : ℝ × ℝ → ℝ := fun z ↦ Real.exp (-z.2) * Real.sin (θ₂ z) / Real.sin (Ω z)
  let q₁ : ℝ × ℝ → ℝ := fun z ↦ -Real.cos (θ₂ z) / Real.sin (Ω z)
  let g₁ : ℝ × ℝ → ℝ := fun z ↦ Real.exp (-z.2) * Real.cos (θ₂ z) / Real.sin (Ω z)
  let p₂ : ℝ × ℝ → ℝ := fun z ↦ -Real.exp (-z.2) * Real.sin (θ₁ z) / Real.sin (Ω z)
  let q₂ : ℝ × ℝ → ℝ := fun z ↦ Real.cos (θ₁ z) / Real.sin (Ω z)
  let g₂ : ℝ × ℝ → ℝ := fun z ↦ -Real.exp (-z.2) * Real.cos (θ₁ z) / Real.sin (Ω z)
  have hsin_Ω_cont : Continuous (fun z ↦ Real.sin (Ω z)) := Real.continuous_sin.comp hΩ
  have hp₁ : Continuous p₁ :=
    ((Real.continuous_exp.comp continuous_snd.neg).mul (Real.continuous_sin.comp hθ₂)).div
      hsin_Ω_cont (fun z ↦ (hsin_Ω_pos z).ne')
  have hq₁ : Continuous q₁ :=
    (Real.continuous_cos.comp hθ₂).neg.div hsin_Ω_cont (fun z ↦ (hsin_Ω_pos z).ne')
  have hg₁ : Continuous g₁ :=
    ((Real.continuous_exp.comp continuous_snd.neg).mul (Real.continuous_cos.comp hθ₂)).div
      hsin_Ω_cont (fun z ↦ (hsin_Ω_pos z).ne')
  have hp₂ : Continuous p₂ :=
    ((Real.continuous_exp.comp continuous_snd.neg).neg.mul (Real.continuous_sin.comp hθ₁)).div
      hsin_Ω_cont (fun z ↦ (hsin_Ω_pos z).ne')
  have hq₂ : Continuous q₂ :=
    (Real.continuous_cos.comp hθ₁).div hsin_Ω_cont (fun z ↦ (hsin_Ω_pos z).ne')
  have hg₂ : Continuous g₂ :=
    ((Real.continuous_exp.comp continuous_snd.neg).neg.mul (Real.continuous_cos.comp hθ₁)).div
      hsin_Ω_cont (fun z ↦ (hsin_Ω_pos z).ne')
  have hne₁ : ∀ z, p₁ z ≠ 0 ∨ q₁ z ≠ 0 := fun z ↦ by
    by_contra h
    push Not at h
    have hs0 : Real.sin (θ₂ z) = 0 := by
      have h1 := h.1; dsimp only [p₁] at h1
      have h2 := (div_eq_zero_iff.mp h1).resolve_right (hsin_Ω_pos z).ne'
      exact (mul_eq_zero.mp h2).resolve_left (Real.exp_pos (-z.2)).ne'
    have hc0 : Real.cos (θ₂ z) = 0 := by
      have h1 := h.2; dsimp only [q₁] at h1
      exact neg_eq_zero.mp ((div_eq_zero_iff.mp h1).resolve_right (hsin_Ω_pos z).ne')
    nlinarith [Real.sin_sq_add_cos_sq (θ₂ z)]
  have hne₂ : ∀ z, p₂ z ≠ 0 ∨ q₂ z ≠ 0 := fun z ↦ by
    by_contra h
    push Not at h
    have hs0 : Real.sin (θ₁ z) = 0 := by
      have h1 := h.1; dsimp only [p₂] at h1
      have h2 := (div_eq_zero_iff.mp h1).resolve_right (hsin_Ω_pos z).ne'
      exact (mul_eq_zero.mp h2).resolve_left (neg_ne_zero.mpr (Real.exp_pos (-z.2)).ne')
    have hc0 : Real.cos (θ₁ z) = 0 := by
      have h1 := h.2; dsimp only [q₂] at h1
      exact (div_eq_zero_iff.mp h1).resolve_right (hsin_Ω_pos z).ne'
    nlinarith [Real.sin_sq_add_cos_sq (θ₁ z)]
  -- Trig identities connecting (pᵢ, qᵢ, gᵢ) to (a, b, c).
  have h2sc₁ : ∀ z, 2 * Real.sin (θ₂ z) * Real.cos (θ₁ z) / Real.sin (Ω z) = 1 - b z := fun z ↦ by
    have h1 : 2 * Real.sin (θ₂ z) * Real.cos (θ₁ z) =
        Real.sin (θ₁ z + θ₂ z) + Real.sin (θ₂ z - θ₁ z) := by
      rw [Real.sin_add, Real.sin_sub]; ring
    rw [h1, hdiff z, hb_eq z]
    have hs := (hsin_Ω_pos z).ne'
    field_simp [hs]; ring
  have h2cs₁ : ∀ z, 2 * Real.cos (θ₂ z) * Real.sin (θ₁ z) / Real.sin (Ω z) = -(1 + b z) :=
    fun z ↦ by
      have h1 : 2 * Real.cos (θ₂ z) * Real.sin (θ₁ z) =
          Real.sin (θ₁ z + θ₂ z) - Real.sin (θ₂ z - θ₁ z) := by
        rw [Real.sin_add, Real.sin_sub]; ring
      rw [h1, hdiff z, hb_eq z]
      have hs := (hsin_Ω_pos z).ne'
      field_simp [hs]; ring
  -- Verify integral Pfaffian curl equations for system 1.
  have hexp_cont : Continuous (fun z : ℝ × ℝ ↦ Real.exp (-z.2)) :=
    Real.continuous_exp.comp continuous_snd.neg
  have hexp_a : Continuous (fun z : ℝ × ℝ ↦ Real.exp (-z.2) * a z) := hexp_cont.mul ha
  have hexp_b : Continuous (fun z : ℝ × ℝ ↦ Real.exp (-z.2) * b z) := hexp_cont.mul hb
  have hcos₁ : ∀ x₁ x₂ y₁ y₂,
      rectCirc (fun z ↦ p₁ z * Real.cos (θ₁ z)) (fun z ↦ q₁ z * Real.cos (θ₁ z)) x₁ x₂ y₁ y₂ =
        -∫ x in x₁..x₂, ∫ y in y₁..y₂, g₁ (x, y) * Real.sin (θ₁ (x, y)) := fun x₁ x₂ y₁ y₂ ↦ by
    have hp_eq : (fun z ↦ p₁ z * Real.cos (θ₁ z)) =
        fun z ↦ (1 / 2 : ℝ) * Real.exp (-z.2) + (-1 / 2 : ℝ) * (Real.exp (-z.2) * b z) :=
      funext fun z ↦ by
        dsimp only [p₁]
        have h := h2sc₁ z
        have hs := (hsin_Ω_pos z).ne'
        field_simp [hs] at h ⊢; nlinarith
    have hq_eq : (fun z ↦ q₁ z * Real.cos (θ₁ z)) =
        fun z ↦ (1 / 2 : ℝ) * (0 : ℝ) + (-1 / 2 : ℝ) * c z :=
      funext fun z ↦ by dsimp only [q₁]; rw [hc_eq z]; ring
    have hg_eq : ∀ z, -(g₁ z * Real.sin (θ₁ z)) =
        (1 / 2 : ℝ) * Real.exp (-z.2) + (1 / 2 : ℝ) * (Real.exp (-z.2) * b z) := fun z ↦ by
      dsimp only [g₁]
      have h := h2cs₁ z
      have hs := (hsin_Ω_pos z).ne'
      field_simp [hs] at h ⊢; nlinarith
    have hrhs : (-∫ x in x₁..x₂, ∫ y in y₁..y₂, g₁ (x, y) * Real.sin (θ₁ (x, y))) =
        (1 / 2 : ℝ) * (∫ _ in x₁..x₂, ∫ y in y₁..y₂, Real.exp (-y)) +
          (1 / 2 : ℝ) * (∫ x in x₁..x₂, ∫ y in y₁..y₂, Real.exp (-y) * b (x, y)) := by
      rw [← intervalIntegral.integral_neg]
      simp_rw [← intervalIntegral.integral_neg, hg_eq]
      have hi1 : IntervalIntegrable (fun y ↦ Real.exp (-y)) volume y₁ y₂ :=
        (Real.continuous_exp.comp continuous_neg).intervalIntegrable y₁ y₂
      have hi2 : ∀ x : ℝ, IntervalIntegrable (fun y ↦ Real.exp (-y) * b (x, y)) volume y₁ y₂ :=
        fun x ↦ (hexp_b.comp (continuous_const.prodMk continuous_id)).intervalIntegrable y₁ y₂
      have hinner : ∀ x : ℝ, (∫ y in y₁..y₂, (1 / 2 : ℝ) * Real.exp (-y) +
          (1 / 2 : ℝ) * (Real.exp (-y) * b (x, y))) =
          (1 / 2 : ℝ) * (∫ y in y₁..y₂, Real.exp (-y)) +
            (1 / 2 : ℝ) * (∫ y in y₁..y₂, Real.exp (-y) * b (x, y)) := fun x ↦ by
        rw [intervalIntegral.integral_add (hi1.const_mul _) ((hi2 x).const_mul _),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      simp_rw [hinner]
      have hcont_b : Continuous (fun x ↦ ∫ y in y₁..y₂, Real.exp (-y) * b (x, y)) :=
        intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          (f := fun x y ↦ Real.exp (-y) * b (x, y)) hexp_b y₁ y₂
      rw [intervalIntegral.integral_add
        (intervalIntegrable_const.const_mul _) ((hcont_b.intervalIntegrable x₁ x₂).const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    rw [hp_eq, hq_eq, rectCirc_linear_comb hexp_cont (continuous_const (y := (0 : ℝ))) hexp_b hc,
      rectCirc_exp_neg_zero, hcod2, hrhs]
    ring
  have hsin₁ : ∀ x₁ x₂ y₁ y₂,
      rectCirc (fun z ↦ p₁ z * Real.sin (θ₁ z)) (fun z ↦ q₁ z * Real.sin (θ₁ z)) x₁ x₂ y₁ y₂ =
        ∫ x in x₁..x₂, ∫ y in y₁..y₂, g₁ (x, y) * Real.cos (θ₁ (x, y)) := fun x₁ x₂ y₁ y₂ ↦ by
    have hp_eq : (fun z ↦ p₁ z * Real.sin (θ₁ z)) =
        fun z ↦ (1 / 2 : ℝ) * (Real.exp (-z.2) * a z) + (1 / 2 : ℝ) * (0 : ℝ) :=
      funext fun z ↦ by dsimp only [p₁]; rw [ha_eq z]; ring
    have hq_eq : (fun z ↦ q₁ z * Real.sin (θ₁ z)) =
        fun z ↦ (1 / 2 : ℝ) * b z + (1 / 2 : ℝ) * (1 : ℝ) := funext fun z ↦ by
      dsimp only [q₁]; have h := h2cs₁ z; have hs := (hsin_Ω_pos z).ne'
      field_simp [hs] at h ⊢; linarith
    have hg_eq : ∀ z, g₁ z * Real.cos (θ₁ z) = (1 / 2 : ℝ) * (Real.exp (-z.2) * c z) := fun z ↦ by
      dsimp only [g₁]; rw [hc_eq z]; ring
    rw [hp_eq, hq_eq, rectCirc_linear_comb hexp_a hb (continuous_const (y := (0 : ℝ)))
      (continuous_const (y := (1 : ℝ))), hcod1, rectCirc_zero_const]
    simp only [hg_eq, intervalIntegral.integral_const_mul]
    ring
  -- Verify integral Pfaffian curl equations for system 2.
  have hcos₂ : ∀ x₁ x₂ y₁ y₂,
      rectCirc (fun z ↦ p₂ z * Real.cos (θ₂ z)) (fun z ↦ q₂ z * Real.cos (θ₂ z)) x₁ x₂ y₁ y₂ =
        -∫ x in x₁..x₂, ∫ y in y₁..y₂, g₂ (x, y) * Real.sin (θ₂ (x, y)) := fun x₁ x₂ y₁ y₂ ↦ by
    have hp_eq : (fun z ↦ p₂ z * Real.cos (θ₂ z)) =
        fun z ↦ (1 / 2 : ℝ) * Real.exp (-z.2) + (1 / 2 : ℝ) * (Real.exp (-z.2) * b z) :=
      funext fun z ↦ by
        dsimp only [p₂]; have h := h2cs₁ z; have hs := (hsin_Ω_pos z).ne'
        field_simp [hs] at h ⊢; nlinarith
    have hq_eq : (fun z ↦ q₂ z * Real.cos (θ₂ z)) =
        fun z ↦ (1 / 2 : ℝ) * (0 : ℝ) + (1 / 2 : ℝ) * c z :=
      funext fun z ↦ by dsimp only [q₂]; rw [hc_eq z]; ring
    have hg_eq : ∀ z, -(g₂ z * Real.sin (θ₂ z)) =
        (1 / 2 : ℝ) * Real.exp (-z.2) - (1 / 2 : ℝ) * (Real.exp (-z.2) * b z) := fun z ↦ by
      dsimp only [g₂]; have h := h2sc₁ z; have hs := (hsin_Ω_pos z).ne'
      field_simp [hs] at h ⊢; nlinarith
    have hrhs : (-∫ x in x₁..x₂, ∫ y in y₁..y₂, g₂ (x, y) * Real.sin (θ₂ (x, y))) =
        (1 / 2 : ℝ) * (∫ _ in x₁..x₂, ∫ y in y₁..y₂, Real.exp (-y)) -
          (1 / 2 : ℝ) * (∫ x in x₁..x₂, ∫ y in y₁..y₂, Real.exp (-y) * b (x, y)) := by
      rw [← intervalIntegral.integral_neg]
      simp_rw [← intervalIntegral.integral_neg, hg_eq]
      have hi1 : IntervalIntegrable (fun y ↦ Real.exp (-y)) volume y₁ y₂ :=
        (Real.continuous_exp.comp continuous_neg).intervalIntegrable y₁ y₂
      have hi2 : ∀ x : ℝ, IntervalIntegrable (fun y ↦ Real.exp (-y) * b (x, y)) volume y₁ y₂ :=
        fun x ↦ (hexp_b.comp (continuous_const.prodMk continuous_id)).intervalIntegrable y₁ y₂
      have hinner : ∀ x : ℝ, (∫ y in y₁..y₂, (1 / 2 : ℝ) * Real.exp (-y) -
          (1 / 2 : ℝ) * (Real.exp (-y) * b (x, y))) =
          (1 / 2 : ℝ) * (∫ y in y₁..y₂, Real.exp (-y)) -
            (1 / 2 : ℝ) * (∫ y in y₁..y₂, Real.exp (-y) * b (x, y)) := fun x ↦ by
        rw [intervalIntegral.integral_sub (hi1.const_mul _) ((hi2 x).const_mul _),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      simp_rw [hinner]
      have hcont_b : Continuous (fun x ↦ ∫ y in y₁..y₂, Real.exp (-y) * b (x, y)) :=
        intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          (f := fun x y ↦ Real.exp (-y) * b (x, y)) hexp_b y₁ y₂
      rw [intervalIntegral.integral_sub
        (intervalIntegrable_const.const_mul _) ((hcont_b.intervalIntegrable x₁ x₂).const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    rw [hp_eq, hq_eq, rectCirc_linear_comb hexp_cont (continuous_const (y := (0 : ℝ))) hexp_b hc,
      rectCirc_exp_neg_zero, hcod2, hrhs]
    ring
  have hsin₂ : ∀ x₁ x₂ y₁ y₂,
      rectCirc (fun z ↦ p₂ z * Real.sin (θ₂ z)) (fun z ↦ q₂ z * Real.sin (θ₂ z)) x₁ x₂ y₁ y₂ =
        ∫ x in x₁..x₂, ∫ y in y₁..y₂, g₂ (x, y) * Real.cos (θ₂ (x, y)) := fun x₁ x₂ y₁ y₂ ↦ by
    have hp_eq : (fun z ↦ p₂ z * Real.sin (θ₂ z)) =
        fun z ↦ (-1 / 2 : ℝ) * (Real.exp (-z.2) * a z) + (1 / 2 : ℝ) * (0 : ℝ) :=
      funext fun z ↦ by dsimp only [p₂]; rw [ha_eq z]; ring
    have hq_eq : (fun z ↦ q₂ z * Real.sin (θ₂ z)) =
        fun z ↦ (-1 / 2 : ℝ) * b z + (1 / 2 : ℝ) * (1 : ℝ) := funext fun z ↦ by
      dsimp only [q₂]; have h := h2sc₁ z; have hs := (hsin_Ω_pos z).ne'
      field_simp [hs] at h ⊢; linarith
    have hg_eq : ∀ z, g₂ z * Real.cos (θ₂ z) = (-1 / 2 : ℝ) * (Real.exp (-z.2) * c z) := fun z ↦ by
      dsimp only [g₂]; rw [hc_eq z]; ring
    rw [hp_eq, hq_eq, rectCirc_linear_comb hexp_a hb (continuous_const (y := (0 : ℝ)))
      (continuous_const (y := (1 : ℝ))), hcod1, rectCirc_zero_const]
    simp only [hg_eq, intervalIntegral.integral_const_mul]
    ring
  -- Apply global Hartman–Wintner theorem to both systems.
  obtain ⟨s₁, hs₁_c1, hs₁_fd, hθ₁_der⟩ :=
    PaperLib.Geometry.Riemannian.exists_contDiff_one_potential_and_angle_deriv
      hp₁ hq₁ hθ₁ hg₁ hne₁ hcos₁ hsin₁
  obtain ⟨s₂, hs₂_c1, hs₂_fd, hθ₂_der⟩ :=
    PaperLib.Geometry.Riemannian.exists_contDiff_one_potential_and_angle_deriv
      hp₂ hq₂ hθ₂ hg₂ hne₂ hcos₂ hsin₂
  -- Assemble S = (s₁, s₂) and apply Hadamard's global C¹ inverse theorem.
  let S : ℝ × ℝ → ℝ × ℝ := fun z ↦ (s₁ z, s₂ z)
  have hS_c1 : ContDiff ℝ 1 S := hs₁_c1.prodMk hs₂_c1
  let L : ℝ × ℝ → ((ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ)) := fun z ↦
    asympEquiv z.2 (θ₁ z) (θ₂ z) (by rw [hdiff z]; exact (hsin_Ω_pos z).ne')
  have hS_fd : ∀ z, HasFDerivAt S (L z : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) z := fun z ↦ by
    have hpair := (hs₁_fd z).prodMk (hs₂_fd z)
    convert hpair using 1
    apply ContinuousLinearMap.ext; rintro ⟨dx, dt⟩
    apply Prod.ext <;> simp [L, asympEquiv, p₁, q₁, p₂, q₂, hdiff z]
  have hbd2 : ∀ z v, |((L z).symm v).2| ≤ 2 * ‖v‖ := fun z v ↦ by
    have h1 : |v.1| ≤ ‖v‖ := by
      rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]; exact le_max_left _ _
    have h2 : |v.2| ≤ ‖v‖ := by
      rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]; exact le_max_right _ _
    simp only [L, asympEquiv_symm_apply]
    calc |Real.sin (θ₁ z) * v.1 + Real.sin (θ₂ z) * v.2|
        ≤ |Real.sin (θ₁ z) * v.1| + |Real.sin (θ₂ z) * v.2| := abs_add_le _ _
      _ = |Real.sin (θ₁ z)| * |v.1| + |Real.sin (θ₂ z)| * |v.2| := by rw [abs_mul, abs_mul]
      _ ≤ 1 * ‖v‖ + 1 * ‖v‖ := add_le_add
          (mul_le_mul (Real.abs_sin_le_one _) h1 (abs_nonneg _) zero_le_one)
          (mul_le_mul (Real.abs_sin_le_one _) h2 (abs_nonneg _) zero_le_one)
      _ = 2 * ‖v‖ := by ring
  have hbd1 : ∀ z v, |((L z).symm v).1| ≤ 2 * Real.exp z.2 * ‖v‖ := fun z v ↦ by
    have h1 : |v.1| ≤ ‖v‖ := by
      rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]; exact le_max_left _ _
    have h2 : |v.2| ≤ ‖v‖ := by
      rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]; exact le_max_right _ _
    have hexp_pos := Real.exp_pos z.2
    simp only [L, asympEquiv_symm_apply]
    calc |Real.exp z.2 * Real.cos (θ₁ z) * v.1 + Real.exp z.2 * Real.cos (θ₂ z) * v.2|
        ≤ |Real.exp z.2 * Real.cos (θ₁ z) * v.1| + |Real.exp z.2 * Real.cos (θ₂ z) * v.2| :=
          abs_add_le _ _
      _ = Real.exp z.2 * (|Real.cos (θ₁ z)| * |v.1| + |Real.cos (θ₂ z)| * |v.2|) := by
          simp only [abs_mul, abs_of_pos hexp_pos]; ring
      _ ≤ Real.exp z.2 * (1 * ‖v‖ + 1 * ‖v‖) := by
          gcongr
          · exact Real.abs_cos_le_one _
          · exact Real.abs_cos_le_one _
      _ = 2 * Real.exp z.2 * ‖v‖ := by ring
  obtain ⟨Φ, hΦ_c1, hΦS, hSΦ, hΦ_fd⟩ :=
    PaperLib.Analysis.Calculus.exists_global_c1_inverse_of_exp_bound
      (show (0 : ℝ) < 2 by norm_num) hS_c1 hS_fd hbd2 hbd1
  -- Compute asymptotic angle derivatives along coordinate lines of Φ.
  let α : ℝ × ℝ → ℝ := fun w ↦ θ₁ (Φ w)
  let β : ℝ × ℝ → ℝ := fun w ↦ θ₂ (Φ w)
  have hα_cont : Continuous α := hθ₁.comp hΦ_c1.continuous
  have hβ_cont : Continuous β := hθ₂.comp hΦ_c1.continuous
  have hα₂ : ∀ w, HasDerivAt (fun v ↦ α (w.1, v)) (-Real.cos (β w)) w.2 := fun w ↦ by
    let γ : ℝ → ℝ × ℝ := fun v ↦ Φ (w.1, v)
    let l : ℝ := Real.exp (Φ w).2 * Real.sin (Ω (Φ w))
    have hγd : HasDerivAt γ (-l * q₁ (γ w.2), l * p₁ (γ w.2)) w.2 := by
      have h1 := (hΦ_fd w).comp_hasDerivAt w.2
        (HasDerivAt.prodMk (hasDerivAt_const w.2 w.1) (hasDerivAt_id w.2))
      change HasDerivAt γ ((L (Φ w)).symm (0, 1)) w.2 at h1
      have hvec : (L (Φ w)).symm (0, 1) = (-l * q₁ (γ w.2), l * p₁ (γ w.2)) := by
        simp only [L, asympEquiv_symm_apply, l, p₁, q₁, γ]
        have hs := (hsin_Ω_pos (Φ w)).ne'
        have hexp : Real.exp (Φ w).2 ≠ 0 := (Real.exp_pos _).ne'
        apply Prod.ext
        · field_simp [hs]; ring
        · rw [Real.exp_neg]; field_simp [hs, hexp]; ring
      rwa [hvec] at h1
    have hγc : ∀ᶠ v in 𝓝 w.2, s₁ (γ v) = s₁ (γ w.2) := Filter.Eventually.of_forall fun v ↦ by
      have h1 := congrArg Prod.fst (hSΦ (w.1, v))
      have h2 := congrArg Prod.fst (hSΦ (w.1, w.2))
      exact h1.trans h2.symm
    have hder := hθ₁_der γ w.2 l hγd hγc
    have hval : -l * g₁ (γ w.2) = -Real.cos (β w) := by
      dsimp only [l, g₁, γ, β]
      have hs := (hsin_Ω_pos (Φ w)).ne'
      have hexp : Real.exp (Φ w).2 ≠ 0 := (Real.exp_pos _).ne'
      rw [Real.exp_neg]; field_simp [hs, hexp]
    rwa [hval] at hder
  have hβ₁ : ∀ w, HasDerivAt (fun u ↦ β (u, w.2)) (-Real.cos (α w)) w.1 := fun w ↦ by
    let γ : ℝ → ℝ × ℝ := fun u ↦ Φ (u, w.2)
    let l : ℝ := -(Real.exp (Φ w).2 * Real.sin (Ω (Φ w)))
    have hγd : HasDerivAt γ (-l * q₂ (γ w.1), l * p₂ (γ w.1)) w.1 := by
      have h1 := (hΦ_fd w).comp_hasDerivAt w.1
        (HasDerivAt.prodMk (hasDerivAt_id w.1) (hasDerivAt_const w.1 w.2))
      change HasDerivAt γ ((L (Φ w)).symm (1, 0)) w.1 at h1
      have hvec : (L (Φ w)).symm (1, 0) = (-l * q₂ (γ w.1), l * p₂ (γ w.1)) := by
        simp only [L, asympEquiv_symm_apply, l, p₂, q₂, γ]
        have hs := (hsin_Ω_pos (Φ w)).ne'
        have hexp : Real.exp (Φ w).2 ≠ 0 := (Real.exp_pos _).ne'
        apply Prod.ext
        · field_simp [hs]; ring
        · rw [Real.exp_neg]; field_simp [hs, hexp]; ring
      rwa [hvec] at h1
    have hγc : ∀ᶠ u in 𝓝 w.1, s₂ (γ u) = s₂ (γ w.1) := Filter.Eventually.of_forall fun u ↦ by
      have h1 := congrArg Prod.snd (hSΦ (u, w.2))
      have h2 := congrArg Prod.snd (hSΦ (w.1, w.2))
      exact h1.trans h2.symm
    have hder := hθ₂_der γ w.1 l hγd hγc
    have hval : -l * g₂ (γ w.1) = -Real.cos (α w) := by
      dsimp only [l, g₂, γ, α]
      have hs := (hsin_Ω_pos (Φ w)).ne'
      have hexp : Real.exp (Φ w).2 ≠ 0 := (Real.exp_pos _).ne'
      rw [Real.exp_neg]; field_simp [hs, hexp]
    rwa [hval] at hder
  -- Compare hyperbolic area of K₀ = [0, 20] × [0, 1] against a covering square Q = [-R, R]².
  let K₀ : Set (ℝ × ℝ) := Icc (0 : ℝ) 20 ×ˢ Icc (0 : ℝ) 1
  have hK₀_comp : IsCompact K₀ := isCompact_Icc.prod isCompact_Icc
  obtain ⟨r₀, hr₀⟩ := (hK₀_comp.image hS_c1.continuous).isBounded.subset_closedBall (0 : ℝ × ℝ)
  let R : ℝ := max 1 r₀
  have hR_pos : 0 < R := lt_max_of_lt_left one_pos
  let Q : Set (ℝ × ℝ) := Icc (-R) R ×ˢ Icc (-R) R
  have hK₀_sub : K₀ ⊆ Φ '' Q := fun z hz ↦ by
    have hSz : S z ∈ Q := by
      have hmem := hr₀ (mem_image_of_mem S hz)
      rw [mem_closedBall_zero_iff, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs] at hmem
      have hle : max |(S z).1| |(S z).2| ≤ R := hmem.trans (le_max_right _ _)
      exact ⟨abs_le.mp ((le_max_left _ _).trans hle), abs_le.mp ((le_max_right _ _).trans hle)⟩
    exact ⟨S z, hSz, hΦS z⟩
  -- Upper bound via change of variables + Hazzidakis: ∫_{Φ '' Q} e^{-y} < 2π < 8.
  have hupper : ∫ p in Φ '' Q, Real.exp (-p.2) ∂volume < 8 := by
    have hcov := MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul
      (s := Q) ((volume : Measure ℝ).prod (volume : Measure ℝ))
      (measurableSet_Icc.prod measurableSet_Icc)
      (fun w _ ↦ (hΦ_fd w).hasFDerivWithinAt)
      (fun w₁ _ w₂ _ h ↦ by rw [← hSΦ w₁, ← hSΦ w₂, h])
      (fun p : ℝ × ℝ ↦ Real.exp (-p.2))
    rw [← Measure.volume_eq_prod] at hcov
    have hint_eq : (fun w : ℝ × ℝ ↦
        |LinearMap.det (((L (Φ w)).symm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ))| •
          Real.exp (-(Φ w).2)) = fun w ↦ Real.sin (β w - α w) := funext fun w ↦ by
      dsimp only [L]
      rw [det_asympEquiv_symm, hdiff (Φ w), smul_eq_mul,
        abs_of_pos (mul_pos (Real.exp_pos _) (hsin_Ω_pos (Φ w)))]
      have hexp : Real.exp (Φ w).2 * Real.exp (-(Φ w).2) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      calc Real.exp (Φ w).2 * Real.sin (Ω (Φ w)) * Real.exp (-(Φ w).2)
          = (Real.exp (Φ w).2 * Real.exp (-(Φ w).2)) * Real.sin (Ω (Φ w)) := by ring
        _ = Real.sin (Ω (Φ w)) := by rw [hexp, one_mul]
    have hsin_cont : Continuous (fun w : ℝ × ℝ ↦ Real.sin (β w - α w)) :=
      Real.continuous_sin.comp (hβ_cont.sub hα_cont)
    rw [hcov, hint_eq]
    dsimp only [Q]
    rw [setIntegral_Icc_prod_eq_iterated hsin_cont (by linarith) (by linarith)]
    have hlt := hazzidakis_area_lt_two_pi hα_cont hβ_cont
      (fun w ↦ by dsimp only [α, β]; rw [hdiff (Φ w)]; exact hΩ_mem (Φ w)) hα₂ hβ₁ (-R) R (-R) R
    linarith [Real.pi_lt_four]
  -- Lower bound on K₀ = [0, 20] × [0, 1]: ∫_{K₀} e^{-y} ≥ 10.
  have hlower : (10 : ℝ) ≤ ∫ p in Φ '' Q, Real.exp (-p.2) ∂volume := by
    have hmono : ∫ p in K₀, Real.exp (-p.2) ∂volume ≤ ∫ p in Φ '' Q, Real.exp (-p.2) ∂volume :=
      MeasureTheory.setIntegral_mono_set
        (hexp_cont.continuousOn.integrableOn_compact
          ((isCompact_Icc.prod isCompact_Icc).image hΦ_c1.continuous))
        (Filter.Eventually.of_forall fun p ↦ (Real.exp_pos (-p.2)).le)
        (Filter.Eventually.of_forall hK₀_sub)
    have hK₀_val : ∫ p in K₀, Real.exp (-p.2) ∂volume = 20 * (1 - Real.exp (-1)) := by
      dsimp only [K₀]
      rw [setIntegral_Icc_prod_eq_iterated hexp_cont (show (0 : ℝ) ≤ 20 by norm_num) zero_le_one]
      have hy : ∫ y in (0 : ℝ)..1, Real.exp (-y) = 1 - Real.exp (-1) := by
        have hd : ∀ y ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun t ↦ -Real.exp (-t)) (Real.exp (-y)) y :=
          fun y _ ↦ by
            have h1 := ((Real.hasDerivAt_exp (-y)).comp y (hasDerivAt_neg y)).fun_neg
            simpa [Function.comp_def] using h1
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
          ((Real.continuous_exp.comp continuous_neg).intervalIntegrable 0 1)]
        simp; ring
      simp only [hy, intervalIntegral.integral_const, smul_eq_mul]; ring
    have hexp_le : Real.exp (-1) ≤ (1 / 2 : ℝ) := by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)])
    linarith
  linarith

end UpperHalfSpace

end TauCeti

end
