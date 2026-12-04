/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearParabolicRegularity.TsoEstimate
public import TauCeti.Analysis.PDE.MaximumPrinciple.Parabolic.NonDivergence
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.InnerProductSpace.SquaredDistance

/-!
# Parabolic comparison barriers and positivity propagation

This file establishes the weak parabolic comparison principle in `(x, t)` order, the Gaussian
fundamental subsolution, forward positivity propagation, the Gaussian radius-expansion step, and
its straight-line ball-walking iteration for uniformly parabolic operators in non-divergence form.

## Main declarations

* `TauCeti.PDE.parabolic_comparison_compact`, `TauCeti.PDE.parabolic_comparison_closedBall`:
  weak parabolic comparison principle on compact space-time cylinders.
* `TauCeti.PDE.gaussianBarrier`,
  `TauCeti.PDE.deriv_sub_sum_mul_hessian_gaussianBarrier_le_zero`: Gaussian subsolution
  `L_A g ≤ 0` for `β = 1 / (4 * lam)` and `α = n * Lam / (2 * lam)`.
* `TauCeti.PDE.forward_positivity_propagation`: explicit polynomial-exponential barrier carrying
  positivity on `closedBall c R × {t₁}` forward to `closedBall c (R / 2) × Icc t₁ t₂`.
* `TauCeti.PDE.radius_expansion_step`: Gaussian barrier expanding positivity from
  `closedBall c r × {t₁}` to `closedBall c ((3 / 2) * r) × {t₁ + 4 * θ * r²}` inside
  `closedBall c (2 * r)`.
* `TauCeti.PDE.ball_walk_propagation`: straight-line multi-step propagation of positivity balls
  inside any convex domain.
-/

@[expose] public section

noncomputable section

open Function Matrix MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal RealInnerProductSpace

namespace TauCeti.PDE

variable {n : ℕ}

/-! ### Uniformly parabolic matrix entry and trace bounds -/

section MatrixBounds

/-- Diagonal entries of a `(lam, Lam)`-uniformly parabolic matrix are at most `Lam`. -/
theorem IsUniformlyParabolicMatrix.diag_le {lam Lam : ℝ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsUniformlyParabolicMatrix lam Lam A) (i : Fin n) : A i i ≤ Lam := by
  obtain ⟨-, -, -, hquad⟩ := isUniformlyParabolicMatrix_iff.mp hA
  have hup := (hquad (EuclideanSpace.single i 1)).2
  have hnorm : ‖(EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin n))‖ = 1 :=
    EuclideanSpace.orthonormal_single.1 i
  have hsum : ∑ r, ∑ c, A r c * (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin n)) r *
      (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin n)) c = A i i := by
    simp [PiLp.single_apply]
  rw [hnorm, one_pow, mul_one, hsum] at hup
  exact hup

/-- The trace of a `(lam, Lam)`-uniformly parabolic `n × n` matrix is at most `n * Lam`. -/
theorem IsUniformlyParabolicMatrix.trace_le {lam Lam : ℝ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsUniformlyParabolicMatrix lam Lam A) : A.trace ≤ (n : ℝ) * Lam := by
  calc A.trace = ∑ i : Fin n, A i i := rfl
    _ ≤ ∑ _i : Fin n, Lam := Finset.sum_le_sum fun i _ ↦ hA.diag_le i
    _ = (n : ℝ) * Lam := by simp

/-- Every entry of a `(lam, Lam)`-uniformly parabolic matrix satisfies `|A i j| ≤ Lam`. -/
theorem IsUniformlyParabolicMatrix.abs_entry_le {lam Lam : ℝ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsUniformlyParabolicMatrix lam Lam A) (i j : Fin n) : |A i j| ≤ Lam := by
  obtain ⟨hlam, -, hsymm, hquad⟩ := isUniformlyParabolicMatrix_iff.mp hA
  have hdiag_nn : ∀ k, 0 ≤ A k k := fun k ↦ by
    have hlow := (hquad (EuclideanSpace.single k 1)).1
    have hnorm : ‖(EuclideanSpace.single k (1 : ℝ) : EuclideanSpace ℝ (Fin n))‖ = 1 :=
      EuclideanSpace.orthonormal_single.1 k
    have hsum : ∑ r, ∑ c, A r c * (EuclideanSpace.single k (1 : ℝ) : EuclideanSpace ℝ (Fin n)) r *
        (EuclideanSpace.single k (1 : ℝ) : EuclideanSpace ℝ (Fin n)) c = A k k := by
      simp [PiLp.single_apply]
    rw [hnorm, one_pow, mul_one, hsum] at hlow
    linarith
  rcases eq_or_ne i j with rfl | hij
  · rw [abs_of_nonneg (hdiag_nn i)]
    exact hA.diag_le i
  · have hsymm_ij : A j i = A i j := congrFun (congrFun hsymm i) j
    let ei : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i 1
    let ej : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single j 1
    have hni : ‖ei‖ = 1 := EuclideanSpace.orthonormal_single.1 i
    have hnj : ‖ej‖ = 1 := EuclideanSpace.orthonormal_single.1 j
    have hinner : ⟪ei, ej⟫ = 0 := by
      simp [ei, ej, EuclideanSpace.inner_single_right, hij]
    have hnorm_add : ‖ei + ej‖ ^ 2 = 2 := by
      rw [norm_add_sq_real, hinner, hni, hnj]; norm_num
    have hnorm_sub : ‖ei - ej‖ ^ 2 = 2 := by
      rw [norm_sub_sq_real, hinner, hni, hnj]; norm_num
    have hsum_add : ∑ r, ∑ c, A r c * (ei + ej) r * (ei + ej) c =
        A i i + 2 * A i j + A j j := by
      have h1 : ∀ r c, A r c * (ei + ej) r * (ei + ej) c =
          A r c * ei r * ei c + A r c * ei r * ej c +
            A r c * ej r * ei c + A r c * ej r * ej c := fun r c ↦ by
        simp only [PiLp.add_apply]; ring
      simp_rw [h1, Finset.sum_add_distrib]
      simp only [ei, ej, PiLp.single_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hsymm_ij]
      ring
    have hsum_sub : ∑ r, ∑ c, A r c * (ei - ej) r * (ei - ej) c =
        A i i - 2 * A i j + A j j := by
      have h1 : ∀ r c, A r c * (ei - ej) r * (ei - ej) c =
          A r c * ei r * ei c - A r c * ei r * ej c -
            A r c * ej r * ei c + A r c * ej r * ej c := fun r c ↦ by
        simp only [PiLp.sub_apply]; ring
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      simp only [ei, ej, PiLp.single_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hsymm_ij]
      ring
    have hup_add := (hquad (ei + ej)).2
    have hup_sub := (hquad (ei - ej)).2
    rw [hsum_add, hnorm_add] at hup_add
    rw [hsum_sub, hnorm_sub] at hup_sub
    exact abs_le.mpr ⟨by linarith [hdiag_nn i, hdiag_nn j], by linarith [hdiag_nn i, hdiag_nn j]⟩

/-- Quadratic form identity relating `∑ a_{ij} ξ_i ξ_j` to `A.toQuadraticForm' ξ`. -/
theorem sum_mul_eq_toQuadraticForm' (A : Matrix (Fin n) (Fin n) ℝ)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    ∑ i, ∑ j, A i j * ξ i * ξ j = A.toQuadraticForm' ξ := by
  rw [Matrix.toQuadraticForm'_apply]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

end MatrixBounds

/-! ### Hessian linearity helpers -/

section HessianHelpers

/-- Hessian of an affine rescaling `y ↦ a * f y + b` equals `a` times the Hessian of `f`. -/
theorem hessianMatrix_const_mul_add {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {a b : ℝ} (hf : ContDiffAt ℝ 2 f x) (i j : Fin n) :
    hessianMatrix (fun y ↦ a * f y + b) x i j = a * hessianMatrix f x i j := by
  have h1 : fderiv ℝ (fun y ↦ a * f y + b) =ᶠ[𝓝 x] fun y ↦ a • fderiv ℝ f y := by
    filter_upwards [hf.eventually (by decide)] with y hy
    have hd := ((hy.differentiableAt (by decide)).hasFDerivAt.const_mul a).add_const b
    exact hd.fderiv
  have hfd_at : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero
  have h2 : fderiv ℝ (fderiv ℝ (fun y ↦ a * f y + b)) x =
      a • fderiv ℝ (fderiv ℝ f) x := by
    rw [h1.fderiv_eq]
    exact (hfd_at.hasFDerivAt.const_smul a).fderiv
  simp only [hessianMatrix_apply, h2, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]

/-- Hessian of a difference `y ↦ f y - g y` is the difference of Hessians. -/
theorem lsu_hessMat_sub {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x)
    (i j : Fin n) :
    hessianMatrix (fun y ↦ f y - g y) x i j =
      hessianMatrix f x i j - hessianMatrix g x i j := by
  have h1 : fderiv ℝ (fun y ↦ f y - g y) =ᶠ[𝓝 x]
      fun y ↦ fderiv ℝ f y - fderiv ℝ g y := by
    filter_upwards [hf.eventually (by decide), hg.eventually (by decide)] with y hyf hyg
    exact ((hyf.differentiableAt (by decide)).hasFDerivAt.sub
      (hyg.differentiableAt (by decide)).hasFDerivAt).fderiv
  have h2 : fderiv ℝ (fderiv ℝ (fun y ↦ f y - g y)) x =
      fderiv ℝ (fderiv ℝ f) x - fderiv ℝ (fderiv ℝ g) x := by
    rw [h1.fderiv_eq]
    exact (((hf.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero).hasFDerivAt.sub
      (((hg.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero).hasFDerivAt)).fderiv
  simp only [hessianMatrix_apply, h2, FunLike.coe_sub, Pi.sub_apply]

end HessianHelpers

/-! ### Weak parabolic comparison principle in `(x, t)` order -/

section ComparisonPrinciple

/-- Weak parabolic maximum principle on `K ×ˢ Icc t₀ t₁` in `(x, t)` argument order. -/
theorem parabolic_max_principle_compact
    {K : Set (EuclideanSpace ℝ (Fin n))} {t₀ t₁ m : ℝ}
    {a : EuclideanSpace ℝ (Fin n) → ℝ → Matrix (Fin n) (Fin n) ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hK : IsCompact K) (_ht : t₀ ≤ t₁)
    (ha : ∀ x ∈ interior K, ∀ t ∈ Ioo t₀ t₁, ∀ ξ : EuclideanSpace ℝ (Fin n),
      0 ≤ (a x t).toQuadraticForm' ξ)
    (hcont : ContinuousOn (uncurry u) (K ×ˢ Icc t₀ t₁))
    (hcd : ∀ x ∈ interior K, ∀ t ∈ Ioo t₀ t₁, ContDiffAt ℝ 2 (fun y ↦ u y t) x)
    (hdiff : ∀ x ∈ interior K, ∀ t ∈ Ioo t₀ t₁, DifferentiableAt ℝ (u x) t)
    (hsub : ∀ x ∈ interior K, ∀ t ∈ Ioo t₀ t₁,
      deriv (u x) t - ∑ i, ∑ j, a x t i j * hessianMatrix (fun y ↦ u y t) x i j ≤ 0)
    (hbot : ∀ x ∈ K, u x t₀ ≤ m)
    (hlat : ∀ x ∈ frontier K, ∀ t ∈ Icc t₀ t₁, u x t ≤ m) :
    ∀ x ∈ K, ∀ t ∈ Icc t₀ t₁, u x t ≤ m := by
  let T : ℝ := t₁ - t₀
  let v : ℝ → EuclideanSpace ℝ (Fin n) → ℝ := fun s x ↦ u x (t₀ + s)
  let a' : ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ := fun s x ↦ a x (t₀ + s)
  have hmaps : MapsTo (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ (p.2, t₀ + p.1))
      (Icc 0 T ×ˢ K) (K ×ˢ Icc t₀ t₁) := by
    rintro ⟨s, x⟩ ⟨⟨hs0, hsT⟩, hx⟩
    exact ⟨hx, by linarith, by linarith [show T = t₁ - t₀ from rfl]⟩
  have hv_cont : ContinuousOn (uncurry v) (Icc 0 T ×ˢ K) := by
    have heq : uncurry v = uncurry u ∘ fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ (p.2, t₀ + p.1) := rfl
    rw [heq]
    exact hcont.comp
      (continuous_snd.prodMk (continuous_const.add continuous_fst)).continuousOn hmaps
  have hmem_ioo : ∀ {s}, s ∈ Ioo 0 T → t₀ + s ∈ Ioo t₀ t₁ := fun {s} hs ↦
    ⟨by linarith [hs.1], by linarith [hs.2, show T = t₁ - t₀ from rfl]⟩
  have hmem_icc : ∀ {s}, s ∈ Icc 0 T → t₀ + s ∈ Icc t₀ t₁ := fun {s} hs ↦
    ⟨by linarith [hs.1], by linarith [hs.2, show T = t₁ - t₀ from rfl]⟩
  have hderiv_v : ∀ x ∈ interior K, ∀ s ∈ Ioo 0 T,
      HasDerivAt (fun r ↦ v r x) (deriv (u x) (t₀ + s)) s := fun x hx s hs ↦ by
    have hshift : HasDerivAt (fun r : ℝ ↦ t₀ + r) 1 s := by
      simpa using (hasDerivAt_id s).const_add t₀
    have hcomp := (hdiff x hx (t₀ + s) (hmem_ioo hs)).hasDerivAt.comp s hshift
    simpa [v, Function.comp_def, mul_one] using hcomp
  have hv_le := le_of_deriv_le_sum_mul_fderiv_fderiv_add_fderiv_le_parabolicBoundary
    (K := K) (T := T) (a := a') (b := fun _ _ ↦ 0) (u := v) (m := m)
    hK (fun s hs x hx ξ ↦ ha x hx (t₀ + s) (hmem_ioo hs) ξ) hv_cont
    (fun s hs x hx ↦ hcd x hx (t₀ + s) (hmem_ioo hs))
    (fun s hs x hx ↦ (hderiv_v x hx s hs).differentiableAt)
    (fun s hs x hx ↦ by
      rw [(hderiv_v x hx s hs).deriv]
      have hsub' := hsub x hx (t₀ + s) (hmem_ioo hs)
      simp only [hessianMatrix_apply] at hsub'
      simpa [a', v] using sub_nonpos.mp hsub')
    (fun x hx ↦ by simpa [v] using hbot x hx)
    (fun s hs x hx ↦ hlat x hx (t₀ + s) (hmem_icc hs))
  intro x hx t ht_mem
  have hs_mem : t - t₀ ∈ Icc 0 T := ⟨by linarith [ht_mem.1], by linarith [ht_mem.2]⟩
  have hres := hv_le hs_mem hx
  simpa [v] using hres

/-- Weak parabolic comparison principle on any compact cylinder `K ×ˢ Icc t₀ t₁`: if `L w ≤ L u`
in the open cylinder and `w ≤ u` on the parabolic boundary, then `w ≤ u` everywhere. -/
theorem parabolic_comparison_compact
    {K : Set (EuclideanSpace ℝ (Fin n))} {t₀ t₁ : ℝ}
    {a : EuclideanSpace ℝ (Fin n) → ℝ → Matrix (Fin n) (Fin n) ℝ}
    {u w : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hK : IsCompact K) (ht : t₀ ≤ t₁)
    (ha : ∀ x ∈ interior K, ∀ t ∈ Ioo t₀ t₁, ∀ ξ : EuclideanSpace ℝ (Fin n),
      0 ≤ (a x t).toQuadraticForm' ξ)
    (hu_cont : ContinuousOn (uncurry u) (K ×ˢ Icc t₀ t₁))
    (hw_cont : ContinuousOn (uncurry w) (K ×ˢ Icc t₀ t₁))
    (hu_cd : ∀ x ∈ interior K, ∀ t ∈ Ioo t₀ t₁, ContDiffAt ℝ 2 (fun y ↦ u y t) x)
    (hw_cd : ∀ x ∈ interior K, ∀ t ∈ Ioo t₀ t₁, ContDiffAt ℝ 2 (fun y ↦ w y t) x)
    (hu_diff : ∀ x ∈ interior K, ∀ t ∈ Ioo t₀ t₁, DifferentiableAt ℝ (u x) t)
    (hw_diff : ∀ x ∈ interior K, ∀ t ∈ Ioo t₀ t₁, DifferentiableAt ℝ (w x) t)
    (hdiff_op : ∀ x ∈ interior K, ∀ t ∈ Ioo t₀ t₁,
      deriv (w x) t - ∑ i, ∑ j, a x t i j * hessianMatrix (fun y ↦ w y t) x i j ≤
        deriv (u x) t - ∑ i, ∑ j, a x t i j * hessianMatrix (fun y ↦ u y t) x i j)
    (hbot : ∀ x ∈ K, w x t₀ ≤ u x t₀)
    (hlat : ∀ x ∈ frontier K, ∀ t ∈ Icc t₀ t₁, w x t ≤ u x t) :
    ∀ x ∈ K, ∀ t ∈ Icc t₀ t₁, w x t ≤ u x t := by
  let d : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun x t ↦ w x t - u x t
  have hd_cont : ContinuousOn (uncurry d) (K ×ˢ Icc t₀ t₁) := hw_cont.sub hu_cont
  have hd_le := parabolic_max_principle_compact hK ht ha hd_cont
    (fun x hx t ht' ↦ (hw_cd x hx t ht').sub (hu_cd x hx t ht'))
    (fun x hx t ht' ↦ (hw_diff x hx t ht').sub (hu_diff x hx t ht'))
    (fun x hx t ht' ↦ by
      have hdt : deriv (d x) t = deriv (w x) t - deriv (u x) t :=
        ((hw_diff x hx t ht').hasDerivAt.fun_sub (hu_diff x hx t ht').hasDerivAt).deriv
      have hhess : ∀ i j, hessianMatrix (fun y ↦ d y t) x i j =
          hessianMatrix (fun y ↦ w y t) x i j - hessianMatrix (fun y ↦ u y t) x i j :=
        fun i j ↦ lsu_hessMat_sub (hw_cd x hx t ht') (hu_cd x hx t ht') i j
      have hsum : ∑ i, ∑ j, a x t i j * hessianMatrix (fun y ↦ d y t) x i j =
          (∑ i, ∑ j, a x t i j * hessianMatrix (fun y ↦ w y t) x i j) -
            (∑ i, ∑ j, a x t i j * hessianMatrix (fun y ↦ u y t) x i j) := by
        simp_rw [hhess, mul_sub, Finset.sum_sub_distrib]
      rw [hdt, hsum]
      linarith [hdiff_op x hx t ht'])
    (fun x hx ↦ sub_nonpos.mpr (hbot x hx))
    (fun x hx t ht' ↦ sub_nonpos.mpr (hlat x hx t ht'))
  intro x hx t ht'
  exact sub_nonpos.mp (hd_le x hx t ht')

/-- Weak parabolic comparison principle specialized to `closedBall c R ×ˢ Icc t₀ t₁`. -/
theorem parabolic_comparison_closedBall
    {c : EuclideanSpace ℝ (Fin n)} {R t₀ t₁ lam Lam : ℝ}
    {a : EuclideanSpace ℝ (Fin n) → ℝ → Matrix (Fin n) (Fin n) ℝ}
    {u w : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hR : 0 < R) (ht : t₀ ≤ t₁)
    (ha : ∀ x ∈ ball c R, ∀ t ∈ Ioo t₀ t₁, IsUniformlyParabolicMatrix lam Lam (a x t))
    (hu_cont : ContinuousOn (uncurry u) (closedBall c R ×ˢ Icc t₀ t₁))
    (hw_cont : ContinuousOn (uncurry w) (closedBall c R ×ˢ Icc t₀ t₁))
    (hu_cd : ∀ x ∈ ball c R, ∀ t ∈ Ioo t₀ t₁, ContDiffAt ℝ 2 (fun y ↦ u y t) x)
    (hw_cd : ∀ x ∈ ball c R, ∀ t ∈ Ioo t₀ t₁, ContDiffAt ℝ 2 (fun y ↦ w y t) x)
    (hu_diff : ∀ x ∈ ball c R, ∀ t ∈ Ioo t₀ t₁, DifferentiableAt ℝ (u x) t)
    (hw_diff : ∀ x ∈ ball c R, ∀ t ∈ Ioo t₀ t₁, DifferentiableAt ℝ (w x) t)
    (hdiff_op : ∀ x ∈ ball c R, ∀ t ∈ Ioo t₀ t₁,
      deriv (w x) t - ∑ i, ∑ j, a x t i j * hessianMatrix (fun y ↦ w y t) x i j ≤
        deriv (u x) t - ∑ i, ∑ j, a x t i j * hessianMatrix (fun y ↦ u y t) x i j)
    (hbot : ∀ x ∈ closedBall c R, w x t₀ ≤ u x t₀)
    (hlat : ∀ x ∈ sphere c R, ∀ t ∈ Icc t₀ t₁, w x t ≤ u x t) :
    ∀ x ∈ closedBall c R, ∀ t ∈ Icc t₀ t₁, w x t ≤ u x t := by
  have hint : interior (closedBall c R) = ball c R := interior_closedBall c hR.ne'
  have hfr : frontier (closedBall c R) = sphere c R := frontier_closedBall c hR.ne'
  refine parabolic_comparison_compact (isCompact_closedBall c R) ht
    (fun x hx t ht' ξ ↦ ?_) hu_cont hw_cont
    (fun x hx t ht' ↦ hu_cd x (hint ▸ hx) t ht')
    (fun x hx t ht' ↦ hw_cd x (hint ▸ hx) t ht')
    (fun x hx t ht' ↦ hu_diff x (hint ▸ hx) t ht')
    (fun x hx t ht' ↦ hw_diff x (hint ▸ hx) t ht')
    (fun x hx t ht' ↦ hdiff_op x (hint ▸ hx) t ht')
    hbot (fun x hx t ht' ↦ hlat x (hfr ▸ hx) t ht')
  obtain ⟨hlam, -, -, hquad⟩ := isUniformlyParabolicMatrix_iff.mp (ha x (hint ▸ hx) t ht')
  rw [← sum_mul_eq_toQuadraticForm']
  exact le_trans (mul_nonneg hlam.le (sq_nonneg ‖ξ‖)) (hquad ξ).1

end ComparisonPrinciple

/-! ### Gaussian fundamental subsolution -/

section GaussianBarrier

/-- The shifted Gaussian barrier `(t - t_s)^(-α) * exp (-β * ‖x - c‖² / (t - t_s))`. -/
def gaussianBarrier (α β : ℝ) (c : EuclideanSpace ℝ (Fin n)) (t_s : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) : ℝ :=
  (t - t_s) ^ (-α) * Real.exp (-β * ‖x - c‖ ^ 2 / (t - t_s))

theorem gaussianBarrier_def (α β : ℝ) (c : EuclideanSpace ℝ (Fin n)) (t_s : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    gaussianBarrier α β c t_s x t =
      (t - t_s) ^ (-α) * Real.exp (-β * ‖x - c‖ ^ 2 / (t - t_s)) := rfl

theorem gaussianBarrier_pos {α β t_s t : ℝ} {c x : EuclideanSpace ℝ (Fin n)} (ht : t_s < t) :
    0 < gaussianBarrier α β c t_s x t :=
  mul_pos (Real.rpow_pos_of_pos (sub_pos.mpr ht) _) (Real.exp_pos _)

theorem contDiffOn_gaussianBarrier (α β : ℝ) (c : EuclideanSpace ℝ (Fin n)) (t_s : ℝ) :
    ContDiffOn ℝ 2 (uncurry (gaussianBarrier α β c t_s)) (univ ×ˢ Ioi t_s) := by
  intro z hz
  have ht : 0 < z.2 - t_s := sub_pos.mpr hz.2
  have hτ : ContDiffAt ℝ 2 (fun w : EuclideanSpace ℝ (Fin n) × ℝ ↦ w.2 - t_s) z :=
    contDiffAt_snd.sub contDiffAt_const
  have h1 : ContDiffAt ℝ 2 (fun w : EuclideanSpace ℝ (Fin n) × ℝ ↦ (w.2 - t_s) ^ (-α)) z :=
    hτ.rpow_const_of_ne ht.ne'
  have hnorm : ContDiffAt ℝ 2 (fun w : EuclideanSpace ℝ (Fin n) × ℝ ↦ ‖w.1 - c‖ ^ 2) z :=
    (contDiffAt_fst.sub contDiffAt_const).norm_sq ℝ
  have h2 : ContDiffAt ℝ 2
      (fun w : EuclideanSpace ℝ (Fin n) × ℝ ↦ Real.exp (-β * ‖w.1 - c‖ ^ 2 / (w.2 - t_s))) z :=
    ((contDiffAt_const.mul hnorm).div hτ ht.ne').exp
  exact (h1.mul h2).contDiffWithinAt

theorem contDiffAt_gaussianBarrier_space {α β t_s t : ℝ} {c x : EuclideanSpace ℝ (Fin n)}
    (ht : t_s < t) : ContDiffAt ℝ 2 (fun y ↦ gaussianBarrier α β c t_s y t) x := by
  have h1 := (contDiffOn_gaussianBarrier α β c t_s).contDiffAt
    ((isOpen_univ.prod isOpen_Ioi).mem_nhds (show (x, t) ∈ univ ×ˢ Ioi t_s from ⟨trivial, ht⟩))
  have heq : (fun y ↦ gaussianBarrier α β c t_s y t) =
      uncurry (gaussianBarrier α β c t_s) ∘ fun y ↦ (y, t) := rfl
  rw [heq]
  exact h1.comp x (contDiffAt_id.prodMk contDiffAt_const)

/-- Time derivative of the shifted Gaussian barrier. -/
theorem hasDerivAt_gaussianBarrier {α β t_s t : ℝ} {c x : EuclideanSpace ℝ (Fin n)}
    (ht : t_s < t) :
    HasDerivAt (gaussianBarrier α β c t_s x)
      ((-α / (t - t_s) + β * ‖x - c‖ ^ 2 / (t - t_s) ^ 2) *
        gaussianBarrier α β c t_s x t) t := by
  set τ := t - t_s
  have hτ : 0 < τ := sub_pos.mpr ht
  have hτ' : HasDerivAt (fun s : ℝ ↦ s - t_s) 1 t := by
    simpa using (hasDerivAt_id t).sub_const t_s
  have h1 : HasDerivAt (fun s : ℝ ↦ (s - t_s) ^ (-α)) ((-α) * τ ^ (-α - 1)) t := by
    have h := hτ'.rpow_const (p := -α) (Or.inl hτ.ne')
    simpa [τ] using h
  have harg : HasDerivAt (fun s : ℝ ↦ -β * ‖x - c‖ ^ 2 / (s - t_s))
      (β * ‖x - c‖ ^ 2 / τ ^ 2) t := by
    have hq := (hasDerivAt_const t (-β * ‖x - c‖ ^ 2)).fun_div hτ' hτ.ne'
    convert hq using 1
    ring
  have h2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-β * ‖x - c‖ ^ 2 / (s - t_s)))
      (Real.exp (-β * ‖x - c‖ ^ 2 / τ) * (β * ‖x - c‖ ^ 2 / τ ^ 2)) t :=
    harg.exp
  have hprod := h1.fun_mul h2
  refine hprod.congr_deriv ?_
  have hrpow : τ ^ (-α - 1) = τ ^ (-α) / τ := by
    rw [Real.rpow_sub hτ, Real.rpow_one]
  rw [hrpow, gaussianBarrier]
  field_simp [hτ.ne']
  ring

/-- Spatial Hessian entries of the shifted Gaussian barrier. -/
theorem hessianMatrix_gaussianBarrier {α β t_s t : ℝ} {c x : EuclideanSpace ℝ (Fin n)}
    (_ht : t_s < t) (i j : Fin n) :
    hessianMatrix (fun y ↦ gaussianBarrier α β c t_s y t) x i j =
      (4 * (β / (t - t_s)) ^ 2 * (x - c) i * (x - c) j -
        2 * (β / (t - t_s)) * if i = j then 1 else 0) * gaussianBarrier α β c t_s x t := by
  set τ := t - t_s
  set a₀ := β / τ
  have hfn : (fun y ↦ gaussianBarrier α β c t_s y t) =
      (τ ^ (-α)) • fun y ↦ Real.exp (-a₀ * ‖y - c‖ ^ 2) := by
    ext y
    simp only [gaussianBarrier, Pi.smul_apply, smul_eq_mul, τ, a₀]
    congr 2; ring
  rw [hessianMatrix_apply, hfn, fderiv_fderiv_const_smul]
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  rw [fderiv_fderiv_exp_neg_mul_norm_sub_sq_apply]
  have hinner_v : ∀ k : Fin n, ⟪x - c, EuclideanSpace.single k (1 : ℝ)⟫ = (x - c) k := fun k ↦ by
    simp [EuclideanSpace.inner_single_right]
  have hinner_e : ⟪(EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin n)),
      EuclideanSpace.single j (1 : ℝ)⟫ = if i = j then 1 else 0 := by
    simp [EuclideanSpace.inner_single_right, PiLp.single_apply, eq_comm]
  rw [hinner_v i, hinner_v j, hinner_e, gaussianBarrier]
  have hexp : -a₀ * ‖x - c‖ ^ 2 = -β * ‖x - c‖ ^ 2 / τ := by dsimp only [a₀]; ring
  rw [hexp]
  ring

/-- With `β = 1 / (4 * lam)` and `α = n * Lam / (2 * lam)`, the shifted Gaussian barrier is a
subsolution (`L_A g ≤ 0`) of every `(lam, Lam)`-uniformly parabolic operator on `t > t_s`. -/
theorem deriv_sub_sum_mul_hessian_gaussianBarrier_le_zero
    {lam Lam t_s t : ℝ} {c x : EuclideanSpace ℝ (Fin n)} {A : Matrix (Fin n) (Fin n) ℝ}
    (hlam : 0 < lam) (ht : t_s < t) (hA : IsUniformlyParabolicMatrix lam Lam A) :
    let β := 1 / (4 * lam)
    let α := (n : ℝ) * Lam / (2 * lam)
    deriv (gaussianBarrier α β c t_s x) t -
      ∑ i, ∑ j, A i j * hessianMatrix (fun y ↦ gaussianBarrier α β c t_s y t) x i j ≤ 0 := by
  intro β α
  set τ := t - t_s
  have hτ : 0 < τ := sub_pos.mpr ht
  set g := gaussianBarrier α β c t_s x t
  have hg_pos : 0 < g := gaussianBarrier_pos ht
  rw [(hasDerivAt_gaussianBarrier ht).deriv]
  have hsum : ∑ i, ∑ j, A i j * hessianMatrix (fun y ↦ gaussianBarrier α β c t_s y t) x i j =
      (4 * (β / τ) ^ 2 * (∑ i, ∑ j, A i j * (x - c) i * (x - c) j) -
        2 * (β / τ) * A.trace) * g := by
    have hterm : ∀ i j, A i j * hessianMatrix (fun y ↦ gaussianBarrier α β c t_s y t) x i j =
        4 * (β / τ) ^ 2 * g * (A i j * (x - c) i * (x - c) j) -
          2 * (β / τ) * g * (A i j * if i = j then 1 else 0) := fun i j ↦ by
      rw [hessianMatrix_gaussianBarrier ht i j]
      ring
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hdiag : ∑ i : Fin n, ∑ j : Fin n, A i j * (if i = j then (1 : ℝ) else 0) = A.trace := by
      simp [Matrix.trace, Matrix.diag]
    rw [hdiag]
    ring
  rw [hsum]
  obtain ⟨-, -, -, hquad⟩ := isUniformlyParabolicMatrix_iff.mp hA
  have hq : lam * ‖x - c‖ ^ 2 ≤ ∑ i, ∑ j, A i j * (x - c) i * (x - c) j := (hquad (x - c)).1
  have htr : A.trace ≤ (n : ℝ) * Lam := hA.trace_le
  have h1 : 4 * (β / τ) ^ 2 * (lam * ‖x - c‖ ^ 2) ≤
      4 * (β / τ) ^ 2 * (∑ i, ∑ j, A i j * (x - c) i * (x - c) j) :=
    mul_le_mul_of_nonneg_left hq (by positivity)
  have h2 : 2 * (β / τ) * A.trace ≤ 2 * (β / τ) * ((n : ℝ) * Lam) :=
    mul_le_mul_of_nonneg_left htr (by positivity)
  have hcoef : (-α / τ + β * ‖x - c‖ ^ 2 / τ ^ 2) -
      (4 * (β / τ) ^ 2 * (lam * ‖x - c‖ ^ 2) - 2 * (β / τ) * ((n : ℝ) * Lam)) = 0 := by
    dsimp only [α, β]
    field_simp [hlam.ne', hτ.ne']
    ring
  nlinarith [hg_pos]

end GaussianBarrier

/-! ### Elementary exponential-power decay lemmas -/

section ExpDecay

/-- Elementary bound `t^(-p) * exp(-c / t) ≤ (3^m * m!) / c^m` for `0 < t ≤ 3`, `0 < c`,
`0 ≤ p`, and `m = ⌈p⌉₊ + 1`. -/
theorem rpow_neg_mul_exp_neg_div_le_on_Ioc {p c t : ℝ} (hp : 0 ≤ p) (hc : 0 < c)
    (ht0 : 0 < t) (ht3 : t ≤ 3) :
    let m := ⌈p⌉₊ + 1
    t ^ (-p) * Real.exp (-c / t) ≤
      (3 : ℝ) ^ m * (m.factorial : ℝ) / c ^ m := by
  intro m
  have hm_ge : p ≤ (m : ℝ) := (Nat.le_ceil p).trans (by exact_mod_cast Nat.le_succ ⌈p⌉₊)
  have ht3_div : t / 3 ≤ 1 := (div_le_one (by norm_num)).mpr ht3
  have hpow1 : (t / 3) ^ (-p) ≤ (t / 3) ^ (-(m : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_ge (by positivity) ht3_div (by linarith)
  have hpow2 : t ^ (-p) ≤ (3 : ℝ) ^ m / t ^ m := by
    have hsplit : t ^ (-p) = (3 : ℝ) ^ (-p) * (t / 3) ^ (-p) := by
      rw [Real.div_rpow ht0.le (by norm_num : (0 : ℝ) ≤ 3), mul_div_cancel₀ _ (by positivity)]
    have h3le : (3 : ℝ) ^ (-p) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
    have htm : (t / 3) ^ (-(m : ℝ)) = (3 : ℝ) ^ m / t ^ m := by
      rw [Real.rpow_neg (by positivity), Real.rpow_natCast, div_pow, inv_div]
    calc t ^ (-p) = (3 : ℝ) ^ (-p) * (t / 3) ^ (-p) := hsplit
      _ ≤ 1 * (t / 3) ^ (-(m : ℝ)) :=
          mul_le_mul h3le hpow1 (by positivity) zero_le_one
      _ = (3 : ℝ) ^ m / t ^ m := by rw [one_mul, htm]
  have hexp : Real.exp (-c / t) ≤ (m.factorial : ℝ) * t ^ m / c ^ m := by
    have hfact := Real.pow_div_factorial_le_exp (c / t) (div_nonneg hc.le ht0.le) m
    have hpos : (0 : ℝ) < (c / t) ^ m / (m.factorial : ℝ) := by positivity
    have hinv : Real.exp (-c / t) = (Real.exp (c / t))⁻¹ := by
      rw [← Real.exp_neg]; congr 1; ring
    rw [hinv]
    calc (Real.exp (c / t))⁻¹ ≤ ((c / t) ^ m / (m.factorial : ℝ))⁻¹ :=
          inv_anti₀ hpos hfact
      _ = (m.factorial : ℝ) * t ^ m / c ^ m := by
          rw [inv_div, div_pow, div_div_eq_mul_div, mul_comm]
  calc t ^ (-p) * Real.exp (-c / t)
      ≤ ((3 : ℝ) ^ m / t ^ m) * ((m.factorial : ℝ) * t ^ m / c ^ m) :=
        mul_le_mul hpow2 hexp (Real.exp_pos _).le (by positivity)
    _ = (3 : ℝ) ^ m * (m.factorial : ℝ) / c ^ m := by
        field_simp [ht0.ne', hc.ne']

/-- As `t → 0⁺`, `t^(-p) * exp(-c / t) → 0` for `p ≥ 0` and `c > 0`. -/
theorem tendsto_rpow_neg_mul_exp_neg_div_zero {p c : ℝ} (_hp : 0 ≤ p) (hc : 0 < c) :
    Filter.Tendsto (fun t : ℝ ↦ t ^ (-p) * Real.exp (-c / t)) (𝓝[>] 0) (𝓝 0) := by
  let m := ⌈p⌉₊ + 1
  have hm_ge : p ≤ (m : ℝ) := (Nat.le_ceil p).trans (by exact_mod_cast Nat.le_succ ⌈p⌉₊)
  have hbound : ∀ t ∈ Ioo (0 : ℝ) 1,
      t ^ (-p) * Real.exp (-c / t) ≤ ((m + 1).factorial : ℝ) / c ^ (m + 1) * t := by
    intro t ⟨ht0, ht1⟩
    have h1 : t ^ (-p) ≤ t ^ (-(m : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_ge ht0 ht1.le (by linarith)
    have h1' : t ^ (-(m : ℝ)) = (t ^ m)⁻¹ := by
      rw [Real.rpow_neg ht0.le, Real.rpow_natCast]
    have hfact := Real.pow_div_factorial_le_exp (c / t) (div_nonneg hc.le ht0.le) (m + 1)
    have hpos : (0 : ℝ) < (c / t) ^ (m + 1) / ((m + 1).factorial : ℝ) := by positivity
    have hexp : Real.exp (-c / t) ≤ ((m + 1).factorial : ℝ) * t ^ (m + 1) / c ^ (m + 1) := by
      have hinv : Real.exp (-c / t) = (Real.exp (c / t))⁻¹ := by
        rw [← Real.exp_neg]; congr 1; ring
      rw [hinv]
      calc (Real.exp (c / t))⁻¹ ≤ ((c / t) ^ (m + 1) / ((m + 1).factorial : ℝ))⁻¹ :=
            inv_anti₀ hpos hfact
        _ = ((m + 1).factorial : ℝ) * t ^ (m + 1) / c ^ (m + 1) := by
            rw [inv_div, div_pow, div_div_eq_mul_div, mul_comm]
    have htm_cancel : (t ^ m)⁻¹ * t ^ (m + 1) = t := by
      rw [pow_succ t m, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero m ht0.ne'), one_mul]
    calc t ^ (-p) * Real.exp (-c / t)
        ≤ (t ^ m)⁻¹ * (((m + 1).factorial : ℝ) * t ^ (m + 1) / c ^ (m + 1)) :=
          mul_le_mul (h1' ▸ h1) hexp (Real.exp_pos _).le (by positivity)
      _ = ((m + 1).factorial : ℝ) / c ^ (m + 1) * ((t ^ m)⁻¹ * t ^ (m + 1)) := by ring
      _ = ((m + 1).factorial : ℝ) / c ^ (m + 1) * t := by rw [htm_cancel]
  refine squeeze_zero_norm' (a := fun t : ℝ ↦ ((m + 1).factorial : ℝ) / c ^ (m + 1) * t) ?_ ?_
  · filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg ht.1.le _) (Real.exp_pos _).le)]
    exact hbound t ht
  · have hlin : Filter.Tendsto (fun t : ℝ ↦ ((m + 1).factorial : ℝ) / c ^ (m + 1) * t)
        (𝓝[>] 0) (𝓝 (((m + 1).factorial : ℝ) / c ^ (m + 1) * 0)) :=
      (continuous_const.mul continuous_id).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    simpa using hlin

end ExpDecay

/-! ### Forward positivity propagation -/

section ForwardPropagation

/-- Spatial Hessian of `(1 - ‖y - c‖² / R²)^p` for `p ≥ 2`. -/
private theorem hessianMatrix_poly_barrier (p : ℕ) (hp : 2 ≤ p) {R : ℝ} (_hR : 0 < R)
    (c x : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    hessianMatrix (fun y : EuclideanSpace ℝ (Fin n) ↦ (1 - ‖y - c‖ ^ 2 / R ^ 2) ^ p) x i j =
      (4 * (p : ℝ) * ((p : ℝ) - 1) / R ^ 4) * (1 - ‖x - c‖ ^ 2 / R ^ 2) ^ (p - 2) *
          (x - c) i * (x - c) j -
        (2 * (p : ℝ) / R ^ 2) * (1 - ‖x - c‖ ^ 2 / R ^ 2) ^ (p - 1) *
          if i = j then 1 else 0 := by
  let q : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ 1 - ‖y - c‖ ^ 2 / R ^ 2
  have hq_cd : ContDiffAt ℝ 2 q x :=
    contDiffAt_const.sub (((contDiffAt_id.sub contDiffAt_const).norm_sq ℝ).div_const _)
  have hpow_cd : ContDiffAt ℝ 2 (fun s : ℝ ↦ s ^ p) (q x) := contDiffAt_id.pow p
  have hcomp : (fun y : EuclideanSpace ℝ (Fin n) ↦ (1 - ‖y - c‖ ^ 2 / R ^ 2) ^ p) =
      (fun s : ℝ ↦ s ^ p) ∘ q := rfl
  rw [hessianMatrix_apply, hcomp, fderiv_fderiv_scalar_comp_apply hpow_cd hq_cd]
  have hq_has : ∀ y, HasFDerivAt q ((-(2 / R ^ 2)) • innerSL ℝ (y - c)) y := fun y ↦ by
    have hsq := ((hasFDerivAt_id y).sub_const c).norm_sq
    have h0 := (hsq.mul_const (R ^ 2)⁻¹).const_sub 1
    refine h0.congr_fderiv ?_
    ext w
    simp [div_eq_mul_inv]
    ring
  have hq_d1 : ∀ v, fderiv ℝ q x v = -(2 / R ^ 2) * ⟪x - c, v⟫ := fun v ↦ by
    rw [(hq_has x).fderiv]
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, innerSL_apply_apply]
  have hq_d2 : ∀ v w, fderiv ℝ (fderiv ℝ q) x v w = -(2 / R ^ 2) * ⟪v, w⟫ := fun v w ↦ by
    have hfd : fderiv ℝ q = fun y ↦ (-(2 / R ^ 2)) • innerSL ℝ (y - c) :=
      funext fun y ↦ (hq_has y).fderiv
    have h2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ (-(2 / R ^ 2)) • innerSL ℝ (y - c))
        ((-(2 / R ^ 2)) • innerSL ℝ) x := by
      have hlin : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ innerSL ℝ (y - c))
          (innerSL ℝ) x := by
        simpa only [map_sub] using
          ((innerSL ℝ (E := EuclideanSpace ℝ (Fin n))).hasFDerivAt (x := x)).sub_const
            (innerSL ℝ c)
      exact hlin.const_smul (-(2 / R ^ 2))
    rw [hfd, h2.fderiv, smul_apply, smul_apply, smul_eq_mul, innerSL_apply_apply]
  have hpow1 : deriv (fun s : ℝ ↦ s ^ p) (q x) = (p : ℝ) * (q x) ^ (p - 1) :=
    (hasDerivAt_pow p (q x)).deriv
  have hpow2 : iteratedDeriv 2 (fun s : ℝ ↦ s ^ p) (q x) =
      (p : ℝ) * ((p : ℝ) - 1) * (q x) ^ (p - 2) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    have hder : deriv (fun s : ℝ ↦ s ^ p) = fun s : ℝ ↦ (p : ℝ) * s ^ (p - 1) :=
      funext fun s ↦ (hasDerivAt_pow p s).deriv
    rw [hder]
    have h2' := ((hasDerivAt_pow (p - 1) (q x)).const_mul (p : ℝ)).deriv
    rw [h2', Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
    have hsub : p - 1 - 1 = p - 2 := by omega
    rw [hsub]
    ring
  rw [hq_d1, hq_d1, hq_d2, hpow1, hpow2]
  have hinner_v : ∀ k : Fin n, ⟪x - c, EuclideanSpace.single k (1 : ℝ)⟫ = (x - c) k := fun k ↦ by
    simp [EuclideanSpace.inner_single_right]
  have hinner_e : ⟪(EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin n)),
      EuclideanSpace.single j (1 : ℝ)⟫ = if i = j then 1 else 0 := by
    simp [EuclideanSpace.inner_single_right, PiLp.single_apply, eq_comm]
  rw [hinner_v i, hinner_v j, hinner_e]
  change _ = (4 * (p : ℝ) * ((p : ℝ) - 1) / R ^ 4) * (q x) ^ (p - 2) * (x - c) i * (x - c) j -
    (2 * (p : ℝ) / R ^ 2) * (q x) ^ (p - 1) * if i = j then 1 else 0
  have hR4 : (R ^ 2)⁻¹ * (R ^ 2)⁻¹ = (R ^ 4)⁻¹ := by rw [← mul_inv]; congr 1; ring
  simp only [div_eq_mul_inv]
  linear_combination
    (4 * (p : ℝ) * ((p : ℝ) - 1) * (q x) ^ (p - 2) * (x - c) i * (x - c) j) * hR4

/-- Elliptic lower bound `-γ ψ(x) ≤ ∑ A_{ij} D²_{ij} ψ(x)` for the polynomial barrier
`ψ(y) = (1 - ‖y - c‖² / R²)^p` on `ball c R`. -/
private theorem neg_gamma_mul_poly_le_sum_hessian {R lam Lam : ℝ}
    {c x : EuclideanSpace ℝ (Fin n)} {A : Matrix (Fin n) (Fin n) ℝ}
    (hR : 0 < R) (hlam : 0 < lam) (hLam : lam ≤ Lam) (hx : x ∈ ball c R)
    (hA : IsUniformlyParabolicMatrix lam Lam A) :
    let p := 2 + ⌈(n : ℝ) * Lam / lam⌉₊
    let γ := 4 * (p : ℝ) * (n : ℝ) * Lam / R ^ 2;
    (-γ) * (1 - ‖x - c‖ ^ 2 / R ^ 2) ^ p ≤
      ∑ i, ∑ j, A i j *
        hessianMatrix (fun y : EuclideanSpace ℝ (Fin n) ↦ (1 - ‖y - c‖ ^ 2 / R ^ 2) ^ p) x i j := by
  intro p γ
  have hp2 : 2 ≤ p := Nat.le_add_right 2 _
  have hp2R : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
  have hLam_nn : 0 ≤ Lam := le_trans hlam.le hLam
  have hp_ge : (n : ℝ) * Lam / lam ≤ (p : ℝ) - 1 := by
    have h1 : (n : ℝ) * Lam / lam ≤ (⌈(n : ℝ) * Lam / lam⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (p : ℝ) = 2 + (⌈(n : ℝ) * Lam / lam⌉₊ : ℝ) := by dsimp only [p]; push_cast; ring
    linarith
  set r2 := ‖x - c‖ ^ 2 / R ^ 2
  have hr2_nn : 0 ≤ r2 := by positivity
  have hr2_lt : r2 < 1 := by
    rw [div_lt_one (pow_pos hR 2)]
    have hx' : ‖x - c‖ < R := by simpa [mem_ball, dist_eq_norm] using hx
    nlinarith [norm_nonneg (x - c)]
  have h1mr : 0 < 1 - r2 := sub_pos.mpr hr2_lt
  have hsum_eq : ∑ i, ∑ j, A i j *
        hessianMatrix (fun y : EuclideanSpace ℝ (Fin n) ↦ (1 - ‖y - c‖ ^ 2 / R ^ 2) ^ p) x i j =
      (2 * (p : ℝ) / R ^ 2) * (1 - r2) ^ (p - 2) *
        (2 * ((p : ℝ) - 1) * (∑ i, ∑ j, A i j * (x - c) i * (x - c) j) / R ^ 2 -
          (1 - r2) * A.trace) := by
    have hterm : ∀ i j, A i j *
          hessianMatrix (fun y : EuclideanSpace ℝ (Fin n) ↦ (1 - ‖y - c‖ ^ 2 / R ^ 2) ^ p) x i j =
        (4 * (p : ℝ) * ((p : ℝ) - 1) / R ^ 4) * (1 - r2) ^ (p - 2) *
            (A i j * (x - c) i * (x - c) j) -
          (2 * (p : ℝ) / R ^ 2) * (1 - r2) ^ (p - 1) *
            (A i j * if i = j then 1 else 0) := fun i j ↦ by
      rw [hessianMatrix_poly_barrier p hp2 hR c x i j]; dsimp only [r2]; ring
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hdiag : ∑ i : Fin n, ∑ j : Fin n, A i j * (if i = j then (1 : ℝ) else 0) = A.trace := by
      simp [Matrix.trace, Matrix.diag]
    have hpow_split : (1 - r2) ^ (p - 1) = (1 - r2) ^ (p - 2) * (1 - r2) := by
      rw [show p - 1 = (p - 2) + 1 by omega, pow_succ]
    rw [hdiag, hpow_split]
    ring
  rw [hsum_eq]
  obtain ⟨-, -, -, hquad⟩ := isUniformlyParabolicMatrix_iff.mp hA
  have hq : lam * ‖x - c‖ ^ 2 ≤ ∑ i, ∑ j, A i j * (x - c) i * (x - c) j := (hquad (x - c)).1
  have htr : A.trace ≤ (n : ℝ) * Lam := hA.trace_le
  have hbrack : 2 * ((p : ℝ) - 1) * lam * r2 - (1 - r2) * ((n : ℝ) * Lam) ≤
      2 * ((p : ℝ) - 1) * (∑ i, ∑ j, A i j * (x - c) i * (x - c) j) / R ^ 2 -
        (1 - r2) * A.trace := by
    have hq' : 2 * ((p : ℝ) - 1) * lam * r2 ≤
        2 * ((p : ℝ) - 1) * (∑ i, ∑ j, A i j * (x - c) i * (x - c) j) / R ^ 2 := by
      rw [show 2 * ((p : ℝ) - 1) * lam * r2 =
        2 * ((p : ℝ) - 1) * (lam * ‖x - c‖ ^ 2) / R ^ 2 by dsimp only [r2]; ring]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hq (by linarith)) (by positivity)
    have htr' : (1 - r2) * A.trace ≤ (1 - r2) * ((n : ℝ) * Lam) :=
      mul_le_mul_of_nonneg_left htr h1mr.le
    linarith
  have hfac_nn : 0 ≤ (2 * (p : ℝ) / R ^ 2) * (1 - r2) ^ (p - 2) := by positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hbrack hfac_nn)
  rcases le_or_gt (1 / 2 : ℝ) r2 with hbig | hsmall
  · have hplam : (n : ℝ) * Lam ≤ ((p : ℝ) - 1) * lam := (div_le_iff₀ hlam).mp hp_ge
    have hge0 : 0 ≤ 2 * ((p : ℝ) - 1) * lam * r2 - (1 - r2) * ((n : ℝ) * Lam) := by
      have hcoef : 0 ≤ 2 * ((p : ℝ) - 1) * lam := by nlinarith
      have h1' : (n : ℝ) * Lam ≤ 2 * ((p : ℝ) - 1) * lam * r2 := by
        have := mul_le_mul_of_nonneg_left hbig hcoef; linarith
      have h2' : (1 - r2) * ((n : ℝ) * Lam) ≤ (n : ℝ) * Lam := by
        nlinarith [show 0 ≤ (n : ℝ) * Lam by positivity]
      linarith
    have hnonpos : -γ * (1 - r2) ^ p ≤ 0 := by
      have h1 : 0 ≤ γ * (1 - r2) ^ p := by positivity
      linarith
    exact hnonpos.trans (mul_nonneg hfac_nn hge0)
  · have h1mr_ge : (1 / 2 : ℝ) ≤ 1 - r2 := by linarith
    have hterm1_nn : 0 ≤ 2 * ((p : ℝ) - 1) * lam * r2 := by
      exact mul_nonneg (mul_nonneg (by linarith) hlam.le) hr2_nn
    have hstep1 : -((2 * (p : ℝ) / R ^ 2) * (1 - r2) ^ (p - 2) *
        ((1 - r2) * ((n : ℝ) * Lam))) ≤
        (2 * (p : ℝ) / R ^ 2) * (1 - r2) ^ (p - 2) *
          (2 * ((p : ℝ) - 1) * lam * r2 - (1 - r2) * ((n : ℝ) * Lam)) := by
      have hsub' : -((1 - r2) * ((n : ℝ) * Lam)) ≤
          2 * ((p : ℝ) - 1) * lam * r2 - (1 - r2) * ((n : ℝ) * Lam) := by linarith
      simpa only [mul_neg] using mul_le_mul_of_nonneg_left hsub' hfac_nn
    refine le_trans ?_ hstep1
    have hpow_eq : (1 - r2) ^ (p - 2) * (1 - r2) * (1 - r2) = (1 - r2) ^ p := by
      conv_rhs => rw [show p = (p - 2) + 2 by omega, pow_add, pow_two]
      ring
    have hpow_le : (1 - r2) ^ (p - 2) * (1 - r2) ≤ 2 * (1 - r2) ^ p := by
      rw [← hpow_eq]
      have hnn : 0 ≤ (1 - r2) ^ (p - 2) * (1 - r2) := by positivity
      nlinarith
    have hcoef_nn : 0 ≤ (2 * (p : ℝ) / R ^ 2) * ((n : ℝ) * Lam) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hpow_le hcoef_nn
    have hEq1 : (2 * (p : ℝ) / R ^ 2) * ((n : ℝ) * Lam) * ((1 - r2) ^ (p - 2) * (1 - r2)) =
        (2 * (p : ℝ) / R ^ 2) * (1 - r2) ^ (p - 2) * ((1 - r2) * ((n : ℝ) * Lam)) := by ring
    have hEq2 : (2 * (p : ℝ) / R ^ 2) * ((n : ℝ) * Lam) * (2 * (1 - r2) ^ p) =
        γ * (1 - r2) ^ p := by dsimp only [γ]; ring
    linarith

/-- **Forward positivity propagation**: if `u ≥ 0` on `closedBall c R ×ˢ Icc t₁ t₂`,
`L_a u ≥ -f₀` on `ball c R ×ˢ Ioo t₁ t₂`, and `u x t₁ ≥ s₀` on `closedBall c R`, then for all
`x ∈ closedBall c (R / 2)` and `t ∈ Icc t₁ t₂`,
`u x t ≥ s₀ * (3 / 4) ^ p * exp (-γ * (t - t₁)) - f₀ * (t - t₁)` with
`p = 2 + ⌈n * Lam / lam⌉₊` and `γ = 4 * p * n * Lam / R²`. -/
theorem forward_positivity_propagation
    {c : EuclideanSpace ℝ (Fin n)} {R t₁ t₂ lam Lam s₀ f₀ : ℝ}
    {a : EuclideanSpace ℝ (Fin n) → ℝ → Matrix (Fin n) (Fin n) ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hR : 0 < R) (ht : t₁ ≤ t₂) (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (hs₀ : 0 ≤ s₀) (hf₀ : 0 ≤ f₀)
    (ha : ∀ x ∈ ball c R, ∀ t ∈ Ioo t₁ t₂, IsUniformlyParabolicMatrix lam Lam (a x t))
    (hu_cont : ContinuousOn (uncurry u) (closedBall c R ×ˢ Icc t₁ t₂))
    (hu_cd : ∀ x ∈ ball c R, ∀ t ∈ Ioo t₁ t₂, ContDiffAt ℝ 2 (fun y ↦ u y t) x)
    (hu_diff : ∀ x ∈ ball c R, ∀ t ∈ Ioo t₁ t₂, DifferentiableAt ℝ (u x) t)
    (hu_nn : ∀ x ∈ closedBall c R, ∀ t ∈ Icc t₁ t₂, 0 ≤ u x t)
    (hu_super : ∀ x ∈ ball c R, ∀ t ∈ Ioo t₁ t₂,
      -f₀ ≤ deriv (u x) t - ∑ i, ∑ j, a x t i j * hessianMatrix (fun y ↦ u y t) x i j)
    (hinit : ∀ x ∈ closedBall c R, s₀ ≤ u x t₁) :
    let p := 2 + ⌈(n : ℝ) * Lam / lam⌉₊
    let γ := 4 * (p : ℝ) * (n : ℝ) * Lam / R ^ 2
    ∀ x ∈ closedBall c (R / 2), ∀ t ∈ Icc t₁ t₂,
      s₀ * (3 / 4 : ℝ) ^ p * Real.exp (-γ * (t - t₁)) - f₀ * (t - t₁) ≤ u x t := by
  intro p γ
  let ψ : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ (1 - ‖y - c‖ ^ 2 / R ^ 2) ^ p
  let w : EuclideanSpace ℝ (Fin n) → ℝ → ℝ :=
    fun y t ↦ s₀ * Real.exp (-γ * (t - t₁)) * ψ y - f₀ * (t - t₁)
  have hψ_cd : ∀ y, ContDiffAt ℝ 2 ψ y := fun y ↦
    (contDiffAt_const.sub (((contDiffAt_id.sub contDiffAt_const).norm_sq ℝ).div_const _)).pow p
  have hw_cont : ContinuousOn (uncurry w) (closedBall c R ×ˢ Icc t₁ t₂) := by
    have hψ_c : Continuous ψ := by dsimp only [ψ]; fun_prop
    have hc : Continuous (uncurry w) := by
      change Continuous fun z : EuclideanSpace ℝ (Fin n) × ℝ ↦
        s₀ * Real.exp (-γ * (z.2 - t₁)) * ψ z.1 - f₀ * (z.2 - t₁)
      fun_prop
    exact hc.continuousOn
  have hw_dt : ∀ x t, HasDerivAt (w x) (-γ * s₀ * Real.exp (-γ * (t - t₁)) * ψ x - f₀) t := by
    intro x t
    have h1 : HasDerivAt (fun r : ℝ ↦ Real.exp (-γ * (r - t₁)))
        (Real.exp (-γ * (t - t₁)) * (-γ)) t := by
      have h0 : HasDerivAt (fun r : ℝ ↦ -γ * (r - t₁)) (-γ) t := by
        simpa using ((hasDerivAt_id t).sub_const t₁).const_mul (-γ)
      exact h0.exp
    have h2 : HasDerivAt (fun r : ℝ ↦ f₀ * (r - t₁)) f₀ t := by
      simpa using ((hasDerivAt_id t).sub_const t₁).const_mul f₀
    exact (((h1.const_mul s₀).mul_const (ψ x)).fun_sub h2).congr_deriv (by ring)
  have hw_le : ∀ x ∈ closedBall c R, ∀ t ∈ Icc t₁ t₂, w x t ≤ u x t := by
    refine parabolic_comparison_closedBall hR ht ha hu_cont hw_cont hu_cd
      (fun x _ t _ ↦ (contDiffAt_const.mul (hψ_cd x)).sub contDiffAt_const)
      hu_diff (fun x _ t _ ↦ (hw_dt x t).differentiableAt) (fun x hx t ht' ↦ ?_)
      (fun x hx ↦ ?_) (fun x hx t ht' ↦ ?_)
    · refine le_trans ?_ (hu_super x hx t ht')
      have hhess_w : ∀ i j, hessianMatrix (fun y ↦ w y t) x i j =
          s₀ * Real.exp (-γ * (t - t₁)) * hessianMatrix ψ x i j := fun i j ↦ by
        have hfn : (fun y ↦ w y t) =
            fun y ↦ (s₀ * Real.exp (-γ * (t - t₁))) * ψ y + -(f₀ * (t - t₁)) := by
          ext y; simp [w, sub_eq_add_neg]
        rw [hfn, hessianMatrix_const_mul_add (hψ_cd x) i j]
      have hsum_w : ∑ i, ∑ j, a x t i j * hessianMatrix (fun y ↦ w y t) x i j =
          s₀ * Real.exp (-γ * (t - t₁)) * ∑ i, ∑ j, a x t i j * hessianMatrix ψ x i j := by
        simp_rw [hhess_w]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [(hw_dt x t).deriv, hsum_w]
      have hsum_ψ := neg_gamma_mul_poly_le_sum_hessian hR hlam hLam hx (ha x hx t ht')
      have hfac_nn : 0 ≤ s₀ * Real.exp (-γ * (t - t₁)) := mul_nonneg hs₀ (Real.exp_pos _).le
      nlinarith [mul_le_mul_of_nonneg_left hsum_ψ hfac_nn]
    · have hψ_le1 : ψ x ≤ 1 := by
        have hx' : ‖x - c‖ ≤ R := by simpa [mem_closedBall, dist_eq_norm] using hx
        have hr2_nn : 0 ≤ ‖x - c‖ ^ 2 / R ^ 2 := by positivity
        have hr2_le : ‖x - c‖ ^ 2 / R ^ 2 ≤ 1 := by
          rw [div_le_one (pow_pos hR 2)]; nlinarith [norm_nonneg (x - c)]
        exact pow_le_one₀ (by linarith) (by linarith)
      have hw0 : w x t₁ = s₀ * ψ x := by simp [w]
      rw [hw0]
      exact le_trans (by nlinarith) (hinit x hx)
    · have hψ0 : ψ x = 0 := by
        have hx' : ‖x - c‖ = R := by simpa [mem_sphere, dist_eq_norm] using hx
        dsimp only [ψ]
        rw [hx', div_self (pow_ne_zero 2 hR.ne'), sub_self, zero_pow (by omega)]
      have hwt : w x t = -(f₀ * (t - t₁)) := by simp [w, hψ0]
      rw [hwt]
      exact (by nlinarith [ht'.1] : -(f₀ * (t - t₁)) ≤ 0).trans
        (hu_nn x (sphere_subset_closedBall hx) t ht')
  intro x hx t ht'
  refine le_trans ?_ (hw_le x (closedBall_subset_closedBall (by linarith) hx) t ht')
  have hψ_ge : (3 / 4 : ℝ) ^ p ≤ ψ x := by
    have hx' : ‖x - c‖ ≤ R / 2 := by simpa [mem_closedBall, dist_eq_norm] using hx
    have hr2_le : ‖x - c‖ ^ 2 / R ^ 2 ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (pow_pos hR 2) (by norm_num)]; nlinarith [norm_nonneg (x - c)]
    exact pow_le_pow_left₀ (by norm_num) (by linarith) p
  dsimp only [w]
  have hfac_nn : 0 ≤ s₀ * Real.exp (-γ * (t - t₁)) := mul_nonneg hs₀ (Real.exp_pos _).le
  nlinarith [mul_le_mul_of_nonneg_left hψ_ge hfac_nn]

end ForwardPropagation

/-! ### Gaussian radius-expansion and straight-line ball-walking propagation -/

section RadiusExpansion

/-- Auxiliary monotonicity: `τ ↦ τ^(-α) * exp(-B / τ)` is monotone on `(0, B / α]` for
`α > 0`. -/
private theorem rpow_neg_mul_exp_neg_div_mono {α B τ₁ τ₂ : ℝ} (hα : 0 < α)
    (hτ₁ : 0 < τ₁) (h12 : τ₁ ≤ τ₂) (hτ₂ : τ₂ ≤ B / α) :
    τ₁ ^ (-α) * Real.exp (-B / τ₁) ≤ τ₂ ^ (-α) * Real.exp (-B / τ₂) := by
  let f : ℝ → ℝ := fun τ ↦ τ ^ (-α) * Real.exp (-B / τ)
  have hder : ∀ τ ∈ Icc τ₁ τ₂, HasDerivAt f
      (τ ^ (-α) * Real.exp (-B / τ) / τ ^ 2 * (B - α * τ)) τ := fun τ hτ ↦ by
    have hpos : 0 < τ := lt_of_lt_of_le hτ₁ hτ.1
    have h1 : HasDerivAt (fun s : ℝ ↦ s ^ (-α)) ((-α) * τ ^ (-α - 1)) τ := by
      have h := (hasDerivAt_id τ).rpow_const (p := -α) (Or.inl hpos.ne')
      simpa using h
    have h2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-B / s))
        (Real.exp (-B / τ) * (B / τ ^ 2)) τ := by
      have hq := (hasDerivAt_const τ (-B)).fun_div (hasDerivAt_id τ) hpos.ne'
      exact (hq.congr_deriv (by simp only [id_eq]; ring)).exp
    refine (h1.fun_mul h2).congr_deriv ?_
    have hrpow : τ ^ (-α - 1) = τ ^ (-α) / τ := by rw [Real.rpow_sub hpos, Real.rpow_one]
    rw [hrpow]
    field_simp [hpos.ne']
    ring
  have hmono : MonotoneOn f (Icc τ₁ τ₂) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc τ₁ τ₂)
      (fun τ hτ ↦ (hder τ hτ).continuousAt.continuousWithinAt)
      (fun τ hτ ↦ (hder τ (interior_subset hτ)).differentiableAt.differentiableWithinAt)
      (fun τ hτ ↦ ?_)
    rw [(hder τ (interior_subset hτ)).deriv]
    have hpos : 0 < τ := lt_of_lt_of_le hτ₁ (interior_subset hτ).1
    have hB : α * τ ≤ B := by
      have := (le_div_iff₀ hα).mp ((interior_subset hτ).2.trans hτ₂); linarith
    exact mul_nonneg (by positivity) (by linarith)
  exact hmono ⟨le_rfl, h12⟩ ⟨h12, le_rfl⟩ h12

private theorem log_two_le_one : Real.log 2 ≤ 1 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have h := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 1 by norm_num) 2
  simp [Finset.sum_range_succ] at h
  linarith

private theorem log_five_le_two : Real.log 5 ≤ 2 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have h := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num) 3
  simp [Finset.sum_range_succ, Nat.factorial] at h
  norm_num at h
  linarith

/-- **Gaussian radius-expansion step**: there exist `θ_step ∈ (0, 1 / 100]` and `c_step ∈ (0, 1)`
(depending only on `n, lam, Lam`) such that any nonnegative supersolution `u` (`L_a u ≥ -f₀`) on
`closedBall c (2 * r) ×ˢ Icc t₁ (t₁ + 4 * θ_step * r²)` with `u ≥ s₀` on `closedBall c r × {t₁}`
satisfies `u x (t₁ + 4 * θ_step * r²) ≥ c_step * s₀ - f₀ * (4 * θ_step * r²)` on
`closedBall c ((3 / 2) * r)`. -/
theorem radius_expansion_step (hn : 0 < n) {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam) :
    ∃ θ_step c_step : ℝ, 0 < θ_step ∧ θ_step ≤ 1 / 100 ∧ 0 < c_step ∧ c_step ≤ 1 ∧
      ∀ {c : EuclideanSpace ℝ (Fin n)} {r t₁ s₀ f₀ : ℝ}
        {a : EuclideanSpace ℝ (Fin n) → ℝ → Matrix (Fin n) (Fin n) ℝ}
        {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ},
        0 < r → 0 ≤ s₀ → 0 ≤ f₀ →
        (∀ x ∈ ball c (2 * r), ∀ t ∈ Ioo t₁ (t₁ + 4 * θ_step * r ^ 2),
          IsUniformlyParabolicMatrix lam Lam (a x t)) →
        ContinuousOn (uncurry u) (closedBall c (2 * r) ×ˢ Icc t₁ (t₁ + 4 * θ_step * r ^ 2)) →
        (∀ x ∈ ball c (2 * r), ∀ t ∈ Ioo t₁ (t₁ + 4 * θ_step * r ^ 2),
          ContDiffAt ℝ 2 (fun y ↦ u y t) x) →
        (∀ x ∈ ball c (2 * r), ∀ t ∈ Ioo t₁ (t₁ + 4 * θ_step * r ^ 2),
          DifferentiableAt ℝ (u x) t) →
        (∀ x ∈ closedBall c (2 * r), ∀ t ∈ Icc t₁ (t₁ + 4 * θ_step * r ^ 2), 0 ≤ u x t) →
        (∀ x ∈ ball c (2 * r), ∀ t ∈ Ioo t₁ (t₁ + 4 * θ_step * r ^ 2),
          -f₀ ≤ deriv (u x) t - ∑ i, ∑ j, a x t i j * hessianMatrix (fun y ↦ u y t) x i j) →
        (∀ x ∈ closedBall c r, s₀ ≤ u x t₁) →
        ∀ x ∈ closedBall c ((3 / 2) * r),
          c_step * s₀ - f₀ * (4 * θ_step * r ^ 2) ≤ u x (t₁ + 4 * θ_step * r ^ 2) := by
  let β : ℝ := 1 / (4 * lam)
  let α : ℝ := (n : ℝ) * Lam / (2 * lam)
  have hLam_pos : 0 < Lam := lt_of_lt_of_le hlam hLam
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hβ : 0 < β := by positivity
  have hα : 0 < α := by positivity
  let θ_step : ℝ := min (1 / 100) (min (β / (10 * (α + 1))) (1 / (4 * (n : ℝ) * Lam)))
  have hθ : 0 < θ_step := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hθ_100 : θ_step ≤ 1 / 100 := min_le_left _ _
  have hθ1 : θ_step ≤ β / (10 * (α + 1)) := (min_le_right _ _).trans (min_le_left _ _)
  have hθ2 : θ_step ≤ 1 / (4 * (n : ℝ) * Lam) := (min_le_right _ _).trans (min_le_right _ _)
  let c_step : ℝ := (1 / 2) * (5 : ℝ) ^ (-α) * Real.exp (-(9 / 20) * β / θ_step)
  have hc_step : 0 < c_step := by positivity
  have hc_le1 : c_step ≤ 1 := by
    have h5 : (5 : ℝ) ^ (-α) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
    have he : Real.exp (-(9 / 20) * β / θ_step) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by nlinarith) hθ.le)
    have h1 : (1 / 2 : ℝ) * (5 : ℝ) ^ (-α) ≤ 1 := by
      nlinarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 5) (-α)]
    exact (mul_le_of_le_one_right (by positivity) he).trans h1
  have hβθ : 10 * (α + 1) ≤ β / θ_step := (le_div_iff₀ hθ).mpr (by
    have h := (le_div_iff₀ (by positivity : 0 < 10 * (α + 1))).mp hθ1; linarith)
  have h11_bound : α * Real.log 5 + Real.log 2 ≤ (11 / 20) * β / θ_step := by
    have h1 : α * Real.log 5 ≤ α * 2 := mul_le_mul_of_nonneg_left log_five_le_two hα.le
    have h2 := log_two_le_one
    have h3 : (11 / 20) * (10 * (α + 1)) ≤ (11 / 20) * (β / θ_step) := by linarith
    rw [← mul_div_assoc] at h3
    linarith
  have h7_bound : Real.log 2 ≤ (7 / 20) * β / θ_step := by
    have h2 := log_two_le_one
    have h3 : (7 / 20) * (10 * (α + 1)) ≤ (7 / 20) * (β / θ_step) := by linarith
    rw [← mul_div_assoc] at h3
    linarith
  refine ⟨θ_step, c_step, hθ, hθ_100, hc_step, hc_le1, ?_⟩
  intro c r t₁ s₀ f₀ a u hr hs₀ hf₀ ha hu_cont hu_cd hu_diff hu_nn hu_super hinit
  let ε : ℝ := θ_step * r ^ 2
  let dt : ℝ := 4 * θ_step * r ^ 2
  let t₂ : ℝ := t₁ + dt
  have hε : 0 < ε := by positivity
  have hdt : 0 < dt := by positivity
  have ht12 : t₁ ≤ t₂ := le_add_of_nonneg_right hdt.le
  have h5ε : ε + dt = 5 * ε := by dsimp only [ε, dt]; ring
  let g : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := gaussianBarrier α β c (t₁ - ε)
  let c_cut : ℝ := (1 / 2) * (5 * ε) ^ (-α) * Real.exp (-(9 / 4) * β * r ^ 2 / (5 * ε))
  let w : EuclideanSpace ℝ (Fin n) → ℝ → ℝ :=
    fun x t ↦ s₀ * ε ^ α * (g x t - c_cut) - f₀ * (t - t₁)
  have h5θ_le : 5 * ε ≤ 4 * β * r ^ 2 / α := by
    have h4βα : 4 * β / α = 2 / ((n : ℝ) * Lam) := by
      dsimp only [α, β]; field_simp [hlam.ne', hn_pos.ne', hLam_pos.ne']
    rw [show 4 * β * r ^ 2 / α = (4 * β / α) * r ^ 2 by ring, h4βα]
    have h5 : 5 * θ_step ≤ 2 / ((n : ℝ) * Lam) := by
      have h1 : 5 * θ_step ≤ 5 / (4 * (n : ℝ) * Lam) := by
        have := mul_le_mul_of_nonneg_left hθ2 (by norm_num : (0 : ℝ) ≤ 5)
        rwa [mul_one_div] at this
      have h2 : 5 / (4 * (n : ℝ) * Lam) ≤ 2 / ((n : ℝ) * Lam) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [mul_pos hn_pos hLam_pos]
      exact h1.trans h2
    have hmul := mul_le_mul_of_nonneg_right h5 (sq_nonneg r)
    dsimp only [ε]; linarith
  have hlat_cut : ∀ t ∈ Icc t₁ t₂, ∀ x ∈ sphere c (2 * r), g x t ≤ c_cut := by
    intro t ht' x hx
    have hx' : ‖x - c‖ = 2 * r := by simpa [mem_sphere, dist_eq_norm] using hx
    have hτ_pos : 0 < t - (t₁ - ε) := by linarith [ht'.1]
    have hτ_le : t - (t₁ - ε) ≤ 5 * ε := by linarith [ht'.2, h5ε]
    have hgx : g x t = (t - (t₁ - ε)) ^ (-α) * Real.exp (-(4 * β * r ^ 2) / (t - (t₁ - ε))) := by
      dsimp only [g, gaussianBarrier]; rw [hx']; congr 2; ring
    rw [hgx]
    refine (rpow_neg_mul_exp_neg_div_mono hα hτ_pos hτ_le h5θ_le).trans ?_
    dsimp only [c_cut]
    have hratio : Real.exp (-(4 * β * r ^ 2) / (5 * ε)) ≤
        (1 / 2) * Real.exp (-(9 / 4) * β * r ^ 2 / (5 * ε)) := by
      rw [show (1 / 2 : ℝ) = Real.exp (-Real.log 2) by
        rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num, ← Real.exp_add, Real.exp_le_exp]
      have hdiff : -(9 / 4) * β * r ^ 2 / (5 * ε) - -(4 * β * r ^ 2) / (5 * ε) =
          (7 / 20) * β / θ_step := by
        dsimp only [ε]; field_simp [hr.ne', hθ.ne']; ring
      linarith
    have hmul := mul_le_mul_of_nonneg_left hratio
      (Real.rpow_pos_of_pos (by positivity : 0 < 5 * ε) (-α)).le
    linarith
  have hann_cut : ∀ x ∈ closedBall c (2 * r), r ≤ ‖x - c‖ → g x t₁ ≤ c_cut := by
    intro x _ hrx
    have hgx : g x t₁ ≤ ε ^ (-α) * Real.exp (-β * r ^ 2 / ε) := by
      dsimp only [g, gaussianBarrier]
      rw [show t₁ - (t₁ - ε) = ε by ring]
      have hsq : r ^ 2 ≤ ‖x - c‖ ^ 2 := pow_le_pow_left₀ hr.le hrx 2
      have hnum : -β * ‖x - c‖ ^ 2 ≤ -β * r ^ 2 := by
        have := mul_le_mul_of_nonneg_left hsq hβ.le; linarith
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (div_le_div_of_nonneg_right hnum hε.le)) (by positivity)
    refine hgx.trans ?_
    dsimp only [c_cut]
    rw [Real.mul_rpow (by norm_num) hε.le]
    have hexp_cmp : Real.exp (-β * r ^ 2 / ε) ≤
        (1 / 2) * (5 : ℝ) ^ (-α) * Real.exp (-(9 / 4) * β * r ^ 2 / (5 * ε)) := by
      have hrew : (1 / 2 : ℝ) * (5 : ℝ) ^ (-α) = Real.exp (-(α * Real.log 5 + Real.log 2)) := by
        rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 5),
          show (1 / 2 : ℝ) = Real.exp (-Real.log 2) by
            rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num,
          ← Real.exp_add]
        congr 1; ring
      rw [hrew, ← Real.exp_add, Real.exp_le_exp]
      have hdiff : -(9 / 4) * β * r ^ 2 / (5 * ε) - -β * r ^ 2 / ε =
          (11 / 20) * β / θ_step := by
        dsimp only [ε]; field_simp [hr.ne', hθ.ne']; ring
      linarith
    have hmul := mul_le_mul_of_nonneg_left hexp_cmp (by positivity : 0 ≤ ε ^ (-α))
    linarith
  have hw_cont : ContinuousOn (uncurry w) (closedBall c (2 * r) ×ˢ Icc t₁ t₂) := by
    have hsub : closedBall c (2 * r) ×ˢ Icc t₁ t₂ ⊆ univ ×ˢ Ioi (t₁ - ε) := fun z hz ↦
      ⟨trivial, lt_of_lt_of_le (by linarith [hε]) hz.2.1⟩
    have hg_c : ContinuousOn (uncurry g) (closedBall c (2 * r) ×ˢ Icc t₁ t₂) :=
      (contDiffOn_gaussianBarrier α β c (t₁ - ε)).continuousOn.mono hsub
    exact (continuousOn_const.mul (hg_c.sub continuousOn_const)).sub
      (continuousOn_const.mul (continuousOn_snd.sub continuousOn_const))
  have hw_dt : ∀ x t, t₁ - ε < t → HasDerivAt (w x) (s₀ * ε ^ α * deriv (g x) t - f₀) t := by
    intro x t hgt
    have hg' := hasDerivAt_gaussianBarrier (α := α) (β := β) (c := c) (t_s := t₁ - ε) (x := x) hgt
    have h1 := (hg'.sub_const c_cut).const_mul (s₀ * ε ^ α)
    have h2 : HasDerivAt (fun s : ℝ ↦ f₀ * (s - t₁)) f₀ t := by
      simpa using ((hasDerivAt_id t).sub_const t₁).const_mul f₀
    rw [hg'.deriv]
    exact h1.fun_sub h2
  have hw_le : ∀ x ∈ closedBall c (2 * r), ∀ t ∈ Icc t₁ t₂, w x t ≤ u x t := by
    refine parabolic_comparison_closedBall (by positivity) ht12 ha hu_cont hw_cont hu_cd
      (fun x _ t ht' ↦
        (contDiffAt_const.mul ((contDiffAt_gaussianBarrier_space
          (by linarith [ht'.1])).sub contDiffAt_const)).sub contDiffAt_const)
      hu_diff (fun x _ t ht' ↦ (hw_dt x t (by linarith [ht'.1])).differentiableAt)
      (fun x hx t ht' ↦ ?_) (fun x hx ↦ ?_) (fun x hx t ht' ↦ ?_)
    · refine le_trans ?_ (hu_super x hx t ht')
      have hgt : t₁ - ε < t := by linarith [ht'.1]
      have hhess_w : ∀ i j, hessianMatrix (fun y ↦ w y t) x i j =
          s₀ * ε ^ α * hessianMatrix (fun y ↦ g y t) x i j := fun i j ↦ by
        have hfn : (fun y ↦ w y t) =
            fun y ↦ (s₀ * ε ^ α) * g y t + -(s₀ * ε ^ α * c_cut + f₀ * (t - t₁)) := by
          ext y; simp only [w]; ring
        rw [hfn, hessianMatrix_const_mul_add (contDiffAt_gaussianBarrier_space hgt) i j]
      have hsum_w : ∑ i, ∑ j, a x t i j * hessianMatrix (fun y ↦ w y t) x i j =
          s₀ * ε ^ α * ∑ i, ∑ j, a x t i j * hessianMatrix (fun y ↦ g y t) x i j := by
        simp_rw [hhess_w]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [(hw_dt x t hgt).deriv, hsum_w]
      have hg_sub := deriv_sub_sum_mul_hessian_gaussianBarrier_le_zero (c := c) (x := x)
        hlam hgt (ha x hx t ht')
      have hmul := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ s₀ * ε ^ α) hg_sub
      linarith
    · by_cases hxr : ‖x - c‖ ≤ r
      · have hgx_le : g x t₁ ≤ ε ^ (-α) := by
          dsimp only [g, gaussianBarrier]
          rw [show t₁ - (t₁ - ε) = ε by ring]
          have hneg : -β * ‖x - c‖ ^ 2 ≤ 0 := by
            have := mul_nonneg hβ.le (sq_nonneg ‖x - c‖); linarith
          have hexp1 : Real.exp (-β * ‖x - c‖ ^ 2 / ε) ≤ 1 :=
            Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg hneg hε.le)
          exact mul_le_of_le_one_right (Real.rpow_pos_of_pos hε (-α)).le hexp1
        have hmul_eq : ε ^ α * ε ^ (-α) = 1 := by
          rw [← Real.rpow_add hε, add_neg_cancel, Real.rpow_zero]
        have hwt1 : w x t₁ ≤ s₀ := by
          dsimp only [w]
          rw [sub_self, mul_zero, sub_zero]
          calc s₀ * ε ^ α * (g x t₁ - c_cut)
              ≤ s₀ * ε ^ α * ε ^ (-α) :=
                mul_le_mul_of_nonneg_left
                  (by linarith [show 0 ≤ c_cut by positivity]) (by positivity)
            _ = s₀ * (ε ^ α * ε ^ (-α)) := by ring
            _ = s₀ := by rw [hmul_eq, mul_one]
        exact hwt1.trans (hinit x (by simpa [mem_closedBall, dist_eq_norm] using hxr))
      · have hwt1 : w x t₁ ≤ 0 := by
          dsimp only [w]
          rw [sub_self, mul_zero, sub_zero]
          exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
            (sub_nonpos.mpr (hann_cut x hx (le_of_not_ge hxr)))
        exact hwt1.trans (hu_nn x hx t₁ ⟨le_rfl, ht12⟩)
    · have hwt : w x t ≤ 0 := by
        dsimp only [w]
        have h1 : s₀ * ε ^ α * (g x t - c_cut) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr (hlat_cut t ht' x hx))
        have h2 : 0 ≤ f₀ * (t - t₁) := mul_nonneg hf₀ (sub_nonneg.mpr ht'.1)
        linarith
      exact hwt.trans (hu_nn x (sphere_subset_closedBall hx) t ht')
  intro x hx
  refine le_trans ?_ (hw_le x (closedBall_subset_closedBall (by linarith) hx) t₂ ⟨ht12, le_rfl⟩)
  have hx_norm : ‖x - c‖ ≤ (3 / 2) * r := by simpa [mem_closedBall, dist_eq_norm] using hx
  have hgx : 2 * c_cut ≤ g x t₂ := by
    dsimp only [g, gaussianBarrier, c_cut, t₂]
    rw [show t₁ + dt - (t₁ - ε) = 5 * ε by linarith [h5ε]]
    have hsq : ‖x - c‖ ^ 2 ≤ (9 / 4) * r ^ 2 := by
      have h1 := pow_le_pow_left₀ (norm_nonneg (x - c)) hx_norm 2
      linarith [show ((3 / 2 : ℝ) * r) ^ 2 = (9 / 4) * r ^ 2 by ring]
    have hnum : -(9 / 4) * β * r ^ 2 ≤ -β * ‖x - c‖ ^ 2 := by
      have := mul_le_mul_of_nonneg_left hsq hβ.le; linarith
    have hexp : Real.exp (-(9 / 4) * β * r ^ 2 / (5 * ε)) ≤
        Real.exp (-β * ‖x - c‖ ^ 2 / (5 * ε)) :=
      Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hnum (by positivity))
    have hmul := mul_le_mul_of_nonneg_left hexp
      (Real.rpow_pos_of_pos (by positivity : 0 < 5 * ε) (-α)).le
    linarith
  have hval : s₀ * ε ^ α * c_cut = c_step * s₀ := by
    dsimp only [c_cut, c_step]
    rw [Real.mul_rpow (by norm_num) hε.le]
    have hmul_eq : ε ^ α * ε ^ (-α) = 1 := by
      rw [← Real.rpow_add hε, add_neg_cancel, Real.rpow_zero]
    have hexp_eq : -(9 / 4) * β * r ^ 2 / (5 * ε) = -(9 / 20) * β / θ_step := by
      dsimp only [ε]; field_simp [hr.ne', hθ.ne']; ring
    rw [hexp_eq]
    calc s₀ * ε ^ α * (1 / 2 * ((5 : ℝ) ^ (-α) * ε ^ (-α)) * Real.exp (-(9 / 20) * β / θ_step))
        = (1 / 2 * (5 : ℝ) ^ (-α) * Real.exp (-(9 / 20) * β / θ_step)) * s₀ *
            (ε ^ α * ε ^ (-α)) := by ring
      _ = (1 / 2 * (5 : ℝ) ^ (-α) * Real.exp (-(9 / 20) * β / θ_step)) * s₀ := by
            rw [hmul_eq, mul_one]
  dsimp only [w, t₂]
  rw [show t₁ + dt - t₁ = dt by ring]
  have hmul := mul_le_mul_of_nonneg_left (show c_cut ≤ g x (t₁ + dt) - c_cut by linarith)
    (by positivity : 0 ≤ s₀ * ε ^ α)
  linarith

/-- **Straight-line ball-walking propagation**: iterating `radius_expansion_step` `K` times along
the segment from `c₀` to `c₁` (when `‖c₁ - c₀‖ ≤ K * (r / 2)`) inside a convex domain `Ω`
containing `closedBall c₀ (2 * r)` and `closedBall c₁ (2 * r)` propagates `u ≥ s₀` on
`closedBall c₀ r × {t₁}` to `u ≥ c_step ^ K * s₀ - K * f₀ * (4 * θ_step * r²)` on
`closedBall c₁ r × {t₁ + K * (4 * θ_step * r²)}`. -/
theorem ball_walk_propagation (hn : 0 < n) {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam) :
    ∃ θ_step c_step : ℝ, 0 < θ_step ∧ θ_step ≤ 1 / 100 ∧ 0 < c_step ∧ c_step ≤ 1 ∧
      ∀ {Ω : Set (EuclideanSpace ℝ (Fin n))} {c₀ c₁ : EuclideanSpace ℝ (Fin n)}
        {r t₁ s₀ f₀ : ℝ} {K : ℕ}
        {a : EuclideanSpace ℝ (Fin n) → ℝ → Matrix (Fin n) (Fin n) ℝ}
        {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ},
        Convex ℝ Ω → 0 < r → 0 ≤ s₀ → 0 ≤ f₀ →
        ‖c₁ - c₀‖ ≤ (K : ℝ) * (r / 2) →
        closedBall c₀ (2 * r) ⊆ Ω → closedBall c₁ (2 * r) ⊆ Ω →
        (∀ x ∈ Ω, ∀ t ∈ Ioo t₁ (t₁ + (K : ℝ) * (4 * θ_step * r ^ 2)),
          IsUniformlyParabolicMatrix lam Lam (a x t)) →
        ContinuousOn (uncurry u) (Ω ×ˢ Icc t₁ (t₁ + (K : ℝ) * (4 * θ_step * r ^ 2))) →
        (∀ x ∈ Ω, ∀ t ∈ Ioo t₁ (t₁ + (K : ℝ) * (4 * θ_step * r ^ 2)),
          ContDiffAt ℝ 2 (fun y ↦ u y t) x) →
        (∀ x ∈ Ω, ∀ t ∈ Ioo t₁ (t₁ + (K : ℝ) * (4 * θ_step * r ^ 2)),
          DifferentiableAt ℝ (u x) t) →
        (∀ x ∈ Ω, ∀ t ∈ Icc t₁ (t₁ + (K : ℝ) * (4 * θ_step * r ^ 2)), 0 ≤ u x t) →
        (∀ x ∈ Ω, ∀ t ∈ Ioo t₁ (t₁ + (K : ℝ) * (4 * θ_step * r ^ 2)),
          -f₀ ≤ deriv (u x) t - ∑ i, ∑ j, a x t i j * hessianMatrix (fun y ↦ u y t) x i j) →
        (∀ x ∈ closedBall c₀ r, s₀ ≤ u x t₁) →
        ∀ x ∈ closedBall c₁ r,
          c_step ^ K * s₀ - (K : ℝ) * (f₀ * (4 * θ_step * r ^ 2)) ≤
            u x (t₁ + (K : ℝ) * (4 * θ_step * r ^ 2)) := by
  obtain ⟨θ_step, c_step, hθ, hθ100, hc_pos, hc_le1, hstep⟩ :=
    radius_expansion_step (n := n) hn hlam hLam
  refine ⟨θ_step, c_step, hθ, hθ100, hc_pos, hc_le1, ?_⟩
  intro Ω c₀ c₁ r t₁ s₀ f₀ K a u hΩ hr hs₀ hf₀ hdist hc₀ hc₁ ha hu_cont hu_cd hu_diff hu_nn
    hu_super hinit
  let dt : ℝ := 4 * θ_step * r ^ 2
  have hdt : 0 < dt := by positivity
  -- Define intermediate centers `c_k = c₀ + (k / K) • (c₁ - c₀)` (or `c₀` when `K = 0`)
  let ck : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦
    if K = 0 then c₀ else c₀ + ((k : ℝ) / (K : ℝ)) • (c₁ - c₀)
  have hck_sub : ∀ k ≤ K, closedBall (ck k) (2 * r) ⊆ Ω := by
    intro k hk x hx
    by_cases hK0 : K = 0
    · simp only [ck, hK0, ↓reduceIte] at hx; exact hc₀ hx
    · have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hK0)
      let θ : ℝ := (k : ℝ) / (K : ℝ)
      have hθ0 : 0 ≤ θ := by positivity
      have hθ1 : θ ≤ 1 := (div_le_one hK_pos).mpr (by exact_mod_cast hk)
      have h1mθ : 0 ≤ 1 - θ := sub_nonneg.mpr hθ1
      let v : EuclideanSpace ℝ (Fin n) := x - ck k
      have hv : ‖v‖ ≤ 2 * r := by simpa [v, mem_closedBall, dist_eq_norm] using hx
      have hx0 : c₀ + v ∈ Ω := hc₀ (by simpa [mem_closedBall, dist_eq_norm] using hv)
      have hx1 : c₁ + v ∈ Ω := hc₁ (by simpa [mem_closedBall, dist_eq_norm] using hv)
      have hcomb : (1 - θ) • (c₀ + v) + θ • (c₁ + v) = x := by
        simp only [smul_add, v, ck, hK0, ↓reduceIte, θ]
        ext i; simp; ring
      rw [← hcomb]
      exact hΩ hx0 hx1 h1mθ hθ0 (by ring)
  have hclaim : ∀ k ≤ K, ∀ x ∈ closedBall (ck k) r,
      c_step ^ k * s₀ - (k : ℝ) * (f₀ * dt) ≤ u x (t₁ + (k : ℝ) * dt) := by
    intro k
    induction k with
    | zero =>
      intro _ x hx
      have hck0 : ck 0 = c₀ := by simp [ck]
      rw [hck0] at hx
      simpa using hinit x hx
    | succ k ih =>
      intro hk x hx
      have hk_le : k ≤ K := Nat.le_of_succ_le hk
      have hK_ne : K ≠ 0 := by omega
      have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hK_ne)
      have hih := ih hk_le
      set sk := max 0 (c_step ^ k * s₀ - (k : ℝ) * (f₀ * dt))
      have hsk_nn : 0 ≤ sk := le_max_left _ _
      have hball_k : closedBall (ck k) (2 * r) ⊆ Ω := hck_sub k hk_le
      have htime_sub : Icc (t₁ + (k : ℝ) * dt) (t₁ + (k : ℝ) * dt + dt) ⊆
          Icc t₁ (t₁ + (K : ℝ) * dt) := fun t ht ↦
        ⟨by nlinarith [ht.1], by
          have hk1 : ((k : ℝ) + 1) ≤ (K : ℝ) := by exact_mod_cast hk
          nlinarith [ht.2]⟩
      have htime_ioo : Ioo (t₁ + (k : ℝ) * dt) (t₁ + (k : ℝ) * dt + dt) ⊆
          Ioo t₁ (t₁ + (K : ℝ) * dt) := fun t ht ↦
        ⟨by nlinarith [ht.1], by
          have hk1 : ((k : ℝ) + 1) ≤ (K : ℝ) := by exact_mod_cast hk
          nlinarith [ht.2]⟩
      have hstep_k := hstep hr hsk_nn hf₀
        (fun y hy t ht ↦ ha y (hball_k (ball_subset_closedBall hy)) t (htime_ioo ht))
        (hu_cont.mono (prod_mono hball_k htime_sub))
        (fun y hy t ht ↦ hu_cd y (hball_k (ball_subset_closedBall hy)) t (htime_ioo ht))
        (fun y hy t ht ↦ hu_diff y (hball_k (ball_subset_closedBall hy)) t (htime_ioo ht))
        (fun y hy t ht ↦ hu_nn y (hball_k hy) t (htime_sub ht))
        (fun y hy t ht ↦ hu_super y (hball_k (ball_subset_closedBall hy)) t (htime_ioo ht))
        (fun y hy ↦ max_le (hu_nn y (hball_k (closedBall_subset_closedBall (by linarith) hy))
          (t₁ + (k : ℝ) * dt) (htime_sub ⟨le_rfl, le_add_of_nonneg_right hdt.le⟩)) (hih y hy))
      have hx_in : x ∈ closedBall (ck k) ((3 / 2) * r) := by
        rw [mem_closedBall, dist_eq_norm] at hx ⊢
        have hstep_dist : ‖ck (k + 1) - ck k‖ ≤ r / 2 := by
          have hdiff : ck (k + 1) - ck k = ((1 : ℝ) / (K : ℝ)) • (c₁ - c₀) := by
            simp only [ck, hK_ne, ↓reduceIte]
            ext i; simp; ring
          rw [hdiff, norm_smul, Real.norm_of_nonneg (by positivity)]
          rw [one_div, inv_mul_le_iff₀ hK_pos]
          exact hdist
        calc ‖x - ck k‖ = ‖(x - ck (k + 1)) + (ck (k + 1) - ck k)‖ := by abel_nf
          _ ≤ ‖x - ck (k + 1)‖ + ‖ck (k + 1) - ck k‖ := norm_add_le _ _
          _ ≤ r + r / 2 := add_le_add hx hstep_dist
          _ = (3 / 2) * r := by ring
      have hres := hstep_k x hx_in
      have ht_eq : t₁ + (k : ℝ) * dt + dt = t₁ + ((k + 1 : ℕ) : ℝ) * dt := by push_cast; ring
      rw [ht_eq] at hres
      refine le_trans ?_ hres
      have h1 : c_step ^ k * s₀ - (k : ℝ) * (f₀ * dt) ≤ sk := le_max_right _ _
      have h2 : c_step * (c_step ^ k * s₀ - (k : ℝ) * (f₀ * dt)) ≤ c_step * sk :=
        mul_le_mul_of_nonneg_left h1 hc_pos.le
      have h3 : c_step * ((k : ℝ) * (f₀ * dt)) ≤ (k : ℝ) * (f₀ * dt) :=
        mul_le_of_le_one_left (by positivity) hc_le1
      rw [pow_succ', Nat.cast_succ]
      linarith
  intro x hx
  have hckK : ck K = c₁ := by
    by_cases hK0 : K = 0
    · simp only [hK0, Nat.cast_zero, zero_mul] at hdist
      have h0 : c₁ - c₀ = 0 := norm_le_zero_iff.mp hdist
      have hceq : c₀ = c₁ := (sub_eq_zero.mp h0).symm
      simp [ck, hK0, hceq]
    · simp [ck, hK0]
  exact hclaim K le_rfl x (hckK ▸ hx)

end RadiusExpansion

end TauCeti.PDE

end
