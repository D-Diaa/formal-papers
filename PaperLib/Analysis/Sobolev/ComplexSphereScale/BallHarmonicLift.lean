/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Sobolev.ComplexSphereScale.BallBridge
public import PaperLib.Analysis.Sobolev.ComplexSphereScale.BallPoisson
public import PaperLib.Analysis.Sobolev.ComplexSphereScale.BallRotation
public import PaperLib.Analysis.Sobolev.ComplexSphereScale.BallTrace
public import PaperLib.Analysis.Sobolev.ComplexSphereScale.CollarMultiplier
public import PaperLib.Analysis.Sobolev.ComplexSphereScale.SphereRotation
import Mathlib.Analysis.Analytic.Polynomial
import PaperLib.Analysis.SemilinearEllipticSplitting.RadialDivergence
import TauCeti.Analysis.MvPolynomial.Laplacian

/-!
# Higher-Order Harmonic Right Inverse and Lions--Magenes Trace Theorem

On the open unit ball $B_d = B(0, 1) \subset \mathbb{R}^{d+1}$ ($d \ge 1$) bounded by the unit
sphere $S^d = \partial B_d$, this module constructs — purely under standard Lean axioms — the
higher-order bounded harmonic right-inverse extension
`ballHarmonicLiftHigherL d s hd : H^{s+1/2}(S^d; ℂ) →L[ℂ] W^{s+1,2}(B_d; ℂ)`
and proves `lions_magenes_ball_trace_regularity_thm`:

1. `PaperLib.SphereSobolev.polyDerivMatrix`, `PaperLib.SphereSobolev.spherePolyDerivL`:
   spectral coordinate-derivative shift operators `H^{s+1}(S^d) →L[ℂ] H^s(S^d)` on solid
   harmonic expansions.
2. `PaperLib.SphereSobolev.ballHarmonicLiftHigherL`: inductive `W^{s+1,2}` reassembly via
   `exists_wkp_reassemble_bound` and `isClosed_hasWeakLineDerivOn_lp`, satisfying
   `ballTraceHigherL d s hd (ballHarmonicLiftHigherL d s hd ξ) = ξ` and
   `complexBallLaplacianL d s (ballHarmonicLiftHigherL d (s + 1) hd ξ) = 0`.
3. `PaperLib.SphereSobolev.lions_magenes_ball_trace_regularity_thm`.

* `\label{prop:css-spectral-poly-deriv}`: `PaperLib.SphereSobolev.polyDerivMatrix`,
  `PaperLib.SphereSobolev.spherePolyDerivL`,
  `PaperLib.SphereSobolev.complexBallPartialDerivL_ballHarmonicModeWkp_succ`.
* `\label{thm:css-ball-harmonic-lift}`: `PaperLib.SphereSobolev.ballHarmonicLiftHigherL`,
  `PaperLib.SphereSobolev.ballTraceHigherL_ballHarmonicLiftHigherL`,
  `PaperLib.SphereSobolev.complexBallLaplacianL_ballHarmonicLiftHigherL`,
  `PaperLib.SphereSobolev.lions_magenes_ball_trace_regularity_thm`.

## References

* J.-L. Lions and E. Magenes, *Non-Homogeneous Boundary Value Problems and Applications*,
  Vol. I, Springer, 1972, Ch. 1, Theorems 8.3 & 9.4.
* P. Grisvard, *Elliptic Problems in Nonsmooth Domains*, Pitman, 1985, Theorem 1.5.1.2 & §2.5.1.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set TauCeti TopologicalSpace Topology
open scoped ComplexInnerProductSpace ContDiff ENNReal InnerProductSpace

namespace PaperLib.SphereSobolev

private lemma contDiff_eval_poly (d : ℕ) (P : MvPolynomial (Fin (d + 1)) ℝ) :
    ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin (d + 1)) ↦ MvPolynomial.eval x P) :=
  (AnalyticOnNhd.eval_continuousLinearMap
    (EuclideanSpace.equiv (Fin (d + 1)) ℝ).toContinuousLinearMap P).contDiff

section SpectralPolyDeriv

private lemma pderiv_laplacian_eq (d : ℕ) (j : Fin (d + 1)) (P : MvPolynomial (Fin (d + 1)) ℝ) :
    MvPolynomial.laplacian (MvPolynomial.pderiv j P) =
      MvPolynomial.pderiv j (MvPolynomial.laplacian P) := by
  rw [MvPolynomial.laplacian_apply, MvPolynomial.laplacian_apply, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [MvPolynomial.pderiv_comm k j P, MvPolynomial.pderiv_comm k j (MvPolynomial.pderiv k P)]

private lemma isHomogeneous_pderiv_succ {d ℓ : ℕ} (j : Fin (d + 1))
    {P : MvPolynomial (Fin (d + 1)) ℝ} (hP : P.IsHomogeneous (ℓ + 1)) :
    (MvPolynomial.pderiv j P).IsHomogeneous ℓ := by
  intro s hs
  rw [MvPolynomial.coeff_pderiv] at hs
  have hne : P.coeff (s + Finsupp.single j 1) ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hs; exact hs rfl
  have hdeg := hP hne
  rw [Finsupp.weight_apply, Finsupp.sum_add_index' (by simp) (by intros; ring),
    Finsupp.sum_single_index (by simp)] at hdeg
  simpa [Finsupp.weight_apply] using Nat.succ.inj hdeg

private lemma pderiv_ballHarmonicPoly_mem_harmonic (d ℓ : ℕ) (j : Fin (d + 1))
    (m : Fin (Module.finrank ℝ
      (MvPolynomial.sphericalHarmonicToSphereLpSubmodule (Fin (d + 1)) (ℓ + 1)))) :
    MvPolynomial.pderiv j (ballHarmonicPoly d ⟨ℓ + 1, m⟩) ∈
      MvPolynomial.harmonicSubmodule (Fin (d + 1)) ℝ ℓ := by
  rw [MvPolynomial.mem_harmonicSubmodule_iff]
  refine ⟨isHomogeneous_pderiv_succ j (ballHarmonicPoly_isHomogeneous d ⟨ℓ + 1, m⟩), ?_⟩
  rw [pderiv_laplacian_eq, ballHarmonicPoly_laplacian, map_zero]

private lemma pderiv_ballHarmonicPoly_zero (d : ℕ) (j : Fin (d + 1))
    (m : Fin (Module.finrank ℝ
      (MvPolynomial.sphericalHarmonicToSphereLpSubmodule (Fin (d + 1)) 0))) :
    MvPolynomial.pderiv j (ballHarmonicPoly d ⟨0, m⟩) = 0 := by
  ext s
  rw [MvPolynomial.coeff_pderiv, AddMonoidAlgebra.coeff_zero]
  have h0 : (ballHarmonicPoly d ⟨0, m⟩).coeff (s + Finsupp.single j 1) = 0 := by
    by_contra hc
    have hdeg := ballHarmonicPoly_isHomogeneous d ⟨0, m⟩ hc
    rw [Finsupp.weight_apply, Finsupp.sum_add_index' (by simp) (by intros; ring),
      Finsupp.sum_single_index (by simp)] at hdeg
    simp only [Pi.one_apply, smul_eq_mul, mul_one] at hdeg
    omega
  simp [h0]

/-- Matrix entries of the coordinate partial derivative `∂_j` mapping degree-`ℓ + 1` solid
harmonics into degree-`ℓ` solid harmonics. -/
def polyDerivMatrix (d ℓ : ℕ) (j : Fin (d + 1))
    (m : Fin (Module.finrank ℝ
      (MvPolynomial.sphericalHarmonicToSphereLpSubmodule (Fin (d + 1)) (ℓ + 1))))
    (n : Fin (Module.finrank ℝ
      (MvPolynomial.sphericalHarmonicToSphereLpSubmodule (Fin (d + 1)) ℓ))) : ℝ :=
  ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
    MvPolynomial.eval θ.1 (MvPolynomial.pderiv j (ballHarmonicPoly d ⟨ℓ + 1, m⟩)) *
      sphereHarmonicBasis d ⟨ℓ, n⟩ θ
    ∂(volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere

/-- Exact expansion of `∂_j (ballHarmonicPoly d ⟨ℓ + 1, m⟩)` in the degree-`ℓ` harmonic basis. -/
theorem pderiv_ballHarmonicPoly_eq_sum (d ℓ : ℕ) (j : Fin (d + 1))
    (m : Fin (Module.finrank ℝ
      (MvPolynomial.sphericalHarmonicToSphereLpSubmodule (Fin (d + 1)) (ℓ + 1)))) :
    MvPolynomial.pderiv j (ballHarmonicPoly d ⟨ℓ + 1, m⟩) =
      ∑ n, polyDerivMatrix d ℓ j m n • ballHarmonicPoly d ⟨ℓ, n⟩ :=
  harmonicPoly_eq_sum_ballHarmonicPoly (pderiv_ballHarmonicPoly_mem_harmonic d ℓ j m)

private lemma fderiv_eval_poly_single (d : ℕ) (P : MvPolynomial (Fin (d + 1)) ℝ)
    (j : Fin (d + 1)) (x : EuclideanSpace ℝ (Fin (d + 1))) :
    fderiv ℝ (fun y : EuclideanSpace ℝ (Fin (d + 1)) ↦ MvPolynomial.eval y P) x
      (EuclideanSpace.single j (1 : ℝ)) = MvPolynomial.eval x (MvPolynomial.pderiv j P) :=
  MvPolynomial.fderiv_eval_euclidean_single P x j

private lemma integral_sphere_poly_mul_eq_sum {α ι : Type*} [MeasurableSpace α]
    [Fintype ι] [DecidableEq ι]
    {μ : Measure α} {e : ι → α → ℝ} (c₁ c₂ : ι → ℝ)
    (hint : ∀ a b, Integrable (fun θ ↦ e a θ * e b θ) μ)
    (horth : ∀ a b, ∫ θ, e a θ * e b θ ∂μ = if a = b then 1 else 0) :
    ∫ θ, (∑ a, c₁ a * e a θ) * (∑ b, c₂ b * e b θ) ∂μ = ∑ n, c₁ n * c₂ n := by
  have hexp : ∀ θ, (∑ a, c₁ a * e a θ) * (∑ b, c₂ b * e b θ) =
      ∑ a, ∑ b, (c₁ a * c₂ b) * (e a θ * e b θ) := fun θ ↦ by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    ring
  simp_rw [hexp]
  rw [integral_finsetSum _ fun a _ ↦
    integrable_finsetSum _ fun b _ ↦ (hint a b).const_mul _]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [integral_finsetSum _ fun b _ ↦ (hint a b).const_mul _]
  simp_rw [integral_const_mul, horth]
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hba; simp [Ne.symm hba]
  · intro h; exact absurd (Finset.mem_univ a) h

private lemma eval_pderiv_ballHarmonicPoly (d ℓ : ℕ) (j : Fin (d + 1))
    (m : Fin (Module.finrank ℝ
      (MvPolynomial.sphericalHarmonicToSphereLpSubmodule (Fin (d + 1)) (ℓ + 1))))
    (θ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    MvPolynomial.eval (θ.1 : Fin (d + 1) → ℝ)
      (MvPolynomial.pderiv j (ballHarmonicPoly d ⟨ℓ + 1, m⟩)) =
      ∑ n, polyDerivMatrix d ℓ j m n * sphereHarmonicBasis d ⟨ℓ, n⟩ θ := by
  have h1 := congrArg (MvPolynomial.eval (θ.1 : Fin (d + 1) → ℝ))
    (pderiv_ballHarmonicPoly_eq_sum d ℓ j m)
  refine h1.trans ((map_sum (MvPolynomial.eval (θ.1 : Fin (d + 1) → ℝ)) _ _).trans ?_)
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hbasis : MvPolynomial.eval (θ.1 : Fin (d + 1) → ℝ)
      (ballHarmonicPoly d ⟨ℓ, n⟩) = sphereHarmonicBasis d ⟨ℓ, n⟩ θ := by
    have h2 := congrArg (fun f : C(sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1, ℝ) ↦ f θ)
      (sphereEval_ballHarmonicPoly d ⟨ℓ, n⟩)
    exact (MvPolynomial.sphereEval_apply (ballHarmonicPoly d ⟨ℓ, n⟩) θ).symm.trans h2
  exact (congrArg (MvPolynomial.eval (θ.1 : Fin (d + 1) → ℝ))
    (MvPolynomial.smul_eq_C_mul _ _)).trans
    ((map_mul (MvPolynomial.eval (θ.1 : Fin (d + 1) → ℝ)) _ _).trans
      ((congrArg (· * _) (MvPolynomial.eval_C _)).trans (congrArg (_ * ·) hbasis)))

private lemma integral_ball_sum_pderiv_eq_polar {d ℓ : ℕ}
    (P₁ P₂ : MvPolynomial (Fin (d + 1)) ℝ)
    (hP₁ : P₁.IsHomogeneous (ℓ + 1)) (hP₂ : P₂.IsHomogeneous (ℓ + 1)) :
    ∫ x in ball (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
        ∑ j : Fin (d + 1),
          MvPolynomial.eval x (MvPolynomial.pderiv j P₁) *
            MvPolynomial.eval x (MvPolynomial.pderiv j P₂) =
      (2 * (ℓ : ℝ) + d + 1)⁻¹ *
        ∑ j : Fin (d + 1),
          ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
            MvPolynomial.eval θ.1 (MvPolynomial.pderiv j P₁) *
              MvPolynomial.eval θ.1 (MvPolynomial.pderiv j P₂)
            ∂(volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere := by
  have hint_ball : IntegrableOn (fun x : EuclideanSpace ℝ (Fin (d + 1)) ↦
      ∑ j : Fin (d + 1),
        MvPolynomial.eval x (MvPolynomial.pderiv j P₁) *
          MvPolynomial.eval x (MvPolynomial.pderiv j P₂)) (ball 0 1) volume :=
    integrable_finsetSum Finset.univ fun j _ ↦
      (((contDiff_eval_poly d (MvPolynomial.pderiv j P₁)).continuous.mul
          (contDiff_eval_poly d (MvPolynomial.pderiv j P₂)).continuous).continuousOn
        |>.integrableOn_compact (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall
  rw [TauCeti.setIntegral_ball_eq_polar (Nat.succ_pos d) hint_ball]
  have hslice : ∀ r ∈ Ioo (0 : ℝ) 1,
      r ^ (d + 1 - 1) * (∫ θ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
        ∑ j : Fin (d + 1),
          MvPolynomial.eval (r • θ.1) (MvPolynomial.pderiv j P₁) *
            MvPolynomial.eval (r • θ.1) (MvPolynomial.pderiv j P₂)
        ∂(volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere) =
      r ^ (2 * ℓ + d) *
        (∫ θ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
          ∑ j : Fin (d + 1),
            MvPolynomial.eval θ.1 (MvPolynomial.pderiv j P₁) *
              MvPolynomial.eval θ.1 (MvPolynomial.pderiv j P₂)
          ∂(volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere) := fun r _ ↦ by
    have hsph : ∀ θ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
        (∑ j : Fin (d + 1),
          MvPolynomial.eval (r • θ.1) (MvPolynomial.pderiv j P₁) *
            MvPolynomial.eval (r • θ.1) (MvPolynomial.pderiv j P₂)) =
        r ^ (2 * ℓ) * (∑ j : Fin (d + 1),
          MvPolynomial.eval θ.1 (MvPolynomial.pderiv j P₁) *
            MvPolynomial.eval θ.1 (MvPolynomial.pderiv j P₂)) := fun θ ↦ by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hc : (⇑(r • θ.1) : Fin (d + 1) → ℝ) = r • (⇑θ.1 : Fin (d + 1) → ℝ) := rfl
      have hp1 := isHomogeneous_pderiv_succ j hP₁
      have hp2 := isHomogeneous_pderiv_succ j hP₂
      change MvPolynomial.eval (⇑(r • θ.1)) (MvPolynomial.pderiv j P₁) *
        MvPolynomial.eval (⇑(r • θ.1)) (MvPolynomial.pderiv j P₂) = _
      rw [hc, hp1.eval_smul, hp2.eval_smul]
      have hpow : r ^ ℓ * r ^ ℓ = r ^ (2 * ℓ) := by rw [← pow_add, two_mul]
      have hmul_eq : ∀ a b : ℝ, (r ^ ℓ * a) * (r ^ ℓ * b) = (r ^ ℓ * r ^ ℓ) * (a * b) :=
        fun a b ↦ by ring
      rw [hmul_eq, hpow]
    simp_rw [hsph, integral_const_mul]
    rw [Nat.add_sub_cancel, ← mul_assoc, ← pow_add, add_comm d (2 * ℓ)]
  rw [setIntegral_congr_fun measurableSet_Ioo hslice, integral_mul_const]
  have hrad_int : ∫ r in Ioo (0 : ℝ) 1, r ^ (2 * ℓ + d) = (2 * (ℓ : ℝ) + d + 1)⁻¹ := by
    rw [← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
      integral_pow]
    have h0 : (0 : ℝ) ^ (2 * ℓ + d + 1) = 0 := zero_pow (Nat.succ_ne_zero _)
    rw [one_pow, h0, sub_zero, one_div]
    push_cast; ring
  rw [hrad_int]
  congr 1
  have hint_j : ∀ j : Fin (d + 1),
      Integrable (fun θ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ↦
        MvPolynomial.eval θ.1 (MvPolynomial.pderiv j P₁) *
          MvPolynomial.eval θ.1 (MvPolynomial.pderiv j P₂))
        (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere := fun j ↦
    (((contDiff_eval_poly d (MvPolynomial.pderiv j P₁)).continuous.comp
        continuous_subtype_val).mul
      ((contDiff_eval_poly d (MvPolynomial.pderiv j P₂)).continuous.comp
        continuous_subtype_val)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  exact integral_finsetSum _ fun j _ ↦ hint_j j

private lemma inner_gradient_eval_poly_eq_sum_pderiv {d : ℕ}
    (P₁ P₂ : MvPolynomial (Fin (d + 1)) ℝ) (x : EuclideanSpace ℝ (Fin (d + 1))) :
    ⟪_root_.gradient (fun y : EuclideanSpace ℝ (Fin (d + 1)) ↦ MvPolynomial.eval y P₁) x,
      _root_.gradient (fun y : EuclideanSpace ℝ (Fin (d + 1)) ↦ MvPolynomial.eval y P₂) x⟫_ℝ =
    ∑ j : Fin (d + 1),
      MvPolynomial.eval x (MvPolynomial.pderiv j P₁) *
        MvPolynomial.eval x (MvPolynomial.pderiv j P₂) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, star_trivial]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hgrad : ∀ P : MvPolynomial (Fin (d + 1)) ℝ,
      (_root_.gradient (fun y : EuclideanSpace ℝ (Fin (d + 1)) ↦ MvPolynomial.eval y P) x) j =
        MvPolynomial.eval x (MvPolynomial.pderiv j P) := fun P ↦ by
    have hs : (_root_.gradient (fun y : EuclideanSpace ℝ (Fin (d + 1)) ↦
          MvPolynomial.eval y P) x) j =
        ⟪_root_.gradient (fun y : EuclideanSpace ℝ (Fin (d + 1)) ↦ MvPolynomial.eval y P) x,
          EuclideanSpace.single j (1 : ℝ)⟫_ℝ := by
      simpa using (EuclideanSpace.inner_single_right j (1 : ℝ)
        (_root_.gradient (fun y : EuclideanSpace ℝ (Fin (d + 1)) ↦
          MvPolynomial.eval y P) x)).symm
    rw [hs, inner_gradient_left, fderiv_eval_poly_single]
  rw [hgrad P₁, hgrad P₂, mul_comm]

private lemma integral_ball_grad_ballHarmonicPoly_eq (d ℓ : ℕ)
    (m₁ m₂ : Fin (Module.finrank ℝ
      (MvPolynomial.sphericalHarmonicToSphereLpSubmodule (Fin (d + 1)) (ℓ + 1)))) :
    ∫ x in ball (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
        ⟪_root_.gradient (fun y : EuclideanSpace ℝ (Fin (d + 1)) ↦
            MvPolynomial.eval y (ballHarmonicPoly d ⟨ℓ + 1, m₁⟩)) x,
          _root_.gradient (fun y : EuclideanSpace ℝ (Fin (d + 1)) ↦
            MvPolynomial.eval y (ballHarmonicPoly d ⟨ℓ + 1, m₂⟩)) x⟫_ℝ =
      if m₁ = m₂ then (ℓ + 1 : ℝ) else 0 := by
  have h1 := congrArg Complex.re (inner_ballHarmonicMode_grad d ⟨ℓ + 1, m₁⟩ ⟨ℓ + 1, m₂⟩)
  have hgrad0 : W1p.gradient (0 : W1p (volume : Measure (EuclideanSpace ℝ (Fin (d + 1))))
      (unitBallOpens d) 2) = 0 := by
    rw [← W1p.gradientL_apply, map_zero]
  rw [complexBallBilinearGrad_re, ballHarmonicMode_im, ballHarmonicMode_im, hgrad0,
    inner_zero_left, sub_zero, L2.inner_def] at h1
  change ∫ x in ball (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
      ⟪W1p.gradient (ballHarmonicMode d ⟨ℓ + 1, m₁⟩).re x,
        W1p.gradient (ballHarmonicMode d ⟨ℓ + 1, m₂⟩).re x⟫_ℝ = _ at h1
  have hcongr : ∫ x in ball (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
      ⟪W1p.gradient (ballHarmonicMode d ⟨ℓ + 1, m₁⟩).re x,
        W1p.gradient (ballHarmonicMode d ⟨ℓ + 1, m₂⟩).re x⟫_ℝ =
      ∫ x in ball (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
        ⟪_root_.gradient (fun y : EuclideanSpace ℝ (Fin (d + 1)) ↦
            MvPolynomial.eval y (ballHarmonicPoly d ⟨ℓ + 1, m₁⟩)) x,
          _root_.gradient (fun y : EuclideanSpace ℝ (Fin (d + 1)) ↦
            MvPolynomial.eval y (ballHarmonicPoly d ⟨ℓ + 1, m₂⟩)) x⟫_ℝ := by
    refine setIntegral_congr_ae measurableSet_ball ?_
    filter_upwards [(ae_restrict_iff' measurableSet_ball).mp
        (ballHarmonicMode_re_gradient_ae d ⟨ℓ + 1, m₁⟩),
      (ae_restrict_iff' measurableSet_ball).mp
        (ballHarmonicMode_re_gradient_ae d ⟨ℓ + 1, m₂⟩)] with x hx1 hx2 hx
    rw [hx1 hx, hx2 hx]
  rw [← hcongr, h1]
  by_cases hm : m₁ = m₂
  · subst hm; simp
  · have hne : (⟨ℓ + 1, m₁⟩ : SphereHarmonicIdx d) ≠ ⟨ℓ + 1, m₂⟩ := fun h ↦ hm (by cases h; rfl)
    simp [hm, hne]

/-- Exact column-orthogonality identity for `polyDerivMatrix`:
`∑_j ∑_n D_{j,ℓ}(m₁, n) D_{j,ℓ}(m₂, n) = δ_{m₁, m₂} (ℓ + 1)(2ℓ + d + 1)`. -/
theorem sum_polyDerivMatrix_mul (d ℓ : ℕ)
    (m₁ m₂ : Fin (Module.finrank ℝ
      (MvPolynomial.sphericalHarmonicToSphereLpSubmodule (Fin (d + 1)) (ℓ + 1)))) :
    ∑ j : Fin (d + 1), ∑ n, polyDerivMatrix d ℓ j m₁ n * polyDerivMatrix d ℓ j m₂ n =
      if m₁ = m₂ then ((ℓ + 1 : ℝ) * (2 * (ℓ : ℝ) + d + 1)) else 0 := by
  let E := EuclideanSpace ℝ (Fin (d + 1))
  let P₁ := ballHarmonicPoly d ⟨ℓ + 1, m₁⟩
  let P₂ := ballHarmonicPoly d ⟨ℓ + 1, m₂⟩
  have hgrad_inner := integral_ball_grad_ballHarmonicPoly_eq d ℓ m₁ m₂
  have hpolar : ∫ x in ball (0 : E) 1,
      ⟪_root_.gradient (fun y : E ↦ MvPolynomial.eval y P₁) x,
        _root_.gradient (fun y : E ↦ MvPolynomial.eval y P₂) x⟫_ℝ =
      (2 * (ℓ : ℝ) + d + 1)⁻¹ *
        ∑ j : Fin (d + 1), ∑ n, polyDerivMatrix d ℓ j m₁ n * polyDerivMatrix d ℓ j m₂ n := by
    rw [setIntegral_congr_fun measurableSet_ball fun x _ ↦
      inner_gradient_eval_poly_eq_sum_pderiv P₁ P₂ x]
    rw [integral_ball_sum_pderiv_eq_polar P₁ P₂
      (ballHarmonicPoly_isHomogeneous d ⟨ℓ + 1, m₁⟩)
      (ballHarmonicPoly_isHomogeneous d ⟨ℓ + 1, m₂⟩)]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have heq_j : ∫ θ : sphere (0 : E) 1,
        MvPolynomial.eval θ.1 (MvPolynomial.pderiv j P₁) *
          MvPolynomial.eval θ.1 (MvPolynomial.pderiv j P₂) ∂(volume : Measure E).toSphere =
        ∫ θ : sphere (0 : E) 1,
          (∑ n, polyDerivMatrix d ℓ j m₁ n * sphereHarmonicBasis d ⟨ℓ, n⟩ θ) *
            (∑ n, polyDerivMatrix d ℓ j m₂ n * sphereHarmonicBasis d ⟨ℓ, n⟩ θ)
          ∂(volume : Measure E).toSphere :=
      integral_congr_ae (ae_of_all _ fun θ ↦ by
        exact congrArg₂ (· * ·) (eval_pderiv_ballHarmonicPoly d ℓ j m₁ θ)
          (eval_pderiv_ballHarmonicPoly d ℓ j m₂ θ))
    refine heq_j.trans (integral_sphere_poly_mul_eq_sum
      (e := fun n θ ↦ sphereHarmonicBasis d ⟨ℓ, n⟩ θ)
      (polyDerivMatrix d ℓ j m₁) (polyDerivMatrix d ℓ j m₂)
      (fun a b ↦ ((sphereHarmonicBasis d ⟨ℓ, a⟩).continuous.mul
        (sphereHarmonicBasis d ⟨ℓ, b⟩).continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      fun a b ↦ ?_)
    have h := integral_sphereHarmonicBasis_mul d ⟨ℓ, a⟩ ⟨ℓ, b⟩
    by_cases hab : a = b
    · subst hab; simpa using h
    · have hne : (⟨ℓ, a⟩ : SphereHarmonicIdx d) ≠ ⟨ℓ, b⟩ := fun heq ↦ hab (by cases heq; rfl)
      simpa [hab, hne] using h
  have hpos : (0 : ℝ) < 2 * (ℓ : ℝ) + d + 1 := by positivity
  have hcombined : (2 * (ℓ : ℝ) + d + 1)⁻¹ *
      ∑ j : Fin (d + 1), ∑ n, polyDerivMatrix d ℓ j m₁ n * polyDerivMatrix d ℓ j m₂ n =
      if m₁ = m₂ then (ℓ + 1 : ℝ) else 0 :=
    hpolar.symm.trans hgrad_inner
  have hmul := congrArg ((2 * (ℓ : ℝ) + d + 1) * ·) hcombined
  rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul] at hmul
  refine hmul.trans ?_
  split_ifs <;> ring

/-- Spectral coordinate-derivative shift on spherical harmonic coefficients:
`(spherePolyDerivCoeff d j ξ) ⟨ℓ, n⟩ = ∑ m, D_{j,ℓ}(m, n) * ξ ⟨ℓ + 1, m⟩`. -/
def spherePolyDerivCoeff (d : ℕ) (j : Fin (d + 1)) (ξ : SphereHarmonicIdx d → ℂ) :
    SphereHarmonicIdx d → ℂ :=
  fun idx ↦ ∑ m, (polyDerivMatrix d idx.1 j m idx.2 : ℂ) * ξ ⟨idx.1 + 1, m⟩

theorem spherePolyDerivCoeff_apply (d : ℕ) (j : Fin (d + 1)) (ξ : SphereHarmonicIdx d → ℂ)
    (ℓ : ℕ) (n : Fin (Module.finrank ℝ
      (MvPolynomial.sphericalHarmonicToSphereLpSubmodule (Fin (d + 1)) ℓ))) :
    spherePolyDerivCoeff d j ξ ⟨ℓ, n⟩ =
      ∑ m, (polyDerivMatrix d ℓ j m n : ℂ) * ξ ⟨ℓ + 1, m⟩ := by
  rw [spherePolyDerivCoeff]

private lemma spherePolyDerivCoeff_add (d : ℕ) (j : Fin (d + 1))
    (ξ η : SphereHarmonicIdx d → ℂ) :
    spherePolyDerivCoeff d j (ξ + η) =
      spherePolyDerivCoeff d j ξ + spherePolyDerivCoeff d j η := by
  ext idx
  simp only [spherePolyDerivCoeff, Pi.add_apply, mul_add, Finset.sum_add_distrib]

private lemma spherePolyDerivCoeff_smul (d : ℕ) (j : Fin (d + 1)) (c : ℂ)
    (ξ : SphereHarmonicIdx d → ℂ) :
    spherePolyDerivCoeff d j (c • ξ) = c • spherePolyDerivCoeff d j ξ := by
  ext idx
  simp only [spherePolyDerivCoeff, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun m _ ↦ by ring

private lemma sum_norm_sq_linear_map_abstract {ι₁ ι₂ κ : Type*} [Fintype ι₁] [Fintype ι₂]
    [Fintype κ] [DecidableEq ι₁] (D : κ → ι₁ → ι₂ → ℝ) (c : ι₁ → ℂ) (lam : ℝ)
    (hD : ∀ m₁ m₂, ∑ j : κ, ∑ n : ι₂, D j m₁ n * D j m₂ n = if m₁ = m₂ then lam else 0) :
    ∑ j : κ, ∑ n : ι₂, ‖∑ m : ι₁, (D j m n : ℂ) * c m‖ ^ 2 =
      lam * ∑ m : ι₁, ‖c m‖ ^ 2 := by
  have hnorm_sq : ∀ (j : κ) (n : ι₂),
      ‖∑ m : ι₁, (D j m n : ℂ) * c m‖ ^ 2 =
        ∑ m₁ : ι₁, ∑ m₂ : ι₁, (D j m₁ n * D j m₂ n) * ((starRingEnd ℂ) (c m₁) * c m₂).re := by
    intro j n
    let z : ℂ := ∑ m : ι₁, (D j m n : ℂ) * c m
    have hz : ((‖z‖ ^ 2 : ℝ) : ℂ) = (starRingEnd ℂ) z * z := by
      rw [Complex.conj_mul', Complex.ofReal_pow]
    have hre := congrArg Complex.re hz
    simp only [Complex.ofReal_re] at hre
    rw [hre]
    have hprod : (starRingEnd ℂ) z * z =
        ∑ m₁ : ι₁, ∑ m₂ : ι₁,
          ((D j m₁ n * D j m₂ n : ℝ) : ℂ) * ((starRingEnd ℂ) (c m₁) * c m₂) := by
      simp only [z, map_sum, map_mul, Complex.conj_ofReal]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun m₁ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m₂ _ ↦ ?_
      push_cast; ring
    rw [hprod, Complex.re_sum]
    refine Finset.sum_congr rfl fun m₁ _ ↦ ?_
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun m₂ _ ↦ ?_
    simp [Complex.mul_re]
  simp_rw [hnorm_sq]
  rw [Finset.sum_comm]
  have hswap : ∀ (f : κ → ι₂ → ι₁ → ι₁ → ℝ),
      ∑ n : ι₂, ∑ j : κ, ∑ m₁ : ι₁, ∑ m₂ : ι₁, f j n m₁ m₂ =
      ∑ m₁ : ι₁, ∑ m₂ : ι₁, ∑ j : κ, ∑ n : ι₂, f j n m₁ m₂ := fun f ↦ by
    trans (∑ j : κ, ∑ n : ι₂, ∑ m₁ : ι₁, ∑ m₂ : ι₁, f j n m₁ m₂)
    · exact Finset.sum_comm
    · trans (∑ j : κ, ∑ m₁ : ι₁, ∑ m₂ : ι₁, ∑ n : ι₂, f j n m₁ m₂)
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m₁ _ ↦ Finset.sum_comm
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m₁ _ ↦ Finset.sum_comm
  rw [hswap]
  simp_rw [← Finset.sum_mul, hD]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m₁ _ ↦ ?_
  rw [Finset.sum_eq_single m₁]
  · simp only [↓reduceIte]
    have hmul : ((starRingEnd ℂ) (c m₁) * c m₁).re = ‖c m₁‖ ^ 2 := by
      rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    rw [hmul]
  · intro m₂ _ hm2; simp [Ne.symm hm2]
  · intro h; exact absurd (Finset.mem_univ m₁) h

private lemma sum_norm_sq_spherePolyDerivCoeff_degree (d ℓ : ℕ) (ξ : SphereHarmonicIdx d → ℂ) :
    ∑ j : Fin (d + 1), ∑ n, ‖spherePolyDerivCoeff d j ξ ⟨ℓ, n⟩‖ ^ 2 =
      ((ℓ + 1 : ℝ) * (2 * (ℓ : ℝ) + d + 1)) * ∑ m, ‖ξ ⟨ℓ + 1, m⟩‖ ^ 2 :=
  sum_norm_sq_linear_map_abstract (polyDerivMatrix d ℓ) (fun m ↦ ξ ⟨ℓ + 1, m⟩)
    ((ℓ + 1 : ℝ) * (2 * (ℓ : ℝ) + d + 1)) (sum_polyDerivMatrix_mul d ℓ)

private lemma summable_degree_iff_local {d : ℕ} (f : SphereHarmonicIdx d → ℝ)
    (hf : ∀ idx, 0 ≤ f idx) :
    Summable f ↔ Summable (fun ℓ : ℕ ↦ ∑ m, f ⟨ℓ, m⟩) := by
  constructor
  · intro h
    exact (Summable.sigma h).congr fun ℓ ↦ tsum_fintype (fun m ↦ f ⟨ℓ, m⟩)
  · intro h
    refine summable_of_sum_le (c := ∑' ℓ : ℕ, ∑ m, f ⟨ℓ, m⟩) hf fun F ↦ ?_
    let S : Finset ℕ := F.image Sigma.fst
    have hsub : F ⊆ S.sigma fun _ ↦ Finset.univ := fun idx hidx ↦ by
      simp only [Finset.mem_sigma, Finset.mem_image, Finset.mem_univ, and_true, S]
      exact ⟨idx, hidx, rfl⟩
    calc ∑ idx ∈ F, f idx
        ≤ ∑ idx ∈ S.sigma (fun _ ↦ Finset.univ), f idx :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun idx _ _ ↦ hf idx
      _ = ∑ ℓ ∈ S, ∑ m, f ⟨ℓ, m⟩ := Finset.sum_sigma _ _ _
      _ ≤ ∑' ℓ : ℕ, ∑ m, f ⟨ℓ, m⟩ :=
          h.sum_le_tsum S fun ℓ _ ↦ Finset.sum_nonneg fun m _ ↦ hf _

private lemma tsum_eq_tsum_degree_local {d : ℕ} (f : SphereHarmonicIdx d → ℝ) (hf : Summable f) :
    ∑' idx : SphereHarmonicIdx d, f idx = ∑' ℓ : ℕ, ∑ m, f ⟨ℓ, m⟩ := by
  rw [hf.tsum_sigma' (fun ℓ ↦ (hasSum_fintype (fun m ↦ f ⟨ℓ, m⟩)).summable)]
  exact tsum_congr fun ℓ ↦ tsum_fintype _

private lemma degree_polyDeriv_le_two_mul {d ℓ : ℕ} {s : ℝ} (hs : 0 ≤ s) (hd : 1 ≤ d)
    (j : Fin (d + 1)) (ξ : SphereHarmonicIdx d → ℂ) :
    ∑ n, (sphereWeight d ⟨ℓ, n⟩) ^ s * ‖spherePolyDerivCoeff d j ξ ⟨ℓ, n⟩‖ ^ 2 ≤
      2 * ∑ m, (sphereWeight d ⟨ℓ + 1, m⟩) ^ (s + 1) * ‖ξ ⟨ℓ + 1, m⟩‖ ^ 2 := by
  let w₀ : ℝ := (1 + sphereEigenvalue d ℓ) ^ s
  let w₁ : ℝ := (1 + sphereEigenvalue d (ℓ + 1)) ^ s
  have hw₀_nn : 0 ≤ w₀ := Real.rpow_nonneg (by linarith [sphereEigenvalue_nonneg d ℓ]) s
  have hw_le : w₀ ≤ w₁ := by
    refine Real.rpow_le_rpow (by linarith [sphereEigenvalue_nonneg d ℓ]) ?_ hs
    rw [sphereEigenvalue_def, sphereEigenvalue_def]
    have hd' : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
    have hℓ : (0 : ℝ) ≤ (ℓ : ℝ) := Nat.cast_nonneg ℓ
    push_cast; nlinarith
  have hfac_le : (ℓ + 1 : ℝ) * (2 * (ℓ : ℝ) + d + 1) ≤
      2 * (1 + sphereEigenvalue d (ℓ + 1)) := by
    rw [sphereEigenvalue_def]
    have hd' : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
    have hℓ : (0 : ℝ) ≤ (ℓ : ℝ) := Nat.cast_nonneg ℓ
    push_cast; nlinarith
  have h1 : ∀ n, (sphereWeight d ⟨ℓ, n⟩) ^ s = w₀ := fun _ ↦ rfl
  have h2 : ∀ m, (sphereWeight d ⟨ℓ + 1, m⟩) ^ (s + 1) =
      w₁ * (1 + sphereEigenvalue d (ℓ + 1)) := fun m ↦ by
    rw [Real.rpow_add (sphereWeight_pos d ⟨ℓ + 1, m⟩), Real.rpow_one]; rfl
  have hle_j : ∑ n, ‖spherePolyDerivCoeff d j ξ ⟨ℓ, n⟩‖ ^ 2 ≤
      ∑ k : Fin (d + 1), ∑ n, ‖spherePolyDerivCoeff d k ξ ⟨ℓ, n⟩‖ ^ 2 :=
    Finset.single_le_sum
      (f := fun k : Fin (d + 1) ↦ ∑ n, ‖spherePolyDerivCoeff d k ξ ⟨ℓ, n⟩‖ ^ 2)
      (fun k _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
  have hsum_nn : 0 ≤ ∑ m, ‖ξ ⟨ℓ + 1, m⟩‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  calc ∑ n, (sphereWeight d ⟨ℓ, n⟩) ^ s * ‖spherePolyDerivCoeff d j ξ ⟨ℓ, n⟩‖ ^ 2
      = w₀ * ∑ n, ‖spherePolyDerivCoeff d j ξ ⟨ℓ, n⟩‖ ^ 2 := by
        simp_rw [h1, Finset.mul_sum]
    _ ≤ w₀ * (((ℓ + 1 : ℝ) * (2 * (ℓ : ℝ) + d + 1)) * ∑ m, ‖ξ ⟨ℓ + 1, m⟩‖ ^ 2) := by
        rw [← sum_norm_sq_spherePolyDerivCoeff_degree d ℓ ξ]
        exact mul_le_mul_of_nonneg_left hle_j hw₀_nn
    _ ≤ w₁ * ((2 * (1 + sphereEigenvalue d (ℓ + 1))) * ∑ m, ‖ξ ⟨ℓ + 1, m⟩‖ ^ 2) := by
        have hpos1 : 0 ≤ (ℓ + 1 : ℝ) * (2 * (ℓ : ℝ) + d + 1) := by positivity
        have hpos2 : 0 ≤ 2 * (1 + sphereEigenvalue d (ℓ + 1)) := by
          linarith [sphereEigenvalue_nonneg d (ℓ + 1)]
        have hstep1 : w₀ * ((ℓ + 1 : ℝ) * (2 * (ℓ : ℝ) + d + 1)) ≤
            w₁ * (2 * (1 + sphereEigenvalue d (ℓ + 1))) :=
          mul_le_mul hw_le hfac_le hpos1 (hw₀_nn.trans hw_le)
        rw [← mul_assoc w₀, ← mul_assoc w₁]
        exact mul_le_mul_of_nonneg_right hstep1 hsum_nn
    _ = 2 * ∑ m, (sphereWeight d ⟨ℓ + 1, m⟩) ^ (s + 1) * ‖ξ ⟨ℓ + 1, m⟩‖ ^ 2 := by
        simp_rw [h2, ← Finset.mul_sum]; ring

private lemma summable_of_le_two_mul_succ {a b : ℕ → ℝ} (ha : ∀ ℓ, 0 ≤ a ℓ)
    (hle : ∀ ℓ, a ℓ ≤ 2 * b (ℓ + 1)) (hb : Summable b) : Summable a :=
  Summable.of_nonneg_of_le ha hle (((summable_nat_add_iff 1).mpr hb).mul_left 2)

private lemma tsum_le_two_mul_tsum_of_le_succ {a b : ℕ → ℝ} (hb0 : 0 ≤ b 0)
    (hle : ∀ ℓ, a ℓ ≤ 2 * b (ℓ + 1)) (ha_sum : Summable a) (hb_sum : Summable b) :
    ∑' ℓ, a ℓ ≤ 2 * ∑' ℓ, b ℓ := by
  have hb_shift : Summable (fun ℓ ↦ 2 * b (ℓ + 1)) :=
    ((summable_nat_add_iff 1).mpr hb_sum).mul_left 2
  have h1 : ∑' ℓ, a ℓ ≤ ∑' ℓ, 2 * b (ℓ + 1) := ha_sum.tsum_le_tsum hle hb_shift
  have hsplit : ∑' ℓ, 2 * b ℓ = 2 * b 0 + ∑' ℓ, 2 * b (ℓ + 1) :=
    (hb_sum.mul_left 2).tsum_eq_zero_add
  rw [← tsum_mul_left]
  linarith

private lemma memSphereHs_spherePolyDerivCoeff {d : ℕ} {s : ℝ} (hs : 0 ≤ s) (hd : 1 ≤ d)
    (j : Fin (d + 1)) (u : SphereHs d (s + 1)) :
    MemSphereHs d s (spherePolyDerivCoeff d j u.coeff) := by
  rw [memSphereHs_def]
  have hnn : ∀ idx, 0 ≤ (sphereWeight d idx) ^ s *
      ‖spherePolyDerivCoeff d j u.coeff idx‖ ^ 2 := fun idx ↦
    mul_nonneg (Real.rpow_nonneg (sphereWeight_pos d idx).le s) (sq_nonneg _)
  rw [summable_degree_iff_local
    (fun idx ↦ (sphereWeight d idx) ^ s * ‖spherePolyDerivCoeff d j u.coeff idx‖ ^ 2) hnn]
  have hu_mem : Summable fun idx : SphereHarmonicIdx d ↦
      (sphereWeight d idx) ^ (s + 1) * ‖u.coeff idx‖ ^ 2 :=
    (memSphereHs_def d (s + 1) u.coeff).mp u.mem
  have hu_deg : Summable fun ℓ : ℕ ↦
      ∑ m, (sphereWeight d ⟨ℓ, m⟩) ^ (s + 1) * ‖u.coeff ⟨ℓ, m⟩‖ ^ 2 :=
    (summable_degree_iff_local (fun idx ↦ (sphereWeight d idx) ^ (s + 1) * ‖u.coeff idx‖ ^ 2)
      fun idx ↦ mul_nonneg (Real.rpow_nonneg (sphereWeight_pos d idx).le _) (sq_nonneg _)).mp hu_mem
  exact summable_of_le_two_mul_succ (fun ℓ ↦ Finset.sum_nonneg fun _ _ ↦ hnn _)
    (fun ℓ ↦ degree_polyDeriv_le_two_mul hs hd j u.coeff) hu_deg

private lemma norm_spherePolyDerivCoeff_le {d : ℕ} {s : ℝ} (hs : 0 ≤ s) (hd : 1 ≤ d)
    (j : Fin (d + 1)) (u : SphereHs d (s + 1)) :
    ‖(⟨spherePolyDerivCoeff d j u.coeff,
      memSphereHs_spherePolyDerivCoeff hs hd j u⟩ : SphereHs d s)‖ ≤ Real.sqrt 2 * ‖u‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, Real.sq_sqrt (by norm_num)]
  have hmem : Summable fun idx : SphereHarmonicIdx d ↦
      (sphereWeight d idx) ^ s * ‖spherePolyDerivCoeff d j u.coeff idx‖ ^ 2 :=
    (memSphereHs_def d s _).mp (memSphereHs_spherePolyDerivCoeff hs hd j u)
  have hu_mem : Summable fun idx : SphereHarmonicIdx d ↦
      (sphereWeight d idx) ^ (s + 1) * ‖u.coeff idx‖ ^ 2 :=
    (memSphereHs_def d (s + 1) u.coeff).mp u.mem
  rw [SphereHs.norm_sq_eq_tsum, SphereHs.norm_sq_eq_tsum,
    tsum_eq_tsum_degree_local
      (fun idx ↦ (sphereWeight d idx) ^ s * ‖spherePolyDerivCoeff d j u.coeff idx‖ ^ 2) hmem,
    tsum_eq_tsum_degree_local
      (fun idx ↦ (sphereWeight d idx) ^ (s + 1) * ‖u.coeff idx‖ ^ 2) hu_mem]
  have h1 : Summable fun ℓ : ℕ ↦
      ∑ n, (sphereWeight d ⟨ℓ, n⟩) ^ s * ‖spherePolyDerivCoeff d j u.coeff ⟨ℓ, n⟩‖ ^ 2 :=
    (summable_degree_iff_local
      (fun idx ↦ (sphereWeight d idx) ^ s * ‖spherePolyDerivCoeff d j u.coeff idx‖ ^ 2)
      fun idx ↦ mul_nonneg (Real.rpow_nonneg (sphereWeight_pos d idx).le s) (sq_nonneg _)).mp hmem
  have hu_deg : Summable fun ℓ : ℕ ↦
      ∑ m, (sphereWeight d ⟨ℓ, m⟩) ^ (s + 1) * ‖u.coeff ⟨ℓ, m⟩‖ ^ 2 :=
    (summable_degree_iff_local (fun idx ↦ (sphereWeight d idx) ^ (s + 1) * ‖u.coeff idx‖ ^ 2)
      fun idx ↦ mul_nonneg (Real.rpow_nonneg (sphereWeight_pos d idx).le _) (sq_nonneg _)).mp hu_mem
  have hb0 : 0 ≤ ∑ m, (sphereWeight d ⟨0, m⟩) ^ (s + 1) * ‖u.coeff ⟨0, m⟩‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦
      mul_nonneg (Real.rpow_nonneg (sphereWeight_pos d _).le _) (sq_nonneg _)
  exact tsum_le_two_mul_tsum_of_le_succ hb0
    (fun ℓ ↦ degree_polyDeriv_le_two_mul hs hd j u.coeff) h1 hu_deg

/-- Bounded `ℂ`-linear spectral coordinate-derivative operator
`spherePolyDerivL d s hs hd j : H^{s+1}(S^d; ℂ) →L[ℂ] H^s(S^d; ℂ)` (`s ≥ 0`, `d ≥ 1`). -/
def spherePolyDerivL (d : ℕ) (s : ℝ) (hs : 0 ≤ s) (hd : 1 ≤ d) (j : Fin (d + 1)) :
    SphereHs d (s + 1) →L[ℂ] SphereHs d s :=
  LinearMap.mkContinuous
    { toFun := fun u ↦
        ⟨spherePolyDerivCoeff d j u.coeff, memSphereHs_spherePolyDerivCoeff hs hd j u⟩
      map_add' := fun u v ↦ SphereHs.ext (spherePolyDerivCoeff_add d j u.coeff v.coeff)
      map_smul' := fun c u ↦ SphereHs.ext (spherePolyDerivCoeff_smul d j c u.coeff) }
    (Real.sqrt 2)
    (norm_spherePolyDerivCoeff_le hs hd j)

@[simp]
theorem coeff_spherePolyDerivL (d : ℕ) (s : ℝ) (hs : 0 ≤ s) (hd : 1 ≤ d) (j : Fin (d + 1))
    (u : SphereHs d (s + 1)) (idx : SphereHarmonicIdx d) :
    (spherePolyDerivL d s hs hd j u).coeff idx = spherePolyDerivCoeff d j u.coeff idx := by
  rw [spherePolyDerivL]; rfl

private lemma spherePolyDerivL_basisVec_zero (d : ℕ) (s : ℝ) (hs : 0 ≤ s) (hd : 1 ≤ d)
    (j : Fin (d + 1)) (m : Fin (Module.finrank ℝ
      (MvPolynomial.sphericalHarmonicToSphereLpSubmodule (Fin (d + 1)) 0))) :
    spherePolyDerivL d s hs hd j (SphereHs.basisVec d (s + 1) ⟨0, m⟩) = 0 := by
  apply SphereHs.ext; funext idx
  rw [coeff_spherePolyDerivL, spherePolyDerivCoeff, SphereHs.coeff_zero]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [SphereHs.coeff_basisVec]
  have hne : (⟨idx.1 + 1, k⟩ : SphereHarmonicIdx d) ≠ ⟨0, m⟩ := fun h ↦
    Nat.succ_ne_zero idx.1 (congrArg Sigma.fst h)
  simp only [hne, ↓reduceIte, mul_zero]

private lemma spherePolyDerivL_basisVec_succ (d ℓ : ℕ) (s : ℝ) (hs : 0 ≤ s) (hd : 1 ≤ d)
    (j : Fin (d + 1)) (m : Fin (Module.finrank ℝ
      (MvPolynomial.sphericalHarmonicToSphereLpSubmodule (Fin (d + 1)) (ℓ + 1)))) :
    spherePolyDerivL d s hs hd j (SphereHs.basisVec d (s + 1) ⟨ℓ + 1, m⟩) =
      ∑ n, (polyDerivMatrix d ℓ j m n : ℂ) • SphereHs.basisVec d s ⟨ℓ, n⟩ := by
  apply SphereHs.ext; funext ⟨ℓ', n'⟩
  rw [coeff_spherePolyDerivL, spherePolyDerivCoeff_apply]
  let ev : SphereHs d s →ₗ[ℂ] ℂ :=
    { toFun := fun u ↦ u.coeff ⟨ℓ', n'⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hrhs : (∑ n, (polyDerivMatrix d ℓ j m n : ℂ) • SphereHs.basisVec d s ⟨ℓ, n⟩).coeff
      ⟨ℓ', n'⟩ =
      ∑ n, (polyDerivMatrix d ℓ j m n : ℂ) * (SphereHs.basisVec d s ⟨ℓ, n⟩).coeff ⟨ℓ', n'⟩ :=
    (map_sum ev _ _).trans (Finset.sum_congr rfl fun _ _ ↦ rfl)
  refine Eq.trans ?_ hrhs.symm
  by_cases hℓ : ℓ = ℓ'
  · subst hℓ
    have hL : ∑ k, (polyDerivMatrix d ℓ j k n' : ℂ) *
        (SphereHs.basisVec d (s + 1) ⟨ℓ + 1, m⟩).coeff ⟨ℓ + 1, k⟩ =
        (polyDerivMatrix d ℓ j m n' : ℂ) := by
      refine (Finset.sum_eq_single m (fun k _ hkm ↦ ?_)
        (fun h ↦ absurd (Finset.mem_univ m) h)).trans ?_
      · have hne : (⟨ℓ + 1, k⟩ : SphereHarmonicIdx d) ≠ ⟨ℓ + 1, m⟩ :=
          fun heq ↦ hkm (by cases heq; rfl)
        rw [SphereHs.coeff_basisVec]; simp only [hne, ↓reduceIte, mul_zero]
      · rw [SphereHs.coeff_basisVec]; simp only [↓reduceIte, mul_one]
    have hR : ∑ n, (polyDerivMatrix d ℓ j m n : ℂ) *
        (SphereHs.basisVec d s ⟨ℓ, n⟩).coeff ⟨ℓ, n'⟩ =
        (polyDerivMatrix d ℓ j m n' : ℂ) := by
      refine (Finset.sum_eq_single n' (fun n _ hnn ↦ ?_)
        (fun h ↦ absurd (Finset.mem_univ n') h)).trans ?_
      · have hne : (⟨ℓ, n'⟩ : SphereHarmonicIdx d) ≠ ⟨ℓ, n⟩ := fun heq ↦ hnn (by cases heq; rfl)
        rw [SphereHs.coeff_basisVec]; simp only [hne, ↓reduceIte, mul_zero]
      · rw [SphereHs.coeff_basisVec]; simp only [↓reduceIte, mul_one]
    exact hL.trans hR.symm
  · have hL : ∑ k, (polyDerivMatrix d ℓ' j k n' : ℂ) *
        (SphereHs.basisVec d (s + 1) ⟨ℓ + 1, m⟩).coeff ⟨ℓ' + 1, k⟩ = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hne : (⟨ℓ' + 1, k⟩ : SphereHarmonicIdx d) ≠ ⟨ℓ + 1, m⟩ :=
        fun heq ↦ hℓ (Nat.succ.inj (congrArg Sigma.fst heq)).symm
      rw [SphereHs.coeff_basisVec]; simp only [hne, ↓reduceIte, mul_zero]
    have hR : ∑ n, (polyDerivMatrix d ℓ j m n : ℂ) *
        (SphereHs.basisVec d s ⟨ℓ, n⟩).coeff ⟨ℓ', n'⟩ = 0 := by
      refine Finset.sum_eq_zero fun n _ ↦ ?_
      have hne : (⟨ℓ', n'⟩ : SphereHarmonicIdx d) ≠ ⟨ℓ, n⟩ :=
        fun heq ↦ hℓ (congrArg Sigma.fst heq).symm
      rw [SphereHs.coeff_basisVec]; simp only [hne, ↓reduceIte, mul_zero]
    exact hL.trans hR.symm

end SpectralPolyDeriv

section HarmonicLift

private def sphereHsCastEquiv (d : ℕ) {s t : ℝ} (hst : s = t) :
    SphereHs d s ≃ₗᵢ[ℂ] SphereHs d t where
  toFun u := ⟨u.coeff, hst ▸ u.mem⟩
  invFun u := ⟨u.coeff, hst.symm ▸ u.mem⟩
  left_inv _ := SphereHs.ext rfl
  right_inv _ := SphereHs.ext rfl
  map_add' _ _ := SphereHs.ext rfl
  map_smul' _ _ := SphereHs.ext rfl
  norm_map' u := by
    subst hst; rfl

private lemma sphereHsCastEquiv_basisVec (d : ℕ) {s t : ℝ} (hst : s = t)
    (idx : SphereHarmonicIdx d) :
    sphereHsCastEquiv d hst (SphereHs.basisVec d s idx) = SphereHs.basisVec d t idx := by
  apply SphereHs.ext; funext j
  change (SphereHs.basisVec d s idx).coeff j = (SphereHs.basisVec d t idx).coeff j
  rw [SphereHs.coeff_basisVec, SphereHs.coeff_basisVec]

private lemma complexBallPartialDerivL_ballHarmonicModeWkp_re_ae (d k : ℕ) (j : Fin (d + 1))
    (idx : SphereHarmonicIdx d) :
    (Wkp.value k (complexBallPartialDerivL d k j (ballHarmonicModeWkp d (k + 1) idx)).re :
      EuclideanSpace ℝ (Fin (d + 1)) → ℝ)
      =ᵐ[volume.restrict (ball 0 1)]
      fun x ↦ MvPolynomial.eval x (MvPolynomial.pderiv j (ballHarmonicPoly d idx)) := by
  let e : EuclideanSpace ℝ (Fin (d + 1)) := EuclideanSpace.single j (1 : ℝ)
  have hweak1 := Wkp.hasWeakLineDerivOn_lineDerivL (mu := volume) (Omega := unitBallOpens d)
    (p := 2) e k (ballHarmonicModeWkp d (k + 1) idx).re
  have hcd := contDiff_eval_poly d (ballHarmonicPoly d idx)
  have hweak2 : HasWeakLineDerivOn volume (unitBallOpens d)
      (Wkp.value (k + 1) (ballHarmonicModeWkp d (k + 1) idx).re :
        EuclideanSpace ℝ (Fin (d + 1)) → ℝ)
      (fun x ↦ MvPolynomial.eval x (MvPolynomial.pderiv j (ballHarmonicPoly d idx))) e := by
    have hcl : HasWeakLineDerivOn volume (unitBallOpens d)
        (fun x : EuclideanSpace ℝ (Fin (d + 1)) ↦ MvPolynomial.eval x (ballHarmonicPoly d idx))
        (fun x ↦ fderiv ℝ (fun y : EuclideanSpace ℝ (Fin (d + 1)) ↦
          MvPolynomial.eval y (ballHarmonicPoly d idx)) x e) e :=
      hasWeakLineDerivOn_of_hasLineDerivAt
        (hcd.continuous.locallyIntegrable.locallyIntegrableOn _)
        (((hcd.continuous_fderiv (by simp)).clm_apply
          continuous_const).locallyIntegrable.locallyIntegrableOn _)
        (fun x _ ↦ ((hcd.differentiable (by simp) x).hasFDerivAt).hasLineDerivAt _)
    refine (hcl.congr_ae (ballHarmonicModeWkp_re_value_ae d (k + 1) idx).symm).congr_ae_deriv ?_
    exact ae_of_all _ fun x ↦ fderiv_eval_poly_single d (ballHarmonicPoly d idx) j x
  rw [complexBallPartialDerivL_re]
  exact hweak1.ae_eq hweak2

/-- Action of `∂_j` on degree-`0` ball harmonic modes vanishes. -/
theorem complexBallPartialDerivL_ballHarmonicModeWkp_zero (d k : ℕ) (j : Fin (d + 1))
    (m : Fin (Module.finrank ℝ
      (MvPolynomial.sphericalHarmonicToSphereLpSubmodule (Fin (d + 1)) 0))) :
    complexBallPartialDerivL d k j (ballHarmonicModeWkp d (k + 1) ⟨0, m⟩) = 0 := by
  apply ComplexBallWkp.ext_re_im
  · apply Wkp.ext k; apply Lp.ext
    filter_upwards [complexBallPartialDerivL_ballHarmonicModeWkp_re_ae d k j ⟨0, m⟩,
      Lp.coeFn_zero ℝ 2
        (volume.restrict (unitBallOpens d : Set (EuclideanSpace ℝ (Fin (d + 1)))))] with x hx h0
    rw [hx, pderiv_ballHarmonicPoly_zero, map_zero]
    change (0 : ℝ) = ((Wkp.value k (0 : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (d + 1))))
      (unitBallOpens d) 2 k)) : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) x
    rw [← Wkp.valueL_apply, map_zero]
    exact h0.symm
  · rw [complexBallPartialDerivL_im, ballHarmonicModeWkp_im, map_zero]; rfl

/-- Exact expansion of `∂_j (ballHarmonicModeWkp d (k + 1) ⟨ℓ + 1, m⟩)`. -/
theorem complexBallPartialDerivL_ballHarmonicModeWkp_succ (d k ℓ : ℕ) (j : Fin (d + 1))
    (m : Fin (Module.finrank ℝ
      (MvPolynomial.sphericalHarmonicToSphereLpSubmodule (Fin (d + 1)) (ℓ + 1)))) :
    complexBallPartialDerivL d k j (ballHarmonicModeWkp d (k + 1) ⟨ℓ + 1, m⟩) =
      ∑ n, (polyDerivMatrix d ℓ j m n : ℂ) • ballHarmonicModeWkp d k ⟨ℓ, n⟩ := by
  apply ComplexBallWkp.ext_re_im
  · apply Wkp.ext k; apply Lp.ext
    have hrhs_re : (∑ n, (polyDerivMatrix d ℓ j m n : ℂ) • ballHarmonicModeWkp d k ⟨ℓ, n⟩).re =
        ∑ n, polyDerivMatrix d ℓ j m n • (ballHarmonicModeWkp d k ⟨ℓ, n⟩).re := by
      let reL : ComplexBallWkp d k →+
          Wkp (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))) (unitBallOpens d) 2 k :=
        ⟨⟨ComplexBallWkp.re, rfl⟩, fun _ _ ↦ rfl⟩
      have h1 := map_sum reL
        (fun n ↦ (polyDerivMatrix d ℓ j m n : ℂ) • ballHarmonicModeWkp d k ⟨ℓ, n⟩) Finset.univ
      refine h1.trans (Finset.sum_congr rfl fun n _ ↦ ?_)
      change ((polyDerivMatrix d ℓ j m n : ℂ) • ballHarmonicModeWkp d k ⟨ℓ, n⟩).re = _
      rw [ComplexBallWkp.re_smul, Complex.ofReal_re, Complex.ofReal_im, zero_smul, sub_zero]
    have hval_rhs :
        Wkp.value k (∑ n, polyDerivMatrix d ℓ j m n • (ballHarmonicModeWkp d k ⟨ℓ, n⟩).re) =
        ∑ n, Wkp.valueL (mu := volume) (Omega := unitBallOpens d) (p := 2) k
          (polyDerivMatrix d ℓ j m n • (ballHarmonicModeWkp d k ⟨ℓ, n⟩).re) := by
      rw [← Wkp.valueL_apply, map_sum]
    rw [hrhs_re, hval_rhs]
    have hae_sum :
        (↑(∑ n, Wkp.valueL (mu := volume) (Omega := unitBallOpens d) (p := 2) k
          (polyDerivMatrix d ℓ j m n • (ballHarmonicModeWkp d k ⟨ℓ, n⟩).re)) :
          EuclideanSpace ℝ (Fin (d + 1)) → ℝ)
          =ᵐ[volume.restrict (ball 0 1)]
        fun x ↦ ∑ n, polyDerivMatrix d ℓ j m n *
          MvPolynomial.eval x (ballHarmonicPoly d ⟨ℓ, n⟩) := by
      have hae_each : ∀ n,
          (Wkp.valueL (mu := volume) (Omega := unitBallOpens d) (p := 2) k
            (polyDerivMatrix d ℓ j m n • (ballHarmonicModeWkp d k ⟨ℓ, n⟩).re) :
            EuclideanSpace ℝ (Fin (d + 1)) → ℝ)
            =ᵐ[volume.restrict (ball 0 1)]
          fun x ↦ polyDerivMatrix d ℓ j m n * MvPolynomial.eval x (ballHarmonicPoly d ⟨ℓ, n⟩) :=
        fun n ↦ by
          rw [map_smul]
          filter_upwards [Lp.coeFn_smul (polyDerivMatrix d ℓ j m n)
              (Wkp.valueL (mu := volume) (Omega := unitBallOpens d) (p := 2) k
                (ballHarmonicModeWkp d k ⟨ℓ, n⟩).re),
            ballHarmonicModeWkp_re_value_ae d k ⟨ℓ, n⟩] with x hs hv
          rw [hs, Pi.smul_apply, smul_eq_mul, Wkp.valueL_apply, hv]
      filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ
          (fun n ↦ Wkp.valueL (mu := volume) (Omega := unitBallOpens d) (p := 2) k
            (polyDerivMatrix d ℓ j m n • (ballHarmonicModeWkp d k ⟨ℓ, n⟩).re)),
        ae_all_iff.mpr hae_each] with x hsf hall
      rw [hsf]
      exact Finset.sum_congr rfl fun n _ ↦ hall n
    filter_upwards [complexBallPartialDerivL_ballHarmonicModeWkp_re_ae d k j ⟨ℓ + 1, m⟩,
      hae_sum] with x hl hr
    refine hl.trans (Eq.trans ?_ hr.symm)
    have h1 := congrArg (MvPolynomial.eval (x : Fin (d + 1) → ℝ))
      (pderiv_ballHarmonicPoly_eq_sum d ℓ j m)
    refine h1.trans ((map_sum (MvPolynomial.eval (x : Fin (d + 1) → ℝ)) _ _).trans ?_)
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    exact (congrArg (MvPolynomial.eval (x : Fin (d + 1) → ℝ))
      (MvPolynomial.smul_eq_C_mul _ _)).trans
      ((map_mul (MvPolynomial.eval (x : Fin (d + 1) → ℝ)) _ _).trans
        (congrArg (· * _) (MvPolynomial.eval_C _)))
  · rw [complexBallPartialDerivL_im, ballHarmonicModeWkp_im, map_zero]
    let imL : ComplexBallWkp d k →+
        Wkp (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))) (unitBallOpens d) 2 k :=
      ⟨⟨ComplexBallWkp.im, rfl⟩, fun _ _ ↦ rfl⟩
    have h1 := map_sum imL
      (fun n ↦ (polyDerivMatrix d ℓ j m n : ℂ) • ballHarmonicModeWkp d k ⟨ℓ, n⟩) Finset.univ
    refine Eq.symm (h1.trans (Finset.sum_eq_zero fun n _ ↦ ?_))
    change (polyDerivMatrix d ℓ j m n • ballHarmonicModeWkp d k ⟨ℓ, n⟩).im = 0
    rw [ComplexBallWkp.im_real_smul, ballHarmonicModeWkp_im, smul_zero]

private lemma ballHarmonicLiftHigher_step (d s : ℕ) (hd : 1 ≤ d)
    (L_s : SphereHs d ((s : ℝ) + 1 / 2) →L[ℂ] ComplexBallWkp d (s + 1))
    (hL_s_basis : ∀ idx : SphereHarmonicIdx d,
      L_s (SphereHs.basisVec d ((s : ℝ) + 1 / 2) idx) = ballHarmonicModeWkp d (s + 1) idx) :
    ∃ L_next : SphereHs d (((s + 1 : ℕ) : ℝ) + 1 / 2) →L[ℂ] ComplexBallWkp d (s + 2),
      ∀ idx : SphereHarmonicIdx d,
        L_next (SphereHs.basisVec d (((s + 1 : ℕ) : ℝ) + 1 / 2) idx) =
          ballHarmonicModeWkp d (s + 2) idx := by
  let E := EuclideanSpace ℝ (Fin (d + 1))
  let t : ℝ := ((s + 1 : ℕ) : ℝ) + 1 / 2
  have ht_eq : t = ((s : ℝ) + 1 / 2) + 1 := by simp only [t]; push_cast; ring
  let uMap : SphereHs d t →L[ℂ] ComplexBallWkp d (s + 1) :=
    L_s.comp (SphereHs.inclCLM d (by simp only [t]; push_cast; linarith))
  let djMap (j : Fin (d + 1)) : SphereHs d t →L[ℂ] ComplexBallWkp d (s + 1) :=
    L_s.comp ((spherePolyDerivL d ((s : ℝ) + 1 / 2) (by positivity) hd j).comp
      (sphereHsCastEquiv d ht_eq).toContinuousLinearEquiv.toContinuousLinearMap)
  have huMap_basis : ∀ idx : SphereHarmonicIdx d,
      uMap (SphereHs.basisVec d t idx) =
        complexBallCastLEL d (Nat.le_succ (s + 1)) (ballHarmonicModeWkp d (s + 2) idx) :=
    fun idx ↦ by
      have hincl : SphereHs.inclCLM d (by simp only [t]; push_cast; linarith)
          (SphereHs.basisVec d t idx) = SphereHs.basisVec d ((s : ℝ) + 1 / 2) idx := by
        apply SphereHs.ext; funext k
        rw [SphereHs.coeff_inclCLM_apply, SphereHs.coeff_basisVec, SphereHs.coeff_basisVec]
      change L_s (SphereHs.inclCLM d _ (SphereHs.basisVec d t idx)) = _
      rw [hincl, hL_s_basis, complexBallCastLEL_ballHarmonicModeWkp]
  have hdjMap_basis : ∀ (j : Fin (d + 1)) (idx : SphereHarmonicIdx d),
      djMap j (SphereHs.basisVec d t idx) =
        complexBallPartialDerivL d (s + 1) j (ballHarmonicModeWkp d (s + 2) idx) := by
    intro j ⟨ℓ, m⟩
    change L_s (spherePolyDerivL d ((s : ℝ) + 1 / 2) (by positivity) hd j
      (sphereHsCastEquiv d ht_eq (SphereHs.basisVec d t ⟨ℓ, m⟩))) = _
    rw [sphereHsCastEquiv_basisVec]
    cases ℓ with
    | zero =>
      rw [spherePolyDerivL_basisVec_zero, map_zero,
        complexBallPartialDerivL_ballHarmonicModeWkp_zero]
    | succ ℓ =>
      rw [spherePolyDerivL_basisVec_succ, map_sum,
        complexBallPartialDerivL_ballHarmonicModeWkp_succ]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [map_smul, hL_s_basis]
  have hweak_all : ∀ (ξ : SphereHs d t) (j : Fin (d + 1)),
      HasWeakLineDerivOn volume (unitBallOpens d)
        (Wkp.value (s + 1) (uMap ξ).re : E → ℝ)
        (Wkp.value (s + 1) (djMap j ξ).re : E → ℝ)
        (EuclideanSpace.basisFun (Fin (d + 1)) ℝ j) ∧
      HasWeakLineDerivOn volume (unitBallOpens d)
        (Wkp.value (s + 1) (uMap ξ).im : E → ℝ)
        (Wkp.value (s + 1) (djMap j ξ).im : E → ℝ)
        (EuclideanSpace.basisFun (Fin (d + 1)) ℝ j) := by
    intro ξ j
    have hb_eq : EuclideanSpace.basisFun (Fin (d + 1)) ℝ j = EuclideanSpace.single j (1 : ℝ) := by
      ext k; simp [EuclideanSpace.basisFun_apply, PiLp.single_apply]
    rw [hb_eq]
    have hsum := (SphereHs.hilbertBasis d t).hasSum_repr ξ
    let S (F : Finset (SphereHarmonicIdx d)) : SphereHs d t :=
      ∑ idx ∈ F, ((SphereHs.hilbertBasis d t).repr ξ idx) • SphereHs.hilbertBasis d t idx
    have hS_tendsto : Tendsto S atTop (𝓝 ξ) := hsum
    have hS_mem : ∀ F : Finset (SphereHarmonicIdx d),
        HasWeakLineDerivOn volume (unitBallOpens d)
          (Wkp.value (s + 1) (uMap (S F)).re : E → ℝ)
          (Wkp.value (s + 1) (djMap j (S F)).re : E → ℝ) (EuclideanSpace.single j (1 : ℝ)) ∧
        HasWeakLineDerivOn volume (unitBallOpens d)
          (Wkp.value (s + 1) (uMap (S F)).im : E → ℝ)
          (Wkp.value (s + 1) (djMap j (S F)).im : E → ℝ) (EuclideanSpace.single j (1 : ℝ)) := by
      intro F
      let coeffF (idx : SphereHarmonicIdx d) : ℂ :=
        ((SphereHs.hilbertBasis d t).repr ξ idx) * (((sphereWeight d idx) ^ (-t / 2) : ℝ) : ℂ)
      have hSF_eq : S F = ∑ idx ∈ F, coeffF idx • SphereHs.basisVec d t idx := by
        refine Finset.sum_congr rfl fun idx _ ↦ ?_
        have hhb : SphereHs.hilbertBasis d t idx =
            (((sphereWeight d idx) ^ (-t / 2) : ℝ) : ℂ) • SphereHs.basisVec d t idx := by
          apply SphereHs.ext; funext k
          rw [SphereHs.hilbertBasis_apply, SphereHs.coeff_single, SphereHs.coeff_smul,
            SphereHs.coeff_basisVec]
          split_ifs <;> simp [neg_div]
        rw [hhb, smul_smul]
      let wF : ComplexBallWkp d (s + 2) := ∑ idx ∈ F, coeffF idx • ballHarmonicModeWkp d (s + 2) idx
      have huF : uMap (S F) = complexBallCastLEL d (Nat.le_succ (s + 1)) wF := by
        rw [hSF_eq, map_sum, map_sum]
        refine Finset.sum_congr rfl fun idx _ ↦ ?_
        rw [map_smul, map_smul, huMap_basis]
      have hdjF : djMap j (S F) = complexBallPartialDerivL d (s + 1) j wF := by
        rw [hSF_eq, map_sum, map_sum]
        refine Finset.sum_congr rfl fun idx _ ↦ ?_
        rw [map_smul, map_smul, hdjMap_basis]
      rw [huF, hdjF]
      refine ⟨?_, ?_⟩
      · rw [complexBallCastLEL_re, value_realWkpCastLEL, complexBallPartialDerivL_re]
        exact Wkp.hasWeakLineDerivOn_lineDerivL (EuclideanSpace.single j (1 : ℝ)) (s + 1) wF.re
      · rw [complexBallCastLEL_im, value_realWkpCastLEL, complexBallPartialDerivL_im]
        exact Wkp.hasWeakLineDerivOn_lineDerivL (EuclideanSpace.single j (1 : ℝ)) (s + 1) wF.im
    have hre_cont : Continuous (fun η : SphereHs d t ↦
        (Wkp.value (s + 1) (uMap η).re, Wkp.value (s + 1) (djMap j η).re)) := by
      have hval_cont : Continuous (Wkp.value (mu := volume) (Omega := unitBallOpens d) (p := 2)
          (s + 1)) := by
        convert (Wkp.valueL (mu := volume) (Omega := unitBallOpens d) (p := 2) (s + 1)).continuous
          using 1
        funext v
        exact (Wkp.valueL_apply (s + 1) v).symm
      have hre_wkp : Continuous (fun v : ComplexBallWkp d (s + 1) ↦ v.re) :=
        continuous_iff_continuousAt.mpr fun v ↦ Metric.continuousAt_iff.mpr fun ε hε ↦
          ⟨ε, hε, fun w hw ↦ by
            rw [dist_eq_norm] at hw ⊢
            exact (ComplexBallWkp.norm_re_le (w - v)).trans_lt hw⟩
      exact (hval_cont.comp (hre_wkp.comp uMap.continuous)).prodMk
        (hval_cont.comp (hre_wkp.comp (djMap j).continuous))
    have him_cont : Continuous (fun η : SphereHs d t ↦
        (Wkp.value (s + 1) (uMap η).im, Wkp.value (s + 1) (djMap j η).im)) := by
      have hval_cont : Continuous (Wkp.value (mu := volume) (Omega := unitBallOpens d) (p := 2)
          (s + 1)) := by
        convert (Wkp.valueL (mu := volume) (Omega := unitBallOpens d) (p := 2) (s + 1)).continuous
          using 1
        funext v
        exact (Wkp.valueL_apply (s + 1) v).symm
      have him_wkp : Continuous (fun v : ComplexBallWkp d (s + 1) ↦ v.im) :=
        continuous_iff_continuousAt.mpr fun v ↦ Metric.continuousAt_iff.mpr fun ε hε ↦
          ⟨ε, hε, fun w hw ↦ by
            rw [dist_eq_norm] at hw ⊢
            exact (ComplexBallWkp.norm_im_le (w - v)).trans_lt hw⟩
      exact (hval_cont.comp (him_wkp.comp uMap.continuous)).prodMk
        (hval_cont.comp (him_wkp.comp (djMap j).continuous))
    exact ⟨(isClosed_hasWeakLineDerivOn_lp (Ω := unitBallOpens d)
        (EuclideanSpace.single j (1 : ℝ))).mem_of_tendsto
        ((hre_cont.continuousAt.tendsto).comp hS_tendsto)
        (Eventually.of_forall fun F ↦ (hS_mem F).1),
      (isClosed_hasWeakLineDerivOn_lp (Ω := unitBallOpens d)
        (EuclideanSpace.single j (1 : ℝ))).mem_of_tendsto
        ((him_cont.continuousAt.tendsto).comp hS_tendsto)
        (Eventually.of_forall fun F ↦ (hS_mem F).2)⟩
  obtain ⟨C_r, hC_r_pos, hReasm⟩ :=
    exists_wkp_reassemble_bound (Ω := unitBallOpens d)
      (EuclideanSpace.basisFun (Fin (d + 1)) ℝ) (s + 1)
  let B : ℝ :=
    C_r * (‖uMap.restrictScalars ℝ‖ + ∑ j : Fin (d + 1), ‖(djMap j).restrictScalars ℝ‖) * 2
  have hex : ∀ ξ : SphereHs d t, ∃ w : ComplexBallWkp d (s + 2),
      complexBallCastLEL d (Nat.le_succ (s + 1)) w = uMap ξ ∧
      ‖w‖ ≤ B * ‖ξ‖ := by
    intro ξ
    obtain ⟨wre, hwre_val, hwre_norm⟩ := hReasm (Wkp.value (s + 1) (uMap ξ).re)
      (fun j ↦ (djMap j ξ).re) (fun j ↦ (hweak_all ξ j).1)
    obtain ⟨wim, hwim_val, hwim_norm⟩ := hReasm (Wkp.value (s + 1) (uMap ξ).im)
      (fun j ↦ (djMap j ξ).im) (fun j ↦ (hweak_all ξ j).2)
    refine ⟨ComplexBallWkp.ofPair wre wim, ?_, ?_⟩
    · apply ComplexBallWkp.ext_re_im
      · apply Wkp.ext (s + 1)
        rw [complexBallCastLEL_re, value_realWkpCastLEL, ComplexBallWkp.re_ofPair, hwre_val]
      · apply Wkp.ext (s + 1)
        rw [complexBallCastLEL_im, value_realWkpCastLEL, ComplexBallWkp.im_ofPair, hwim_val]
    · have hbound_re : ‖wre‖ ≤
          C_r * (‖uMap.restrictScalars ℝ‖ + ∑ j : Fin (d + 1), ‖(djMap j).restrictScalars ℝ‖) *
            ‖ξ‖ := by
        have hv : ‖Wkp.value (s + 1) (uMap ξ).re‖ ≤ ‖uMap.restrictScalars ℝ‖ * ‖ξ‖ :=
          (Wkp.norm_value_le _ _).trans
            ((ComplexBallWkp.norm_re_le (uMap ξ)).trans ((uMap.restrictScalars ℝ).le_opNorm ξ))
        have hds : ∑ j : Fin (d + 1), ‖(djMap j ξ).re‖ ≤
            (∑ j : Fin (d + 1), ‖(djMap j).restrictScalars ℝ‖) * ‖ξ‖ := by
          rw [Finset.sum_mul]
          exact Finset.sum_le_sum fun j _ ↦
            (ComplexBallWkp.norm_re_le (djMap j ξ)).trans
              (((djMap j).restrictScalars ℝ).le_opNorm ξ)
        have hsum : ‖Wkp.value (s + 1) (uMap ξ).re‖ + ∑ j : Fin (d + 1), ‖(djMap j ξ).re‖ ≤
            (‖uMap.restrictScalars ℝ‖ + ∑ j : Fin (d + 1), ‖(djMap j).restrictScalars ℝ‖) *
              ‖ξ‖ := by
          linarith
        exact hwre_norm.trans ((mul_le_mul_of_nonneg_left hsum hC_r_pos.le).trans_eq (by ring))
      have hbound_im : ‖wim‖ ≤
          C_r * (‖uMap.restrictScalars ℝ‖ + ∑ j : Fin (d + 1), ‖(djMap j).restrictScalars ℝ‖) *
            ‖ξ‖ := by
        have hv : ‖Wkp.value (s + 1) (uMap ξ).im‖ ≤ ‖uMap.restrictScalars ℝ‖ * ‖ξ‖ :=
          (Wkp.norm_value_le _ _).trans
            ((ComplexBallWkp.norm_im_le (uMap ξ)).trans ((uMap.restrictScalars ℝ).le_opNorm ξ))
        have hds : ∑ j : Fin (d + 1), ‖(djMap j ξ).im‖ ≤
            (∑ j : Fin (d + 1), ‖(djMap j).restrictScalars ℝ‖) * ‖ξ‖ := by
          rw [Finset.sum_mul]
          exact Finset.sum_le_sum fun j _ ↦
            (ComplexBallWkp.norm_im_le (djMap j ξ)).trans
              (((djMap j).restrictScalars ℝ).le_opNorm ξ)
        have hsum : ‖Wkp.value (s + 1) (uMap ξ).im‖ + ∑ j : Fin (d + 1), ‖(djMap j ξ).im‖ ≤
            (‖uMap.restrictScalars ℝ‖ + ∑ j : Fin (d + 1), ‖(djMap j).restrictScalars ℝ‖) *
              ‖ξ‖ := by
          linarith
        exact hwim_norm.trans ((mul_le_mul_of_nonneg_left hsum hC_r_pos.le).trans_eq (by ring))
      have hpair := ComplexBallWkp.norm_ofPair_le wre wim
      dsimp only [B]
      linarith
  have hcast_inj : Function.Injective (complexBallCastLEL d (Nat.le_succ (s + 1))) := by
    intro w₁ w₂ h
    apply ComplexBallWkp.ext_re_im
    · apply Wkp.ext (s + 2)
      have hre := congrArg (fun v : ComplexBallWkp d (s + 1) ↦ Wkp.value (s + 1) v.re) h
      rw [complexBallCastLEL_re, complexBallCastLEL_re, value_realWkpCastLEL,
        value_realWkpCastLEL] at hre
      exact hre
    · apply Wkp.ext (s + 2)
      have him := congrArg (fun v : ComplexBallWkp d (s + 1) ↦ Wkp.value (s + 1) v.im) h
      rw [complexBallCastLEL_im, complexBallCastLEL_im, value_realWkpCastLEL,
        value_realWkpCastLEL] at him
      exact him
  let f : SphereHs d t → ComplexBallWkp d (s + 2) := fun ξ ↦ (hex ξ).choose
  have hf_cast : ∀ ξ, complexBallCastLEL d (Nat.le_succ (s + 1)) (f ξ) = uMap ξ :=
    fun ξ ↦ (hex ξ).choose_spec.1
  let lin : SphereHs d t →ₗ[ℂ] ComplexBallWkp d (s + 2) :=
    { toFun := f
      map_add' := fun ξ η ↦ hcast_inj (by rw [hf_cast, map_add, map_add, hf_cast, hf_cast])
      map_smul' := fun c ξ ↦ hcast_inj (by
        simp only [RingHom.id_apply, map_smul, hf_cast]) }
  let L_next : SphereHs d t →L[ℂ] ComplexBallWkp d (s + 2) :=
    { toLinearMap := lin
      cont := (LinearMap.mkContinuous (lin.restrictScalars ℝ) B
        fun ξ ↦ (hex ξ).choose_spec.2).continuous }
  refine ⟨L_next, fun idx ↦ hcast_inj ?_⟩
  exact (hf_cast (SphereHs.basisVec d t idx)).trans (huMap_basis idx)

private lemma exists_ballHarmonicLiftHigherL (d s : ℕ) (hd : 1 ≤ d) :
    ∃ L : SphereHs d ((s : ℝ) + 1 / 2) →L[ℂ] ComplexBallWkp d (s + 1),
      ∀ idx : SphereHarmonicIdx d,
        L (SphereHs.basisVec d ((s : ℝ) + 1 / 2) idx) = ballHarmonicModeWkp d (s + 1) idx := by
  induction s with
  | zero =>
    have h0 : ((0 : ℕ) : ℝ) + 1 / 2 = 1 / 2 := by simp
    let L₀ : SphereHs d (((0 : ℕ) : ℝ) + 1 / 2) →L[ℂ] ComplexBallWkp d 1 :=
      (complexBallWkpOneEquivW12 d).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
        ((ballHarmonicLiftL d hd).comp
          (sphereHsCastEquiv d h0).toContinuousLinearEquiv.toContinuousLinearMap)
    refine ⟨L₀, fun idx ↦ ?_⟩
    change (complexBallWkpOneEquivW12 d).symm
      (ballHarmonicLiftL d hd (sphereHsCastEquiv d h0 (SphereHs.basisVec d _ idx))) = _
    rw [sphereHsCastEquiv_basisVec, ballHarmonicLiftL_basisVec]
    apply (complexBallWkpOneEquivW12 d).injective
    rw [LinearIsometryEquiv.apply_symm_apply, complexBallWkpOneEquivW12_apply, ballHarmonicMode_def]
  | succ s ih =>
    obtain ⟨L_s, hL_s⟩ := ih
    exact ballHarmonicLiftHigher_step d s hd L_s hL_s

/-- Higher-order `ℂ`-linear harmonic right-inverse extension
`ballHarmonicLiftHigherL d s hd : H^{s+1/2}(S^d; ℂ) →L[ℂ] W^{s+1,2}(B_d; ℂ)`. -/
def ballHarmonicLiftHigherL (d s : ℕ) (hd : 1 ≤ d) :
    SphereHs d ((s : ℝ) + 1 / 2) →L[ℂ] ComplexBallWkp d (s + 1) :=
  (exists_ballHarmonicLiftHigherL d s hd).choose

@[simp]
theorem ballHarmonicLiftHigherL_basisVec (d s : ℕ) (hd : 1 ≤ d) (idx : SphereHarmonicIdx d) :
    ballHarmonicLiftHigherL d s hd (SphereHs.basisVec d ((s : ℝ) + 1 / 2) idx) =
      ballHarmonicModeWkp d (s + 1) idx :=
  (exists_ballHarmonicLiftHigherL d s hd).choose_spec idx

private lemma clm_eq_of_eq_on_basisVec {d : ℕ} {s : ℝ} {E : Type*} [TopologicalSpace E] [T2Space E]
    [AddCommGroup E] [Module ℂ E] (T₁ T₂ : SphereHs d s →L[ℂ] E)
    (h : ∀ idx : SphereHarmonicIdx d,
      T₁ (SphereHs.basisVec d s idx) = T₂ (SphereHs.basisVec d s idx)) :
    T₁ = T₂ := by
  ext ξ
  have hsum := (SphereHs.hilbertBasis d s).hasSum_repr ξ
  have hS_eq : ∀ F : Finset (SphereHarmonicIdx d),
      T₁ (∑ idx ∈ F, ((SphereHs.hilbertBasis d s).repr ξ idx) • SphereHs.hilbertBasis d s idx) =
      T₂ (∑ idx ∈ F, ((SphereHs.hilbertBasis d s).repr ξ idx) • SphereHs.hilbertBasis d s idx) := by
    intro F
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    have hhb : SphereHs.hilbertBasis d s idx =
        (((sphereWeight d idx) ^ (-s / 2) : ℝ) : ℂ) • SphereHs.basisVec d s idx := by
      apply SphereHs.ext; funext k
      rw [SphereHs.hilbertBasis_apply, SphereHs.coeff_single, SphereHs.coeff_smul,
        SphereHs.coeff_basisVec]
      split_ifs <;> simp [neg_div]
    rw [hhb, map_smul, map_smul, map_smul, map_smul, h idx]
  have ht1 : Tendsto (fun F : Finset (SphereHarmonicIdx d) ↦
      T₁ (∑ idx ∈ F, ((SphereHs.hilbertBasis d s).repr ξ idx) • SphereHs.hilbertBasis d s idx))
      atTop (𝓝 (T₁ ξ)) := (T₁.continuous.continuousAt.tendsto).comp hsum
  have ht2 : Tendsto (fun F : Finset (SphereHarmonicIdx d) ↦
      T₂ (∑ idx ∈ F, ((SphereHs.hilbertBasis d s).repr ξ idx) • SphereHs.hilbertBasis d s idx))
      atTop (𝓝 (T₂ ξ)) := (T₂.continuous.continuousAt.tendsto).comp hsum
  exact tendsto_nhds_unique ht1 (ht2.congr fun F ↦ (hS_eq F).symm)

/-- `ballHarmonicLiftHigherL d s hd` is a right inverse to `ballTraceHigherL d s hd`. -/
@[simp]
theorem ballTraceHigherL_ballHarmonicLiftHigherL (d s : ℕ) (hd : 1 ≤ d)
    (ξ : SphereHs d ((s : ℝ) + 1 / 2)) :
    ballTraceHigherL d s hd (ballHarmonicLiftHigherL d s hd ξ) = ξ := by
  have hEq : (ballTraceHigherL d s hd).comp (ballHarmonicLiftHigherL d s hd) =
      ContinuousLinearMap.id ℂ (SphereHs d ((s : ℝ) + 1 / 2)) := by
    refine clm_eq_of_eq_on_basisVec _ _ fun idx ↦ ?_
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      ballHarmonicLiftHigherL_basisVec, ballTraceHigherL_ballHarmonicModeWkp]
  exact congrArg (· ξ) hEq

/-- Every higher-order harmonic lift `ballHarmonicLiftHigherL d (s + 1) hd ξ` is harmonic:
`Δ (ballHarmonicLiftHigherL d (s + 1) hd ξ) = 0`. -/
@[simp]
theorem complexBallLaplacianL_ballHarmonicLiftHigherL (d s : ℕ) (hd : 1 ≤ d)
    (ξ : SphereHs d (((s + 1 : ℕ) : ℝ) + 1 / 2)) :
    complexBallLaplacianL d s (ballHarmonicLiftHigherL d (s + 1) hd ξ) = 0 := by
  have hEq : (complexBallLaplacianL d s).comp (ballHarmonicLiftHigherL d (s + 1) hd) = 0 := by
    refine clm_eq_of_eq_on_basisVec _ _ fun idx ↦ ?_
    simp only [ContinuousLinearMap.comp_apply, zero_apply,
      ballHarmonicLiftHigherL_basisVec]
    have hcast : complexBallCastLEL d (Nat.zero_le s)
        (complexBallLaplacianL d s (ballHarmonicModeWkp d (s + 2) idx)) = 0 := by
      rw [complexBallCastLEL_complexBallLaplacianL d (Nat.zero_le s),
        complexBallCastLEL_ballHarmonicModeWkp, complexBallLaplacianL_ballHarmonicModeWkp]
    apply ComplexBallWkp.ext_re_im
    · apply Wkp.ext s
      have hre := congrArg (fun v : ComplexBallWkp d 0 ↦ Wkp.value 0 v.re) hcast
      rw [complexBallCastLEL_re, value_realWkpCastLEL] at hre
      change Wkp.value s _ = Wkp.value s 0
      rw [hre]; change Wkp.value 0 0 = Wkp.value s 0
      rw [← Wkp.valueL_apply, ← Wkp.valueL_apply, map_zero, map_zero]
    · apply Wkp.ext s
      have him := congrArg (fun v : ComplexBallWkp d 0 ↦ Wkp.value 0 v.im) hcast
      rw [complexBallCastLEL_im, value_realWkpCastLEL] at him
      change Wkp.value s _ = Wkp.value s 0
      rw [him]; change Wkp.value 0 0 = Wkp.value s 0
      rw [← Wkp.valueL_apply, ← Wkp.valueL_apply, map_zero, map_zero]
  exact congrArg (· ξ) hEq

/-- **Lions--Magenes Higher-Order Unit-Ball Trace Theorem** (proved under standard Lean axioms). -/
theorem lions_magenes_ball_trace_regularity_thm (d s : ℕ) (hd : 1 ≤ d) :
    ∃ (tr : ComplexBallWkp d (s + 1) →L[ℂ] SphereHs d ((s : ℝ) + 1 / 2))
      (lift : SphereHs d ((s : ℝ) + 1 / 2) →L[ℂ] ComplexBallWkp d (s + 1))
      (C_tr C_lift : ℝ),
      0 < C_tr ∧ 0 < C_lift ∧
      (∀ u : ComplexBallWkp d (s + 1),
        ‖tr u‖ ≤ C_tr * ‖u‖ ∧
        SphereHs.inclCLM d (add_nonneg (Nat.cast_nonneg s) one_half_pos.le) (tr u) =
          complexBallTraceL2 d hd (complexBallFirstOrderL d s u)) ∧
      (∀ ξ : SphereHs d ((s : ℝ) + 1 / 2),
        tr (lift ξ) = ξ ∧ ‖lift ξ‖ ≤ C_lift * ‖ξ‖) := by
  obtain ⟨C_tr, hC_tr_pos, htr_le⟩ := exists_norm_ballTraceHigherL_le d s hd
  let C_lift : ℝ := ‖(ballHarmonicLiftHigherL d s hd).restrictScalars ℝ‖ + 1
  have hC_lift_pos : 0 < C_lift := by positivity
  refine ⟨ballTraceHigherL d s hd, ballHarmonicLiftHigherL d s hd, C_tr, C_lift,
    hC_tr_pos, hC_lift_pos,
    fun u ↦ ⟨htr_le u, inclCLM_ballTraceHigherL d s hd u⟩,
    fun ξ ↦ ⟨ballTraceHigherL_ballHarmonicLiftHigherL d s hd ξ, ?_⟩⟩
  have h1 := ((ballHarmonicLiftHigherL d s hd).restrictScalars ℝ).le_opNorm ξ
  have h2 : ‖(ballHarmonicLiftHigherL d s hd).restrictScalars ℝ‖ ≤ C_lift := by simp [C_lift]
  exact h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg ξ))

end HarmonicLift

end PaperLib.SphereSobolev

end
