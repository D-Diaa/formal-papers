/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Approximation.ChebyshevSystem
public import PaperLib.NumericalAnalysis.Quadrature.Chebyshev.Defs

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Hermite–Lagrange Bases, Ma–Rokhlin–Wandzura GGQ, and Measure Continuation

Hermite–Vandermonde collocation matrices, Hermite and extended Hermite systems, Wronskian/ECT
sufficiency criteria, split nodal-and-derivative biorthogonal interpolation bases, the
Ma–Rokhlin–Wandzura quadrature characterization and diagonal quasi-Newton Jacobian formulas for
generalized Gaussian quadrature (GGQ), and the Yarvin–Rokhlin measure-continuation functional.
All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `Quadrature.hermiteVandermonde`: `2n × 2n` Hermite–Vandermonde matrix evaluating basis functions
  and their derivatives at `n` nodes.
* `Quadrature.IsHermiteSystemOn`, `Quadrature.IsExtendedHermiteSystemOn`: Hermite systems and
  extended Hermite systems on `[a, b]`.
* `Quadrature.hermiteEta`, `Quadrature.hermiteSigma`: biorthogonal Hermite–Lagrange value and
  derivative basis functions built from `(hermiteVandermonde g x)⁻¹`.
* `Quadrature.continuationFunctional`: Yarvin–Rokhlin measure-continuation functional
  `t * ∫ x in a..b, f x * ω x + (1 - t) * ∑ k, f (c k)`.

## Main results

* `Quadrature.hasNonvanishingWronskiansOn_to_isChebyshevSystemOn`,
  `Quadrature.hasNonvanishingWronskiansOn_to_isHermiteSystemOn`,
  `Quadrature.hasNonvanishingWronskiansOn_to_isExtendedHermiteSystemOn`,
  `Quadrature.hasNonvanishingWronskiansOn_to_isC1ChebyshevSystemOn`,
  `Quadrature.isECTSystemOn_to_isExtendedHermiteSystemOn`,
  `Quadrature.isECTSystemOn_to_isC1ChebyshevSystemOn`: bridge from nonvanishing Wronskians / ECT
  systems on `(a - 1, b + 1)` to Chebyshev, Hermite, extended Hermite, and $C^1$ Chebyshev systems
  on `[a, b]`.
* `Quadrature.split_span_reconstruction`, `Quadrature.split_quadrature_iff`,
  `Quadrature.hasDerivAt_integral_splitSigma_update`: general `(m + k)`-split nodal/derivative
  biorthogonal reconstruction, vanishing-`σ` quadrature characterization, and perturbed inverse
  matrix derivative formula.
* `Quadrature.hermite_span_reconstruction`, `Quadrature.ma_ggq_iff`,
  `Quadrature.weights_eq_integral_hermiteEta`, `Quadrature.hasDerivAt_integral_hermiteSigma_update`,
  `Quadrature.hasDerivAt_integral_hermiteSigma_update_of_isWeightedExactOn`: Ma–Rokhlin–Wandzura
  GGQ characterization, unique weight formula, and diagonal quasi-Newton Jacobian identity.
* `Quadrature.continuationFunctional_pos`, `Quadrature.continuationFunctional_pos_of_Icc`:
  positivity properties of the Yarvin–Rokhlin continuation functional.
* `Quadrature.isExtendedHermiteSystemOn_affine`, `Quadrature.gaussLegendre1_of_ma_ggq`,
  `Quadrature.not_isHermiteSystemOn_one_sq`: `[0, 1]` affine extended Hermite and 1-point
  Gauss–Legendre evaluations, and quadratic Hermite-system sharpness example.

## References

* H. Braß and K. Petras, *Quadrature Theory*, Mathematical Surveys and Monographs **178**,
  American Mathematical Society, 2011, `doi:10.1090/surv/178`.
* P. J. Davis and P. Rabinowitz, *Methods of Numerical Integration*, 2nd ed., Academic Press,
  1984, `doi:10.1016/c2013-0-10566-1`, ISBN `9780122063602`.
* S. Karlin and W. J. Studden, *Tchebycheff Systems: With Applications in Analysis and
  Statistics*, Interscience, New York, 1966.
* J. Ma, V. Rokhlin, and S. Wandzura, *Generalized Gaussian Quadrature Rules for Systems of
  Arbitrary Functions*, SIAM J. Numer. Anal. **33** (1996), no. 3, 971--996,
  `doi:10.1137/0733048`.
* N. Yarvin and V. Rokhlin, *Generalized Gaussian Quadratures and Singular Value Decompositions of
  Integral Operators*, SIAM J. Sci. Comput. **20** (1998), no. 2, 699--718,
  `doi:10.1137/s1064827596310779`.

## Tags

Hermite-Lagrange basis, generalized Gaussian quadrature, Chebyshev system, Wronskian,
measure continuation
-/

public section

namespace Quadrature

open Filter Set
open scoped Matrix Topology

/-! ### Matrix, Dual-Basis, and Split Interpolation Machinery -/

section Helpers

private lemma sum_fin_split {N m k : ℕ} (hN : m + k = N) (F : Fin N → ℝ) :
    ∑ r : Fin N, F r =
      (∑ i : Fin m, F ⟨i.1, by omega⟩) + ∑ j : Fin k, F ⟨m + j.1, by omega⟩ := by
  subst hN; rw [Fin.sum_univ_add]; rfl

private lemma linearComb_mem_span {m : ℕ} (g : Fin m → ℝ → ℝ) (c : Fin m → ℝ) :
    (fun t ↦ ∑ j : Fin m, c j * g j t) ∈ Submodule.span ℝ (Set.range g) := by
  refine (Submodule.mem_span_range_iff_exists_fun ℝ).mpr ⟨c, ?_⟩
  ext t; simp [Finset.sum_apply, smul_eq_mul]

private lemma intervalIntegrable_linearComb_mul {m : ℕ} {a b : ℝ} {ω : ℝ → ℝ}
    {g : Fin m → ℝ → ℝ}
    (hInt : ∀ j, IntervalIntegrable (fun t ↦ g j t * ω t) MeasureTheory.volume a b)
    (c : Fin m → ℝ) :
    IntervalIntegrable (fun t ↦ (∑ j : Fin m, c j * g j t) * ω t)
      MeasureTheory.volume a b := by
  rw [show (fun t ↦ (∑ j : Fin m, c j * g j t) * ω t) =
      ∑ j : Fin m, (fun t ↦ c j * (g j t * ω t)) by
    ext t; simp only [Finset.sum_apply, Finset.sum_mul, mul_assoc]]
  exact IntervalIntegrable.sum Finset.univ fun j _ ↦ (hInt j).const_mul (c j)

private lemma integral_linearComb_mul {m : ℕ} {a b : ℝ} {ω : ℝ → ℝ} {g : Fin m → ℝ → ℝ}
    (hInt : ∀ j, IntervalIntegrable (fun t ↦ g j t * ω t) MeasureTheory.volume a b)
    (c : Fin m → ℝ) :
    (∫ t in a..b, (∑ j : Fin m, c j * g j t) * ω t) =
      ∑ j : Fin m, c j * ∫ t in a..b, g j t * ω t := by
  rw [show (fun t ↦ (∑ j : Fin m, c j * g j t) * ω t) =
      fun t ↦ ∑ j : Fin m, c j * (g j t * ω t) by ext t; simp only [Finset.sum_mul, mul_assoc],
    intervalIntegral.integral_finsetSum fun j _ ↦ (hInt j).const_mul (c j)]
  exact Finset.sum_congr rfl fun j _ ↦ intervalIntegral.integral_const_mul (c j) _

private lemma deriv_linearComb {m : ℕ} {g : Fin m → ℝ → ℝ} {t : ℝ}
    (hdiff : ∀ j, DifferentiableAt ℝ (g j) t) (c : Fin m → ℝ) :
    deriv (fun τ ↦ ∑ j : Fin m, c j * g j τ) t = ∑ j : Fin m, c j * deriv (g j) t := by
  rw [show (fun τ ↦ ∑ j : Fin m, c j * g j τ) = ∑ j : Fin m, (fun τ ↦ c j * g j τ) by
    ext τ; simp, deriv_sum fun j _ ↦ (hdiff j).const_mul (c j)]
  exact Finset.sum_congr rfl fun j _ ↦ deriv_const_mul (c j) (hdiff j)

private lemma deriv_deriv_linearComb {m : ℕ} {g : Fin m → ℝ → ℝ} {t₀ : ℝ}
    (hnhds : ∀ j, ∀ᶠ t in 𝓝 t₀, DifferentiableAt ℝ (g j) t)
    (hdiff2 : ∀ j, DifferentiableAt ℝ (deriv (g j)) t₀) (c : Fin m → ℝ) :
    deriv (deriv (fun τ ↦ ∑ j : Fin m, c j * g j τ)) t₀ =
      ∑ j : Fin m, c j * deriv (deriv (g j)) t₀ := by
  have hev_deriv : deriv (fun τ ↦ ∑ j : Fin m, c j * g j τ) =ᶠ[𝓝 t₀]
      fun τ ↦ ∑ j : Fin m, c j * deriv (g j) τ := by
    filter_upwards [Filter.eventually_all.mpr hnhds] with τ hτ
    exact deriv_linearComb hτ c
  rw [hev_deriv.deriv_eq]; exact deriv_linearComb hdiff2 c

private lemma differentiableAt_matrix_det {m : ℕ} {A : ℝ → Matrix (Fin m) (Fin m) ℝ} {s₀ : ℝ}
    (hA : ∀ i j, DifferentiableAt ℝ (fun s ↦ A s i j) s₀) :
    DifferentiableAt ℝ (fun s ↦ (A s).det) s₀ := by
  rw [show (fun s ↦ (A s).det) =
      fun s ↦ ∑ σ : Equiv.Perm (Fin m), (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin m, A s (σ i) i by
    ext s; simp [Matrix.det_apply']]
  exact DifferentiableAt.fun_sum fun σ _ ↦
    (DifferentiableAt.fun_finsetProd fun i _ ↦ hA (σ i) i).const_mul _

private lemma differentiableAt_matrix_inv {m : ℕ} {A : ℝ → Matrix (Fin m) (Fin m) ℝ}
    (hdet0 : (A 0).det ≠ 0) (hA : ∀ i j, DifferentiableAt ℝ (fun s ↦ A s i j) 0) :
    ∀ p q : Fin m, DifferentiableAt ℝ (fun s ↦ (A s)⁻¹ p q) 0 := fun p q ↦ by
  have hadj : DifferentiableAt ℝ (fun s ↦ (A s).adjugate p q) 0 := by
    rw [show (fun s ↦ (A s).adjugate p q) =
      fun s ↦ ((A s).updateRow q (Pi.single p (1 : ℝ))).det from
      funext fun s ↦ Matrix.adjugate_apply (A s) p q]
    refine differentiableAt_matrix_det fun i j ↦ ?_
    by_cases hi : i = q
    · subst hi; simp [Matrix.updateRow_self, differentiableAt_const]
    · simp only [Matrix.updateRow_ne hi]; exact hA i j
  rw [show (fun s ↦ (A s)⁻¹ p q) = fun s ↦ ((A s).det)⁻¹ * (A s).adjugate p q from
    funext fun s ↦ by rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv]]
  exact ((differentiableAt_matrix_det hA).inv hdet0).mul hadj

private lemma hasDerivAt_matrix_inv {m : ℕ} {A : ℝ → Matrix (Fin m) (Fin m) ℝ}
    {A' : Matrix (Fin m) (Fin m) ℝ} (hdet0 : (A 0).det ≠ 0)
    (hA : ∀ i j, HasDerivAt (fun s ↦ A s i j) (A' i j) 0) :
    ∀ p q : Fin m, HasDerivAt (fun s ↦ (A s)⁻¹ p q) ((-(A 0)⁻¹ * A' * (A 0)⁻¹) p q) 0 := by
  have hA_diff : ∀ i j, DifferentiableAt ℝ (fun s ↦ A s i j) 0 :=
    fun i j ↦ (hA i j).differentiableAt
  have hinv_diff := differentiableAt_matrix_inv hdet0 hA_diff
  let B : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun p q ↦ deriv (fun s ↦ (A s)⁻¹ p q) 0
  have hB_deriv : ∀ p q, HasDerivAt (fun s ↦ (A s)⁻¹ p q) (B p q) 0 :=
    fun p q ↦ (hinv_diff p q).hasDerivAt
  have hev_det : ∀ᶠ s in 𝓝 (0 : ℝ), (A s).det ≠ 0 :=
    (differentiableAt_matrix_det hA_diff).continuousAt.eventually_ne hdet0
  have hmul_zero : A' * (A 0)⁻¹ + A 0 * B = 0 := by
    ext r c
    have hev_id : (fun s ↦ ∑ j : Fin m, A s r j * (A s)⁻¹ j c) =ᶠ[𝓝 (0 : ℝ)]
        fun _ ↦ (1 : Matrix (Fin m) (Fin m) ℝ) r c := by
      filter_upwards [hev_det] with s hs
      exact congrFun (congrFun (Matrix.mul_nonsing_inv (A s) hs.isUnit) r) c
    have hprod_deriv : HasDerivAt (fun s ↦ ∑ j : Fin m, A s r j * (A s)⁻¹ j c)
        (∑ j : Fin m, (A' r j * (A 0)⁻¹ j c + A 0 r j * B j c)) 0 :=
      HasDerivAt.fun_sum fun j _ ↦ ((hA r j).fun_mul (hB_deriv j c)).congr_deriv (by ring)
    have hconst : HasDerivAt (fun s ↦ ∑ j : Fin m, A s r j * (A s)⁻¹ j c) 0 0 :=
      (hasDerivAt_const 0 ((1 : Matrix (Fin m) (Fin m) ℝ) r c)).congr_of_eventuallyEq hev_id
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.zero_apply]
    simpa [Finset.sum_add_distrib] using hprod_deriv.unique hconst
  have hB_eq : B = -(A 0)⁻¹ * A' * (A 0)⁻¹ := by
    have hleft := congrArg ((A 0)⁻¹ * ·) (eq_neg_of_add_eq_zero_right hmul_zero)
    rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet0.isUnit, Matrix.one_mul,
      Matrix.mul_neg] at hleft
    rw [hleft]; symm; rw [Matrix.neg_mul, Matrix.neg_mul, Matrix.mul_assoc]
  intro p q; rw [← hB_eq]; exact hB_deriv p q

private lemma isWeightedExactOn_of_basis {a b : ℝ} {ω : ℝ → ℝ} {m : ℕ}
    {g : Fin m → ℝ → ℝ} {n : ℕ} {x w : Fin n → ℝ}
    (hInt : ∀ j, IntervalIntegrable (fun t ↦ g j t * ω t) MeasureTheory.volume a b)
    (hbasis : ∀ f ∈ Submodule.span ℝ (Set.range g),
      ∑ k : Fin n, w k * f (x k) = ∫ t in a..b, f t * ω t) :
    IsWeightedExactOn a b ω (Submodule.span ℝ (Set.range g)) x w := by
  refine (isWeightedExactOn_span_iff ?_).mpr fun f hf ↦ hbasis f (Submodule.subset_span hf)
  rintro _ ⟨j, rfl⟩; exact hInt j

private lemma inv_mul_row_eval {N : ℕ} {M : Matrix (Fin N) (Fin N) ℝ} (hdet : M.det ≠ 0)
    (r c : Fin N) {v : Fin N → ℝ} (hrow : ∀ j, M r j = v j) :
    ∑ j : Fin N, M⁻¹ j c * v j = if r = c then 1 else 0 := by
  have hmul := congrFun (congrFun (Matrix.mul_nonsing_inv M hdet.isUnit) r) c
  simp only [Matrix.mul_apply, Matrix.one_apply] at hmul
  rw [← hmul]; exact Finset.sum_congr rfl fun j _ ↦ by rw [hrow j, mul_comm]

private lemma sum_mul_sum_assoc {m N : ℕ} (c : Fin N → ℝ) (A : Fin m → Fin N → ℝ)
    (B : Fin N → Fin m → ℝ) (u : Fin N → ℝ) :
    ∑ i : Fin m, (∑ j : Fin N, c j * A i j) * (∑ s : Fin N, B s i * u s) =
      ∑ j : Fin N, c j * ∑ s : Fin N, (∑ i : Fin m, B s i * A i j) * u s := by
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

/-- Biorthogonal span reconstruction for any nonsingular `(m + k) × N` collocation/derivative
matrix `M` whose top `m` rows evaluate `g` at `x` and bottom `k` rows evaluate `deriv (g ·)` at
`y`. -/
theorem split_span_reconstruction {N m k : ℕ} (hN : m + k = N)
    {M : Matrix (Fin N) (Fin N) ℝ} (hdet : M.det ≠ 0)
    {g : Fin N → ℝ → ℝ} {x : Fin m → ℝ} {y : Fin k → ℝ}
    (htop : ∀ (i : Fin m) (j : Fin N), M ⟨i.1, by omega⟩ j = g j (x i))
    (hbot : ∀ (l : Fin k) (j : Fin N), M ⟨m + l.1, by omega⟩ j = deriv (g j) (y l))
    (hdiff : ∀ j l, DifferentiableAt ℝ (g j) (y l))
    {f : ℝ → ℝ} (hf : f ∈ Submodule.span ℝ (Set.range g)) (t : ℝ) :
    f t =
      (∑ i : Fin m, f (x i) * ∑ j : Fin N, M⁻¹ j ⟨i.1, by omega⟩ * g j t) +
        ∑ l : Fin k, deriv f (y l) * ∑ j : Fin N, M⁻¹ j ⟨m + l.1, by omega⟩ * g j t := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hf
  have hf_val : ∀ i : Fin m, (∑ j : Fin N, c j • g j) (x i) =
      ∑ j : Fin N, c j * M ⟨i.1, by omega⟩ j := fun i ↦ by
    simp [Finset.sum_apply, smul_eq_mul, htop]
  have hf_drv : ∀ l : Fin k, deriv (∑ j : Fin N, c j • g j) (y l) =
      ∑ j : Fin N, c j * M ⟨m + l.1, by omega⟩ j := fun l ↦ by
    rw [show (∑ j : Fin N, c j • g j) = fun τ ↦ ∑ j : Fin N, c j * g j τ by
      ext τ; simp [Finset.sum_apply, smul_eq_mul], deriv_linearComb (fun j ↦ hdiff j l)]
    simp [hbot]
  have hp1 := sum_mul_sum_assoc c
    (fun (i : Fin m) (j : Fin N) ↦ M ⟨i.1, by omega⟩ j)
    (fun (s : Fin N) (i : Fin m) ↦ M⁻¹ s ⟨i.1, by omega⟩) (fun s ↦ g s t)
  have hp2 := sum_mul_sum_assoc c
    (fun (l : Fin k) (j : Fin N) ↦ M ⟨m + l.1, by omega⟩ j)
    (fun (s : Fin N) (l : Fin k) ↦ M⁻¹ s ⟨m + l.1, by omega⟩) (fun s ↦ g s t)
  simp_rw [hf_val, hf_drv]
  rw [hp1, hp2, ← Finset.sum_add_distrib]
  have hsum :
      ∑ j : Fin N, (c j * ∑ s : Fin N,
          (∑ i : Fin m, M⁻¹ s ⟨i.1, by omega⟩ * M ⟨i.1, by omega⟩ j) * g s t +
        c j * ∑ s : Fin N,
          (∑ l : Fin k, M⁻¹ s ⟨m + l.1, by omega⟩ * M ⟨m + l.1, by omega⟩ j) * g s t) =
      ∑ j : Fin N, c j * ∑ s : Fin N, (M⁻¹ * M) s j * g s t := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1; refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [← add_mul, Matrix.mul_apply, sum_fin_split hN (fun r ↦ M⁻¹ s r * M r j)]
  rw [hsum, Matrix.nonsing_inv_mul _ hdet.isUnit]
  simp [Finset.sum_apply, smul_eq_mul, Matrix.one_apply]

/-- Vanishing-`σ` quadrature characterization for any nonsingular `(m + k) × N` split
collocation/derivative matrix `M`. -/
theorem split_quadrature_iff {a b : ℝ} {ω : ℝ → ℝ} {N m k : ℕ} (hN : m + k = N)
    {M : Matrix (Fin N) (Fin N) ℝ} (hdet : M.det ≠ 0)
    {g : Fin N → ℝ → ℝ} {x : Fin m → ℝ} {y : Fin k → ℝ}
    (htop : ∀ (i : Fin m) (j : Fin N), M ⟨i.1, by omega⟩ j = g j (x i))
    (hbot : ∀ (l : Fin k) (j : Fin N), M ⟨m + l.1, by omega⟩ j = deriv (g j) (y l))
    (hdiff : ∀ j l, DifferentiableAt ℝ (g j) (y l))
    (hInt : ∀ j, IntervalIntegrable (fun t ↦ g j t * ω t) MeasureTheory.volume a b) :
    (∃ w : Fin m → ℝ, IsWeightedExactOn a b ω (Submodule.span ℝ (Set.range g)) x w) ↔
      ∀ l : Fin k, ∫ t in a..b, (∑ j : Fin N, M⁻¹ j ⟨m + l.1, by omega⟩ * g j t) * ω t = 0 := by
  let η : Fin m → ℝ → ℝ := fun i t ↦ ∑ j : Fin N, M⁻¹ j ⟨i.1, by omega⟩ * g j t
  let σ : Fin k → ℝ → ℝ := fun l t ↦ ∑ j : Fin N, M⁻¹ j ⟨m + l.1, by omega⟩ * g j t
  have hσ_node : ∀ l (i : Fin m), σ l (x i) = 0 := fun l i ↦ by
    have hne : (⟨i.1, by omega⟩ : Fin N) ≠ ⟨m + l.1, by omega⟩ := by
      intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
    simpa [σ, hne] using inv_mul_row_eval hdet ⟨i.1, by omega⟩ ⟨m + l.1, by omega⟩ (htop i)
  refine ⟨?_, fun hσ0 ↦ ?_⟩
  · rintro ⟨w, hw⟩ l
    have h := hw.apply (linearComb_mem_span g (fun j ↦ M⁻¹ j ⟨m + l.1, by omega⟩))
    simp_rw [show ∀ i, (∑ j : Fin N, M⁻¹ j ⟨m + l.1, by omega⟩ * g j (x i)) = σ l (x i) from
      fun _ ↦ rfl, hσ_node l, mul_zero, Finset.sum_const_zero] at h
    exact h.symm
  · refine ⟨fun i ↦ ∫ t in a..b, η i t * ω t, isWeightedExactOn_of_basis hInt fun f hf ↦ ?_⟩
    have hrecon : (fun t ↦ f t * ω t) = fun t ↦
        (∑ i : Fin m, f (x i) * (η i t * ω t)) + ∑ l : Fin k, deriv f (y l) * (σ l t * ω t) := by
      ext t
      rw [split_span_reconstruction hN hdet htop hbot hdiff hf t, add_mul, Finset.sum_mul,
        Finset.sum_mul]
      congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ ?_ <;> ring
    have hint_η : ∀ i, IntervalIntegrable (fun t ↦ η i t * ω t) MeasureTheory.volume a b :=
      fun i ↦ intervalIntegrable_linearComb_mul hInt _
    have hint_σ : ∀ l, IntervalIntegrable (fun t ↦ σ l t * ω t) MeasureTheory.volume a b :=
      fun l ↦ intervalIntegrable_linearComb_mul hInt _
    have hsum_η : IntervalIntegrable (fun t ↦ ∑ i : Fin m, f (x i) * (η i t * ω t))
        MeasureTheory.volume a b := by
      rw [show (fun t ↦ ∑ i : Fin m, f (x i) * (η i t * ω t)) =
          ∑ i : Fin m, fun t ↦ f (x i) * (η i t * ω t) from by ext t; simp]
      exact IntervalIntegrable.sum Finset.univ fun i _ ↦ (hint_η i).const_mul (f (x i))
    have hsum_σ : IntervalIntegrable (fun t ↦ ∑ l : Fin k, deriv f (y l) * (σ l t * ω t))
        MeasureTheory.volume a b := by
      rw [show (fun t ↦ ∑ l : Fin k, deriv f (y l) * (σ l t * ω t)) =
          ∑ l : Fin k, fun t ↦ deriv f (y l) * (σ l t * ω t) from by ext t; simp]
      exact IntervalIntegrable.sum Finset.univ fun l _ ↦ (hint_σ l).const_mul (deriv f (y l))
    rw [hrecon, intervalIntegral.integral_add hsum_η hsum_σ,
      intervalIntegral.integral_finsetSum fun i _ ↦ (hint_η i).const_mul (f (x i)),
      intervalIntegral.integral_finsetSum fun l _ ↦ (hint_σ l).const_mul (deriv f (y l))]
    dsimp only [η, σ]
    simp_rw [intervalIntegral.integral_const_mul, hσ0, mul_zero, Finset.sum_const_zero, add_zero]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- Fréchet derivative of the `i`-th derivative-dual moment under perturbing a coupled value row
`i₀` and derivative row `m + l₀` of a split `(m + k) × N` collocation/derivative matrix `A s`. -/
theorem hasDerivAt_integral_splitSigma_update {a b : ℝ} {ω : ℝ → ℝ} {N m k : ℕ}
    (hN : m + k = N) {g : Fin N → ℝ → ℝ} (A : ℝ → Matrix (Fin N) (Fin N) ℝ)
    (i₀ : Fin m) (l₀ i : Fin k) (y₀ : ℝ) (hdet : (A 0).det ≠ 0)
    (hrow_top : ∀ s c, A s ⟨i₀.1, by omega⟩ c = g c (y₀ + s))
    (hrow_bot : ∀ s c, A s ⟨m + l₀.1, by omega⟩ c = deriv (g c) (y₀ + s))
    (hother : ∀ r : Fin N, r.1 ≠ i₀.1 → r.1 ≠ m + l₀.1 → ∀ s c, A s r c = A 0 r c)
    (hnhds : ∀ j, ∀ᶠ t in 𝓝 y₀, DifferentiableAt ℝ (g j) t)
    (hdiff2 : ∀ j, DifferentiableAt ℝ (deriv (g j)) y₀)
    (hInt : ∀ j, IntervalIntegrable (fun t ↦ g j t * ω t) MeasureTheory.volume a b) :
    HasDerivAt
      (fun s ↦ ∫ t in a..b, (∑ j : Fin N, (A s)⁻¹ j ⟨m + i.1, by omega⟩ * g j t) * ω t)
      (-(if i = l₀ then ∫ t in a..b,
          (∑ j : Fin N, (A 0)⁻¹ j ⟨i₀.1, by omega⟩ * g j t) * ω t else 0) -
        deriv (deriv (fun t ↦ ∑ j : Fin N, (A 0)⁻¹ j ⟨m + i.1, by omega⟩ * g j t)) y₀ *
          ∫ t in a..b, (∑ j : Fin N, (A 0)⁻¹ j ⟨m + l₀.1, by omega⟩ * g j t) * ω t) 0 := by
  -- Step 1: Differentiate the perturbed matrix entries at `s = 0`.
  have hdiff_y : ∀ j, DifferentiableAt ℝ (g j) y₀ := fun j ↦ (hnhds j).self_of_nhds
  let A' : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun r c ↦
    if r.1 = i₀.1 then deriv (g c) y₀
    else if r.1 = m + l₀.1 then deriv (deriv (g c)) y₀ else 0
  have hA_deriv : ∀ r c, HasDerivAt (fun s ↦ A s r c) (A' r c) 0 := by
    intro r c
    by_cases hr1 : r.1 = i₀.1
    · have hreq : r = ⟨i₀.1, by omega⟩ := Fin.ext hr1
      have hr_fun : (fun s ↦ A s r c) = fun s ↦ g c (y₀ + s) := by
        ext s; rw [hreq, hrow_top]
      rw [hr_fun]; simp only [A', Matrix.of_apply, hr1, ↓reduceIte]
      have hu : HasDerivAt (fun s ↦ y₀ + s) 1 0 := (hasDerivAt_id' (0 : ℝ)).const_add y₀
      have hg0 : HasDerivAt (g c) (deriv (g c) y₀) (y₀ + 0) := by
        simpa only [add_zero] using (hdiff_y c).hasDerivAt
      exact (hg0.comp 0 hu).congr_deriv (by simp)
    · by_cases hr2 : r.1 = m + l₀.1
      · have hreq : r = ⟨m + l₀.1, by omega⟩ := Fin.ext hr2
        have hr_fun : (fun s ↦ A s r c) = fun s ↦ deriv (g c) (y₀ + s) := by
          ext s; rw [hreq, hrow_bot]
        have hne1 : m + l₀.1 ≠ i₀.1 := by omega
        rw [hr_fun]; simp only [A', Matrix.of_apply, hr2, hne1, ↓reduceIte]
        have hu : HasDerivAt (fun s ↦ y₀ + s) 1 0 := (hasDerivAt_id' (0 : ℝ)).const_add y₀
        have hd0 : HasDerivAt (deriv (g c)) (deriv (deriv (g c)) y₀) (y₀ + 0) := by
          simpa only [add_zero] using (hdiff2 c).hasDerivAt
        exact (hd0.comp 0 hu).congr_deriv (by simp)
      · rw [show (fun s ↦ A s r c) = fun _ ↦ A 0 r c from funext fun s ↦ hother r hr1 hr2 s c]
        simp only [A', Matrix.of_apply, hr1, hr2, ↓reduceIte]; exact hasDerivAt_const 0 _
  -- Step 2: Express the integral via `(A s)⁻¹` and differentiate via `(A⁻¹)' = -A⁻¹ A' A⁻¹`.
  have hinv := hasDerivAt_matrix_inv hdet hA_deriv
  let I : Fin N → ℝ := fun j ↦ ∫ t in a..b, g j t * ω t
  have hint_eq : ∀ s : ℝ,
      (∫ t in a..b, (∑ j : Fin N, (A s)⁻¹ j ⟨m + i.1, by omega⟩ * g j t) * ω t) =
        ∑ j : Fin N, (A s)⁻¹ j ⟨m + i.1, by omega⟩ * I j :=
    fun s ↦ integral_linearComb_mul hInt _
  simp_rw [hint_eq]
  refine (HasDerivAt.fun_sum fun j _ ↦
    (hinv j ⟨m + i.1, by omega⟩).mul_const (I j)).congr_deriv ?_
  -- Step 3: Evaluate column `m + i` of `A'(0) * A(0)⁻¹` and assemble the two nonzero row terms.
  have hA'_row1 : (A' * (A 0)⁻¹) ⟨i₀.1, by omega⟩ ⟨m + i.1, by omega⟩ =
      if i = l₀ then 1 else 0 := by
    have hmul := congrFun (congrFun (Matrix.mul_nonsing_inv (A 0) hdet.isUnit)
      ⟨m + l₀.1, by omega⟩) ⟨m + i.1, by omega⟩
    rw [Matrix.mul_apply] at hmul ⊢
    simp_rw [show ∀ j, A' ⟨i₀.1, by omega⟩ j = A 0 ⟨m + l₀.1, by omega⟩ j from fun j ↦ by
      rw [hrow_bot 0 j, add_zero]; simp [A']]
    rw [hmul, Matrix.one_apply]
    simp [show ((⟨m + l₀.1, by omega⟩ : Fin N) = ⟨m + i.1, by omega⟩) ↔ i = l₀ by
      simp [Fin.ext_iff]; omega]
  have hA'_row2 : (A' * (A 0)⁻¹) ⟨m + l₀.1, by omega⟩ ⟨m + i.1, by omega⟩ =
      deriv (deriv (fun t ↦ ∑ j : Fin N, (A 0)⁻¹ j ⟨m + i.1, by omega⟩ * g j t)) y₀ := by
    rw [deriv_deriv_linearComb hnhds hdiff2, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hne : m + l₀.1 ≠ i₀.1 := by omega
    simp only [A', Matrix.of_apply, hne, ↓reduceIte, mul_comm]
  have hA'_other : ∀ r : Fin N, r.1 ≠ i₀.1 → r.1 ≠ m + l₀.1 →
      (A' * (A 0)⁻¹) r ⟨m + i.1, by omega⟩ = 0 := fun r hr1 hr2 ↦ by
    rw [Matrix.mul_apply]; exact Finset.sum_eq_zero fun j _ ↦ by simp [A', hr1, hr2]
  have hcol_split : ∀ j : Fin N, (-(A 0)⁻¹ * A' * (A 0)⁻¹) j ⟨m + i.1, by omega⟩ =
      -((A 0)⁻¹ j ⟨i₀.1, by omega⟩ * (if i = l₀ then 1 else 0) +
        (A 0)⁻¹ j ⟨m + l₀.1, by omega⟩ *
          deriv (deriv (fun t ↦ ∑ l : Fin N, (A 0)⁻¹ l ⟨m + i.1, by omega⟩ * g l t)) y₀) :=
    fun j ↦ by
      rw [Matrix.neg_mul, Matrix.neg_mul, Matrix.neg_apply, Matrix.mul_assoc, Matrix.mul_apply,
        sum_fin_split hN (fun r ↦ (A 0)⁻¹ j r * (A' * (A 0)⁻¹) r ⟨m + i.1, by omega⟩),
        Finset.sum_eq_single i₀ (fun r _ hr ↦ by
          rw [hA'_other _ (fun h ↦ hr (Fin.ext h)) (by dsimp; omega), mul_zero])
          (fun h ↦ (h (Finset.mem_univ i₀)).elim),
        Finset.sum_eq_single l₀ (fun r _ hr ↦ by
          rw [hA'_other _ (by dsimp; omega) (fun h ↦ hr (Fin.ext (by dsimp at h; omega))),
            mul_zero]) (fun h ↦ (h (Finset.mem_univ l₀)).elim), hA'_row1, hA'_row2]
  simp_rw [hcol_split, neg_add, add_mul, neg_mul, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  have hη : ∑ j : Fin N, (A 0)⁻¹ j ⟨i₀.1, by omega⟩ * I j =
      ∫ t in a..b, (∑ j : Fin N, (A 0)⁻¹ j ⟨i₀.1, by omega⟩ * g j t) * ω t :=
    (integral_linearComb_mul hInt _).symm
  have hσ : ∑ j : Fin N, (A 0)⁻¹ j ⟨m + l₀.1, by omega⟩ * I j =
      ∫ t in a..b, (∑ j : Fin N, (A 0)⁻¹ j ⟨m + l₀.1, by omega⟩ * g j t) * ω t :=
    (integral_linearComb_mul hInt _).symm
  let D := deriv (deriv (fun t ↦ ∑ j : Fin N, (A 0)⁻¹ j ⟨m + i.1, by omega⟩ * g j t)) y₀
  have hsum2 : ∑ j : Fin N, (A 0)⁻¹ j ⟨m + l₀.1, by omega⟩ * D * I j =
      D * ∫ t in a..b, (∑ j : Fin N, (A 0)⁻¹ j ⟨m + l₀.1, by omega⟩ * g j t) * ω t := by
    rw [Finset.sum_congr rfl (g := fun j ↦ D * ((A 0)⁻¹ j ⟨m + l₀.1, by omega⟩ * I j))
      fun j _ ↦ by ring, ← Finset.mul_sum, hσ]
  rw [hsum2]
  by_cases hik : i = l₀
  · subst hik; simp only [↓reduceIte, mul_one, hη]; ring
  · simp only [hik, ↓reduceIte, mul_zero, zero_mul, Finset.sum_const_zero, neg_zero, zero_add]
    ring

end Helpers

/-! ### 1. Hermite–Vandermonde and Extended Hermite Systems -/

section HermiteDefinitions

/-- The `2n × 2n` Hermite–Vandermonde matrix of `g : Fin (2 * n) → ℝ → ℝ` at nodes
`x : Fin n → ℝ`: top `n` rows evaluate `g j (x i)` and bottom `n` rows evaluate
`deriv (g j) (x i)`. -/
@[expose] noncomputable def hermiteVandermonde {n : ℕ} (g : Fin (2 * n) → ℝ → ℝ) (x : Fin n → ℝ) :
    Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ :=
  Matrix.of fun i j ↦
    if hi : i.1 < n then g j (x ⟨i.1, hi⟩) else deriv (g j) (x ⟨i.1 - n, by omega⟩)

/-- Definitional unfolding of `hermiteVandermonde`. -/
theorem hermiteVandermonde_def {n : ℕ} (g : Fin (2 * n) → ℝ → ℝ) (x : Fin n → ℝ) :
    hermiteVandermonde g x = Matrix.of fun i j ↦
      if hi : i.1 < n then g j (x ⟨i.1, hi⟩) else deriv (g j) (x ⟨i.1 - n, by omega⟩) := rfl

/-- Top-block entry `(i, j)` of `hermiteVandermonde g x` evaluates `g j (x i)`. -/
@[simp, grind =]
theorem hermiteVandermonde_top {n : ℕ} (g : Fin (2 * n) → ℝ → ℝ) (x : Fin n → ℝ)
    (i : Fin n) (j : Fin (2 * n)) :
    hermiteVandermonde g x ⟨i.1, by omega⟩ j = g j (x i) := by
  simp [hermiteVandermonde_def, i.isLt]

/-- Bottom-block entry `(n + i, j)` of `hermiteVandermonde g x` evaluates `deriv (g j) (x i)`. -/
@[simp, grind =]
theorem hermiteVandermonde_bot {n : ℕ} (g : Fin (2 * n) → ℝ → ℝ) (x : Fin n → ℝ)
    (i : Fin n) (j : Fin (2 * n)) :
    hermiteVandermonde g x ⟨n + i.1, by omega⟩ j = deriv (g j) (x i) := by
  have hnot : ¬ n + i.1 < n := by omega
  simp [hermiteVandermonde_def, hnot]

/-- A tuple `g : Fin (2 * n) → ℝ → ℝ` is a *Hermite system* on `[a, b]` if each `g j` is
differentiable on `Set.Icc a b`, `deriv (g j)` is continuous on `Set.Icc a b`, and
`(hermiteVandermonde g x).det ≠ 0` for every strictly increasing `x : Fin n → ℝ` in
`Set.Icc a b`. -/
@[expose] def IsHermiteSystemOn (a b : ℝ) {n : ℕ} (g : Fin (2 * n) → ℝ → ℝ) : Prop :=
  (∀ j, ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ (g j) t) ∧
    (∀ j, ContinuousOn (deriv (g j)) (Set.Icc a b)) ∧
    ∀ x : Fin n → ℝ, StrictMono x → (∀ i, x i ∈ Set.Icc a b) →
      (hermiteVandermonde g x).det ≠ 0

/-- Definitional unfolding of `IsHermiteSystemOn`. -/
theorem isHermiteSystemOn_def (a b : ℝ) {n : ℕ} (g : Fin (2 * n) → ℝ → ℝ) :
    IsHermiteSystemOn a b g =
      ((∀ j, ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ (g j) t) ∧
        (∀ j, ContinuousOn (deriv (g j)) (Set.Icc a b)) ∧
        ∀ x : Fin n → ℝ, StrictMono x → (∀ i, x i ∈ Set.Icc a b) →
          (hermiteVandermonde g x).det ≠ 0) := rfl

/-- Pointwise characterization of `IsHermiteSystemOn`. -/
@[simp, grind =]
theorem isHermiteSystemOn_iff {a b : ℝ} {n : ℕ} {g : Fin (2 * n) → ℝ → ℝ} :
    IsHermiteSystemOn a b g ↔
      (∀ j, ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ (g j) t) ∧
        (∀ j, ContinuousOn (deriv (g j)) (Set.Icc a b)) ∧
        ∀ x : Fin n → ℝ, StrictMono x → (∀ i, x i ∈ Set.Icc a b) →
          (hermiteVandermonde g x).det ≠ 0 := Iff.rfl

/-- Each basis function in a Hermite system on `[a, b]` is differentiable at every point of
`Set.Icc a b`. -/
theorem IsHermiteSystemOn.differentiableAt {a b : ℝ} {n : ℕ} {g : Fin (2 * n) → ℝ → ℝ}
    (hg : IsHermiteSystemOn a b g) (j : Fin (2 * n)) {t : ℝ} (ht : t ∈ Set.Icc a b) :
    DifferentiableAt ℝ (g j) t := hg.1 j t ht

/-- The derivative of each basis function in a Hermite system on `[a, b]` is continuous on
`Set.Icc a b`. -/
theorem IsHermiteSystemOn.continuousOn_deriv {a b : ℝ} {n : ℕ} {g : Fin (2 * n) → ℝ → ℝ}
    (hg : IsHermiteSystemOn a b g) (j : Fin (2 * n)) :
    ContinuousOn (deriv (g j)) (Set.Icc a b) := hg.2.1 j

/-- Each basis function in a Hermite system on `[a, b]` is continuous on `Set.Icc a b`. -/
theorem IsHermiteSystemOn.continuousOn {a b : ℝ} {n : ℕ} {g : Fin (2 * n) → ℝ → ℝ}
    (hg : IsHermiteSystemOn a b g) (j : Fin (2 * n)) : ContinuousOn (g j) (Set.Icc a b) :=
  fun _ ht ↦ (hg.differentiableAt j ht).continuousAt.continuousWithinAt

/-- Nonvanishing of `(hermiteVandermonde g x).det` for strictly increasing nodes in `[a, b]`. -/
theorem IsHermiteSystemOn.det_ne_zero {a b : ℝ} {n : ℕ} {g : Fin (2 * n) → ℝ → ℝ}
    (hg : IsHermiteSystemOn a b g) {x : Fin n → ℝ} (hx : StrictMono x)
    (hxIcc : ∀ i, x i ∈ Set.Icc a b) : (hermiteVandermonde g x).det ≠ 0 := hg.2.2 x hx hxIcc

/-- Nonvanishing of `(hermiteVandermonde g x).det` for any injective node tuple in `[a, b]`. -/
theorem IsHermiteSystemOn.det_ne_zero_of_injective {a b : ℝ} {n : ℕ} {g : Fin (2 * n) → ℝ → ℝ}
    (hg : IsHermiteSystemOn a b g) {x : Fin n → ℝ} (hx : Function.Injective x)
    (hxIcc : ∀ i, x i ∈ Set.Icc a b) : (hermiteVandermonde g x).det ≠ 0 := by
  classical
  -- Step 1: Sort `Set.range x` into a strictly increasing tuple `y` and align via `σ : Perm`.
  let S : Finset ℝ := Finset.univ.image x
  have hS : S.card = n := by rw [Finset.card_image_of_injective _ hx, Finset.card_fin]
  let y : Fin n ↪o ℝ := S.orderEmbOfFin hS
  have hyIcc : ∀ i, y i ∈ Set.Icc a b := fun i ↦ by
    obtain ⟨k, _, hk⟩ := Finset.mem_image.mp (Finset.orderEmbOfFin_mem S hS i)
    exact hk ▸ hxIcc k
  have hrange : Set.range x = Set.range y := by
    have hrS : (S : Set ℝ) = Set.range x := by ext r; simp [S]
    rw [← hrS, Finset.range_orderEmbOfFin]
  have hmem : ∀ i : Fin n, ∃ k : Fin n, y k = x i := fun i ↦ by
    rw [← Set.mem_range, ← hrange]; exact Set.mem_range_self i
  let σ : Equiv.Perm (Fin n) := Equiv.ofBijective (fun i ↦ Classical.choose (hmem i))
    ((Finite.injective_iff_bijective).mp fun i₁ i₂ h ↦ hx <|
      (Classical.choose_spec (hmem i₁)).symm.trans
        ((congrArg y h).trans (Classical.choose_spec (hmem i₂))))
  have hxy : ∀ i, y (σ i) = x i := fun i ↦ Classical.choose_spec (hmem i)
  -- Step 2: Lift `σ` to the block-diagonal row permutation `τ` on `Fin (2 * n)`.
  let f : Equiv.Perm (Fin n) → Fin (2 * n) → Fin (2 * n) := fun π r ↦
    if hr : r.1 < n then ⟨(π ⟨r.1, hr⟩).1, by omega⟩
    else ⟨n + (π ⟨r.1 - n, by omega⟩).1, by omega⟩
  have hf_inv : ∀ (π : Equiv.Perm (Fin n)) (r : Fin (2 * n)), f π.symm (f π r) = r := by
    intro π r
    by_cases hr : r.1 < n
    · ext; simp [f, hr, (π ⟨r.1, hr⟩).isLt]
    · have h1 : ¬ (n + (π ⟨r.1 - n, by omega⟩).1) < n := by omega
      ext; simp [f, hr, h1]; omega
  let τ : Equiv.Perm (Fin (2 * n)) := ⟨f σ, f σ.symm, hf_inv σ, hf_inv σ.symm⟩
  have hmat : hermiteVandermonde g x = (hermiteVandermonde g y).submatrix τ id := by
    ext r j
    rw [Matrix.submatrix_apply, id_eq, hermiteVandermonde_def, hermiteVandermonde_def,
      Matrix.of_apply, Matrix.of_apply]
    split_ifs with h1 h2 h2
    · have hsub : (⟨(τ r).1, h2⟩ : Fin n) = σ ⟨r.1, h1⟩ := by ext; simp [τ, f, h1]
      rw [hsub, hxy]
    · simp [τ, f, h1] at h2
    · have hlt : (τ r).1 < n := h2; simp [τ, f, h1] at hlt
    · have hsub : (⟨(τ r).1 - n, by omega⟩ : Fin n) = σ ⟨r.1 - n, by omega⟩ := by
        ext; simp [τ, f, h1]
      rw [hsub, hxy]
  rw [hmat, Matrix.det_permute, mul_ne_zero_iff]
  exact ⟨Int.cast_ne_zero.mpr (Units.ne_zero _), hg.det_ne_zero y.strictMono hyIcc⟩

/-- Restriction of a Hermite system to any subinterval `Set.Icc c d ⊆ Set.Icc a b`. -/
theorem IsHermiteSystemOn.mono {a b c d : ℝ} {n : ℕ} {g : Fin (2 * n) → ℝ → ℝ}
    (hg : IsHermiteSystemOn a b g) (hsub : Set.Icc c d ⊆ Set.Icc a b) :
    IsHermiteSystemOn c d g :=
  ⟨fun j _ ht ↦ hg.differentiableAt j (hsub ht),
    fun j ↦ (hg.continuousOn_deriv j).mono hsub,
    fun _ hx hxIcc ↦ hg.det_ne_zero hx fun i ↦ hsub (hxIcc i)⟩

/-- A tuple `g : Fin (2 * n) → ℝ → ℝ` is an *extended Hermite system* on `[a, b]` if it is both a
Chebyshev system and a Hermite system on `[a, b]`. -/
@[expose] def IsExtendedHermiteSystemOn (a b : ℝ) {n : ℕ} (g : Fin (2 * n) → ℝ → ℝ) : Prop :=
  IsChebyshevSystemOn a b g ∧ IsHermiteSystemOn a b g

/-- Definitional unfolding of `IsExtendedHermiteSystemOn`. -/
theorem isExtendedHermiteSystemOn_def (a b : ℝ) {n : ℕ} (g : Fin (2 * n) → ℝ → ℝ) :
    IsExtendedHermiteSystemOn a b g =
      (IsChebyshevSystemOn a b g ∧ IsHermiteSystemOn a b g) := rfl

/-- Characterization of `IsExtendedHermiteSystemOn` as Chebyshev plus Hermite system. -/
@[simp, grind =]
theorem isExtendedHermiteSystemOn_iff {a b : ℝ} {n : ℕ} {g : Fin (2 * n) → ℝ → ℝ} :
    IsExtendedHermiteSystemOn a b g ↔ IsChebyshevSystemOn a b g ∧ IsHermiteSystemOn a b g := Iff.rfl

/-- Extract the underlying `IsChebyshevSystemOn` from an `IsExtendedHermiteSystemOn`. -/
theorem IsExtendedHermiteSystemOn.toIsChebyshevSystemOn {a b : ℝ} {n : ℕ}
    {g : Fin (2 * n) → ℝ → ℝ} (hg : IsExtendedHermiteSystemOn a b g) :
    IsChebyshevSystemOn a b g := hg.1

/-- Extract the underlying `IsHermiteSystemOn` from an `IsExtendedHermiteSystemOn`. -/
theorem IsExtendedHermiteSystemOn.toIsHermiteSystemOn {a b : ℝ} {n : ℕ}
    {g : Fin (2 * n) → ℝ → ℝ} (hg : IsExtendedHermiteSystemOn a b g) :
    IsHermiteSystemOn a b g := hg.2

/-- Every extended Hermite system on `[a, b]` is a $C^1$ Chebyshev system on `[a, b]`. -/
theorem IsExtendedHermiteSystemOn.toIsC1ChebyshevSystemOn {a b : ℝ} {n : ℕ}
    {g : Fin (2 * n) → ℝ → ℝ} (hg : IsExtendedHermiteSystemOn a b g) :
    IsC1ChebyshevSystemOn a b g :=
  ⟨fun j _ ht ↦ hg.2.differentiableAt j ht, hg.2.continuousOn_deriv, hg.1⟩

/-- Restriction of an extended Hermite system to any subinterval `Set.Icc c d ⊆ Set.Icc a b`. -/
theorem IsExtendedHermiteSystemOn.mono {a b c d : ℝ} {n : ℕ} {g : Fin (2 * n) → ℝ → ℝ}
    (hg : IsExtendedHermiteSystemOn a b g) (hsub : Set.Icc c d ⊆ Set.Icc a b) :
    IsExtendedHermiteSystemOn c d g :=
  ⟨hg.1.mono hsub, hg.2.mono hsub⟩

end HermiteDefinitions

/-! ### 2. Wronskian and ECT Bridge -/

section WronskianBridge

private lemma icc_subset_ioo_pad (a b : ℝ) : Set.Icc a b ⊆ Set.Ioo (a - 1) (b + 1) :=
  fun _ ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩

private lemma c1_regularity_of_hasNonvanishingWronskiansOn {a b : ℝ} {n : ℕ} (_hn : 1 ≤ n)
    {g : Fin (2 * n) → ℝ → ℝ} (hg : Real.HasNonvanishingWronskiansOn g (Set.Ioo (a - 1) (b + 1))) :
    (∀ j, ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ (g j) t) ∧
      (∀ j, ContinuousOn (deriv (g j)) (Set.Icc a b)) := by
  have h1_le : (1 : WithTop ℕ∞) ≤ ((2 * n - 1 : ℕ) : WithTop ℕ∞) :=
    Nat.cast_le.mpr (by omega)
  have hcd1 : ∀ j, ∀ t ∈ Set.Icc a b, ContDiffAt ℝ 1 (g j) t := fun j t ht ↦
    (hg.1 j t (icc_subset_ioo_pad a b ht)).of_le h1_le
  refine ⟨fun j t ht ↦ (hcd1 j t ht).differentiableAt one_ne_zero, fun j t ht ↦ ?_⟩
  have hcd0 : ContDiffAt ℝ (0 : ℕ) (deriv (g j)) t := by
    simpa using (hcd1 j t ht).derivWithin (m := (0 : ℕ)) (by norm_num)
  exact hcd0.continuousAt.continuousWithinAt

private lemma det_ne_zero_of_hasNonvanishingWronskiansOn {a b : ℝ} {n k : ℕ} (_hn : 1 ≤ n)
    {g : Fin (2 * n) → ℝ → ℝ} (hg : Real.HasNonvanishingWronskiansOn g (Set.Ioo (a - 1) (b + 1)))
    {x : Fin k → ℝ} (hxIcc : ∀ i, x i ∈ Set.Icc a b)
    {M : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ} (m : ℝ → ℕ)
    (hmul : ∀ c : Fin (2 * n) → ℝ, M *ᵥ c = 0 →
      ∀ z ∈ Finset.univ.image x, ∀ j < m z,
        iteratedDeriv j (fun t ↦ ∑ l, c l * g l t) z = 0)
    (hsum : 2 * n ≤ ∑ z ∈ Finset.univ.image x, m z) : M.det ≠ 0 := by
  intro hdet
  obtain ⟨c, hc, hMc⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hZ_sub : ((Finset.univ.image x : Finset ℝ) : Set ℝ) ⊆ Set.Ioo (a - 1) (b + 1) :=
    fun z hz ↦ by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hz)
      exact icc_subset_ioo_pad a b (hxIcc i)
  have hbound := hg.sum_zero_multiplicity_le hc hZ_sub m (hmul c hMc)
  omega

/-- Nonvanishing leading principal Wronskians on `(a - 1, b + 1)` imply `IsChebyshevSystemOn` on
`[a, b]`. -/
theorem hasNonvanishingWronskiansOn_to_isChebyshevSystemOn {a b : ℝ} {n : ℕ} (hn : 1 ≤ n)
    {g : Fin (2 * n) → ℝ → ℝ}
    (hg : Real.HasNonvanishingWronskiansOn g (Set.Ioo (a - 1) (b + 1))) :
    IsChebyshevSystemOn a b g := by
  have hreg := c1_regularity_of_hasNonvanishingWronskiansOn hn hg
  refine (isChebyshevSystemOn_iff).mpr
    ⟨fun j t ht ↦ (hreg.1 j t ht).continuousAt.continuousWithinAt, fun x hx hxIcc ↦ ?_⟩
  refine det_ne_zero_of_hasNonvanishingWronskiansOn hn hg hxIcc (fun _ ↦ 1)
    (fun c hMc z hz j hj ↦ ?_) ?_
  · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
    rw [Nat.lt_one_iff.mp hj, iteratedDeriv_zero]
    simpa [Matrix.mulVec, dotProduct, collocationMatrix_apply, mul_comm] using congrFun hMc i
  · rw [Finset.sum_const, Finset.card_image_of_injective _ hx.injective, Finset.card_fin,
      smul_eq_mul, mul_one]

/-- Nonvanishing leading principal Wronskians on `(a - 1, b + 1)` imply `IsHermiteSystemOn` on
`[a, b]`. -/
theorem hasNonvanishingWronskiansOn_to_isHermiteSystemOn {a b : ℝ} {n : ℕ} (hn : 1 ≤ n)
    {g : Fin (2 * n) → ℝ → ℝ}
    (hg : Real.HasNonvanishingWronskiansOn g (Set.Ioo (a - 1) (b + 1))) :
    IsHermiteSystemOn a b g := by
  have hreg := c1_regularity_of_hasNonvanishingWronskiansOn hn hg
  refine (isHermiteSystemOn_iff).mpr ⟨hreg.1, hreg.2, fun x hx hxIcc ↦ ?_⟩
  refine det_ne_zero_of_hasNonvanishingWronskiansOn hn hg hxIcc (fun _ ↦ 2)
    (fun c hMc z hz j hj ↦ ?_) ?_
  · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
    · simpa [iteratedDeriv_zero, Matrix.mulVec, dotProduct, mul_comm] using
        congrFun hMc ⟨i.1, by omega⟩
    · rw [iteratedDeriv_one, deriv_linearComb (fun l ↦ hreg.1 l (x i) (hxIcc i))]
      simpa [Matrix.mulVec, dotProduct, mul_comm] using congrFun hMc ⟨n + i.1, by omega⟩
  · rw [Finset.sum_const, Finset.card_image_of_injective _ hx.injective, Finset.card_fin,
      smul_eq_mul, mul_comm]

/-- Nonvanishing leading principal Wronskians on `(a - 1, b + 1)` imply
`IsExtendedHermiteSystemOn` on `[a, b]`. -/
theorem hasNonvanishingWronskiansOn_to_isExtendedHermiteSystemOn {a b : ℝ} {n : ℕ} (hn : 1 ≤ n)
    {g : Fin (2 * n) → ℝ → ℝ}
    (hg : Real.HasNonvanishingWronskiansOn g (Set.Ioo (a - 1) (b + 1))) :
    IsExtendedHermiteSystemOn a b g :=
  ⟨hasNonvanishingWronskiansOn_to_isChebyshevSystemOn hn hg,
    hasNonvanishingWronskiansOn_to_isHermiteSystemOn hn hg⟩

/-- Nonvanishing leading principal Wronskians on `(a - 1, b + 1)` imply `IsC1ChebyshevSystemOn`
on `[a, b]`. -/
theorem hasNonvanishingWronskiansOn_to_isC1ChebyshevSystemOn {a b : ℝ} {n : ℕ} (hn : 1 ≤ n)
    {g : Fin (2 * n) → ℝ → ℝ}
    (hg : Real.HasNonvanishingWronskiansOn g (Set.Ioo (a - 1) (b + 1))) :
    IsC1ChebyshevSystemOn a b g :=
  (hasNonvanishingWronskiansOn_to_isExtendedHermiteSystemOn hn hg).toIsC1ChebyshevSystemOn

/-- Every ECT system on `(a - 1, b + 1)` is an extended Hermite system on `[a, b]`. -/
theorem isECTSystemOn_to_isExtendedHermiteSystemOn {a b : ℝ} {n : ℕ} (hn : 1 ≤ n)
    {g : Fin (2 * n) → ℝ → ℝ} (hg : Real.IsECTSystemOn g (Set.Ioo (a - 1) (b + 1))) :
    IsExtendedHermiteSystemOn a b g :=
  hasNonvanishingWronskiansOn_to_isExtendedHermiteSystemOn hn hg.hasNonvanishingWronskiansOn

/-- Every ECT system on `(a - 1, b + 1)` is a $C^1$ Chebyshev system on `[a, b]`. -/
theorem isECTSystemOn_to_isC1ChebyshevSystemOn {a b : ℝ} {n : ℕ} (hn : 1 ≤ n)
    {g : Fin (2 * n) → ℝ → ℝ} (hg : Real.IsECTSystemOn g (Set.Ioo (a - 1) (b + 1))) :
    IsC1ChebyshevSystemOn a b g :=
  hasNonvanishingWronskiansOn_to_isC1ChebyshevSystemOn hn hg.hasNonvanishingWronskiansOn

end WronskianBridge

/-! ### 3. Hermite–Lagrange Basis and Ma–Rokhlin–Wandzura GGQ Characterization -/

section HermiteLagrangeGGQ

/-- Hermite–Lagrange value basis function `η_k` associated with `g : Fin (2 * n) → ℝ → ℝ` and
nodes `x : Fin n → ℝ`, formed from column `k` of `(hermiteVandermonde g x)⁻¹`. -/
@[expose] noncomputable def hermiteEta {n : ℕ} (g : Fin (2 * n) → ℝ → ℝ) (x : Fin n → ℝ)
    (k : Fin n) (t : ℝ) : ℝ :=
  ∑ j : Fin (2 * n), (hermiteVandermonde g x)⁻¹ j ⟨k.1, by omega⟩ * g j t

/-- Definitional unfolding of `hermiteEta`. -/
theorem hermiteEta_def {n : ℕ} (g : Fin (2 * n) → ℝ → ℝ) (x : Fin n → ℝ) (k : Fin n) :
    hermiteEta g x k =
      fun t ↦ ∑ j : Fin (2 * n), (hermiteVandermonde g x)⁻¹ j ⟨k.1, by omega⟩ * g j t := rfl

/-- Pointwise evaluation formula for `hermiteEta g x k t`. -/
@[simp, grind =]
theorem hermiteEta_apply {n : ℕ} (g : Fin (2 * n) → ℝ → ℝ) (x : Fin n → ℝ) (k : Fin n)
    (t : ℝ) :
    hermiteEta g x k t =
      ∑ j : Fin (2 * n), (hermiteVandermonde g x)⁻¹ j ⟨k.1, by omega⟩ * g j t := rfl

/-- Hermite–Lagrange derivative basis function `σ_k` associated with `g : Fin (2 * n) → ℝ → ℝ`
and nodes `x : Fin n → ℝ`, formed from column `n + k` of `(hermiteVandermonde g x)⁻¹`. -/
@[expose] noncomputable def hermiteSigma {n : ℕ} (g : Fin (2 * n) → ℝ → ℝ) (x : Fin n → ℝ)
    (k : Fin n) (t : ℝ) : ℝ :=
  ∑ j : Fin (2 * n), (hermiteVandermonde g x)⁻¹ j ⟨n + k.1, by omega⟩ * g j t

/-- Definitional unfolding of `hermiteSigma`. -/
theorem hermiteSigma_def {n : ℕ} (g : Fin (2 * n) → ℝ → ℝ) (x : Fin n → ℝ) (k : Fin n) :
    hermiteSigma g x k =
      fun t ↦ ∑ j : Fin (2 * n), (hermiteVandermonde g x)⁻¹ j ⟨n + k.1, by omega⟩ * g j t := rfl

/-- Pointwise evaluation formula for `hermiteSigma g x k t`. -/
@[simp, grind =]
theorem hermiteSigma_apply {n : ℕ} (g : Fin (2 * n) → ℝ → ℝ) (x : Fin n → ℝ) (k : Fin n)
    (t : ℝ) :
    hermiteSigma g x k t =
      ∑ j : Fin (2 * n), (hermiteVandermonde g x)⁻¹ j ⟨n + k.1, by omega⟩ * g j t := rfl

/-- Each `hermiteEta g x k` lies in `Submodule.span ℝ (Set.range g)`. -/
theorem hermiteEta_mem_span {n : ℕ} (g : Fin (2 * n) → ℝ → ℝ) (x : Fin n → ℝ) (k : Fin n) :
    hermiteEta g x k ∈ Submodule.span ℝ (Set.range g) := linearComb_mem_span g _

/-- Each `hermiteSigma g x k` lies in `Submodule.span ℝ (Set.range g)`. -/
theorem hermiteSigma_mem_span {n : ℕ} (g : Fin (2 * n) → ℝ → ℝ) (x : Fin n → ℝ) (k : Fin n) :
    hermiteSigma g x k ∈ Submodule.span ℝ (Set.range g) := linearComb_mem_span g _

/-- Nodal biorthogonality of `hermiteEta`: `η_k(x_i) = δ_{i,k}`. -/
theorem hermiteEta_apply_node {n : ℕ} {g : Fin (2 * n) → ℝ → ℝ} {x : Fin n → ℝ}
    (hdet : (hermiteVandermonde g x).det ≠ 0) (i k : Fin n) :
    hermiteEta g x k (x i) = if i = k then 1 else 0 := by
  simpa [hermiteEta_apply, Fin.ext_iff] using
    inv_mul_row_eval hdet ⟨i.1, by omega⟩ ⟨k.1, by omega⟩ (hermiteVandermonde_top g x i)

/-- Derivative vanishing of `hermiteEta` at the nodes: `η_k'(x_i) = 0`. -/
theorem deriv_hermiteEta_apply_node {n : ℕ} {g : Fin (2 * n) → ℝ → ℝ} {x : Fin n → ℝ}
    (hdet : (hermiteVandermonde g x).det ≠ 0) (i k : Fin n)
    (hdiff : ∀ j, DifferentiableAt ℝ (g j) (x i)) :
    deriv (hermiteEta g x k) (x i) = 0 := by
  rw [hermiteEta_def, deriv_linearComb hdiff]
  have hne : (⟨n + i.1, by omega⟩ : Fin (2 * n)) ≠ ⟨k.1, by omega⟩ := by
    intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
  simpa [hne] using
    inv_mul_row_eval hdet ⟨n + i.1, by omega⟩ ⟨k.1, by omega⟩ (hermiteVandermonde_bot g x i)

/-- Nodal vanishing of `hermiteSigma`: `σ_k(x_i) = 0`. -/
theorem hermiteSigma_apply_node {n : ℕ} {g : Fin (2 * n) → ℝ → ℝ} {x : Fin n → ℝ}
    (hdet : (hermiteVandermonde g x).det ≠ 0) (i k : Fin n) :
    hermiteSigma g x k (x i) = 0 := by
  have hne : (⟨i.1, by omega⟩ : Fin (2 * n)) ≠ ⟨n + k.1, by omega⟩ := by
    intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
  simpa [hermiteSigma_apply, hne] using
    inv_mul_row_eval hdet ⟨i.1, by omega⟩ ⟨n + k.1, by omega⟩ (hermiteVandermonde_top g x i)

/-- Derivative biorthogonality of `hermiteSigma` at the nodes: `σ_k'(x_i) = δ_{i,k}`. -/
theorem deriv_hermiteSigma_apply_node {n : ℕ} {g : Fin (2 * n) → ℝ → ℝ} {x : Fin n → ℝ}
    (hdet : (hermiteVandermonde g x).det ≠ 0) (i k : Fin n)
    (hdiff : ∀ j, DifferentiableAt ℝ (g j) (x i)) :
    deriv (hermiteSigma g x k) (x i) = if i = k then 1 else 0 := by
  rw [hermiteSigma_def, deriv_linearComb hdiff]
  have heq : ((⟨n + i.1, by omega⟩ : Fin (2 * n)) = ⟨n + k.1, by omega⟩) ↔ i = k := by
    simp [Fin.ext_iff]
  simp only [← heq]
  exact inv_mul_row_eval hdet ⟨n + i.1, by omega⟩ ⟨n + k.1, by omega⟩
    (hermiteVandermonde_bot g x i)

/-- Hermite–Lagrange basis reconstruction for `f ∈ Submodule.span ℝ (Set.range g)`. -/
theorem hermite_span_reconstruction {n : ℕ} {g : Fin (2 * n) → ℝ → ℝ} {x : Fin n → ℝ}
    (hdet : (hermiteVandermonde g x).det ≠ 0)
    (hdiff : ∀ j i, DifferentiableAt ℝ (g j) (x i))
    {f : ℝ → ℝ} (hf : f ∈ Submodule.span ℝ (Set.range g)) (t : ℝ) :
    f t = ∑ k : Fin n, f (x k) * hermiteEta g x k t +
      ∑ k : Fin n, deriv f (x k) * hermiteSigma g x k t :=
  split_span_reconstruction (by omega : n + n = 2 * n) hdet
    (hermiteVandermonde_top g x) (hermiteVandermonde_bot g x) hdiff hf t

/-- Unique weight formula: `w k = ∫ t in a..b, hermiteEta g x k t * ω t`. -/
theorem weights_eq_integral_hermiteEta {a b : ℝ} {ω : ℝ → ℝ} {n : ℕ}
    {g : Fin (2 * n) → ℝ → ℝ} {x w : Fin n → ℝ}
    (hdet : (hermiteVandermonde g x).det ≠ 0)
    (hexact : IsWeightedExactOn a b ω (Submodule.span ℝ (Set.range g)) x w) (k : Fin n) :
    w k = ∫ t in a..b, hermiteEta g x k t * ω t := by
  have h := hexact.apply (hermiteEta_mem_span g x k)
  have hsum : ∑ i : Fin n, w i * hermiteEta g x k (x i) = w k := by
    simp_rw [hermiteEta_apply_node hdet]; simp
  exact hsum ▸ h

/-- **Ma–Rokhlin–Wandzura GGQ characterization**: under `(hermiteVandermonde g x).det ≠ 0`,
differentiability of `g` at `x`, and integrability of `g j * ω`, there exist weights
`w : Fin n → ℝ` making `(x, w)` weighted-exact on `Submodule.span ℝ (Set.range g)` if and only if
`∫ t in a..b, hermiteSigma g x k t * ω t = 0` for all `k : Fin n`. -/
theorem ma_ggq_iff {a b : ℝ} {ω : ℝ → ℝ} {n : ℕ} {g : Fin (2 * n) → ℝ → ℝ} {x : Fin n → ℝ}
    (hdet : (hermiteVandermonde g x).det ≠ 0)
    (hdiff : ∀ j i, DifferentiableAt ℝ (g j) (x i))
    (hInt : ∀ j, IntervalIntegrable (fun t ↦ g j t * ω t) MeasureTheory.volume a b) :
    (∃ w : Fin n → ℝ, IsWeightedExactOn a b ω (Submodule.span ℝ (Set.range g)) x w) ↔
      ∀ k : Fin n, ∫ t in a..b, hermiteSigma g x k t * ω t = 0 :=
  split_quadrature_iff (by omega : n + n = 2 * n) hdet
    (hermiteVandermonde_top g x) (hermiteVandermonde_bot g x) hdiff hInt

/-- **Diagonal quasi-Newton Jacobian identity for GGQ**: differentiating
`s ↦ ∫ t in a..b, hermiteSigma g (Function.update x k (x k + s)) i t * ω t` at `s = 0` yields
`-(if i = k then ∫ hermiteEta_k * ω else 0) -`
`deriv (deriv (hermiteSigma_i)) (x k) * ∫ hermiteSigma_k * ω`. -/
theorem hasDerivAt_integral_hermiteSigma_update {a b : ℝ} {ω : ℝ → ℝ} {n : ℕ}
    {g : Fin (2 * n) → ℝ → ℝ} {x : Fin n → ℝ} (i k : Fin n)
    (hdet : (hermiteVandermonde g x).det ≠ 0)
    (hnhds : ∀ j, ∀ᶠ t in 𝓝 (x k), DifferentiableAt ℝ (g j) t)
    (hdiff2 : ∀ j, DifferentiableAt ℝ (deriv (g j)) (x k))
    (hInt : ∀ j, IntervalIntegrable (fun t ↦ g j t * ω t) MeasureTheory.volume a b) :
    HasDerivAt
      (fun s ↦ ∫ t in a..b, hermiteSigma g (Function.update x k (x k + s)) i t * ω t)
      (-(if i = k then ∫ t in a..b, hermiteEta g x k t * ω t else 0) -
        deriv (deriv (hermiteSigma g x i)) (x k) *
          ∫ t in a..b, hermiteSigma g x k t * ω t) 0 := by
  let A : ℝ → Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ :=
    fun s ↦ hermiteVandermonde g (Function.update x k (x k + s))
  have hA0 : A 0 = hermiteVandermonde g x := by simp [A]
  have hsplit := hasDerivAt_integral_splitSigma_update (by omega : n + n = 2 * n) A k k i (x k)
    (hA0 ▸ hdet) (fun s c ↦ by simp [A]) (fun s c ↦ by simp [A])
    (fun r hr1 hr2 s c ↦ by
      by_cases hr : r.1 < n
      · have hne : (⟨r.1, hr⟩ : Fin n) ≠ k := fun h ↦ hr1 (congrArg Fin.val h)
        simp [A, hermiteVandermonde_def, hr, hne]
      · have hne : (⟨r.1 - n, by omega⟩ : Fin n) ≠ k := fun h ↦ by
          apply hr2; have hv := congrArg Fin.val h; dsimp at hv; omega
        simp [A, hermiteVandermonde_def, hr, hne])
    hnhds hdiff2 hInt
  rw [hA0] at hsplit
  exact hsplit

/-- At any GGQ solution `(x, w)`, the quasi-Newton Jacobian is strictly diagonal:
`-(if i = k then w k else 0)`. -/
theorem hasDerivAt_integral_hermiteSigma_update_of_isWeightedExactOn {a b : ℝ} {ω : ℝ → ℝ}
    {n : ℕ} {g : Fin (2 * n) → ℝ → ℝ} {x w : Fin n → ℝ} (i k : Fin n)
    (hdet : (hermiteVandermonde g x).det ≠ 0)
    (hnhds : ∀ j, ∀ᶠ t in 𝓝 (x k), DifferentiableAt ℝ (g j) t)
    (hdiff2 : ∀ j, DifferentiableAt ℝ (deriv (g j)) (x k))
    (hInt : ∀ j, IntervalIntegrable (fun t ↦ g j t * ω t) MeasureTheory.volume a b)
    (hexact : IsWeightedExactOn a b ω (Submodule.span ℝ (Set.range g)) x w) :
    HasDerivAt
      (fun s ↦ ∫ t in a..b, hermiteSigma g (Function.update x k (x k + s)) i t * ω t)
      (-(if i = k then w k else 0)) 0 := by
  have h := hasDerivAt_integral_hermiteSigma_update i k hdet hnhds hdiff2 hInt
  have hσ0 : ∫ t in a..b, hermiteSigma g x k t * ω t = 0 := by
    have hmem := hexact.apply (hermiteSigma_mem_span g x k)
    simp_rw [hermiteSigma_apply_node hdet, mul_zero, Finset.sum_const_zero] at hmem
    exact hmem.symm
  rw [← weights_eq_integral_hermiteEta hdet hexact k, hσ0, mul_zero, sub_zero] at h
  exact h

end HermiteLagrangeGGQ

/-! ### 4. Yarvin–Rokhlin Continuation Functional -/

section ContinuationFunctional

/-- Yarvin–Rokhlin measure-continuation functional:
`L_t(f) = t * ∫ x in a..b, f x * ω x + (1 - t) * ∑ k, f (c k)`. -/
@[expose] noncomputable def continuationFunctional (a b t : ℝ) (ω : ℝ → ℝ) {n : ℕ} (c : Fin n → ℝ)
    (f : ℝ → ℝ) : ℝ :=
  t * (∫ x in a..b, f x * ω x) + (1 - t) * ∑ k : Fin n, f (c k)

/-- Definitional unfolding of `continuationFunctional`. -/
theorem continuationFunctional_def (a b t : ℝ) (ω : ℝ → ℝ) {n : ℕ} (c : Fin n → ℝ)
    (f : ℝ → ℝ) :
    continuationFunctional a b t ω c f =
      t * (∫ x in a..b, f x * ω x) + (1 - t) * ∑ k : Fin n, f (c k) := rfl

/-- At `t = 0`, `continuationFunctional` reduces to the unweighted node sum `∑ k, f (c k)`. -/
@[simp, grind =]
theorem continuationFunctional_zero (a b : ℝ) (ω : ℝ → ℝ) {n : ℕ} (c : Fin n → ℝ) (f : ℝ → ℝ) :
    continuationFunctional a b 0 ω c f = ∑ k : Fin n, f (c k) := by
  simp [continuationFunctional_def]

/-- At `t = 0`, `continuationFunctional` agrees with the unit-weight discrete quadrature sum. -/
theorem continuationFunctional_zero_weights_one (a b : ℝ) (ω : ℝ → ℝ) {n : ℕ} (c : Fin n → ℝ)
    (f : ℝ → ℝ) :
    continuationFunctional a b 0 ω c f = ∑ k : Fin n, (1 : ℝ) * f (c k) := by
  simp [continuationFunctional_def]

/-- At `t = 1`, `continuationFunctional` reduces to the weighted integral
`∫ x in a..b, f x * ω x`. -/
@[simp, grind =]
theorem continuationFunctional_one (a b : ℝ) (ω : ℝ → ℝ) {n : ℕ} (c : Fin n → ℝ) (f : ℝ → ℝ) :
    continuationFunctional a b 1 ω c f = ∫ x in a..b, f x * ω x := by
  simp [continuationFunctional_def]

/-- Vanishing of `continuationFunctional` on the zero function. -/
@[simp, grind =]
theorem continuationFunctional_zero_fun (a b t : ℝ) (ω : ℝ → ℝ) {n : ℕ} (c : Fin n → ℝ) :
    continuationFunctional a b t ω c 0 = 0 := by
  simp [continuationFunctional_def]

/-- Additivity of `continuationFunctional` on interval-integrable pairs `(f₁ * ω, f₂ * ω)`. -/
theorem continuationFunctional_add (a b t : ℝ) (ω : ℝ → ℝ) {n : ℕ} (c : Fin n → ℝ)
    {f₁ f₂ : ℝ → ℝ}
    (hf₁ : IntervalIntegrable (fun x ↦ f₁ x * ω x) MeasureTheory.volume a b)
    (hf₂ : IntervalIntegrable (fun x ↦ f₂ x * ω x) MeasureTheory.volume a b) :
    continuationFunctional a b t ω c (f₁ + f₂) =
      continuationFunctional a b t ω c f₁ + continuationFunctional a b t ω c f₂ := by
  have hadd : (fun x ↦ (f₁ + f₂) x * ω x) = fun x ↦ f₁ x * ω x + f₂ x * ω x := by
    ext x; simp [add_mul]
  rw [continuationFunctional_def, hadd, intervalIntegral.integral_add hf₁ hf₂]
  simp only [Pi.add_apply, Finset.sum_add_distrib, continuationFunctional_def]; ring

/-- Homogeneity of `continuationFunctional` under scalar multiplication. -/
theorem continuationFunctional_smul (a b t : ℝ) (ω : ℝ → ℝ) {n : ℕ} (c : Fin n → ℝ)
    (r : ℝ) (f : ℝ → ℝ) :
    continuationFunctional a b t ω c (r • f) = r * continuationFunctional a b t ω c f := by
  have hsmul : (fun x ↦ (r • f) x * ω x) = fun x ↦ r * (f x * ω x) := by
    ext x; simp [smul_eq_mul, mul_assoc]
  rw [continuationFunctional_def, hsmul, intervalIntegral.integral_const_mul]
  simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, continuationFunctional_def]; ring

private lemma integral_mul_pos_of_nonneg_nonzero {a b : ℝ} (hab : a < b) {ω f : ℝ → ℝ}
    (hω_cont : ContinuousOn ω (Set.Icc a b)) (hω_nonneg : ∀ x ∈ Set.Icc a b, 0 ≤ ω x)
    (hω_pos : ∀ x ∈ Set.Ioo a b, 0 < ω x) (hf_cont : ContinuousOn f (Set.Icc a b))
    (hf_nonneg : ∀ x ∈ Set.Icc a b, 0 ≤ f x) (hf_pos : ∃ x₀ ∈ Set.Icc a b, 0 < f x₀) :
    0 < ∫ x in a..b, f x * ω x := by
  obtain ⟨x₀, hx₀, hfx₀⟩ := hf_pos
  obtain ⟨U, hU_open, hx₀U, hUsub⟩ := mem_nhdsWithin.mp
    ((hf_cont x₀ hx₀).preimage_mem_nhdsWithin (Ioi_mem_nhds hfx₀))
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (hU_open.mem_nhds hx₀U)
  let y : ℝ :=
    if x₀ = a then min ((a + b) / 2) (a + δ / 2)
    else if x₀ = b then max ((a + b) / 2) (b - δ / 2) else x₀
  have hy_oo : y ∈ Set.Ioo a b := by
    dsimp [y]; split_ifs with h1 h2
    · exact ⟨lt_min (by linarith) (by linarith), (min_le_left _ _).trans_lt (by linarith)⟩
    · exact ⟨(le_max_left _ _).trans_lt' (by linarith), max_lt (by linarith) (by linarith)⟩
    · exact ⟨lt_of_le_of_ne hx₀.1 (Ne.symm h1), lt_of_le_of_ne hx₀.2 h2⟩
  have hy_dist : y ∈ Metric.ball x₀ δ := by
    rw [Metric.mem_ball, Real.dist_eq]; dsimp [y]; split_ifs with h1 h2
    · rw [h1, abs_of_pos (sub_pos.mpr (lt_min (by linarith) (by linarith)))]
      linarith [min_le_right ((a + b) / 2) (a + δ / 2)]
    · rw [h2, abs_of_neg (sub_neg.mpr (max_lt (by linarith) (by linarith))), neg_sub]
      linarith [le_max_right ((a + b) / 2) (b - δ / 2)]
    · simpa using hδ
  have hfy : 0 < f y := hUsub ⟨hball hy_dist, Set.Ioo_subset_Icc_self hy_oo⟩
  exact intervalIntegral.integral_pos hab (hf_cont.mul hω_cont)
    (fun x hx ↦ mul_nonneg (hf_nonneg x (Set.Ioc_subset_Icc_self hx))
      (hω_nonneg x (Set.Ioc_subset_Icc_self hx)))
    ⟨y, Set.Ioo_subset_Icc_self hy_oo, mul_pos hfy (hω_pos y hy_oo)⟩

/-- Strict positivity of `continuationFunctional` on nonnegative nonzero continuous functions on
`[a, b]` for all `t ∈ Set.Ioc 0 1`. -/
theorem continuationFunctional_pos {a b t : ℝ} (hab : a < b) (ht : t ∈ Set.Ioc 0 1)
    {ω : ℝ → ℝ} (hω_cont : ContinuousOn ω (Set.Icc a b))
    (hω_nonneg : ∀ x ∈ Set.Icc a b, 0 ≤ ω x) (hω_pos : ∀ x ∈ Set.Ioo a b, 0 < ω x)
    {n : ℕ} {c : Fin n → ℝ} (hc : ∀ k, c k ∈ Set.Icc a b)
    {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Set.Icc a b))
    (hf_nonneg : ∀ x ∈ Set.Icc a b, 0 ≤ f x) (hf_pos : ∃ x₀ ∈ Set.Icc a b, 0 < f x₀) :
    0 < continuationFunctional a b t ω c f := by
  have hint_pos := integral_mul_pos_of_nonneg_nonzero hab hω_cont hω_nonneg hω_pos
    hf_cont hf_nonneg hf_pos
  have h1 : 0 < t * ∫ x in a..b, f x * ω x := mul_pos ht.1 hint_pos
  have h2 : 0 ≤ (1 - t) * ∑ k : Fin n, f (c k) :=
    mul_nonneg (sub_nonneg.mpr ht.2) (Finset.sum_nonneg fun k _ ↦ hf_nonneg (c k) (hc k))
  rw [continuationFunctional_def]; linarith

/-- Strict positivity of `continuationFunctional` across `[0, 1]` when `1 ≤ n` and `f` is positive
at least at one node `c k₀`. -/
theorem continuationFunctional_pos_of_Icc {a b t : ℝ} (hab : a < b) (ht : t ∈ Set.Icc 0 1)
    {ω : ℝ → ℝ} (hω_cont : ContinuousOn ω (Set.Icc a b))
    (hω_nonneg : ∀ x ∈ Set.Icc a b, 0 ≤ ω x) (hω_pos : ∀ x ∈ Set.Ioo a b, 0 < ω x)
    {n : ℕ} (_hn : 1 ≤ n) {c : Fin n → ℝ} (hc : ∀ k, c k ∈ Set.Icc a b)
    {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Set.Icc a b))
    (hf_nonneg : ∀ x ∈ Set.Icc a b, 0 ≤ f x) (hf_node : ∃ k₀ : Fin n, 0 < f (c k₀)) :
    0 < continuationFunctional a b t ω c f := by
  obtain ⟨k₀, hfk₀⟩ := hf_node
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · rw [continuationFunctional_zero]
    exact lt_of_lt_of_le hfk₀
      (Finset.single_le_sum (fun k _ ↦ hf_nonneg (c k) (hc k)) (Finset.mem_univ k₀))
  · exact continuationFunctional_pos hab ⟨ht_pos, ht.2⟩ hω_cont hω_nonneg hω_pos hc
      hf_cont hf_nonneg ⟨c k₀, hc k₀, hfk₀⟩

end ContinuationFunctional

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private def affineBasis : Fin 2 → ℝ → ℝ := ![fun _ ↦ 1, fun x ↦ x]

private lemma affineBasis_diff (j : Fin 2) (t : ℝ) : DifferentiableAt ℝ (affineBasis j) t := by
  fin_cases j
  · exact differentiableAt_const 1
  · exact differentiableAt_id

private lemma deriv_affineBasis_zero : deriv (affineBasis 0) = 0 := by
  ext t; change deriv (fun _ : ℝ ↦ (1 : ℝ)) t = 0; exact deriv_const t 1

private lemma deriv_affineBasis_one : deriv (affineBasis 1) = 1 := by
  ext t; change deriv (fun y : ℝ ↦ y) t = 1; simp

private lemma affineBasis_integrable :
    ∀ j : Fin 2, IntervalIntegrable (fun t ↦ affineBasis j t * 1) MeasureTheory.volume 0 1 := by
  intro j; fin_cases j
  · simp [affineBasis]
  · simp only [affineBasis, mul_one]; exact continuous_id'.intervalIntegrable 0 1

private lemma integral_id_zero_one : ∫ t in (0 : ℝ)..1, t = (2 : ℝ)⁻¹ := by
  have h : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) t t := fun t _ ↦ by
    simpa using (hasDerivAt_pow 2 t).div_const 2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h (continuous_id'.intervalIntegrable 0 1)]
  norm_num

/-- Non-vacuity witness: the affine pair `![fun _ ↦ 1, fun x ↦ x]` (`n = 1`) is an extended
Hermite system on `[0, 1]`. -/
theorem isExtendedHermiteSystemOn_affine :
    IsExtendedHermiteSystemOn 0 1 (n := 1) ![fun _ : ℝ ↦ (1 : ℝ), fun x : ℝ ↦ x] := by
  change IsExtendedHermiteSystemOn 0 1 (n := 1) affineBasis
  refine ⟨⟨fun j ↦ ?_, fun x hx _ ↦ ?_⟩,
      ⟨fun j t _ ↦ affineBasis_diff j t, fun j ↦ ?_, fun x _ _ ↦ ?_⟩⟩
  · fin_cases j
    · exact continuousOn_const
    · exact continuousOn_id
  · rw [Matrix.det_fin_two]
    simp only [collocationMatrix_apply, affineBasis, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    linarith [hx (by simp : (0 : Fin 2) < 1)]
  · fin_cases j
    · dsimp; rw [deriv_affineBasis_zero]; exact continuousOn_const
    · dsimp; rw [deriv_affineBasis_one]; exact continuousOn_const
  · rw [Matrix.det_fin_two]
    have h00 : hermiteVandermonde affineBasis x 0 0 = 1 := by
      simpa [affineBasis] using hermiteVandermonde_top affineBasis x 0 0
    have h01 : hermiteVandermonde affineBasis x 0 1 = x 0 := by
      simpa [affineBasis] using hermiteVandermonde_top affineBasis x 0 1
    have h10 : hermiteVandermonde affineBasis x 1 0 = 0 := by
      simpa [deriv_affineBasis_zero] using hermiteVandermonde_bot affineBasis x 0 0
    have h11 : hermiteVandermonde affineBasis x 1 1 = 1 := by
      simpa [deriv_affineBasis_one] using hermiteVandermonde_bot affineBasis x 0 1
    rw [h00, h01, h10, h11]; norm_num

/-- Non-vacuity witness: the 1-point Gauss–Legendre rule `(![1/2], ![1])` on `[0, 1]` with unit
weight `ω = 1` is recovered via `ma_ggq_iff` and `weights_eq_integral_hermiteEta`. -/
theorem gaussLegendre1_of_ma_ggq :
    IsWeightedExactOn 0 1 (fun _ ↦ 1)
      (Submodule.span ℝ (Set.range ![fun _ : ℝ ↦ (1 : ℝ), fun x : ℝ ↦ x]))
      ![(2 : ℝ)⁻¹] ![1] := by
  change IsWeightedExactOn 0 1 (fun _ ↦ 1) (Submodule.span ℝ (Set.range affineBasis)) _ _
  let x : Fin 1 → ℝ := ![(2 : ℝ)⁻¹]
  have hdet : (hermiteVandermonde affineBasis x).det ≠ 0 :=
    isExtendedHermiteSystemOn_affine.2.det_ne_zero (fun i j hij ↦ by omega)
      fun i ↦ by fin_cases i; norm_num [x]
  let M2 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, (2 : ℝ)⁻¹], ![0, 1]]
  let M2inv : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, -(2 : ℝ)⁻¹], ![0, 1]]
  have hM : hermiteVandermonde affineBasis x = M2 := by
    ext i j; fin_cases i <;> fin_cases j
    · simpa [affineBasis, M2] using hermiteVandermonde_top affineBasis x 0 0
    · simpa [affineBasis, x, M2] using hermiteVandermonde_top affineBasis x 0 1
    · simpa [deriv_affineBasis_zero, M2] using hermiteVandermonde_bot affineBasis x 0 0
    · simpa [deriv_affineBasis_one, M2] using hermiteVandermonde_bot affineBasis x 0 1
  have hmul2 : M2 * M2inv = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      · rw [Matrix.mul_apply, Fin.sum_univ_two]
        dsimp [M2, M2inv]; simp
  have hMinv : (hermiteVandermonde affineBasis x)⁻¹ = M2inv :=
    Matrix.inv_eq_right_inv (hM ▸ hmul2)
  have hσ_eq : ∀ t, hermiteSigma affineBasis x 0 t = t - (2 : ℝ)⁻¹ := fun t ↦ by
    change ∑ j : Fin 2, (hermiteVandermonde affineBasis x)⁻¹ j 1 * affineBasis j t = _
    rw [hMinv, Fin.sum_univ_two]; dsimp [M2inv, affineBasis]; ring
  have hη_eq : ∀ t, hermiteEta affineBasis x 0 t = 1 := fun t ↦ by
    change ∑ j : Fin 2, (hermiteVandermonde affineBasis x)⁻¹ j 0 * affineBasis j t = _
    rw [hMinv, Fin.sum_univ_two]; dsimp [M2inv, affineBasis]; ring
  have hσ0' : ∫ t in (0 : ℝ)..1, hermiteSigma affineBasis x 0 t * 1 = 0 := by
    simp_rw [hσ_eq, mul_one]
    rw [intervalIntegral.integral_sub (continuous_id'.intervalIntegrable 0 1)
      intervalIntegrable_const, integral_id_zero_one, intervalIntegral.integral_const]
    norm_num
  have hσ0 : ∀ k : Fin 1, ∫ t in (0 : ℝ)..1, hermiteSigma affineBasis x k t * 1 = 0 := fun k ↦ by
    fin_cases k; exact hσ0'
  obtain ⟨w, hw⟩ := (ma_ggq_iff hdet (fun j _ ↦ affineBasis_diff j _)
    affineBasis_integrable).mpr hσ0
  have hw0 : w = ![1] := by
    ext k; fin_cases k
    have h0 := weights_eq_integral_hermiteEta hdet hw (0 : Fin 1)
    simp_rw [hη_eq, mul_one, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] at h0
    exact h0
  simpa [hw0, x] using hw

/-- Sharpness counterexample: `![fun _ ↦ 1, fun x ↦ x ^ 2]` fails `IsHermiteSystemOn (-1) 1` at
`x = ![0]` because `(x^2)'(0) = 0`. -/
theorem not_isHermiteSystemOn_one_sq :
    ¬ IsHermiteSystemOn (-1) 1 (n := 1) ![fun _ : ℝ ↦ (1 : ℝ), fun x : ℝ ↦ x ^ 2] := by
  intro h
  let g : Fin (2 * 1) → ℝ → ℝ := ![fun _ ↦ 1, fun x ↦ x ^ 2]
  let x : Fin 1 → ℝ := ![0]
  have hx : StrictMono x := fun i j hij ↦ by omega
  have hxIcc : ∀ i, x i ∈ Set.Icc (-1 : ℝ) 1 := fun i ↦ by fin_cases i; norm_num [x]
  apply h.det_ne_zero hx hxIcc
  rw [Matrix.det_fin_two]
  have h10 : hermiteVandermonde g x 1 0 = 0 := by
    have hd : deriv (g 0) 0 = 0 := by
      change deriv (fun _ : ℝ ↦ (1 : ℝ)) 0 = 0; exact deriv_const 0 1
    simpa [x, hd] using hermiteVandermonde_bot g x 0 0
  have h11 : hermiteVandermonde g x 1 1 = 0 := by
    have hd : deriv (g 1) 0 = 0 := by
      change deriv (fun y : ℝ ↦ y ^ 2) 0 = 0; simp
    simpa [x, hd] using hermiteVandermonde_bot g x 0 1
  rw [h10, h11]; ring

end Witnesses

end Quadrature
