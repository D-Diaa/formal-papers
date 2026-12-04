module

public import PaperLib.Analysis.OrthogonalPolynomials.MultipleOrthogonal.ChristoffelDarboux
public import PaperLib.Analysis.OrthogonalPolynomials.MultipleOrthogonal.HermitePade
public import PaperLib.Analysis.OrthogonalPolynomials.MultipleOrthogonal.LeftEigenvector
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.LinearAlgebra.Lagrange

import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FinCases
import TauCeti.Probability.Distributions.Gamma.Basic

/-!
# Simultaneous Gaussian Quadrature and Non-Symmetric Golub–Welsch Theory

General real and complex theory of simultaneous Gaussian quadrature for an `r`-tuple of Borel
measures `μ : Fin r → Measure ℝ`, connecting Type II/I multiple orthogonal polynomials, Hermite–Padé
rational approximation, Cauchy contour remainder integrals, and non-symmetric banded Hessenberg
eigenvectors:

1. **Quadrature weights & nodal representation (`Polynomial.simultaneousQuadWeight`,
   `Polynomial.simultaneousQuadWeight_eq_integral_basis`)**: interpolatory quadrature weights
   `λ_k^{(j)} = (P'(x_k))⁻¹ ∫ P(t) / (t - x_k) dμ_j(t)` coinciding with integrals of the Lagrange
   basis polynomials when `P` splits into distinct real zeros.
2. **Borges simultaneous exactness (`Polynomial.simultaneousQuad_exact_of_degree_lt`,
   `Polynomial.simultaneousQuad_exact_borges_even`,
   `Polynomial.simultaneousQuad_exact_borges_odd_fst`,
   `Polynomial.simultaneousQuad_exact_borges_odd_snd`,
   `Polynomial.simultaneousQuad_exact_two`)**: exactness of interpolatory quadrature at the `|n|`
   simple real zeros of a Type II multiple orthogonal polynomial `P_n` up to degree `< |n| + n_j`,
   specializing to `3n`, `3n + 2`, `3n + 1`, `2n + m`, and `n + 2m` for `r = 2`.
3. **Hermite–Padé partial fractions & contour error
   (`Polynomial.typeIINumeratorPoly_aeval_div_eq_sum`,
   `Polynomial.simultaneousQuad_error_eq_circleIntegral`)**: identification of the quadrature nodes
   and weights as the poles and residues of `Q_{n,j} / P_n`, and representation of the quadrature
   error on compactly supported measures via `(2πi)⁻¹ ∮ g(z) (f_j(z) - Q_{n,j}(z)/P_n(z)) dz`.
4. **Non-symmetric Golub–Welsch theorem (`Polynomial.steplineTypeIMatrix`,
   `Polynomial.steplineTypeIIMomentMatrix`, `Polynomial.inv_steplineTypeIMatrix`,
   `Polynomial.simultaneousQuadWeight_eq_golubWelsch_fst`,
   `Polynomial.simultaneousQuadWeight_eq_golubWelsch_snd`,
   `Polynomial.simultaneousQuadWeight_eq_golubWelsch_snd_one`)**: exact characterization of
   simultaneous Gaussian quadrature weights for `r = 2` via right and left eigenvectors of the
   banded Hessenberg matrix `H_N` and the inverse of the base Type I coefficient matrix `A⁻¹ = D`.
5. **Non-vacuity witness**: complete verification of Borges exactness (`deg < 3`) and the
   Golub–Welsch weight formula (`H_2 = [[1, 1], [1, 2]]`) for `(gammaMeasure 1 1, gammaMeasure 1 2)`
   at `N = 2`.

## Main declarations

* `Polynomial.simultaneousQuadWeight`, `Polynomial.simultaneousQuadWeight_def`,
  `Polynomial.simultaneousQuadWeight_C_mul`,
  `Polynomial.simultaneousQuadWeight_eq_integral_basis`,
  `Polynomial.eq_nodal_of_monic_injective_roots`.
* `Polynomial.simultaneousQuad_exact_of_degree_lt`,
  `Polynomial.simultaneousQuad_exact_of_monic_roots`,
  `Polynomial.simultaneousQuad_exact_borges_even`,
  `Polynomial.simultaneousQuad_exact_borges_odd_fst`,
  `Polynomial.simultaneousQuad_exact_borges_odd_snd`,
  `Polynomial.simultaneousQuad_exact_two`.
* `Polynomial.typeIINumeratorPoly_aeval_div_eq_sum`,
  `Polynomial.simultaneousQuad_error_eq_circleIntegral`.
* `Polynomial.steplineTypeIMatrix`, `Polynomial.steplineTypeIMatrix_apply`,
  `Polynomial.steplineTypeIMatrix_zero_one`, `Polynomial.steplineTypeIIMomentMatrix`,
  `Polynomial.steplineTypeIIMomentMatrix_apply`, `Polynomial.steplineTypeIIMomentMatrix_zero_one`,
  `Polynomial.steplineTypeIMatrix_mul_steplineTypeIIMomentMatrix`,
  `Polynomial.inv_steplineTypeIMatrix`,
  `Polynomial.simultaneousQuadWeight_eq_golubWelsch_fst`,
  `Polynomial.simultaneousQuadWeight_eq_golubWelsch_snd`,
  `Polynomial.simultaneousQuadWeight_eq_golubWelsch_snd_one`.
* `Polynomial.isNormalMultiIndex_gamma_one_two_stepline`,
  `Polynomial.steplineTypeIMatrix_gamma_one_two`,
  `Polynomial.steplineTypeIIMomentMatrix_gamma_one_two`,
  `Polynomial.simultaneousQuad_gamma_one_two_exact`,
  `Polynomial.golubWelsch_gamma_one_two_witness`.
-/

public section
noncomputable section

open Complex Finset MeasureTheory PaperLib.ProbabilityTheory ProbabilityTheory
open scoped Matrix Topology

namespace Polynomial

/-! ### Section 1: Simultaneous quadrature weights and Lagrange nodal structure -/

/-- The interpolatory simultaneous Gaussian quadrature weight attached to measure `μ`,
polynomial `P`, and node `x`:
`λ(μ, P, x) = (P'(x))⁻¹ ∫ (P(t) /ₘ (t - x)) dμ(t)`. -/
def simultaneousQuadWeight (μ : Measure ℝ) (P : ℝ[X]) (x : ℝ) : ℝ :=
  (P.derivative.eval x)⁻¹ * ∫ t : ℝ, (P /ₘ (X - C x)).eval t ∂μ

/-- Definitional unfolding of `Polynomial.simultaneousQuadWeight`. -/
lemma simultaneousQuadWeight_def (μ : Measure ℝ) (P : ℝ[X]) (x : ℝ) :
    simultaneousQuadWeight μ P x =
      (P.derivative.eval x)⁻¹ * ∫ t : ℝ, (P /ₘ (X - C x)).eval t ∂μ := by
  rfl

/-- Scaling invariance of `Polynomial.simultaneousQuadWeight` under nonzero constant multiples of
`P`. -/
lemma simultaneousQuadWeight_C_mul {μ : Measure ℝ} {c : ℝ} (hc : c ≠ 0) (P : ℝ[X]) (x : ℝ) :
    simultaneousQuadWeight μ (C c * P) x = simultaneousQuadWeight μ P x := by
  have hdiv : (C c * P) /ₘ (X - C x) = C c * (P /ₘ (X - C x)) := by
    refine (div_modByMonic_unique (C c * (P /ₘ (X - C x))) (C c * (P %ₘ (X - C x)))
      (monic_X_sub_C x) ⟨?_, ?_⟩).1
    · have hpm := modByMonic_add_div P (X - C x)
      linear_combination C c * hpm
    · rw [degree_C_mul hc]
      exact degree_modByMonic_lt P (monic_X_sub_C x)
  have hint :
      (∫ t : ℝ, ((C c * P) /ₘ (X - C x)).eval t ∂μ) =
        c * ∫ t : ℝ, (P /ₘ (X - C x)).eval t ∂μ := by
    simp_rw [hdiv, eval_mul, eval_C]
    exact integral_const_mul c _
  rw [simultaneousQuadWeight_def, simultaneousQuadWeight_def, derivative_C_mul, eval_mul, eval_C,
    mul_inv, hint]
  by_cases hder : P.derivative.eval x = 0
  · simp [hder]
  · calc
      c⁻¹ * (P.derivative.eval x)⁻¹ * (c * ∫ t : ℝ, (P /ₘ (X - C x)).eval t ∂μ) =
          (P.derivative.eval x)⁻¹ * ((c⁻¹ * c) * ∫ t : ℝ, (P /ₘ (X - C x)).eval t ∂μ) := by
        ring
      _ = (P.derivative.eval x)⁻¹ * ∫ t : ℝ, (P /ₘ (X - C x)).eval t ∂μ := by
        rw [inv_mul_cancel₀ hc, one_mul]

/-- If `P` is monic of degree `N` with `N` distinct real roots `x : Fin N → ℝ`, then
`P = Lagrange.nodal Finset.univ x` and `P.derivative.eval (x k) ≠ 0` for all `k`. -/
theorem eq_nodal_of_monic_injective_roots {N : ℕ} {P : ℝ[X]} {x : Fin N → ℝ}
    (hPm : P.Monic) (hPd : P.natDegree = N) (hx : Function.Injective x)
    (hroot : ∀ k : Fin N, P.eval (x k) = 0) :
    P = Lagrange.nodal Finset.univ x ∧ ∀ k : Fin N, P.derivative.eval (x k) ≠ 0 := by
  have hPne : P ≠ 0 := hPm.ne_zero
  have hsub : Finset.univ.image x ⊆ P.roots.toFinset := fun y hy ↦ by
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hy
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hPne, Polynomial.IsRoot.def]
    exact hroot k
  have hcard_img : (Finset.univ.image x).card = N := by
    rw [Finset.card_image_of_injective _ hx, Finset.card_fin]
  have hle1 : N ≤ P.roots.toFinset.card := hcard_img.symm.trans_le (Finset.card_le_card hsub)
  have hle3 : P.roots.card ≤ N := by simpa [hPd] using Polynomial.card_roots' P
  have hcard_fin : P.roots.toFinset.card = N :=
    le_antisymm ((Multiset.toFinset_card_le _).trans hle3) hle1
  have hcard_roots : P.roots.card = N :=
    le_antisymm hle3 (hle1.trans (Multiset.toFinset_card_le _))
  have hsplits : P.Splits := Polynomial.splits_iff_card_roots.mpr (by rw [hcard_roots, hPd])
  have hnodup : P.roots.Nodup :=
    Multiset.toFinset_card_eq_card_iff_nodup.mp (hcard_fin.trans hcard_roots.symm)
  have hnodal : P = Lagrange.nodal Finset.univ x := by
    have hval : P.roots.toFinset.val = P.roots := Multiset.dedup_eq_self.mpr hnodup
    conv_lhs => rw [hsplits.eq_prod_roots_of_monic hPm, ← hval]
    rw [(Finset.eq_of_subset_of_card_le hsub (by rw [hcard_fin, hcard_img])).symm, Lagrange.nodal]
    exact Finset.prod_image fun i _ j _ hij ↦ hx hij
  refine ⟨hnodal, fun k ↦ ?_⟩
  rw [hnodal, Lagrange.eval_nodal_derivative_eval_node_eq (Finset.mem_univ k), Lagrange.eval_nodal]
  refine Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_
  have hjk : k ≠ j := (Finset.mem_erase.mp hj).1.symm
  exact sub_ne_zero.mpr fun heq ↦ hjk (hx heq)

private lemma Lagrange_basis_eq_C_inv_mul_divByMonic {N : ℕ} {x : Fin N → ℝ}
    {P : ℝ[X]} {c : ℝ} (hc : c ≠ 0) (hP : P = C c * Lagrange.nodal Finset.univ x) (k : Fin N) :
    Lagrange.basis Finset.univ x k =
      C ((P.derivative.eval (x k))⁻¹) * (P /ₘ (X - C (x k))) := by
  have hdiv : P /ₘ (X - C (x k)) = C c * (Lagrange.nodal Finset.univ x / (X - C (x k))) := by
    rw [divByMonic_eq_div _ (monic_X_sub_C _), hP,
      ← Lagrange.nodal_erase_eq_nodal_div (Finset.mem_univ k),
      Lagrange.nodal_eq_mul_nodal_erase (Finset.mem_univ k), mul_left_comm (C c),
      mul_div_cancel_left₀ _ (X_sub_C_ne_zero _)]
  rw [Lagrange.basis_eq_prod_sub_inv_mul_nodal_div (Finset.mem_univ k),
    Lagrange.nodalWeight_eq_eval_derivative_nodal (Finset.mem_univ k), hdiv, hP, derivative_C_mul,
    eval_mul, eval_C, mul_inv, ← mul_assoc, ← C_mul, mul_comm c⁻¹, mul_assoc,
    inv_mul_cancel₀ hc, mul_one]

/-- When `P = C c * Lagrange.nodal univ x` with `c ≠ 0` and `x` injective, the simultaneous
quadrature weight equals the integral of the `k`-th Lagrange fundamental polynomial. -/
theorem simultaneousQuadWeight_eq_integral_basis {μ : Measure ℝ} {N : ℕ} {P : ℝ[X]} {c : ℝ}
    {x : Fin N → ℝ} (hc : c ≠ 0) (hP : P = C c * Lagrange.nodal Finset.univ x) (k : Fin N) :
    simultaneousQuadWeight μ P (x k) = ∫ t : ℝ, (Lagrange.basis Finset.univ x k).eval t ∂μ := by
  rw [Lagrange_basis_eq_C_inv_mul_divByMonic hc hP k]
  simp_rw [eval_mul, eval_C]
  rw [integral_const_mul, simultaneousQuadWeight_def]

/-! ### Section 2: Borges simultaneous Gaussian quadrature exactness -/

/-- **General Borges simultaneous Gaussian quadrature exactness**: if `μ : Fin r → Measure ℝ`
have finite moments and `P` is a Type II multiple orthogonal polynomial for `(μ, n)` splitting into
`|n|` distinct real roots `x : Fin |n| → ℝ`, then interpolatory quadrature with nodes `x` and
weights `simultaneousQuadWeight (μ j) P (x k)` is exact for every `f : ℝ[X]` of degree strictly
less than `|n| + n j`. -/
theorem simultaneousQuad_exact_of_degree_lt {r : ℕ} {μ : Fin r → Measure ℝ}
    (hμ : ∀ j, HasFiniteMoments (μ j)) {n : Fin r → ℕ} {P : ℝ[X]} {c : ℝ}
    {x : Fin (multiIndexNorm n) → ℝ} (hc : c ≠ 0) (hx : Function.Injective x)
    (hP_nodal : P = C c * Lagrange.nodal Finset.univ x) (hP : IsTypeIIMOP μ n P)
    (j : Fin r) {f : ℝ[X]} (hf : f.degree < (multiIndexNorm n + n j : ℕ)) :
    ∫ t : ℝ, f.eval t ∂(μ j) =
      ∑ k : Fin (multiIndexNorm n), simultaneousQuadWeight (μ j) P (x k) * f.eval (x k) := by
  let N := multiIndexNorm n
  have hP_deg : P.degree = N := by
    rw [hP_nodal, degree_C_mul hc, Lagrange.degree_nodal, Finset.card_fin]
  have hP_ne : P ≠ 0 := degree_ne_bot.mp (by rw [hP_deg]; exact WithBot.coe_ne_bot)
  let q := f / P
  let rem := f % P
  have hdiv : f = P * q + rem := (EuclideanDomain.div_add_mod f P).symm
  have hrem_deg : rem.degree < N := hP_deg ▸ degree_mod_lt f hP_ne
  have hq_mem : q ∈ Polynomial.degreeLT ℝ (n j) := by
    rw [Polynomial.mem_degreeLT]
    by_cases hq0 : q = 0
    · rw [hq0, degree_zero]; exact WithBot.bot_lt_coe (n j)
    · have hle_N : (N : WithBot ℕ) ≤ (N + n j : ℕ) := by exact_mod_cast Nat.le_add_right N (n j)
      have hPq : (P * q).degree < (N + n j : ℕ) := by
        rw [show P * q = f - rem by linear_combination -hdiv]
        exact (degree_sub_le f rem).trans_lt (max_lt hf (hrem_deg.trans_le hle_N))
      rw [degree_mul, hP_deg, degree_eq_natDegree hq0, ← Nat.cast_add, Nat.cast_lt] at hPq
      rw [degree_eq_natDegree hq0, Nat.cast_lt]
      omega
  have hrem_interp :
      rem = ∑ k : Fin N, C (rem.eval (x k)) * Lagrange.basis Finset.univ x k := by
    have hrem_card : rem.degree < (Finset.univ : Finset (Fin N)).card := by simpa using hrem_deg
    conv_lhs => rw [Lagrange.eq_interpolate hx.injOn hrem_card]
    rw [Lagrange.interpolate_apply]
  have hint_Pq : Integrable (fun t : ℝ ↦ (P * q).eval t) (μ j) :=
    integrable_eval_of_hasFiniteMoments (hμ j) (P * q)
  have hint_rem : Integrable (fun t : ℝ ↦ rem.eval t) (μ j) :=
    integrable_eval_of_hasFiniteMoments (hμ j) rem
  have horth_Pq : ∫ t : ℝ, (P * q).eval t ∂(μ j) = 0 := by
    simpa [eval_mul] using (hP.integral_eval_mul_eq_zero_of_mem_degreeLT hq_mem).2
  have hrem_int :
      ∫ t : ℝ, rem.eval t ∂(μ j) =
        ∑ k : Fin N, rem.eval (x k) * simultaneousQuadWeight (μ j) P (x k) := by
    have hint_k (k : Fin N) :
        Integrable (fun t : ℝ ↦ rem.eval (x k) * (Lagrange.basis Finset.univ x k).eval t)
          (μ j) :=
      (integrable_eval_of_hasFiniteMoments (hμ j) _).const_mul _
    conv_lhs => rw [hrem_interp]
    simp_rw [eval_finsetSum, eval_mul, eval_C]
    rw [integral_finsetSum _ fun k _ ↦ hint_k k]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_const_mul, simultaneousQuadWeight_eq_integral_basis hc hP_nodal k]
  have hfx (k : Fin N) : rem.eval (x k) = f.eval (x k) := by
    rw [hdiv, eval_add, eval_mul, hP_nodal, eval_mul, eval_C,
      Lagrange.eval_nodal_at_node (Finset.mem_univ k), mul_zero, zero_mul, zero_add]
  calc
    ∫ t : ℝ, f.eval t ∂(μ j)
        = ∫ t : ℝ, (P * q).eval t + rem.eval t ∂(μ j) := by
          simp_rw [hdiv, eval_add]
    _ = ∫ t : ℝ, (P * q).eval t ∂(μ j) + ∫ t : ℝ, rem.eval t ∂(μ j) :=
          integral_add hint_Pq hint_rem
    _ = ∑ k : Fin N, rem.eval (x k) * simultaneousQuadWeight (μ j) P (x k) := by
          rw [horth_Pq, zero_add, hrem_int]
    _ = ∑ k : Fin N, simultaneousQuadWeight (μ j) P (x k) * f.eval (x k) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [hfx k, mul_comm]

/-- Monic Type II formulation of `Polynomial.simultaneousQuad_exact_of_degree_lt`. -/
theorem simultaneousQuad_exact_of_monic_roots {r : ℕ} {μ : Fin r → Measure ℝ}
    (hμ : ∀ j, HasFiniteMoments (μ j)) {n : Fin r → ℕ} {P : ℝ[X]}
    {x : Fin (multiIndexNorm n) → ℝ} (hPm : P.Monic) (hPd : P.natDegree = multiIndexNorm n)
    (hx : Function.Injective x) (hroot : ∀ k : Fin (multiIndexNorm n), P.eval (x k) = 0)
    (hP : IsTypeIIMOP μ n P) (j : Fin r) {f : ℝ[X]}
    (hf : f.degree < (multiIndexNorm n + n j : ℕ)) :
    ∫ t : ℝ, f.eval t ∂(μ j) =
      ∑ k : Fin (multiIndexNorm n), simultaneousQuadWeight (μ j) P (x k) * f.eval (x k) := by
  have hnodal : P = C (1 : ℝ) * Lagrange.nodal Finset.univ x := by
    rw [map_one, one_mul]
    exact (eq_nodal_of_monic_injective_roots hPm hPd hx hroot).1
  exact simultaneousQuad_exact_of_degree_lt hμ one_ne_zero hx hnodal hP j hf

/-- **Borges' theorem (`2m` nodes, multi-index `(m, m)`)**: simultaneous Gaussian quadrature at
the `2m` distinct real zeros of `P_{m,m}` is exact for all polynomials of degree `≤ 3m - 1`
(`deg f < 3m`) with respect to both `μ 0` and `μ 1`. -/
theorem simultaneousQuad_exact_borges_even {μ : Fin 2 → Measure ℝ}
    (hμ : ∀ j, HasFiniteMoments (μ j)) {m : ℕ} {P : ℝ[X]}
    {x : Fin (multiIndexNorm ![m, m]) → ℝ} (hPm : P.Monic)
    (hPd : P.natDegree = multiIndexNorm ![m, m]) (hx : Function.Injective x)
    (hroot : ∀ k, P.eval (x k) = 0) (hP : IsTypeIIMOP μ ![m, m] P) (j : Fin 2)
    {f : ℝ[X]} (hf : f.degree < (3 * m : ℕ)) :
    ∫ t : ℝ, f.eval t ∂(μ j) =
      ∑ k : Fin (multiIndexNorm ![m, m]), simultaneousQuadWeight (μ j) P (x k) * f.eval (x k) := by
  have hdeg_eq : multiIndexNorm ![m, m] + (![m, m] : Fin 2 → ℕ) j = 3 * m := by
    fin_cases j <;> simp <;> omega
  exact simultaneousQuad_exact_of_monic_roots hμ hPm hPd hx hroot hP j (hdeg_eq ▸ hf)

/-- **Odd-node Borges theorem for `μ 0` (`2m + 1` nodes, multi-index `(m + 1, m)`)**:
simultaneous Gaussian quadrature at the zeros of `P_{m+1,m}` is exact for `deg f ≤ 3m + 1`
(`deg f < 3m + 2`). -/
theorem simultaneousQuad_exact_borges_odd_fst {μ : Fin 2 → Measure ℝ}
    (hμ : ∀ j, HasFiniteMoments (μ j)) {m : ℕ} {P : ℝ[X]}
    {x : Fin (multiIndexNorm ![m + 1, m]) → ℝ} (hPm : P.Monic)
    (hPd : P.natDegree = multiIndexNorm ![m + 1, m]) (hx : Function.Injective x)
    (hroot : ∀ k, P.eval (x k) = 0) (hP : IsTypeIIMOP μ ![m + 1, m] P) {f : ℝ[X]}
    (hf : f.degree < (3 * m + 2 : ℕ)) :
    ∫ t : ℝ, f.eval t ∂(μ 0) =
      ∑ k : Fin (multiIndexNorm ![m + 1, m]),
        simultaneousQuadWeight (μ 0) P (x k) * f.eval (x k) :=
  simultaneousQuad_exact_of_monic_roots hμ hPm hPd hx hroot hP 0 (by
    rwa [show multiIndexNorm ![m + 1, m] + (![m + 1, m] : Fin 2 → ℕ) 0 = 3 * m + 2 by
      simp
      omega])

/-- **Odd-node Borges theorem for `μ 1` (`2m + 1` nodes, multi-index `(m + 1, m)`)**:
simultaneous Gaussian quadrature at the zeros of `P_{m+1,m}` is exact for `deg f ≤ 3m`
(`deg f < 3m + 1`). -/
theorem simultaneousQuad_exact_borges_odd_snd {μ : Fin 2 → Measure ℝ}
    (hμ : ∀ j, HasFiniteMoments (μ j)) {m : ℕ} {P : ℝ[X]}
    {x : Fin (multiIndexNorm ![m + 1, m]) → ℝ} (hPm : P.Monic)
    (hPd : P.natDegree = multiIndexNorm ![m + 1, m]) (hx : Function.Injective x)
    (hroot : ∀ k, P.eval (x k) = 0) (hP : IsTypeIIMOP μ ![m + 1, m] P) {f : ℝ[X]}
    (hf : f.degree < (3 * m + 1 : ℕ)) :
    ∫ t : ℝ, f.eval t ∂(μ 1) =
      ∑ k : Fin (multiIndexNorm ![m + 1, m]),
        simultaneousQuadWeight (μ 1) P (x k) * f.eval (x k) :=
  simultaneousQuad_exact_of_monic_roots hμ hPm hPd hx hroot hP 1 (by
    rwa [show multiIndexNorm ![m + 1, m] + (![m + 1, m] : Fin 2 → ℕ) 1 = 3 * m + 1 by
      simp
      omega])

/-- **General two-measure multi-index `(n, m)` exactness**: simultaneous quadrature at the `n + m`
distinct real zeros of `P_{n,m}` is exact up to `deg f ≤ 2n + m - 1` for `μ 0` and
`deg f ≤ n + 2m - 1` for `μ 1`. -/
theorem simultaneousQuad_exact_two {μ : Fin 2 → Measure ℝ} (hμ : ∀ j, HasFiniteMoments (μ j))
    {n m : ℕ} {P : ℝ[X]} {x : Fin (multiIndexNorm ![n, m]) → ℝ} (hPm : P.Monic)
    (hPd : P.natDegree = multiIndexNorm ![n, m]) (hx : Function.Injective x)
    (hroot : ∀ k, P.eval (x k) = 0) (hP : IsTypeIIMOP μ ![n, m] P) :
    (∀ f : ℝ[X], f.degree < (2 * n + m : ℕ) →
        ∫ t : ℝ, f.eval t ∂(μ 0) =
          ∑ k : Fin (multiIndexNorm ![n, m]),
            simultaneousQuadWeight (μ 0) P (x k) * f.eval (x k)) ∧
      (∀ f : ℝ[X], f.degree < (n + 2 * m : ℕ) →
        ∫ t : ℝ, f.eval t ∂(μ 1) =
          ∑ k : Fin (multiIndexNorm ![n, m]),
            simultaneousQuadWeight (μ 1) P (x k) * f.eval (x k)) := by
  refine ⟨fun f hf ↦ simultaneousQuad_exact_of_monic_roots hμ hPm hPd hx hroot hP 0 ?_,
    fun f hf ↦ simultaneousQuad_exact_of_monic_roots hμ hPm hPd hx hroot hP 1 ?_⟩
  · rwa [show multiIndexNorm ![n, m] + (![n, m] : Fin 2 → ℕ) 0 = 2 * n + m by
      simp
      omega]
  · rwa [show multiIndexNorm ![n, m] + (![n, m] : Fin 2 → ℕ) 1 = n + 2 * m by
      simp
      omega]

/-! ### Section 3: Hermite–Padé partial-fraction decomposition and contour error formula -/

private lemma dividedDiffPoly_mul_X_sub_C (P : ℝ[X]) (y : ℝ) :
    (X - C y) * (∑ m ∈ Finset.range P.natDegree, ∑ k ∈ Finset.range (m + 1),
        C (P.coeff (m + 1) * y ^ k) * X ^ (m - k)) =
      P - C (P.eval y) := by
  rw [Finset.mul_sum]
  have hterm (m : ℕ) :
      (X - C y) * ∑ k ∈ Finset.range (m + 1), C (P.coeff (m + 1) * y ^ k) * X ^ (m - k) =
        C (P.coeff (m + 1)) * (X ^ (m + 1) - C (y ^ (m + 1))) := by
    have hgeom : (X - C y) * ∑ k ∈ Finset.range (m + 1), (C y) ^ k * X ^ (m - k) =
        X ^ (m + 1) - (C y) ^ (m + 1) := by
      have hg := (Commute.all (C y) (X : ℝ[X])).geom_sum₂_mul (m + 1)
      simp only [Nat.add_sub_cancel] at hg
      linear_combination -hg
    calc
      (X - C y) * ∑ k ∈ Finset.range (m + 1), C (P.coeff (m + 1) * y ^ k) * X ^ (m - k)
          = C (P.coeff (m + 1)) *
              ((X - C y) * ∑ k ∈ Finset.range (m + 1), (C y) ^ k * X ^ (m - k)) := by
            rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [map_mul, ← map_pow]
            ring
      _ = C (P.coeff (m + 1)) * (X ^ (m + 1) - C (y ^ (m + 1))) := by
            rw [hgeom, map_pow]
  rw [Finset.sum_congr rfl fun m _ ↦ hterm m]
  simp_rw [mul_sub, Finset.sum_sub_distrib, ← C_mul]
  have hP_sum : P = C (P.coeff 0) +
      ∑ m ∈ Finset.range P.natDegree, C (P.coeff (m + 1)) * X ^ (m + 1) := by
    conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow P, Finset.sum_range_succ']
    simp [add_comm]
  have hy_sum : C (P.eval y) = C (P.coeff 0) +
      ∑ m ∈ Finset.range P.natDegree, C (P.coeff (m + 1) * y ^ (m + 1)) := by
    rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ', map_add, map_sum, pow_zero, mul_one,
      add_comm]
  conv_rhs => lhs; rw [hP_sum]
  conv_rhs => rhs; rw [hy_sum]
  ring

private lemma eval_cauchyNumeratorPoly_at_root {μ : Measure ℝ} (hμ : HasFiniteMoments μ)
    {P : ℝ[X]} {y : ℝ} (hy : P.eval y = 0) :
    (cauchyNumeratorPoly μ P).eval y = ∫ t : ℝ, (P /ₘ (X - C y)).eval t ∂μ := by
  let S : ℝ[X] := ∑ m ∈ Finset.range P.natDegree, ∑ k ∈ Finset.range (m + 1),
    C (P.coeff (m + 1) * y ^ k) * X ^ (m - k)
  have hmul : (X - C y) * S = P := by
    rw [dividedDiffPoly_mul_X_sub_C P y, hy, map_zero, sub_zero]
  have hS : S = P /ₘ (X - C y) := by
    apply mul_left_cancel₀ (monic_X_sub_C y).ne_zero
    rw [hmul, mul_divByMonic_eq_iff_isRoot.mpr hy]
  have hint (m k : ℕ) :
      Integrable (fun t : ℝ ↦ P.coeff (m + 1) * y ^ k * t ^ (m - k)) μ :=
    ((hasFiniteMoments_iff.mp hμ) (m - k)).const_mul _
  rw [← hS, cauchyNumeratorPoly_def]
  simp_rw [S, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
  rw [integral_finsetSum _ fun m _ ↦ integrable_finsetSum _ fun k _ ↦ hint m k]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [integral_finsetSum _ fun k _ ↦ hint m k]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_const_mul]
  ring

/-- **Partial-fraction decomposition of Type II Hermite–Padé rational approximants**:
when `μ j` has finite moments and `P = C c * Lagrange.nodal univ x` with `c ≠ 0` and `x`
injective, at every `z : ℂ` distinct from all nodes `x k`,
`Q_{n,j}(z) / P(z) = ∑ k, λ_k^{(j)} / (z - x_k)`. -/
theorem typeIINumeratorPoly_aeval_div_eq_sum {r : ℕ} {μ : Fin r → Measure ℝ} (j : Fin r)
    (hμ : HasFiniteMoments (μ j)) {N : ℕ} {P : ℝ[X]} {c : ℝ} {x : Fin N → ℝ}
    (hc : c ≠ 0) (hx : Function.Injective x) (hP_nodal : P = C c * Lagrange.nodal Finset.univ x)
    {z : ℂ} (hz : ∀ k : Fin N, z ≠ (x k : ℂ)) :
    (typeIINumeratorPoly μ P j).aeval z / P.aeval z =
      ∑ k : Fin N, (simultaneousQuadWeight (μ j) P (x k) : ℂ) / (z - (x k : ℂ)) := by
  have hP_deg : P.degree = N := by
    rw [hP_nodal, degree_C_mul hc, Lagrange.degree_nodal, Finset.card_fin]
  have hP_mem : P ∈ Polynomial.degreeLE ℝ N := Polynomial.mem_degreeLE.mpr hP_deg.le
  have hQ_mem := cauchyNumeratorPoly_mem_degreeLT (μ j) hP_mem
  have hQ_card :
      (cauchyNumeratorPoly (μ j) P).degree < (Finset.univ : Finset (Fin N)).card := by
    simpa using Polynomial.mem_degreeLT.mp hQ_mem
  have hQ_interp : cauchyNumeratorPoly (μ j) P =
      ∑ k : Fin N,
        C ((cauchyNumeratorPoly (μ j) P).eval (x k)) * Lagrange.basis Finset.univ x k := by
    conv_lhs => rw [Lagrange.eq_interpolate hx.injOn hQ_card]
    rw [Lagrange.interpolate_apply]
  have hPz_ne : P.aeval z ≠ 0 := by
    rw [hP_nodal, map_mul, aeval_C, mul_ne_zero_iff]
    refine ⟨Complex.ofReal_ne_zero.mpr hc, ?_⟩
    rw [Lagrange.nodal, map_prod, Finset.prod_ne_zero_iff]
    intro k _
    rw [map_sub, aeval_X, aeval_C, Complex.coe_algebraMap]
    exact sub_ne_zero.mpr (hz k)
  have hroot (k : Fin N) : P.eval (x k) = 0 := by
    rw [hP_nodal, eval_mul, eval_C, Lagrange.eval_nodal_at_node (Finset.mem_univ k), mul_zero]
  have hder_ne (k : Fin N) : P.derivative.eval (x k) ≠ 0 := by
    rw [hP_nodal, derivative_C_mul, eval_mul, eval_C]
    refine mul_ne_zero hc ?_
    rw [show (Lagrange.nodal Finset.univ x).derivative.eval (x k) =
      (Lagrange.nodalWeight Finset.univ x k)⁻¹ by
        rw [Lagrange.nodalWeight_eq_eval_derivative_nodal (Finset.mem_univ k), inv_inv]]
    exact inv_ne_zero (Lagrange.nodalWeight_ne_zero hx.injOn (Finset.mem_univ k))
  rw [typeIINumeratorPoly_def, hQ_interp, map_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hbasis_eval : (Lagrange.basis Finset.univ x k).aeval z / P.aeval z =
      (((P.derivative.eval (x k) : ℝ) : ℂ) * (z - (x k : ℂ)))⁻¹ := by
    have h1 := Lagrange_basis_eq_C_inv_mul_divByMonic hc hP_nodal k
    have hmul : (X - C (x k)) * (P /ₘ (X - C (x k))) = P :=
      mul_divByMonic_eq_iff_isRoot.mpr (hroot k)
    have hmul_z : (z - (x k : ℂ)) * (P /ₘ (X - C (x k))).aeval z = P.aeval z := by
      have := congrArg (aeval z) hmul
      simpa only [map_mul, map_sub, aeval_X, aeval_C, Complex.coe_algebraMap] using this
    have hzx : z - (x k : ℂ) ≠ 0 := sub_ne_zero.mpr (hz k)
    have hder_c : ((P.derivative.eval (x k) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (hder_ne k)
    have hdiv_z : (P /ₘ (X - C (x k))).aeval z = P.aeval z / (z - (x k : ℂ)) :=
      eq_div_of_mul_eq hzx (by rw [mul_comm]; exact hmul_z)
    rw [h1, map_mul, aeval_C, Complex.coe_algebraMap, Complex.ofReal_inv, hdiv_z]
    field_simp [hzx, hder_c, hPz_ne]
  rw [map_mul, aeval_C, Complex.coe_algebraMap, mul_div_assoc, hbasis_eval,
    eval_cauchyNumeratorPoly_at_root hμ (hroot k), simultaneousQuadWeight_def,
    Complex.ofReal_mul, Complex.ofReal_inv, mul_inv, div_eq_mul_inv]
  ring

private lemma sphere_sub_ofReal_ge {r₀ R : ℝ} (_hr : R < r₀) {z : ℂ}
    (hz : z ∈ Metric.sphere (0 : ℂ) r₀) {t : ℝ} (ht : |t| ≤ R) :
    r₀ - R ≤ ‖z - (t : ℂ)‖ := by
  rw [mem_sphere_zero_iff_norm] at hz
  have htri : ‖z‖ - ‖(t : ℂ)‖ ≤ ‖z - (t : ℂ)‖ := norm_sub_norm_le z (t : ℂ)
  rw [hz, Complex.norm_real, Real.norm_eq_abs] at htri
  linarith

private lemma two_pi_i_inv_circleIntegral_mul_cauchyTransform {μ : Measure ℝ} [IsFiniteMeasure μ]
    {R r₀ : ℝ} (_hR : 0 ≤ R) (hsupp : ∀ᵐ t : ℝ ∂μ, |t| ≤ R) (hr : R < r₀)
    {g : ℂ → ℂ} (hg : DiffContOnCl ℂ g (Metric.ball (0 : ℂ) r₀)) :
    ((2 * Real.pi * Complex.I : ℂ)⁻¹ • ∮ z in C(0, r₀), g z * cauchyTransform μ z) =
      ∫ t : ℝ, g (t : ℂ) ∂μ := by
  have hr_pos : 0 < r₀ := by linarith
  have hg_sph : ContinuousOn g (Metric.sphere (0 : ℂ) r₀) :=
    hg.continuousOn_ball.mono Metric.sphere_subset_closedBall
  have hcont_sph : Continuous (fun θ : ℝ ↦ g (circleMap 0 r₀ θ)) :=
    hg_sph.comp_continuous (continuous_circleMap 0 r₀) fun θ ↦ circleMap_mem_sphere 0 hr_pos.le θ
  obtain ⟨M, hM⟩ : ∃ M : ℝ, 0 ≤ M ∧ ∀ θ : ℝ, ‖g (circleMap 0 r₀ θ)‖ ≤ M := by
    have hne : (Metric.sphere (0 : ℂ) r₀).Nonempty := ⟨r₀, by simp [abs_of_pos hr_pos]⟩
    obtain ⟨z₀, _, hmax⟩ := (isCompact_sphere (0 : ℂ) r₀).exists_isMaxOn hne hg_sph.norm
    exact ⟨‖g z₀‖, norm_nonneg _, fun θ ↦ hmax (circleMap_mem_sphere 0 hr_pos.le θ)⟩
  let F : ℝ → ℝ → ℂ := fun θ t ↦
    deriv (circleMap 0 r₀) θ • (g (circleMap 0 r₀ θ) * (circleMap 0 r₀ θ - (t : ℂ))⁻¹)
  let ν : Measure ℝ := volume.restrict (Set.Ioc 0 (2 * Real.pi))
  have hν_fin : IsFiniteMeasure ν := ⟨by simp⟩
  have hF_meas : AEStronglyMeasurable (Function.uncurry F) (ν.prod μ) := by
    have hF_eq : Function.uncurry F = fun p : ℝ × ℝ ↦
        (circleMap 0 r₀ p.1 * Complex.I) •
          (g (circleMap 0 r₀ p.1) * (circleMap 0 r₀ p.1 - (p.2 : ℂ))⁻¹) := by
      ext p
      dsimp only [Function.uncurry, F]
      rw [deriv_circleMap]
    rw [hF_eq]
    have h1 : Measurable fun p : ℝ × ℝ ↦ circleMap 0 r₀ p.1 * Complex.I :=
      ((continuous_circleMap 0 r₀).comp continuous_fst).mul_const Complex.I |>.measurable
    have h2 : Measurable fun p : ℝ × ℝ ↦ g (circleMap 0 r₀ p.1) :=
      (hcont_sph.comp continuous_fst).measurable
    have h3 : Measurable fun p : ℝ × ℝ ↦ (circleMap 0 r₀ p.1 - (p.2 : ℂ))⁻¹ :=
      (((continuous_circleMap 0 r₀).comp continuous_fst).sub
        (Complex.continuous_ofReal.comp continuous_snd)).measurable.inv
    exact (h1.smul (h2.mul h3)).aestronglyMeasurable
  have hF_ae_bound :
      ∀ᵐ p : ℝ × ℝ ∂(ν.prod μ), ‖Function.uncurry F p‖ ≤ (r₀ * M) / (r₀ - R) := by
    have hprod_ae : ∀ᵐ p : ℝ × ℝ ∂(ν.prod μ), |p.2| ≤ R := by
      rw [ae_iff]
      have hset : {p : ℝ × ℝ | ¬ |p.2| ≤ R} = Set.univ ×ˢ {t : ℝ | ¬ |t| ≤ R} := by
        ext p; simp
      rw [hset, Measure.prod_prod, ae_iff.mp hsupp, mul_zero]
    filter_upwards [hprod_ae] with ⟨θ, t⟩ ht
    have hder : ‖deriv (circleMap 0 r₀) θ‖ = r₀ := by
      rw [deriv_circleMap, norm_mul, norm_I, mul_one, norm_circleMap_zero, abs_of_pos hr_pos]
    have hsub : r₀ - R ≤ ‖circleMap 0 r₀ θ - (t : ℂ)‖ :=
      sphere_sub_ofReal_ge hr (circleMap_mem_sphere 0 hr_pos.le θ) ht
    simp only [Function.uncurry, F, smul_eq_mul, norm_mul, hder, norm_inv]
    calc
      r₀ * (‖g (circleMap 0 r₀ θ)‖ * ‖circleMap 0 r₀ θ - (t : ℂ)‖⁻¹)
          ≤ r₀ * (M * (r₀ - R)⁻¹) := by
            refine mul_le_mul_of_nonneg_left
              (mul_le_mul (hM.2 θ) (inv_anti₀ (by linarith) hsub)
                (inv_nonneg.mpr (norm_nonneg _)) hM.1) hr_pos.le
      _ = (r₀ * M) / (r₀ - R) := by rw [div_eq_mul_inv, mul_assoc]
  have hF_int : Integrable (Function.uncurry F) (ν.prod μ) :=
    Integrable.of_bound hF_meas ((r₀ * M) / (r₀ - R)) hF_ae_bound
  have h_swap :
      (∫ θ : ℝ, ∫ t : ℝ, F θ t ∂μ ∂ν) = ∫ t : ℝ, ∫ θ : ℝ, F θ t ∂ν ∂μ :=
    integral_integral_swap hF_int
  have h_lhs :
      (∮ z in C(0, r₀), g z * cauchyTransform μ z) =
        ∫ θ : ℝ, ∫ t : ℝ, F θ t ∂μ ∂ν := by
    rw [circleIntegral, intervalIntegral.integral_of_le Real.two_pi_pos.le]
    refine integral_congr_ae (ae_of_all _ fun θ ↦ ?_)
    dsimp only
    rw [cauchyTransform_eq_integral, ← integral_const_mul, ← integral_smul]
  have h_rhs_ae :
      (fun t : ℝ ↦ ∫ θ : ℝ, F θ t ∂ν) =ᵐ[μ]
        fun t : ℝ ↦ (2 * Real.pi * Complex.I : ℂ) • g (t : ℂ) := by
    filter_upwards [hsupp] with t ht
    have ht_ball : (t : ℂ) ∈ Metric.ball (0 : ℂ) r₀ := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
      exact ht.trans_lt hr
    have hci := hg.circleIntegral_sub_inv_smul ht_ball
    have hcongr : (fun θ : ℝ ↦ deriv (circleMap 0 r₀) θ •
        ((circleMap 0 r₀ θ - (t : ℂ))⁻¹ • g (circleMap 0 r₀ θ))) = fun θ : ℝ ↦ F θ t := by
      ext θ
      dsimp only [F]
      simp only [smul_eq_mul]
      ring
    change ∫ θ : ℝ, F θ t ∂(volume.restrict (Set.Ioc 0 (2 * Real.pi))) = _
    rw [← intervalIntegral.integral_of_le Real.two_pi_pos.le, ← hcongr]
    exact hci
  rw [h_lhs, h_swap, integral_congr_ae h_rhs_ae, integral_smul, smul_smul, inv_mul_cancel₀,
    one_smul]
  simp [Real.pi_ne_zero, Complex.I_ne_zero]

/-- **Cauchy contour integral error formula for simultaneous Gaussian quadrature**:
when each measure `μ j` is finite and concentrated in `[-R, R]` (`0 ≤ R < r₀`),
`P = C c * nodal x` has all nodes in `ball 0 r₀`, and `g` is holomorphic on `ball 0 r₀` and
continuous on `closedBall 0 r₀`, the simultaneous quadrature error on `μ j` equals
`(2πi)⁻¹ ∮_{C(0, r₀)} g(z) (f_j(z) - Q_{n,j}(z) / P(z)) dz`. -/
theorem simultaneousQuad_error_eq_circleIntegral {r : ℕ} {μ : Fin r → Measure ℝ}
    (j : Fin r) [IsFiniteMeasure (μ j)] {R r₀ : ℝ} (hR : 0 ≤ R)
    (hsupp : ∀ᵐ t : ℝ ∂(μ j), |t| ≤ R) (hr : R < r₀)
    {N : ℕ} {P : ℝ[X]} {c : ℝ} {x : Fin N → ℝ} (hc : c ≠ 0) (hx : Function.Injective x)
    (hP_nodal : P = C c * Lagrange.nodal Finset.univ x)
    (hx_ball : ∀ k : Fin N, (x k : ℂ) ∈ Metric.ball (0 : ℂ) r₀)
    {g : ℂ → ℂ} (hg : DiffContOnCl ℂ g (Metric.ball (0 : ℂ) r₀)) :
    (∫ t : ℝ, g (t : ℂ) ∂(μ j)) -
        ∑ k : Fin N, (simultaneousQuadWeight (μ j) P (x k) : ℂ) * g (x k) =
      (2 * Real.pi * Complex.I : ℂ)⁻¹ •
        ∮ z in C(0, r₀),
          g z * (cauchyTransform (μ j) z - (typeIINumeratorPoly μ P j).aeval z / P.aeval z) := by
  have hr_pos : 0 < r₀ := by linarith
  have hμj : HasFiniteMoments (μ j) := hasFiniteMoments_of_ae_abs_le hsupp
  have hg_sph : ContinuousOn g (Metric.sphere (0 : ℂ) r₀) :=
    hg.continuousOn_ball.mono Metric.sphere_subset_closedBall
  have hci_f : CircleIntegrable (fun z ↦ g z * cauchyTransform (μ j) z) 0 r₀ := by
    refine ContinuousOn.circleIntegrable hr_pos.le ?_
    have hct : ContinuousOn (fun w : ℂ ↦ ∫ t : ℝ, (w - (t : ℂ))⁻¹ ∂(μ j)) (Metric.sphere 0 r₀) := by
      refine continuousOn_of_forall_continuousAt fun w hw ↦ ?_
      have hnw : ‖w‖ = r₀ := mem_sphere_zero_iff_norm.mp hw
      have hδ : 0 < (r₀ - R) / 2 := by linarith
      refine continuousAt_of_dominated
        (bound := fun _ : ℝ ↦ ((r₀ - R) / 2)⁻¹)
        (F := fun (w : ℂ) (t : ℝ) ↦ (w - (t : ℂ))⁻¹)
        (x₀ := w) ?_ ?_ (integrable_const (((r₀ - R) / 2)⁻¹)) ?_
      · refine Filter.eventually_of_mem (Metric.ball_mem_nhds w hδ) fun u _ ↦ ?_
        exact ((Continuous.sub continuous_const Complex.continuous_ofReal).measurable.inv)
          |>.aestronglyMeasurable
      · filter_upwards [Filter.eventually_of_mem (Metric.ball_mem_nhds w hδ) fun u hu ↦ hu]
          with u hu
        filter_upwards [hsupp] with t ht
        have htri : ‖w‖ - ‖w - u‖ - ‖(t : ℂ)‖ ≤ ‖u - (t : ℂ)‖ := by
          have h1 := norm_sub_norm_le w (t : ℂ)
          have h2 := norm_sub_norm_le (w - (t : ℂ)) (w - u)
          have h3 : (w - (t : ℂ)) - (w - u) = u - (t : ℂ) := by ring
          rw [h3] at h2
          linarith
        have hwt : ‖w - u‖ < (r₀ - R) / 2 := by
          simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hu
        have htc : ‖(t : ℂ)‖ ≤ R := by simpa [Complex.norm_real, Real.norm_eq_abs] using ht
        rw [norm_inv]
        exact inv_anti₀ hδ (by linarith)
      · filter_upwards [hsupp] with t ht
        have hne : w - (t : ℂ) ≠ 0 := fun h0 ↦ by
          have hs := sphere_sub_ofReal_ge hr hw ht
          rw [h0, norm_zero] at hs
          linarith
        exact (ContinuousAt.sub continuousAt_id continuousAt_const).inv₀ hne
    have hct_eq : cauchyTransform (μ j) = fun w : ℂ ↦ ∫ t : ℝ, (w - (t : ℂ))⁻¹ ∂(μ j) :=
      _root_.funext fun w ↦ cauchyTransform_eq_integral (μ j) w
    refine hg_sph.mul ?_
    rw [hct_eq]
    exact hct
  have hcongr_Q :
      Set.EqOn (fun z : ℂ ↦ g z * ((typeIINumeratorPoly μ P j).aeval z / P.aeval z))
        (fun z : ℂ ↦ ∑ k : Fin N,
          (simultaneousQuadWeight (μ j) P (x k) : ℂ) * ((z - (x k : ℂ))⁻¹ • g z))
        (Metric.sphere (0 : ℂ) r₀) := by
    intro z hz
    dsimp only
    have hzk : ∀ k : Fin N, z ≠ (x k : ℂ) := fun k heq ↦ by
      have hxb := hx_ball k
      rw [mem_ball_zero_iff] at hxb
      rw [heq, mem_sphere_zero_iff_norm] at hz
      linarith
    rw [typeIINumeratorPoly_aeval_div_eq_sum j hμj hc hx hP_nodal hzk, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [smul_eq_mul, div_eq_inv_mul]
    ring
  have hci_term (k : Fin N) :
      CircleIntegrable
        (fun z : ℂ ↦ (simultaneousQuadWeight (μ j) P (x k) : ℂ) * ((z - (x k : ℂ))⁻¹ • g z))
        0 r₀ := by
    refine ContinuousOn.circleIntegrable hr_pos.le ?_
    refine ContinuousOn.mul continuousOn_const ?_
    refine ContinuousOn.smul
      (ContinuousOn.inv₀ (continuousOn_id.sub continuousOn_const) ?_) hg_sph
    intro z hz h0
    have hxb := hx_ball k
    rw [mem_ball_zero_iff] at hxb
    rw [mem_sphere_zero_iff_norm] at hz
    have hzx : z = (x k : ℂ) := sub_eq_zero.mp h0
    rw [hzx] at hz
    linarith
  have hci_Q :
      CircleIntegrable (fun z ↦ g z * ((typeIINumeratorPoly μ P j).aeval z / P.aeval z)) 0 r₀ :=
    (circleIntegrable_congr (by simpa [abs_of_pos hr_pos] using hcongr_Q)).mpr
      (CircleIntegrable.fun_sum _ fun k _ ↦ hci_term k)
  have h_cauchy_Q :
      ((2 * Real.pi * Complex.I : ℂ)⁻¹ •
        ∮ z in C(0, r₀), g z * ((typeIINumeratorPoly μ P j).aeval z / P.aeval z)) =
        ∑ k : Fin N, (simultaneousQuadWeight (μ j) P (x k) : ℂ) * g (x k) := by
    rw [circleIntegral.integral_congr hr_pos.le hcongr_Q,
      circleIntegral.integral_fun_sum fun k _ ↦ hci_term k, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hci := hg.two_pi_i_inv_smul_circleIntegral_sub_inv_smul (hx_ball k)
    simp only [smul_eq_mul] at hci ⊢
    rw [circleIntegral.integral_const_mul, mul_left_comm, hci]
  have h_sub :
      (fun z : ℂ ↦
          g z * (cauchyTransform (μ j) z - (typeIINumeratorPoly μ P j).aeval z / P.aeval z)) =
        fun z : ℂ ↦ g z * cauchyTransform (μ j) z -
          g z * ((typeIINumeratorPoly μ P j).aeval z / P.aeval z) := by
    ext z; ring
  rw [h_sub, circleIntegral.integral_sub hci_f hci_Q, smul_sub,
    two_pi_i_inv_circleIntegral_mul_cauchyTransform hR hsupp hr hg, h_cauchy_Q]

/-! ### Section 4: Non-symmetric Golub–Welsch formula (`r = 2` stepline) -/

/-- The `2 × 2` lower-triangular base Type I coefficient matrix
`[[A_1, 0], [A_2, B_2]] = [[A_{1,0}, B_{1,0}], [A_{1,1}, B_{1,1}]]`. -/
def steplineTypeIMatrix (μ : Fin 2 → Measure ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦ (typeIMOP μ (steplineIndex 2 ((i : ℕ) + 1)) j).coeff 0

/-- Entrywise characterization of `Polynomial.steplineTypeIMatrix`. -/
@[simp, grind =]
lemma steplineTypeIMatrix_apply (μ : Fin 2 → Measure ℝ) (i j : Fin 2) :
    steplineTypeIMatrix μ i j = (typeIMOP μ (steplineIndex 2 ((i : ℕ) + 1)) j).coeff 0 := by
  rfl

/-- The `(0, 1)` entry of `Polynomial.steplineTypeIMatrix μ` vanishes unconditionally since
`B_{1,0} = 0`. -/
lemma steplineTypeIMatrix_zero_one (μ : Fin 2 → Measure ℝ) :
    steplineTypeIMatrix μ 0 1 = 0 := by
  have hmem : typeIMOP μ (steplineIndex 2 1) 1 ∈ Polynomial.degreeLT ℝ 0 := by
    simpa [steplineIndex_def] using typeIMOP_mem_degreeLT μ (steplineIndex 2 1) 1
  have h0 : typeIMOP μ (steplineIndex 2 1) 1 = 0 := by
    rw [Polynomial.mem_degreeLT, Nat.cast_zero] at hmem
    by_contra hne
    rw [Polynomial.degree_eq_natDegree hne] at hmem
    exact absurd hmem (not_lt.mpr (by exact_mod_cast Nat.zero_le _))
  simp [steplineTypeIMatrix_apply, h0]

/-- The `2 × 2` Type II base moment matrix `D_{i, j} = ∫ P_j(t) dμ_i(t)` for `i, j ∈ {0, 1}`. -/
def steplineTypeIIMomentMatrix (μ : Fin 2 → Measure ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦ ∫ t : ℝ, (typeIIMOP μ (steplineIndex 2 (j : ℕ))).eval t ∂(μ i)

/-- Entrywise characterization of `Polynomial.steplineTypeIIMomentMatrix`. -/
@[simp, grind =]
lemma steplineTypeIIMomentMatrix_apply (μ : Fin 2 → Measure ℝ) (i j : Fin 2) :
    steplineTypeIIMomentMatrix μ i j =
      ∫ t : ℝ, (typeIIMOP μ (steplineIndex 2 (j : ℕ))).eval t ∂(μ i) := by
  rfl

/-- Orthogonality of `P_{1,0}` forces `D_{0,1} = ∫ P_1(t) dμ_0(t) = 0`. -/
lemma steplineTypeIIMomentMatrix_zero_one {μ : Fin 2 → Measure ℝ}
    (h1 : IsNormalMultiIndex μ (steplineIndex 2 1)) :
    steplineTypeIIMomentMatrix μ 0 1 = 0 := by
  have h0lt : 0 < steplineIndex 2 1 0 := by simp [steplineIndex_def]
  simpa using (isTypeIIMOP_typeIIMOP h1).integral_mul_pow h0lt

private lemma typeIMOP_stepline_le_two_eq_C {μ : Fin 2 → Measure ℝ} {i j : Fin 2} :
    typeIMOP μ (steplineIndex 2 ((i : ℕ) + 1)) j = C (steplineTypeIMatrix μ i j) := by
  have hle : steplineIndex 2 ((i : ℕ) + 1) j ≤ 1 := by
    fin_cases i <;> fin_cases j <;> simp [steplineIndex_def]
  have hmem : typeIMOP μ (steplineIndex 2 ((i : ℕ) + 1)) j ∈ Polynomial.degreeLT ℝ 1 :=
    Polynomial.degreeLT_mono hle (typeIMOP_mem_degreeLT μ (steplineIndex 2 ((i : ℕ) + 1)) j)
  rw [Polynomial.mem_degreeLT] at hmem
  by_cases h0 : typeIMOP μ (steplineIndex 2 ((i : ℕ) + 1)) j = 0
  · simp [h0, steplineTypeIMatrix_apply]
  · rw [Polynomial.degree_eq_natDegree h0, Nat.cast_lt] at hmem
    have hnd : (typeIMOP μ (steplineIndex 2 ((i : ℕ) + 1)) j).natDegree = 0 := by omega
    rw [Polynomial.eq_C_of_natDegree_eq_zero hnd, steplineTypeIMatrix_apply]

/-- **Base biorthogonality matrix identity**: `A * D = 1` whenever the stepline indices `0, 1, 2`
are normal for `μ`. -/
theorem steplineTypeIMatrix_mul_steplineTypeIIMomentMatrix {μ : Fin 2 → Measure ℝ}
    (hn : ∀ m ≤ 2, IsNormalMultiIndex μ (steplineIndex 2 m)) :
    steplineTypeIMatrix μ * steplineTypeIIMomentMatrix μ = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hterm (k : Fin 2) :
      steplineTypeIMatrix μ i k * steplineTypeIIMomentMatrix μ k j =
        ∫ t : ℝ, (typeIIMOP μ (steplineIndex 2 (j : ℕ))).eval t *
          (typeIMOP μ (steplineIndex 2 ((i : ℕ) + 1)) k).eval t ∂(μ k) := by
    rw [steplineTypeIIMomentMatrix_apply,
      show typeIMOP μ (steplineIndex 2 ((i : ℕ) + 1)) k = C (steplineTypeIMatrix μ i k) from
        typeIMOP_stepline_le_two_eq_C]
    simp_rw [eval_C, mul_comm _ (steplineTypeIMatrix μ i k), integral_const_mul]
  have hpair :
      (∑ k : Fin 2, steplineTypeIMatrix μ i k * steplineTypeIIMomentMatrix μ k j) =
        typeIPairing μ (typeIMOP μ (steplineIndex 2 ((i : ℕ) + 1)))
          (typeIIMOP μ (steplineIndex 2 (j : ℕ))).eval := by
    rw [typeIPairing_def]
    exact Finset.sum_congr rfl fun k _ ↦ hterm k
  rw [hpair, typeIPairing_stepline (hr := by omega) (by omega)
    (hn (j : ℕ) (by omega)) (hn ((i : ℕ) + 1) (by omega))]
  have hiff : (i : ℕ) + 1 = (j : ℕ) + 1 ↔ i = j := by
    simp [Fin.ext_iff]
  simp only [hiff]

/-- Invertibility of `Polynomial.steplineTypeIMatrix μ` under normality for `m ≤ 2`. -/
theorem steplineTypeIMatrix_det_ne_zero {μ : Fin 2 → Measure ℝ}
    (hn : ∀ m ≤ 2, IsNormalMultiIndex μ (steplineIndex 2 m)) :
    (steplineTypeIMatrix μ).det ≠ 0 := by
  have hmul := congrArg Matrix.det (steplineTypeIMatrix_mul_steplineTypeIIMomentMatrix hn)
  rw [Matrix.det_mul, Matrix.det_one] at hmul
  intro h0
  rw [h0, zero_mul] at hmul
  exact zero_ne_one hmul

/-- Exact inverse formula `(steplineTypeIMatrix μ)⁻¹ = steplineTypeIIMomentMatrix μ`, i.e.,
`A⁻¹ = D` in Van Assche's Golub–Welsch theorem. -/
theorem inv_steplineTypeIMatrix {μ : Fin 2 → Measure ℝ}
    (hn : ∀ m ≤ 2, IsNormalMultiIndex μ (steplineIndex 2 m)) :
    (steplineTypeIMatrix μ)⁻¹ = steplineTypeIIMomentMatrix μ :=
  Matrix.inv_eq_right_inv (steplineTypeIMatrix_mul_steplineTypeIIMomentMatrix hn)

/-- Commuted base biorthogonality identity `D * A = 1`. -/
theorem steplineTypeIIMomentMatrix_mul_steplineTypeIMatrix {μ : Fin 2 → Measure ℝ}
    (hn : ∀ m ≤ 2, IsNormalMultiIndex μ (steplineIndex 2 m)) :
    steplineTypeIIMomentMatrix μ * steplineTypeIMatrix μ = 1 :=
  mul_eq_one_comm.mp (steplineTypeIMatrix_mul_steplineTypeIIMomentMatrix hn)

private lemma stepline_two_pos_fst {k : ℕ} (hk : 1 ≤ k) : 0 < steplineIndex 2 k 0 := by
  simp only [steplineIndex_def, Fin.val_zero]
  have := Nat.div_add_mod k 2
  have := Nat.mod_lt k two_pos
  split_ifs <;> omega

private lemma stepline_two_pos_snd {k : ℕ} (hk : 2 ≤ k) : 0 < steplineIndex 2 k 1 := by
  simp only [steplineIndex_def, Fin.val_one]
  have := Nat.div_add_mod k 2
  have := Nat.mod_lt k two_pos
  split_ifs <;> omega

private lemma sum_range_add_two_eq (g : ℕ → ℝ) {K : ℕ}
    (hg : ∀ k ∈ Finset.range (2 + K), 2 ≤ k → g k = 0) :
    ∑ k ∈ Finset.range (2 + K), g k = g 0 + g 1 := by
  induction K with
  | zero => simp [Finset.sum_range_succ]
  | succ K' ih =>
    rw [show 2 + (K' + 1) = (2 + K') + 1 by omega, Finset.sum_range_succ,
      hg (2 + K') (Finset.mem_range.mpr (by omega)) (by omega), add_zero]
    exact ih fun k hk hk2 ↦
      hg k (Finset.mem_range.mpr (by have := Finset.mem_range.mp hk; omega)) hk2

private lemma golubWelsch_core {μ : Fin 2 → Measure ℝ} {N : ℕ} (hN : 1 ≤ N)
    (hn : ∀ m ≤ N + 2, IsNormalMultiIndex μ (steplineIndex 2 m)) {x : ℝ}
    (hx : (typeIIMOP μ (steplineIndex 2 N)).eval x = 0)
    (hx' : (typeIIMOP μ (steplineIndex 2 N)).derivative.eval x ≠ 0)
    {u v : Fin N → ℝ} (hu_ne : u ≠ 0)
    (hu : u ᵥ* bandedHessenberg 2 (steplineRecCoeff μ) N = x • u)
    (hv0 : v ⟨0, hN⟩ = 1)
    (hv : bandedHessenberg 2 (steplineRecCoeff μ) N *ᵥ v = x • v) (i : Fin 2) :
    simultaneousQuadWeight (μ i) (typeIIMOP μ (steplineIndex 2 N)) x * dotProduct u v =
      ∑ k ∈ Finset.range N, (if hk : k < N then u ⟨k, hk⟩ else 0) *
        ∫ t : ℝ, (typeIIMOP μ (steplineIndex 2 k)).eval t ∂(μ i) := by
  have hnN : ∀ m ≤ N, IsNormalMultiIndex μ (steplineIndex 2 m) := fun m hm ↦ hn m (by omega)
  have hv_eq : v = fun k : Fin N ↦ (typeIIMOP μ (steplineIndex 2 k)).eval x := by
    obtain ⟨α, hα, -⟩ :=
      (bandedHessenberg_mulVec_eq_smul_iff (by omega) hN hnN x v).mp hv
    have hα0 : α = 1 := by
      have h0 := congrFun hα ⟨0, hN⟩
      simpa [hv0, steplineIndex_zero, typeIIMOP_zero] using h0.symm
    simpa [hα0, one_smul] using hα
  have hv_ne : v ≠ 0 := fun h0 ↦ (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa [h0] using hv0.symm)
  have hdot_ne : dotProduct u v ≠ 0 :=
    dotProduct_left_right_eigenvector_ne_zero (by omega) hN hnN hx hx' hu_ne hu hv_ne hv
  obtain ⟨C₁, C₂, h1, h2, hu_eq⟩ :=
    (vecMul_bandedHessenberg_two_eq_smul_iff hN hn x u).mp hu
  let uVal : ℕ → ℝ := fun k ↦
    C₁ * (typeIMOP μ (steplineIndex 2 (k + 1)) 0).eval x +
      C₂ * (typeIMOP μ (steplineIndex 2 (k + 1)) 1).eval x
  let PN := typeIIMOP μ (steplineIndex 2 N)
  let S : ℝ :=
    C₁ * (typeIMOP μ (steplineIndex 2 N) 0).eval x +
      C₂ * (typeIMOP μ (steplineIndex 2 N) 1).eval x
  have hdiag := stepline_christoffelDarboux_root_diag N hn hx h1 h2
  have hdot_diag : dotProduct u v = PN.derivative.eval x * S := by
    rw [dotProduct]
    calc
      ∑ k : Fin N, u k * v k
          = ∑ k : Fin N, (typeIIMOP μ (steplineIndex 2 (k : ℕ))).eval x * uVal k := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [congrFun hu_eq k, congrFun hv_eq k, mul_comm]
      _ = ∑ k ∈ Finset.range N, (typeIIMOP μ (steplineIndex 2 k)).eval x * uVal k := by
            rw [← Fin.sum_univ_eq_sum_range]
      _ = PN.derivative.eval x * S := hdiag
  have hcd_poly := congrArg (fun p : ℝ[X] ↦ ∫ t : ℝ, p.eval t ∂(μ i))
    (stepline_christoffelDarboux_root_divByMonic N hn hx h1 h2)
  have hμi : HasFiniteMoments (μ i) := (isNormalMultiIndex_iff.mp (hn 0 (by omega))).1 i
  have hint_term (k : ℕ) :
      Integrable (fun t : ℝ ↦ uVal k * (typeIIMOP μ (steplineIndex 2 k)).eval t) (μ i) :=
    (integrable_eval_of_hasFiniteMoments hμi _).const_mul _
  simp only [eval_finsetSum, eval_mul, eval_C] at hcd_poly
  rw [integral_finsetSum _ fun k _ ↦ hint_term k, integral_const_mul] at hcd_poly
  have hcd_int :
      (∑ k ∈ Finset.range N, uVal k * ∫ t : ℝ, (typeIIMOP μ (steplineIndex 2 k)).eval t ∂(μ i)) =
        S * ∫ t : ℝ, (PN /ₘ (X - C x)).eval t ∂(μ i) := by
    simpa only [integral_const_mul] using hcd_poly
  have hsum_eq :
      (∑ k ∈ Finset.range N, (if hk : k < N then u ⟨k, hk⟩ else 0) *
          ∫ t : ℝ, (typeIIMOP μ (steplineIndex 2 k)).eval t ∂(μ i)) =
        ∑ k ∈ Finset.range N,
          uVal k * ∫ t : ℝ, (typeIIMOP μ (steplineIndex 2 k)).eval t ∂(μ i) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkN : k < N := Finset.mem_range.mp hk
    simp only [hkN, ↓reduceDIte]
    rw [congrFun hu_eq ⟨k, hkN⟩]
  rw [hsum_eq, hcd_int, hdot_diag, simultaneousQuadWeight_def]
  calc
    ((PN.derivative.eval x)⁻¹ * ∫ t : ℝ, (PN /ₘ (X - C x)).eval t ∂(μ i)) *
        (PN.derivative.eval x * S) =
        ((PN.derivative.eval x)⁻¹ * PN.derivative.eval x) *
          (S * ∫ t : ℝ, (PN /ₘ (X - C x)).eval t ∂(μ i)) := by ring
    _ = 1 * (S * ∫ t : ℝ, (PN /ₘ (X - C x)).eval t ∂(μ i)) := by
        rw [inv_mul_cancel₀ hx']
    _ = S * ∫ t : ℝ, (PN /ₘ (X - C x)).eval t ∂(μ i) := one_mul _

/-- **Non-symmetric Golub–Welsch weight formula (first measure `μ 0`)**:
at any simple root `x` of `P_N` (`1 ≤ N`), with normalized right eigenvector `v` (`v 0 = 1`) and
nonzero left eigenvector `u`,
`λ^{(1)}(x) = D_{0,0} u_0 / (u ⬝ᵥ v)`. -/
theorem simultaneousQuadWeight_eq_golubWelsch_fst {μ : Fin 2 → Measure ℝ} {N : ℕ} (hN : 1 ≤ N)
    (hn : ∀ m ≤ N + 2, IsNormalMultiIndex μ (steplineIndex 2 m)) {x : ℝ}
    (hx : (typeIIMOP μ (steplineIndex 2 N)).eval x = 0)
    (hx' : (typeIIMOP μ (steplineIndex 2 N)).derivative.eval x ≠ 0)
    {u v : Fin N → ℝ} (hu_ne : u ≠ 0)
    (hu : u ᵥ* bandedHessenberg 2 (steplineRecCoeff μ) N = x • u)
    (hv0 : v ⟨0, hN⟩ = 1)
    (hv : bandedHessenberg 2 (steplineRecCoeff μ) N *ᵥ v = x • v) :
    simultaneousQuadWeight (μ 0) (typeIIMOP μ (steplineIndex 2 N)) x =
      (steplineTypeIIMomentMatrix μ 0 0 * u ⟨0, hN⟩) / dotProduct u v := by
  have hcore := golubWelsch_core hN hn hx hx' hu_ne hu hv0 hv 0
  have hnN : ∀ m ≤ N, IsNormalMultiIndex μ (steplineIndex 2 m) := fun m hm ↦ hn m (by omega)
  have hv_ne : v ≠ 0 := fun h0 ↦ (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa [h0] using hv0.symm)
  have hdot_ne : dotProduct u v ≠ 0 :=
    dotProduct_left_right_eigenvector_ne_zero (by omega) hN hnN hx hx' hu_ne hu hv_ne hv
  have hvan : ∀ k ∈ Finset.range N, k ≠ 0 →
      (if hk : k < N then u ⟨k, hk⟩ else 0) *
        ∫ t : ℝ, (typeIIMOP μ (steplineIndex 2 k)).eval t ∂(μ 0) = 0 := by
    intro k hk hk0
    have hkN := Finset.mem_range.mp hk
    have hpos : 0 < steplineIndex 2 k 0 := stepline_two_pos_fst (Nat.pos_of_ne_zero hk0)
    have h0 := (isTypeIIMOP_typeIIMOP (hn k (by omega))).integral_mul_pow hpos
    simp only [pow_zero, mul_one] at h0
    rw [h0, mul_zero]
  rw [Finset.sum_eq_single 0 hvan (fun h0 ↦ absurd (Finset.mem_range.mpr hN) h0)] at hcore
  simp only [show (0 : ℕ) < N by omega, ↓reduceDIte] at hcore
  apply eq_div_of_mul_eq hdot_ne
  rw [hcore, steplineTypeIIMomentMatrix_apply, Fin.val_zero, mul_comm]

/-- **Non-symmetric Golub–Welsch weight formula (second measure `μ 1`, `2 ≤ N`)**:
at any simple root `x` of `P_N` (`2 ≤ N`), with normalized right eigenvector `v` (`v 0 = 1`) and
nonzero left eigenvector `u`,
`λ^{(2)}(x) = (D_{1,0} u_0 + D_{1,1} u_1) / (u ⬝ᵥ v)`. -/
theorem simultaneousQuadWeight_eq_golubWelsch_snd {μ : Fin 2 → Measure ℝ} {N : ℕ} (hN : 2 ≤ N)
    (hn : ∀ m ≤ N + 2, IsNormalMultiIndex μ (steplineIndex 2 m)) {x : ℝ}
    (hx : (typeIIMOP μ (steplineIndex 2 N)).eval x = 0)
    (hx' : (typeIIMOP μ (steplineIndex 2 N)).derivative.eval x ≠ 0)
    {u v : Fin N → ℝ} (hu_ne : u ≠ 0)
    (hu : u ᵥ* bandedHessenberg 2 (steplineRecCoeff μ) N = x • u)
    (hv0 : v ⟨0, by omega⟩ = 1)
    (hv : bandedHessenberg 2 (steplineRecCoeff μ) N *ᵥ v = x • v) :
    simultaneousQuadWeight (μ 1) (typeIIMOP μ (steplineIndex 2 N)) x =
      (steplineTypeIIMomentMatrix μ 1 0 * u ⟨0, by omega⟩ +
        steplineTypeIIMomentMatrix μ 1 1 * u ⟨1, hN⟩) / dotProduct u v := by
  have hN1 : 1 ≤ N := by omega
  have hcore := golubWelsch_core hN1 hn hx hx' hu_ne hu hv0 hv 1
  have hnN : ∀ m ≤ N, IsNormalMultiIndex μ (steplineIndex 2 m) := fun m hm ↦ hn m (by omega)
  have hv_ne : v ≠ 0 := fun h0 ↦ (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa [h0] using hv0.symm)
  have hdot_ne : dotProduct u v ≠ 0 :=
    dotProduct_left_right_eigenvector_ne_zero (by omega) hN1 hnN hx hx' hu_ne hu hv_ne hv
  let g : ℕ → ℝ := fun k ↦
    (if hk : k < N then u ⟨k, hk⟩ else 0) *
      ∫ t : ℝ, (typeIIMOP μ (steplineIndex 2 k)).eval t ∂(μ 1)
  have hvan : ∀ k ∈ Finset.range (2 + (N - 2)), 2 ≤ k → g k = 0 := by
    intro k hk hk2
    have hkN : k < N := by have := Finset.mem_range.mp hk; omega
    have hpos : 0 < steplineIndex 2 k 1 := stepline_two_pos_snd hk2
    have h0 := (isTypeIIMOP_typeIIMOP (hn k (by omega))).integral_mul_pow hpos
    simp only [pow_zero, mul_one] at h0
    simp only [g, h0, mul_zero]
  have hsplit : ∑ k ∈ Finset.range N, g k = g 0 + g 1 := by
    rw [show N = 2 + (N - 2) by omega]
    exact sum_range_add_two_eq g hvan
  change _ = ∑ k ∈ Finset.range N, g k at hcore
  rw [hsplit] at hcore
  dsimp only [g] at hcore
  simp only [show (0 : ℕ) < N by omega, show (1 : ℕ) < N by omega, ↓reduceDIte] at hcore
  apply eq_div_of_mul_eq hdot_ne
  rw [hcore]
  simp only [steplineTypeIIMomentMatrix_apply, Fin.val_zero, Fin.val_one]
  ring

/-- **Base `N = 1` case of Golub–Welsch (second measure `μ 1`)**: when `N = 1`, there is no `u₁`
coordinate and `λ^{(2)}(x) = D_{1,0} u_0 / (u ⬝ᵥ v)`. -/
theorem simultaneousQuadWeight_eq_golubWelsch_snd_one {μ : Fin 2 → Measure ℝ}
    (hn : ∀ m ≤ 3, IsNormalMultiIndex μ (steplineIndex 2 m)) {x : ℝ}
    (hx : (typeIIMOP μ (steplineIndex 2 1)).eval x = 0)
    (hx' : (typeIIMOP μ (steplineIndex 2 1)).derivative.eval x ≠ 0)
    {u v : Fin 1 → ℝ} (hu_ne : u ≠ 0)
    (hu : u ᵥ* bandedHessenberg 2 (steplineRecCoeff μ) 1 = x • u)
    (hv0 : v ⟨0, Nat.one_pos⟩ = 1)
    (hv : bandedHessenberg 2 (steplineRecCoeff μ) 1 *ᵥ v = x • v) :
    simultaneousQuadWeight (μ 1) (typeIIMOP μ (steplineIndex 2 1)) x =
      (steplineTypeIIMomentMatrix μ 1 0 * u ⟨0, Nat.one_pos⟩) / dotProduct u v := by
  have hcore := golubWelsch_core le_rfl hn hx hx' hu_ne hu hv0 hv 1
  have hn1 : ∀ m ≤ 1, IsNormalMultiIndex μ (steplineIndex 2 m) := fun m hm ↦ hn m (by omega)
  have hv_ne : v ≠ 0 := fun h0 ↦ (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa [h0] using hv0.symm)
  have hdot_ne : dotProduct u v ≠ 0 :=
    dotProduct_left_right_eigenvector_ne_zero (by omega) le_rfl hn1 hx hx' hu_ne hu hv_ne hv
  simp only [Finset.range_one, Finset.sum_singleton, Nat.one_pos, ↓reduceDIte] at hcore
  apply eq_div_of_mul_eq hdot_ne
  rw [hcore, steplineTypeIIMomentMatrix_apply, Fin.val_zero, mul_comm]

/-! ### Section 5: Intended-domain non-vacuity witness on Gamma measures -/

private lemma hasFiniteMoments_gammaMeasure_witness {a rate : ℝ} (ha : 0 < a) (hrate : 0 < rate) :
    HasFiniteMoments (gammaMeasure a rate) :=
  hasFiniteMoments_iff.mpr fun k ↦ TauCeti.Probability.integrable_pow_gammaMeasure ha hrate k

private lemma hasFiniteMoments_gamma_pair :
    ∀ j : Fin 2, HasFiniteMoments (![gammaMeasure 1 1, gammaMeasure 1 2] j) := fun j ↦ by
  fin_cases j <;> [exact hasFiniteMoments_gammaMeasure_witness one_pos one_pos;
    exact hasFiniteMoments_gammaMeasure_witness one_pos two_pos]

private lemma integral_pow_gammaMeasure_one_witness {rate : ℝ} (hrate : 0 < rate) (k : ℕ) :
    ∫ x : ℝ, x ^ k ∂(gammaMeasure 1 rate) = (Nat.factorial k : ℝ) / rate ^ k := by
  rw [TauCeti.Probability.integral_pow_gammaMeasure one_pos hrate k, Real.Gamma_one, one_mul,
    add_comm, Real.Gamma_nat_eq_factorial]

private lemma reindex_mopMomentMatrix_gamma_entry {n : Fin 2 → ℕ} {M : ℕ}
    (hM : multiIndexNorm n = M) {i k : Fin M} {j : Fin 2} {m : Fin (n j)}
    (hs : multiIndexEquiv n ⟨j, m⟩ = (finCongr hM).symm i) :
    Matrix.reindex (finCongr hM) (finCongr hM)
        (mopMomentMatrix ![gammaMeasure 1 1, gammaMeasure 1 2] n) i k =
      ∫ x : ℝ, x ^ ((m : ℕ) + (k : ℕ)) ∂(![gammaMeasure 1 1, gammaMeasure 1 2] j) := by
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply]
  rw [← hs, mopMomentMatrix_def]
  simp

private lemma isNormalMultiIndex_gamma_one_two_three :
    IsNormalMultiIndex ![gammaMeasure 1 1, gammaMeasure 1 2] (steplineIndex 2 3) := by
  let μ : Fin 2 → Measure ℝ := ![gammaMeasure 1 1, gammaMeasure 1 2]
  rw [isNormalMultiIndex_iff]
  refine ⟨hasFiniteMoments_gamma_pair, ?_⟩
  have hn : multiIndexNorm (steplineIndex 2 3) = 3 := multiIndexNorm_steplineIndex (by omega) 3
  let A := Matrix.reindex (finCongr hn) (finCongr hn) (mopMomentMatrix μ (steplineIndex 2 3))
  have hdet : A.det = (mopMomentMatrix μ (steplineIndex 2 3)).det := Matrix.det_reindex_self _ _
  have hs0 : multiIndexEquiv (steplineIndex 2 3) ⟨0, ⟨0, by simp [steplineIndex_def]⟩⟩ =
      (finCongr hn).symm 0 := by
    ext; simp [multiIndexEquiv_def, finSigmaFinEquiv_apply, steplineIndex_def]
  have hs1 : multiIndexEquiv (steplineIndex 2 3) ⟨0, ⟨1, by simp [steplineIndex_def]⟩⟩ =
      (finCongr hn).symm 1 := by
    ext; simp [multiIndexEquiv_def, finSigmaFinEquiv_apply, steplineIndex_def]
  have hs2 : multiIndexEquiv (steplineIndex 2 3) ⟨1, ⟨0, by simp [steplineIndex_def]⟩⟩ =
      (finCongr hn).symm 2 := by
    ext; simp [multiIndexEquiv_def, finSigmaFinEquiv_apply, steplineIndex_def]
  have hI0 (k : ℕ) : ∫ x : ℝ, x ^ k ∂(μ 0) = (Nat.factorial k : ℝ) := by
    simpa [μ] using integral_pow_gammaMeasure_one_witness one_pos k
  have hI1 (k : ℕ) : ∫ x : ℝ, x ^ k ∂(μ 1) = (Nat.factorial k : ℝ) / (2 : ℝ) ^ k :=
    integral_pow_gammaMeasure_one_witness two_pos k
  have hA_eq : A = Matrix.of ![![(1 : ℝ), 1, 2], ![1, 2, 6], ![1, 1 / 2, 1 / 2]] := by
    ext i k
    dsimp only [A]
    rcases i with ⟨_ | _ | _ | i, hi⟩
    · rw [show (⟨0, hi⟩ : Fin 3) = 0 from rfl, reindex_mopMomentMatrix_gamma_entry hn hs0, hI0]
      fin_cases k <;> norm_num [Nat.factorial]
    · rw [show (⟨1, hi⟩ : Fin 3) = 1 from rfl, reindex_mopMomentMatrix_gamma_entry hn hs1, hI0]
      fin_cases k <;> norm_num [Nat.factorial]
    · rw [show (⟨2, hi⟩ : Fin 3) = 2 from rfl, reindex_mopMomentMatrix_gamma_entry hn hs2, hI1]
      fin_cases k <;> norm_num [Nat.factorial]
    · omega
  rw [← hdet, hA_eq, Matrix.det_fin_three]
  norm_num

private lemma isNormalMultiIndex_gamma_one_two_four :
    IsNormalMultiIndex ![gammaMeasure 1 1, gammaMeasure 1 2] (steplineIndex 2 4) := by
  let μ : Fin 2 → Measure ℝ := ![gammaMeasure 1 1, gammaMeasure 1 2]
  rw [isNormalMultiIndex_iff]
  refine ⟨hasFiniteMoments_gamma_pair, ?_⟩
  have hn : multiIndexNorm (steplineIndex 2 4) = 4 := multiIndexNorm_steplineIndex (by omega) 4
  let A := Matrix.reindex (finCongr hn) (finCongr hn) (mopMomentMatrix μ (steplineIndex 2 4))
  have hdet : A.det = (mopMomentMatrix μ (steplineIndex 2 4)).det := Matrix.det_reindex_self _ _
  have hs0 : multiIndexEquiv (steplineIndex 2 4) ⟨0, ⟨0, by simp [steplineIndex_def]⟩⟩ =
      (finCongr hn).symm 0 := by
    ext; simp [multiIndexEquiv_def, finSigmaFinEquiv_apply, steplineIndex_def]
  have hs1 : multiIndexEquiv (steplineIndex 2 4) ⟨0, ⟨1, by simp [steplineIndex_def]⟩⟩ =
      (finCongr hn).symm 1 := by
    ext; simp [multiIndexEquiv_def, finSigmaFinEquiv_apply, steplineIndex_def]
  have hs2 : multiIndexEquiv (steplineIndex 2 4) ⟨1, ⟨0, by simp [steplineIndex_def]⟩⟩ =
      (finCongr hn).symm 2 := by
    ext; simp [multiIndexEquiv_def, finSigmaFinEquiv_apply, steplineIndex_def]
  have hs3 : multiIndexEquiv (steplineIndex 2 4) ⟨1, ⟨1, by simp [steplineIndex_def]⟩⟩ =
      (finCongr hn).symm 3 := by
    ext; simp [multiIndexEquiv_def, finSigmaFinEquiv_apply, steplineIndex_def]
  have hI0 (k : ℕ) : ∫ x : ℝ, x ^ k ∂(μ 0) = (Nat.factorial k : ℝ) := by
    simpa [μ] using integral_pow_gammaMeasure_one_witness one_pos k
  have hI1 (k : ℕ) : ∫ x : ℝ, x ^ k ∂(μ 1) = (Nat.factorial k : ℝ) / (2 : ℝ) ^ k :=
    integral_pow_gammaMeasure_one_witness two_pos k
  have hA_eq : A = Matrix.of
      ![![(1 : ℝ), 1, 2, 6], ![1, 2, 6, 24], ![1, 1 / 2, 1 / 2, 3 / 4],
        ![1 / 2, 1 / 2, 3 / 4, 3 / 2]] := by
    ext i k
    dsimp only [A]
    rcases i with ⟨_ | _ | _ | _ | i, hi⟩
    · rw [show (⟨0, hi⟩ : Fin 4) = 0 from rfl, reindex_mopMomentMatrix_gamma_entry hn hs0, hI0]
      fin_cases k <;> norm_num [Nat.factorial]
    · rw [show (⟨1, hi⟩ : Fin 4) = 1 from rfl, reindex_mopMomentMatrix_gamma_entry hn hs1, hI0]
      fin_cases k <;> norm_num [Nat.factorial]
    · rw [show (⟨2, hi⟩ : Fin 4) = 2 from rfl, reindex_mopMomentMatrix_gamma_entry hn hs2, hI1]
      fin_cases k <;> norm_num [Nat.factorial]
    · rw [show (⟨3, hi⟩ : Fin 4) = 3 from rfl, reindex_mopMomentMatrix_gamma_entry hn hs3, hI1]
      fin_cases k <;> norm_num [Nat.factorial]
    · omega
  let L : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of
    ![![1, 0, 0, 0], ![-1, 1, 0, 0], ![-(3 / 2), 1 / 2, 1, 0], ![-(5 / 4), 1 / 4, 1 / 2, 1]]
  let U : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of
    ![![1, 1, 2, 6], ![0, 1, 4, 18], ![0, 0, 1 / 2, 15 / 4], ![0, 0, 0, 3 / 8]]
  have hLA : L * A = U := by
    rw [hA_eq]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [L, U, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num
  have hL_lower : L.IsLowerTriangular := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | simp [L]
  have hU_upper : U.IsUpperTriangular := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | simp [U]
  have hL_det : L.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular L hL_lower, Fin.prod_univ_four]
    simp [L]
  have hU_det : U.det = 3 / 16 := by
    rw [Matrix.det_of_isUpperTriangular hU_upper, Fin.prod_univ_four]
    simp [U]
    norm_num
  have hdet_mul := congrArg Matrix.det hLA
  rw [Matrix.det_mul, hL_det, one_mul, hU_det, hdet] at hdet_mul
  rw [hdet_mul]
  norm_num

/-- Normality along the stepline `m ≤ 4` for the gamma/exponential pair
`(gammaMeasure 1 1, gammaMeasure 1 2)`. -/
theorem isNormalMultiIndex_gamma_one_two_stepline (m : ℕ) (hm : m ≤ 4) :
    IsNormalMultiIndex ![gammaMeasure 1 1, gammaMeasure 1 2] (steplineIndex 2 m) := by
  let μ : Fin 2 → Measure ℝ := ![gammaMeasure 1 1, gammaMeasure 1 2]
  rcases Nat.lt_or_eq_of_le hm with hm3 | rfl
  · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hm3) with hm2 | rfl
    · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hm2) with hm1 | rfl
      · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hm1) with hm0 | rfl
        · obtain rfl : m = 0 := by omega
          simpa [steplineIndex_zero] using isNormalMultiIndex_zero hasFiniteMoments_gamma_pair
        · rw [isNormalMultiIndex_iff]
          refine ⟨hasFiniteMoments_gamma_pair, ?_⟩
          have hn : multiIndexNorm (steplineIndex 2 1) = 1 :=
            multiIndexNorm_steplineIndex (by omega) 1
          let A :=
            Matrix.reindex (finCongr hn) (finCongr hn) (mopMomentMatrix μ (steplineIndex 2 1))
          have hdet : A.det = (mopMomentMatrix μ (steplineIndex 2 1)).det :=
            Matrix.det_reindex_self _ _
          have hs0 : multiIndexEquiv (steplineIndex 2 1) ⟨0, ⟨0, by simp [steplineIndex_def]⟩⟩ =
              (finCongr hn).symm 0 := by
            ext; simp [multiIndexEquiv_def, finSigmaFinEquiv_apply, steplineIndex_def]
          have h00 : A 0 0 = 1 := by
            dsimp only [A, μ]
            rw [reindex_mopMomentMatrix_gamma_entry hn hs0]
            simpa using integral_pow_gammaMeasure_one_witness one_pos 0
          rw [← hdet, Matrix.det_unique, Fin.default_eq_zero, h00]
          exact one_ne_zero
      · exact (steplineIndex_two_even 1).symm ▸ isNormalMultiIndex_gamma_one_two
    · exact isNormalMultiIndex_gamma_one_two_three
  · exact isNormalMultiIndex_gamma_one_two_four

private lemma typeIIMOP_gamma_one_two_one :
    typeIIMOP ![gammaMeasure 1 1, gammaMeasure 1 2] (steplineIndex 2 1) = X - 1 := by
  let μ : Fin 2 → Measure ℝ := ![gammaMeasure 1 1, gammaMeasure 1 2]
  have hn := isNormalMultiIndex_gamma_one_two_stepline 1 (by omega)
  let P : ℝ[X] := X - 1
  have hmonic : P.Monic := monic_X_sub_C 1
  have horth : IsTypeIIMOP μ (steplineIndex 2 1) P := by
    rw [isTypeIIMOP_iff_of_hasFiniteMoments hasFiniteMoments_gamma_pair]
    refine ⟨Polynomial.mem_degreeLE.mpr (by
      rw [multiIndexNorm_steplineIndex (by omega) 1]
      dsimp [P]; compute_degree!), fun j k hk ↦ ?_⟩
    have hj0 : j = 0 ∧ k = 0 := by
      fin_cases j <;> simp [steplineIndex_def] at hk
      exact ⟨rfl, by omega⟩
    rcases hj0 with ⟨rfl, rfl⟩
    have hfun : (fun t : ℝ ↦ P.eval t * t ^ 0) = fun t : ℝ ↦ t ^ 1 - t ^ 0 := by
      ext t; simp [P]
    have hm0 := hasFiniteMoments_gammaMeasure_witness one_pos one_pos
    rw [Matrix.cons_val_zero, hfun,
      integral_sub ((hasFiniteMoments_iff.mp hm0) 1) ((hasFiniteMoments_iff.mp hm0) 0),
      integral_pow_gammaMeasure_one_witness one_pos 1,
      integral_pow_gammaMeasure_one_witness one_pos 0]
    norm_num
  exact (eq_typeIIMOP_of_isTypeIIMOP hn hmonic horth).symm

private lemma typeIMOP_gamma_one_two_one :
    typeIMOP ![gammaMeasure 1 1, gammaMeasure 1 2] (steplineIndex 2 1) = ![1, 0] := by
  let μ : Fin 2 → Measure ℝ := ![gammaMeasure 1 1, gammaMeasure 1 2]
  have hn := isNormalMultiIndex_gamma_one_two_stepline 1 (by omega)
  have hpos : 1 ≤ multiIndexNorm (steplineIndex 2 1) := by
    rw [multiIndexNorm_steplineIndex (by omega) 1]
  have hnorm : IsNormalizedTypeIMOP μ (steplineIndex 2 1) ![1, 0] := by
    rw [isNormalizedTypeIMOP_iff_of_hasFiniteMoments hasFiniteMoments_gamma_pair hpos,
      isTypeIMOP_iff_of_hasFiniteMoments hasFiniteMoments_gamma_pair]
    refine ⟨⟨fun j ↦ ?_, fun k hk ↦ ?_⟩, ?_⟩
    · fin_cases j <;> simp [Polynomial.mem_degreeLT, steplineIndex_def]
    · rw [multiIndexNorm_steplineIndex (by omega) 1] at hk
      omega
    · rw [multiIndexNorm_steplineIndex (by omega) 1]
      simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        eval_one, eval_zero, Nat.sub_self, one_mul, zero_mul, integral_zero, add_zero]
      rw [integral_pow_gammaMeasure_one_witness one_pos 0]
      norm_num
  exact (eq_typeIMOP_of_isNormalizedTypeIMOP hn hnorm).symm

/-- Explicit base Type I matrix `A = [[1, 0], [2, -2]]` for
`(gammaMeasure 1 1, gammaMeasure 1 2)`. -/
theorem steplineTypeIMatrix_gamma_one_two :
    steplineTypeIMatrix ![gammaMeasure 1 1, gammaMeasure 1 2] = Matrix.of ![![1, 0], ![2, -2]] := by
  have h2 := typeIMOP_gamma_one_two
  rw [← steplineIndex_two_even 1] at h2
  ext i j
  fin_cases i <;> fin_cases j
  · simp [steplineTypeIMatrix_apply, typeIMOP_gamma_one_two_one]
  · simpa using steplineTypeIMatrix_zero_one _
  · simp [steplineTypeIMatrix_apply, h2]
  · simp [steplineTypeIMatrix_apply, h2]

/-- Explicit inverse Type II moment matrix `D = [[1, 0], [1, -1/2]]` for
`(gammaMeasure 1 1, gammaMeasure 1 2)`. -/
theorem steplineTypeIIMomentMatrix_gamma_one_two :
    steplineTypeIIMomentMatrix ![gammaMeasure 1 1, gammaMeasure 1 2] =
      Matrix.of ![![1, 0], ![1, -(1 / 2)]] := by
  have h00 : ∫ t : ℝ,
      (typeIIMOP ![gammaMeasure 1 1, gammaMeasure 1 2] (steplineIndex 2 0)).eval t
        ∂(gammaMeasure 1 1) = 1 := by
    simpa [steplineIndex_zero, typeIIMOP_zero] using integral_pow_gammaMeasure_one_witness one_pos 0
  have h10 : ∫ t : ℝ,
      (typeIIMOP ![gammaMeasure 1 1, gammaMeasure 1 2] (steplineIndex 2 0)).eval t
        ∂(gammaMeasure 1 2) = 1 := by
    simpa [steplineIndex_zero, typeIIMOP_zero] using integral_pow_gammaMeasure_one_witness two_pos 0
  have h11 : ∫ t : ℝ,
      (typeIIMOP ![gammaMeasure 1 1, gammaMeasure 1 2] (steplineIndex 2 1)).eval t
        ∂(gammaMeasure 1 2) = -(1 / 2 : ℝ) := by
    rw [typeIIMOP_gamma_one_two_one]
    have hfun : (fun t : ℝ ↦ (X - 1 : ℝ[X]).eval t) = fun t : ℝ ↦ t ^ 1 - t ^ 0 := by
      ext t; simp
    have hm1 := hasFiniteMoments_gammaMeasure_witness one_pos two_pos
    rw [hfun, integral_sub ((hasFiniteMoments_iff.mp hm1) 1) ((hasFiniteMoments_iff.mp hm1) 0),
      integral_pow_gammaMeasure_one_witness two_pos 1,
      integral_pow_gammaMeasure_one_witness two_pos 0]
    norm_num
  ext i j
  fin_cases i <;> fin_cases j
  · simpa [steplineTypeIIMomentMatrix_apply] using h00
  · simpa using steplineTypeIIMomentMatrix_zero_one
      (isNormalMultiIndex_gamma_one_two_stepline 1 (by omega))
  · simpa [steplineTypeIIMomentMatrix_apply] using h10
  · simpa [steplineTypeIIMomentMatrix_apply] using h11

/-- Intended-domain non-vacuity witness for Borges simultaneous Gaussian quadrature at `N = 2` on
`(gammaMeasure 1 1, gammaMeasure 1 2)` (`P_2(X) = X^2 - 3X + 1`, roots `(3 ± √5)/2`): quadratic
quadrature is exact for `X^2` on both measures (`2` and `1/2`). -/
theorem simultaneousQuad_gamma_one_two_exact :
    let μ : Fin 2 → Measure ℝ := ![gammaMeasure 1 1, gammaMeasure 1 2]
    let x : Fin (multiIndexNorm ![1, 1]) → ℝ :=
      ![((3 - Real.sqrt 5) / 2), ((3 + Real.sqrt 5) / 2)]
    let P2 : ℝ[X] := typeIIMOP μ ![1, 1]
    (∑ k : Fin (multiIndexNorm ![1, 1]), simultaneousQuadWeight (μ 0) P2 (x k) * (x k) ^ 2 = 2) ∧
      (∑ k : Fin (multiIndexNorm ![1, 1]),
        simultaneousQuadWeight (μ 1) P2 (x k) * (x k) ^ 2 = 1 / 2) := by
  intro μ x P2
  have hn := isNormalMultiIndex_gamma_one_two
  have hP2_eq : P2 = X ^ 2 - C 3 * X + 1 := typeIIMOP_gamma_one_two
  have hcard : multiIndexNorm ![1, 1] = 2 := by simp
  have hx0 (k : Fin (multiIndexNorm ![1, 1])) (hk : (k : ℕ) = 0) :
      x k = (3 - Real.sqrt 5) / 2 := by
    have hk0 : k = ⟨0, hcard ▸ Nat.zero_lt_two⟩ := Fin.ext hk
    rw [hk0]
    rfl
  have hx1 (k : Fin (multiIndexNorm ![1, 1])) (hk : (k : ℕ) = 1) :
      x k = (3 + Real.sqrt 5) / 2 := by
    have hk1 : k = ⟨1, hcard ▸ Nat.one_lt_two⟩ := Fin.ext hk
    rw [hk1]
    rfl
  have hx_inj : Function.Injective x := by
    intro a b hab
    have hsq5 : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
    have ha_lt : (a : ℕ) < 2 := hcard ▸ a.isLt
    have hb_lt : (b : ℕ) < 2 := hcard ▸ b.isLt
    interval_cases ha : (a : ℕ) <;> interval_cases hb : (b : ℕ)
    · exact Fin.ext (ha.trans hb.symm)
    · rw [hx0 a ha, hx1 b hb] at hab; linarith
    · rw [hx1 a ha, hx0 b hb] at hab; linarith
    · exact Fin.ext (ha.trans hb.symm)
  have hroot : ∀ k : Fin (multiIndexNorm ![1, 1]), P2.eval (x k) = 0 := by
    intro k
    have hs : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have hk_lt : (k : ℕ) < 2 := hcard ▸ k.isLt
    rw [hP2_eq]
    simp only [eval_add, eval_sub, eval_pow, eval_X, eval_mul, eval_C, eval_one]
    interval_cases hk : (k : ℕ)
    · rw [hx0 k hk]; nlinarith
    · rw [hx1 k hk]; nlinarith
  have hf_deg : (X ^ 2 : ℝ[X]).degree < (3 * 1 : ℕ) := by compute_degree!
  have hb0 := simultaneousQuad_exact_borges_even hasFiniteMoments_gamma_pair
    (monic_typeIIMOP μ ![1, 1]) (natDegree_typeIIMOP μ ![1, 1]) hx_inj hroot
    (isTypeIIMOP_typeIIMOP hn) 0 hf_deg
  have hb1 := simultaneousQuad_exact_borges_even hasFiniteMoments_gamma_pair
    (monic_typeIIMOP μ ![1, 1]) (natDegree_typeIIMOP μ ![1, 1]) hx_inj hroot
    (isTypeIIMOP_typeIIMOP hn) 1 hf_deg
  simp only [eval_pow, eval_X] at hb0 hb1
  have h2_0 : ∫ t : ℝ, t ^ 2 ∂(μ 0) = 2 := by
    dsimp only [μ]
    rw [Matrix.cons_val_zero, integral_pow_gammaMeasure_one_witness one_pos 2]
    norm_num
  have h2_1 : ∫ t : ℝ, t ^ 2 ∂(μ 1) = 1 / 2 := by
    dsimp only [μ]
    rw [Matrix.cons_val_one, Matrix.cons_val_zero,
      integral_pow_gammaMeasure_one_witness two_pos 2]
    norm_num
  exact ⟨hb0.symm.trans h2_0, hb1.symm.trans h2_1⟩

/-- Intended-domain non-vacuity witness for the Golub–Welsch weight formula (`Theorem 3`) at
`N = 2` on `(gammaMeasure 1 1, gammaMeasure 1 2)`: evaluates `H_2 = [[1, 1], [1, 2]]` and matches
both `simultaneousQuadWeight` formulas to `(1 / (1 + x_k))` and `((3 - x_k) / (2 * (1 + x_k)))`.
-/
theorem golubWelsch_gamma_one_two_witness (k : Fin 2) :
    let μ : Fin 2 → Measure ℝ := ![gammaMeasure 1 1, gammaMeasure 1 2]
    let x : ℝ := ![((3 - Real.sqrt 5) / 2), ((3 + Real.sqrt 5) / 2)] k
    bandedHessenberg 2 (steplineRecCoeff μ) 2 = Matrix.of ![![1, 1], ![1, 2]] ∧
      simultaneousQuadWeight (μ 0) (typeIIMOP μ (steplineIndex 2 2)) x = 1 / (1 + x) ∧
      simultaneousQuadWeight (μ 1) (typeIIMOP μ (steplineIndex 2 2)) x =
        (3 - x) / (2 * (1 + x)) := by
  intro μ x
  have hn : ∀ m ≤ 4, IsNormalMultiIndex μ (steplineIndex 2 m) :=
    isNormalMultiIndex_gamma_one_two_stepline
  have hμ := hasFiniteMoments_gamma_pair
  have hb00 : steplineRecCoeff μ 0 0 = 1 := by
    have hA1 : typeIMOP μ (steplineIndex 2 1) = ![1, 0] := typeIMOP_gamma_one_two_one
    simp only [steplineRecCoeff_def, le_rfl, ↓reduceIte, Nat.sub_zero, hA1, steplineIndex_zero,
      typeIIMOP_zero, mul_one, typeIPairing_def, Fin.sum_univ_two, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, eval_X, eval_one, eval_zero, mul_zero,
      integral_zero, add_zero]
    dsimp only [μ]
    rw [Matrix.cons_val_zero, TauCeti.Probability.integral_id_gammaMeasure one_pos one_pos]
    norm_num
  have hb10 : steplineRecCoeff μ 1 0 = 2 := by
    have hP1 : typeIIMOP μ (steplineIndex 2 1) = X - 1 := typeIIMOP_gamma_one_two_one
    have hA2 : typeIMOP μ (steplineIndex 2 2) = ![C 2, C (-2)] := by
      simpa [steplineIndex_two_even 1] using typeIMOP_gamma_one_two
    simp only [steplineRecCoeff_def, show (0 : ℕ) ≤ 1 by omega, ↓reduceIte, Nat.sub_zero,
      show (1 + 1 : ℕ) = 2 by rfl, hA2, hP1, typeIPairing_def, Fin.sum_univ_two]
    have h0 : ∫ t : ℝ, (X * (X - 1) : ℝ[X]).eval t * (2 : ℝ) ∂(μ 0) = 2 := by
      have hfun : (fun t : ℝ ↦ (X * (X - 1) : ℝ[X]).eval t * (2 : ℝ)) =
          fun t : ℝ ↦ 2 * t ^ 2 - 2 * t ^ 1 := by
        ext t; simp; ring
      rw [hfun, integral_sub (((hasFiniteMoments_iff.mp (hμ 0)) 2).const_mul 2)
          (((hasFiniteMoments_iff.mp (hμ 0)) 1).const_mul 2),
        integral_const_mul, integral_const_mul,
        Matrix.cons_val_zero, integral_pow_gammaMeasure_one_witness one_pos 2,
        integral_pow_gammaMeasure_one_witness one_pos 1]
      norm_num [Nat.factorial]
    have h1 : ∫ t : ℝ, (X * (X - 1) : ℝ[X]).eval t * (-2 : ℝ) ∂(μ 1) = 0 := by
      have hfun : (fun t : ℝ ↦ (X * (X - 1) : ℝ[X]).eval t * (-2 : ℝ)) =
          fun t : ℝ ↦ (-2) * t ^ 2 - (-2) * t ^ 1 := by
        ext t; simp; ring
      rw [hfun, integral_sub (((hasFiniteMoments_iff.mp (hμ 1)) 2).const_mul _)
          (((hasFiniteMoments_iff.mp (hμ 1)) 1).const_mul _),
        integral_const_mul, integral_const_mul,
        Matrix.cons_val_one, Matrix.cons_val_zero,
        integral_pow_gammaMeasure_one_witness two_pos 2,
        integral_pow_gammaMeasure_one_witness two_pos 1]
      norm_num [Nat.factorial]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, eval_C]
    rw [h0, h1]
    norm_num
  have hb11 : steplineRecCoeff μ 1 1 = 1 := by
    have hP1 : typeIIMOP μ (steplineIndex 2 1) = X - 1 := typeIIMOP_gamma_one_two_one
    have hA1 : typeIMOP μ (steplineIndex 2 1) = ![1, 0] := typeIMOP_gamma_one_two_one
    simp only [steplineRecCoeff_def, le_rfl, ↓reduceIte, Nat.sub_self, zero_add, hA1, hP1,
      typeIPairing_def, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      eval_one, eval_zero, mul_zero, integral_zero, add_zero, mul_one]
    have hfun : (fun t : ℝ ↦ (X * (X - 1) : ℝ[X]).eval t) = fun t : ℝ ↦ t ^ 2 - t ^ 1 := by
      ext t; simp; ring
    have hm0 := hasFiniteMoments_gammaMeasure_witness one_pos one_pos
    dsimp only [μ]
    rw [Matrix.cons_val_zero, hfun,
      integral_sub ((hasFiniteMoments_iff.mp hm0) 2) ((hasFiniteMoments_iff.mp hm0) 1),
      integral_pow_gammaMeasure_one_witness one_pos 2,
      integral_pow_gammaMeasure_one_witness one_pos 1]
    norm_num [Nat.factorial]
  have hH2 : bandedHessenberg 2 (steplineRecCoeff μ) 2 = Matrix.of ![![1, 1], ![1, 2]] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [bandedHessenberg_apply, hb00, hb10, hb11]
  have hs : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hx_sq : x ^ 2 = 3 * x - 1 := by
    rcases k with ⟨_ | _ | k, hk⟩
    · change ((3 - Real.sqrt 5) / 2) ^ 2 = 3 * ((3 - Real.sqrt 5) / 2) - 1; nlinarith
    · change ((3 + Real.sqrt 5) / 2) ^ 2 = 3 * ((3 + Real.sqrt 5) / 2) - 1; nlinarith
    · omega
  have hP2_eq : typeIIMOP μ (steplineIndex 2 2) = X ^ 2 - C 3 * X + 1 := by
    simpa [steplineIndex_two_even 1] using typeIIMOP_gamma_one_two
  have hx_root : (typeIIMOP μ (steplineIndex 2 2)).eval x = 0 := by
    rw [hP2_eq]; simp; linarith [hx_sq]
  have hx_deriv : (typeIIMOP μ (steplineIndex 2 2)).derivative.eval x ≠ 0 := by
    have hder : (X ^ 2 - C 3 * X + 1 : ℝ[X]).derivative = 2 * X - C 3 := by
      simp [derivative_sub, derivative_add]
      ring
    rw [hP2_eq, hder]
    simp only [eval_sub, eval_mul, eval_ofNat, eval_X, eval_C]
    have hsq5 : Real.sqrt 5 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    rcases k with ⟨_ | _ | k, hk⟩
    · intro h0; change 2 * ((3 - Real.sqrt 5) / 2) - 3 = 0 at h0; apply hsq5; linarith
    · intro h0; change 2 * ((3 + Real.sqrt 5) / 2) - 3 = 0 at h0; apply hsq5; linarith
    · omega
  let v : Fin 2 → ℝ := ![1, x - 1]
  have hv0_eq : v ⟨0, by omega⟩ = 1 := rfl
  have hv1_eq : v ⟨1, by omega⟩ = x - 1 := rfl
  have hv_ne : v ≠ 0 :=
    fun h ↦ (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa [v] using congrFun h 0)
  have hv_eig : bandedHessenberg 2 (steplineRecCoeff μ) 2 *ᵥ v = x • v := by
    rw [hH2]
    ext i
    fin_cases i
    · simp [v, Matrix.mulVec, dotProduct]
    · simp [v, Matrix.mulVec, dotProduct]
      linarith [hx_sq]
  have hu_eig : v ᵥ* bandedHessenberg 2 (steplineRecCoeff μ) 2 = x • v := by
    rw [hH2]
    ext i
    fin_cases i
    · simp [v, Matrix.vecMul, dotProduct]
    · simp [v, Matrix.vecMul, dotProduct]
      linarith [hx_sq]
  have hdot : dotProduct v v = 1 + x := by
    simp only [v, dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_one]
    linarith [hx_sq]
  have hgw0 := simultaneousQuadWeight_eq_golubWelsch_fst (μ := μ) (N := 2) (by omega) hn
    hx_root hx_deriv hv_ne hu_eig hv0_eq hv_eig
  have hgw1 := simultaneousQuadWeight_eq_golubWelsch_snd (μ := μ) (N := 2) (by omega) hn
    hx_root hx_deriv hv_ne hu_eig hv0_eq hv_eig
  rw [steplineTypeIIMomentMatrix_gamma_one_two] at hgw0 hgw1
  simp only [Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one] at hgw0 hgw1
  rw [hv0_eq, one_mul, hdot] at hgw0
  rw [hv0_eq, hv1_eq, hdot] at hgw1
  refine ⟨hH2, hgw0, ?_⟩
  rw [hgw1]
  simp only [div_eq_mul_inv, mul_inv]
  ring

end Polynomial
