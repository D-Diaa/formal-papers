module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Orthogonality

import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Measure

/-!
# Three-Term Orthonormal Polynomial Systems and Jacobi Tridiagonal Matrices

This module defines three-term orthonormal polynomial systems on compact real intervals $[a, b]$
($a < b$) for finite Borel measures $\mu$, together with their symmetric $n \times n$ tridiagonal
Jacobi matrices $J_n$, orthonormal moment vectors $\Phi_n(x)$, and concrete positive (first-kind
Chebyshev measure) and negative non-vacuity witnesses.

## Main declarations

* `Polynomial.IsThreeTermOrthonormalSystem` and `Polynomial.isThreeTermOrthonormalSystem_iff`:
  predicate characterizing a three-term orthonormal polynomial system $\{p_k\}_{k \ge 0}$ with
  recurrence coefficients $(\alpha_k, \beta_k)$ on $[a, b]$ with respect to $\mu$, together with
  its `Basic` and `FiniteMeasure` accessor API.
* `Polynomial.exists_isThreeTermOrthonormalSystem_measureT` and
  `Polynomial.not_isThreeTermOrthonormalSystem_zero`: positive (first-kind Chebyshev) and negative
  non-vacuity witnesses for `Polynomial.IsThreeTermOrthonormalSystem`.
* `Polynomial.jacobiMatrix`, `Polynomial.jacobiMatrix_isSymm`, and
  `Polynomial.jacobiMatrix_isHermitian`: the $n \times n$ symmetric tridiagonal Jacobi matrix $J_n$
  and its entrywise and symmetry/Hermitian API.
* `Polynomial.orthonormalMomentVec`: the moment vector
  $\Phi_n(x) = (p_0(x), \dots, p_{n-1}(x))^\top$.
-/

public section

open MeasureTheory
open scoped Polynomial

namespace Polynomial

/-! ### Three-term orthonormal polynomial systems -/

/-- A family of polynomials `p : ℕ → ℝ[X]` together with real sequences `α β : ℕ → ℝ` forms a
*three-term orthonormal polynomial system* on `[a, b]` for a finite Borel measure `μ` on `ℝ` if:
* `a < b`, `μ` is supported in `Set.Icc a b` (`μ (Set.Icc a b)ᶜ = 0`) with positive total mass
  `0 < μ.real (Set.Icc a b)`, and `0 < ∫ x, q.eval x ^ 2 ∂μ` for every nonzero `q : ℝ[X]`;
* each `p k` has degree `k` and positive leading coefficient;
* `∫ x, (p j).eval x * (p k).eval x ∂μ = δ_{j,k}` for all `j, k : ℕ`;
* `p 0 = C ((μ.real (Set.Icc a b)) ^ (-(1 / 2 : ℝ)))`;
* `0 < β k` for all `k ≥ 1`, `X * p 0 = C (α 0) * p 0 + C (β 1) * p 1`, and
  `X * p k = C (β k) * p (k - 1) + C (α k) * p k + C (β (k + 1)) * p (k + 1)` for all `k ≥ 1`. -/
def IsThreeTermOrthonormalSystem (a b : ℝ) (μ : Measure ℝ)
    (p : ℕ → ℝ[X]) (α β : ℕ → ℝ) : Prop :=
  a < b ∧
    μ (Set.Icc a b)ᶜ = 0 ∧
    0 < μ.real (Set.Icc a b) ∧
    (∀ q : ℝ[X], q ≠ 0 → 0 < ∫ x, q.eval x ^ 2 ∂μ) ∧
    (∀ k : ℕ, (p k).natDegree = k ∧ 0 < (p k).leadingCoeff) ∧
    (∀ j k : ℕ, ∫ x, (p j).eval x * (p k).eval x ∂μ = if j = k then 1 else 0) ∧
    p 0 = C ((μ.real (Set.Icc a b)) ^ (-(1 / 2 : ℝ))) ∧
    (∀ k : ℕ, 1 ≤ k → 0 < β k) ∧
    X * p 0 = C (α 0) * p 0 + C (β 1) * p 1 ∧
    (∀ k : ℕ, 1 ≤ k →
      X * p k = C (β k) * p (k - 1) + C (α k) * p k + C (β (k + 1)) * p (k + 1))

/-- Characterization of `Polynomial.IsThreeTermOrthonormalSystem` as its ten defining axioms. -/
@[simp, grind =]
theorem isThreeTermOrthonormalSystem_iff {a b : ℝ} {μ : Measure ℝ}
    {p : ℕ → ℝ[X]} {α β : ℕ → ℝ} :
    IsThreeTermOrthonormalSystem a b μ p α β ↔
      a < b ∧
        μ (Set.Icc a b)ᶜ = 0 ∧
        0 < μ.real (Set.Icc a b) ∧
        (∀ q : ℝ[X], q ≠ 0 → 0 < ∫ x, q.eval x ^ 2 ∂μ) ∧
        (∀ k : ℕ, (p k).natDegree = k ∧ 0 < (p k).leadingCoeff) ∧
        (∀ j k : ℕ, ∫ x, (p j).eval x * (p k).eval x ∂μ = if j = k then 1 else 0) ∧
        p 0 = C ((μ.real (Set.Icc a b)) ^ (-(1 / 2 : ℝ))) ∧
        (∀ k : ℕ, 1 ≤ k → 0 < β k) ∧
        X * p 0 = C (α 0) * p 0 + C (β 1) * p 1 ∧
        (∀ k : ℕ, 1 ≤ k →
          X * p k = C (β k) * p (k - 1) + C (α k) * p k + C (β (k + 1)) * p (k + 1)) := by
  rfl

namespace IsThreeTermOrthonormalSystem

section Basic

variable {a b : ℝ} {μ : Measure ℝ} {p : ℕ → ℝ[X]} {α β : ℕ → ℝ}
  (hs : IsThreeTermOrthonormalSystem a b μ p α β)

include hs

/-- The underlying interval `[a, b]` is nondegenerate (`a < b`). -/
theorem lt : a < b := hs.1

/-- Non-strict inequality `a ≤ b` on the support interval. -/
theorem le : a ≤ b := hs.lt.le

/-- The measure `μ` assigns zero mass to `(Set.Icc a b)ᶜ`. -/
theorem measure_compl_Icc : μ (Set.Icc a b)ᶜ = 0 := hs.2.1

/-- Almost every point with respect to `μ` belongs to `Set.Icc a b`. -/
theorem ae_mem_Icc : ∀ᵐ x ∂μ, x ∈ Set.Icc a b := by
  rw [ae_iff]
  exact hs.measure_compl_Icc

/-- Restricting `μ` to `Set.Icc a b` leaves `μ` unchanged. -/
theorem restrict_Icc_eq_self : μ.restrict (Set.Icc a b) = μ :=
  Measure.restrict_eq_self_of_ae_mem hs.ae_mem_Icc

/-- The total mass `μ.real (Set.Icc a b)` equals `μ.real Set.univ`. -/
theorem measureReal_Icc_eq_univ : μ.real (Set.Icc a b) = μ.real Set.univ := by
  have h : μ (Set.Icc a b) = μ Set.univ := by
    calc μ (Set.Icc a b)
        = (μ.restrict (Set.Icc a b)) Set.univ := (Measure.restrict_apply_univ _).symm
      _ = μ Set.univ := by rw [hs.restrict_Icc_eq_self]
  simp [Measure.real, h]

/-- The support interval has strictly positive `μ`-mass. -/
theorem measureReal_Icc_pos : 0 < μ.real (Set.Icc a b) := hs.2.2.1

/-- Every nonzero polynomial has strictly positive squared `L²(μ)` integral. -/
theorem integral_eval_sq_pos {q : ℝ[X]} (hq : q ≠ 0) : 0 < ∫ x, q.eval x ^ 2 ∂μ :=
  hs.2.2.2.1 q hq

/-- The `k`-th polynomial `p k` has `natDegree` equal to `k`. -/
theorem natDegree_eq (k : ℕ) : (p k).natDegree = k := (hs.2.2.2.2.1 k).1

/-- The `k`-th polynomial `p k` has strictly positive leading coefficient. -/
theorem leadingCoeff_pos (k : ℕ) : 0 < (p k).leadingCoeff := (hs.2.2.2.2.1 k).2

/-- Every polynomial `p k` in the system is nonzero. -/
theorem ne_zero (k : ℕ) : p k ≠ 0 :=
  leadingCoeff_ne_zero.mp (hs.leadingCoeff_pos k).ne'

/-- Exact degree `(p k).degree = k` for every `k : ℕ`. -/
theorem degree_eq (k : ℕ) : (p k).degree = k := by
  rw [degree_eq_natDegree (hs.ne_zero k), hs.natDegree_eq k]

/-- Kronecker-delta `L²(μ)` orthonormality of the sequence `p`. -/
theorem integral_eval_mul (j k : ℕ) :
    ∫ x, (p j).eval x * (p k).eval x ∂μ = if j = k then 1 else 0 :=
  hs.2.2.2.2.2.1 j k

/-- Normalization of the degree-zero polynomial `p 0`. -/
theorem zero_eq : p 0 = C ((μ.real (Set.Icc a b)) ^ (-(1 / 2 : ℝ))) :=
  hs.2.2.2.2.2.2.1

/-- Pointwise evaluation of `p 0`. -/
theorem eval_zero_poly (x : ℝ) :
    (p 0).eval x = (μ.real (Set.Icc a b)) ^ (-(1 / 2 : ℝ)) := by
  rw [hs.zero_eq, eval_C]

/-- Positivity of the subdiagonal and superdiagonal recurrence coefficients `β k` (`1 ≤ k`). -/
theorem beta_pos {k : ℕ} (hk : 1 ≤ k) : 0 < β k :=
  hs.2.2.2.2.2.2.2.1 k hk

/-- Base step `X * p 0 = C (α 0) * p 0 + C (β 1) * p 1` of the three-term recurrence. -/
theorem mul_X_zero : X * p 0 = C (α 0) * p 0 + C (β 1) * p 1 :=
  hs.2.2.2.2.2.2.2.2.1

/-- General step `X * p k = C (β k) * p (k - 1) + C (α k) * p k + C (β (k + 1)) * p (k + 1)`
for `1 ≤ k`. -/
theorem mul_X_of_one_le {k : ℕ} (hk : 1 ≤ k) :
    X * p k = C (β k) * p (k - 1) + C (α k) * p k + C (β (k + 1)) * p (k + 1) :=
  hs.2.2.2.2.2.2.2.2.2 k hk

end Basic

section FiniteMeasure

variable {a b : ℝ} {μ : Measure ℝ} [IsFiniteMeasure μ] {p : ℕ → ℝ[X]} {α β : ℕ → ℝ}

/-- Every continuous function `g : ℝ → ℝ` is integrable with respect to a finite measure `μ`
admitting a three-term orthonormal system on `[a, b]`. -/
theorem integrable_of_continuous (hs : IsThreeTermOrthonormalSystem a b μ p α β)
    {g : ℝ → ℝ} (hg : Continuous g) : Integrable g μ := by
  rw [← hs.restrict_Icc_eq_self]
  exact hg.integrableOn_Icc

end FiniteMeasure

end IsThreeTermOrthonormalSystem

/-! ### Non-vacuity witnesses (Chebyshev `T` system and negative witness) -/

private noncomputable def chebyshevSystemPoly : ℕ → ℝ[X]
  | 0 => C (Real.pi ^ (-(1 / 2 : ℝ)))
  | k + 1 => C (Real.sqrt (2 / Real.pi)) * Polynomial.Chebyshev.T ℝ ((k : ℤ) + 1)

private noncomputable def chebyshevSystemBeta : ℕ → ℝ
  | 0 => 0
  | 1 => 1 / Real.sqrt 2
  | _ + 2 => 1 / 2

private lemma pi_rpow_neg_half : Real.pi ^ (-(1 / 2 : ℝ)) = (Real.sqrt Real.pi)⁻¹ := by
  rw [Real.rpow_neg Real.pi_pos.le, ← Real.sqrt_eq_rpow]

private lemma measureReal_Icc_measureT :
    Polynomial.Chebyshev.measureT.real (Set.Icc (-1 : ℝ) 1) = Real.pi := by
  have hres :
      Polynomial.Chebyshev.measureT.restrict (Set.Icc (-1 : ℝ) 1) =
        Polynomial.Chebyshev.measureT :=
    Measure.restrict_eq_self_of_ae_mem TauCeti.ae_mem_Icc_measureT
  have hmeas :
      Polynomial.Chebyshev.measureT (Set.Icc (-1 : ℝ) 1) =
        Polynomial.Chebyshev.measureT Set.univ := by
    calc Polynomial.Chebyshev.measureT (Set.Icc (-1 : ℝ) 1)
        = (Polynomial.Chebyshev.measureT.restrict (Set.Icc (-1 : ℝ) 1)) Set.univ :=
          (Measure.restrict_apply_univ _).symm
      _ = Polynomial.Chebyshev.measureT Set.univ := by rw [hres]
  rw [Measure.real, hmeas, TauCeti.chebyshevMeasureT_univ, ENNReal.toReal_ofReal Real.pi_pos.le]

private lemma integral_eval_sq_pos_measureT {q : ℝ[X]} (hq : q ≠ 0) :
    0 < ∫ x, q.eval x ^ 2 ∂Polynomial.Chebyshev.measureT := by
  have hcont : Continuous fun x ↦ q.eval x ^ 2 := by fun_prop
  have hint : Integrable (fun x ↦ q.eval x ^ 2) Polynomial.Chebyshev.measureT :=
    Polynomial.Chebyshev.integrable_measureT hcont.continuousOn
  rw [integral_pos_iff_support_of_nonneg (fun x ↦ sq_nonneg _) hint]
  by_contra h0
  push Not at h0
  have hle : Polynomial.Chebyshev.measureT (Function.support fun x ↦ q.eval x ^ 2) = 0 :=
    nonpos_iff_eq_zero.mp h0
  have hv := TauCeti.volume_restrict_absolutelyContinuous_measureT hle
  rw [Measure.restrict_apply (measurableSet_support hcont.measurable)] at hv
  classical
  have hsub : Set.Ioc (-1 : ℝ) 1 \ (q.roots.toFinset : Set ℝ) ⊆
      Function.support (fun x ↦ q.eval x ^ 2) ∩ Set.Ioc (-1 : ℝ) 1 := by
    intro x ⟨hxIoc, hxr⟩
    refine ⟨?_, hxIoc⟩
    rw [Function.mem_support]
    intro hev
    have hroot : q.eval x = 0 := by nlinarith
    exact hxr (Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr ((mem_roots hq).mpr hroot)))
  have hvol0 : (volume : Measure ℝ) (q.roots.toFinset : Set ℝ) = 0 :=
    (Finset.finite_toSet _).measure_zero (volume : Measure ℝ)
  have hvol_pos : 0 < (volume : Measure ℝ) (Set.Ioc (-1 : ℝ) 1) := by simp
  have hdiff : (volume : Measure ℝ) (Set.Ioc (-1 : ℝ) 1 \ (q.roots.toFinset : Set ℝ)) =
      (volume : Measure ℝ) (Set.Ioc (-1 : ℝ) 1) := measure_sdiff_null hvol0
  have hmono := measure_mono (μ := (volume : Measure ℝ)) hsub
  rw [hv, hdiff] at hmono
  exact not_lt_of_ge hmono hvol_pos

private lemma chebyshevSystemPoly_eval_eq_normalized (k : ℕ) (x : ℝ) :
    (chebyshevSystemPoly k).eval x = TauCeti.normalizedChebyshevT k x := by
  cases k with
  | zero =>
    rw [TauCeti.normalizedChebyshevT_def, TauCeti.chebyshevTNormSq_zero]
    have h0 : chebyshevSystemPoly 0 = C (Real.pi ^ (-(1 / 2 : ℝ))) := rfl
    have hT0 : Polynomial.Chebyshev.T ℝ ((0 : ℕ) : ℤ) = 1 := Polynomial.Chebyshev.T_zero ℝ
    rw [h0, eval_C, hT0, eval_one, pi_rpow_neg_half, one_div]
  | succ k =>
    have hk : k + 1 ≠ 0 := Nat.succ_ne_zero k
    rw [TauCeti.normalizedChebyshevT_def, TauCeti.chebyshevTNormSq_of_ne_zero hk]
    dsimp [chebyshevSystemPoly]
    have hidx : ((k : ℤ) + 1) = ((k + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [hidx, eval_mul, eval_C, Real.sqrt_div Real.pi_pos.le, Real.sqrt_div zero_le_two]
    have h2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr zero_lt_two
    have hpi : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
    field_simp

/-- **Positive non-vacuity witness**: normalized Chebyshev polynomials of the first kind satisfy
`Polynomial.IsThreeTermOrthonormalSystem` on `[-1, 1]` with respect to
`Polynomial.Chebyshev.measureT`. -/
theorem exists_isThreeTermOrthonormalSystem_measureT :
    ∃ (p : ℕ → ℝ[X]) (α β : ℕ → ℝ),
      IsThreeTermOrthonormalSystem (-1) 1 Polynomial.Chebyshev.measureT p α β := by
  refine ⟨chebyshevSystemPoly, fun _ ↦ 0, chebyshevSystemBeta, ?_⟩
  refine ⟨by norm_num, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ae_iff.mp TauCeti.ae_mem_Icc_measureT
  · rw [measureReal_Icc_measureT]
    exact Real.pi_pos
  · exact fun q hq ↦ integral_eval_sq_pos_measureT hq
  · intro k
    cases k with
    | zero =>
      simp only [chebyshevSystemPoly, natDegree_C, leadingCoeff_C, true_and]
      exact Real.rpow_pos_of_pos Real.pi_pos _
    | succ k =>
      dsimp [chebyshevSystemPoly]
      have hc : Real.sqrt (2 / Real.pi) > 0 := by positivity
      have hidx : ((k : ℤ) + 1).natAbs = k + 1 := by omega
      rw [natDegree_C_mul hc.ne', Polynomial.Chebyshev.natDegree_T, hidx,
        leadingCoeff_mul, leadingCoeff_C, Polynomial.Chebyshev.leadingCoeff_T, hidx]
      exact ⟨rfl, by positivity⟩
  · intro j k
    simp_rw [chebyshevSystemPoly_eval_eq_normalized]
    exact TauCeti.integral_normalizedChebyshevT_mul_normalizedChebyshevT_measureT_eq_ite j k
  · simp [chebyshevSystemPoly, measureReal_Icc_measureT]
  · intro k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    cases m <;> dsimp [chebyshevSystemBeta] <;> positivity
  · dsimp [chebyshevSystemPoly, chebyshevSystemBeta]
    rw [Polynomial.Chebyshev.T_one, map_zero, zero_mul, zero_add, ← mul_assoc, ← C_mul]
    have h1 : (1 / Real.sqrt 2) * Real.sqrt (2 / Real.pi) = Real.pi ^ (-(1 / 2 : ℝ)) := by
      rw [pi_rpow_neg_half, Real.sqrt_div zero_le_two]
      have h2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr zero_lt_two
      have hpi : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
      field_simp
    rw [h1, mul_comm]
  · intro k hk
    refine eq_of_infinite_eval_eq _ _ (Set.infinite_univ.mono fun x _ ↦ ?_)
    simp only [Set.mem_ofPred]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    cases m with
    | zero =>
      dsimp [chebyshevSystemPoly, chebyshevSystemBeta]
      have h1 : (1 / Real.sqrt 2) * Real.pi ^ (-(1 / 2 : ℝ)) =
          (1 / 2 : ℝ) * Real.sqrt (2 / Real.pi) := by
        rw [pi_rpow_neg_half, Real.sqrt_div zero_le_two]
        have h2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr zero_lt_two
        have hpi : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
        field_simp
        rw [Real.sq_sqrt zero_le_two]
      rw [Polynomial.Chebyshev.T_one, Polynomial.Chebyshev.T_two]
      simp only [eval_mul, eval_add, eval_sub, eval_pow, eval_X, eval_C, eval_ofNat, eval_one]
      linear_combination -h1
    | succ m =>
      have hsub : m + 1 + 1 - 1 = m + 1 := by omega
      rw [hsub]
      dsimp [chebyshevSystemPoly, chebyshevSystemBeta]
      have hT := Polynomial.Chebyshev.T_add_two ℝ ((m : ℤ) + 1)
      have hidx : ((m : ℤ) + 1) + 2 = (m : ℤ) + 2 + 1 := by ring
      rw [hidx] at hT
      rw [hT]
      simp only [eval_mul, eval_add, eval_sub, eval_X, eval_C, eval_ofNat]
      ring

/-- **Negative non-vacuity witness**: the identically zero polynomial sequence never forms a
three-term orthonormal polynomial system on `[-1, 1]` for `Polynomial.Chebyshev.measureT`. -/
theorem not_isThreeTermOrthonormalSystem_zero (α β : ℕ → ℝ) :
    ¬ IsThreeTermOrthonormalSystem (-1) 1 Polynomial.Chebyshev.measureT (fun _ ↦ 0) α β := by
  intro hs
  have hpos := hs.leadingCoeff_pos 0
  simp at hpos

/-! ### Jacobi tridiagonal matrix and orthonormal moment vector -/

/-- The `n × n` symmetric tridiagonal Jacobi matrix `J_n` with main diagonal `α_0, …, α_{n-1}`
and off-diagonal `β_1, …, β_{n-1}`. -/
def jacobiMatrix (α β : ℕ → ℝ) (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun (j k : Fin n) ↦
    if (j : ℕ) = (k : ℕ) then α j
    else if (j : ℕ) + 1 = (k : ℕ) then β k
    else if (k : ℕ) + 1 = (j : ℕ) then β j
    else 0

/-- Definitional unfolding of `Polynomial.jacobiMatrix`. -/
theorem jacobiMatrix_def (α β : ℕ → ℝ) (n : ℕ) :
    jacobiMatrix α β n =
      Matrix.of fun (j k : Fin n) ↦
        if (j : ℕ) = (k : ℕ) then α j
        else if (j : ℕ) + 1 = (k : ℕ) then β k
        else if (k : ℕ) + 1 = (j : ℕ) then β j
        else 0 := by
  rfl

/-- Entrywise formula for `Polynomial.jacobiMatrix`. -/
theorem jacobiMatrix_apply (α β : ℕ → ℝ) {n : ℕ} (j k : Fin n) :
    jacobiMatrix α β n j k =
      if (j : ℕ) = (k : ℕ) then α j
      else if (j : ℕ) + 1 = (k : ℕ) then β k
      else if (k : ℕ) + 1 = (j : ℕ) then β j
      else 0 := by
  rfl

/-- Diagonal entries `(J_n)_{k,k}` of `Polynomial.jacobiMatrix` equal `α k`. -/
@[simp, grind =]
theorem jacobiMatrix_apply_diag (α β : ℕ → ℝ) {n : ℕ} (k : Fin n) :
    jacobiMatrix α β n k k = α k := by
  simp [jacobiMatrix_apply]

/-- Superdiagonal entries `(J_n)_{j,j+1}` of `Polynomial.jacobiMatrix` equal `β (j + 1)`. -/
@[simp, grind =]
theorem jacobiMatrix_apply_succ_right (α β : ℕ → ℝ) {n : ℕ} {j k : Fin n}
    (hjk : (j : ℕ) + 1 = (k : ℕ)) :
    jacobiMatrix α β n j k = β k := by
  rw [jacobiMatrix_apply, ite_eq_right (by omega), ite_eq_left hjk]

/-- Subdiagonal entries `(J_n)_{k+1,k}` of `Polynomial.jacobiMatrix` equal `β (k + 1)`. -/
@[simp, grind =]
theorem jacobiMatrix_apply_succ_left (α β : ℕ → ℝ) {n : ℕ} {j k : Fin n}
    (hkj : (k : ℕ) + 1 = (j : ℕ)) :
    jacobiMatrix α β n j k = β j := by
  rw [jacobiMatrix_apply, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hkj]

/-- Entries of `Polynomial.jacobiMatrix` outside the tridiagonal band vanish. -/
@[simp, grind =]
theorem jacobiMatrix_apply_eq_zero (α β : ℕ → ℝ) {n : ℕ} {j k : Fin n}
    (hne : (j : ℕ) ≠ (k : ℕ)) (h1 : (j : ℕ) + 1 ≠ (k : ℕ)) (h2 : (k : ℕ) + 1 ≠ (j : ℕ)) :
    jacobiMatrix α β n j k = 0 := by
  rw [jacobiMatrix_apply, ite_eq_right hne, ite_eq_right h1, ite_eq_right h2]

/-- The Jacobi tridiagonal matrix is symmetric (`Matrix.IsSymm`). -/
theorem jacobiMatrix_isSymm (α β : ℕ → ℝ) (n : ℕ) :
    (jacobiMatrix α β n).IsSymm := by
  ext j k
  simp only [Matrix.transpose_apply, jacobiMatrix_apply]
  by_cases h0 : (k : ℕ) = (j : ℕ)
  · have hjk : j = k := Fin.ext h0.symm
    subst hjk
    simp
  · have h0' : (j : ℕ) ≠ (k : ℕ) := Ne.symm h0
    rw [ite_eq_right h0, ite_eq_right h0']
    by_cases h1 : (k : ℕ) + 1 = (j : ℕ)
    · rw [ite_eq_left h1, ite_eq_right (by omega), ite_eq_left h1]
    · rw [ite_eq_right h1]
      by_cases h2 : (j : ℕ) + 1 = (k : ℕ)
      · rw [ite_eq_left h2, ite_eq_left h2]
      · rw [ite_eq_right h2, ite_eq_right h1, ite_eq_right h2]

/-- Over `ℝ`, the Jacobi tridiagonal matrix is Hermitian (`Matrix.IsHermitian`). -/
theorem jacobiMatrix_isHermitian (α β : ℕ → ℝ) (n : ℕ) :
    (jacobiMatrix α β n).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact jacobiMatrix_isSymm α β n

/-- The moment vector `Φ_n(x) = (p_0(x), p_1(x), …, p_{n-1}(x))ᵀ ∈ ℝ^n` associated with a
polynomial family `p : ℕ → ℝ[X]`. -/
def orthonormalMomentVec (p : ℕ → ℝ[X]) (n : ℕ) (x : ℝ) : Fin n → ℝ :=
  fun (k : Fin n) ↦ (p k).eval x

/-- Definitional unfolding of `Polynomial.orthonormalMomentVec`. -/
theorem orthonormalMomentVec_def (p : ℕ → ℝ[X]) (n : ℕ) (x : ℝ) :
    orthonormalMomentVec p n x = fun (k : Fin n) ↦ (p k).eval x := by
  rfl

/-- Componentwise evaluation of `Polynomial.orthonormalMomentVec`. -/
@[simp, grind =]
theorem orthonormalMomentVec_apply (p : ℕ → ℝ[X]) {n : ℕ} (x : ℝ) (k : Fin n) :
    orthonormalMomentVec p n x k = (p k).eval x := by
  rfl

end Polynomial

end
