module

public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import PaperLib.Combinatorics.SpectralGraph.GarlandLocalization

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic

public section

namespace PaperLib.Combinatorics.SpectralGraph.AlevLauExpansion

open scoped BigOperators Matrix

/-!
# Oppenheim's Trickle-Down Spectral Expansion Theorem

This module develops spectral bounds for higher-order random walks on finite weighted pure
`d`-dimensional simplicial complexes, the symmetrized transition matrix of the non-lazy upper walk,
Garland's quadratic-form upper-walk inequality, and Oppenheim's single-step and iterated
trickle-down theorems.

## Main definitions

* `WeightedPureComplex.HasSpectralBound`: variational spectral bound `λ₂(M) ≤ γ` on mean-zero
  functions.
* `WeightedPureComplex.symmUpperWalkMatrix`: symmetrized transition matrix
  `D^{1/2} N_r D^{-1/2}` of the non-lazy upper walk `N_r`.

## Main results

* `WeightedPureComplex.garland_upperWalk_bound`: local-to-global quadratic form bound for `N_r`.
* `oppenheim_trickle_down`: Oppenheim's single-step trickle-down theorem `γ ↦ γ / (1 - γ)`.
* `oppenheim_trickle_down_iterated`: iterated trickle-down descent across all codimensions.

## References

* I. Oppenheim, *Local spectral expansion approach to high dimensional expanders Part I: Descent
  of spectral gaps*, Discrete Comput. Geom. 59 (2018), no. 2, 293–330.
* V. L. Alev and L. C. Lau, *Improved analysis of higher order random walks and applications*,
  STOC 2020, 1198–1211.
-/

section SpectralBounds

variable {V : Type*} [DecidableEq V] {d : ℕ}

/-- Variational spectral bound `λ₂(M) ≤ γ` for a self-adjoint Markov operator `M` on `r`-faces:
`⟨f, M f⟩_r ≤ γ ‖f‖_r²` for all mean-zero functions `f`. -/
@[expose]
def WeightedPureComplex.HasSpectralBound (X : WeightedPureComplex V d) (r : ℕ)
    (M : (Finset V → ℝ) → (Finset V → ℝ)) (γ : ℝ) : Prop :=
  ∀ f : Finset V → ℝ, X.expect r f = 0 → X.inner r f (M f) ≤ γ * X.normSq r f

lemma WeightedPureComplex.HasSpectralBound.mono (X : WeightedPureComplex V d) {r : ℕ}
    {M : (Finset V → ℝ) → (Finset V → ℝ)} {γ₁ γ₂ : ℝ}
    (h : X.HasSpectralBound r M γ₁) (hle : γ₁ ≤ γ₂) :
    X.HasSpectralBound r M γ₂ := by
  intro f hf
  exact (h f hf).trans (mul_le_mul_of_nonneg_right hle (X.normSq_nonneg r f))

/-- Equivalent uncentered quadratic-form characterization of `λ₂(M) ≤ γ` for linear,
`π_r`-self-adjoint Markov operators `M`. -/
lemma WeightedPureComplex.hasSpectralBound_iff_uncentered (X : WeightedPureComplex V d)
    {r : ℕ} (hrd : r ≤ d + 1) {M : (Finset V → ℝ) → (Finset V → ℝ)} {γ : ℝ}
    (hsub : ∀ (f : Finset V → ℝ) (c : ℝ) (τ : Finset V), τ ∈ X.faces r →
      M (fun σ => f σ - c) τ = M f τ - c)
    (hsym : ∀ f g, X.inner r f (M g) = X.inner r (M f) g)
    (hone : ∀ τ ∈ X.faces r, M (fun _ => 1) τ = 1) :
    X.HasSpectralBound r M γ ↔
      ∀ f : Finset V → ℝ,
        X.inner r f (M f) ≤ γ * X.normSq r f + (1 - γ) * (X.expect r f) ^ 2 := by
  constructor
  · intro h f
    set c := X.expect r f
    let f₀ : Finset V → ℝ := fun τ => f τ - c
    have hf0_exp : X.expect r f₀ = 0 := by
      simp only [WeightedPureComplex.expect_eq_sum, f₀, mul_sub, Finset.sum_sub_distrib,
        ← Finset.sum_mul, X.sum_prob hrd, one_mul]
      rw [← WeightedPureComplex.expect_eq_sum]
      ring
    have hnorm : X.normSq r f₀ = X.normSq r f - c ^ 2 := by
      rw [← X.variance_eq_normSq_sub hrd f, WeightedPureComplex.variance_eq_sub_sq]
    have hexp_Mf : X.expect r (M f) = c := by
      have h1 : X.expect r (M f) = X.inner r (fun _ => 1) (M f) := by
        simp [WeightedPureComplex.expect_eq_sum, WeightedPureComplex.inner_eq_sum]
      rw [h1, hsym]
      simp only [WeightedPureComplex.inner_eq_sum, c, WeightedPureComplex.expect_eq_sum]
      refine Finset.sum_congr rfl fun τ hτ => ?_
      rw [hone τ hτ, mul_one]
    have hinner : X.inner r f₀ (M f₀) = X.inner r f (M f) - c ^ 2 := by
      have hcongr : X.inner r f₀ (M f₀) =
          ∑ τ ∈ X.faces r, (X.prob r τ * f τ * M f τ - c * (X.prob r τ * M f τ) -
            c * (X.prob r τ * f τ) + c ^ 2 * X.prob r τ) := by
        simp only [WeightedPureComplex.inner_eq_sum, f₀]
        refine Finset.sum_congr rfl fun τ hτ => ?_
        rw [hsub f c τ hτ]
        ring
      rw [hcongr, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, X.sum_prob hrd,
        ← WeightedPureComplex.inner_eq_sum, ← WeightedPureComplex.expect_eq_sum,
        ← WeightedPureComplex.expect_eq_sum, hexp_Mf]
      ring
    have hle := h f₀ hf0_exp
    rw [hinner, hnorm] at hle
    linarith
  · intro h f hf
    have hle := h f
    rw [hf] at hle
    linarith

/-- Equivalent Poincaré / spectral-gap characterization of `λ₂(M) ≤ γ`:
`(1 - γ) Var_r(f) ≤ ℰ_r(M, f)` for all `f`. -/
lemma WeightedPureComplex.hasSpectralBound_iff_dirichlet (X : WeightedPureComplex V d)
    {r : ℕ} (hrd : r ≤ d + 1) {M : (Finset V → ℝ) → (Finset V → ℝ)} {γ : ℝ}
    (hsub : ∀ (f : Finset V → ℝ) (c : ℝ) (τ : Finset V), τ ∈ X.faces r →
      M (fun σ => f σ - c) τ = M f τ - c)
    (hsym : ∀ f g, X.inner r f (M g) = X.inner r (M f) g)
    (hone : ∀ τ ∈ X.faces r, M (fun _ => 1) τ = 1) :
    X.HasSpectralBound r M γ ↔
      ∀ f : Finset V → ℝ, (1 - γ) * X.variance r f ≤ X.dirichlet r M f := by
  rw [X.hasSpectralBound_iff_uncentered hrd hsub hsym hone]
  constructor <;> intro h f <;> have hf := h f <;>
    simp only [WeightedPureComplex.variance_eq_sub_sq,
      WeightedPureComplex.dirichlet_eq_sub] at hf ⊢ <;> linarith

/-- The symmetrized transition matrix `D^{1/2} N_r D^{-1/2}` of the non-lazy upper walk `N_r`
on `X.faces r`. -/
noncomputable def WeightedPureComplex.symmUpperWalkMatrix (X : WeightedPureComplex V d)
    (r : ℕ) : Matrix (X.faces r) (X.faces r) ℝ :=
  Matrix.of fun τ τ' =>
    (1 / ((r : ℝ) * ((r + 1 : ℕ) : ℝ) * Real.sqrt (X.prob r τ.1 * X.prob r τ'.1))) *
      ∑ η ∈ X.faces (r + 1) with τ.1 ⊆ η ∧ τ'.1 ⊆ η ∧ τ'.1 ≠ τ.1, X.prob (r + 1) η

lemma WeightedPureComplex.symmUpperWalkMatrix_isHermitian (X : WeightedPureComplex V d)
    (r : ℕ) : (X.symmUpperWalkMatrix r).IsHermitian := by
  ext τ τ'
  simp only [Matrix.conjTranspose_apply, star_trivial, WeightedPureComplex.symmUpperWalkMatrix,
    Matrix.of_apply]
  congr 1
  · rw [mul_comm (X.prob r τ'.1) (X.prob r τ.1)]
  · refine Finset.sum_congr ?_ fun _ _ => rfl
    ext η
    simp only [Finset.mem_filter]
    exact ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨h1, h3, h2, h4.symm⟩,
      fun ⟨h1, h2, h3, h4⟩ => ⟨h1, h3, h2, h4.symm⟩⟩

/-- Action of `symmUpperWalkMatrix r` on a vector `x : X.faces r → ℝ` corresponds to the action
of `upperWalkOp r` on `f τ = x τ / √(π_r(τ))`. -/
lemma WeightedPureComplex.symmUpperWalkMatrix_mulVec_apply (X : WeightedPureComplex V d)
    {r : ℕ} (hr1 : 1 ≤ r) (hrd : r ≤ d) (x : X.faces r → ℝ) (τ : X.faces r) :
    (X.symmUpperWalkMatrix r *ᵥ x) τ =
      Real.sqrt (X.prob r τ.1) *
        X.upperWalkOp r (fun σ => if h : σ ∈ X.faces r then
          x ⟨σ, h⟩ / Real.sqrt (X.prob r σ) else 0) τ.1 := by
  set f : Finset V → ℝ := fun σ =>
    if h : σ ∈ X.faces r then x ⟨σ, h⟩ / Real.sqrt (X.prob r σ) else 0
  have hτp : 0 < X.prob r τ.1 := X.prob_pos (by omega) τ.2
  have hτsp : Real.sqrt (X.prob r τ.1) ≠ 0 := (Real.sqrt_pos.mpr hτp).ne'
  simp only [Matrix.mulVec, dotProduct, WeightedPureComplex.symmUpperWalkMatrix, Matrix.of_apply,
    WeightedPureComplex.upperWalkOp_apply]
  have hlhs :
      (∑ τ' : X.faces r,
        1 / ((r : ℝ) * ((r + 1 : ℕ) : ℝ) * Real.sqrt (X.prob r τ.1 * X.prob r τ'.1)) *
          (∑ η ∈ X.faces (r + 1) with τ.1 ⊆ η ∧ τ'.1 ⊆ η ∧ τ'.1 ≠ τ.1, X.prob (r + 1) η) * x τ') =
      (1 / ((r : ℝ) * ((r + 1 : ℕ) : ℝ) * Real.sqrt (X.prob r τ.1))) *
        ∑ σ ∈ X.faces r,
          ∑ η ∈ X.faces (r + 1) with τ.1 ⊆ η ∧ σ ⊆ η ∧ σ ≠ τ.1, X.prob (r + 1) η * f σ := by
    rw [Finset.mul_sum, ← Finset.sum_coe_sort (X.faces r)]
    refine Finset.sum_congr rfl fun τ' _ => ?_
    have hf : f τ'.1 = x τ' / Real.sqrt (X.prob r τ'.1) := by simp [f, τ'.2]
    rw [Real.sqrt_mul hτp.le, hf, ← Finset.sum_mul]
    ring
  have hswap :
      (∑ σ ∈ X.faces r,
        ∑ η ∈ X.faces (r + 1) with τ.1 ⊆ η ∧ σ ⊆ η ∧ σ ≠ τ.1, X.prob (r + 1) η * f σ) =
      ∑ η ∈ X.faces (r + 1) with τ.1 ⊆ η,
        X.prob (r + 1) η * ∑ σ ∈ X.faces r with σ ⊆ η ∧ σ ≠ τ.1, f σ := by
    calc
      (∑ σ ∈ X.faces r,
          ∑ η ∈ X.faces (r + 1) with τ.1 ⊆ η ∧ σ ⊆ η ∧ σ ≠ τ.1, X.prob (r + 1) η * f σ)
        = ∑ σ ∈ X.faces r,
            ∑ η ∈ X.faces (r + 1) with τ.1 ⊆ η,
              if σ ⊆ η ∧ σ ≠ τ.1 then X.prob (r + 1) η * f σ else 0 := by
          refine Finset.sum_congr rfl fun σ _ => ?_
          rw [Finset.sum_filter, Finset.sum_filter]
          refine Finset.sum_congr rfl fun η _ => ?_
          by_cases h1 : τ.1 ⊆ η <;> by_cases h2 : σ ⊆ η ∧ σ ≠ τ.1 <;> simp [h1, h2]
      _ = ∑ η ∈ X.faces (r + 1) with τ.1 ⊆ η,
            ∑ σ ∈ X.faces r,
              if σ ⊆ η ∧ σ ≠ τ.1 then X.prob (r + 1) η * f σ else 0 := Finset.sum_comm
      _ = ∑ η ∈ X.faces (r + 1) with τ.1 ⊆ η,
            X.prob (r + 1) η * ∑ σ ∈ X.faces r with σ ⊆ η ∧ σ ≠ τ.1, f σ := by
          refine Finset.sum_congr rfl fun η _ => ?_
          rw [Finset.mul_sum, Finset.sum_filter]
  rw [hlhs, hswap]
  field_simp [hτsp, hτp.ne']
  rw [Real.sq_sqrt hτp.le]
  ring

/-- The stationary square-root probability vector `u τ = √(π_r(τ))` is a unit `1`-eigenvector
of `symmUpperWalkMatrix r`. -/
lemma WeightedPureComplex.symmUpperWalkMatrix_mulVec_sqrtProb (X : WeightedPureComplex V d)
    {r : ℕ} (hr1 : 1 ≤ r) (hrd : r ≤ d) :
    X.symmUpperWalkMatrix r *ᵥ (fun τ : X.faces r => Real.sqrt (X.prob r τ.1)) =
      (fun τ : X.faces r => Real.sqrt (X.prob r τ.1)) ∧
    dotProduct (fun τ : X.faces r => Real.sqrt (X.prob r τ.1))
      (fun τ : X.faces r => Real.sqrt (X.prob r τ.1)) = 1 := by
  let u : X.faces r → ℝ := fun τ => Real.sqrt (X.prob r τ.1)
  change X.symmUpperWalkMatrix r *ᵥ u = u ∧ dotProduct u u = 1
  constructor
  · ext τ
    rw [X.symmUpperWalkMatrix_mulVec_apply hr1 hrd]
    have hfun : (fun σ => if h : σ ∈ X.faces r then
        u ⟨σ, h⟩ / Real.sqrt (X.prob r σ) else 0) =
        (fun σ => if σ ∈ X.faces r then (1 : ℝ) else 0) := by
      funext σ
      split_ifs with h
      · exact div_self (ne_of_gt (Real.sqrt_pos.mpr (X.prob_pos (by omega) h)))
      · rfl
    rw [hfun]
    have h1 : X.upperWalkOp r (fun σ => if σ ∈ X.faces r then (1 : ℝ) else 0) τ.1 =
        X.upperWalkOp r (fun _ => 1) τ.1 := by
      simp only [WeightedPureComplex.upperWalkOp_apply]
      congr 1
      refine Finset.sum_congr rfl fun σ _ => ?_
      simp
    rw [h1]
    simp [u, X.upperWalkOp_const, hr1, hrd, τ.2]
  · simp only [u, dotProduct]
    have h : ∑ τ : X.faces r, Real.sqrt (X.prob r τ.1) * Real.sqrt (X.prob r τ.1) =
        ∑ τ ∈ X.faces r, X.prob r τ := by
      rw [← Finset.sum_coe_sort (X.faces r) (fun τ => X.prob r τ)]
      refine Finset.sum_congr rfl fun τ _ => ?_
      exact Real.mul_self_sqrt (X.prob_nonneg r τ.1)
    rw [h, X.sum_prob (by omega)]

/-- Existence of a mean-zero eigenfunction of `N_r` attaining the tight spectral bound `λ₂(N_r)`,
proved via the spectral theorem for the symmetrized matrix `symmUpperWalkMatrix r`. -/
lemma WeightedPureComplex.exists_max_eigenfunction_upperWalk (X : WeightedPureComplex V d)
    {r : ℕ} (hr1 : 1 ≤ r) (hrd : r ≤ d) :
    ∃ (f : Finset V → ℝ) (lam : ℝ),
      X.expect r f = 0 ∧
      0 < X.normSq r f ∧
      (∀ τ ∈ X.faces r, X.upperWalkOp r f τ = lam * f τ) ∧
      X.HasSpectralBound r (X.upperWalkOp r) lam := by
  set A : Matrix (X.faces r) (X.faces r) ℝ := X.symmUpperWalkMatrix r
  set u : X.faces r → ℝ := fun τ => Real.sqrt (X.prob r τ.1)
  set C : Matrix (X.faces r) (X.faces r) ℝ := A - (3 : ℝ) • Matrix.vecMulVec u u
  have hA : A.IsHermitian := X.symmUpperWalkMatrix_isHermitian r
  have hC : C.IsHermitian := by
    ext τ τ'
    simp only [C, Matrix.conjTranspose_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.vecMulVec_apply, star_trivial, smul_eq_mul]
    have hAij : A τ' τ = A τ τ' := by
      have := congr_fun (congr_fun hA τ) τ'
      simpa only [Matrix.conjTranspose_apply, star_trivial] using this
    rw [hAij, mul_comm (u τ') (u τ)]
  obtain ⟨hu_eig, hu_norm⟩ := X.symmUpperWalkMatrix_mulVec_sqrtProb hr1 hrd
  have hC_mulVec : ∀ x : X.faces r → ℝ, C *ᵥ x = A *ᵥ x - (3 * dotProduct u x) • u := by
    intro x
    change (A - (3 : ℝ) • Matrix.vecMulVec u u) *ᵥ x = A *ᵥ x - (3 * dotProduct u x) • u
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec]
    ext τ
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
      Matrix.vecMulVec_apply]
    have hsum : ∑ τ' : X.faces r, u τ * u τ' * x τ' = u τ * ∑ τ' : X.faces r, u τ' * x τ' := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun τ' _ => by ring
    rw [hsum]
    ring
  have hCu : C *ᵥ u = (-2 : ℝ) • u := by
    rw [hC_mulVec u, hu_eig, hu_norm]
    ext τ
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hC_symm : ∀ x y : X.faces r → ℝ, dotProduct x (C *ᵥ y) = dotProduct (C *ᵥ x) y := by
    intro x y
    simp only [dotProduct, Matrix.mulVec]
    calc
      ∑ τ : X.faces r, x τ * ∑ τ' : X.faces r, C τ τ' * y τ'
        = ∑ τ : X.faces r, ∑ τ' : X.faces r, x τ * C τ τ' * y τ' := by
          refine Finset.sum_congr rfl fun τ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun τ' _ => by ring
      _ = ∑ τ' : X.faces r, ∑ τ : X.faces r, x τ * C τ τ' * y τ' := Finset.sum_comm
      _ = ∑ τ' : X.faces r, (∑ τ : X.faces r, C τ' τ * x τ) * y τ' := by
          refine Finset.sum_congr rfl fun τ' _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun τ _ => ?_
          have hCij : C τ' τ = C τ τ' := by
            have := congr_fun (congr_fun hC τ) τ'
            simpa only [Matrix.conjTranspose_apply, star_trivial] using this
          rw [hCij]
          ring
  have hcard : 2 ≤ (X.faces r).card := X.card_faces_ge_two hr1 hrd
  have hne : (Finset.univ : Finset (X.faces r)).Nonempty := by
    obtain ⟨τ, hτ⟩ := X.faces_nonempty (r := r) (by omega)
    exact ⟨⟨τ, hτ⟩, Finset.mem_univ _⟩
  obtain ⟨i₀, _, hi₀_max⟩ := Finset.exists_max_image Finset.univ hC.eigenvalues hne
  set lam : ℝ := hC.eigenvalues i₀
  set b := hC.eigenvectorBasis
  set v : X.faces r → ℝ := ⇑(b i₀)
  have hCv : C *ᵥ v = lam • v := hC.mulVec_eigenvectorBasis i₀
  have hC_trace : C.trace = -3 := by
    rw [Matrix.trace]
    have hdiag : ∀ τ : X.faces r, C τ τ = -3 * X.prob r τ.1 := by
      intro τ
      have hA_diag : A τ τ = 0 := by
        simp [A, WeightedPureComplex.symmUpperWalkMatrix]
      simp only [C, Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
        smul_eq_mul, hA_diag, u, zero_sub]
      rw [Real.mul_self_sqrt (X.prob_nonneg r τ.1)]
      ring
    simp only [Matrix.diag_apply, hdiag, ← Finset.mul_sum]
    have hsum_prob : ∑ τ : X.faces r, X.prob r τ.1 = 1 := by
      rw [Finset.sum_coe_sort (X.faces r) (fun τ => X.prob r τ)]
      exact X.sum_prob (by omega)
    rw [hsum_prob, mul_one]
  have hlam_gt : -2 < lam := by
    have htr : C.trace = ∑ i : X.faces r, hC.eigenvalues i := by
      simpa using hC.trace_eq_sum_eigenvalues
    have hsum_le : ∑ i : X.faces r, hC.eigenvalues i ≤ ((X.faces r).card : ℝ) * lam := by
      calc ∑ i : X.faces r, hC.eigenvalues i
          ≤ ∑ _i : X.faces r, lam := Finset.sum_le_sum fun i _ => hi₀_max i (Finset.mem_univ i)
        _ = (Finset.univ : Finset (X.faces r)).card * lam := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ = ((X.faces r).card : ℝ) * lam := by
            rw [Finset.card_univ, Fintype.card_coe]
    have hcard_real : (2 : ℝ) ≤ ((X.faces r).card : ℝ) := by exact_mod_cast hcard
    nlinarith
  have hvu : dotProduct u v = 0 := by
    have h1 : lam * dotProduct u v = (-2 : ℝ) * dotProduct u v := by
      calc lam * dotProduct u v
          = dotProduct u (lam • v) := by rw [dotProduct_smul, smul_eq_mul]
        _ = dotProduct u (C *ᵥ v) := by rw [hCv]
        _ = dotProduct (C *ᵥ u) v := hC_symm u v
        _ = dotProduct ((-2 : ℝ) • u) v := by rw [hCu]
        _ = (-2 : ℝ) * dotProduct u v := by rw [smul_dotProduct, smul_eq_mul]
    nlinarith
  have hAv : A *ᵥ v = lam • v := by
    have h := hC_mulVec v
    rw [hCv, hvu, mul_zero, zero_smul, sub_zero] at h
    exact h.symm
  have hb_orth : ∀ i j : X.faces r, dotProduct ⇑(b i) ⇑(b j) = if i = j then 1 else 0 := by
    intro i j
    have h_inner : Inner.inner ℝ (b i) (b j) = dotProduct ⇑(b i) ⇑(b j) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct_comm]
    rw [← h_inner]
    by_cases hij : i = j
    · subst hij
      simp [b.orthonormal.1 i]
    · simp [hij, b.orthonormal.2 hij]
  have hvv : dotProduct v v = 1 := by
    simpa [v] using hb_orth i₀ i₀
  have hrayleigh : ∀ x : X.faces r → ℝ, dotProduct x (C *ᵥ x) ≤ lam * dotProduct x x := by
    intro x
    let xE : EuclideanSpace ℝ (X.faces r) := WithLp.toLp 2 x
    let c : X.faces r → ℝ := fun i => Inner.inner ℝ (b i) xE
    have hx_eq : x = ∑ i : X.faces r, c i • (⇑(b i) : X.faces r → ℝ) := by
      have hrepr : ∑ i : X.faces r, c i • b i = xE := b.sum_repr' xE
      ext τ
      have := congr_arg (fun y : EuclideanSpace ℝ (X.faces r) => y.ofLp τ) hrepr
      simpa [xE, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using this.symm
    have hCx_eq : C *ᵥ x = ∑ i : X.faces r, (c i * hC.eigenvalues i) • (⇑(b i) : X.faces r → ℝ)
        := by
      conv_lhs => rw [hx_eq]
      rw [Matrix.mulVec_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.mulVec_smul, hC.mulVec_eigenvectorBasis i, smul_smul]
    have hxx : dotProduct x x = ∑ i : X.faces r, (c i) ^ 2 := by
      conv_lhs => rw [hx_eq]
      rw [sum_dotProduct]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_dotProduct, dotProduct_sum]
      simp only [dotProduct_smul, smul_eq_mul, hb_orth, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      ring
    have hxCx : dotProduct x (C *ᵥ x) = ∑ i : X.faces r, (c i) ^ 2 * hC.eigenvalues i := by
      conv_lhs => rw [hCx_eq, hx_eq]
      rw [sum_dotProduct]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_dotProduct, dotProduct_sum]
      simp only [dotProduct_smul, smul_eq_mul, hb_orth, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      ring
    rw [hxCx, hxx, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hle : hC.eigenvalues i ≤ lam := hi₀_max i (Finset.mem_univ i)
    nlinarith [sq_nonneg (c i)]
  let f : Finset V → ℝ := fun τ =>
    if h : τ ∈ X.faces r then v ⟨τ, h⟩ / Real.sqrt (X.prob r τ) else 0
  refine ⟨f, lam, ?_, ?_, ?_, ?_⟩
  · simp only [WeightedPureComplex.expect_eq_sum]
    have hsum : ∑ τ ∈ X.faces r, X.prob r τ * f τ = dotProduct u v := by
      rw [← Finset.sum_coe_sort (X.faces r) (fun τ => X.prob r τ * f τ)]
      simp only [dotProduct, u]
      refine Finset.sum_congr rfl fun τ _ => ?_
      have hp : 0 < X.prob r τ.1 := X.prob_pos (by omega) τ.2
      have hsp : Real.sqrt (X.prob r τ.1) ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
      simp only [f, τ.2, ↓reduceDIte]
      field_simp [hsp]
      rw [Real.sq_sqrt hp.le]
      ring
    rw [hsum, hvu]
  · simp only [WeightedPureComplex.normSq_eq_inner, WeightedPureComplex.inner_eq_sum]
    have hsum : ∑ τ ∈ X.faces r, X.prob r τ * f τ * f τ = dotProduct v v := by
      rw [← Finset.sum_coe_sort (X.faces r) (fun τ => X.prob r τ * f τ * f τ)]
      simp only [dotProduct]
      refine Finset.sum_congr rfl fun τ _ => ?_
      have hp : 0 < X.prob r τ.1 := X.prob_pos (by omega) τ.2
      have hsp : Real.sqrt (X.prob r τ.1) ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
      simp only [f, τ.2, ↓reduceDIte]
      field_simp [hsp]
      rw [Real.sq_sqrt hp.le]
      ring
    rw [hsum, hvv]
    norm_num
  · intro τ hτ
    have hp : 0 < X.prob r τ := X.prob_pos (by omega) hτ
    have hsp : Real.sqrt (X.prob r τ) ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
    have hmul := X.symmUpperWalkMatrix_mulVec_apply hr1 hrd v ⟨τ, hτ⟩
    have hAv_τ : (A *ᵥ v) ⟨τ, hτ⟩ = lam * v ⟨τ, hτ⟩ := by
      have := congr_fun hAv ⟨τ, hτ⟩
      simpa only [Pi.smul_apply, smul_eq_mul] using this
    rw [hAv_τ] at hmul
    have hfτ : f τ = v ⟨τ, hτ⟩ / Real.sqrt (X.prob r τ) := by simp [f, hτ]
    rw [hfτ]
    field_simp [hsp]
    linarith
  · intro g hg
    let x : X.faces r → ℝ := fun τ => Real.sqrt (X.prob r τ.1) * g τ.1
    have hux : dotProduct u x = 0 := by
      simp only [dotProduct, u, x]
      have hsum : ∑ τ : X.faces r, Real.sqrt (X.prob r τ.1) * (Real.sqrt (X.prob r τ.1) * g τ.1) =
          X.expect r g := by
        simp only [WeightedPureComplex.expect_eq_sum]
        rw [← Finset.sum_coe_sort (X.faces r) (fun τ => X.prob r τ * g τ)]
        refine Finset.sum_congr rfl fun τ _ => ?_
        rw [← mul_assoc, Real.mul_self_sqrt (X.prob_nonneg r τ.1)]
      rw [hsum, hg]
    have hxx : dotProduct x x = X.normSq r g := by
      simp only [dotProduct, x, WeightedPureComplex.normSq_eq_inner,
        WeightedPureComplex.inner_eq_sum]
      rw [← Finset.sum_coe_sort (X.faces r) (fun τ => X.prob r τ * g τ * g τ)]
      refine Finset.sum_congr rfl fun τ _ => ?_
      have hsq : Real.sqrt (X.prob r τ.1) * Real.sqrt (X.prob r τ.1) = X.prob r τ.1 :=
        Real.mul_self_sqrt (X.prob_nonneg r τ.1)
      calc
        Real.sqrt (X.prob r τ.1) * g τ.1 * (Real.sqrt (X.prob r τ.1) * g τ.1)
            = (Real.sqrt (X.prob r τ.1) * Real.sqrt (X.prob r τ.1)) * g τ.1 * g τ.1 := by ring
        _ = X.prob r τ.1 * g τ.1 * g τ.1 := by rw [hsq]
    have hxCx : dotProduct x (C *ᵥ x) = X.inner r g (X.upperWalkOp r g) := by
      rw [hC_mulVec x, hux, mul_zero, zero_smul, sub_zero]
      simp only [dotProduct, x, WeightedPureComplex.inner_eq_sum]
      rw [← Finset.sum_coe_sort (X.faces r) (fun τ => X.prob r τ * g τ * X.upperWalkOp r g τ)]
      refine Finset.sum_congr rfl fun τ _ => ?_
      rw [X.symmUpperWalkMatrix_mulVec_apply hr1 hrd x τ]
      have hfun : X.upperWalkOp r (fun σ => if h : σ ∈ X.faces r then
          x ⟨σ, h⟩ / Real.sqrt (X.prob r σ) else 0) τ.1 = X.upperWalkOp r g τ.1 := by
        simp only [WeightedPureComplex.upperWalkOp_apply]
        congr 1
        refine Finset.sum_congr rfl fun η _ => ?_
        congr 1
        refine Finset.sum_congr rfl fun σ hσ => ?_
        have hσm : σ ∈ X.faces r := (Finset.mem_filter.mp hσ).1
        have hsp : Real.sqrt (X.prob r σ) ≠ 0 :=
          (Real.sqrt_pos.mpr (X.prob_pos (by omega) hσm)).ne'
        simp only [hσm, ↓reduceDIte, x]
        field_simp [hsp]
      rw [hfun]
      have hsq : Real.sqrt (X.prob r τ.1) * Real.sqrt (X.prob r τ.1) = X.prob r τ.1 :=
        Real.mul_self_sqrt (X.prob_nonneg r τ.1)
      calc
        Real.sqrt (X.prob r τ.1) * g τ.1 * (Real.sqrt (X.prob r τ.1) * X.upperWalkOp r g τ.1)
            = (Real.sqrt (X.prob r τ.1) * Real.sqrt (X.prob r τ.1)) * g τ.1 *
                X.upperWalkOp r g τ.1 := by ring
        _ = X.prob r τ.1 * g τ.1 * X.upperWalkOp r g τ.1 := by rw [hsq]
    have hle := hrayleigh x
    rw [hxCx, hxx] at hle
    exact hle

/-- Local-to-global quadratic form inequality: if every `(r - 1)`-face link has `λ₂(P_α) ≤ γ`,
then `⟨f, N_r f⟩_r ≤ γ ‖f‖_r² + (1 - γ) ⟨f, P_r^∨ f⟩_r` for every function `f`. -/
lemma WeightedPureComplex.garland_upperWalk_bound (X : WeightedPureComplex V d) {r : ℕ}
    (hr1 : 1 ≤ r) (hrd : r ≤ d) {γ : ℝ}
    (hlinks : ∀ α : X.faces (r - 1),
      (X.link (r - 1) (by omega) α.1 α.2).HasSpectralBound 1
        (X.linkWalkOp (r - 1) (by omega) α.1 α.2) γ)
    (f : Finset V → ℝ) :
    X.inner r f (X.upperWalkOp r f) ≤
      γ * X.normSq r f + (1 - γ) * X.inner r f (X.downUpOp r f) := by
  rw [← X.garland_walk_eq_upperWalk hr1 hrd f f, WeightedPureComplex.normSq_eq_inner,
    ← X.garland_inner_eq hr1 (by omega) f f, ← X.garland_expect_eq_downUp hr1 (by omega) f]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun α _ => ?_
  set Xα := X.link (r - 1) (by omega) α.1 α.2
  have hdα : 1 ≤ d - (r - 1) := by omega
  have hconst : ∀ τ ∈ Xα.faces 1, X.linkWalkOp (r - 1) (by omega) α.1 α.2 (fun _ => 1) τ = 1 :=
    fun τ hτ => Xα.upperWalkOp_const (r := 1) le_rfl hdα hτ 1
  have hsym : ∀ g h : Finset V → ℝ,
      Xα.inner 1 g (X.linkWalkOp (r - 1) (by omega) α.1 α.2 h) =
        Xα.inner 1 (X.linkWalkOp (r - 1) (by omega) α.1 α.2 g) h :=
    fun g h => Xα.inner_upperWalkOp_symm (r := 1) le_rfl hdα g h
  have hsub : ∀ (g : Finset V → ℝ) (c : ℝ), ∀ τ ∈ Xα.faces 1,
      X.linkWalkOp (r - 1) (by omega) α.1 α.2 (fun σ => g σ - c) τ =
        X.linkWalkOp (r - 1) (by omega) α.1 α.2 g τ - c := by
    intro g c τ hτ
    have hc := Xα.upperWalkOp_const (r := 1) le_rfl hdα hτ c
    change Xα.upperWalkOp 1 (fun σ => g σ - c) τ = Xα.upperWalkOp 1 g τ - c
    conv_rhs => rw [← hc]
    simp only [WeightedPureComplex.upperWalkOp_apply, Finset.sum_sub_distrib, mul_sub]
  have hbound :
      Xα.inner 1 (localize α.1 f) (X.linkWalkOp (r - 1) (by omega) α.1 α.2 (localize α.1 f)) ≤
        γ * Xα.normSq 1 (localize α.1 f) + (1 - γ) * (Xα.expect 1 (localize α.1 f)) ^ 2 :=
    (Xα.hasSpectralBound_iff_uncentered (r := 1) (by omega) hsub hsym hconst).mp
      (hlinks α) (localize α.1 f)
  calc
    X.prob (r - 1) α.1 *
        Xα.inner 1 (localize α.1 f) (X.linkWalkOp (r - 1) (by omega) α.1 α.2 (localize α.1 f))
      ≤ X.prob (r - 1) α.1 *
          (γ * Xα.normSq 1 (localize α.1 f) + (1 - γ) * (Xα.expect 1 (localize α.1 f)) ^ 2) :=
        mul_le_mul_of_nonneg_left hbound (X.prob_nonneg (r - 1) α.1)
    _ = _ := by
        simp only [WeightedPureComplex.normSq_eq_inner, sq]
        ring

end SpectralBounds

section OppenheimTrickleDown

variable {V : Type*} [DecidableEq V] {d : ℕ}

private lemma powersetCard_two_triple {u v w : V}
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    ({u, v, w} : Finset V).powersetCard 2 = {{u, v}, {u, w}, {v, w}} := by
  ext s
  simp only [Finset.mem_powersetCard, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hsub, hcard⟩
    rcases Finset.card_eq_two.mp hcard with ⟨x, y, hxy, rfl⟩
    have hx : x ∈ ({u, v, w} : Finset V) := hsub (by simp)
    have hy : y ∈ ({u, v, w} : Finset V) := hsub (by simp)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · exact absurd rfl hxy
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl (Finset.pair_comm _ _)
    · exact absurd rfl hxy
    · exact Or.inr (Or.inr rfl)
    · exact Or.inr (Or.inl (Finset.pair_comm _ _))
    · exact Or.inr (Or.inr (Finset.pair_comm _ _))
    · exact absurd rfl hxy
  · rintro (rfl | rfl | rfl)
    · exact ⟨by intro x hx; simp at hx ⊢; tauto, Finset.card_pair huv⟩
    · exact ⟨by intro x hx; simp at hx ⊢; tauto, Finset.card_pair huw⟩
    · exact ⟨by intro x hx; simp at hx ⊢; tauto, Finset.card_pair hvw⟩

private lemma powersetCard_one_pair {u v : V} (huv : u ≠ v) :
    ({u, v} : Finset V).powersetCard 1 = {{u}, {v}} := by
  ext s
  simp only [Finset.mem_powersetCard, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hsub, hcard⟩
    rcases Finset.card_eq_one.mp hcard with ⟨x, rfl⟩
    have hx : x ∈ ({u, v} : Finset V) := hsub (by simp)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> simp
  · rintro (rfl | rfl)
    · exact ⟨by intro x hx; simp at hx ⊢; tauto, Finset.card_singleton u⟩
    · exact ⟨by intro x hx; simp at hx ⊢; tauto, Finset.card_singleton v⟩

private lemma powersetCard_one_triple {u v w : V} :
    ({u, v, w} : Finset V).powersetCard 1 = {{u}, {v}, {w}} := by
  ext s
  simp only [Finset.mem_powersetCard, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hsub, hcard⟩
    rcases Finset.card_eq_one.mp hcard with ⟨x, rfl⟩
    have hx : x ∈ ({u, v, w} : Finset V) := hsub (by simp)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> simp
  · rintro (rfl | rfl | rfl)
    · exact ⟨by intro x hx; simp at hx ⊢; tauto, Finset.card_singleton u⟩
    · exact ⟨by intro x hx; simp at hx ⊢; tauto, Finset.card_singleton v⟩
    · exact ⟨by intro x hx; simp at hx ⊢; tauto, Finset.card_singleton w⟩

private lemma triangle_downOp_sum {η : Finset V} (hη : η.card = 3)
    (f : Finset V → ℝ) :
    (∑ τ ∈ η.powersetCard 2, ∑ τ' ∈ η.powersetCard 2 with τ' ≠ τ,
      (1 / 2 * ∑ α ∈ τ.powersetCard 1, f α) * (1 / 2 * ∑ α ∈ τ'.powersetCard 1, f α)) =
    (1 / 2 : ℝ) * (∑ α ∈ η.powersetCard 1, f α * f α) +
    (3 / 4 : ℝ) * (∑ e ∈ η.powersetCard 2,
      ∑ α ∈ e.powersetCard 1, ∑ β ∈ e.powersetCard 1 with β ≠ α, f α * f β) := by
  rcases Finset.card_eq_three.mp hη with ⟨u, v, w, huv, huw, hvw, rfl⟩
  have h12 : ({u, v} : Finset V) ≠ {u, w} := by
    intro h
    have : v ∈ ({u, w} : Finset V) := h ▸ by simp
    simp [huv.symm, hvw] at this
  have h13 : ({u, v} : Finset V) ≠ {v, w} := by
    intro h
    have : u ∈ ({v, w} : Finset V) := h ▸ by simp
    simp [huv, huw] at this
  have h23 : ({u, w} : Finset V) ≠ {v, w} := by
    intro h
    have : u ∈ ({v, w} : Finset V) := h ▸ by simp
    simp [huv, huw] at this
  have hsu : ({u} : Finset V) ≠ {v} := by simp [huv]
  have hsuw : ({u} : Finset V) ≠ {w} := by simp [huw]
  have hsvw : ({v} : Finset V) ≠ {w} := by simp [hvw]
  rw [powersetCard_two_triple huv huw hvw, powersetCard_one_triple]
  simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton,
    not_or, h12, h13, h23, hsu, hsuw, hsvw, not_false_eq_true, and_self,
    Finset.sum_filter, powersetCard_one_pair huv, powersetCard_one_pair huw,
    powersetCard_one_pair hvw, ↓reduceIte, h12.symm, h13.symm, h23.symm,
    hsu.symm, hsuw.symm, hsvw.symm, ne_eq, not_true_eq_false]
  ring

private lemma swap_faces_powersetCard
    (X : WeightedPureComplex V d) {r s : ℕ} (g : Finset V → ℝ) :
    (∑ η ∈ X.faces r, X.prob r η * ∑ τ ∈ η.powersetCard s, g τ) =
      ∑ τ ∈ X.faces s, (∑ η ∈ X.faces r with τ ⊆ η, X.prob r η) * g τ := by
  calc
    (∑ η ∈ X.faces r, X.prob r η * ∑ τ ∈ η.powersetCard s, g τ)
      = ∑ η ∈ X.faces r, ∑ τ ∈ X.faces s, if τ ⊆ η then X.prob r η * g τ else 0 := by
        refine Finset.sum_congr rfl fun η hη => ?_
        rw [← X.filter_faces_subset_eq_powersetCard hη, Finset.mul_sum, Finset.sum_filter]
    _ = ∑ τ ∈ X.faces s, ∑ η ∈ X.faces r, if τ ⊆ η then X.prob r η * g τ else 0 :=
        Finset.sum_comm
    _ = ∑ τ ∈ X.faces s, (∑ η ∈ X.faces r with τ ⊆ η, X.prob r η) * g τ := by
        refine Finset.sum_congr rfl fun τ _ => ?_
        rw [Finset.sum_mul, Finset.sum_filter]

/-- Exact identity for the edge-level non-lazy upper walk applied to a lifted vertex function
`D_2 f`: `⟨D_2 f, N_2 (D_2 f)⟩_2 = (1 / 4) ‖f‖_1² + (3 / 4) ⟨f, N_1 f⟩_1`. -/
lemma WeightedPureComplex.inner_upperWalk_two_downOp (X : WeightedPureComplex V d)
    (hd : 2 ≤ d) (f : Finset V → ℝ) :
    X.inner 2 (X.downOp 2 f) (X.upperWalkOp 2 (X.downOp 2 f)) =
      (1 / 4 : ℝ) * X.normSq 1 f + (3 / 4 : ℝ) * X.inner 1 f (X.upperWalkOp 1 f) := by
  rw [X.inner_upperWalkOp_eq (r := 2) (by omega) hd,
      X.inner_upperWalkOp_eq (r := 1) (by omega) (by omega)]
  have hinner_step :
      (∑ η ∈ X.faces 3, X.prob 3 η *
        ∑ τ ∈ η.powersetCard 2, ∑ τ' ∈ η.powersetCard 2 with τ' ≠ τ,
          X.downOp 2 f τ * X.downOp 2 f τ') =
      (1 / 2 : ℝ) * (∑ η ∈ X.faces 3, X.prob 3 η * ∑ α ∈ η.powersetCard 1, f α * f α) +
      (3 / 4 : ℝ) * (∑ η ∈ X.faces 3, X.prob 3 η *
        ∑ e ∈ η.powersetCard 2,
          ∑ α ∈ e.powersetCard 1, ∑ β ∈ e.powersetCard 1 with β ≠ α, f α * f β) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun η hη => ?_
    have hcongr :
        (∑ τ ∈ η.powersetCard 2, ∑ τ' ∈ η.powersetCard 2 with τ' ≠ τ,
          X.downOp 2 f τ * X.downOp 2 f τ') =
        (∑ τ ∈ η.powersetCard 2, ∑ τ' ∈ η.powersetCard 2 with τ' ≠ τ,
          (1 / 2 * ∑ α ∈ τ.powersetCard 1, f α) * (1 / 2 * ∑ α ∈ τ'.powersetCard 1, f α)) := by
      refine Finset.sum_congr rfl fun τ hτ => ?_
      have hτmem : τ ∈ X.faces 2 := by
        have h := X.filter_faces_subset_eq_powersetCard (s := 2) hη
        rw [← h] at hτ
        exact (Finset.mem_filter.mp hτ).1
      refine Finset.sum_congr rfl fun τ' hτ' => ?_
      have hτ'mem : τ' ∈ X.faces 2 := by
        have h := X.filter_faces_subset_eq_powersetCard (s := 2) hη
        rw [← h] at hτ'
        exact (Finset.mem_filter.mp (Finset.mem_filter.mp hτ').1).1
      simp only [WeightedPureComplex.downOp_apply, Nat.reduceSub, Nat.cast_ofNat]
      rw [X.filter_faces_subset_eq_powersetCard hτmem,
          X.filter_faces_subset_eq_powersetCard hτ'mem]
    rw [hcongr, triangle_downOp_sum (X.card_of_mem_faces hη) f]
    ring
  have hprob1 : ∀ α ∈ X.faces 1,
      (∑ η ∈ X.faces 3 with α ⊆ η, X.prob 3 η) = 3 * X.prob 1 α := by
    intro α hα
    have hdouble :
        2 * (∑ η ∈ X.faces 3 with α ⊆ η, X.prob 3 η) =
          ∑ e ∈ X.faces 2 with α ⊆ e, ∑ η ∈ X.faces 3 with e ⊆ η, X.prob 3 η := by
      calc
        2 * (∑ η ∈ X.faces 3 with α ⊆ η, X.prob 3 η)
          = ∑ η ∈ X.faces 3 with α ⊆ η, 2 * X.prob 3 η := by rw [Finset.mul_sum]
        _ = ∑ η ∈ X.faces 3 with α ⊆ η,
              ∑ e ∈ X.faces 2 with α ⊆ e ∧ e ⊆ η, X.prob 3 η := by
            refine Finset.sum_congr rfl fun η hη => ?_
            have hη3 : η ∈ X.faces 3 := (Finset.mem_filter.mp hη).1
            have hαη : α ⊆ η := (Finset.mem_filter.mp hη).2
            rw [Finset.sum_const, nsmul_eq_mul]
            congr 1
            have hcard_eq :
                ((X.faces 2).filter (fun e => α ⊆ e ∧ e ⊆ η)).card = 2 := by
              have himg :
                  (X.faces 2).filter (fun e => α ⊆ e ∧ e ⊆ η) =
                    (η \ α).image (fun x => insert x α) := by
                ext e
                simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_sdiff]
                constructor
                · rintro ⟨he2, hαe, heη⟩
                  have hcard_e : e.card = 2 := X.card_of_mem_faces he2
                  have hcard_α : α.card = 1 := X.card_of_mem_faces hα
                  have hsdiff : (e \ α).card = 1 := by
                    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hαe, hcard_e, hcard_α]
                  rcases Finset.card_eq_one.mp hsdiff with ⟨x, hx⟩
                  have hx_mem : x ∈ e \ α := hx ▸ Finset.mem_singleton_self x
                  refine ⟨x, ⟨heη (Finset.mem_sdiff.mp hx_mem).1, (Finset.mem_sdiff.mp hx_mem).2⟩,
                      ?_⟩
                  ext y
                  simp only [Finset.mem_insert]
                  constructor
                  · rintro (rfl | hy)
                    · exact (Finset.mem_sdiff.mp hx_mem).1
                    · exact hαe hy
                  · intro hy
                    by_cases hyα : y ∈ α
                    · exact Or.inr hyα
                    · left
                      have : y ∈ e \ α := Finset.mem_sdiff.mpr ⟨hy, hyα⟩
                      rw [hx, Finset.mem_singleton] at this
                      exact this
                · rintro ⟨x, ⟨hxη, hxα⟩, rfl⟩
                  have hsub : insert x α ⊆ η := Finset.insert_subset hxη hαη
                  have hcard : (insert x α).card = 2 := by
                    rw [Finset.card_insert_of_notMem hxα, X.card_of_mem_faces hα]
                  have hmem2 : insert x α ∈ X.faces 2 := by
                    have h := X.filter_faces_subset_eq_powersetCard (s := 2) hη3
                    have : insert x α ∈ η.powersetCard 2 :=
                      Finset.mem_powersetCard.mpr ⟨hsub, hcard⟩
                    rw [← h] at this
                    exact (Finset.mem_filter.mp this).1
                  exact ⟨hmem2, Finset.subset_insert x α, hsub⟩
              rw [himg, Finset.card_image_of_injOn]
              · rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hαη,
                    X.card_of_mem_faces hη3, X.card_of_mem_faces hα]
              · intro x hx y _ hxy
                dsimp only at hxy
                have hxα : x ∉ α := (Finset.mem_sdiff.mp hx).2
                have hxmem : x ∈ insert y α := hxy ▸ Finset.mem_insert_self x α
                exact (Finset.mem_insert.mp hxmem).resolve_right hxα
            exact_mod_cast hcard_eq.symm
        _ = ∑ η ∈ X.faces 3, ∑ e ∈ X.faces 2,
              if α ⊆ e ∧ e ⊆ η then X.prob 3 η else 0 := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun η _ => ?_
            rw [Finset.sum_filter]
            split_ifs with hαη
            · rfl
            · symm
              refine Finset.sum_eq_zero fun e _ => ?_
              split_ifs with h
              · exact absurd (h.1.trans h.2) hαη
              · rfl
        _ = ∑ e ∈ X.faces 2, ∑ η ∈ X.faces 3,
              if α ⊆ e ∧ e ⊆ η then X.prob 3 η else 0 := Finset.sum_comm
        _ = ∑ e ∈ X.faces 2 with α ⊆ e, ∑ η ∈ X.faces 3 with e ⊆ η, X.prob 3 η := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun e _ => ?_
            split_ifs with hαe
            · rw [Finset.sum_filter]
              refine Finset.sum_congr rfl fun η _ => ?_
              simp [hαe]
            · refine Finset.sum_eq_zero fun η _ => ?_
              simp [hαe]
    have hrhs :
        (∑ e ∈ X.faces 2 with α ⊆ e, ∑ η ∈ X.faces 3 with e ⊆ η, X.prob 3 η) =
          6 * X.prob 1 α := by
      calc
        (∑ e ∈ X.faces 2 with α ⊆ e, ∑ η ∈ X.faces 3 with e ⊆ η, X.prob 3 η)
          = ∑ e ∈ X.faces 2 with α ⊆ e, (3 : ℝ) * X.prob 2 e := by
            refine Finset.sum_congr rfl fun e he => ?_
            have := X.sum_prob_superset (r := 2) hd (Finset.mem_filter.mp he).1
            simpa using this
        _ = 3 * ∑ e ∈ X.faces 2 with α ⊆ e, X.prob 2 e := by rw [← Finset.mul_sum]
        _ = 3 * (2 * X.prob 1 α) := by
            have := X.sum_prob_superset (r := 1) (by omega) hα
            rw [this]; norm_num
        _ = 6 * X.prob 1 α := by ring
    linarith
  have hterm1 :
      (∑ η ∈ X.faces 3, X.prob 3 η * ∑ α ∈ η.powersetCard 1, f α * f α) =
        3 * X.normSq 1 f := by
    rw [swap_faces_powersetCard]
    calc
      (∑ α ∈ X.faces 1, (∑ η ∈ X.faces 3 with α ⊆ η, X.prob 3 η) * (f α * f α))
        = ∑ α ∈ X.faces 1, (3 * X.prob 1 α) * (f α * f α) := by
          refine Finset.sum_congr rfl fun α hα => by rw [hprob1 α hα]
      _ = 3 * ∑ α ∈ X.faces 1, X.prob 1 α * f α * f α := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun α _ => by ring
      _ = 3 * X.normSq 1 f := by
          rw [WeightedPureComplex.normSq_eq_inner, WeightedPureComplex.inner_eq_sum]
  have hterm2 :
      (∑ η ∈ X.faces 3, X.prob 3 η *
        ∑ e ∈ η.powersetCard 2,
          ∑ α ∈ e.powersetCard 1, ∑ β ∈ e.powersetCard 1 with β ≠ α, f α * f β) =
      3 * (∑ e ∈ X.faces 2, X.prob 2 e *
        ∑ α ∈ e.powersetCard 1, ∑ β ∈ e.powersetCard 1 with β ≠ α, f α * f β) := by
    rw [swap_faces_powersetCard]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he => ?_
    have hsup := X.sum_prob_superset (r := 2) hd he
    norm_num at hsup
    rw [hsup]
    ring
  norm_num only
  rw [hinner_step, hterm1, hterm2]
  ring

/-- Algebraic step of Oppenheim's trickle-down theorem for an eigenfunction of `N_1`. -/
lemma WeightedPureComplex.oppenheim_eigenvalue_bound (X : WeightedPureComplex V d)
    (hd : 2 ≤ d) {γ lam : ℝ} (hγ : γ < 1) (hlam : lam < 1)
    {f : Finset V → ℝ} (hf_norm : 0 < X.normSq 1 f)
    (hf_eig : ∀ τ ∈ X.faces 1, X.upperWalkOp 1 f τ = lam * f τ)
    (hlinks : ∀ v : X.faces 1,
      (X.link 1 (by omega) v.1 v.2).HasSpectralBound 1
        (X.linkWalkOp 1 (by omega) v.1 v.2) γ) :
    lam ≤ γ / (1 - γ) := by
  have hgar := X.garland_upperWalk_bound (r := 2) (by omega) hd hlinks (X.downOp 2 f)
  have hN2 := X.inner_upperWalk_two_downOp hd f
  have hN1 : X.inner 1 f (X.upperWalkOp 1 f) = lam * X.normSq 1 f := by
    simp only [WeightedPureComplex.inner_eq_sum, WeightedPureComplex.normSq_eq_inner,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ hτ => ?_
    rw [hf_eig τ hτ]
    ring
  have hUD_f : X.inner 1 f (X.upDownOp 1 f) = ((1 + lam) / 2) * X.normSq 1 f := by
    rw [X.inner_upDownOp_eq_lazy (r := 1) (by omega) (by omega) f f, hN1]
    simp only [WeightedPureComplex.normSq_eq_inner]
    norm_num
    ring
  have hUD_symm : X.inner 1 (X.upDownOp 1 f) f = X.inner 1 f (X.upDownOp 1 f) :=
    X.inner_symm 1 (X.upDownOp 1 f) f
  have hUD_N1 : X.inner 1 (X.upDownOp 1 f) (X.upperWalkOp 1 f) =
      lam * X.inner 1 (X.upDownOp 1 f) f := by
    simp only [WeightedPureComplex.inner_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ hτ => ?_
    rw [hf_eig τ hτ]
    ring
  have hUD_UD : X.normSq 1 (X.upDownOp 1 f) = ((1 + lam) / 2) ^ 2 * X.normSq 1 f := by
    rw [WeightedPureComplex.normSq_eq_inner,
      X.inner_upDownOp_eq_lazy (r := 1) (by omega) (by omega) (X.upDownOp 1 f) f,
      hUD_N1, hUD_symm, hUD_f]
    norm_num
    ring
  have hnorm_down : X.normSq 2 (X.downOp 2 f) = X.inner 1 f (X.upDownOp 1 f) := by
    rw [WeightedPureComplex.normSq_eq_inner, X.inner_downOp (r := 2) (by omega) (by omega),
      ← WeightedPureComplex.upDownOp_eq]
  have hdownUp_down : X.inner 2 (X.downOp 2 f) (X.downUpOp 2 (X.downOp 2 f)) =
      X.normSq 1 (X.upDownOp 1 f) := by
    rw [X.inner_symm 2, WeightedPureComplex.downUpOp_eq,
      X.inner_downOp (r := 2) (by omega) (by omega), ← WeightedPureComplex.upDownOp_eq,
      WeightedPureComplex.normSq_eq_inner]
  rw [hN2, hN1, hnorm_down, hUD_f, hdownUp_down, hUD_UD] at hgar
  have hdiff : 0 ≤ (1 - lam) * (γ - (1 - γ) * lam) * X.normSq 1 f := by
    have hcalc : (1 - lam) * (γ - (1 - γ) * lam) * X.normSq 1 f =
        4 * (γ * (((1 + lam) / 2) * X.normSq 1 f) +
          (1 - γ) * (((1 + lam) / 2) ^ 2 * X.normSq 1 f) -
          ((1 / 4 : ℝ) * X.normSq 1 f + (3 / 4 : ℝ) * (lam * X.normSq 1 f))) := by ring
    linarith [hcalc]
  have hge : 0 ≤ γ - (1 - γ) * lam := by
    by_contra hlt
    push Not at hlt
    have hneg : (1 - lam) * (γ - (1 - γ) * lam) * X.normSq 1 f < 0 :=
      mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by linarith) hlt) hf_norm
    linarith [hdiff, hneg]
  rw [le_div_iff₀ (by linarith : (0 : ℝ) < 1 - γ)]
  linarith

/-- **Oppenheim's Trickle-Down Theorem**: if `X` is a pure `d`-dimensional complex (`d ≥ 2`) with
connected 1-skeleton (`λ₂(P_∅) < 1`) and every vertex link satisfies `λ₂(P_v) ≤ γ < 1`, then the
1-skeleton random walk of `X` satisfies `λ₂(P_∅) ≤ γ / (1 - γ)`. -/
theorem oppenheim_trickle_down (X : WeightedPureComplex V d) (hd : 2 ≤ d)
    {γ : ℝ} (hγ : γ < 1)
    (hconn : ∃ μ < 1, X.HasSpectralBound 1 (X.upperWalkOp 1) μ)
    (hlinks : ∀ v : X.faces 1,
      (X.link 1 (by omega) v.1 v.2).HasSpectralBound 1
        (X.linkWalkOp 1 (by omega) v.1 v.2) γ) :
    X.HasSpectralBound 1 (X.upperWalkOp 1) (γ / (1 - γ)) := by
  obtain ⟨f, lam, hf_exp, hf_norm, hf_eig, hbound_lam⟩ :=
    X.exists_max_eigenfunction_upperWalk (r := 1) (by omega) (by omega)
  obtain ⟨μ, hμ, hbound_μ⟩ := hconn
  have hinner : X.inner 1 f (X.upperWalkOp 1 f) = lam * X.normSq 1 f := by
    simp only [WeightedPureComplex.normSq_eq_inner, WeightedPureComplex.inner_eq_sum,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ hτ => ?_
    rw [hf_eig τ hτ]
    ring
  have hle : lam * X.normSq 1 f ≤ μ * X.normSq 1 f := by
    rw [← hinner]
    exact hbound_μ f hf_exp
  have hlam : lam < 1 := by nlinarith
  have hlam_le : lam ≤ γ / (1 - γ) :=
    X.oppenheim_eigenvalue_bound hd hγ hlam hf_norm hf_eig hlinks
  intro g hg
  have hg_le := hbound_lam g hg
  have hnorm_nonneg : 0 ≤ X.normSq 1 g := X.normSq_nonneg 1 g
  nlinarith

private lemma hasSpectralBound_upperWalkOp_of_eq
    {d₁ d₂ : ℕ} (hd : d₁ = d₂)
    (X₁ : WeightedPureComplex V d₁) (X₂ : WeightedPureComplex V d₂)
    (hfac : X₁.facets = X₂.facets) (hw : X₁.weight = X₂.weight)
    {γ : ℝ} (h : X₁.HasSpectralBound 1 (X₁.upperWalkOp 1) γ) :
    X₂.HasSpectralBound 1 (X₂.upperWalkOp 1) γ := by
  subst hd
  have hEq : X₁ = X₂ := WeightedPureComplex.ext hfac hw
  subst hEq
  exact h

/-- Link-of-link spectral transfer: a bound on `P_{α ∪ {v}}` in `X` transfers to the vertex link
`(X_α)_v` inside `X_α`. -/
lemma WeightedPureComplex.link_of_link_hasSpectralBound (X : WeightedPureComplex V d)
    {s : ℕ} (hs : s + 2 ≤ d) {α : Finset V} (hα : α ∈ X.faces s) {γ : ℝ}
    (h : ∀ β : X.faces (s + 1),
      (X.link (s + 1) (by omega) β.1 β.2).HasSpectralBound 1
        (X.linkWalkOp (s + 1) (by omega) β.1 β.2) γ) :
    ∀ v : (X.link s (by omega) α hα).faces 1,
      ((X.link s (by omega) α hα).link 1 (by omega) v.1 v.2).HasSpectralBound 1
        ((X.link s (by omega) α hα).linkWalkOp 1 (by omega) v.1 v.2) γ := by
  intro v
  obtain ⟨η₀, hη₀, hvη₀, hvcard⟩ := (X.link s (by omega) α hα).mem_faces_iff.mp v.2
  simp only [WeightedPureComplex.link_facets, Finset.mem_image, Finset.mem_filter] at hη₀
  obtain ⟨σ₀, ⟨hσ₀, hασ₀⟩, hσ₀η₀⟩ := hη₀
  have hdisj : Disjoint α v.1 :=
    Finset.disjoint_left.mpr fun x hxα hxv =>
      (Finset.mem_sdiff.mp (hσ₀η₀ ▸ hvη₀ hxv)).2 hxα
  have hβ : α ∪ v.1 ∈ X.faces (s + 1) := by
    refine X.mem_faces_iff.mpr ⟨σ₀, hσ₀, ?_, ?_⟩
    · exact Finset.union_subset hασ₀ (hvη₀.trans (hσ₀η₀ ▸ Finset.sdiff_subset))
    · rw [Finset.card_union_of_disjoint hdisj, X.card_of_mem_faces hα, hvcard]
  have hfac :
      (X.link (s + 1) (by omega) (α ∪ v.1) hβ).facets =
      ((X.link s (by omega) α hα).link 1 (by omega) v.1 v.2).facets := by
    ext τ
    simp only [WeightedPureComplex.link_facets, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨σ, ⟨hσ, hβσ⟩, rfl⟩
      refine ⟨σ \ α, ⟨⟨σ, ⟨hσ, Finset.subset_union_left.trans hβσ⟩, rfl⟩, ?_⟩, ?_⟩
      · exact Finset.subset_sdiff.mpr ⟨Finset.subset_union_right.trans hβσ, hdisj.symm⟩
      · ext x
        simp only [Finset.mem_sdiff, Finset.mem_union]
        tauto
    · rintro ⟨η, ⟨⟨σ, ⟨hσ, hασ⟩, rfl⟩, hvη⟩, rfl⟩
      refine ⟨σ, ⟨hσ, Finset.union_subset hασ (hvη.trans Finset.sdiff_subset)⟩, ?_⟩
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_union]
      tauto
  have hw :
      (X.link (s + 1) (by omega) (α ∪ v.1) hβ).weight =
      ((X.link s (by omega) α hα).link 1 (by omega) v.1 v.2).weight := by
    funext τ
    simp only [WeightedPureComplex.link_weight]
    by_cases h1 : Disjoint v.1 τ <;> by_cases h2 : Disjoint α τ
    · have h3 : Disjoint (α ∪ v.1) τ := Finset.disjoint_union_left.mpr ⟨h2, h1⟩
      have h4 : Disjoint α (v.1 ∪ τ) := Finset.disjoint_union_right.mpr ⟨hdisj, h2⟩
      simp [h1, h3, h4, Finset.union_assoc]
    · have h3 : ¬ Disjoint (α ∪ v.1) τ := fun h => h2 (Finset.disjoint_union_left.mp h).1
      have h4 : ¬ Disjoint α (v.1 ∪ τ) := fun h => h2 (Finset.disjoint_union_right.mp h).2
      simp [h1, h3, h4]
    · have h3 : ¬ Disjoint (α ∪ v.1) τ := fun h => h1 (Finset.disjoint_union_left.mp h).2
      simp [h1, h3]
    · have h3 : ¬ Disjoint (α ∪ v.1) τ := fun h => h1 (Finset.disjoint_union_left.mp h).2
      simp [h1, h3]
  exact hasSpectralBound_upperWalkOp_of_eq (by omega)
    (X.link (s + 1) (by omega) (α ∪ v.1) hβ)
    ((X.link s (by omega) α hα).link 1 (by omega) v.1 v.2)
    hfac hw (h ⟨α ∪ v.1, hβ⟩)

/-- **Iterated Oppenheim Trickle-Down Theorem**: if every `(d - 1)`-element face link satisfies
`λ₂(P_α) ≤ γ` with `(d - 1 - s) * γ < 1` (and `γ < 1`) and every intermediate link of cardinality
`t` (`s ≤ t < d - 1`) has connected 1-skeleton, then every `s`-element face link `X_α` satisfies
`λ₂(P_α) ≤ γ / (1 - (d - 1 - s) * γ)`. -/
theorem oppenheim_trickle_down_iterated (X : WeightedPureComplex V d) {s : ℕ}
    (hs : s + 1 ≤ d) {γ : ℝ} (_hγ : γ < 1)
    (hγ_small : ((d - 1 - s : ℕ) : ℝ) * γ < 1)
    (hconn : ∀ (t : ℕ) (ht1 : s ≤ t) (ht2 : t + 2 ≤ d) (α : X.faces t),
      ∃ μ < 1, (X.link t (by omega) α.1 α.2).HasSpectralBound 1
        (X.linkWalkOp t (by omega) α.1 α.2) μ)
    (htop : ∀ α : X.faces (d - 1),
      (X.link (d - 1) (by omega) α.1 α.2).HasSpectralBound 1
        (X.linkWalkOp (d - 1) (by omega) α.1 α.2) γ) :
    ∀ α : X.faces s,
      (X.link s (by omega) α.1 α.2).HasSpectralBound 1
        (X.linkWalkOp s (by omega) α.1 α.2)
        (γ / (1 - ((d - 1 - s : ℕ) : ℝ) * γ)) := by
  obtain ⟨m, hm⟩ : ∃ m, d - 1 - s = m := ⟨d - 1 - s, rfl⟩
  induction m generalizing s with
  | zero =>
    have hs_eq : s = d - 1 := by omega
    subst hs_eq
    intro α
    simpa using htop α
  | succ m ih =>
    have hs2 : s + 2 ≤ d := by omega
    have hhm : d - 1 - (s + 1) = m := by omega
    have hm_cast : ((d - 1 - s : ℕ) : ℝ) = (m : ℝ) + 1 := by
      rw [hm]
      push_cast
      ring
    have hm1_lt : ((m : ℝ) + 1) * γ < 1 := by
      rwa [hm_cast] at hγ_small
    have hm_lt : (m : ℝ) * γ < 1 := by
      by_cases hγ0 : 0 ≤ γ
      · linarith
      · have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        nlinarith [hm0]
    have hstep : ∀ β : X.faces (s + 1),
        (X.link (s + 1) (by omega) β.1 β.2).HasSpectralBound 1
          (X.linkWalkOp (s + 1) (by omega) β.1 β.2)
          (γ / (1 - (m : ℝ) * γ)) := by
      have h := ih (s := s + 1) (by omega) (by rwa [hhm])
        (fun t ht1 ht2 α => hconn t (by omega) ht2 α) htop hhm
      simpa [hhm] using h
    have hden1 : 0 < 1 - (m : ℝ) * γ := by linarith
    have hγ'_lt : γ / (1 - (m : ℝ) * γ) < 1 :=
      (div_lt_one hden1).mpr (by linarith)
    have hval :
        (γ / (1 - (m : ℝ) * γ)) / (1 - γ / (1 - (m : ℝ) * γ)) =
          γ / (1 - ((d - 1 - s : ℕ) : ℝ) * γ) := by
      rw [hm_cast]
      have hsub : 1 - γ / (1 - (m : ℝ) * γ) = (1 - ((m : ℝ) + 1) * γ) / (1 - (m : ℝ) * γ) := by
        rw [eq_div_iff hden1.ne', sub_mul, one_mul, div_mul_cancel₀ _ hden1.ne']
        ring
      rw [hsub, div_div_div_cancel_right₀ hden1.ne']
    intro α
    have hres := oppenheim_trickle_down (X.link s (by omega) α.1 α.2) (by omega) hγ'_lt
      (hconn s le_rfl hs2 α)
      (X.link_of_link_hasSpectralBound hs2 α.2 hstep)
    rwa [hval] at hres

end OppenheimTrickleDown

end PaperLib.Combinatorics.SpectralGraph.AlevLauExpansion
