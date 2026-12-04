module

public import PaperLib.Probability.RandomMatrixUniversality.BBP.LaguerrePoly
public import PaperLib.Probability.RandomMatrixUniversality.PainleveTracyWidom
public import PaperLib.Probability.RandomMatrixUniversality.BBP.SpikedEnsemble
public import PaperLib.Probability.RandomMatrixUniversality.BBP.WishartEigenvalueLaw
public import PaperLib.Probability.SpikedSampleCovariance.MarchenkoPastur

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Wishart Edge Parameter Matching, Spectral Monotonicity, and Matrix-Measure Pushforwards

This module supplies (under standard Lean axioms) algebraic, spectral, and measure-theoretic
foundations for Wishart
soft-edge universality:

1. **Exact soft-edge parameter matching**: identifies `edgeCenter` / `edgeScale` with
   `marchenkoPasturUpperEdge` / `marchenkoPasturEdgeScale` for both `p ≤ n` and `n ≤ p` (as well
   as unified `min p n` / `max p n - min p n`).
2. **Rayleigh quotient, transpose equality, scaling, and submatrix monotonicity**: proves
   `λ_max(X Xᴴ) = λ_max(Xᴴ X)`, `λ_max((c • X)(c • X)ᴴ) = ‖c‖² λ_max(X Xᴴ)`,
   and `λ_max(X' X'ᴴ) ≤ λ_max(X Xᴴ)` for every leading submatrix `X'` of `X`.
3. **Measure pushforwards and Wishart CDF monotonicity/symmetry**: proves leading-submatrix
   pushforwards and transpose/conjugate-transpose invariance for `stdRealMatrixMeasure` and
   `stdComplexMatrixMeasure`, together with CDF antitonicity in matrix dimensions and transpose
   symmetry.
-/

public section

noncomputable section

open Complex Filter Finset Function MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal InnerProductSpace Matrix NNReal Topology

namespace ProbabilityTheory

/-! ### Part 1: Exact matching of `edgeCenter` / `edgeScale` with Marchenko--Pastur edge scales -/

section EdgeParameterMatching

private lemma sqrt_sum_sq_div_eq_mpUpperEdge {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (Real.sqrt a + Real.sqrt b) ^ 2 / b = marchenkoPasturUpperEdge (a / b) := by
  rw [marchenkoPasturUpperEdge_def, Real.sqrt_div ha.le]
  have hsq : Real.sqrt b ^ 2 = b := Real.sq_sqrt hb.le
  have hne : Real.sqrt b ≠ 0 := (Real.sqrt_pos.mpr hb).ne'
  field_simp [hne, hb.ne']
  rw [hsq]; ring

private lemma sqrt_edgeScale_div_eq_mpEdgeScale {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (Real.sqrt a + Real.sqrt b) *
        (a ^ (-(1 / 2 : ℝ)) + b ^ (-(1 / 2 : ℝ))) ^ (1 / 3 : ℝ) / b =
      marchenkoPasturEdgeScale (a / b) * b ^ (-(2 / 3 : ℝ)) := by
  rw [marchenkoPasturEdgeScale_def]
  have hsqa : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
  have hsqb : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb
  have ha_neg : a ^ (-(1 / 2 : ℝ)) = (Real.sqrt a)⁻¹ := by
    rw [Real.rpow_neg ha.le, ← Real.sqrt_eq_rpow]
  have hb_neg : b ^ (-(1 / 2 : ℝ)) = (Real.sqrt b)⁻¹ := by
    rw [Real.rpow_neg hb.le, ← Real.sqrt_eq_rpow]
  rw [ha_neg, hb_neg]
  have hsum : Real.sqrt a + Real.sqrt b = Real.sqrt b * (1 + Real.sqrt (a / b)) := by
    rw [Real.sqrt_div ha.le]; field_simp [hsqb.ne']; ring
  have hinv : (Real.sqrt a)⁻¹ + (Real.sqrt b)⁻¹ =
      (Real.sqrt b)⁻¹ * (Real.sqrt (a / b))⁻¹ * (1 + Real.sqrt (a / b)) := by
    rw [Real.sqrt_div ha.le]; field_simp [hsqa.ne', hsqb.ne']
  have hsqb_rpow : Real.sqrt b = b ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow b
  have hsqab_rpow : Real.sqrt (a / b) = (a / b) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow (a / b)
  have hinv_pow : ((Real.sqrt a)⁻¹ + (Real.sqrt b)⁻¹) ^ (1 / 3 : ℝ) =
      b ^ (-(1 / 6 : ℝ)) * (a / b) ^ (-(1 / 6 : ℝ)) *
        (1 + Real.sqrt (a / b)) ^ (1 / 3 : ℝ) := by
    rw [hinv, Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      Real.inv_rpow hsqb.le, Real.inv_rpow (Real.sqrt_nonneg _),
      hsqb_rpow, hsqab_rpow, ← Real.rpow_mul hb.le, ← Real.rpow_mul (div_pos ha hb).le,
      ← Real.rpow_neg hb.le, ← Real.rpow_neg (div_pos ha hb).le]
    norm_num
  have h1ab : 0 < 1 + Real.sqrt (a / b) := by positivity
  have h43 : (1 + Real.sqrt (a / b)) * (1 + Real.sqrt (a / b)) ^ (1 / 3 : ℝ) =
      (1 + Real.sqrt (a / b)) ^ ((4 : ℝ) / 3) := by
    nth_rw 1 [← Real.rpow_one (1 + Real.sqrt (a / b))]
    rw [← Real.rpow_add h1ab]; congr 1; norm_num
  have hb_pow : Real.sqrt b * b ^ (-(1 / 6 : ℝ)) / b = b ^ (-(2 / 3 : ℝ)) := by
    rw [hsqb_rpow, ← Real.rpow_add hb, div_eq_mul_inv, ← Real.rpow_neg_one b,
      ← Real.rpow_add hb]
    congr 1; norm_num
  rw [hsum, hinv_pow]
  calc Real.sqrt b * (1 + Real.sqrt (a / b)) *
        (b ^ (-(1 / 6 : ℝ)) * (a / b) ^ (-(1 / 6 : ℝ)) *
          (1 + Real.sqrt (a / b)) ^ (1 / 3 : ℝ)) / b
      = (a / b) ^ (-(1 : ℝ) / 6) *
          ((1 + Real.sqrt (a / b)) * (1 + Real.sqrt (a / b)) ^ (1 / 3 : ℝ)) *
          (Real.sqrt b * b ^ (-(1 / 6 : ℝ)) / b) := by
            rw [show -(1 : ℝ) / 6 = -(1 / 6 : ℝ) by norm_num]; ring
    _ = (a / b) ^ (-(1 : ℝ) / 6) * (1 + Real.sqrt (a / b)) ^ ((4 : ℝ) / 3) *
          b ^ (-(2 / 3 : ℝ)) := by rw [h43, hb_pow]

/-- For `1 ≤ p ≤ n`, `edgeCenter p (n - p) / n` equals `marchenkoPasturUpperEdge (p / n)`. -/
theorem edgeCenter_div_eq_marchenkoPasturUpperEdge {p n : ℕ} (hp : 1 ≤ p) (hpn : p ≤ n) :
    edgeCenter p (n - p) / (n : ℝ) = marchenkoPasturUpperEdge ((p : ℝ) / n) := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hn' : (0 : ℝ) < n := by exact_mod_cast (le_trans hp hpn)
  rw [edgeCenter_def, Nat.add_sub_of_le hpn, add_comm]
  exact sqrt_sum_sq_div_eq_mpUpperEdge hp' hn'

/-- For `1 ≤ p ≤ n`, `edgeScale p (n - p) / n` equals
`marchenkoPasturEdgeScale (p / n) * n ^ (-2 / 3)`. -/
theorem edgeScale_div_eq_marchenkoPasturEdgeScale {p n : ℕ} (hp : 1 ≤ p) (hpn : p ≤ n) :
    edgeScale p (n - p) / (n : ℝ) =
      marchenkoPasturEdgeScale ((p : ℝ) / n) * (n : ℝ) ^ (-(2 / 3 : ℝ)) := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hn' : (0 : ℝ) < n := by exact_mod_cast (le_trans hp hpn)
  rw [edgeScale_def, Nat.add_sub_of_le hpn, add_comm (Real.sqrt (n : ℝ)),
    add_comm ((n : ℝ) ^ (-(1 / 2 : ℝ)))]
  exact sqrt_edgeScale_div_eq_mpEdgeScale hp' hn'

/-- Symmetric transpose case: for `1 ≤ n ≤ p`, `edgeCenter n (p - n) / n` equals
`marchenkoPasturUpperEdge (p / n)`. -/
theorem edgeCenter_div_eq_marchenkoPasturUpperEdge_of_le {p n : ℕ}
    (hn : 1 ≤ n) (hnp : n ≤ p) :
    edgeCenter n (p - n) / (n : ℝ) = marchenkoPasturUpperEdge ((p : ℝ) / n) := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast (le_trans hn hnp)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [edgeCenter_def, Nat.add_sub_of_le hnp]
  exact sqrt_sum_sq_div_eq_mpUpperEdge hp' hn'

/-- Symmetric transpose case: for `1 ≤ n ≤ p`, `edgeScale n (p - n) / n` equals
`marchenkoPasturEdgeScale (p / n) * n ^ (-2 / 3)`. -/
theorem edgeScale_div_eq_marchenkoPasturEdgeScale_of_le {p n : ℕ}
    (hn : 1 ≤ n) (hnp : n ≤ p) :
    edgeScale n (p - n) / (n : ℝ) =
      marchenkoPasturEdgeScale ((p : ℝ) / n) * (n : ℝ) ^ (-(2 / 3 : ℝ)) := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast (le_trans hn hnp)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [edgeScale_def, Nat.add_sub_of_le hnp]
  exact sqrt_edgeScale_div_eq_mpEdgeScale hp' hn'

/-- Unified edge center matching for all `1 ≤ p` and `1 ≤ n` via `min p n` and
`max p n - min p n`. -/
theorem edgeCenter_min_div_eq_marchenkoPasturUpperEdge {p n : ℕ} (hp : 1 ≤ p) (hn : 1 ≤ n) :
    edgeCenter (min p n) (max p n - min p n) / (n : ℝ) =
      marchenkoPasturUpperEdge ((p : ℝ) / n) := by
  rcases le_total p n with hpn | hnp
  · rw [min_eq_left hpn, max_eq_right hpn]
    exact edgeCenter_div_eq_marchenkoPasturUpperEdge hp hpn
  · rw [min_eq_right hnp, max_eq_left hnp]
    exact edgeCenter_div_eq_marchenkoPasturUpperEdge_of_le hn hnp

/-- Unified edge scale matching for all `1 ≤ p` and `1 ≤ n` via `min p n` and
`max p n - min p n`. -/
theorem edgeScale_min_div_eq_marchenkoPasturEdgeScale {p n : ℕ} (hp : 1 ≤ p) (hn : 1 ≤ n) :
    edgeScale (min p n) (max p n - min p n) / (n : ℝ) =
      marchenkoPasturEdgeScale ((p : ℝ) / n) * (n : ℝ) ^ (-(2 / 3 : ℝ)) := by
  rcases le_total p n with hpn | hnp
  · rw [min_eq_left hpn, max_eq_right hpn]
    exact edgeScale_div_eq_marchenkoPasturEdgeScale hp hpn
  · rw [min_eq_right hnp, max_eq_left hnp]
    exact edgeScale_div_eq_marchenkoPasturEdgeScale_of_le hn hnp

end EdgeParameterMatching

/-! ### Part 2: Rayleigh quotient, scaling, transpose equality, and submatrix monotonicity -/

section SpectralBounds

private lemma inner_toEuclideanLin_mul_conjTranspose_self {p n : ℕ}
    (X : Matrix (Fin p) (Fin n) ℂ) (v : EuclideanSpace ℂ (Fin p)) :
    ⟪v, Matrix.toEuclideanLin (X * Xᴴ) v⟫_ℂ =
      ((‖WithLp.toLp 2 (Xᴴ *ᵥ v.ofLp)‖ ^ 2 : ℝ) : ℂ) := by
  have hLHS : ⟪v, Matrix.toEuclideanLin (X * Xᴴ) v⟫_ℂ =
      ∑ i : Fin p, ∑ k : Fin n,
        (X i k * star (v.ofLp i)) * (∑ j : Fin p, star (X j k) * v.ofLp j) := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.toLpLin_apply, RCLike.inner_apply, ← Complex.star_def]
    simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hLHS, Finset.sum_comm, EuclideanSpace.norm_sq_eq, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.sum_mul]
  have hconj : (∑ i : Fin p, X i k * star (v.ofLp i)) =
      star (∑ i : Fin p, star (X i k) * v.ofLp i) := by
    rw [star_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [star_mul, star_star, mul_comm]
  have hk : (WithLp.toLp 2 (Xᴴ *ᵥ v.ofLp)).ofLp k =
      ∑ j : Fin p, star (X j k) * v.ofLp j := by
    simp [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply]
  rw [hconj, hk, Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]

/-- Rayleigh quotient upper bound: for any Hermitian `p × p` matrix `A` (`0 < p`) and any
`v : EuclideanSpace ℂ (Fin p)`,
`Re ⟪v, A v⟫ ≤ hA.eigenvalues₀ ⟨0, _⟩ * ‖v‖ ^ 2`. -/
theorem re_inner_toEuclideanLin_le_eigenvalues₀_zero {p : ℕ} (hp : 0 < p)
    {A : Matrix (Fin p) (Fin p) ℂ} (hA : A.IsHermitian) (v : EuclideanSpace ℂ (Fin p)) :
    (⟪v, Matrix.toEuclideanLin A v⟫_ℂ).re ≤
      hA.eigenvalues₀ ⟨0, by rw [Fintype.card_fin]; exact hp⟩ * ‖v‖ ^ 2 := by
  let b := hA.eigenvectorBasis
  have hv : v = ∑ k : Fin p, ⟪b k, v⟫_ℂ • b k := (b.sum_repr' v).symm
  have hact : ∀ k : Fin p, Matrix.toEuclideanLin A (b k) =
      ((hA.eigenvalues k : ℝ) : ℂ) • b k := fun k ↦ by
    ext i
    have hmv := congr_fun (hA.mulVec_eigenvectorBasis k) i
    simpa only [Matrix.toLpLin_apply, PiLp.smul_apply, Pi.smul_apply, smul_eq_mul,
      Complex.real_smul] using hmv
  have hAv : Matrix.toEuclideanLin A v =
      ∑ k : Fin p, (⟪b k, v⟫_ℂ * ((hA.eigenvalues k : ℝ) : ℂ)) • b k := by
    conv_lhs => rw [hv]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, hact k, smul_smul]
  have hinner : ⟪v, Matrix.toEuclideanLin A v⟫_ℂ =
      ∑ k : Fin p,
        ((hA.eigenvalues k : ℝ) : ℂ) * ((‖⟪b k, v⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    rw [hAv, inner_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [inner_smul_right, ← inner_conj_symm v (b k)]
    have hprod : (starRingEnd ℂ) ⟪b k, v⟫_ℂ * ⟪b k, v⟫_ℂ =
        ((‖⟪b k, v⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.conj_mul', Complex.ofReal_pow]
    calc ⟪b k, v⟫_ℂ * ((hA.eigenvalues k : ℝ) : ℂ) * (starRingEnd ℂ) ⟪b k, v⟫_ℂ
        = ((hA.eigenvalues k : ℝ) : ℂ) *
            ((starRingEnd ℂ) ⟪b k, v⟫_ℂ * ⟪b k, v⟫_ℂ) := by ring
      _ = ((hA.eigenvalues k : ℝ) : ℂ) *
            ((‖⟪b k, v⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by rw [hprod]
  rw [hinner, Complex.re_sum]
  have hterm : ∀ k : Fin p,
      (((hA.eigenvalues k : ℝ) : ℂ) * ((‖⟪b k, v⟫_ℂ‖ ^ 2 : ℝ) : ℂ)).re =
        hA.eigenvalues k * ‖⟪b k, v⟫_ℂ‖ ^ 2 := fun k ↦ by
    rw [← Complex.ofReal_mul, Complex.ofReal_re]
  simp_rw [hterm]
  have hle : ∀ k : Fin p,
      hA.eigenvalues k * ‖⟪b k, v⟫_ℂ‖ ^ 2 ≤
        hA.eigenvalues₀ ⟨0, by rw [Fintype.card_fin]; exact hp⟩ *
          ‖⟪b k, v⟫_ℂ‖ ^ 2 := fun k ↦ by
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [Matrix.IsHermitian.eigenvalues]
    exact hA.eigenvalues₀_antitone (Nat.zero_le _)
  calc ∑ k : Fin p, hA.eigenvalues k * ‖⟪b k, v⟫_ℂ‖ ^ 2
      ≤ ∑ k : Fin p,
          hA.eigenvalues₀ ⟨0, by rw [Fintype.card_fin]; exact hp⟩ *
            ‖⟪b k, v⟫_ℂ‖ ^ 2 :=
        Finset.sum_le_sum fun k _ ↦ hle k
    _ = hA.eigenvalues₀ ⟨0, by rw [Fintype.card_fin]; exact hp⟩ *
          ∑ k : Fin p, ‖⟪b k, v⟫_ℂ‖ ^ 2 := (Finset.mul_sum _ _ _).symm
    _ = hA.eigenvalues₀ ⟨0, by rw [Fintype.card_fin]; exact hp⟩ * ‖v‖ ^ 2 := by
        rw [b.sum_sq_norm_inner_right v]

/-- Operator-norm Rayleigh bound for `X * Xᴴ`: for any `v : EuclideanSpace ℂ (Fin p)` (`0 < p`),
`‖Xᴴ *ᵥ v‖² ≤ λ_max(X * Xᴴ) * ‖v‖²`. -/
theorem norm_sq_conjTranspose_mulVec_le_eigenvalues₀_zero {p n : ℕ} (hp : 0 < p)
    (X : Matrix (Fin p) (Fin n) ℂ) (v : EuclideanSpace ℂ (Fin p)) :
    ‖WithLp.toLp 2 (Xᴴ *ᵥ v.ofLp)‖ ^ 2 ≤
      (Matrix.isHermitian_mul_conjTranspose_self X).eigenvalues₀
        ⟨0, by rw [Fintype.card_fin]; exact hp⟩ * ‖v‖ ^ 2 := by
  have h := re_inner_toEuclideanLin_le_eigenvalues₀_zero hp
    (Matrix.isHermitian_mul_conjTranspose_self X) v
  rwa [inner_toEuclideanLin_mul_conjTranspose_self X v, Complex.ofReal_re] at h

private lemma exists_unit_vec_norm_sq_conjTranspose_mulVec {p n : ℕ} (hp : 0 < p)
    (X : Matrix (Fin p) (Fin n) ℂ) :
    ∃ u : EuclideanSpace ℂ (Fin p), ‖u‖ = 1 ∧
      Matrix.toEuclideanLin (X * Xᴴ) u =
        (((Matrix.isHermitian_mul_conjTranspose_self X).eigenvalues₀
          ⟨0, by rw [Fintype.card_fin]; exact hp⟩ : ℝ) : ℂ) • u ∧
      ‖WithLp.toLp 2 (Xᴴ *ᵥ u.ofLp)‖ ^ 2 =
        (Matrix.isHermitian_mul_conjTranspose_self X).eigenvalues₀
          ⟨0, by rw [Fintype.card_fin]; exact hp⟩ := by
  let hH := Matrix.isHermitian_mul_conjTranspose_self X
  refine ⟨spikedTopEigenvector (X * Xᴴ) hH 0, norm_spikedTopEigenvector hH hp,
    toEuclideanLin_spikedTopEigenvector hH hp, ?_⟩
  have hu_norm := norm_spikedTopEigenvector hH hp
  have hu_eig := toEuclideanLin_spikedTopEigenvector hH hp
  have hin := congr_arg Complex.re
    (inner_toEuclideanLin_mul_conjTranspose_self X (spikedTopEigenvector (X * Xᴴ) hH 0))
  rw [Complex.ofReal_re, hu_eig, inner_smul_right, inner_self_eq_norm_sq_to_K, hu_norm] at hin
  simpa using hin.symm

private lemma eigenvalues₀_zero_mul_conjTranspose_le_conjTranspose_mul {p n : ℕ}
    (hp : 0 < p) (hn : 0 < n) (X : Matrix (Fin p) (Fin n) ℂ) :
    (Matrix.isHermitian_mul_conjTranspose_self X).eigenvalues₀
        ⟨0, by rw [Fintype.card_fin]; exact hp⟩ ≤
      (Matrix.isHermitian_mul_conjTranspose_self Xᴴ).eigenvalues₀
        ⟨0, by rw [Fintype.card_fin]; exact hn⟩ := by
  obtain ⟨u, hu_norm, hu_eig, hu_sq⟩ := exists_unit_vec_norm_sq_conjTranspose_mulVec hp X
  set lam : ℝ := (Matrix.isHermitian_mul_conjTranspose_self X).eigenvalues₀
    ⟨0, by rw [Fintype.card_fin]; exact hp⟩
  have hlam_nn : 0 ≤ lam := by rw [← hu_sq]; positivity
  by_cases hlam0 : lam = 0
  · obtain ⟨w, _, _, hw_sq⟩ := exists_unit_vec_norm_sq_conjTranspose_mulVec hn Xᴴ
    rw [hlam0, ← hw_sq]; positivity
  · have hlam_pos : 0 < lam := lt_of_le_of_ne hlam_nn (Ne.symm hlam0)
    let w : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 (Xᴴ *ᵥ u.ofLp)
    have hw_sq : ‖w‖ ^ 2 = lam := hu_sq
    have hXw : WithLp.toLp 2 (Xᴴᴴ *ᵥ w.ofLp) = (lam : ℂ) • u := by
      ext i
      have h1 : (Xᴴᴴ *ᵥ w.ofLp) i = ((X * Xᴴ) *ᵥ u.ofLp) i := by
        simp [w, Matrix.mulVec_mulVec]
      have h2 := congr_arg (fun z : EuclideanSpace ℂ (Fin p) ↦ z.ofLp i) hu_eig
      rw [Matrix.toLpLin_apply] at h2
      change (Xᴴᴴ *ᵥ w.ofLp) i = (lam : ℂ) * u.ofLp i
      rw [h1]
      exact h2
    have hXw_sq : ‖WithLp.toLp 2 (Xᴴᴴ *ᵥ w.ofLp)‖ ^ 2 = lam ^ 2 := by
      rw [hXw, norm_smul, Complex.norm_real, Real.norm_of_nonneg hlam_nn, hu_norm, mul_one]
    have hray := norm_sq_conjTranspose_mulVec_le_eigenvalues₀_zero hn Xᴴ w
    rw [hXw_sq, hw_sq] at hray
    nlinarith

/-- **Exact transpose largest-eigenvalue equality**: for all `0 < p`, `0 < n`, and
`X : Matrix (Fin p) (Fin n) ℂ`, `λ_max(X * Xᴴ) = λ_max(Xᴴ * X)`. -/
theorem eigenvalues₀_zero_mul_conjTranspose_eq_conjTranspose_mul {p n : ℕ}
    (hp : 0 < p) (hn : 0 < n) (X : Matrix (Fin p) (Fin n) ℂ) :
    (Matrix.isHermitian_mul_conjTranspose_self X).eigenvalues₀
        ⟨0, by rw [Fintype.card_fin]; exact hp⟩ =
      (Matrix.isHermitian_mul_conjTranspose_self Xᴴ).eigenvalues₀
        ⟨0, by rw [Fintype.card_fin]; exact hn⟩ := by
  refine le_antisymm (eigenvalues₀_zero_mul_conjTranspose_le_conjTranspose_mul hp hn X) ?_
  have h := eigenvalues₀_zero_mul_conjTranspose_le_conjTranspose_mul hn hp Xᴴ
  have hXX : (Matrix.isHermitian_mul_conjTranspose_self Xᴴᴴ).eigenvalues₀
      ⟨0, by rw [Fintype.card_fin]; exact hp⟩ =
      (Matrix.isHermitian_mul_conjTranspose_self X).eigenvalues₀
        ⟨0, by rw [Fintype.card_fin]; exact hp⟩ := by
    congr 1; simp
  linarith

/-- **Scaling identity for `λ_max`**: for `0 < p` and any `c : ℂ`,
`λ_max((c • X) * (c • X)ᴴ) = ‖c‖ ^ 2 * λ_max(X * Xᴴ)`. -/
theorem eigenvalues₀_zero_smul_mul_conjTranspose {p n : ℕ} (hp : 0 < p)
    (c : ℂ) (X : Matrix (Fin p) (Fin n) ℂ) :
    (Matrix.isHermitian_mul_conjTranspose_self (c • X)).eigenvalues₀
        ⟨0, by rw [Fintype.card_fin]; exact hp⟩ =
      ‖c‖ ^ 2 * (Matrix.isHermitian_mul_conjTranspose_self X).eigenvalues₀
        ⟨0, by rw [Fintype.card_fin]; exact hp⟩ := by
  have hnorm_smul : ∀ v : EuclideanSpace ℂ (Fin p),
      ‖WithLp.toLp 2 ((c • X)ᴴ *ᵥ v.ofLp)‖ ^ 2 =
        ‖c‖ ^ 2 * ‖WithLp.toLp 2 (Xᴴ *ᵥ v.ofLp)‖ ^ 2 := fun v ↦ by
    have heq : WithLp.toLp 2 ((c • X)ᴴ *ᵥ v.ofLp) =
        (star c) • WithLp.toLp 2 (Xᴴ *ᵥ v.ofLp) := by
      ext j
      simp [Matrix.conjTranspose_smul, Matrix.smul_mulVec]
    rw [heq, norm_smul, mul_pow, norm_star]
  refine le_antisymm ?_ ?_
  · obtain ⟨u, hu_norm, _, hu_sq⟩ := exists_unit_vec_norm_sq_conjTranspose_mulVec hp (c • X)
    rw [← hu_sq, hnorm_smul]
    have hray := norm_sq_conjTranspose_mulVec_le_eigenvalues₀_zero hp X u
    rw [hu_norm, one_pow, mul_one] at hray
    exact mul_le_mul_of_nonneg_left hray (sq_nonneg _)
  · obtain ⟨u, hu_norm, _, hu_sq⟩ := exists_unit_vec_norm_sq_conjTranspose_mulVec hp X
    have hray := norm_sq_conjTranspose_mulVec_le_eigenvalues₀_zero hp (c • X) u
    rw [hu_norm, one_pow, mul_one, hnorm_smul, hu_sq] at hray
    exact hray

/-- **Deterministic submatrix monotonicity**: for `0 < p₁ ≤ p₂`, `n₁ ≤ n₂`, and
`X' := X.submatrix (Fin.castLE hp) (Fin.castLE hn)`,
`λ_max(X' * X'ᴴ) ≤ λ_max(X * Xᴴ)`. -/
theorem eigenvalues₀_zero_submatrix_mul_conjTranspose_le {p₁ p₂ n₁ n₂ : ℕ}
    (hp₁ : 0 < p₁) (hp : p₁ ≤ p₂) (hn : n₁ ≤ n₂)
    (X : Matrix (Fin p₂) (Fin n₂) ℂ) :
    (Matrix.isHermitian_mul_conjTranspose_self
        (X.submatrix (Fin.castLE hp) (Fin.castLE hn))).eigenvalues₀
        ⟨0, by rw [Fintype.card_fin]; exact hp₁⟩ ≤
      (Matrix.isHermitian_mul_conjTranspose_self X).eigenvalues₀
        ⟨0, by rw [Fintype.card_fin]; exact lt_of_lt_of_le hp₁ hp⟩ := by
  let X' := X.submatrix (Fin.castLE hp) (Fin.castLE hn)
  obtain ⟨u, hu_norm, _, hu_sq⟩ := exists_unit_vec_norm_sq_conjTranspose_mulVec hp₁ X'
  let uPad : EuclideanSpace ℂ (Fin p₂) := WithLp.toLp 2 fun i : Fin p₂ ↦
    if h : i.val < p₁ then u.ofLp ⟨i.val, h⟩ else 0
  have huPad_norm_sq : ‖uPad‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hsplit : ∑ i : Fin p₂, ‖uPad.ofLp i‖ ^ 2 =
        ∑ i ∈ Finset.univ.filter (fun i : Fin p₂ ↦ i.val < p₁),
          ‖uPad.ofLp i‖ ^ 2 := by
      rw [← Finset.sum_subset
        (Finset.filter_subset (fun i : Fin p₂ ↦ i.val < p₁) Finset.univ)]
      intro i _ hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp [uPad, hi]
    rw [hsplit]
    have hbij :
        ∑ i ∈ Finset.univ.filter (fun i : Fin p₂ ↦ i.val < p₁), ‖uPad.ofLp i‖ ^ 2 =
        ∑ i : Fin p₁, ‖u.ofLp i‖ ^ 2 := by
      refine (Finset.sum_nbij (fun i : Fin p₁ ↦ Fin.castLE hp i) ?_ ?_ ?_ ?_).symm
      · intro i _; simp [Fin.castLE]
      · intro a _ b _ hab; exact Fin.ext (by simpa [Fin.castLE] using congr_arg Fin.val hab)
      · intro i hi
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact ⟨⟨i.val, hi⟩, Finset.mem_coe.mpr (Finset.mem_univ _), Fin.ext rfl⟩
      · intro i _; simp [uPad, Fin.castLE]
    rw [hbij, ← EuclideanSpace.norm_sq_eq, hu_norm, one_pow]
  have hcoord : ∀ j : Fin n₁,
      (Xᴴ *ᵥ uPad.ofLp) (Fin.castLE hn j) = (X'ᴴ *ᵥ u.ofLp) j := fun j ↦ by
    simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, X', Matrix.submatrix_apply]
    have hsplit : ∑ i : Fin p₂, star (X i (Fin.castLE hn j)) * uPad.ofLp i =
        ∑ i ∈ Finset.univ.filter (fun i : Fin p₂ ↦ i.val < p₁),
          star (X i (Fin.castLE hn j)) * uPad.ofLp i := by
      rw [← Finset.sum_subset
        (Finset.filter_subset (fun i : Fin p₂ ↦ i.val < p₁) Finset.univ)]
      intro i _ hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp [uPad, hi]
    rw [hsplit]
    refine (Finset.sum_nbij (fun i : Fin p₁ ↦ Fin.castLE hp i) ?_ ?_ ?_ ?_).symm
    · intro i _; simp [Fin.castLE]
    · intro a _ b _ hab; exact Fin.ext (by simpa [Fin.castLE] using congr_arg Fin.val hab)
    · intro i hi
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact ⟨⟨i.val, hi⟩, Finset.mem_coe.mpr (Finset.mem_univ _), Fin.ext rfl⟩
    · intro i _; simp [uPad, Fin.castLE]
  have hnorm_le : ‖WithLp.toLp 2 (X'ᴴ *ᵥ u.ofLp)‖ ^ 2 ≤
      ‖WithLp.toLp 2 (Xᴴ *ᵥ uPad.ofLp)‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    calc ∑ j : Fin n₁, ‖(X'ᴴ *ᵥ u.ofLp) j‖ ^ 2
        = ∑ j : Fin n₁, ‖(Xᴴ *ᵥ uPad.ofLp) (Fin.castLE hn j)‖ ^ 2 :=
          Finset.sum_congr rfl fun j _ ↦ by rw [hcoord j]
      _ = ∑ j ∈ Finset.univ.image (Fin.castLE hn), ‖(Xᴴ *ᵥ uPad.ofLp) j‖ ^ 2 := by
          rw [Finset.sum_image]
          intro a _ b _ hab
          exact Fin.ext (by simpa [Fin.castLE] using congr_arg Fin.val hab)
      _ ≤ ∑ j : Fin n₂, ‖(Xᴴ *ᵥ uPad.ofLp) j‖ ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
  have hray := norm_sq_conjTranspose_mulVec_le_eigenvalues₀_zero
    (lt_of_lt_of_le hp₁ hp) X uPad
  rw [huPad_norm_sq, mul_one] at hray
  exact hu_sq.symm.trans_le (hnorm_le.trans hray)

/-- Real-matrix transpose largest-eigenvalue equality after casting entries to `ℂ`. -/
theorem eigenvalues₀_zero_real_transpose_eq {p n : ℕ} (hp : 0 < p) (hn : 0 < n)
    (X : Matrix (Fin p) (Fin n) ℝ) :
    (Matrix.isHermitian_mul_conjTranspose_self (X.map Complex.ofReal)).eigenvalues₀
        ⟨0, by rw [Fintype.card_fin]; exact hp⟩ =
      (Matrix.isHermitian_mul_conjTranspose_self (Xᵀ.map Complex.ofReal)).eigenvalues₀
        ⟨0, by rw [Fintype.card_fin]; exact hn⟩ := by
  have hct : Xᵀ.map Complex.ofReal = (X.map Complex.ofReal)ᴴ := by
    ext i j; simp [Matrix.conjTranspose_apply]
  rw [hct]
  exact eigenvalues₀_zero_mul_conjTranspose_eq_conjTranspose_mul hp hn (X.map Complex.ofReal)

/-- Real-matrix submatrix monotonicity after casting entries to `ℂ`. -/
theorem eigenvalues₀_zero_real_submatrix_le {p₁ p₂ n₁ n₂ : ℕ}
    (hp₁ : 0 < p₁) (hp : p₁ ≤ p₂) (hn : n₁ ≤ n₂)
    (X : Matrix (Fin p₂) (Fin n₂) ℝ) :
    (Matrix.isHermitian_mul_conjTranspose_self
        ((X.submatrix (Fin.castLE hp) (Fin.castLE hn)).map Complex.ofReal)).eigenvalues₀
        ⟨0, by rw [Fintype.card_fin]; exact hp₁⟩ ≤
      (Matrix.isHermitian_mul_conjTranspose_self (X.map Complex.ofReal)).eigenvalues₀
        ⟨0, by rw [Fintype.card_fin]; exact lt_of_lt_of_le hp₁ hp⟩ := by
  have hsub : (X.submatrix (Fin.castLE hp) (Fin.castLE hn)).map Complex.ofReal =
      (X.map Complex.ofReal).submatrix (Fin.castLE hp) (Fin.castLE hn) := rfl
  rw [hsub]
  exact eigenvalues₀_zero_submatrix_mul_conjTranspose_le hp₁ hp hn (X.map Complex.ofReal)

end SpectralBounds

/-! ### Part 3: Measure-theoretic pushforwards and Wishart CDF monotonicity/symmetry -/

section MeasurePushforwards

/-- Uncurrying a product measure on `Fin p → Fin n → α` yields the product measure on
`Fin p × Fin n → α`. -/
theorem map_pi_uncurry {α : Type*} [MeasurableSpace α] (p n : ℕ)
    (ν : Measure α) [IsProbabilityMeasure ν] :
    (Measure.pi fun _ : Fin p ↦ Measure.pi fun _ : Fin n ↦ ν).map
        (fun X : Fin p → Fin n → α ↦ fun ij : Fin p × Fin n ↦ X ij.1 ij.2) =
      Measure.pi fun _ : Fin p × Fin n ↦ ν := by
  have hmeas : Measurable (fun X : Fin p → Fin n → α ↦
      fun ij : Fin p × Fin n ↦ X ij.1 ij.2) :=
    measurable_pi_iff.mpr fun ij ↦ (measurable_pi_apply ij.2).comp (measurable_pi_apply ij.1)
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
  have hpre : (fun X : Fin p → Fin n → α ↦ fun ij : Fin p × Fin n ↦ X ij.1 ij.2) ⁻¹'
      Set.univ.pi s = Set.univ.pi (fun i : Fin p ↦ Set.univ.pi (fun j : Fin n ↦ s (i, j))) := by
    ext X
    simp only [Set.mem_preimage, Set.mem_univ_pi, Prod.forall]
  rw [hpre, Measure.pi_pi]
  simp_rw [Measure.pi_pi]
  exact (Fintype.prod_prod_type fun ij : Fin p × Fin n ↦ ν (s ij)).symm

private lemma map_pi_castLE {α : Type*} [MeasurableSpace α] {n₁ n₂ : ℕ} (hn : n₁ ≤ n₂)
    (ν : Measure α) [IsProbabilityMeasure ν] :
    (Measure.pi fun _ : Fin n₂ ↦ ν).map
        (fun v : Fin n₂ → α ↦ fun j : Fin n₁ ↦ v (Fin.castLE hn j)) =
      Measure.pi fun _ : Fin n₁ ↦ ν := by
  have hmeas : Measurable (fun v : Fin n₂ → α ↦ fun j : Fin n₁ ↦ v (Fin.castLE hn j)) :=
    measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (Fin.castLE hn j)
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
  let t : Fin n₂ → Set α := fun j ↦ if h : j.val < n₁ then s ⟨j.val, h⟩ else Set.univ
  have hpre :
      (fun v : Fin n₂ → α ↦ fun j : Fin n₁ ↦ v (Fin.castLE hn j)) ⁻¹' Set.univ.pi s =
      Set.univ.pi t := by
    ext v
    simp only [Set.mem_preimage, Set.mem_univ_pi, t]
    constructor
    · intro hv j
      by_cases h : j.val < n₁
      · simp only [h, ↓reduceDIte]
        exact hv ⟨j.val, h⟩
      · simp [h]
    · intro hv j
      have h := hv (Fin.castLE hn j)
      simpa [Fin.castLE] using h
  rw [hpre, Measure.pi_pi]
  have hprod : ∏ j : Fin n₂, ν (t j) =
      ∏ j ∈ Finset.univ.filter (fun j : Fin n₂ ↦ j.val < n₁), ν (t j) := by
    rw [← Finset.prod_subset
      (Finset.filter_subset (fun j : Fin n₂ ↦ j.val < n₁) Finset.univ)]
    intro j _ hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    simp [t, hj]
  rw [hprod]
  refine (Finset.prod_nbij (fun j : Fin n₁ ↦ Fin.castLE hn j) ?_ ?_ ?_ ?_).symm
  · intro j _; simp [Fin.castLE]
  · intro a _ b _ hab; exact Fin.ext (by simpa [Fin.castLE] using congr_arg Fin.val hab)
  · intro j hj
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact ⟨⟨j.val, hj⟩, Finset.mem_coe.mpr (Finset.mem_univ _), Fin.ext rfl⟩
  · intro j _; simp [t, Fin.castLE]

private lemma map_pi_submatrix {α : Type*} [MeasurableSpace α] {p₁ p₂ n₁ n₂ : ℕ}
    (hp : p₁ ≤ p₂) (hn : n₁ ≤ n₂) (ν : Measure α) [IsProbabilityMeasure ν] :
    (Measure.pi fun _ : Fin p₂ ↦ Measure.pi fun _ : Fin n₂ ↦ ν).map
        (fun X : Fin p₂ → Fin n₂ → α ↦
          fun (i : Fin p₁) (j : Fin n₁) ↦ X (Fin.castLE hp i) (Fin.castLE hn j)) =
      Measure.pi fun _ : Fin p₁ ↦ Measure.pi fun _ : Fin n₁ ↦ ν := by
  let rowRestr : (Fin p₂ → Fin n₂ → α) → (Fin p₁ → Fin n₂ → α) :=
    fun X i ↦ X (Fin.castLE hp i)
  let colRestr : (Fin n₂ → α) → (Fin n₁ → α) := fun v j ↦ v (Fin.castLE hn j)
  have hrow_meas : Measurable rowRestr :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (Fin.castLE hp i)
  have hcol_meas : Measurable colRestr :=
    measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (Fin.castLE hn j)
  have hcomp : (fun X : Fin p₂ → Fin n₂ → α ↦
      fun (i : Fin p₁) (j : Fin n₁) ↦ X (Fin.castLE hp i) (Fin.castLE hn j)) =
      (fun Y : Fin p₁ → Fin n₂ → α ↦ fun i ↦ colRestr (Y i)) ∘ rowRestr := rfl
  have hmp_col :
      MeasurePreserving (fun Y : Fin p₁ → Fin n₂ → α ↦ fun i ↦ colRestr (Y i))
        (Measure.pi fun _ : Fin p₁ ↦ Measure.pi fun _ : Fin n₂ ↦ ν)
        (Measure.pi fun _ : Fin p₁ ↦ Measure.pi fun _ : Fin n₁ ↦ ν) :=
    MeasureTheory.measurePreserving_pi _ _ fun _ ↦ ⟨hcol_meas, map_pi_castLE hn ν⟩
  rw [hcomp, ← Measure.map_map hmp_col.measurable hrow_meas, map_pi_castLE hp, hmp_col.map_eq]

private lemma map_pi_transpose {α : Type*} [MeasurableSpace α] (p n : ℕ)
    (ν : Measure α) [IsProbabilityMeasure ν] :
    (Measure.pi fun _ : Fin p ↦ Measure.pi fun _ : Fin n ↦ ν).map
        (fun (X : Fin p → Fin n → α) (j : Fin n) (i : Fin p) ↦ X i j) =
      Measure.pi fun _ : Fin n ↦ Measure.pi fun _ : Fin p ↦ ν := by
  let uncurry₁ : (Fin p → Fin n → α) → (Fin p × Fin n → α) := fun X ij ↦ X ij.1 ij.2
  let uncurry₂ : (Fin n → Fin p → α) → (Fin n × Fin p → α) := fun Y ji ↦ Y ji.1 ji.2
  let curry₂ : (Fin n × Fin p → α) → (Fin n → Fin p → α) := fun f i j ↦ f (i, j)
  let swap : (Fin p × Fin n → α) → (Fin n × Fin p → α) := fun f ji ↦ f (ji.2, ji.1)
  have hu₁_meas : Measurable uncurry₁ :=
    measurable_pi_iff.mpr fun ij ↦ (measurable_pi_apply ij.2).comp (measurable_pi_apply ij.1)
  have hu₂_meas : Measurable uncurry₂ :=
    measurable_pi_iff.mpr fun ji ↦ (measurable_pi_apply ji.2).comp (measurable_pi_apply ji.1)
  have hswap_meas : Measurable swap :=
    measurable_pi_iff.mpr fun ji ↦ measurable_pi_apply (ji.2, ji.1)
  have hc_meas : Measurable curry₂ :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (i, j)
  have hmp_swap : MeasurePreserving swap (Measure.pi fun _ : Fin p × Fin n ↦ ν)
      (Measure.pi fun _ : Fin n × Fin p ↦ ν) :=
    MeasureTheory.measurePreserving_piCongrLeft (fun _ : Fin n × Fin p ↦ ν) (Equiv.prodComm _ _)
  have hmp_curry : MeasurePreserving curry₂ (Measure.pi fun _ : Fin n × Fin p ↦ ν)
      (Measure.pi fun _ : Fin n ↦ Measure.pi fun _ : Fin p ↦ ν) := by
    refine ⟨hc_meas, ?_⟩
    rw [← map_pi_uncurry n p ν, Measure.map_map hc_meas hu₂_meas]
    have hid : curry₂ ∘ uncurry₂ = id := funext fun _ ↦ rfl
    rw [hid, Measure.map_id]
  have hcomp : (fun (X : Fin p → Fin n → α) (j : Fin n) (i : Fin p) ↦ X i j) =
      curry₂ ∘ swap ∘ uncurry₁ := rfl
  rw [hcomp, ← Measure.map_map hc_meas (hswap_meas.comp hu₁_meas),
    ← Measure.map_map hswap_meas hu₁_meas, map_pi_uncurry p n ν,
    hmp_swap.map_eq, hmp_curry.map_eq]

/-- Under `stdRealMatrixMeasure p₂ n₂`, taking a leading `p₁ × n₁` submatrix pushes forward
to `stdRealMatrixMeasure p₁ n₁`. -/
theorem map_submatrix_stdRealMatrixMeasure {p₁ p₂ n₁ n₂ : ℕ}
    (hp : p₁ ≤ p₂) (hn : n₁ ≤ n₂) :
    (stdRealMatrixMeasure p₂ n₂).map
        (fun X : Matrix (Fin p₂) (Fin n₂) ℝ ↦ X.submatrix (Fin.castLE hp) (Fin.castLE hn)) =
      stdRealMatrixMeasure p₁ n₁ := by
  simp only [stdRealMatrixMeasure_def, stdRealVecMeasure_def]
  exact map_pi_submatrix hp hn (gaussianReal 0 1)

/-- Under `stdComplexMatrixMeasure p₂ n₂`, taking a leading `p₁ × n₁` submatrix pushes
forward to `stdComplexMatrixMeasure p₁ n₁`. -/
theorem map_submatrix_stdComplexMatrixMeasure {p₁ p₂ n₁ n₂ : ℕ}
    (hp : p₁ ≤ p₂) (hn : n₁ ≤ n₂) :
    (stdComplexMatrixMeasure p₂ n₂).map
        (fun X : Matrix (Fin p₂) (Fin n₂) ℂ ↦ X.submatrix (Fin.castLE hp) (Fin.castLE hn)) =
      stdComplexMatrixMeasure p₁ n₁ := by
  simp only [stdComplexMatrixMeasure_def, stdComplexVecMeasure_def]
  exact map_pi_submatrix hp hn stdComplexGaussian

/-- Transpose invariance of `stdRealMatrixMeasure`: pushing forward by `Matrix.transpose` yields
`stdRealMatrixMeasure n p`. -/
theorem map_transpose_stdRealMatrixMeasure (p n : ℕ) :
    (stdRealMatrixMeasure p n).map
        (Matrix.transpose : Matrix (Fin p) (Fin n) ℝ → Matrix (Fin n) (Fin p) ℝ) =
      stdRealMatrixMeasure n p := by
  simp only [stdRealMatrixMeasure_def, stdRealVecMeasure_def]
  exact map_pi_transpose p n (gaussianReal 0 1)

private lemma map_star_stdComplexGaussian :
    stdComplexGaussian.map (star : ℂ → ℂ) = stdComplexGaussian := by
  have hpair_meas : Measurable (fun p : ℝ × ℝ ↦ (⟨p.1, p.2⟩ : ℂ)) := by
    have h : (fun p : ℝ × ℝ ↦ (⟨p.1, p.2⟩ : ℂ)) =
        fun p ↦ (p.1 : ℂ) + (p.2 : ℂ) * Complex.I := by
      ext ⟨a, b⟩; simp [Complex.ext_iff]
    rw [h]; fun_prop
  have hneg : (gaussianReal 0 1).map (fun x : ℝ ↦ -x) = gaussianReal 0 1 := by
    simpa using gaussianReal_map_neg (μ := 0) (v := 1)
  have hprod_mp : MeasurePreserving (Prod.map id (fun x : ℝ ↦ -x))
      ((gaussianReal 0 1).prod (gaussianReal 0 1))
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    (MeasurePreserving.id _).prod ⟨measurable_neg, hneg⟩
  rw [stdComplexGaussian_def, Measure.map_map continuous_star.measurable hpair_meas]
  have hcomp : (star : ℂ → ℂ) ∘ (fun p : ℝ × ℝ ↦ (⟨p.1, p.2⟩ : ℂ)) =
      (fun p : ℝ × ℝ ↦ (⟨p.1, p.2⟩ : ℂ)) ∘ Prod.map id (fun x : ℝ ↦ -x) := by
    ext ⟨a, b⟩; rfl
  rw [hcomp, ← Measure.map_map hpair_meas hprod_mp.measurable, hprod_mp.map_eq]

/-- Conjugate-transpose invariance of `stdComplexMatrixMeasure`: pushing forward by
`Matrix.conjTranspose` yields `stdComplexMatrixMeasure n p`. -/
theorem map_conjTranspose_stdComplexMatrixMeasure (p n : ℕ) :
    (stdComplexMatrixMeasure p n).map
        (Matrix.conjTranspose : Matrix (Fin p) (Fin n) ℂ → Matrix (Fin n) (Fin p) ℂ) =
      stdComplexMatrixMeasure n p := by
  have htr : (Measure.pi fun _ : Fin p ↦ Measure.pi fun _ : Fin n ↦ stdComplexGaussian).map
      (fun (X : Fin p → Fin n → ℂ) (j : Fin n) (i : Fin p) ↦ X i j) =
      Measure.pi fun _ : Fin n ↦ Measure.pi fun _ : Fin p ↦ stdComplexGaussian :=
    map_pi_transpose p n stdComplexGaussian
  have hmap_row : MeasurePreserving (fun (v : Fin p → ℂ) (i : Fin p) ↦ star (v i))
      (Measure.pi fun _ : Fin p ↦ stdComplexGaussian)
      (Measure.pi fun _ : Fin p ↦ stdComplexGaussian) :=
    MeasureTheory.measurePreserving_pi
      (fun _ : Fin p ↦ stdComplexGaussian) (fun _ : Fin p ↦ stdComplexGaussian)
      (f := fun _ ↦ (star : ℂ → ℂ)) fun _ ↦
        ⟨continuous_star.measurable, map_star_stdComplexGaussian⟩
  have hmap_star : MeasurePreserving
      (fun (Y : Fin n → Fin p → ℂ) (j : Fin n) (i : Fin p) ↦ star (Y j i))
      (Measure.pi fun _ : Fin n ↦ Measure.pi fun _ : Fin p ↦ stdComplexGaussian)
      (Measure.pi fun _ : Fin n ↦ Measure.pi fun _ : Fin p ↦ stdComplexGaussian) :=
    MeasureTheory.measurePreserving_pi
      (fun _ : Fin n ↦ Measure.pi fun _ : Fin p ↦ stdComplexGaussian)
      (fun _ : Fin n ↦ Measure.pi fun _ : Fin p ↦ stdComplexGaussian)
      (f := fun _ (v : Fin p → ℂ) (i : Fin p) ↦ star (v i)) fun _ ↦ hmap_row
  have htr_meas :
      Measurable (fun (X : Fin p → Fin n → ℂ) (j : Fin n) (i : Fin p) ↦ X i j) :=
    measurable_pi_iff.mpr fun j ↦ measurable_pi_iff.mpr fun i ↦
      (measurable_pi_apply j).comp (measurable_pi_apply i)
  have hcomp : (fun (X : Fin p → Fin n → ℂ) (j : Fin n) (i : Fin p) ↦ star (X i j)) =
      (fun (Y : Fin n → Fin p → ℂ) (j : Fin n) (i : Fin p) ↦ star (Y j i)) ∘
        (fun (X : Fin p → Fin n → ℂ) (j : Fin n) (i : Fin p) ↦ X i j) := rfl
  have hmain : (Measure.pi fun _ : Fin p ↦ Measure.pi fun _ : Fin n ↦ stdComplexGaussian).map
      (fun (X : Fin p → Fin n → ℂ) (j : Fin n) (i : Fin p) ↦ star (X i j)) =
      Measure.pi fun _ : Fin n ↦ Measure.pi fun _ : Fin p ↦ stdComplexGaussian := by
    rw [hcomp, ← Measure.map_map hmap_star.measurable htr_meas, htr, hmap_star.map_eq]
  simp only [stdComplexMatrixMeasure_def, stdComplexVecMeasure_def]
  exact hmain

private lemma measurable_real_maxEig (p n : ℕ) (hp : 0 < p) :
    Measurable (fun X : Matrix (Fin p) (Fin n) ℝ ↦
      (Matrix.isHermitian_mul_conjTranspose_self (X.map Complex.ofReal)).eigenvalues₀
        ⟨0, by rw [Fintype.card_fin]; exact hp⟩) := by
  have hcont_mat : Continuous (fun X : Matrix (Fin p) (Fin n) ℝ ↦
      X.map Complex.ofReal * (X.map Complex.ofReal)ᴴ) := by
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.map_apply]; fun_prop
  exact (continuous_apply _).measurable.comp
    (continuous_eigenvalues₀_of_continuous hcont_mat
      (fun X ↦ Matrix.isHermitian_mul_conjTranspose_self (X.map Complex.ofReal))).measurable

private lemma measurable_complex_maxEig (p n : ℕ) (hp : 0 < p) :
    Measurable (fun X : Matrix (Fin p) (Fin n) ℂ ↦
      (Matrix.isHermitian_mul_conjTranspose_self X).eigenvalues₀
        ⟨0, by rw [Fintype.card_fin]; exact hp⟩) := by
  have hcont_mat : Continuous (fun X : Matrix (Fin p) (Fin n) ℂ ↦ X * Xᴴ) := by
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]; fun_prop
  exact (continuous_apply _).measurable.comp
    (continuous_eigenvalues₀_of_continuous hcont_mat
      (fun X ↦ Matrix.isHermitian_mul_conjTranspose_self X)).measurable

/-- Real Wishart largest-eigenvalue CDF is antitone in matrix dimensions `(p, n)`. -/
theorem stdRealMatrixMeasure_eigenvalues₀_max_le_anti {p₁ p₂ n₁ n₂ : ℕ}
    (hp₁ : 0 < p₁) (hp : p₁ ≤ p₂) (hn : n₁ ≤ n₂) (t : ℝ) :
    (stdRealMatrixMeasure p₂ n₂).real
        {X | (Matrix.isHermitian_mul_conjTranspose_self (X.map Complex.ofReal)).eigenvalues₀
          ⟨0, by rw [Fintype.card_fin]; exact lt_of_lt_of_le hp₁ hp⟩ ≤ t} ≤
      (stdRealMatrixMeasure p₁ n₁).real
        {X | (Matrix.isHermitian_mul_conjTranspose_self (X.map Complex.ofReal)).eigenvalues₀
          ⟨0, by rw [Fintype.card_fin]; exact hp₁⟩ ≤ t} := by
  have hmeas_sub : Measurable (fun X : Matrix (Fin p₂) (Fin n₂) ℝ ↦
      X.submatrix (Fin.castLE hp) (Fin.castLE hn)) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦
      (measurable_pi_apply (Fin.castLE hn j)).comp (measurable_pi_apply (Fin.castLE hp i))
  have hS : MeasurableSet {X : Matrix (Fin p₁) (Fin n₁) ℝ |
      (Matrix.isHermitian_mul_conjTranspose_self (X.map Complex.ofReal)).eigenvalues₀
        ⟨0, by rw [Fintype.card_fin]; exact hp₁⟩ ≤ t} :=
    measurableSet_le (measurable_real_maxEig p₁ n₁ hp₁) measurable_const
  rw [← map_submatrix_stdRealMatrixMeasure hp hn, Measure.real_def, Measure.real_def,
    Measure.map_apply hmeas_sub hS]
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun X hX ↦ ?_)
  exact (eigenvalues₀_zero_real_submatrix_le hp₁ hp hn X).trans hX

/-- Complex Wishart largest-eigenvalue CDF is antitone in matrix dimensions `(p, n)`. -/
theorem stdComplexMatrixMeasure_eigenvalues₀_max_le_anti {p₁ p₂ n₁ n₂ : ℕ}
    (hp₁ : 0 < p₁) (hp : p₁ ≤ p₂) (hn : n₁ ≤ n₂) (t : ℝ) :
    (stdComplexMatrixMeasure p₂ n₂).real
        {X | (Matrix.isHermitian_mul_conjTranspose_self X).eigenvalues₀
          ⟨0, by rw [Fintype.card_fin]; exact lt_of_lt_of_le hp₁ hp⟩ ≤ t} ≤
      (stdComplexMatrixMeasure p₁ n₁).real
        {X | (Matrix.isHermitian_mul_conjTranspose_self X).eigenvalues₀
          ⟨0, by rw [Fintype.card_fin]; exact hp₁⟩ ≤ t} := by
  have hmeas_sub : Measurable (fun X : Matrix (Fin p₂) (Fin n₂) ℂ ↦
      X.submatrix (Fin.castLE hp) (Fin.castLE hn)) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦
      (measurable_pi_apply (Fin.castLE hn j)).comp (measurable_pi_apply (Fin.castLE hp i))
  have hS : MeasurableSet {X : Matrix (Fin p₁) (Fin n₁) ℂ |
      (Matrix.isHermitian_mul_conjTranspose_self X).eigenvalues₀
        ⟨0, by rw [Fintype.card_fin]; exact hp₁⟩ ≤ t} :=
    measurableSet_le (measurable_complex_maxEig p₁ n₁ hp₁) measurable_const
  rw [← map_submatrix_stdComplexMatrixMeasure hp hn, Measure.real_def, Measure.real_def,
    Measure.map_apply hmeas_sub hS]
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun X hX ↦ ?_)
  exact (eigenvalues₀_zero_submatrix_mul_conjTranspose_le hp₁ hp hn X).trans hX

/-- Transpose symmetry of the real Wishart largest-eigenvalue CDF. -/
theorem stdRealMatrixMeasure_eigenvalues₀_max_le_transpose {p n : ℕ} (hp : 0 < p) (hn : 0 < n)
    (t : ℝ) :
    (stdRealMatrixMeasure p n).real
        {X | (Matrix.isHermitian_mul_conjTranspose_self (X.map Complex.ofReal)).eigenvalues₀
          ⟨0, by rw [Fintype.card_fin]; exact hp⟩ ≤ t} =
      (stdRealMatrixMeasure n p).real
        {X | (Matrix.isHermitian_mul_conjTranspose_self (X.map Complex.ofReal)).eigenvalues₀
          ⟨0, by rw [Fintype.card_fin]; exact hn⟩ ≤ t} := by
  have htr_meas : Measurable (Matrix.transpose : Matrix (Fin p) (Fin n) ℝ → _) :=
    measurable_pi_iff.mpr fun j ↦ measurable_pi_iff.mpr fun i ↦
      (measurable_pi_apply j).comp (measurable_pi_apply i)
  have hS : MeasurableSet {X : Matrix (Fin n) (Fin p) ℝ |
      (Matrix.isHermitian_mul_conjTranspose_self (X.map Complex.ofReal)).eigenvalues₀
        ⟨0, by rw [Fintype.card_fin]; exact hn⟩ ≤ t} :=
    measurableSet_le (measurable_real_maxEig n p hn) measurable_const
  rw [← map_transpose_stdRealMatrixMeasure p n, Measure.real_def, Measure.real_def,
    Measure.map_apply htr_meas hS]
  congr 2; ext X
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, eigenvalues₀_zero_real_transpose_eq hp hn X]

/-- Transpose symmetry of the complex Wishart largest-eigenvalue CDF. -/
theorem stdComplexMatrixMeasure_eigenvalues₀_max_le_transpose {p n : ℕ}
    (hp : 0 < p) (hn : 0 < n) (t : ℝ) :
    (stdComplexMatrixMeasure p n).real
        {X | (Matrix.isHermitian_mul_conjTranspose_self X).eigenvalues₀
          ⟨0, by rw [Fintype.card_fin]; exact hp⟩ ≤ t} =
      (stdComplexMatrixMeasure n p).real
        {X | (Matrix.isHermitian_mul_conjTranspose_self X).eigenvalues₀
          ⟨0, by rw [Fintype.card_fin]; exact hn⟩ ≤ t} := by
  have hct_meas : Measurable (Matrix.conjTranspose : Matrix (Fin p) (Fin n) ℂ → _) :=
    measurable_pi_iff.mpr fun j ↦ measurable_pi_iff.mpr fun i ↦
      continuous_star.measurable.comp ((measurable_pi_apply j).comp (measurable_pi_apply i))
  have hS : MeasurableSet {X : Matrix (Fin n) (Fin p) ℂ |
      (Matrix.isHermitian_mul_conjTranspose_self X).eigenvalues₀
        ⟨0, by rw [Fintype.card_fin]; exact hn⟩ ≤ t} :=
    measurableSet_le (measurable_complex_maxEig n p hn) measurable_const
  rw [← map_conjTranspose_stdComplexMatrixMeasure p n, Measure.real_def, Measure.real_def,
    Measure.map_apply hct_meas hS]
  congr 2; ext X
  simp only [Set.mem_preimage, Set.mem_ofPred_eq,
    eigenvalues₀_zero_mul_conjTranspose_eq_conjTranspose_mul hp hn X]

end MeasurePushforwards

end ProbabilityTheory
