module

public import PaperLib.Probability.Ergodic.StationaryProcess
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.Real

import PaperLib.Probability.CentralLimitTheorem.LindebergFeller
import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
import PaperLib.Probability.Ergodic.GaussianErgodicity
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.MeasureTheory.Function.TendstoInDistribution
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Multivariate Gaussian Quadratic Central Limit Theorem (Breuer–Major, Degree 2)

Limit theory for normalized second-moment fluctuations of discrete-time centered multivariate
Gaussian sequences `Y : ℕ → Ω → (ι → ℝ)` with shift-invariant lag-covariance matrices
`Γ : ℤ → Matrix ι ι ℝ`:

1. **Asymptotic Covariance Matrix**:
   * `ProbabilityTheory.quadraticLimitCov` defines `R i j = 2 * ∑' h : ℤ, (Γ h i j) ^ 2`
     together with `quadraticLimitCov_def`, `quadraticLimitCov_apply`, `quadraticLimitCov_symm`,
     `posSemidef_quadraticLimitCov`, `posSemidef_quadraticLimitCov_of_gaussian_cov`, and exact
     finite-sum covariance convergence `tendsto_cov_quadratic_sum_div`.
2. **Multivariate Quadratic Central Limit Theorem**:
   * `ProbabilityTheory.tendstoInDistribution_inv_sqrt_sum_sq_sub_multivariateGaussian` proves
     convergence in distribution of `(√N)⁻¹ • ∑ m : Fin N, toLp 2 (fun i ↦ Y m ω i ^ 2 - Γ 0 i i)`
     to `multivariateGaussian 0 (quadraticLimitCov Γ)` under square-summable cross-covariances
     `∑' h : ℤ, (Γ h i j) ^ 2 < ∞` by spectral diagonalization of the sandwiched matrix
     `CFC.sqrt S_N * D_N * CFC.sqrt S_N`, a direct Cauchy–Schwarz eigenvalue sup-norm decay
     estimate, the Cramér–Wold characterization, and the weighted i.i.d. Lindeberg–Feller CLT.
   * `ProbabilityTheory.tendstoInDistribution_sqrt_mul_avg_Icc_sq_sub_multivariateGaussian`,
     `ProbabilityTheory.tendsto_probabilityMeasure_inv_sqrt_sum_sq_sub_multivariateGaussian`, and
     `ProbabilityTheory.tendstoInDistribution_inv_sqrt_sum_sq_sub_gaussianReal` give the 1-indexed
     `Finset.Icc 1 N` average form, `ProbabilityMeasure` form, and scalar specialization.
3. **Non-Vacuity Witness**:
   * `ProbabilityTheory.exists_nontrivial_gaussianQuadraticCLT_witness` constructs a genuine
     2-dimensional correlated moving-average Gaussian sequence on `ℕ → ℝ` satisfying both Maruyama
     ergodicity and the multivariate quadratic CLT with strictly positive-definite limit covariance.

## Main declarations

* `ProbabilityTheory.quadraticLimitCov` (`_def`, `_apply`, `_symm`)
* `ProbabilityTheory.posSemidef_quadraticLimitCov`
* `ProbabilityTheory.posSemidef_quadraticLimitCov_of_gaussian_cov`
* `ProbabilityTheory.tendsto_cov_quadratic_sum_div`
* `ProbabilityTheory.tendstoInDistribution_inv_sqrt_sum_sq_sub_multivariateGaussian`
* `ProbabilityTheory.tendstoInDistribution_sqrt_mul_avg_Icc_sq_sub_multivariateGaussian`
* `ProbabilityTheory.tendsto_probabilityMeasure_inv_sqrt_sum_sq_sub_multivariateGaussian`
* `ProbabilityTheory.tendstoInDistribution_inv_sqrt_sum_sq_sub_gaussianReal`
* `ProbabilityTheory.exists_nontrivial_gaussianQuadraticCLT_witness`
-/

public section

noncomputable section

open Filter Finset Matrix MeasureTheory ProbabilityTheory Set WithLp
open scoped ENNReal MatrixOrder NNReal RealInnerProductSpace Topology

namespace ProbabilityTheory

/-! ### 1. Asymptotic Covariance Matrix and Finite-Sum Convergence -/

section QuadraticLimitCov

/-- The asymptotic covariance matrix `R i j = 2 * ∑' h : ℤ, (Γ h i j) ^ 2` for normalized
second-moment sums of a stationary centered Gaussian vector sequence with cross-covariance `Γ`. -/
@[expose] def quadraticLimitCov {ι : Type*} (Γ : ℤ → Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  fun i j ↦ 2 * ∑' h : ℤ, (Γ h i j) ^ 2

/-- Definitional expansion of `ProbabilityTheory.quadraticLimitCov`. -/
theorem quadraticLimitCov_def {ι : Type*} (Γ : ℤ → Matrix ι ι ℝ) :
    quadraticLimitCov Γ = fun i j ↦ 2 * ∑' h : ℤ, (Γ h i j) ^ 2 := rfl

/-- Entrywise evaluation formula for `ProbabilityTheory.quadraticLimitCov`. -/
@[simp, grind =]
theorem quadraticLimitCov_apply {ι : Type*} (Γ : ℤ → Matrix ι ι ℝ) (i j : ι) :
    quadraticLimitCov Γ i j = 2 * ∑' h : ℤ, (Γ h i j) ^ 2 := rfl

/-- Symmetry of `ProbabilityTheory.quadraticLimitCov` whenever `Γ (-h) j i = Γ h i j`. -/
theorem quadraticLimitCov_symm {ι : Type*} {Γ : ℤ → Matrix ι ι ℝ}
    (hsymm : ∀ h i j, Γ (-h) j i = Γ h i j) :
    (quadraticLimitCov Γ).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, star_trivial, quadraticLimitCov_apply]
  congr 1
  rw [← (Equiv.neg ℤ).tsum_eq (fun h : ℤ ↦ (Γ h j i) ^ 2)]
  refine tsum_congr fun h ↦ ?_
  simp only [Equiv.neg_apply, hsymm h i j]

private lemma tendsto_sum_Icc_neg_nat_tsum {f : ℤ → ℝ} (hf : Summable f) :
    Tendsto (fun K : ℕ ↦ ∑ h ∈ Finset.Icc (-(K : ℤ)) K, f h) atTop (𝓝 (∑' h : ℤ, f h)) := by
  refine hf.hasSum.comp ?_
  rw [SummationFilter.unconditional_filter, Filter.tendsto_atTop]
  intro s
  rw [Filter.eventually_atTop]
  exact ⟨s.sup Int.natAbs, fun K hK h hs ↦ by
    have hle : h.natAbs ≤ K := (Finset.le_sup (f := Int.natAbs) hs).trans hK
    rw [Finset.mem_Icc]
    omega⟩

/-- Convergence of the finite-horizon normalized Frobenius covariance sum
`2 * N⁻¹ * ∑_{m, n < N} (Γ (m - n) i j) ^ 2` to `quadraticLimitCov Γ i j`. -/
theorem tendsto_cov_quadratic_sum_div {ι : Type*} {Γ : ℤ → Matrix ι ι ℝ}
    (hsumm : ∀ i j, Summable (fun h : ℤ ↦ (Γ h i j) ^ 2)) (i j : ι) :
    Tendsto (fun N : ℕ ↦
        2 * (N : ℝ)⁻¹ * ∑ m : Fin N, ∑ n : Fin N, (Γ ((m : ℤ) - n) i j) ^ 2)
      atTop (𝓝 (quadraticLimitCov Γ i j)) := by
  let f : ℤ → ℝ := fun h ↦ (Γ h i j) ^ 2
  have hf_nn : ∀ h, 0 ≤ f h := fun h ↦ sq_nonneg _
  have hf_sum : Summable f := hsumm i j
  rw [quadraticLimitCov_apply, Metric.tendsto_nhds]
  intro ε hε
  have h_upper : ∀ N : ℕ, 1 ≤ N →
      (N : ℝ)⁻¹ * ∑ m : Fin N, ∑ n : Fin N, f ((m : ℤ) - n) ≤ ∑' h : ℤ, f h := fun N hN ↦ by
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    rw [inv_mul_le_iff₀ hN_pos]
    calc ∑ m : Fin N, ∑ n : Fin N, f ((m : ℤ) - n)
        ≤ ∑ _m : Fin N, ∑' h : ℤ, f h := by
          refine Finset.sum_le_sum fun m _ ↦ ?_
          let S_m := Finset.univ.image (fun n : Fin N ↦ (m : ℤ) - n)
          have hinj : Function.Injective (fun n : Fin N ↦ (m : ℤ) - n) := fun a b hab ↦
            Fin.ext (by dsimp only at hab; omega)
          rw [← Finset.sum_image (f := f) (fun a _ b _ hab ↦ hinj hab)]
          exact hf_sum.sum_le_tsum S_m (fun h _ ↦ hf_nn h)
      _ = (N : ℝ) * ∑' h : ℤ, f h := by simp
  obtain ⟨K, hK⟩ := ((Metric.tendsto_nhds.mp (tendsto_sum_Icc_neg_nat_tsum hf_sum))
    (ε / 8) (by positivity)).exists
  rw [Real.dist_eq] at hK
  let SK : ℝ := ∑ h ∈ Finset.Icc (-(K : ℤ)) K, f h
  have hSK_nn : 0 ≤ SK := Finset.sum_nonneg fun _ _ ↦ hf_nn _
  have h_tail : ∑' h : ℤ, f h - ε / 8 < SK := by
    have := (abs_lt.mp hK).1
    linarith
  have h_2K_tend : Tendsto (fun N : ℕ ↦ (1 - 2 * (K : ℝ) / (N : ℝ)) * SK) atTop (𝓝 SK) := by
    have hratio : Tendsto (fun N : ℕ ↦ (1 : ℝ) - 2 * (K : ℝ) / (N : ℝ)) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        ((tendsto_const_nhds (x := 2 * (K : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
    simpa using hratio.mul_const SK
  obtain ⟨N₀, hN₀⟩ := (eventually_atTop.mp ((Metric.tendsto_nhds.mp h_2K_tend)
    (ε / 8) (by positivity)))
  refine eventually_atTop.mpr ⟨max (max 1 (2 * K + 1)) N₀, fun N hN ↦ ?_⟩
  have hN1 : 1 ≤ N := (le_trans (le_max_left _ _) (le_max_left _ _)).trans hN
  have hN2K : 2 * K + 1 ≤ N := (le_trans (le_max_right _ _) (le_max_left _ _)).trans hN
  have hNN₀ : N₀ ≤ N := (le_max_right _ _).trans hN
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
  have h_lower : (1 - 2 * (K : ℝ) / (N : ℝ)) * SK ≤
      (N : ℝ)⁻¹ * ∑ m : Fin N, ∑ n : Fin N, f ((m : ℤ) - n) := by
    let P : Finset (ℕ × ℤ) := Finset.Ico K (N - K) ×ˢ Finset.Icc (-(K : ℤ)) K
    let φ : {p : ℕ × ℤ // p ∈ P} → Fin N × Fin N := fun p ↦
      (⟨p.1.1, by
        have hp := Finset.mem_product.mp p.2
        have hm := Finset.mem_Ico.mp hp.1
        omega⟩,
       ⟨(p.1.1 - p.1.2).toNat, by
        have hp := Finset.mem_product.mp p.2
        have hm := Finset.mem_Ico.mp hp.1
        have hh := Finset.mem_Icc.mp hp.2
        omega⟩)
    have hφ_inj : Function.Injective φ := by
      rintro ⟨⟨m₁, h₁⟩, hp₁⟩ ⟨⟨m₂, h₂⟩, hp₂⟩ heq
      have hm1 : m₁ = m₂ := congrArg (fun q : Fin N × Fin N ↦ q.1.1) heq
      have hsub1 := Finset.mem_Ico.mp (Finset.mem_product.mp hp₁).1
      have hcc1 := Finset.mem_Icc.mp (Finset.mem_product.mp hp₁).2
      have hsub2 := Finset.mem_Ico.mp (Finset.mem_product.mp hp₂).1
      have hcc2 := Finset.mem_Icc.mp (Finset.mem_product.mp hp₂).2
      have hm2 : ((m₁ : ℤ) - h₁).toNat = ((m₂ : ℤ) - h₂).toNat :=
        congrArg (fun q : Fin N × Fin N ↦ q.2.1) heq
      have hh : h₁ = h₂ := by omega
      exact Subtype.ext (Prod.ext hm1 hh)
    let pairs : Finset (Fin N × Fin N) := P.attach.image φ
    have hsum_pairs : ∑ q ∈ pairs, f ((q.1 : ℤ) - q.2) =
        ((N - 2 * K : ℕ) : ℝ) * SK := by
      rw [Finset.sum_image (fun a _ b _ hab ↦ hφ_inj hab)]
      have hterm : ∀ p ∈ P.attach,
          f (((φ p).1 : ℤ) - (φ p).2) = f p.1.2 := fun p _ ↦ by
        have hp := Finset.mem_product.mp p.2
        have hm := Finset.mem_Ico.mp hp.1
        have hh := Finset.mem_Icc.mp hp.2
        congr 1; dsimp only [φ]; omega
      rw [Finset.sum_congr rfl hterm, Finset.sum_attach P (fun p ↦ f p.2),
        Finset.sum_product]
      simp [SK, Nat.card_Ico, show N - K - K = N - 2 * K by omega]
    have hsum_le : ∑ q ∈ pairs, f ((q.1 : ℤ) - q.2) ≤
        ∑ m : Fin N, ∑ n : Fin N, f ((m : ℤ) - n) := by
      rw [← Fintype.sum_prod_type']
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ pairs)
        (fun _ _ _ ↦ hf_nn _)
    have hcard_eq : (1 - 2 * (K : ℝ) / (N : ℝ)) = ((N - 2 * K : ℕ) : ℝ) / (N : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat]
      field_simp
    calc (1 - 2 * (K : ℝ) / (N : ℝ)) * SK
        = (N : ℝ)⁻¹ * (((N - 2 * K : ℕ) : ℝ) * SK) := by rw [hcard_eq]; ring
      _ = (N : ℝ)⁻¹ * ∑ q ∈ pairs, f ((q.1 : ℤ) - q.2) := by rw [hsum_pairs]
      _ ≤ (N : ℝ)⁻¹ * ∑ m : Fin N, ∑ n : Fin N, f ((m : ℤ) - n) :=
          mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hN_pos.le)
  have h1 : (1 - 2 * (K : ℝ) / (N : ℝ)) * SK > SK - ε / 8 := by
    have := (abs_lt.mp (by simpa [Real.dist_eq] using hN₀ N hNN₀)).1
    linarith
  have hlow2 : ∑' h : ℤ, f h - ε / 4 <
      (N : ℝ)⁻¹ * ∑ m : Fin N, ∑ n : Fin N, f ((m : ℤ) - n) := by linarith
  have hup2 : (N : ℝ)⁻¹ * ∑ m : Fin N, ∑ n : Fin N, f ((m : ℤ) - n) ≤ ∑' h : ℤ, f h :=
    h_upper N hN1
  rw [Real.dist_eq]
  have hprod : 2 * (N : ℝ)⁻¹ * ∑ m : Fin N, ∑ n : Fin N, f ((m : ℤ) - n) =
      2 * ((N : ℝ)⁻¹ * ∑ m : Fin N, ∑ n : Fin N, f ((m : ℤ) - n)) := by ring
  rw [hprod, ← mul_sub, abs_mul, abs_of_pos two_pos, abs_of_nonpos (by linarith)]
  linarith

end QuadraticLimitCov

/-! ### 2. Spectral Sandwich Trace and Eigenvalue Decay Estimates -/

section SandwichBounds

private def lagBlockCov {ι : Type*} (Γ : ℤ → Matrix ι ι ℝ) (N : ℕ) :
    Matrix (Fin N × ι) (Fin N × ι) ℝ :=
  Matrix.of fun p q ↦ Γ ((p.1 : ℤ) - q.1) p.2 q.2

private def scaledDiagWeight {ι : Type*} [DecidableEq ι] (N : ℕ) (u : ι → ℝ) :
    Matrix (Fin N × ι) (Fin N × ι) ℝ :=
  Matrix.diagonal fun p : Fin N × ι ↦ (√(N : ℝ))⁻¹ * u p.2

private def sandwichQuadMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Γ : ℤ → Matrix ι ι ℝ) (N : ℕ) (u : ι → ℝ) :
    Matrix (Fin N × ι) (Fin N × ι) ℝ :=
  CFC.sqrt (lagBlockCov Γ N) * scaledDiagWeight N u * CFC.sqrt (lagBlockCov Γ N)

private lemma isHermitian_scaledDiagWeight {ι : Type*} [DecidableEq ι] (N : ℕ) (u : ι → ℝ) :
    (scaledDiagWeight N u).IsHermitian := by
  ext p q
  by_cases hpq : p = q
  · subst hpq; rfl
  · simp [scaledDiagWeight, hpq, Ne.symm hpq]

private lemma isHermitian_sandwichQuadMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Γ : ℤ → Matrix ι ι ℝ) (N : ℕ) (u : ι → ℝ) :
    (sandwichQuadMatrix Γ N u).IsHermitian :=
  Matrix.isHermitian_sqrt_mul_mul_sqrt (lagBlockCov Γ N) (isHermitian_scaledDiagWeight N u)

private lemma symm_of_forall_posSemidef_lagBlockCov {ι : Type*} {Γ : ℤ → Matrix ι ι ℝ}
    (hPSD : ∀ N : ℕ, (lagBlockCov Γ N).PosSemidef) (h : ℤ) (i j : ι) :
    Γ (-h) j i = Γ h i j := by
  by_cases hh : 0 ≤ h
  · let k : ℕ := h.natAbs
    have hk : (k : ℤ) = h := Int.natAbs_of_nonneg hh
    have hherm := (hPSD (k + 1)).1
    have h_entry :
        (lagBlockCov Γ (k + 1))ᴴ (⟨0, Nat.zero_lt_succ k⟩, j)
          (⟨k, Nat.lt_succ_self k⟩, i) =
        (lagBlockCov Γ (k + 1)) (⟨0, Nat.zero_lt_succ k⟩, j)
          (⟨k, Nat.lt_succ_self k⟩, i) := by
      rw [hherm]
    simp only [Matrix.conjTranspose_apply, star_trivial, lagBlockCov, Matrix.of_apply,
      Nat.cast_zero, sub_zero, zero_sub, hk] at h_entry
    exact h_entry.symm
  · let k : ℕ := h.natAbs
    have hk : (k : ℤ) = -h := by omega
    have hherm := (hPSD (k + 1)).1
    have h_entry :
        (lagBlockCov Γ (k + 1))ᴴ (⟨k, Nat.lt_succ_self k⟩, j)
          (⟨0, Nat.zero_lt_succ k⟩, i) =
        (lagBlockCov Γ (k + 1)) (⟨k, Nat.lt_succ_self k⟩, j)
          (⟨0, Nat.zero_lt_succ k⟩, i) := by
      rw [hherm]
    simp only [Matrix.conjTranspose_apply, star_trivial, lagBlockCov, Matrix.of_apply,
      Nat.cast_zero, sub_zero, zero_sub, hk, neg_neg] at h_entry
    exact h_entry.symm

private lemma sum_eigenvalues_sandwichQuadMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Γ : ℤ → Matrix ι ι ℝ} (N : ℕ) (hSN : (lagBlockCov Γ N).PosSemidef) (u : ι → ℝ) :
    ∑ p : Fin N × ι, (isHermitian_sandwichQuadMatrix Γ N u).eigenvalues p =
      (√(N : ℝ))⁻¹ * ∑ _m : Fin N, ∑ i : ι, u i * Γ 0 i i := by
  have htr :
      ∑ p : Fin N × ι, (isHermitian_sandwichQuadMatrix Γ N u).eigenvalues p =
        (sandwichQuadMatrix Γ N u).trace := by
    simpa using (isHermitian_sandwichQuadMatrix Γ N u).trace_eq_sum_eigenvalues.symm
  rw [htr, sandwichQuadMatrix, hSN.trace_sqrt_mul_mul_sqrt (scaledDiagWeight N u), Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, scaledDiagWeight, Matrix.diagonal_apply,
    ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, lagBlockCov,
    Matrix.of_apply, sub_self]
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

private lemma two_mul_sum_eigenvalues_sq_sandwichQuadMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Γ : ℤ → Matrix ι ι ℝ} {N : ℕ} (hN : 1 ≤ N) (hSN : (lagBlockCov Γ N).PosSemidef)
    (hsymm : ∀ h i j, Γ (-h) j i = Γ h i j) (u : ι → ℝ) :
    2 * ∑ p : Fin N × ι, (isHermitian_sandwichQuadMatrix Γ N u).eigenvalues p ^ 2 =
      ∑ i : ι, ∑ j : ι,
        u i * u j * (2 * (N : ℝ)⁻¹ * ∑ m : Fin N, ∑ n : Fin N, (Γ ((m : ℤ) - n) i j) ^ 2) := by
  have _ := hN
  have htr2 :
      ∑ p : Fin N × ι, (isHermitian_sandwichQuadMatrix Γ N u).eigenvalues p ^ 2 =
        (sandwichQuadMatrix Γ N u * sandwichQuadMatrix Γ N u).trace := by
    have h := (isHermitian_sandwichQuadMatrix Γ N u).trace_pow_eq_sum_eigenvalues_pow 2
    rw [sq] at h
    simpa using h.symm
  rw [htr2, sandwichQuadMatrix, hSN.trace_sqrt_mul_mul_sqrt_mul_self (scaledDiagWeight N u),
    Matrix.trace]
  have htr :
      (scaledDiagWeight N u * lagBlockCov Γ N * scaledDiagWeight N u * lagBlockCov Γ N).trace =
        (N : ℝ)⁻¹ * ∑ p : Fin N × ι, ∑ q : Fin N × ι,
          u p.2 * u q.2 * (Γ ((p.1 : ℤ) - q.1) p.2 q.2) ^ 2 := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    have hmul_sum :
        ∀ p : Fin N × ι,
          (∑ q : Fin N × ι,
            (∑ r : Fin N × ι,
              (∑ s : Fin N × ι, scaledDiagWeight N u p s * lagBlockCov Γ N s r) *
                scaledDiagWeight N u r q) *
            lagBlockCov Γ N q p) =
          (N : ℝ)⁻¹ * ∑ q : Fin N × ι, u p.2 * u q.2 * (Γ ((p.1 : ℤ) - q.1) p.2 q.2) ^ 2 := by
      intro p
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      simp only [scaledDiagWeight, Matrix.diagonal_apply, ite_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, mul_ite, mul_zero,
        Finset.sum_ite_eq', lagBlockCov, Matrix.of_apply]
      have hsym : Γ ((q.1 : ℤ) - p.1) q.2 p.2 = Γ ((p.1 : ℤ) - q.1) p.2 q.2 := by
        simpa [neg_sub] using hsymm ((p.1 : ℤ) - q.1) p.2 q.2
      rw [hsym]
      have hsqinv : (√(N : ℝ))⁻¹ * (√(N : ℝ))⁻¹ = (N : ℝ)⁻¹ := by
        rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg N)]
      calc (√(N : ℝ))⁻¹ * u p.2 * Γ ((p.1 : ℤ) - q.1) p.2 q.2 *
              ((√(N : ℝ))⁻¹ * u q.2) * Γ ((p.1 : ℤ) - q.1) p.2 q.2
          = ((√(N : ℝ))⁻¹ * (√(N : ℝ))⁻¹) *
              (u p.2 * u q.2 * (Γ ((p.1 : ℤ) - q.1) p.2 q.2) ^ 2) := by
              ring
        _ = (N : ℝ)⁻¹ * (u p.2 * u q.2 * (Γ ((p.1 : ℤ) - q.1) p.2 q.2) ^ 2) := by rw [hsqinv]
    change ∑ p : Fin N × ι, _ = _
    rw [Finset.sum_congr rfl fun p _ ↦ hmul_sum p, ← Finset.mul_sum]
  change 2 * (scaledDiagWeight N u * lagBlockCov Γ N *
      scaledDiagWeight N u * lagBlockCov Γ N).trace = _
  rw [htr]
  simp_rw [Fintype.sum_prod_type]
  calc 2 * ((N : ℝ)⁻¹ * ∑ m : Fin N, ∑ i : ι, ∑ n : Fin N, ∑ j : ι,
          u i * u j * (Γ ((m : ℤ) - n) i j) ^ 2)
      = ∑ i : ι, ∑ j : ι, u i * u j *
          (2 * (N : ℝ)⁻¹ * ∑ m : Fin N, ∑ n : Fin N, (Γ ((m : ℤ) - n) i j) ^ 2) := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          conv_lhs => arg 2; ext m; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ by ring

private lemma abs_sum_lagBlockCov_le_cutoff {ι : Type*} [Fintype ι] {Γ : ℤ → Matrix ι ι ℝ}
    {N : ℕ} (v : EuclideanSpace ℝ (Fin N × ι)) (hv : ‖v‖ = 1) (K : ℕ) :
    |∑ p : Fin N × ι, ∑ q : Fin N × ι, v p * Γ ((p.1 : ℤ) - q.1) p.2 q.2 * v q| ≤
      (∑ h ∈ Finset.Icc (-(K : ℤ)) K, ∑ i : ι, ∑ j : ι, |Γ h i j|) +
        √(N : ℝ) * √(∑ i : ι, ∑ j : ι,
          ∑' h : ℤ, if K < h.natAbs then (Γ h i j) ^ 2 else 0) ∨
      ¬ ∀ i j, Summable (fun h : ℤ ↦ (Γ h i j) ^ 2) := by
  by_cases hsumm : ∀ i j, Summable (fun h : ℤ ↦ (Γ h i j) ^ 2)
  swap
  · exact Or.inr hsumm
  left
  have hv_sq : ∑ p : Fin N × ι, v p ^ 2 = 1 := by
    simpa [Real.norm_eq_abs, sq_abs, hv] using (EuclideanSpace.norm_sq_eq v).symm
  let near : Matrix (Fin N × ι) (Fin N × ι) ℝ :=
    fun p q ↦ if ((p.1 : ℤ) - q.1).natAbs ≤ K then Γ ((p.1 : ℤ) - q.1) p.2 q.2 else 0
  let far : Matrix (Fin N × ι) (Fin N × ι) ℝ :=
    fun p q ↦ if K < ((p.1 : ℤ) - q.1).natAbs then Γ ((p.1 : ℤ) - q.1) p.2 q.2 else 0
  have hsplit :
      (∑ p : Fin N × ι, ∑ q : Fin N × ι, v p * Γ ((p.1 : ℤ) - q.1) p.2 q.2 * v q) =
        (∑ p : Fin N × ι, ∑ q : Fin N × ι, v p * near p q * v q) +
          (∑ p : Fin N × ι, ∑ q : Fin N × ι, v p * far p q * v q) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    by_cases hle : ((p.1 : ℤ) - q.1).natAbs ≤ K
    · have hlt : ¬ K < ((p.1 : ℤ) - q.1).natAbs := not_lt.mpr hle
      simp [near, far, hle, hlt]
    · have hlt : K < ((p.1 : ℤ) - q.1).natAbs := lt_of_not_ge hle
      simp [near, far, hle, hlt]
  have hnear_le :
      |∑ p : Fin N × ι, ∑ q : Fin N × ι, v p * near p q * v q| ≤
        ∑ h ∈ Finset.Icc (-(K : ℤ)) K, ∑ i : ι, ∑ j : ι, |Γ h i j| := by
    have hreord :
        |∑ p : Fin N × ι, ∑ q : Fin N × ι, v p * near p q * v q| ≤
          ∑ h ∈ Finset.Icc (-(K : ℤ)) K, ∑ i : ι, ∑ j : ι,
            |Γ h i j| * ∑ m : Fin N, ∑ n : Fin N,
              if (m : ℤ) - n = h then |v (m, i)| * |v (n, j)| else 0 := by
      calc |∑ p : Fin N × ι, ∑ q : Fin N × ι, v p * near p q * v q|
          ≤ ∑ p : Fin N × ι, ∑ q : Fin N × ι, |v p * near p q * v q| :=
            (Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _)
        _ = ∑ h ∈ Finset.Icc (-(K : ℤ)) K, ∑ i : ι, ∑ j : ι,
              |Γ h i j| * ∑ m : Fin N, ∑ n : Fin N,
                if (m : ℤ) - n = h then |v (m, i)| * |v (n, j)| else 0 := by
            simp_rw [Fintype.sum_prod_type]
            have hterm : ∀ m : Fin N, ∀ i : ι, ∀ n : Fin N, ∀ j : ι,
                |v (m, i) * near (m, i) (n, j) * v (n, j)| =
                  ∑ h ∈ Finset.Icc (-(K : ℤ)) K,
                    |Γ h i j| * (if (m : ℤ) - n = h then |v (m, i)| * |v (n, j)| else 0) := by
              intro m i n j
              by_cases hle : ((m : ℤ) - n).natAbs ≤ K
              · have hmem : (m : ℤ) - n ∈ Finset.Icc (-(K : ℤ)) K := by
                  rw [Finset.mem_Icc]; omega
                rw [Finset.sum_eq_single ((m : ℤ) - n)
                  (fun h _ hne ↦ by simp [Ne.symm hne])
                  (fun hnot ↦ False.elim (hnot hmem))]
                simp only [near, hle, ↓reduceIte, abs_mul]
                ring
              · have hnot : ∀ h ∈ Finset.Icc (-(K : ℤ)) K, (m : ℤ) - n ≠ h := by
                  intro h hh heq
                  rw [Finset.mem_Icc] at hh
                  exact hle (by omega)
                rw [Finset.sum_eq_zero fun h hh ↦ by simp [hnot h hh]]
                simp [near, hle]
            simp_rw [hterm]
            conv_lhs => arg 2; ext m; arg 2; ext i; arg 2; ext n; rw [Finset.sum_comm]
            conv_lhs => arg 2; ext m; arg 2; ext i; rw [Finset.sum_comm]
            conv_lhs => arg 2; ext m; rw [Finset.sum_comm]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun h _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            conv_lhs => arg 2; ext m; rw [Finset.sum_comm]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            simp_rw [← Finset.mul_sum]
    refine hreord.trans (Finset.sum_le_sum fun h _ ↦ ?_)
    have hij_bound : ∀ i j : ι,
        (∑ m : Fin N, ∑ n : Fin N,
          if (m : ℤ) - n = h then |v (m, i)| * |v (n, j)| else 0) ≤
          (1 / 2 : ℝ) * (∑ m : Fin N, v (m, i) ^ 2 + ∑ n : Fin N, v (n, j) ^ 2) := by
      intro i j
      calc (∑ m : Fin N, ∑ n : Fin N,
              if (m : ℤ) - n = h then |v (m, i)| * |v (n, j)| else 0)
          ≤ ∑ m : Fin N, ∑ n : Fin N,
              if (m : ℤ) - n = h then (v (m, i) ^ 2 + v (n, j) ^ 2) / 2 else 0 := by
            refine Finset.sum_le_sum fun m _ ↦ Finset.sum_le_sum fun n _ ↦ ?_
            split_ifs
            · nlinarith [sq_nonneg (|v (m, i)| - |v (n, j)|), sq_abs (v (m, i)), sq_abs (v (n, j))]
            · exact le_rfl
        _ = (1 / 2 : ℝ) *
              ((∑ m : Fin N, ∑ n : Fin N, if (m : ℤ) - n = h then v (m, i) ^ 2 else 0) +
               (∑ m : Fin N, ∑ n : Fin N, if (m : ℤ) - n = h then v (n, j) ^ 2 else 0)) := by
            simp_rw [← Finset.sum_add_distrib, Finset.mul_sum]
            refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
            split_ifs <;> ring
        _ ≤ (1 / 2 : ℝ) * (∑ m : Fin N, v (m, i) ^ 2 + ∑ n : Fin N, v (n, j) ^ 2) := by
            refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by norm_num)
            · refine Finset.sum_le_sum fun m _ ↦ ?_
              by_cases hmem : ∃ n : Fin N, (m : ℤ) - n = h
              · obtain ⟨n₀, hn₀⟩ := hmem
                rw [Finset.sum_eq_single n₀
                  (fun n _ hne ↦ by
                    have hmn : (m : ℤ) - n ≠ h := fun hmn ↦ hne (Fin.ext (by omega))
                    simp only [hmn, ↓reduceIte])
                  (fun hnot ↦ False.elim (hnot (Finset.mem_univ n₀)))]
                simp only [hn₀, ↓reduceIte, le_rfl]
              · push Not at hmem
                rw [Finset.sum_eq_zero fun n _ ↦ by
                  have hm : (m : ℤ) - n ≠ h := hmem n
                  simp only [hm, ↓reduceIte]]
                exact sq_nonneg _
            · rw [Finset.sum_comm]
              refine Finset.sum_le_sum fun n _ ↦ ?_
              by_cases hmem : ∃ m : Fin N, (m : ℤ) - n = h
              · obtain ⟨m₀, hm₀⟩ := hmem
                rw [Finset.sum_eq_single m₀
                  (fun m _ hne ↦ by
                    have hmn : (m : ℤ) - n ≠ h := fun hmn ↦ hne (Fin.ext (by omega))
                    simp only [hmn, ↓reduceIte])
                  (fun hnot ↦ False.elim (hnot (Finset.mem_univ m₀)))]
                simp only [hm₀, ↓reduceIte, le_rfl]
              · push Not at hmem
                rw [Finset.sum_eq_zero fun m _ ↦ by
                  have hm : (m : ℤ) - n ≠ h := hmem m
                  simp only [hm, ↓reduceIte]]
                exact sq_nonneg _
    calc (∑ i : ι, ∑ j : ι, |Γ h i j| *
            ∑ m : Fin N, ∑ n : Fin N,
              if (m : ℤ) - n = h then |v (m, i)| * |v (n, j)| else 0)
        ≤ ∑ i : ι, ∑ j : ι, |Γ h i j| *
            ((1 / 2 : ℝ) * (∑ m : Fin N, v (m, i) ^ 2 + ∑ n : Fin N, v (n, j) ^ 2)) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_left (hij_bound i j) (abs_nonneg _)
      _ ≤ ∑ i : ι, ∑ j : ι, |Γ h i j| * 1 := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          have hvi : ∑ m : Fin N, v (m, i) ^ 2 ≤ 1 := by
            rw [← hv_sq, Fintype.sum_prod_type]
            refine Finset.sum_le_sum fun m _ ↦
              Finset.single_le_sum (f := fun j ↦ v (m, j) ^ 2) (fun _ _ ↦ sq_nonneg _)
                (Finset.mem_univ i)
          have hvj : ∑ n : Fin N, v (n, j) ^ 2 ≤ 1 := by
            rw [← hv_sq, Fintype.sum_prod_type]
            refine Finset.sum_le_sum fun n _ ↦
              Finset.single_le_sum (f := fun i' ↦ v (n, i') ^ 2) (fun _ _ ↦ sq_nonneg _)
                (Finset.mem_univ j)
          linarith
      _ = ∑ i : ι, ∑ j : ι, |Γ h i j| := by simp
  have hfar_le :
      |∑ p : Fin N × ι, ∑ q : Fin N × ι, v p * far p q * v q| ≤
        √(N : ℝ) * √(∑ i : ι, ∑ j : ι,
          ∑' h : ℤ, if K < h.natAbs then (Γ h i j) ^ 2 else 0) := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ((Fin N × ι) × (Fin N × ι)))
      (fun pq ↦ v pq.1 * v pq.2) (fun pq ↦ far pq.1 pq.2)
    have hsum_v : ∑ pq : (Fin N × ι) × (Fin N × ι), (v pq.1 * v pq.2) ^ 2 = 1 := by
      rw [Fintype.sum_prod_type]
      simp_rw [mul_pow, ← Finset.mul_sum, hv_sq, mul_one]
      exact hv_sq
    have hsum_far :
        ∑ pq : (Fin N × ι) × (Fin N × ι), far pq.1 pq.2 ^ 2 ≤
          (N : ℝ) * ∑ i : ι, ∑ j : ι,
            ∑' h : ℤ, if K < h.natAbs then (Γ h i j) ^ 2 else 0 := by
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      calc ∑ m : Fin N, ∑ i : ι, ∑ n : Fin N, ∑ j : ι, far (m, i) (n, j) ^ 2
          = ∑ m : Fin N, ∑ i : ι, ∑ j : ι, ∑ n : Fin N, far (m, i) (n, j) ^ 2 :=
            Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
        _ ≤ ∑ _m : Fin N, ∑ i : ι, ∑ j : ι,
              ∑' h : ℤ, if K < h.natAbs then (Γ h i j) ^ 2 else 0 := by
            refine Finset.sum_le_sum fun m _ ↦ Finset.sum_le_sum fun i _ ↦
              Finset.sum_le_sum fun j _ ↦ ?_
            let g : ℤ → ℝ := fun h ↦ if K < h.natAbs then (Γ h i j) ^ 2 else 0
            have hg_sum : Summable g := (hsumm i j).of_nonneg_of_le
              (fun h ↦ by dsimp only [g]; split_ifs <;> positivity)
              (fun h ↦ by dsimp only [g]; split_ifs <;> [exact le_rfl; exact sq_nonneg _])
            have hg_nn : ∀ h, 0 ≤ g h := fun h ↦ by dsimp only [g]; split_ifs <;> positivity
            have hinj : Function.Injective (fun n : Fin N ↦ (m : ℤ) - n) := fun a b hab ↦ by
              dsimp only at hab
              exact Fin.ext (by omega)
            have heq_sum : ∑ n : Fin N, far (m, i) (n, j) ^ 2 =
                ∑ h ∈ Finset.univ.image (fun n : Fin N ↦ (m : ℤ) - n), g h := by
              rw [Finset.sum_image (fun a _ b _ hab ↦ hinj hab)]
              refine Finset.sum_congr rfl fun n _ ↦ ?_
              dsimp only [far, g]; split_ifs <;> simp
            rw [heq_sum]
            exact hg_sum.sum_le_tsum _ (fun h _ ↦ hg_nn h)
        _ = (N : ℝ) * ∑ i : ι, ∑ j : ι,
              ∑' h : ℤ, if K < h.natAbs then (Γ h i j) ^ 2 else 0 := by
            rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    have hsq_le :
        (∑ p : Fin N × ι, ∑ q : Fin N × ι, v p * far p q * v q) ^ 2 ≤
          ((N : ℝ) * ∑ i : ι, ∑ j : ι,
            ∑' h : ℤ, if K < h.natAbs then (Γ h i j) ^ 2 else 0) := by
      have hre : (∑ p : Fin N × ι, ∑ q : Fin N × ι, v p * far p q * v q) =
          ∑ pq : (Fin N × ι) × (Fin N × ι), (v pq.1 * v pq.2) * far pq.1 pq.2 := by
        conv_rhs => rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring
      rw [hre]
      refine hcs.trans ?_
      rw [hsum_v, one_mul]
      exact hsum_far
    calc |∑ p : Fin N × ι, ∑ q : Fin N × ι, v p * far p q * v q|
        = √((∑ p : Fin N × ι, ∑ q : Fin N × ι, v p * far p q * v q) ^ 2) :=
          (Real.sqrt_sq_eq_abs _).symm
      _ ≤ √((N : ℝ) * ∑ i : ι, ∑ j : ι,
            ∑' h : ℤ, if K < h.natAbs then (Γ h i j) ^ 2 else 0) := Real.sqrt_le_sqrt hsq_le
      _ = √(N : ℝ) * √(∑ i : ι, ∑ j : ι,
            ∑' h : ℤ, if K < h.natAbs then (Γ h i j) ^ 2 else 0) :=
          Real.sqrt_mul (Nat.cast_nonneg N) _
  rw [hsplit]
  exact (abs_add_le _ _).trans (add_le_add hnear_le hfar_le)

private lemma tendsto_eigenvalue_sandwich_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Γ : ℤ → Matrix ι ι ℝ} (hPSD : ∀ N : ℕ, (lagBlockCov Γ N).PosSemidef)
    (hsumm : ∀ i j, Summable (fun h : ℤ ↦ (Γ h i j) ^ 2)) (u : ι → ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      ∀ p : Fin N × ι, |(isHermitian_sandwichQuadMatrix Γ N u).eigenvalues p| ≤ ε := by
  let C_u : ℝ := Finset.univ.fold max 0 (fun i : ι ↦ |u i|)
  have hCu_nn : 0 ≤ C_u :=
    (Finset.le_fold_max (b := (0 : ℝ)) (c := (0 : ℝ))).mpr (Or.inl le_rfl)
  have hu_le : ∀ i : ι, |u i| ≤ C_u := fun i ↦
    (Finset.le_fold_max (b := (0 : ℝ)) (c := |u i|) (f := fun i : ι ↦ |u i|)).mpr
      (Or.inr ⟨i, Finset.mem_univ i, le_rfl⟩)
  let tail : ℕ → ℝ := fun K ↦
    ∑ i : ι, ∑ j : ι, ∑' h : ℤ, if K < h.natAbs then (Γ h i j) ^ 2 else 0
  have htail_zero : Tendsto tail atTop (𝓝 0) := by
    have hcomp (i j : ι) :
        Tendsto (fun K : ℕ ↦ ∑' h : ℤ, if K < h.natAbs then (Γ h i j) ^ 2 else 0)
          atTop (𝓝 0) := by
      let fK : ℕ → ℤ → ℝ := fun K h ↦ if K < h.natAbs then (Γ h i j) ^ 2 else 0
      have h0 : (0 : ℝ) = ∑' _h : ℤ, (0 : ℝ) := tsum_zero.symm
      conv_rhs => rw [h0]
      refine tendsto_tsum_of_dominated_convergence (f := fK) (g := fun _ ↦ 0)
        (bound := fun h : ℤ ↦ (Γ h i j) ^ 2) (hsumm i j) (fun h ↦ ?_) ?_
      · exact tendsto_const_nhds.congr' (by
          filter_upwards [eventually_ge_atTop h.natAbs] with K hK
          simp [fK, not_lt.mpr hK])
      · filter_upwards with K h
        dsimp only [fK]
        rw [Real.norm_eq_abs]
        split_ifs
        · exact (abs_of_nonneg (sq_nonneg (Γ h i j))).le
        · simp [sq_nonneg]
    simpa [tail] using tendsto_finsetSum Finset.univ fun i _ ↦
      tendsto_finsetSum Finset.univ fun j _ ↦ hcomp i j
  have hsqrt_tail : Tendsto (fun K : ℕ ↦ C_u * √(tail K)) atTop (𝓝 0) := by
    simpa [Real.sqrt_zero, mul_zero] using (tendsto_const_nhds (x := C_u)).mul htail_zero.sqrt
  obtain ⟨K, hK_lt⟩ := ((tendsto_order.mp hsqrt_tail).2 (ε / 2) (by positivity)).exists
  let C_K : ℝ := ∑ h ∈ Finset.Icc (-(K : ℤ)) K, ∑ i : ι, ∑ j : ι, |Γ h i j|
  have hCK_nn : 0 ≤ C_K := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hinv_tend : Tendsto (fun N : ℕ ↦ C_u * (C_K / √(N : ℝ))) atTop (𝓝 0) := by
    have hsqrt_atTop : Tendsto (fun N : ℕ ↦ √(N : ℝ)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    simpa using (tendsto_const_nhds (x := C_u)).mul
      (tendsto_const_nhds.div_atTop hsqrt_atTop)
  filter_upwards [eventually_ge_atTop 1,
    (tendsto_order.mp hinv_tend).2 (ε / 2) (by positivity)] with N hN1 hN_inv p
  have hN_pos : (0 : ℝ) < √(N : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN1)
  let hB := isHermitian_sandwichQuadMatrix Γ N u
  let v := hB.eigenvectorBasis p
  have hv_norm : ‖v‖ = 1 := hB.eigenvectorBasis.orthonormal.1 p
  let w : EuclideanSpace ℝ (Fin N × ι) :=
    (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (lagBlockCov Γ N))) v
  have hlam : hB.eigenvalues p = ⟪v, (sandwichQuadMatrix Γ N u).toEuclideanLin v⟫ := by
    have hv_eq := hB.toEuclideanLin_eigenvectorBasis p
    change hB.eigenvalues p = ⟪v, (sandwichQuadMatrix Γ N u).toEuclideanLin v⟫
    rw [hv_eq, inner_smul_right, real_inner_self_eq_norm_sq, hv_norm, one_pow, mul_one]
    rfl
  have hw_quad : ⟪v, (sandwichQuadMatrix Γ N u).toEuclideanLin v⟫ =
      ⟪w, (scaledDiagWeight N u).toEuclideanLin w⟫ :=
    (Matrix.inner_toEuclideanCLM_sqrt_toEuclideanLin (lagBlockCov Γ N)
      (scaledDiagWeight N u) v).symm
  have hw_diag :
      ⟪w, (scaledDiagWeight N u).toEuclideanLin w⟫ =
        (√(N : ℝ))⁻¹ * ∑ q : Fin N × ι, u q.2 * w q ^ 2 := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
      scaledDiagWeight, Matrix.mulVec_diagonal, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ by ring
  have hw_norm_sq : ∑ q : Fin N × ι, w q ^ 2 =
      ∑ a : Fin N × ι, ∑ b : Fin N × ι,
        v a * Γ ((a.1 : ℤ) - b.1) a.2 b.2 * v b := by
    have h1 : ∑ q : Fin N × ι, w q ^ 2 = ⟪w, w⟫ := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, sq]
    have h2 : ⟪w, w⟫ = ⟪v, (lagBlockCov Γ N).toEuclideanLin v⟫ := by
      have hsq : CFC.sqrt (lagBlockCov Γ N) * CFC.sqrt (lagBlockCov Γ N) = lagBlockCov Γ N :=
        CFC.sqrt_mul_sqrt_self _ (hPSD N).nonneg
      calc ⟪w, w⟫ = ⟪w, (1 : Matrix (Fin N × ι) (Fin N × ι) ℝ).toEuclideanLin w⟫ := by
            simp
        _ = ⟪v, (CFC.sqrt (lagBlockCov Γ N) * 1 * CFC.sqrt (lagBlockCov Γ N)).toEuclideanLin v⟫ :=
            Matrix.inner_toEuclideanCLM_sqrt_toEuclideanLin (lagBlockCov Γ N) 1 v
        _ = ⟪v, (lagBlockCov Γ N).toEuclideanLin v⟫ := by
            rw [Matrix.mul_one, hsq]
    have h3 : ⟪v, (lagBlockCov Γ N).toEuclideanLin v⟫ =
        ∑ a : Fin N × ι, ∑ b : Fin N × ι, v a * Γ ((a.1 : ℤ) - b.1) a.2 b.2 * v b := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
        Matrix.mulVec, dotProduct, lagBlockCov, Matrix.of_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
    exact h1.trans (h2.trans h3)
  have hw_abs : |⟪w, (scaledDiagWeight N u).toEuclideanLin w⟫| ≤
      (√(N : ℝ))⁻¹ * C_u * ∑ q : Fin N × ι, w q ^ 2 := by
    rw [hw_diag, abs_mul, abs_of_nonneg (inv_nonneg.mpr hN_pos.le)]
    calc (√(N : ℝ))⁻¹ * |∑ q : Fin N × ι, u q.2 * w q ^ 2|
        ≤ (√(N : ℝ))⁻¹ * ∑ q : Fin N × ι, |u q.2 * w q ^ 2| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hN_pos.le)
      _ ≤ (√(N : ℝ))⁻¹ * ∑ q : Fin N × ι, C_u * w q ^ 2 := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun q _ ↦ ?_)
            (inv_nonneg.mpr hN_pos.le)
          rw [abs_mul, abs_of_nonneg (sq_nonneg (w q))]
          exact mul_le_mul_of_nonneg_right (hu_le q.2) (sq_nonneg _)
      _ = (√(N : ℝ))⁻¹ * C_u * ∑ q : Fin N × ι, w q ^ 2 := by
          rw [← Finset.mul_sum]; ring
  have hcut := (abs_sum_lagBlockCov_le_cutoff v hv_norm K).resolve_right (not_not.mpr hsumm)
  rw [← hw_norm_sq, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at hcut
  have hbd : |hB.eigenvalues p| ≤ C_u * (C_K / √(N : ℝ)) + C_u * √(tail K) := by
    rw [hlam, hw_quad]
    refine hw_abs.trans ?_
    calc (√(N : ℝ))⁻¹ * C_u * ∑ q : Fin N × ι, w q ^ 2
        ≤ (√(N : ℝ))⁻¹ * C_u * (C_K + √(N : ℝ) * √(tail K)) :=
          mul_le_mul_of_nonneg_left hcut (mul_nonneg (inv_nonneg.mpr hN_pos.le) hCu_nn)
      _ = C_u * (C_K / √(N : ℝ)) + C_u * √(tail K) := by
          rw [mul_add, div_eq_mul_inv]
          have : (√(N : ℝ))⁻¹ * C_u * (√(N : ℝ) * √(tail K)) = C_u * √(tail K) := by
            field_simp [hN_pos.ne']
          linarith
  linarith

end SandwichBounds

/-! ### 3. Positive Semidefiniteness and Multivariate Gaussian Quadratic CLT -/

section MultivariateGaussianQuadraticCLT

/-- Positive semidefiniteness of `ProbabilityTheory.quadraticLimitCov Γ` for any positive
semidefinite Toeplitz covariance kernel `Γ` with square-summable entries. -/
theorem posSemidef_quadraticLimitCov {ι : Type*} [Finite ι] {Γ : ℤ → Matrix ι ι ℝ}
    (hPSD : ∀ N : ℕ, (Matrix.of fun (p q : Fin N × ι) ↦ Γ ((p.1 : ℤ) - q.1) p.2 q.2).PosSemidef)
    (hsumm : ∀ i j, Summable (fun h : ℤ ↦ (Γ h i j) ^ 2)) :
    (quadraticLimitCov Γ).PosSemidef := by
  classical
  have := Fintype.ofFinite ι
  have hPSD' : ∀ N : ℕ, (lagBlockCov Γ N).PosSemidef := hPSD
  have hsymm := symm_of_forall_posSemidef_lagBlockCov hPSD'
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨quadraticLimitCov_symm hsymm, fun u ↦ ?_⟩
  have htend :
      Tendsto (fun N : ℕ ↦
          2 * ∑ p : Fin N × ι, (isHermitian_sandwichQuadMatrix Γ N u).eigenvalues p ^ 2)
        atTop (𝓝 (star u ⬝ᵥ (quadraticLimitCov Γ).mulVec u)) := by
    have hlim :
        Tendsto (fun N : ℕ ↦ ∑ i : ι, ∑ j : ι,
            u i * u j * (2 * (N : ℝ)⁻¹ * ∑ m : Fin N, ∑ n : Fin N, (Γ ((m : ℤ) - n) i j) ^ 2))
          atTop (𝓝 (∑ i : ι, ∑ j : ι, u i * u j * quadraticLimitCov Γ i j)) :=
      tendsto_finsetSum Finset.univ fun i _ ↦ tendsto_finsetSum Finset.univ fun j _ ↦
        tendsto_const_nhds.mul (tendsto_cov_quadratic_sum_div hsumm i j)
    have hsum_eq :
        ∑ i : ι, ∑ j : ι, u i * u j * quadraticLimitCov Γ i j =
          star u ⬝ᵥ (quadraticLimitCov Γ).mulVec u := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsum_eq] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    exact (two_mul_sum_eigenvalues_sq_sandwichQuadMatrix hN (hPSD' N) hsymm u).symm
  exact ge_of_tendsto htend (Eventually.of_forall fun N ↦
    mul_nonneg zero_le_two (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))

/-- Positive semidefiniteness of `ProbabilityTheory.quadraticLimitCov Γ` when `Γ` is the lag
covariance kernel of a centered Gaussian vector sequence. -/
theorem posSemidef_quadraticLimitCov_of_gaussian_cov {ι Ω : Type*} [Finite ι] [MeasurableSpace Ω]
    {P : Measure Ω} {Y : ℕ → Ω → (ι → ℝ)} {Γ : ℤ → Matrix ι ι ℝ}
    (hG : ∀ (k : ℕ) (idx : Fin k → ℕ), HasGaussianLaw (fun ω (t : Fin k) ↦ Y (idx t) ω) P)
    (hmean : ∀ n i, ∫ ω, Y n ω i ∂P = 0)
    (hcov : ∀ m n i j, ∫ ω, Y m ω i * Y n ω j ∂P = Γ ((m : ℤ) - n) i j)
    (hsumm : ∀ i j, Summable (fun h : ℤ ↦ (Γ h i j) ^ 2)) :
    (quadraticLimitCov Γ).PosSemidef := by
  classical
  have := Fintype.ofFinite ι
  exact posSemidef_quadraticLimitCov
    (fun N ↦ (hasLaw_toLp_of_gaussian_cov hG hmean hcov (fun t : Fin N ↦ t.1)).2.2) hsumm

private lemma quadForm_eq_sum_diag {ι : Type*} [Fintype ι] [DecidableEq ι]
    (N : ℕ) (u : ι → ℝ) (x : EuclideanSpace ℝ (Fin N × ι)) :
    ⟪x, (scaledDiagWeight N u).toEuclideanLin x⟫ =
      (√(N : ℝ))⁻¹ * ∑ m : Fin N, ∑ i : ι, u i * x (m, i) ^ 2 := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
    scaledDiagWeight, Matrix.mulVec_diagonal, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

private lemma aemeasurable_inv_sqrt_sum_sq_sub {ι Ω : Type*} [Finite ι] [MeasurableSpace Ω]
    {P : Measure Ω} {Y : ℕ → Ω → (ι → ℝ)} (Γ : ℤ → Matrix ι ι ℝ)
    (hG : ∀ (k : ℕ) (idx : Fin k → ℕ), HasGaussianLaw (fun ω (t : Fin k) ↦ Y (idx t) ω) P)
    (N : ℕ) :
    AEMeasurable (fun ω ↦ (√(N : ℝ))⁻¹ •
        ∑ m : Fin N, WithLp.toLp 2 (fun i : ι ↦ Y m.1 ω i ^ 2 - Γ 0 i i)) P := by
  classical
  have := Fintype.ofFinite ι
  have hae : ∀ (n : ℕ) (i : ι), AEMeasurable (fun ω ↦ Y n ω i) P := fun n i ↦ by
    have hm : Measurable (fun v : Fin 1 → (ι → ℝ) ↦ v 0 i) := by fun_prop
    exact hm.comp_aemeasurable (hG 1 (fun _ ↦ n)).aemeasurable
  refine (continuous_const_smul (√(N : ℝ))⁻¹).measurable.comp_aemeasurable ?_
  refine Finset.aemeasurable_fun_sum (Finset.univ : Finset (Fin N)) fun m _ ↦ ?_
  refine (EuclideanSpace.equiv ι ℝ).symm.continuous.measurable.comp_aemeasurable ?_
  exact aemeasurable_pi_iff.mpr fun i ↦ ((hae m.1 i).pow_const 2).sub_const (Γ 0 i i)

private lemma map_inner_sum_sq_sub_eq_map_infinitePi {ι Ω : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Ω] {P : Measure Ω} {Y : ℕ → Ω → (ι → ℝ)} {Γ : ℤ → Matrix ι ι ℝ}
    (hG : ∀ (k : ℕ) (idx : Fin k → ℕ), HasGaussianLaw (fun ω (t : Fin k) ↦ Y (idx t) ω) P)
    (hmean : ∀ n i, ∫ ω, Y n ω i ∂P = 0)
    (hcov : ∀ m n i j, ∫ ω, Y m ω i * Y n ω j ∂P = Γ ((m : ℤ) - n) i j)
    (N : ℕ) (u : EuclideanSpace ℝ ι) :
    let e : (Fin N × ι) ≃ Fin (Fintype.card (Fin N × ι)) := Fintype.equivFin (Fin N × ι)
    let hB := isHermitian_sandwichQuadMatrix Γ N u
    let P₀ : Measure (ℕ → ℝ) := Measure.infinitePi fun _ ↦ gaussianReal 0 1
    let X₀ : ℕ → (ℕ → ℝ) → ℝ := fun j ω ↦ (ω j ^ 2 - 1) / √2
    let c : ℕ → ℝ := fun j ↦
      if hj : j < Fintype.card (Fin N × ι) then √2 * hB.eigenvalues (e.symm ⟨j, hj⟩) else 0
    P.map (fun ω ↦ ⟪(√(N : ℝ))⁻¹ •
        ∑ m : Fin N, WithLp.toLp 2 (fun i : ι ↦ Y m.1 ω i ^ 2 - Γ 0 i i), u⟫) =
      P₀.map (fun ω' ↦ ∑ j ∈ Finset.range (Fintype.card (Fin N × ι)), c j * X₀ j ω') := by
  intro e hB P₀ X₀ c
  have hlaw := hasLaw_toLp_of_gaussian_cov hG hmean hcov (fun t : Fin N ↦ t.1)
  have hSN : (lagBlockCov Γ N).PosSemidef := hlaw.2.2
  let ξ : Ω → EuclideanSpace ℝ (Fin N × ι) :=
    fun ω ↦ WithLp.toLp 2 (fun p : Fin N × ι ↦ Y p.1.1 ω p.2)
  let qf : EuclideanSpace ℝ (Fin N × ι) → ℝ :=
    fun x ↦ ⟪x, (scaledDiagWeight N u).toEuclideanLin x⟫
  let μ_off : ℝ := (√(N : ℝ))⁻¹ * ∑ _m : Fin N, ∑ i : ι, u i * Γ 0 i i
  have hinner_eq :
      (fun ω ↦ ⟪(√(N : ℝ))⁻¹ •
          ∑ m : Fin N, WithLp.toLp 2 (fun i : ι ↦ Y m.1 ω i ^ 2 - Γ 0 i i), u⟫) =
        fun ω ↦ qf (ξ ω) - μ_off := by
    ext ω
    have hsum :
        ⟪∑ m : Fin N, WithLp.toLp 2 (fun i : ι ↦ Y m.1 ω i ^ 2 - Γ 0 i i), u⟫ =
          ∑ m : Fin N, ∑ i : ι, u i * (Y m.1 ω i ^ 2 - Γ 0 i i) := by
      rw [sum_inner]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    have h1 :
        (√(N : ℝ))⁻¹ * ∑ m : Fin N, ∑ i : ι, u i * Y m.1 ω i ^ 2 = qf (ξ ω) := by
      dsimp only [qf]
      rw [quadForm_eq_sum_diag]
    have h2 :
        (√(N : ℝ))⁻¹ * ∑ m : Fin N, ∑ i : ι, u i * Γ 0 i i = μ_off := rfl
    rw [inner_smul_left, conj_trivial, hsum]
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    rw [mul_sub, h1, h2]
  have hqf_cont : Continuous qf :=
    continuous_id.inner (scaledDiagWeight N u).toEuclideanLin.continuous_of_finiteDimensional
  have hsub_meas : Measurable (fun x : EuclideanSpace ℝ (Fin N × ι) ↦ qf x - μ_off) :=
    (hqf_cont.sub continuous_const).measurable
  have hP_map1 :
      P.map (fun ω ↦ qf (ξ ω) - μ_off) =
        (multivariateGaussian 0 (lagBlockCov Γ N)).map (fun x ↦ qf x - μ_off) := by
    change P.map ((fun x ↦ qf x - μ_off) ∘ ξ) = _
    rw [← AEMeasurable.map_map_of_aemeasurable hsub_meas.aemeasurable hlaw.1.aemeasurable,
      hlaw.2.1]
    rfl
  let Lsqrt := Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (lagBlockCov Γ N))
  have hP_map2 :
      (multivariateGaussian 0 (lagBlockCov Γ N)).map (fun x ↦ qf x - μ_off) =
        (stdGaussian (EuclideanSpace ℝ (Fin N × ι))).map
          (fun z ↦ ⟪z, (sandwichQuadMatrix Γ N u).toEuclideanLin z⟫ - μ_off) := by
    rw [TauCeti.Probability.multivariateGaussian_zero_eq_map_stdGaussian_sqrt (lagBlockCov Γ N),
      Measure.map_map hsub_meas Lsqrt.continuous.measurable]
    congr 1
    ext z
    dsimp only [Function.comp_apply, qf, Lsqrt]
    rw [Matrix.inner_toEuclideanCLM_sqrt_toEuclideanLin]
    rfl
  let b := hB.eigenvectorBasis
  let diagMap : (Fin N × ι → ℝ) → EuclideanSpace ℝ (Fin N × ι) := fun y ↦ ∑ p, y p • b p
  have hdiag_cont : Continuous diagMap :=
    continuous_finsetSum Finset.univ fun p _ ↦ (continuous_apply p).smul continuous_const
  have hP_map3 :
      (stdGaussian (EuclideanSpace ℝ (Fin N × ι))).map
          (fun z ↦ ⟪z, (sandwichQuadMatrix Γ N u).toEuclideanLin z⟫ - μ_off) =
        (Measure.pi fun _ : Fin N × ι ↦ gaussianReal 0 1).map
          (fun y ↦ (∑ p : Fin N × ι, hB.eigenvalues p * y p ^ 2) - μ_off) := by
    let ψ : EuclideanSpace ℝ (Fin N × ι) → ℝ :=
      fun z ↦ ⟪z, (sandwichQuadMatrix Γ N u).toEuclideanLin z⟫ - μ_off
    have hψ_meas : Measurable ψ :=
      ((continuous_id.inner
        (sandwichQuadMatrix Γ N u).toEuclideanLin.continuous_of_finiteDimensional).sub
          continuous_const).measurable
    rw [stdGaussian_eq_map_pi_orthonormalBasis b, Measure.map_map hψ_meas hdiag_cont.measurable]
    congr 1
    ext y
    dsimp only [Function.comp_apply, ψ, diagMap]
    rw [hB.inner_toEuclideanLin_sum_smul_eigenvectorBasis y]
    refine congrArg (· - μ_off) (Finset.sum_congr rfl fun p _ ↦ ?_)
    simp only [Real.norm_eq_abs, sq_abs, RCLike.ofReal_real_eq_id, id_eq]
  have hP₀_map :
      P₀.map (fun (ω' : ℕ → ℝ) (p : Fin N × ι) ↦ ω' (e p).1) =
        Measure.pi fun _ : Fin N × ι ↦ gaussianReal 0 1 := by
    have hinj : Function.Injective (fun p : Fin N × ι ↦ (e p).1) :=
      Fin.val_injective.comp e.injective
    rw [Measure.map_infinitePi_infinitePi_of_inj hinj, Measure.infinitePi_eq_pi]
  have hfin_meas : Measurable (fun (ω' : ℕ → ℝ) (p : Fin N × ι) ↦ ω' (e p).1) :=
    measurable_pi_iff.mpr fun p ↦ measurable_pi_apply (e p).1
  have hpoly_meas : Measurable (fun y : Fin N × ι → ℝ ↦
      (∑ p : Fin N × ι, hB.eigenvalues p * y p ^ 2) - μ_off) :=
    ((Finset.measurable_sum Finset.univ fun p _ ↦
      measurable_const.mul ((measurable_pi_apply p).pow_const 2)).sub_const μ_off)
  rw [hinner_eq, hP_map1, hP_map2, hP_map3, ← hP₀_map, Measure.map_map hpoly_meas hfin_meas]
  congr 1
  ext ω'
  dsimp only [Function.comp_apply]
  have hμ : μ_off = ∑ p : Fin N × ι, hB.eigenvalues p :=
    (sum_eigenvalues_sandwichQuadMatrix N hSN u).symm
  rw [hμ, ← Finset.sum_sub_distrib]
  have hsub_term :
      ∑ p : Fin N × ι, (hB.eigenvalues p * ω' (e p).1 ^ 2 - hB.eigenvalues p) =
        ∑ p : Fin N × ι, hB.eigenvalues p * (ω' (e p).1 ^ 2 - 1) :=
    Finset.sum_congr rfl fun p _ ↦ by ring
  rw [hsub_term, Fintype.sum_equiv e _ (fun j : Fin (Fintype.card (Fin N × ι)) ↦
      c j.1 * X₀ j.1 ω') fun p ↦ ?_]
  · rw [Fin.sum_univ_eq_sum_range (fun j ↦ c j * X₀ j ω')]
  · dsimp only [c, X₀]
    rw [dite_eq_left_of_eq_true (eq_true (e p).2), e.symm_apply_apply]
    have hsq2 : √(2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
    field_simp [hsq2]

/-- **Multivariate Gaussian Quadratic Central Limit Theorem**: if `Y : ℕ → Ω → (ι → ℝ)` is a
centered Gaussian vector sequence with shift-invariant lag-covariance matrices
`∫ ω, Y m ω i * Y n ω j ∂P = Γ ((m : ℤ) - n) i j` satisfying `∑' h : ℤ, (Γ h i j) ^ 2 < ∞`
for all `i, j`, then `(√N)⁻¹ • ∑ m < N, toLp 2 (fun i ↦ Y m ω i ^ 2 - Γ 0 i i)` converges in
distribution to `multivariateGaussian 0 (quadraticLimitCov Γ)`. -/
theorem tendstoInDistribution_inv_sqrt_sum_sq_sub_multivariateGaussian
    {ι Ω Ω' : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Y : ℕ → Ω → (ι → ℝ)} {Γ : ℤ → Matrix ι ι ℝ} {Z : Ω' → EuclideanSpace ℝ ι}
    (hG : ∀ (k : ℕ) (idx : Fin k → ℕ), HasGaussianLaw (fun ω (t : Fin k) ↦ Y (idx t) ω) P)
    (hmean : ∀ n i, ∫ ω, Y n ω i ∂P = 0)
    (hcov : ∀ m n i j, ∫ ω, Y m ω i * Y n ω j ∂P = Γ ((m : ℤ) - n) i j)
    (hsumm : ∀ i j, Summable (fun h : ℤ ↦ (Γ h i j) ^ 2))
    (hZ : HasLaw Z (multivariateGaussian 0 (quadraticLimitCov Γ)) P') :
    TendstoInDistribution
      (fun (N : ℕ) (ω : Ω) ↦ (√(N : ℝ))⁻¹ • ∑ m : Fin N,
        WithLp.toLp 2 (fun i : ι ↦ Y m.1 ω i ^ 2 - Γ 0 i i))
      atTop Z (fun _ ↦ P) P' := by
  have hR_psd : (quadraticLimitCov Γ).PosSemidef :=
    posSemidef_quadraticLimitCov_of_gaussian_cov hG hmean hcov hsumm
  have hPSD : ∀ N : ℕ, (lagBlockCov Γ N).PosSemidef := fun N ↦
    (hasLaw_toLp_of_gaussian_cov hG hmean hcov (fun t : Fin N ↦ t.1)).2.2
  have hsymm : ∀ h i j, Γ (-h) j i = Γ h i j := symm_of_forall_posSemidef_lagBlockCov hPSD
  rw [tendstoInDistribution_multivariateGaussian_iff hR_psd
    (aemeasurable_inv_sqrt_sum_sq_sub Γ hG) hZ]
  intro u
  let P₀ : Measure (ℕ → ℝ) := Measure.infinitePi fun _ ↦ gaussianReal 0 1
  have : IsProbabilityMeasure P₀ := inferInstance
  let X₀ : ℕ → (ℕ → ℝ) → ℝ := fun j ω ↦ (ω j ^ 2 - 1) / √2
  let k : ℕ → ℕ := fun N ↦ Fintype.card (Fin N × ι)
  let c : ℕ → ℕ → ℝ := fun N j ↦
    if hj : j < k N then
      √2 * (isHermitian_sandwichQuadMatrix Γ N u).eigenvalues ((Fintype.equivFin _).symm ⟨j, hj⟩)
    else 0
  let v_val : ℝ := u.ofLp ⬝ᵥ (quadraticLimitCov Γ).mulVec u.ofLp
  let v : ℝ≥0 := ⟨v_val, hR_psd.dotProduct_mulVec_nonneg u.ofLp⟩
  have hX0_law : HasLaw (fun ω : ℕ → ℝ ↦ ω 0) (gaussianReal 0 1) P₀ :=
    ⟨(measurable_pi_apply 0).aemeasurable, Measure.infinitePi_map_eval _ 0⟩
  have hX0_mem : MemLp (fun ω : ℕ → ℝ ↦ ω 0) 4 P₀ :=
    hX0_law.hasGaussianLaw.memLp (by norm_num)
  have h0_mean : ∫ ω, X₀ 0 ω ∂P₀ = 0 := by
    have hsq : ∫ ω : ℕ → ℝ, ω 0 ^ 2 ∂P₀ = 1 := by
      have him : ∫ ω : ℕ → ℝ, (fun x : ℝ ↦ x ^ 2) (ω 0) ∂P₀ =
          ∫ x : ℝ, x ^ 2 ∂(P₀.map fun ω : ℕ → ℝ ↦ ω 0) :=
        (integral_map (μ := P₀) (measurable_pi_apply 0).aemeasurable
          (continuous_pow 2).aestronglyMeasurable).symm
      change ∫ ω : ℕ → ℝ, (fun x : ℝ ↦ x ^ 2) (ω 0) ∂P₀ = 1
      rw [him, hX0_law.map_eq]
      simpa using TauCeti.Probability.integral_sq_gaussianReal 0 1
    have hint2 : Integrable (fun ω : ℕ → ℝ ↦ ω 0 ^ 2) P₀ :=
      hX0_mem.mono_exponent (by norm_num) |>.integrable_sq
    simp only [X₀, div_eq_mul_inv]
    rw [integral_mul_const, integral_sub hint2 (integrable_const 1), hsq, integral_const,
      probReal_univ, smul_eq_mul, one_mul, sub_self, zero_mul]
  have h1_var : ∫ ω, X₀ 0 ω ^ 2 ∂P₀ = 1 := by
    have hcont_x0 : Continuous (fun x : ℝ ↦ ((x ^ 2 - 1) / √2) ^ 2) :=
      (((continuous_pow 2).sub continuous_const).div_const √2).pow 2
    have him : ∫ ω : ℕ → ℝ, (fun x : ℝ ↦ ((x ^ 2 - 1) / √2) ^ 2) (ω 0) ∂P₀ =
        ∫ x : ℝ, ((x ^ 2 - 1) / √2) ^ 2 ∂(P₀.map fun ω : ℕ → ℝ ↦ ω 0) :=
      (integral_map (μ := P₀) (measurable_pi_apply 0).aemeasurable
        hcont_x0.aestronglyMeasurable).symm
    change ∫ ω : ℕ → ℝ, (fun x : ℝ ↦ ((x ^ 2 - 1) / √2) ^ 2) (ω 0) ∂P₀ = 1
    rw [him, hX0_law.map_eq]
    have h4 : ∫ x : ℝ, (x - 0) ^ 4 ∂gaussianReal 0 1 = 3 := by
      simpa using TauCeti.Probability.integral_sub_pow_four_gaussianReal 0 1
    have h2 : ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 1 = 1 := by
      simpa using TauCeti.Probability.integral_sq_gaussianReal 0 1
    have hint4 : Integrable (fun x : ℝ ↦ x ^ 4) (gaussianReal 0 1) := by
      have hm4 : MemLp (id : ℝ → ℝ) 4 (gaussianReal 0 1) :=
        IsGaussian.hasGaussianLaw_id.memLp (by norm_num)
      have hm4' := hm4.integrable_norm_rpow (by norm_num) (by norm_num)
      refine hm4'.congr (.of_forall fun x ↦ ?_)
      dsimp only [id_eq]
      rw [Real.norm_eq_abs]
      norm_num
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]
    have hint2 : Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 1) :=
      IsGaussian.hasGaussianLaw_id.memLp_two.integrable_sq
    have hrew : (fun x : ℝ ↦ ((x ^ 2 - 1) / √2) ^ 2) =
        fun x ↦ (x ^ 4 - 2 * x ^ 2 + 1) / 2 := funext fun x ↦ by
      rw [div_pow, Real.sq_sqrt zero_le_two]
      ring
    rw [hrew]
    simp_rw [div_eq_mul_inv]
    rw [integral_mul_const,
      integral_add (f := fun x : ℝ ↦ x ^ 4 - 2 * x ^ 2) (g := fun _ : ℝ ↦ (1 : ℝ))
        (hint4.sub (hint2.const_mul 2)) (integrable_const 1),
      integral_sub (f := fun x : ℝ ↦ x ^ 4) (g := fun x : ℝ ↦ 2 * x ^ 2)
        hint4 (hint2.const_mul 2),
      integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul]
    simp only [sub_zero] at h4
    rw [h4, h2]
    norm_num
  have hindep : iIndepFun X₀ P₀ :=
    (iIndepFun_infinitePi (X := fun (_ : ℕ) (x : ℝ) ↦ x) (fun _ ↦ measurable_id)).comp
      (fun _ x ↦ (x ^ 2 - 1) / √2) (fun _ ↦ by fun_prop)
  have hident : ∀ j, IdentDistrib (X₀ j) (X₀ 0) P₀ P₀ := fun j ↦ by
    have hj_law : IdentDistrib (fun ω : ℕ → ℝ ↦ ω j) (fun ω : ℕ → ℝ ↦ ω 0) P₀ P₀ :=
      ⟨(measurable_pi_apply j).aemeasurable, (measurable_pi_apply 0).aemeasurable, by
        rw [Measure.infinitePi_map_eval, Measure.infinitePi_map_eval]⟩
    exact hj_law.comp (u := fun x : ℝ ↦ (x ^ 2 - 1) / √2) (by fun_prop)
  have hc_sq : Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.range (k N), c N j ^ 2) atTop (𝓝 (v : ℝ)) := by
    have hlim :
        Tendsto (fun N : ℕ ↦ ∑ i : ι, ∑ j : ι,
            u i * u j * (2 * (N : ℝ)⁻¹ * ∑ m : Fin N, ∑ n : Fin N, (Γ ((m : ℤ) - n) i j) ^ 2))
          atTop (𝓝 (v : ℝ)) := by
      have hv_eq : (v : ℝ) = ∑ i : ι, ∑ j : ι, u i * u j * quadraticLimitCov Γ i j := by
        simp only [v, v_val, dotProduct, Matrix.mulVec, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hv_eq]
      exact tendsto_finsetSum Finset.univ fun i _ ↦ tendsto_finsetSum Finset.univ fun j _ ↦
        tendsto_const_nhds.mul (tendsto_cov_quadratic_sum_div hsumm i j)
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN1
    rw [← two_mul_sum_eigenvalues_sq_sandwichQuadMatrix hN1 (hPSD N) hsymm u]
    have hsum_eq :
        ∑ j ∈ Finset.range (k N), c N j ^ 2 =
          2 * ∑ p : Fin N × ι, (isHermitian_sandwichQuadMatrix Γ N u).eigenvalues p ^ 2 := by
      rw [← Fin.sum_univ_eq_sum_range, ← Fintype.sum_equiv (Fintype.equivFin (Fin N × ι))
        (fun p ↦ 2 * (isHermitian_sandwichQuadMatrix Γ N u).eigenvalues p ^ 2)
        (fun j ↦ c N j.1 ^ 2) fun p ↦ ?_, Finset.mul_sum]
      dsimp only [c]
      rw [dite_eq_left_of_eq_true (eq_true (Fintype.equivFin (Fin N × ι) p).2),
        Equiv.symm_apply_apply, mul_pow, Real.sq_sqrt zero_le_two]
    exact hsum_eq.symm
  have hc_max : ∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop, ∀ j < k N, |c N j| ≤ ε := fun ε hε ↦ by
    filter_upwards [tendsto_eigenvalue_sandwich_zero hPSD hsumm u
      (show 0 < ε / √2 by positivity)] with N hN j hj
    dsimp only [c]
    rw [dite_eq_left_of_eq_true (eq_true hj), abs_mul,
      abs_of_nonneg (Real.sqrt_nonneg 2)]
    calc √2 * |(isHermitian_sandwichQuadMatrix Γ N u).eigenvalues
          ((Fintype.equivFin _).symm ⟨j, hj⟩)|
        ≤ √2 * (ε / √2) := mul_le_mul_of_nonneg_left (hN _) (Real.sqrt_nonneg 2)
      _ = ε := mul_div_cancel₀ ε (Real.sqrt_pos.mpr zero_lt_two).ne'
  have hclt :=
    tendstoInDistribution_sum_mul_of_identDistrib h0_mean h1_var hindep hident hc_sq hc_max
      ⟨aemeasurable_id, Measure.map_id⟩
  have hinner_meas : ∀ N : ℕ, AEMeasurable (fun ω ↦
      ⟪(√(N : ℝ))⁻¹ • ∑ m : Fin N, WithLp.toLp 2 (fun i : ι ↦ Y m.1 ω i ^ 2 - Γ 0 i i), u⟫)
      P := fun N ↦
    (continuous_id.inner continuous_const).measurable.comp_aemeasurable
      (aemeasurable_inv_sqrt_sum_sq_sub Γ hG N)
  refine ⟨hinner_meas, aemeasurable_id, ?_⟩
  have heq_pm :
      (fun N : ℕ ↦ (P.map (fun ω ↦
        ⟪(√(N : ℝ))⁻¹ • ∑ m : Fin N,
          WithLp.toLp 2 (fun i : ι ↦ Y m.1 ω i ^ 2 - Γ 0 i i), u⟫)).toProbabilityMeasure) =
      fun N ↦
        (P₀.map (fun ω' ↦ ∑ j ∈ Finset.range (k N), c N j * X₀ j ω')).toProbabilityMeasure :=
    funext fun N ↦ ProbabilityMeasure.toMeasure_injective
      (map_inner_sum_sq_sub_eq_map_infinitePi hG hmean hcov N u)
  let v_proj : ℝ≥0 :=
    ⟨u.ofLp ⬝ᵥ (quadraticLimitCov Γ).mulVec u.ofLp, hR_psd.dotProduct_mulVec_nonneg u.ofLp⟩
  change Tendsto
    (fun N : ℕ ↦ (P.map (fun ω ↦
      ⟪(√(N : ℝ))⁻¹ • ∑ m : Fin N,
        WithLp.toLp 2 (fun i : ι ↦ Y m.1 ω i ^ 2 - Γ 0 i i), u⟫)).toProbabilityMeasure)
    atTop (𝓝 ((gaussianReal ⟪(0 : EuclideanSpace ℝ ι), u⟫ v_proj).map id).toProbabilityMeasure)
  have hmap_id :
      ((gaussianReal ⟪(0 : EuclideanSpace ℝ ι), u⟫ v_proj).map id).toProbabilityMeasure =
        (gaussianReal 0 v).toProbabilityMeasure := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [Measure.coe_toProbabilityMeasure, Measure.coe_toProbabilityMeasure, Measure.map_id,
      inner_zero_left]
  rw [heq_pm, hmap_id]
  have ht := hclt.tendsto
  have hnorm :
      (⟨(gaussianReal 0 v).map id, inferInstance⟩ : ProbabilityMeasure ℝ) =
        (gaussianReal 0 v).toProbabilityMeasure :=
    ProbabilityMeasure.toMeasure_injective Measure.map_id
  exact hnorm ▸ ht

/-- **1-indexed Average Multivariate Gaussian Quadratic CLT**: under the hypotheses of
`tendstoInDistribution_inv_sqrt_sum_sq_sub_multivariateGaussian`,
`√N • (N⁻¹ • ∑ k ∈ Finset.Icc 1 N, toLp 2 (fun i ↦ Y k ω i ^ 2 - Γ 0 i i))` converges in
distribution to `multivariateGaussian 0 (quadraticLimitCov Γ)`. -/
theorem tendstoInDistribution_sqrt_mul_avg_Icc_sq_sub_multivariateGaussian
    {ι Ω Ω' : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Y : ℕ → Ω → (ι → ℝ)} {Γ : ℤ → Matrix ι ι ℝ} {Z : Ω' → EuclideanSpace ℝ ι}
    (hG : ∀ (k : ℕ) (idx : Fin k → ℕ), HasGaussianLaw (fun ω (t : Fin k) ↦ Y (idx t) ω) P)
    (hmean : ∀ n i, ∫ ω, Y n ω i ∂P = 0)
    (hcov : ∀ m n i j, ∫ ω, Y m ω i * Y n ω j ∂P = Γ ((m : ℤ) - n) i j)
    (hsumm : ∀ i j, Summable (fun h : ℤ ↦ (Γ h i j) ^ 2))
    (hZ : HasLaw Z (multivariateGaussian 0 (quadraticLimitCov Γ)) P') :
    TendstoInDistribution
      (fun (N : ℕ) (ω : Ω) ↦ √(N : ℝ) • ((N : ℝ)⁻¹ • ∑ k ∈ Finset.Icc 1 N,
        WithLp.toLp 2 (fun i : ι ↦ Y k ω i ^ 2 - Γ 0 i i)))
      atTop Z (fun _ ↦ P) P' := by
  let Y' : ℕ → Ω → (ι → ℝ) := fun m ω ↦ Y (m + 1) ω
  have hG' : ∀ (k : ℕ) (idx : Fin k → ℕ), HasGaussianLaw (fun ω (t : Fin k) ↦ Y' (idx t) ω) P :=
    fun k idx ↦ hG k fun t ↦ idx t + 1
  have hcov' : ∀ m n i j, ∫ ω, Y' m ω i * Y' n ω j ∂P = Γ ((m : ℤ) - n) i j := fun m n i j ↦ by
    simpa [Y', add_sub_add_right_eq_sub] using hcov (m + 1) (n + 1) i j
  have hclt := tendstoInDistribution_inv_sqrt_sum_sq_sub_multivariateGaussian
    hG' (fun m ↦ hmean (m + 1)) hcov' hsumm hZ
  have hae : ∀ N : ℕ, AEMeasurable (fun ω ↦ √(N : ℝ) • ((N : ℝ)⁻¹ • ∑ k ∈ Finset.Icc 1 N,
      WithLp.toLp 2 (fun i : ι ↦ Y k ω i ^ 2 - Γ 0 i i))) P := fun N ↦ by
    have hae_c : ∀ (n : ℕ) (i : ι), AEMeasurable (fun ω ↦ Y n ω i) P := fun n i ↦ by
      have hm : Measurable (fun v : Fin 1 → (ι → ℝ) ↦ v 0 i) := by fun_prop
      exact hm.comp_aemeasurable (hG 1 (fun _ ↦ n)).aemeasurable
    have hsum_ae : AEMeasurable (fun ω ↦ ∑ k ∈ Finset.Icc 1 N,
        WithLp.toLp 2 (fun i : ι ↦ Y k ω i ^ 2 - Γ 0 i i)) P := by
      refine Finset.aemeasurable_fun_sum (Finset.Icc 1 N) fun k _ ↦ ?_
      refine (EuclideanSpace.equiv ι ℝ).symm.continuous.measurable.comp_aemeasurable ?_
      exact aemeasurable_pi_iff.mpr fun i ↦ ((hae_c k i).pow_const 2).sub_const (Γ 0 i i)
    exact ((continuous_const_smul √(N : ℝ)).comp (continuous_const_smul (N : ℝ)⁻¹)).measurable
      |>.comp_aemeasurable hsum_ae
  refine hclt.congr' hae ?_ .rfl
  filter_upwards [eventually_ge_atTop 1] with N hN
  refine .of_forall fun ω ↦ ?_
  have hsum : ∑ m : Fin N, WithLp.toLp 2 (fun i : ι ↦ Y' m.1 ω i ^ 2 - Γ 0 i i) =
      ∑ k ∈ Finset.Icc 1 N, WithLp.toLp 2 (fun i : ι ↦ Y k ω i ^ 2 - Γ 0 i i) := by
    rw [Fin.sum_univ_eq_sum_range
      (fun m : ℕ ↦ WithLp.toLp 2 (fun i : ι ↦ Y' m ω i ^ 2 - Γ 0 i i)) N]
    have himg : Finset.Icc 1 N = (Finset.range N).image (fun m ↦ m + 1) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      refine ⟨fun hk ↦ ⟨k - 1, by omega, by omega⟩, ?_⟩
      rintro ⟨m, hm, rfl⟩
      omega
    rw [himg, Finset.sum_image (fun _ _ _ _ h ↦ by omega)]
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hsc : (√(N : ℝ))⁻¹ = √(N : ℝ) * (N : ℝ)⁻¹ := by
    have hrt : √(N : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hN_pos).ne'
    calc (√(N : ℝ))⁻¹ = √(N : ℝ) * ((√(N : ℝ))⁻¹ * (√(N : ℝ))⁻¹) := by field_simp [hrt]
      _ = √(N : ℝ) * (N : ℝ)⁻¹ := by rw [← mul_inv, Real.mul_self_sqrt hN_pos.le]
  dsimp only
  rw [hsum, smul_smul, ← hsc]

/-- **ProbabilityMeasure form of the Multivariate Gaussian Quadratic CLT**. -/
theorem tendsto_probabilityMeasure_inv_sqrt_sum_sq_sub_multivariateGaussian
    {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : ℕ → Ω → (ι → ℝ)} {Γ : ℤ → Matrix ι ι ℝ}
    (hG : ∀ (k : ℕ) (idx : Fin k → ℕ), HasGaussianLaw (fun ω (t : Fin k) ↦ Y (idx t) ω) P)
    (hmean : ∀ n i, ∫ ω, Y n ω i ∂P = 0)
    (hcov : ∀ m n i j, ∫ ω, Y m ω i * Y n ω j ∂P = Γ ((m : ℤ) - n) i j)
    (hsumm : ∀ i j, Summable (fun h : ℤ ↦ (Γ h i j) ^ 2)) :
    Tendsto (fun N : ℕ ↦ (P.map (fun ω ↦ (√(N : ℝ))⁻¹ • ∑ m : Fin N,
        WithLp.toLp 2 (fun i : ι ↦ Y m.1 ω i ^ 2 - Γ 0 i i))).toProbabilityMeasure)
      atTop (𝓝 (multivariateGaussian 0 (quadraticLimitCov Γ)).toProbabilityMeasure) := by
  have ht := (tendstoInDistribution_inv_sqrt_sum_sq_sub_multivariateGaussian hG hmean hcov hsumm
    ⟨aemeasurable_id, Measure.map_id⟩).tendsto
  have hlim :
      (⟨(multivariateGaussian 0 (quadraticLimitCov Γ)).map id, inferInstance⟩ :
        ProbabilityMeasure (EuclideanSpace ℝ ι)) =
        (multivariateGaussian 0 (quadraticLimitCov Γ)).toProbabilityMeasure :=
    ProbabilityMeasure.toMeasure_injective Measure.map_id
  exact hlim ▸ ht

/-- **Scalar Gaussian Quadratic Central Limit Theorem**: for a centered scalar Gaussian sequence
`X : ℕ → Ω → ℝ` with shift-invariant autocovariance `∫ ω, X m ω * X n ω ∂P = r |m - n|`
satisfying `∑' k : ℕ, r k ^ 2 < ∞`, `(√N)⁻¹ * ∑ m < N, (X m ω ^ 2 - r 0)` converges in
distribution to `gaussianReal 0 ⟨2 * ∑' h : ℤ, r h.natAbs ^ 2, ...⟩`. -/
theorem tendstoInDistribution_inv_sqrt_sum_sq_sub_gaussianReal
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : ℕ → Ω → ℝ} {r : ℕ → ℝ} {Z : Ω' → ℝ}
    (hG : ∀ (k : ℕ) (idx : Fin k → ℕ), HasGaussianLaw (fun ω (t : Fin k) ↦ X (idx t) ω) P)
    (hmean : ∀ n, ∫ ω, X n ω ∂P = 0)
    (hcov : ∀ m n, ∫ ω, X m ω * X n ω ∂P = r (Int.natAbs ((m : ℤ) - n)))
    (hsumm : Summable (fun k : ℕ ↦ r k ^ 2))
    (hZ : HasLaw Z (gaussianReal 0 ⟨2 * ∑' h : ℤ, r h.natAbs ^ 2,
      mul_nonneg zero_le_two (tsum_nonneg fun _ ↦ sq_nonneg _)⟩) P') :
    TendstoInDistribution
      (fun (N : ℕ) (ω : Ω) ↦ (√(N : ℝ))⁻¹ * ∑ m : Fin N, (X m.1 ω ^ 2 - r 0))
      atTop Z (fun _ ↦ P) P' := by
  let Y : ℕ → Ω → (Unit → ℝ) := fun n ω _ ↦ X n ω
  let Γ : ℤ → Matrix Unit Unit ℝ := fun h _ _ ↦ r h.natAbs
  let L_lift (k : ℕ) : (Fin k → ℝ) →L[ℝ] (Fin k → (Unit → ℝ)) :=
    { toFun := fun v t _ ↦ v t
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      cont := continuous_pi fun t ↦ continuous_pi fun _ ↦ continuous_apply t }
  have hGY : ∀ (k : ℕ) (idx : Fin k → ℕ), HasGaussianLaw (fun ω (t : Fin k) ↦ Y (idx t) ω) P :=
    fun k idx ↦ (hG k idx).map (L_lift k)
  have hsummΓ : ∀ _ _ : Unit, Summable (fun h : ℤ ↦ (Γ h () ()) ^ 2) := fun _ _ ↦ by
    have hsplit : Summable (fun n : ℕ ↦ (r n) ^ 2) := hsumm
    rw [summable_int_iff_summable_nat_and_neg]
    exact ⟨hsplit.congr fun n ↦ by simp [Γ], hsplit.congr fun n ↦ by simp [Γ]⟩
  let u : EuclideanSpace ℝ Unit := WithLp.toLp 2 (fun _ ↦ 1)
  have hR_psd : (quadraticLimitCov Γ).PosSemidef :=
    posSemidef_quadraticLimitCov_of_gaussian_cov hGY (fun n _ ↦ hmean n)
      (fun m n _ _ ↦ hcov m n) hsummΓ
  have hclt := tendstoInDistribution_inv_sqrt_sum_sq_sub_multivariateGaussian
    hGY (fun n _ ↦ hmean n) (fun m n _ _ ↦ hcov m n) hsummΓ
    (⟨aemeasurable_id, Measure.map_id⟩ :
      HasLaw id (multivariateGaussian 0 (quadraticLimitCov Γ)) _)
  have hproj := (tendstoInDistribution_multivariateGaussian_iff hR_psd
    (aemeasurable_inv_sqrt_sum_sq_sub Γ hGY) ⟨aemeasurable_id, Measure.map_id⟩).mp hclt u
  have hcomp :
      ∀ (N : ℕ) (ω : Ω),
        ⟪(√(N : ℝ))⁻¹ • ∑ m : Fin N,
          WithLp.toLp 2 (fun i : Unit ↦ Y m.1 ω i ^ 2 - Γ 0 i i), u⟫ =
        (√(N : ℝ))⁻¹ * ∑ m : Fin N, (X m.1 ω ^ 2 - r 0) := fun N ω ↦ by
    simp only [inner_smul_left, sum_inner, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, u,
      Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton, one_mul, Y, Γ,
      Int.natAbs_zero]
  let v_lim : ℝ≥0 := ⟨2 * ∑' h : ℤ, r h.natAbs ^ 2,
    mul_nonneg zero_le_two (tsum_nonneg fun _ ↦ sq_nonneg _)⟩
  let v_u : ℝ≥0 :=
    ⟨u.ofLp ⬝ᵥ (quadraticLimitCov Γ).mulVec u.ofLp, hR_psd.dotProduct_mulVec_nonneg u.ofLp⟩
  have hvar_eq : v_u = v_lim := by
    apply NNReal.coe_injective
    change u.ofLp ⬝ᵥ (quadraticLimitCov Γ).mulVec u.ofLp = 2 * ∑' h : ℤ, r h.natAbs ^ 2
    simp only [u, dotProduct, Matrix.mulVec, Finset.univ_unique, PUnit.default_eq_unit,
      Finset.sum_singleton, one_mul, mul_one, quadraticLimitCov_apply]
    rfl
  have hmean_eq : ⟪(0 : EuclideanSpace ℝ Unit), u⟫ = 0 := inner_zero_left u
  refine ⟨fun N ↦ (funext (hcomp N)) ▸ hproj.1 N, hZ.aemeasurable, ?_⟩
  have ht := hproj.tendsto
  have h1 :
      (fun N : ℕ ↦
        (P.map (fun ω ↦ (√(N : ℝ))⁻¹ * ∑ m : Fin N, (X m.1 ω ^ 2 - r 0))).toProbabilityMeasure) =
      fun N : ℕ ↦ (P.map (fun ω ↦
        ⟪(√(N : ℝ))⁻¹ • ∑ m : Fin N,
          WithLp.toLp 2 (fun i : Unit ↦ Y m.1 ω i ^ 2 - Γ 0 i i), u⟫)).toProbabilityMeasure :=
    funext fun N ↦ ProbabilityMeasure.toMeasure_injective
      (congrArg (P.map ·) (funext (hcomp N)).symm)
  have h2 :
      (P'.map Z).toProbabilityMeasure =
        ((gaussianReal ⟪(0 : EuclideanSpace ℝ Unit), u⟫ v_u).map id).toProbabilityMeasure := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [Measure.coe_toProbabilityMeasure, Measure.coe_toProbabilityMeasure, Measure.map_id,
      hmean_eq, hvar_eq, hZ.map_eq]
  dsimp only [v_u] at h2
  have : IsProbabilityMeasure (P'.map Z) :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hZ.aemeasurable MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  have : IsProbabilityMeasure
      (gaussianReal ⟪(0 : EuclideanSpace ℝ Unit), u⟫
        (⟨u.ofLp ⬝ᵥ (quadraticLimitCov Γ).mulVec u.ofLp,
          hR_psd.dotProduct_mulVec_nonneg u.ofLp⟩ : ℝ≥0)) :=
    show IsProbabilityMeasure (gaussianReal ⟪(0 : EuclideanSpace ℝ Unit), u⟫ v_u) from inferInstance
  have : IsProbabilityMeasure
      ((gaussianReal ⟪(0 : EuclideanSpace ℝ Unit), u⟫
        (⟨u.ofLp ⬝ᵥ (quadraticLimitCov Γ).mulVec u.ofLp,
          hR_psd.dotProduct_mulVec_nonneg u.ofLp⟩ : ℝ≥0)).map id) :=
    ⟨by rw [Measure.map_id, measure_univ]⟩
  have h2' :
      (⟨P'.map Z, inferInstance⟩ : ProbabilityMeasure ℝ) =
        ⟨(gaussianReal ⟪(0 : EuclideanSpace ℝ Unit), u⟫
          (⟨u.ofLp ⬝ᵥ (quadraticLimitCov Γ).mulVec u.ofLp,
            hR_psd.dotProduct_mulVec_nonneg u.ofLp⟩ : ℝ≥0)).map id,
          inferInstance⟩ := h2
  exact h1 ▸ h2' ▸ ht

end MultivariateGaussianQuadraticCLT

/-! ### 4. Active Non-Vacuity Witness -/

section Witness

private def maCovMatrix (h : ℤ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if h = 0 then (if i = 0 then (if j = 0 then 2 else 3) else (if j = 0 then 3 else 5))
    else if h = 1 then (if i = 0 then (if j = 0 then 1 else 2) else (if j = 0 then 1 else 2))
    else if h = -1 then (if i = 0 then (if j = 0 then 1 else 1) else (if j = 0 then 2 else 2))
    else 0

private lemma maCovMatrix_symm (h : ℤ) (i j : Fin 2) :
    maCovMatrix (-h) j i = maCovMatrix h i j := by
  simp only [maCovMatrix, Matrix.of_apply]
  split_ifs <;> try omega
  all_goals fin_cases i <;> fin_cases j <;> simp_all

/-- **Active 2D correlated moving-average witness**: under the canonical i.i.d. standard Gaussian
measure on `ℕ → ℝ`, the 2-dimensional process `Y n ω = (ω n + ω (n + 1), ω n + 2 * ω (n + 1))`
is strictly stationary and ergodic (`IsErgodicProcess`), satisfies `Y_m · Y_n` lag covariance `Γ`
with nonzero lag-1 cross-covariance `Γ 1 ≠ 0`, and satisfies the multivariate quadratic CLT with
strictly positive-definite limit covariance `quadraticLimitCov Γ ≠ 0`. -/
theorem exists_nontrivial_gaussianQuadraticCLT_witness :
    Nontrivial (EuclideanSpace ℝ (Fin 2)) ∧
    ∃ (P : Measure (ℕ → ℝ)) (_ : IsProbabilityMeasure P) (Y : ℕ → (ℕ → ℝ) → (Fin 2 → ℝ))
      (Γ : ℤ → Matrix (Fin 2) (Fin 2) ℝ),
      (∀ (k : ℕ) (idx : Fin k → ℕ), HasGaussianLaw (fun ω (t : Fin k) ↦ Y (idx t) ω) P) ∧
      (∀ n i, ∫ ω, Y n ω i ∂P = 0) ∧
      (∀ m n i j, ∫ ω, Y m ω i * Y n ω j ∂P = Γ ((m : ℤ) - n) i j) ∧
      (∀ i j, Summable (fun h : ℤ ↦ (Γ h i j) ^ 2)) ∧
      IsErgodicProcess Y P ∧
      Γ 1 ≠ 0 ∧
      (quadraticLimitCov Γ).PosDef ∧
      TendstoInDistribution
        (fun (N : ℕ) (ω : ℕ → ℝ) ↦ (√(N : ℝ))⁻¹ • ∑ m : Fin N,
          WithLp.toLp 2 (fun i : Fin 2 ↦ Y m.1 ω i ^ 2 - Γ 0 i i))
        atTop (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
        (fun _ ↦ P) (multivariateGaussian 0 (quadraticLimitCov Γ)) := by
  let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ ↦ gaussianReal 0 1
  have : IsProbabilityMeasure P := inferInstance
  let Y : ℕ → (ℕ → ℝ) → (Fin 2 → ℝ) :=
    fun n ω i ↦ if i = 0 then ω n + ω (n + 1) else ω n + 2 * ω (n + 1)
  have hind_id : iIndepFun (fun n (ω : ℕ → ℝ) ↦ ω n) P :=
    iIndepFun_infinitePi (X := fun (_ : ℕ) (x : ℝ) ↦ x) (fun _ ↦ measurable_id)
  have hG_coord : ∀ n : ℕ, HasGaussianLaw (fun ω : ℕ → ℝ ↦ ω n) P := fun n ↦
    (⟨(measurable_pi_apply n).aemeasurable, Measure.infinitePi_map_eval _ n⟩ :
      HasLaw (fun ω : ℕ → ℝ ↦ ω n) (gaussianReal 0 1) P).hasGaussianLaw
  have hmean_coord : ∀ n : ℕ, ∫ ω : ℕ → ℝ, ω n ∂P = 0 := fun n ↦ by
    have hlaw : HasLaw (fun ω : ℕ → ℝ ↦ ω n) (gaussianReal 0 1) P :=
      ⟨(measurable_pi_apply n).aemeasurable, Measure.infinitePi_map_eval _ n⟩
    change ∫ ω : ℕ → ℝ, id (ω n) ∂P = 0
    rw [← integral_map (measurable_pi_apply n).aemeasurable (by fun_prop), hlaw.map_eq]
    simp
  have hcov_coord : ∀ a b : ℕ, ∫ ω : ℕ → ℝ, ω a * ω b ∂P = if a = b then 1 else 0 := fun a b ↦ by
    by_cases hab : a = b
    · subst hab
      have hlaw : HasLaw (fun ω : ℕ → ℝ ↦ ω a) (gaussianReal 0 1) P :=
        ⟨(measurable_pi_apply a).aemeasurable, Measure.infinitePi_map_eval _ a⟩
      simp only [↓reduceIte]
      change ∫ ω : ℕ → ℝ, (fun x : ℝ ↦ x * x) (ω a) ∂P = 1
      rw [← integral_map (μ := P) (measurable_pi_apply a).aemeasurable
        (f := fun x : ℝ ↦ x * x) (continuous_id.mul continuous_id).aestronglyMeasurable,
        hlaw.map_eq]
      simpa [sq] using TauCeti.Probability.integral_sq_gaussianReal 0 1
    · simp only [hab, ↓reduceIte]
      rw [(hind_id.indepFun hab).integral_fun_mul_eq_mul_integral
          (measurable_pi_apply a).aestronglyMeasurable
          (measurable_pi_apply b).aestronglyMeasurable, hmean_coord a, hmean_coord b, mul_zero]
  have hG : ∀ (k : ℕ) (idx : Fin k → ℕ), HasGaussianLaw (fun ω (t : Fin k) ↦ Y (idx t) ω) P := by
    intro k idx
    let M := Finset.range ((Finset.univ.sup idx) + 2)
    let L : (M → ℝ) →L[ℝ] (Fin k → (Fin 2 → ℝ)) :=
      { toFun := fun v t i ↦
          let n := idx t
          have hle : idx t ≤ Finset.univ.sup idx := Finset.le_sup (Finset.mem_univ t)
          have hn1 : n ∈ M := Finset.mem_range.mpr (by omega)
          have hn2 : n + 1 ∈ M := Finset.mem_range.mpr (by omega)
          if i = 0 then v ⟨n, hn1⟩ + v ⟨n + 1, hn2⟩ else v ⟨n, hn1⟩ + 2 * v ⟨n + 1, hn2⟩
        map_add' := fun _ _ ↦ by
          ext t i; simp only [Pi.add_apply]; split_ifs <;> ring
        map_smul' := fun _ _ ↦ by
          ext t i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring
        cont := continuous_pi fun t ↦ continuous_pi fun i ↦ by
          dsimp only
          split_ifs <;> fun_prop }
    have hZ_gauss : HasGaussianLaw (fun ω (m : M) ↦ ω m.1) P := by
      have hind_M : iIndepFun (fun (m : M) (ω : ℕ → ℝ) ↦ ω m.1) P :=
        hind_id.precomp Subtype.coe_injective
      exact hind_M.hasGaussianLaw fun m ↦ hG_coord m.1
    have hcomp : L ∘ (fun ω (m : M) ↦ ω m.1) = fun ω (t : Fin k) ↦ Y (idx t) ω := by
      ext ω t i
      dsimp only [Function.comp_apply, L, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
        AddHom.coe_mk, Y]
    rw [← hcomp]
    exact hZ_gauss.map L
  have hmean : ∀ n i, ∫ ω, Y n ω i ∂P = 0 := fun n i ↦ by
    have hi1 : Integrable (fun ω : ℕ → ℝ ↦ ω n) P := (hG_coord n).integrable
    have hi2 : Integrable (fun ω : ℕ → ℝ ↦ ω (n + 1)) P := (hG_coord (n + 1)).integrable
    fin_cases i
    · have hfn : (fun ω : ℕ → ℝ ↦ Y n ω 0) = fun ω ↦ ω n + ω (n + 1) := by
        ext ω; simp [Y]
      change ∫ ω, Y n ω 0 ∂P = 0
      rw [hfn, integral_add hi1 hi2, hmean_coord, hmean_coord, add_zero]
    · have hfn : (fun ω : ℕ → ℝ ↦ Y n ω 1) = fun ω ↦ ω n + 2 * ω (n + 1) := by
        ext ω; simp [Y]
      change ∫ ω, Y n ω 1 ∂P = 0
      rw [hfn, integral_add hi1 (hi2.const_mul 2), integral_const_mul, hmean_coord, hmean_coord,
        mul_zero, add_zero]
  have hcov : ∀ m n i j, ∫ ω, Y m ω i * Y n ω j ∂P = maCovMatrix ((m : ℤ) - n) i j := by
    intro m n i j
    have hm2 (a : ℕ) : MemLp (fun ω : ℕ → ℝ ↦ ω a) 2 P := (hG_coord a).memLp_two
    have hint_prod (a b : ℕ) : Integrable (fun ω : ℕ → ℝ ↦ ω a * ω b) P :=
      (hm2 a).integrable_mul (hm2 b)
    have hcalc (c₁ c₂ : ℝ) :
        ∫ ω : ℕ → ℝ, (ω m + c₁ * ω (m + 1)) * (ω n + c₂ * ω (n + 1)) ∂P =
          (if m = n then 1 else 0) + c₂ * (if m = n + 1 then 1 else 0) +
            c₁ * (if m + 1 = n then 1 else 0) +
            c₁ * c₂ * (if m + 1 = n + 1 then 1 else 0) := by
      have hi1 : Integrable (fun ω : ℕ → ℝ ↦ ω m * ω n + c₂ * (ω m * ω (n + 1))) P :=
        (hint_prod m n).add ((hint_prod m (n + 1)).const_mul c₂)
      have hi2 :
          Integrable (fun ω : ℕ → ℝ ↦
            c₁ * (ω (m + 1) * ω n) + (c₁ * c₂) * (ω (m + 1) * ω (n + 1))) P :=
        ((hint_prod (m + 1) n).const_mul c₁).add ((hint_prod (m + 1) (n + 1)).const_mul (c₁ * c₂))
      have hrew : (fun ω : ℕ → ℝ ↦ (ω m + c₁ * ω (m + 1)) * (ω n + c₂ * ω (n + 1))) =
          fun ω ↦ (ω m * ω n + c₂ * (ω m * ω (n + 1))) +
            (c₁ * (ω (m + 1) * ω n) + (c₁ * c₂) * (ω (m + 1) * ω (n + 1))) :=
        funext fun ω ↦ by ring
      rw [hrew, integral_add hi1 hi2,
        integral_add (hint_prod m n) ((hint_prod m (n + 1)).const_mul c₂),
        integral_add ((hint_prod (m + 1) n).const_mul c₁)
          ((hint_prod (m + 1) (n + 1)).const_mul (c₁ * c₂)),
        integral_const_mul, integral_const_mul, integral_const_mul,
        hcov_coord m n, hcov_coord m (n + 1), hcov_coord (m + 1) n, hcov_coord (m + 1) (n + 1)]
      ring
    have hfin (c₁ c₂ : ℝ) :
        (if m = n then 1 else 0) + c₂ * (if m = n + 1 then 1 else 0) +
          c₁ * (if m + 1 = n then 1 else 0) + c₁ * c₂ * (if m + 1 = n + 1 then 1 else 0) =
          (if (m : ℤ) - n = 0 then 1 + c₁ * c₂
           else if (m : ℤ) - n = 1 then c₂
           else if (m : ℤ) - n = -1 then c₁ else 0) := by
      by_cases hm_n : m = n <;> by_cases hmn1 : m = n + 1 <;> by_cases hm1n : m + 1 = n <;>
        try omega
      · subst hm_n
        have h1 : m ≠ m + 1 := by omega
        have h2 : m + 1 ≠ m := by omega
        simp only [↓reduceIte, h1, h2, sub_self]
        ring
      · subst hmn1
        have h1 : n + 1 ≠ n := by omega
        have h2 : n + 1 + 1 ≠ n := by omega
        have h3 : n + 1 + 1 ≠ n + 1 := by omega
        have h4 : ((n + 1 : ℕ) : ℤ) - (n : ℤ) = 1 := by omega
        simp only [↓reduceIte, h1, h2, h3, h4, one_ne_zero]
        ring
      · subst hm1n
        have h1 : m ≠ m + 1 := by omega
        have h2 : m ≠ m + 1 + 1 := by omega
        have h3 : m + 1 ≠ m + 1 + 1 := by omega
        have h4 : (m : ℤ) - ((m + 1 : ℕ) : ℤ) = -1 := by omega
        simp only [↓reduceIte, h1, h2, h3, h4]
        norm_num
      · have hne0 : (m : ℤ) - n ≠ 0 := by omega
        have hne1 : (m : ℤ) - n ≠ 1 := by omega
        have hnem1 : (m : ℤ) - n ≠ -1 := by omega
        have hne_last : m + 1 ≠ n + 1 := by omega
        simp only [hm_n, ↓reduceIte, hmn1, hm1n, hne0, hne1, hnem1, hne_last]
        ring
    have h10ne : (1 : Fin 2) ≠ 0 := by decide
    fin_cases i <;> fin_cases j
    · simp only [Fin.zero_eta, Fin.isValue, Y, maCovMatrix, Matrix.of_apply, ↓reduceIte]
      have h00 := (hcalc 1 1).trans (hfin 1 1); simp only [one_mul] at h00; rw [h00]
      split_ifs <;> norm_num
    · simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Y, maCovMatrix, Matrix.of_apply,
        ↓reduceIte, h10ne]
      have h01 := (hcalc 1 2).trans (hfin 1 2); simp only [one_mul] at h01; rw [h01]
      split_ifs <;> norm_num
    · simp only [Fin.mk_one, Fin.isValue, Fin.zero_eta, Y, maCovMatrix, Matrix.of_apply,
        ↓reduceIte, h10ne]
      have h10 := (hcalc 2 1).trans (hfin 2 1); simp only [one_mul] at h10; rw [h10]
      split_ifs <;> norm_num
    · simp only [Fin.mk_one, Fin.isValue, Y, maCovMatrix, Matrix.of_apply, h10ne, ↓reduceIte]
      rw [(hcalc 2 2).trans (hfin 2 2)]; split_ifs <;> norm_num
  have hsumm : ∀ i j : Fin 2, Summable (fun h : ℤ ↦ (maCovMatrix h i j) ^ 2) := fun i j ↦
    summable_of_ne_finset_zero (s := {-1, 0, 1}) fun h hh ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hh
      simp [maCovMatrix, hh.1, hh.2.1, hh.2.2]
  have htend_cov : ∀ i j : Fin 2,
      Tendsto (fun k : ℕ ↦ maCovMatrix (k : ℤ) i j) atTop (𝓝 0) := fun i j ↦
    tendsto_const_nhds.congr' (by
      filter_upwards [eventually_ge_atTop 2] with k hk
      simp [maCovMatrix, show k ≠ 0 by omega, show k ≠ 1 by omega, show (k : ℤ) ≠ -1 by omega])
  have hErg : IsErgodicProcess Y P :=
    isErgodicProcess_of_gaussian_cov_tendsto_zero hG hmean hcov htend_cov
  have hΓ1_ne : maCovMatrix 1 ≠ 0 := fun h ↦ by
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h
    simp [maCovMatrix] at h00
  have hR_explicit :
      quadraticLimitCov maCovMatrix =
        Matrix.of fun i j : Fin 2 ↦
          if i = 0 then (if j = 0 then 12 else 28) else (if j = 0 then 28 else 66) := by
    have hsum_3 (i j : Fin 2) :
        ∑' h : ℤ, maCovMatrix h i j ^ 2 =
          maCovMatrix (-1) i j ^ 2 + maCovMatrix 0 i j ^ 2 + maCovMatrix 1 i j ^ 2 := by
      rw [tsum_eq_sum (s := {-1, 0, 1}) fun h hh ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hh
        simp [maCovMatrix, hh.1, hh.2.1, hh.2.2]]
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      ring
    ext i j
    rw [quadraticLimitCov_apply, hsum_3 i j]
    fin_cases i <;> fin_cases j <;> simp [maCovMatrix] <;> norm_num
  have hR_pd : (quadraticLimitCov maCovMatrix).PosDef := by
    rw [hR_explicit, Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp, fun x hx ↦ ?_⟩
    have hquad : star x ⬝ᵥ (Matrix.of fun i j : Fin 2 ↦
        if i = 0 then (if j = 0 then (12 : ℝ) else 28)
        else (if j = 0 then 28 else 66)).mulVec x =
        12 * (x 0 + 7 / 3 * x 1) ^ 2 + (2 / 3) * x 1 ^ 2 := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.of_apply,
        ite_true, Fin.isValue, show (1 : Fin 2) ≠ 0 by decide, ite_false]
      ring
    rw [hquad]
    by_cases hx1 : x 1 = 0
    · have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (by ext i; fin_cases i <;> [exact h0; exact hx1])
      rw [hx1, mul_zero, add_zero, zero_pow two_ne_zero, mul_zero, add_zero]; positivity
    · positivity
  have hclt := tendstoInDistribution_inv_sqrt_sum_sq_sub_multivariateGaussian
    hG hmean hcov hsumm ⟨aemeasurable_id, Measure.map_id⟩
  exact ⟨inferInstance, P, inferInstance, Y, maCovMatrix, hG, hmean, hcov, hsumm, hErg,
    hΓ1_ne, hR_pd, hclt⟩
end Witness
end ProbabilityTheory
