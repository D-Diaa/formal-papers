module

public import PaperLib.Analysis.Sobolev.LocalBesselPotential
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

import TauCeti.Analysis.Distribution.Sobolev
import TauCeti.Analysis.Distribution.TemperedDistribution.Deriv
import TauCeti.Analysis.Distribution.TemperedDistribution.LaplacianResolvent
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Distribution.TemperedDistribution.SmulLeft
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity
import TauCeti.Analysis.Sobolev.BesselPotential.Multiplication

/-!
# Constant-Coefficient Elliptic Regularity on Bessel-Potential Sobolev Spaces

This module develops constant-coefficient linear partial differential operators $P(D)$ on
distributions $\mathcal{D}'(\Omega, \mathbb{C})$ and tempered distributions
$\mathcal{S}'(\mathbb{R}^n, \mathbb{C})$ (with $D_j = -i \partial_j$), ellipticity of polynomial
symbols, high-frequency symbol coercivity, commutator order reduction, global compactly supported
Sobolev lifting, and Folland's nested-cutoff interior elliptic regularity theorem on local
Bessel-potential Sobolev spaces $H^s_{\mathrm{loc}}(\Omega, \mathbb{C})$.

## Main declarations

* `MvPolynomial.principalSymbol`, `MvPolynomial.IsEllipticOfOrder`: degree-$N$ principal symbol and
  ellipticity of order $N$ for $P \in \mathbb{C}[X_1, \dots, X_n]$, together with the Laplacian
  symbol `MvPolynomial.laplacianSymbol`, its ellipticity witness
  `MvPolynomial.isEllipticOfOrder_laplacianSymbol`, and the non-elliptic witness
  `MvPolynomial.not_isEllipticOfOrder_X_zero` for $n \ge 2$.
* `TemperedDistribution.constCoeffPDOCLM`, `Distribution.constCoeffPDOCLM`: constant-coefficient
  differential operators $P(D)$ ($D_j = -i \partial_j$) on $\mathcal{S}'(\mathbb{R}^n, \mathbb{C})$
  and $\mathcal{D}'(\Omega, \mathbb{C})$, with restriction compatibility
  `TemperedDistribution.constCoeffPDOCLM_toDistributionOnLM`, Fourier symbol identity
  `TemperedDistribution.fourier_constCoeffPDOCLM`, Laplacian specialization
  `Distribution.constCoeffPDOCLM_laplacianSymbol`, and commutator regularity
  `TemperedDistribution.MemSobolev.commutator_constCoeffPDOCLM_smulLeftCLM`.
* `MvPolynomial.IsEllipticOfOrder.exists_norm_aeval_two_pi_ge`: high-frequency coercivity lower
  bound $C (1 + \|\xi\|^2)^{N/2} \le \|P(2\pi \xi)\|$ for $\|\xi\| > R$.
* `MvPolynomial.IsEllipticOfOrder.memSobolev_add_of_memSobolev`,
  `MvPolynomial.IsEllipticOfOrder.memSobolev_add_of_compact_dsupport`: global Sobolev $+N$ lifting
  for elliptic $P(D)$.
* `MvPolynomial.IsEllipticOfOrder.memLocalSobolev_add_of_constCoeffPDOCLM`: interior
  constant-coefficient elliptic regularity $P(D) u \in H^s_{\mathrm{loc}}(\Omega) \implies
  u \in H^{s + N}_{\mathrm{loc}}(\Omega)$.
* `Distribution.memLocalSobolev_add_two_of_neg_laplacianCLM`,
  `Distribution.exists_laplacianSymbol_singular_pde`: second-order regularity for $-\Delta$ and a
  genuinely singular non-vacuity witness on open neighborhoods of $0 \in \mathbb{R}^n$ ($n \ge 1$).
-/

public section

noncomputable section

open Complex Filter FourierTransform LineDeriv MeasureTheory Module Set TopologicalSpace
open scoped BesselPotentialSpace ContDiff Distributions ENNReal Laplacian NNReal Real
  SchwartzMap Topology

/-! ### Section 1: Principal symbol, ellipticity, and symbol coercivity -/

namespace MvPolynomial

section PrincipalSymbol

variable {n : ℕ}

/-- The degree-`N` principal symbol of a multivariable polynomial `P : MvPolynomial (Fin n) ℂ`,
defined as its homogeneous component of degree `N`. -/
def principalSymbol (N : ℕ) (P : MvPolynomial (Fin n) ℂ) : MvPolynomial (Fin n) ℂ :=
  homogeneousComponent N P

/-- Definitional unfolding of `MvPolynomial.principalSymbol`. -/
theorem principalSymbol_def (N : ℕ) (P : MvPolynomial (Fin n) ℂ) :
    principalSymbol N P = homogeneousComponent N P := by
  rfl

/-- `principalSymbol N P` is homogeneous of degree `N`. -/
theorem principalSymbol_isHomogeneous (N : ℕ) (P : MvPolynomial (Fin n) ℂ) :
    (principalSymbol N P).IsHomogeneous N :=
  homogeneousComponent_isHomogeneous N P

@[simp]
theorem principalSymbol_zero (N : ℕ) : principalSymbol N (0 : MvPolynomial (Fin n) ℂ) = 0 :=
  map_zero (homogeneousComponent N)

theorem principalSymbol_add (N : ℕ) (P Q : MvPolynomial (Fin n) ℂ) :
    principalSymbol N (P + Q) = principalSymbol N P + principalSymbol N Q :=
  map_add (homogeneousComponent N) P Q

theorem principalSymbol_smul (N : ℕ) (c : ℂ) (P : MvPolynomial (Fin n) ℂ) :
    principalSymbol N (c • P) = c • principalSymbol N P :=
  map_smul (homogeneousComponent N) c P

theorem principalSymbol_eq_self {N : ℕ} {P : MvPolynomial (Fin n) ℂ} (hP : P.IsHomogeneous N) :
    principalSymbol N P = P :=
  homogeneousComponent_eq_self hP

/-- Scaling law for evaluating a homogeneous polynomial of degree `d`. -/
private lemma aeval_smul_of_isHomogeneous {d : ℕ} {Q : MvPolynomial (Fin n) ℂ}
    (hQ : Q.IsHomogeneous d) (c : ℂ) (v : Fin n → ℂ) :
    aeval (fun i ↦ c * v i) Q = c ^ d * aeval v Q := by
  conv_lhs => rw [← Q.support_sum_monomial_coeff]
  conv_rhs => rw [← Q.support_sum_monomial_coeff]
  rw [map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  have hdeg : ∑ i ∈ α.support, α i = d := (hQ.degree_eq_sum_deg_support hα).symm
  rw [aeval_monomial, aeval_monomial, Algebra.algebraMap_self, RingHom.id_apply]
  have hprod : (α.prod fun i k ↦ (c * v i) ^ k) = c ^ d * (α.prod fun i k ↦ v i ^ k) := by
    simp only [Finsupp.prod, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdeg]
  rw [hprod]; ring

/-- A complex polynomial `P : MvPolynomial (Fin n) ℂ` is **elliptic of order `N`** if its total
degree is at most `N` and its degree-`N` principal symbol is nonvanishing on `ℝ^n \ {0}`. -/
def IsEllipticOfOrder (N : ℕ) (P : MvPolynomial (Fin n) ℂ) : Prop :=
  P.totalDegree ≤ N ∧
    ∀ ξ : EuclideanSpace ℝ (Fin n), ξ ≠ 0 →
      aeval (fun i ↦ (ξ i : ℂ)) (P.principalSymbol N) ≠ 0

/-- Definitional characterization of `MvPolynomial.IsEllipticOfOrder`. -/
@[grind =]
theorem isEllipticOfOrder_iff (N : ℕ) (P : MvPolynomial (Fin n) ℂ) :
    P.IsEllipticOfOrder N ↔
      P.totalDegree ≤ N ∧
        ∀ ξ : EuclideanSpace ℝ (Fin n), ξ ≠ 0 →
          aeval (fun i ↦ (ξ i : ℂ)) (P.principalSymbol N) ≠ 0 :=
  Iff.rfl

/-- An elliptic polynomial of order `N` has total degree at most `N`. -/
theorem IsEllipticOfOrder.totalDegree_le {N : ℕ} {P : MvPolynomial (Fin n) ℂ}
    (hP : P.IsEllipticOfOrder N) : P.totalDegree ≤ N :=
  hP.1

/-- The principal symbol of an elliptic polynomial of order `N` does not vanish on `ℝ^n \ {0}`. -/
theorem IsEllipticOfOrder.aeval_principalSymbol_ne_zero {N : ℕ} {P : MvPolynomial (Fin n) ℂ}
    (hP : P.IsEllipticOfOrder N) {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ξ ≠ 0) :
    aeval (fun i ↦ (ξ i : ℂ)) (P.principalSymbol N) ≠ 0 :=
  hP.2 ξ hξ

/-- The polynomial symbol `L_n = ∑ i, X_i^2` of the negative Laplacian `-Δ` in `n` variables. -/
def laplacianSymbol (n : ℕ) : MvPolynomial (Fin n) ℂ :=
  ∑ i : Fin n, X i ^ 2

/-- Definitional unfolding of `MvPolynomial.laplacianSymbol`. -/
theorem laplacianSymbol_def (n : ℕ) : laplacianSymbol n = ∑ i : Fin n, X i ^ 2 := by
  rfl

/-- `laplacianSymbol n` is homogeneous of degree `2`. -/
theorem isHomogeneous_laplacianSymbol (n : ℕ) : (laplacianSymbol n).IsHomogeneous 2 :=
  IsHomogeneous.sum _ _ _ fun i _ ↦ isHomogeneous_X_pow i 2

@[simp]
theorem principalSymbol_laplacianSymbol (n : ℕ) :
    (laplacianSymbol n).principalSymbol 2 = laplacianSymbol n :=
  principalSymbol_eq_self (isHomogeneous_laplacianSymbol n)

/-- Evaluating `laplacianSymbol n` at a real vector `ξ ∈ ℝ^n` yields `‖ξ‖^2`. -/
@[simp]
theorem aeval_laplacianSymbol (ξ : EuclideanSpace ℝ (Fin n)) :
    aeval (fun i ↦ (ξ i : ℂ)) (laplacianSymbol n) = ((‖ξ‖ ^ 2 : ℝ) : ℂ) := by
  rw [laplacianSymbol_def, map_sum, EuclideanSpace.norm_sq_eq]
  simp [Real.norm_eq_abs, sq_abs]

/-- The Laplacian symbol `∑ i, X_i^2` is elliptic of order `2`. -/
theorem isEllipticOfOrder_laplacianSymbol (n : ℕ) :
    (laplacianSymbol n).IsEllipticOfOrder 2 := by
  refine ⟨(isHomogeneous_laplacianSymbol n).totalDegree_le, fun ξ hξ ↦ ?_⟩
  rw [principalSymbol_laplacianSymbol, aeval_laplacianSymbol]
  exact_mod_cast (sq_pos_of_pos (norm_pos_iff.mpr hξ)).ne'

/-- Non-elliptic witness: in dimension `n ≥ 2`, the coordinate monomial `X 0` is not elliptic of
any order `N`. -/
theorem not_isEllipticOfOrder_X_zero {n : ℕ} (hn : 2 ≤ n) (N : ℕ) :
    ¬ (X (⟨0, by omega⟩ : Fin n) : MvPolynomial (Fin n) ℂ).IsEllipticOfOrder N := by
  intro hX
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hi : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  let e₁ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i₁ (1 : ℝ)
  have he₁ : e₁ ≠ 0 := fun h0 ↦ by
    have hval : e₁ i₁ = 0 := by rw [h0]; rfl
    simp [e₁, EuclideanSpace.single] at hval
  have hne := hX.aeval_principalSymbol_ne_zero he₁
  have hps : (X i₀ : MvPolynomial (Fin n) ℂ).principalSymbol N =
      if N = 1 then X i₀ else 0 :=
    homogeneousComponent_of_mem (isHomogeneous_X ℂ i₀)
  rw [hps] at hne
  split_ifs at hne with hN
  · rw [aeval_X] at hne
    have hcoord : e₁ i₀ = 0 := by simp [e₁, EuclideanSpace.single, hi]
    exact hne (by simp [hcoord])
  · exact hne (map_zero _)

/-- Monomial upper bound for a homogeneous polynomial evaluated at `2π ξ`. -/
private lemma norm_aeval_two_pi_le_of_isHomogeneous {k : ℕ} {Q : MvPolynomial (Fin n) ℂ}
    (hQ : Q.IsHomogeneous k) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ ξ : EuclideanSpace ℝ (Fin n),
      ‖aeval (fun i ↦ ((2 * π * ξ i : ℝ) : ℂ)) Q‖ ≤ M * ‖ξ‖ ^ k := by
  refine ⟨∑ α ∈ Q.support, ‖Q.coeff α‖ * (2 * π) ^ k,
    Finset.sum_nonneg fun α _ ↦ by positivity, fun ξ ↦ ?_⟩
  conv_lhs => rw [← Q.support_sum_monomial_coeff, map_sum]
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun α hα ↦ ?_)
  have hdeg : ∑ i ∈ α.support, α i = k := (hQ.degree_eq_sum_deg_support hα).symm
  rw [aeval_monomial, Algebra.algebraMap_self, RingHom.id_apply, norm_mul, mul_assoc]
  gcongr
  rw [Finsupp.prod, norm_prod]
  calc ∏ i ∈ α.support, ‖(((2 * π * ξ i : ℝ) : ℂ) ^ α i)‖
      ≤ ∏ i ∈ α.support, (2 * π * ‖ξ‖) ^ α i := by
        gcongr with i _
        rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_mul,
          abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
        gcongr
        exact PiLp.norm_apply_le ξ i
    _ = (2 * π * ‖ξ‖) ^ k := by rw [Finset.prod_pow_eq_pow_sum, hdeg]
    _ = (2 * π) ^ k * ‖ξ‖ ^ k := mul_pow _ _ _

/-- **High-frequency symbol coercivity for elliptic polynomials.** If `P` is elliptic of order `N`,
there exist constants `C > 0` and `R > 0` such that `C * (1 + ‖ξ‖^2)^(N/2) ≤ ‖P(2π ξ)‖` whenever
`‖ξ‖ > R`. -/
theorem IsEllipticOfOrder.exists_norm_aeval_two_pi_ge {N : ℕ} {P : MvPolynomial (Fin n) ℂ}
    (hP : P.IsEllipticOfOrder N) :
    ∃ C > 0, ∃ R > 0, ∀ ξ : EuclideanSpace ℝ (Fin n), R < ‖ξ‖ →
      C * (1 + ‖ξ‖ ^ 2) ^ ((N : ℝ) / 2) ≤ ‖aeval (fun i ↦ ((2 * π * ξ i : ℝ) : ℂ)) P‖ := by
  by_cases hn : n = 0
  · subst hn
    refine ⟨1, one_pos, 1, one_pos, fun ξ hξ ↦ ?_⟩
    rw [Subsingleton.elim ξ 0, norm_zero] at hξ
    linarith
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
  let S : Set (EuclideanSpace ℝ (Fin n)) := Metric.sphere 0 1
  have hS_ne : S.Nonempty := ⟨EuclideanSpace.single ⟨0, hn_pos⟩ (1 : ℝ), by
    simp [S, PiLp.norm_single 2 (fun _ : Fin n ↦ ℝ)]⟩
  have hcont_aeval : ∀ Q : MvPolynomial (Fin n) ℂ,
      Continuous (fun (v : EuclideanSpace ℝ (Fin n)) ↦ aeval (fun i ↦ (v i : ℂ)) Q) := by
    intro Q
    induction Q using MvPolynomial.induction_on with
    | C c => simpa only [aeval_C] using continuous_const
    | add p q hp hq =>
      simp only [map_add]
      exact hp.add hq
    | mul_X p i hp =>
      simp only [map_mul, aeval_X]
      exact hp.mul (Complex.continuous_ofReal.comp (EuclideanSpace.proj i).continuous)
  obtain ⟨v₀, hv₀S, hv₀_min⟩ :=
    (isCompact_sphere (0 : EuclideanSpace ℝ (Fin n)) 1).exists_isMinOn hS_ne
      (hcont_aeval (P.principalSymbol N)).norm.continuousOn
  let c₀ : ℝ := ‖aeval (fun i ↦ (v₀ i : ℂ)) (P.principalSymbol N)‖
  have hc₀_pos : 0 < c₀ := norm_pos_iff.mpr (hP.aeval_principalSymbol_ne_zero fun h0 ↦ by
    have h1 : ‖v₀‖ = 1 := by simpa [S] using hv₀S
    rw [h0, norm_zero] at h1; exact zero_ne_one h1)
  have hPN_lb : ∀ ξ : EuclideanSpace ℝ (Fin n), ξ ≠ 0 →
      c₀ * (2 * π) ^ N * ‖ξ‖ ^ N ≤
        ‖aeval (fun i ↦ ((2 * π * ξ i : ℝ) : ℂ)) (P.principalSymbol N)‖ := by
    intro ξ hξ
    let u : EuclideanSpace ℝ (Fin n) := ‖ξ‖⁻¹ • ξ
    have huS : u ∈ S := by simp [S, u, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hξ)]
    have hfun : (fun i : Fin n ↦ ((2 * π * ξ i : ℝ) : ℂ)) =
        fun i : Fin n ↦ (((2 * π * ‖ξ‖ : ℝ) : ℂ)) * (u i : ℂ) := by
      funext i
      simp only [u, PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_inv]
      have hne : (‖ξ‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hξ
      field_simp [hne]
    rw [hfun, aeval_smul_of_isHomogeneous (principalSymbol_isHomogeneous N P), norm_mul, norm_pow,
      Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow (2 * π) ‖ξ‖ N]
    have hmin : c₀ ≤ ‖aeval (fun i ↦ (u i : ℂ)) (P.principalSymbol N)‖ := hv₀_min huS
    calc c₀ * (2 * π) ^ N * ‖ξ‖ ^ N = (2 * π) ^ N * ‖ξ‖ ^ N * c₀ := by ring
      _ ≤ (2 * π) ^ N * ‖ξ‖ ^ N * ‖aeval (fun i ↦ (u i : ℂ)) (P.principalSymbol N)‖ := by gcongr
  have hsplit : P = P.principalSymbol N + ∑ k ∈ Finset.range N, homogeneousComponent k P := by
    have hpad : ∑ k ∈ Finset.range (N + 1), homogeneousComponent k P =
        ∑ k ∈ Finset.range (P.totalDegree + 1), homogeneousComponent k P :=
      (Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hP.totalDegree_le)) fun k hk hnot ↦ by
        rw [Finset.mem_range] at hk hnot
        exact homogeneousComponent_eq_zero k P (by omega)).symm
    conv_lhs => rw [← sum_homogeneousComponent P, ← hpad, Finset.sum_range_succ, add_comm]
    rfl
  choose M hM_nonneg hM using fun k : Fin N ↦
    norm_aeval_two_pi_le_of_isHomogeneous (homogeneousComponent_isHomogeneous k.1 P)
  let Mtot : ℝ := ∑ k : Fin N, M k
  have hMtot_nonneg : 0 ≤ Mtot := Finset.sum_nonneg fun k _ ↦ hM_nonneg k
  let C : ℝ := c₀ * (2 * π) ^ N / (2 * (2 : ℝ) ^ ((N : ℝ) / 2))
  let R : ℝ := max 1 (2 * Mtot / (c₀ * (2 * π) ^ N))
  refine ⟨C, by positivity, R, lt_of_lt_of_le one_pos (le_max_left _ _), fun ξ hξR ↦ ?_⟩
  have hξ1 : 1 < ‖ξ‖ := lt_of_le_of_lt (le_max_left _ _) hξR
  have hξ_ne : ξ ≠ 0 := norm_pos_iff.mp (by linarith)
  have hbr : (1 + ‖ξ‖ ^ 2) ^ ((N : ℝ) / 2) ≤ (2 : ℝ) ^ ((N : ℝ) / 2) * ‖ξ‖ ^ N := by
    calc (1 + ‖ξ‖ ^ 2) ^ ((N : ℝ) / 2)
        ≤ (2 * ‖ξ‖ ^ 2) ^ ((N : ℝ) / 2) :=
          Real.rpow_le_rpow (by positivity) (by nlinarith) (by positivity)
      _ = (2 : ℝ) ^ ((N : ℝ) / 2) * (‖ξ‖ ^ 2) ^ ((N : ℝ) / 2) :=
          Real.mul_rpow (by positivity) (by positivity)
      _ = (2 : ℝ) ^ ((N : ℝ) / 2) * ‖ξ‖ ^ N := by
          congr 1
          rw [← Real.rpow_natCast ‖ξ‖ 2, ← Real.rpow_mul (norm_nonneg ξ),
            show ((2 : ℕ) : ℝ) * ((N : ℝ) / 2) = (N : ℝ) by norm_num; ring, Real.rpow_natCast]
  have hlow_le : ‖aeval (fun i ↦ ((2 * π * ξ i : ℝ) : ℂ))
      (∑ k ∈ Finset.range N, homogeneousComponent k P)‖ ≤
      (1 / 2) * (c₀ * (2 * π) ^ N * ‖ξ‖ ^ N) := by
    cases N with
    | zero => simp only [Finset.range_zero, Finset.sum_empty, map_zero, norm_zero]; positivity
    | succ N' =>
      rw [map_sum]
      have hsum_le : ‖∑ k ∈ Finset.range (N' + 1),
            aeval (fun i ↦ ((2 * π * ξ i : ℝ) : ℂ)) (homogeneousComponent k P)‖ ≤
          Mtot * ‖ξ‖ ^ N' := by
        calc ‖∑ k ∈ Finset.range (N' + 1),
                aeval (fun i ↦ ((2 * π * ξ i : ℝ) : ℂ)) (homogeneousComponent k P)‖
            ≤ ∑ k ∈ Finset.range (N' + 1),
                ‖aeval (fun i ↦ ((2 * π * ξ i : ℝ) : ℂ)) (homogeneousComponent k P)‖ :=
              norm_sum_le _ _
          _ = ∑ k : Fin (N' + 1),
                ‖aeval (fun i ↦ ((2 * π * ξ i : ℝ) : ℂ)) (homogeneousComponent k.1 P)‖ := by
              rw [← Fin.sum_univ_eq_sum_range]
          _ ≤ ∑ k : Fin (N' + 1), M k * ‖ξ‖ ^ N' := Finset.sum_le_sum fun k _ ↦
              (hM k ξ).trans (mul_le_mul_of_nonneg_left
                (pow_le_pow_right₀ hξ1.le (Nat.lt_succ_iff.mp k.2)) (hM_nonneg k))
          _ = Mtot * ‖ξ‖ ^ N' := by rw [← Finset.sum_mul]
      have hM_mul : 2 * Mtot ≤ c₀ * (2 * π) ^ (N' + 1) * ‖ξ‖ := by
        have hR2 : 2 * Mtot / (c₀ * (2 * π) ^ (N' + 1)) < ‖ξ‖ :=
          lt_of_le_of_lt (le_max_right _ _) hξR
        have hpos : 0 < c₀ * (2 * π) ^ (N' + 1) := by positivity
        exact ((div_lt_iff₀ hpos).mp hR2).le.trans (by ring_nf; rfl)
      calc ‖∑ k ∈ Finset.range (N' + 1),
              aeval (fun i ↦ ((2 * π * ξ i : ℝ) : ℂ)) (homogeneousComponent k P)‖
          ≤ Mtot * ‖ξ‖ ^ N' := hsum_le
        _ ≤ (1 / 2) * (c₀ * (2 * π) ^ (N' + 1) * ‖ξ‖) * ‖ξ‖ ^ N' := by gcongr; linarith
        _ = (1 / 2) * (c₀ * (2 * π) ^ (N' + 1) * ‖ξ‖ ^ (N' + 1)) := by rw [pow_succ]; ring
  have hrev : (1 / 2) * (c₀ * (2 * π) ^ N * ‖ξ‖ ^ N) ≤
      ‖aeval (fun i ↦ ((2 * π * ξ i : ℝ) : ℂ)) P‖ := by
    rw [hsplit, map_add]
    have htri := norm_sub_norm_le
      (aeval (fun i ↦ ((2 * π * ξ i : ℝ) : ℂ)) (P.principalSymbol N))
      (-aeval (fun i ↦ ((2 * π * ξ i : ℝ) : ℂ))
        (∑ k ∈ Finset.range N, homogeneousComponent k P))
    rw [sub_neg_eq_add, norm_neg] at htri
    linarith [hPN_lb ξ hξ_ne]
  calc C * (1 + ‖ξ‖ ^ 2) ^ ((N : ℝ) / 2)
      ≤ C * ((2 : ℝ) ^ ((N : ℝ) / 2) * ‖ξ‖ ^ N) := by gcongr
    _ = (1 / 2) * (c₀ * (2 * π) ^ N * ‖ξ‖ ^ N) := by
        dsimp only [C]
        have h2 : (2 : ℝ) ^ ((N : ℝ) / 2) ≠ 0 := by positivity
        field_simp [h2]
    _ ≤ ‖aeval (fun i ↦ ((2 * π * ξ i : ℝ) : ℂ)) P‖ := hrev

end PrincipalSymbol

end MvPolynomial

/-! ### Section 2: Constant-coefficient PDOs on `𝓢'` and `𝓓'`, Fourier symbols, and commutators -/

section CommutingOperators

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [IsTopologicalAddGroup V]

private def monomialEndCLM {n : ℕ} (T : Fin n → (V →L[ℂ] V)) (α : Fin n →₀ ℕ) : V →L[ℂ] V :=
  ((List.finRange n).map fun i ↦ T i ^ α i).prod

private lemma monomialEndCLM_zero {n : ℕ} (T : Fin n → (V →L[ℂ] V)) :
    monomialEndCLM T 0 = 1 := by
  simp [monomialEndCLM]

private lemma list_prod_mul_of_commute {R : Type*} [Monoid R] {l₁ l₂ : List R}
    (hcomm : ∀ a ∈ l₁, ∀ b ∈ l₂, Commute a b) (hlen : l₁.length = l₂.length) :
    (List.zipWith (· * ·) l₁ l₂).prod = l₁.prod * l₂.prod := by
  induction l₁ generalizing l₂ with
  | nil => cases l₂ <;> simp_all
  | cons a l₁ ih =>
    cases l₂ with
    | nil => simp at hlen
    | cons b l₂ =>
      simp only [List.zipWith_cons_cons, List.prod_cons]
      rw [ih (fun x hx y hy ↦ hcomm x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy))
        (Nat.succ.inj hlen)]
      have hbl₁ : Commute b l₁.prod :=
        Commute.list_prod_right l₁ b fun x hx ↦
          (hcomm x (List.mem_cons_of_mem _ hx) b List.mem_cons_self).symm
      calc a * b * (l₁.prod * l₂.prod) = a * (b * l₁.prod) * l₂.prod := by simp [mul_assoc]
        _ = a * (l₁.prod * b) * l₂.prod := by rw [hbl₁.eq]
        _ = a * l₁.prod * (b * l₂.prod) := by simp [mul_assoc]

private lemma monomialEndCLM_add {n : ℕ} {T : Fin n → (V →L[ℂ] V)}
    (hcomm : ∀ i j, Commute (T i) (T j)) (α β : Fin n →₀ ℕ) :
    monomialEndCLM T (α + β) = monomialEndCLM T α * monomialEndCLM T β := by
  unfold monomialEndCLM
  have hzip : ((List.finRange n).map fun i ↦ T i ^ (α + β) i) =
      List.zipWith (· * ·) ((List.finRange n).map fun i ↦ T i ^ α i)
        ((List.finRange n).map fun i ↦ T i ^ β i) := by
    rw [List.zipWith_map_left, List.zipWith_map_right]
    refine List.ext_getElem (by simp) fun k hk₁ hk₂ ↦ by simp [pow_add]
  rw [hzip]
  refine list_prod_mul_of_commute (fun a ha b hb ↦ ?_) (by simp)
  rcases List.mem_map.mp ha with ⟨i, -, rfl⟩
  rcases List.mem_map.mp hb with ⟨j, -, rfl⟩
  exact (hcomm i j).pow_pow _ _

private lemma monomialEndCLM_single {n : ℕ} (T : Fin n → (V →L[ℂ] V)) (j : Fin n) (k : ℕ) :
    monomialEndCLM T (Finsupp.single j k) = T j ^ k := by
  unfold monomialEndCLM
  have hsplit : ∀ (l : List (Fin n)), l.Nodup →
      (l.map fun i ↦ T i ^ Finsupp.single j k i).prod = if j ∈ l then T j ^ k else 1 := by
    intro l hl
    induction l with
    | nil => simp
    | cons a l ih =>
      rcases List.nodup_cons.mp hl with ⟨ha, hl'⟩
      simp only [List.map_cons, List.prod_cons, ih hl', List.mem_cons]
      by_cases hja : j = a
      · subst hja; simp [ha]
      · simp [hja, Finsupp.single_eq_of_ne (Ne.symm hja)]
  rw [hsplit _ (List.nodup_finRange n)]
  simp [List.mem_finRange]

variable [ContinuousConstSMul ℂ V]

private def evalCommCLM {n : ℕ} (T : Fin n → (V →L[ℂ] V)) (P : MvPolynomial (Fin n) ℂ) :
    V →L[ℂ] V :=
  ∑ α ∈ P.support, P.coeff α • monomialEndCLM T α

private lemma evalCommCLM_zero {n : ℕ} (T : Fin n → (V →L[ℂ] V)) : evalCommCLM T 0 = 0 := by
  simp [evalCommCLM]

private lemma evalCommCLM_add {n : ℕ} (T : Fin n → (V →L[ℂ] V)) (P Q : MvPolynomial (Fin n) ℂ) :
    evalCommCLM T (P + Q) = evalCommCLM T P + evalCommCLM T Q := by
  classical
  unfold evalCommCLM
  have hsum (R : MvPolynomial (Fin n) ℂ) (hR : R.support ⊆ P.support ∪ Q.support) :
      ∑ α ∈ R.support, R.coeff α • monomialEndCLM T α =
        ∑ α ∈ P.support ∪ Q.support, R.coeff α • monomialEndCLM T α :=
    Finset.sum_subset hR fun α _ hnot ↦ by
      rw [MvPolynomial.mem_support_iff, not_not] at hnot; simp [hnot]
  rw [hsum (P + Q) MvPolynomial.support_add, hsum P Finset.subset_union_left,
    hsum Q Finset.subset_union_right, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  have hc : (P + Q).coeff α = P.coeff α + Q.coeff α := by simp
  rw [hc, add_smul]

private lemma evalCommCLM_smul {n : ℕ} (T : Fin n → (V →L[ℂ] V)) (c : ℂ)
    (P : MvPolynomial (Fin n) ℂ) :
    evalCommCLM T (c • P) = c • evalCommCLM T P := by
  classical
  unfold evalCommCLM
  rw [Finset.smul_sum, Finset.sum_subset MvPolynomial.support_smul]
  · refine Finset.sum_congr rfl fun α _ ↦ by rw [MvPolynomial.coeff_smul, smul_eq_mul, mul_smul]
  · intro α _ hnot
    rw [MvPolynomial.mem_support_iff, not_not] at hnot
    rw [hnot, zero_smul]

private lemma evalCommCLM_monomial {n : ℕ} (T : Fin n → (V →L[ℂ] V)) (α : Fin n →₀ ℕ) (c : ℂ) :
    evalCommCLM T (MvPolynomial.monomial α c) = c • monomialEndCLM T α := by
  classical
  unfold evalCommCLM
  by_cases hc : c = 0
  · subst hc; simp
  · simp [MvPolynomial.support_monomial, hc]

private lemma evalCommCLM_C {n : ℕ} (T : Fin n → (V →L[ℂ] V)) (c : ℂ) :
    evalCommCLM T (MvPolynomial.C c) = c • ContinuousLinearMap.id ℂ V := by
  rw [← MvPolynomial.monomial_zero', evalCommCLM_monomial, monomialEndCLM_zero]; rfl

private lemma evalCommCLM_one {n : ℕ} (T : Fin n → (V →L[ℂ] V)) :
    evalCommCLM T 1 = ContinuousLinearMap.id ℂ V := by
  rw [← map_one MvPolynomial.C, evalCommCLM_C, one_smul]

private lemma evalCommCLM_X {n : ℕ} (T : Fin n → (V →L[ℂ] V)) (j : Fin n) :
    evalCommCLM T (MvPolynomial.X j) = T j := by
  rw [MvPolynomial.X, evalCommCLM_monomial, one_smul, monomialEndCLM_single, pow_one]

private lemma evalCommCLM_mul {n : ℕ} {T : Fin n → (V →L[ℂ] V)}
    (hcomm : ∀ i j, Commute (T i) (T j)) (P Q : MvPolynomial (Fin n) ℂ) :
    evalCommCLM T (P * Q) = evalCommCLM T P ∘L evalCommCLM T Q := by
  induction P using MvPolynomial.induction_on' with
  | monomial α a =>
    induction Q using MvPolynomial.induction_on' with
    | monomial β b =>
      rw [MvPolynomial.monomial_mul_monomial, evalCommCLM_monomial, evalCommCLM_monomial,
        evalCommCLM_monomial, monomialEndCLM_add hcomm]
      ext v
      simp only [smul_apply, ContinuousLinearMap.comp_apply]
      rw [map_smul, smul_smul, mul_comm]; rfl
    | add Q₁ Q₂ ih₁ ih₂ =>
      rw [mul_add, evalCommCLM_add, evalCommCLM_add, ContinuousLinearMap.comp_add, ih₁, ih₂]
  | add P₁ P₂ ih₁ ih₂ =>
    rw [add_mul, evalCommCLM_add, evalCommCLM_add, ContinuousLinearMap.add_comp, ih₁, ih₂]

private lemma evalCommCLM_sum {n : ℕ} {ι : Type*} (s : Finset ι) (T : Fin n → (V →L[ℂ] V))
    (f : ι → MvPolynomial (Fin n) ℂ) :
    evalCommCLM T (∑ i ∈ s, f i) = ∑ i ∈ s, evalCommCLM T (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [evalCommCLM_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, evalCommCLM_add, ih]

end CommutingOperators

namespace TemperedDistribution

section ConstCoeffPDO

variable {n : ℕ}

private def coordDerivCLM (j : Fin n) :
    𝓢'(EuclideanSpace ℝ (Fin n), ℂ) →L[ℂ] 𝓢'(EuclideanSpace ℝ (Fin n), ℂ) :=
  (-Complex.I) • LineDeriv.lineDerivOpCLM ℂ 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)
    (EuclideanSpace.single j (1 : ℝ))

private lemma commute_coordDerivCLM (i j : Fin n) :
    Commute (coordDerivCLM i) (coordDerivCLM j) := by
  ext u η
  change ((-Complex.I) • ∂_{EuclideanSpace.single i (1 : ℝ)}
      ((-Complex.I) • ∂_{EuclideanSpace.single j (1 : ℝ)} u)) η =
    ((-Complex.I) • ∂_{EuclideanSpace.single j (1 : ℝ)}
      ((-Complex.I) • ∂_{EuclideanSpace.single i (1 : ℝ)} u)) η
  rw [lineDerivOp_smul, lineDerivOp_smul, smul_smul, smul_smul,
    TemperedDistribution.lineDerivOp_comm u]

/-- The constant-coefficient partial differential operator `P(D)` on `𝓢'(ℝ^n, ℂ)`, where
`D_j = -i ∂_{e_j}`. -/
def constCoeffPDOCLM (P : MvPolynomial (Fin n) ℂ) :
    𝓢'(EuclideanSpace ℝ (Fin n), ℂ) →L[ℂ] 𝓢'(EuclideanSpace ℝ (Fin n), ℂ) :=
  evalCommCLM (coordDerivCLM (n := n)) P

/-- Definitional unfolding of `TemperedDistribution.constCoeffPDOCLM`. -/
theorem constCoeffPDOCLM_def (P : MvPolynomial (Fin n) ℂ) :
    constCoeffPDOCLM P =
      ∑ α ∈ P.support, P.coeff α •
        ((List.finRange n).map fun i ↦
          ((-Complex.I) • LineDeriv.lineDerivOpCLM ℂ 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)
            (EuclideanSpace.single i (1 : ℝ))) ^ α i).prod := by
  rfl

@[simp]
theorem constCoeffPDOCLM_zero : constCoeffPDOCLM (0 : MvPolynomial (Fin n) ℂ) = 0 :=
  evalCommCLM_zero (coordDerivCLM (n := n))

@[simp]
theorem constCoeffPDOCLM_one :
    constCoeffPDOCLM (1 : MvPolynomial (Fin n) ℂ) =
      ContinuousLinearMap.id ℂ 𝓢'(EuclideanSpace ℝ (Fin n), ℂ) :=
  evalCommCLM_one (coordDerivCLM (n := n))

@[simp]
theorem constCoeffPDOCLM_C (c : ℂ) :
    constCoeffPDOCLM (MvPolynomial.C c : MvPolynomial (Fin n) ℂ) =
      c • ContinuousLinearMap.id ℂ 𝓢'(EuclideanSpace ℝ (Fin n), ℂ) :=
  evalCommCLM_C (coordDerivCLM (n := n)) c

@[simp]
theorem constCoeffPDOCLM_X (j : Fin n) (u : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) :
    constCoeffPDOCLM (MvPolynomial.X j) u =
      (-Complex.I) • ∂_{EuclideanSpace.single j (1 : ℝ)} u := by
  rw [constCoeffPDOCLM, evalCommCLM_X]; rfl

theorem constCoeffPDOCLM_add (P Q : MvPolynomial (Fin n) ℂ) :
    constCoeffPDOCLM (P + Q) = constCoeffPDOCLM P + constCoeffPDOCLM Q :=
  evalCommCLM_add (coordDerivCLM (n := n)) P Q

theorem constCoeffPDOCLM_smul (c : ℂ) (P : MvPolynomial (Fin n) ℂ) :
    constCoeffPDOCLM (c • P) = c • constCoeffPDOCLM P :=
  evalCommCLM_smul (coordDerivCLM (n := n)) c P

theorem constCoeffPDOCLM_mul (P Q : MvPolynomial (Fin n) ℂ) :
    constCoeffPDOCLM (P * Q) = constCoeffPDOCLM P ∘L constCoeffPDOCLM Q :=
  evalCommCLM_mul commute_coordDerivCLM P Q

theorem constCoeffPDOCLM_sum {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Fin n) ℂ) :
    constCoeffPDOCLM (∑ i ∈ s, f i) = ∑ i ∈ s, constCoeffPDOCLM (f i) :=
  evalCommCLM_sum s (coordDerivCLM (n := n)) f

/-- The Laplacian symbol `L_n = ∑ X_i^2` acts on `𝓢'(ℝ^n, ℂ)` as `-Δ`. -/
@[simp]
theorem constCoeffPDOCLM_laplacianSymbol (u : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) :
    constCoeffPDOCLM (MvPolynomial.laplacianSymbol n) u = -Δ u := by
  rw [MvPolynomial.laplacianSymbol_def, constCoeffPDOCLM_sum, FunLike.coe_sum, Finset.sum_apply,
    TemperedDistribution.laplacian_eq_sum (EuclideanSpace.basisFun (Fin n) ℝ),
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [sq, constCoeffPDOCLM_mul, ContinuousLinearMap.comp_apply, constCoeffPDOCLM_X,
    constCoeffPDOCLM_X, lineDerivOp_smul, smul_smul, EuclideanSpace.basisFun_apply]
  have hI : (-Complex.I) * (-Complex.I) = (-1 : ℂ) := by rw [neg_mul_neg, Complex.I_mul_I]
  rw [hI, neg_one_smul]

/-- The polynomial Fourier symbol `ξ ↦ P(2π ξ)` has temperate growth. -/
theorem hasTemperateGrowth_aeval_two_pi (P : MvPolynomial (Fin n) ℂ) :
    (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      MvPolynomial.aeval (fun i ↦ ((2 * π * ξ i : ℝ) : ℂ)) P).HasTemperateGrowth := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    have hc : (fun _ : EuclideanSpace ℝ (Fin n) ↦ c).HasTemperateGrowth := by fun_prop
    simpa only [MvPolynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply] using hc
  | add p q hp hq =>
    have hadd : (fun ξ : EuclideanSpace ℝ (Fin n) ↦
        MvPolynomial.aeval (fun i ↦ ((2 * π * ξ i : ℝ) : ℂ)) p +
          MvPolynomial.aeval (fun i ↦ ((2 * π * ξ i : ℝ) : ℂ)) q).HasTemperateGrowth := hp.add hq
    simpa only [map_add] using hadd
  | mul_X p j hp =>
    have hX : (fun ξ : EuclideanSpace ℝ (Fin n) ↦ ((2 * π * ξ j : ℝ) : ℂ)).HasTemperateGrowth :=
      Complex.hasTemperateGrowth_ofReal.comp
        ((Function.HasTemperateGrowth.const (2 * π : ℝ)).mul
          (EuclideanSpace.proj j).hasTemperateGrowth)
    have hmul : (fun ξ : EuclideanSpace ℝ (Fin n) ↦
        MvPolynomial.aeval (fun i ↦ ((2 * π * ξ i : ℝ) : ℂ)) p *
          ((2 * π * ξ j : ℝ) : ℂ)).HasTemperateGrowth := hp.mul hX
    simpa only [map_mul, MvPolynomial.aeval_X] using hmul

/-- **Fourier symbol formula for `P(D)` on `𝓢'(ℝ^n, ℂ)`.** Under Mathlib's
$e^{-2\pi i \langle x, \xi \rangle}$ Fourier convention, $\mathcal{F}(P(D) u)$ equals
multiplication of $\mathcal{F} u$ by $\xi \mapsto P(2\pi \xi)$. -/
theorem fourier_constCoeffPDOCLM (P : MvPolynomial (Fin n) ℂ)
    (u : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) :
    𝓕 (constCoeffPDOCLM P u) =
      smulLeftCLM ℂ (fun ξ : EuclideanSpace ℝ (Fin n) ↦
        MvPolynomial.aeval (fun i ↦ ((2 * π * ξ i : ℝ) : ℂ)) P) (𝓕 u) := by
  induction P using MvPolynomial.induction_on generalizing u with
  | C c =>
    rw [constCoeffPDOCLM_C, smul_apply, ContinuousLinearMap.id_apply, FourierTransform.fourier_smul]
    simp only [MvPolynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply]
    exact (smulLeftCLM_const c (𝓕 u)).symm
  | add p q hp hq =>
    rw [constCoeffPDOCLM_add, add_apply, FourierTransform.fourier_add, hp u, hq u]
    have hfun : (fun ξ : EuclideanSpace ℝ (Fin n) ↦
          MvPolynomial.aeval (fun i ↦ ((2 * π * ξ i : ℝ) : ℂ)) (p + q)) =
        (fun ξ : EuclideanSpace ℝ (Fin n) ↦
          MvPolynomial.aeval (fun i ↦ ((2 * π * ξ i : ℝ) : ℂ)) p) +
        (fun ξ : EuclideanSpace ℝ (Fin n) ↦
          MvPolynomial.aeval (fun i ↦ ((2 * π * ξ i : ℝ) : ℂ)) q) := by ext ξ; simp
    rw [hfun, smulLeftCLM_add (hasTemperateGrowth_aeval_two_pi p)
      (hasTemperateGrowth_aeval_two_pi q), add_apply]
  | mul_X p j hp =>
    rw [constCoeffPDOCLM_mul, ContinuousLinearMap.comp_apply, hp]
    have hXj_tg : (fun ξ : EuclideanSpace ℝ (Fin n) ↦
        ((2 * π * ξ j : ℝ) : ℂ)).HasTemperateGrowth := by
      simpa only [MvPolynomial.aeval_X] using hasTemperateGrowth_aeval_two_pi (MvPolynomial.X j)
    have hX : 𝓕 (constCoeffPDOCLM (MvPolynomial.X j) u) =
        smulLeftCLM ℂ (fun ξ : EuclideanSpace ℝ (Fin n) ↦ ((2 * π * ξ j : ℝ) : ℂ)) (𝓕 u) := by
      rw [constCoeffPDOCLM_X, FourierTransform.fourier_smul,
        TemperedDistribution.fourier_lineDerivOp_eq, smul_smul]
      have hc : (-Complex.I) * (2 * π * Complex.I) = ((2 * π : ℝ) : ℂ) := by
        calc (-Complex.I) * (2 * π * Complex.I)
            = -(2 * π : ℂ) * (Complex.I * Complex.I) := by ring
          _ = -(2 * π : ℂ) * (-1) := by rw [Complex.I_mul_I]
          _ = ((2 * π : ℝ) : ℂ) := by push_cast; ring
      have htgR : (inner ℝ · (EuclideanSpace.single j (1 : ℝ))).HasTemperateGrowth := by fun_prop
      have htgC : (fun ξ : EuclideanSpace ℝ (Fin n) ↦
          ((inner ℝ ξ (EuclideanSpace.single j (1 : ℝ)) : ℝ) : ℂ)).HasTemperateGrowth :=
        Complex.hasTemperateGrowth_ofReal.comp htgR
      rw [hc]
      ext η
      rw [smul_apply, smulLeftCLM_apply_apply, smulLeftCLM_apply_apply, ← map_smul]
      congr 1
      ext ξ
      rw [smul_apply, SchwartzMap.smulLeftCLM_apply_apply htgC,
        SchwartzMap.smulLeftCLM_apply_apply hXj_tg]
      simp only [EuclideanSpace.inner_single_right, smul_eq_mul, Complex.ofReal_mul, one_mul,
        starRingEnd_apply, star_trivial]
      ring
    rw [hX, smulLeftCLM_smulLeftCLM_apply hXj_tg (hasTemperateGrowth_aeval_two_pi p)]
    congr 2; ext ξ; simp [mul_comm]

/-- `constCoeffPDOCLM P` is the Fourier multiplier with symbol `ξ ↦ P(2π ξ)`. -/
theorem constCoeffPDOCLM_eq_fourierMultiplierCLM (P : MvPolynomial (Fin n) ℂ)
    (u : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) :
    constCoeffPDOCLM P u =
      fourierMultiplierCLM ℂ (fun ξ : EuclideanSpace ℝ (Fin n) ↦
        MvPolynomial.aeval (fun i ↦ ((2 * π * ξ i : ℝ) : ℂ)) P) u := by
  rw [fourierMultiplierCLM_apply, ← fourier_constCoeffPDOCLM,
    FourierTransform.fourierInv_fourier_eq]

private lemma eq_zero_of_degree_eq_zero {α : Fin n →₀ ℕ} (hdeg : α.degree = 0) : α = 0 := by
  ext i; by_contra hi
  have hpos : 0 < α.degree := by
    rw [Finsupp.degree_apply]
    exact Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _)
      ⟨i, Finsupp.mem_support_iff.mpr hi, Nat.pos_of_ne_zero hi⟩
  omega

private lemma exists_single_add_of_degree_eq_succ {α : Fin n →₀ ℕ} {d : ℕ}
    (hdeg : α.degree = d + 1) :
    ∃ (j : Fin n) (β : Fin n →₀ ℕ), α = Finsupp.single j 1 + β ∧ β.degree = d := by
  have hne : α ≠ 0 := fun h0 ↦ by simp [h0] at hdeg
  obtain ⟨j, hj⟩ := Finsupp.support_nonempty_iff.mpr hne
  have hjpos : 1 ≤ α j := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hj)
  have heq : α = Finsupp.single j 1 + (α - Finsupp.single j 1) := by
    ext i; simp only [Finsupp.add_apply, Finsupp.tsub_apply]
    by_cases hij : i = j
    · subst hij; simp only [Finsupp.single_eq_same]; omega
    · rw [Finsupp.single_eq_of_ne hij, zero_add, Nat.sub_zero]
  refine ⟨j, α - Finsupp.single j 1, heq, ?_⟩
  have hsum : (Finsupp.single j 1 + (α - Finsupp.single j 1)).degree = α.degree :=
    congrArg Finsupp.degree heq.symm
  rw [map_add, Finsupp.degree_single, hdeg] at hsum; omega

private lemma memSobolev_monomial_constCoeffPDOCLM (α : Fin n →₀ ℕ) {t : ℝ}
    {u : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)} (hu : u.MemSobolev t 2) :
    (constCoeffPDOCLM (MvPolynomial.monomial α 1) u).MemSobolev (t - (α.degree : ℝ)) 2 := by
  suffices ∀ d : ℕ, ∀ α : Fin n →₀ ℕ, α.degree = d →
      (constCoeffPDOCLM (MvPolynomial.monomial α 1) u).MemSobolev (t - (d : ℝ)) 2 from
    this α.degree α rfl
  intro d; induction d with
  | zero =>
    intro α hdeg
    rw [eq_zero_of_degree_eq_zero hdeg, MvPolynomial.monomial_zero', map_one, constCoeffPDOCLM_one,
      ContinuousLinearMap.id_apply]
    simpa using hu
  | succ d ih =>
    intro α hdeg
    obtain ⟨j, β, rfl, hβ⟩ := exists_single_add_of_degree_eq_succ hdeg
    have hmul : MvPolynomial.monomial (Finsupp.single j 1 + β) (1 : ℂ) =
        MvPolynomial.X j * MvPolynomial.monomial β 1 := by
      rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
    rw [hmul, constCoeffPDOCLM_mul, ContinuousLinearMap.comp_apply, constCoeffPDOCLM_X,
      show t - ((d + 1 : ℕ) : ℝ) = (t - (d : ℝ)) - 1 by push_cast; ring]
    exact ((ih β hβ).lineDerivOp (m := EuclideanSpace.single j (1 : ℝ))).smul (-Complex.I)

/-- A constant-coefficient PDO of order at most `N` maps `H^t(ℝ^n, ℂ)` to `H^{t - N}(ℝ^n, ℂ)`. -/
theorem MemSobolev.constCoeffPDOCLM {N : ℕ} {P : MvPolynomial (Fin n) ℂ}
    (hP : P.totalDegree ≤ N) {t : ℝ} {u : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)}
    (hu : u.MemSobolev t 2) :
    (TemperedDistribution.constCoeffPDOCLM P u).MemSobolev (t - (N : ℝ)) 2 := by
  rw [← P.support_sum_monomial_coeff, constCoeffPDOCLM_sum, FunLike.coe_sum, Finset.sum_apply]
  refine MemSobolev.sum fun α hα ↦ ?_
  have hdeg : (α.degree : ℝ) ≤ N := by exact_mod_cast (MvPolynomial.le_totalDegree hα).trans hP
  have hsmul : MvPolynomial.monomial α (P.coeff α) = P.coeff α • MvPolynomial.monomial α 1 := by
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [hsmul, constCoeffPDOCLM_smul, smul_apply]
  exact ((memSobolev_monomial_constCoeffPDOCLM α hu).smul (P.coeff α)).mono (by linarith)

/-- **Leibniz commutator order reduction.** For any polynomial `P` of total degree at most `N`
and any Schwartz multiplier `φ ∈ 𝓢(ℝ^n, ℂ)`, the commutator `[P(D), M_φ]` has order at most
`N - 1` and maps `H^t(ℝ^n, ℂ)` into `H^{t - N + 1}(ℝ^n, ℂ)`. -/
theorem MemSobolev.commutator_constCoeffPDOCLM_smulLeftCLM {N : ℕ}
    {P : MvPolynomial (Fin n) ℂ} (hP : P.totalDegree ≤ N)
    (φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) {t : ℝ} {u : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)}
    (hu : u.MemSobolev t 2) :
    (TemperedDistribution.constCoeffPDOCLM P
        (TemperedDistribution.smulLeftCLM ℂ (φ : _ → ℂ) u) -
      TemperedDistribution.smulLeftCLM ℂ (φ : _ → ℂ)
        (TemperedDistribution.constCoeffPDOCLM P u)).MemSobolev (t - (N : ℝ) + 1) 2 := by
  have hmono : ∀ (d : ℕ) (α : Fin n →₀ ℕ), α.degree = d →
      (TemperedDistribution.constCoeffPDOCLM (MvPolynomial.monomial α 1)
          (TemperedDistribution.smulLeftCLM ℂ (φ : _ → ℂ) u) -
        TemperedDistribution.smulLeftCLM ℂ (φ : _ → ℂ)
          (TemperedDistribution.constCoeffPDOCLM (MvPolynomial.monomial α 1) u)).MemSobolev
          (t - (d : ℝ) + 1) 2 := by
    intro d; induction d with
    | zero =>
      intro α hdeg
      rw [eq_zero_of_degree_eq_zero hdeg, MvPolynomial.monomial_zero', map_one,
        constCoeffPDOCLM_one, ContinuousLinearMap.id_apply, ContinuousLinearMap.id_apply, sub_self]
      exact memSobolev_fun_zero _ _ _ _
    | succ d ih =>
      intro α hdeg
      obtain ⟨j, β, rfl, hβ⟩ := exists_single_add_of_degree_eq_succ hdeg
      let e : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single j (1 : ℝ)
      let Q : MvPolynomial (Fin n) ℂ := MvPolynomial.monomial β 1
      let dφ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) := ∂_{e} φ
      have hQ_deg : Q.totalDegree ≤ d := (MvPolynomial.totalDegree_monomial_le β 1).trans hβ.le
      have hmul :
          MvPolynomial.monomial (Finsupp.single j 1 + β) (1 : ℂ) = MvPolynomial.X j * Q := by
        rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
      rw [hmul, constCoeffPDOCLM_mul, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.comp_apply, constCoeffPDOCLM_X, constCoeffPDOCLM_X]
      let Pq := TemperedDistribution.constCoeffPDOCLM Q
      let Mφ := TemperedDistribution.smulLeftCLM ℂ (φ : EuclideanSpace ℝ (Fin n) → ℂ)
      have hsplit : (-Complex.I) • ∂_{e} (Pq (Mφ u)) - Mφ ((-Complex.I) • ∂_{e} (Pq u)) =
          (-Complex.I) • ∂_{e} (Pq (Mφ u) - Mφ (Pq u)) +
            (-Complex.I) • TemperedDistribution.smulLeftCLM ℂ (dφ : _ → ℂ) (Pq u) := by
        have hsub : ∂_{e} (Pq (Mφ u) - Mφ (Pq u)) = ∂_{e} (Pq (Mφ u)) - ∂_{e} (Mφ (Pq u)) :=
          map_sub (LineDeriv.lineDerivOpCLM ℂ 𝓢'(EuclideanSpace ℝ (Fin n), ℂ) e) _ _
        rw [hsub, TemperedDistribution.lineDerivOp_smulLeftCLM φ.hasTemperateGrowth,
          map_smul, smul_sub, smul_add]
        have hder : (fun x : EuclideanSpace ℝ (Fin n) ↦
            fderiv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℂ) x e) = (dφ : _ → ℂ) := by
          ext x; exact (SchwartzMap.lineDerivOp_apply_eq_fderiv e φ x).symm
        rw [hder]; abel
      change ((-Complex.I) • ∂_{e} (Pq (Mφ u)) - Mφ ((-Complex.I) • ∂_{e} (Pq u))).MemSobolev
        (t - ((d + 1 : ℕ) : ℝ) + 1) 2
      rw [hsplit]
      have h1 : ((-Complex.I) • ∂_{e} (Pq (Mφ u) - Mφ (Pq u))).MemSobolev
          (t - ((d + 1 : ℕ) : ℝ) + 1) 2 := by
        rw [show t - ((d + 1 : ℕ) : ℝ) + 1 = (t - (d : ℝ) + 1) - 1 by push_cast; ring]
        exact ((ih β hβ).lineDerivOp (m := e)).smul (-Complex.I)
      have h2 : ((-Complex.I) • TemperedDistribution.smulLeftCLM ℂ (dφ : _ → ℂ) (Pq u)).MemSobolev
          (t - ((d + 1 : ℕ) : ℝ) + 1) 2 := by
        rw [show t - ((d + 1 : ℕ) : ℝ) + 1 = t - (d : ℝ) by push_cast; ring]
        exact ((hu.constCoeffPDOCLM hQ_deg).smulLeftCLM dφ).smul (-Complex.I)
      exact h1.add h2
  rw [← P.support_sum_monomial_coeff, constCoeffPDOCLM_sum, FunLike.coe_sum, Finset.sum_apply,
    Finset.sum_apply, map_sum, ← Finset.sum_sub_distrib]
  refine MemSobolev.sum fun α hα ↦ ?_
  have hdeg : (α.degree : ℝ) ≤ N := by exact_mod_cast (MvPolynomial.le_totalDegree hα).trans hP
  have hsmul : MvPolynomial.monomial α (P.coeff α) = P.coeff α • MvPolynomial.monomial α 1 := by
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [hsmul, constCoeffPDOCLM_smul, smul_apply, smul_apply, map_smul, ← smul_sub]
  exact ((hmono α.degree α rfl).smul (P.coeff α)).mono (by linarith)

end ConstCoeffPDO

end TemperedDistribution

namespace Distribution

section ConstCoeffPDO

variable {n : ℕ}

private def lineDerivComplexCLM {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Ω : Opens E) (v : E) : 𝓓'(Ω, ℂ) →L[ℂ] 𝓓'(Ω, ℂ) where
  toFun u := ∂_{v} u
  map_add' u₁ u₂ := lineDerivOp_add v u₁ u₂
  map_smul' c u := by ext φ; simp [Distribution.lineDerivOp_apply_apply]
  cont := (Distribution.lineDerivCLM (Ω := Ω) (F := ℂ) (k := ⊤) (n := ⊤) v).continuous

private def coordDerivCLM (Ω : Opens (EuclideanSpace ℝ (Fin n))) (j : Fin n) :
    𝓓'(Ω, ℂ) →L[ℂ] 𝓓'(Ω, ℂ) :=
  (-Complex.I) • lineDerivComplexCLM Ω (EuclideanSpace.single j (1 : ℝ))

private lemma commute_coordDerivCLM (Ω : Opens (EuclideanSpace ℝ (Fin n))) (i j : Fin n) :
    Commute (coordDerivCLM Ω i) (coordDerivCLM Ω j) := by
  ext u φ
  change ((-Complex.I) • ∂_{EuclideanSpace.single i (1 : ℝ)}
      ((-Complex.I) • ∂_{EuclideanSpace.single j (1 : ℝ)} u)) φ =
    ((-Complex.I) • ∂_{EuclideanSpace.single j (1 : ℝ)}
      ((-Complex.I) • ∂_{EuclideanSpace.single i (1 : ℝ)} u)) φ
  simp only [smul_apply, smul_eq_mul, Distribution.lineDerivOp_apply_apply,
    lineDerivOp_neg, neg_neg]
  rw [TestFunction.lineDerivOp_comm φ]

/-- The constant-coefficient partial differential operator `P(D)` on `𝓓'(Ω, ℂ)`, where
`D_j = -i ∂_{e_j}`. -/
def constCoeffPDOCLM (Ω : Opens (EuclideanSpace ℝ (Fin n))) (P : MvPolynomial (Fin n) ℂ) :
    𝓓'(Ω, ℂ) →L[ℂ] 𝓓'(Ω, ℂ) :=
  evalCommCLM (coordDerivCLM Ω) P

@[simp]
theorem constCoeffPDOCLM_zero (Ω : Opens (EuclideanSpace ℝ (Fin n))) :
    constCoeffPDOCLM Ω (0 : MvPolynomial (Fin n) ℂ) = 0 :=
  evalCommCLM_zero (coordDerivCLM Ω)

@[simp]
theorem constCoeffPDOCLM_one (Ω : Opens (EuclideanSpace ℝ (Fin n))) :
    constCoeffPDOCLM Ω (1 : MvPolynomial (Fin n) ℂ) = ContinuousLinearMap.id ℂ 𝓓'(Ω, ℂ) :=
  evalCommCLM_one (coordDerivCLM Ω)

@[simp]
theorem constCoeffPDOCLM_C (Ω : Opens (EuclideanSpace ℝ (Fin n))) (c : ℂ) :
    constCoeffPDOCLM Ω (MvPolynomial.C c : MvPolynomial (Fin n) ℂ) =
      c • ContinuousLinearMap.id ℂ 𝓓'(Ω, ℂ) :=
  evalCommCLM_C (coordDerivCLM Ω) c

@[simp]
theorem constCoeffPDOCLM_X (Ω : Opens (EuclideanSpace ℝ (Fin n))) (j : Fin n) (u : 𝓓'(Ω, ℂ)) :
    constCoeffPDOCLM Ω (MvPolynomial.X j) u =
      (-Complex.I) • ∂_{EuclideanSpace.single j (1 : ℝ)} u := by
  rw [constCoeffPDOCLM, evalCommCLM_X]; rfl

theorem constCoeffPDOCLM_add (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (P Q : MvPolynomial (Fin n) ℂ) :
    constCoeffPDOCLM Ω (P + Q) = constCoeffPDOCLM Ω P + constCoeffPDOCLM Ω Q :=
  evalCommCLM_add (coordDerivCLM Ω) P Q

theorem constCoeffPDOCLM_smul (Ω : Opens (EuclideanSpace ℝ (Fin n))) (c : ℂ)
    (P : MvPolynomial (Fin n) ℂ) :
    constCoeffPDOCLM Ω (c • P) = c • constCoeffPDOCLM Ω P :=
  evalCommCLM_smul (coordDerivCLM Ω) c P

theorem constCoeffPDOCLM_mul (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (P Q : MvPolynomial (Fin n) ℂ) :
    constCoeffPDOCLM Ω (P * Q) = constCoeffPDOCLM Ω P ∘L constCoeffPDOCLM Ω Q :=
  evalCommCLM_mul (commute_coordDerivCLM Ω) P Q

theorem constCoeffPDOCLM_sum {ι : Type*} (Ω : Opens (EuclideanSpace ℝ (Fin n))) (s : Finset ι)
    (f : ι → MvPolynomial (Fin n) ℂ) :
    constCoeffPDOCLM Ω (∑ i ∈ s, f i) = ∑ i ∈ s, constCoeffPDOCLM Ω (f i) :=
  evalCommCLM_sum s (coordDerivCLM Ω) f

/-- The Laplacian symbol `L_n = ∑ X_i^2` acts on `𝓓'(Ω, ℂ)` as `-LineDeriv.laplacianCLM`. -/
@[simp]
theorem constCoeffPDOCLM_laplacianSymbol (Ω : Opens (EuclideanSpace ℝ (Fin n))) (u : 𝓓'(Ω, ℂ)) :
    constCoeffPDOCLM Ω (MvPolynomial.laplacianSymbol n) u =
      -LineDeriv.laplacianCLM ℝ (EuclideanSpace ℝ (Fin n)) 𝓓'(Ω, ℂ) u := by
  rw [MvPolynomial.laplacianSymbol_def, constCoeffPDOCLM_sum, FunLike.coe_sum, Finset.sum_apply,
    LineDeriv.laplacianCLM_eq_sum (EuclideanSpace.basisFun (Fin n) ℝ),
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [sq, constCoeffPDOCLM_mul, ContinuousLinearMap.comp_apply, constCoeffPDOCLM_X,
    constCoeffPDOCLM_X, EuclideanSpace.basisFun_apply]
  ext φ
  simp only [smul_apply, neg_apply, smul_eq_mul, Distribution.lineDerivOp_apply_apply]
  have hI : (-Complex.I) * (-Complex.I) = (-1 : ℂ) := by rw [neg_mul_neg, Complex.I_mul_I]
  calc (-Complex.I) * ((-Complex.I) * u (-∂_{EuclideanSpace.single i (1 : ℝ)}
        (-∂_{EuclideanSpace.single i (1 : ℝ)} φ)))
      = ((-Complex.I) * (-Complex.I)) * u (-∂_{EuclideanSpace.single i (1 : ℝ)}
        (-∂_{EuclideanSpace.single i (1 : ℝ)} φ)) := by ring
    _ = -u (-∂_{EuclideanSpace.single i (1 : ℝ)}
        (-∂_{EuclideanSpace.single i (1 : ℝ)} φ)) := by rw [hI]; ring

/-- Compatibility of `constCoeffPDOCLM` with restriction
`TemperedDistribution.toDistributionOnLM`. -/
theorem _root_.TemperedDistribution.constCoeffPDOCLM_toDistributionOnLM
    (Ω : Opens (EuclideanSpace ℝ (Fin n))) (P : MvPolynomial (Fin n) ℂ)
    (u : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) :
    constCoeffPDOCLM Ω P (TemperedDistribution.toDistributionOnLM Ω u) =
      TemperedDistribution.toDistributionOnLM Ω (TemperedDistribution.constCoeffPDOCLM P u) := by
  induction P using MvPolynomial.induction_on generalizing u with
  | C c =>
    rw [constCoeffPDOCLM_C, TemperedDistribution.constCoeffPDOCLM_C, smul_apply,
      ContinuousLinearMap.id_apply, smul_apply, ContinuousLinearMap.id_apply, map_smul]
  | add p q hp hq =>
    rw [constCoeffPDOCLM_add, TemperedDistribution.constCoeffPDOCLM_add, add_apply, add_apply,
      map_add, hp u, hq u]
  | mul_X p j hp =>
    rw [constCoeffPDOCLM_mul, TemperedDistribution.constCoeffPDOCLM_mul,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      constCoeffPDOCLM_X, TemperedDistribution.constCoeffPDOCLM_X,
      ← TemperedDistribution.toDistributionOnLM_lineDerivOp, ← map_smul, hp]

private lemma tsupport_lineDerivOp_testFunction_subset {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {Ω : Opens E} (v : E) (φ : 𝓓(Ω, ℝ)) :
    tsupport ((∂_{v} φ : 𝓓(Ω, ℝ)) : E → ℝ) ⊆ tsupport (φ : E → ℝ) := by
  refine closure_minimal ?_ (isClosed_tsupport (φ : E → ℝ))
  intro x hx
  by_contra hnot
  have hzero : (∂_{v} φ : 𝓓(Ω, ℝ)) x = 0 := by
    rw [TestFunction.lineDerivOp_apply_eq_fderiv]
    have hev : (φ : E → ℝ) =ᶠ[𝓝 x] 0 := by
      filter_upwards [(isClosed_tsupport (φ : E → ℝ)).isOpen_compl.mem_nhds hnot] with y hy
      exact image_eq_zero_of_notMem_tsupport hy
    rw [hev.fderiv_eq]; simp
  exact hx hzero

/-- **Localizing `P(D) u` against a larger cutoff `ψ`.** If `ψ ∈ 𝓓(Ω, ℝ)` equals `1` on a set `U`
containing `tsupport φ`, then cutting off `P(D) u` by `φ` agrees with multiplying
`P(D) (ψ • u)` by `φ` in `𝓢'(ℝ^n, ℂ)`. -/
private lemma cutoffToTemperedCLM_constCoeffPDOCLM_eq_smulLeftCLM
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (P : MvPolynomial (Fin n) ℂ)
    {U : Set (EuclideanSpace ℝ (Fin n))} {ψ : 𝓓(Ω, ℝ)} (hψU : ∀ x ∈ U, ψ x = 1)
    {φ : 𝓓(Ω, ℝ)} (hφU : tsupport (φ : EuclideanSpace ℝ (Fin n) → ℝ) ⊆ U) (u : 𝓓'(Ω, ℂ)) :
    cutoffToTemperedCLM φ (constCoeffPDOCLM Ω P u) =
      TemperedDistribution.smulLeftCLM ℂ (fun x ↦ (φ x : ℂ))
        (TemperedDistribution.constCoeffPDOCLM P (cutoffToTemperedCLM ψ u)) := by
  induction P using MvPolynomial.induction_on generalizing φ with
  | C c =>
    rw [constCoeffPDOCLM_C, TemperedDistribution.constCoeffPDOCLM_C, smul_apply,
      ContinuousLinearMap.id_apply, smul_apply, ContinuousLinearMap.id_apply, map_smul, map_smul]
    congr 1
    have hmul : TestFunction.smulLeftCLM φ.contDiff ψ = φ := by
      ext x
      simp only [TestFunction.smulLeftCLM_apply, smul_eq_mul]
      by_cases hx : x ∈ tsupport (φ : EuclideanSpace ℝ (Fin n) → ℝ)
      · rw [hψU x (hφU hx), mul_one]
      · rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]
    conv_lhs => rw [← hmul, cutoffToTemperedCLM_mul]
  | add p q hp hq =>
    rw [constCoeffPDOCLM_add, TemperedDistribution.constCoeffPDOCLM_add, add_apply, add_apply,
      map_add, map_add, hp hφU, hq hφU]
  | mul_X p j hp =>
    rw [mul_comm, constCoeffPDOCLM_mul, TemperedDistribution.constCoeffPDOCLM_mul,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      constCoeffPDOCLM_X, TemperedDistribution.constCoeffPDOCLM_X, map_smul, map_smul,
      cutoffToTemperedCLM_lineDerivOp, hp hφU,
      hp ((tsupport_lineDerivOp_testFunction_subset _ φ).trans hφU)]
    have hφtg : (fun x : EuclideanSpace ℝ (Fin n) ↦ (φ x : ℂ)).HasTemperateGrowth :=
      Complex.hasTemperateGrowth_ofReal.comp (φ.hasCompactSupport.hasTemperateGrowth φ.contDiff)
    rw [TemperedDistribution.lineDerivOp_smulLeftCLM hφtg]
    have hfderiv : (fun x : EuclideanSpace ℝ (Fin n) ↦
        fderiv ℝ (fun y ↦ (φ y : ℂ)) x (EuclideanSpace.single j (1 : ℝ))) =
        fun x ↦ (((∂_{EuclideanSpace.single j (1 : ℝ)} φ : 𝓓(Ω, ℝ)) x : ℝ) : ℂ) := by
      ext x
      rw [TestFunction.lineDerivOp_apply_eq_fderiv]
      have hcoe : (fun y : EuclideanSpace ℝ (Fin n) ↦ (φ y : ℂ)) =
          Complex.ofRealCLM ∘ (φ : EuclideanSpace ℝ (Fin n) → ℝ) := rfl
      rw [hcoe, (Complex.ofRealCLM.hasFDerivAt.comp x
        (φ.contDiff.differentiable (by simp) x).hasFDerivAt).fderiv]
      rfl
    rw [hfderiv, add_sub_cancel_left]

/-- A constant-coefficient PDO of order at most `N` maps `H^s_{\mathrm{loc}}(Ω)` into
`H^{s - N}_{\mathrm{loc}}(Ω)`. -/
theorem memLocalSobolev_constCoeffPDOCLM {N : ℕ} {P : MvPolynomial (Fin n) ℂ}
    (hP : P.totalDegree ≤ N) {Ω : Opens (EuclideanSpace ℝ (Fin n))} {s : ℝ} {u : 𝓓'(Ω, ℂ)}
    (hu : MemLocalSobolev Ω s u) :
    MemLocalSobolev Ω (s - (N : ℝ)) (constCoeffPDOCLM Ω P u) := by
  intro φ
  obtain ⟨ψ, hψ1, -⟩ :=
    TestFunction.exists_eventually_eq_one (n := ⊤) φ.hasCompactSupport φ.tsupport_subset
  obtain ⟨U, -, hφU, hψU⟩ := mem_nhdsSet_iff_exists.mp hψ1
  rw [cutoffToTemperedCLM_constCoeffPDOCLM_eq_smulLeftCLM P (fun x hx ↦ hψU hx) hφU u]
  let φS : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
    (TestFunction.toSchwartzOnCLM Ω φ).postcompCLM Complex.ofRealCLM
  have hφS : (φS : EuclideanSpace ℝ (Fin n) → ℂ) = fun x ↦ (φ x : ℂ) := funext fun _ ↦ by simp [φS]
  simpa only [hφS] using ((hu ψ).constCoeffPDOCLM hP).smulLeftCLM φS

end ConstCoeffPDO

end Distribution

/-! ### Section 3: Global and interior constant-coefficient elliptic regularity -/

namespace MvPolynomial

section EllipticRegularity

variable {n N : ℕ}

/-- **Global a priori Sobolev lifting for elliptic constant-coefficient operators.**
If `P` is elliptic of order `N`, `u ∈ H^{s₀}(ℝ^n, ℂ)` for some `s₀ : ℝ`, and
`P(D) u ∈ H^s(ℝ^n, ℂ)`, then `u ∈ H^{s + N}(ℝ^n, ℂ)`. -/
theorem IsEllipticOfOrder.memSobolev_add_of_memSobolev {P : MvPolynomial (Fin n) ℂ}
    (hP : P.IsEllipticOfOrder N) {s₀ s : ℝ} {u : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)}
    (hu₀ : u.MemSobolev s₀ 2)
    (hPu : (TemperedDistribution.constCoeffPDOCLM P u).MemSobolev s 2) :
    u.MemSobolev (s + (N : ℝ)) 2 := by
  obtain ⟨g, hg_loc2, hg_rep, hg_s0⟩ :=
    TemperedDistribution.hasFourierSobolevRep_iff_exists_fun.mp
      (TemperedDistribution.memSobolev_iff_hasFourierSobolevRep.mp hu₀)
  obtain ⟨G, hG⟩ := TemperedDistribution.memSobolev_iff_hasFourierSobolevRep.mp hPu
  let sym : EuclideanSpace ℝ (Fin n) → ℂ :=
    fun ξ ↦ aeval (fun i ↦ ((2 * π * ξ i : ℝ) : ℂ)) P
  have hsym_tg : sym.HasTemperateGrowth := TemperedDistribution.hasTemperateGrowth_aeval_two_pi P
  have hws_tg : (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)).HasTemperateGrowth := by fun_prop
  have hprod_loc : LocallyIntegrable
      (fun ξ : EuclideanSpace ℝ (Fin n) ↦
        (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) * (sym ξ * g ξ)) volume := by
    rw [locallyIntegrable_iff]
    intro K hK
    have : IsFiniteMeasure (volume.restrict K) := ⟨by simp [hK.measure_lt_top]⟩
    have hg_L1 : IntegrableOn g K volume :=
      memLp_one_iff_integrable.mp ((hg_loc2 K hK).mono_exponent (by norm_num))
    have hcont : Continuous fun ξ : EuclideanSpace ℝ (Fin n) ↦
        (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) * sym ξ :=
      hws_tg.1.continuous.mul hsym_tg.1.continuous
    obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hcont.continuousOn
    refine (hg_L1.norm.const_mul (max 0 B)).mono'
      ((hcont.aestronglyMeasurable.mul hg_L1.aestronglyMeasurable).congr
        (.of_forall fun _ ↦ by simp [mul_assoc]))
      ((ae_restrict_iff' hK.measurableSet).2 (.of_forall fun ξ hξ ↦ ?_))
    rw [← mul_assoc, norm_mul]
    exact mul_le_mul_of_nonneg_right ((hB ξ hξ).trans (le_max_right _ _)) (norm_nonneg _)
  have hG_ae : (G : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume]
      fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) * (sym ξ * g ξ) := by
    refine Lp.ae_eq_of_toTemperedDistribution_apply_eq G hprod_loc fun η ↦ ?_
    rw [← hG, TemperedDistribution.smulLeftCLM_apply_apply,
      TemperedDistribution.fourier_constCoeffPDOCLM,
      TemperedDistribution.smulLeftCLM_apply_apply, hg_rep]
    refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
    dsimp only
    rw [SchwartzMap.smulLeftCLM_apply_apply hsym_tg, SchwartzMap.smulLeftCLM_apply_apply hws_tg,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]; ring
  obtain ⟨C, hC_pos, R, hR_pos, hcoerc⟩ := hP.exists_norm_aeval_two_pi_ge
  let K : ℝ := (1 + R ^ 2) ^ (max ((s + (N : ℝ) - s₀) / 2) 0)
  have hbound_mem : MemLp
      (fun ξ : EuclideanSpace ℝ (Fin n) ↦ C⁻¹ * ‖G ξ‖ + K * ‖(1 + ‖ξ‖ ^ 2) ^ (s₀ / 2) • g ξ‖)
      2 volume :=
    ((Lp.memLp G).norm.const_mul C⁻¹).add (hg_s0.norm.const_mul K)
  have htarget_meas : AEStronglyMeasurable
      (fun ξ : EuclideanSpace ℝ (Fin n) ↦ (1 + ‖ξ‖ ^ 2) ^ ((s + (N : ℝ)) / 2) • g ξ) volume := by
    have hcont : Continuous fun ξ : EuclideanSpace ℝ (Fin n) ↦
        (1 + ‖ξ‖ ^ 2) ^ ((s + (N : ℝ) - s₀) / 2) :=
      (continuous_const.add (continuous_norm.pow 2)).rpow_const fun ξ ↦
        Or.inl (add_pos_of_pos_of_nonneg one_pos (sq_nonneg ‖ξ‖)).ne'
    refine (hcont.aestronglyMeasurable.smul hg_s0.aestronglyMeasurable).congr
      (.of_forall fun ξ ↦ ?_)
    change (1 + ‖ξ‖ ^ 2) ^ ((s + (N : ℝ) - s₀) / 2) • ((1 + ‖ξ‖ ^ 2) ^ (s₀ / 2) • g ξ) = _
    rw [smul_smul, ← Real.rpow_add (by positivity)]
    congr 2; ring
  have htarget_mem : MemLp
      (fun ξ : EuclideanSpace ℝ (Fin n) ↦ (1 + ‖ξ‖ ^ 2) ^ ((s + (N : ℝ)) / 2) • g ξ) 2 volume := by
    refine hbound_mem.mono' htarget_meas (hG_ae.mono fun ξ hGξ ↦ ?_)
    have h1_pos : (0 : ℝ) < 1 + ‖ξ‖ ^ 2 := by positivity
    rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg h1_pos.le _)]
    by_cases hξ : R < ‖ξ‖
    · have hnormG : ‖G ξ‖ = (1 + ‖ξ‖ ^ 2) ^ (s / 2) * (‖sym ξ‖ * ‖g ξ‖) := by
        rw [hGξ, norm_mul, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (Real.rpow_nonneg h1_pos.le _)]
      have hhi : (1 + ‖ξ‖ ^ 2) ^ ((s + (N : ℝ)) / 2) * ‖g ξ‖ ≤ C⁻¹ * ‖G ξ‖ := by
        rw [hnormG, show (s + (N : ℝ)) / 2 = s / 2 + (N : ℝ) / 2 by ring, Real.rpow_add h1_pos]
        refine (le_inv_mul_iff₀ hC_pos).mpr ?_
        have hco := hcoerc ξ hξ
        calc C * ((1 + ‖ξ‖ ^ 2) ^ (s / 2) * (1 + ‖ξ‖ ^ 2) ^ ((N : ℝ) / 2) * ‖g ξ‖)
            = (1 + ‖ξ‖ ^ 2) ^ (s / 2) * (C * (1 + ‖ξ‖ ^ 2) ^ ((N : ℝ) / 2) * ‖g ξ‖) := by ring
          _ ≤ (1 + ‖ξ‖ ^ 2) ^ (s / 2) * (‖sym ξ‖ * ‖g ξ‖) := by gcongr
      exact hhi.trans (le_add_of_nonneg_right (by positivity))
    · have hξle : ‖ξ‖ ≤ R := not_lt.mp hξ
      have hexp : (1 + ‖ξ‖ ^ 2) ^ ((s + (N : ℝ) - s₀) / 2) ≤ K :=
        (Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (sq_nonneg _))
          (le_max_left _ _)).trans
          (Real.rpow_le_rpow h1_pos.le (by gcongr) (le_max_right _ _))
      have hlo : (1 + ‖ξ‖ ^ 2) ^ ((s + (N : ℝ)) / 2) * ‖g ξ‖ ≤
          K * ‖(1 + ‖ξ‖ ^ 2) ^ (s₀ / 2) • g ξ‖ := by
        rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg h1_pos.le _),
          show (s + (N : ℝ)) / 2 = (s + (N : ℝ) - s₀) / 2 + s₀ / 2 by ring,
          Real.rpow_add h1_pos, mul_assoc]
        gcongr
      exact hlo.trans (le_add_of_nonneg_left (by positivity))
  rw [TemperedDistribution.memSobolev_iff_hasFourierSobolevRep,
    TemperedDistribution.hasFourierSobolevRep_iff_exists_fun]
  exact ⟨g, hg_loc2, hg_rep, htarget_mem⟩

/-- **Global compactly supported elliptic regularity.** If `P` is elliptic of order `N`,
`u ∈ 𝓢'(ℝ^n, ℂ)` has compact distributional support, and `P(D) u ∈ H^s(ℝ^n, ℂ)`, then
`u ∈ H^{s + N}(ℝ^n, ℂ)`. -/
theorem IsEllipticOfOrder.memSobolev_add_of_compact_dsupport {P : MvPolynomial (Fin n) ℂ}
    (hP : P.IsEllipticOfOrder N) {u : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)}
    (hu_cpt : IsCompact (Distribution.dsupport u)) {s : ℝ}
    (hPu : (TemperedDistribution.constCoeffPDOCLM P u).MemSobolev s 2) :
    u.MemSobolev (s + (N : ℝ)) 2 := by
  obtain ⟨s₀, hs₀⟩ := TemperedDistribution.exists_memSobolev_of_isCompact_dsupport hu_cpt
  exact hP.memSobolev_add_of_memSobolev hs₀ hPu

/-- Single `+1` step in Folland's nested-cutoff elliptic bootstrap. -/
private lemma IsEllipticOfOrder.memSobolev_cutoff_min_add_one {P : MvPolynomial (Fin n) ℂ}
    (hP : P.IsEllipticOfOrder N) {Ω : Opens (EuclideanSpace ℝ (Fin n))} {u : 𝓓'(Ω, ℂ)}
    {φ ψ : 𝓓(Ω, ℝ)} (hψ : ∀ᶠ x in 𝓝ˢ (tsupport (φ : EuclideanSpace ℝ (Fin n) → ℝ)), ψ x = 1)
    {s t : ℝ} (hψu : (Distribution.cutoffToTemperedCLM ψ u).MemSobolev t 2)
    (hφPu : (Distribution.cutoffToTemperedCLM φ
      (Distribution.constCoeffPDOCLM Ω P u)).MemSobolev s 2) :
    (Distribution.cutoffToTemperedCLM φ u).MemSobolev (min (s + (N : ℝ)) (t + 1)) 2 := by
  obtain ⟨U, -, hφU, hψU⟩ := mem_nhdsSet_iff_exists.mp hψ
  let φS : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
    (TestFunction.toSchwartzOnCLM Ω φ).postcompCLM Complex.ofRealCLM
  have hφS_coe : (φS : EuclideanSpace ℝ (Fin n) → ℂ) = fun x ↦ (φ x : ℂ) := funext fun _ ↦ by
    simp [φS]
  have hφu_eq : Distribution.cutoffToTemperedCLM φ u =
      TemperedDistribution.smulLeftCLM ℂ (φS : _ → ℂ) (Distribution.cutoffToTemperedCLM ψ u) := by
    have hmul : TestFunction.smulLeftCLM φ.contDiff ψ = φ := by
      ext x; simp only [TestFunction.smulLeftCLM_apply, smul_eq_mul]
      by_cases hx : x ∈ tsupport (φ : EuclideanSpace ℝ (Fin n) → ℝ)
      · rw [hψU (hφU hx), mul_one]
      · rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]
    rw [hφS_coe]; conv_lhs => rw [← hmul, Distribution.cutoffToTemperedCLM_mul]
  have hφu_t : (Distribution.cutoffToTemperedCLM φ u).MemSobolev t 2 :=
    hφu_eq ▸ hψu.smulLeftCLM φS
  have hPφu : TemperedDistribution.constCoeffPDOCLM P (Distribution.cutoffToTemperedCLM φ u) =
      Distribution.cutoffToTemperedCLM φ (Distribution.constCoeffPDOCLM Ω P u) +
        (TemperedDistribution.constCoeffPDOCLM P
            (TemperedDistribution.smulLeftCLM ℂ (φS : _ → ℂ)
              (Distribution.cutoffToTemperedCLM ψ u)) -
          TemperedDistribution.smulLeftCLM ℂ (φS : _ → ℂ)
            (TemperedDistribution.constCoeffPDOCLM P (Distribution.cutoffToTemperedCLM ψ u))) := by
    rw [hφu_eq, Distribution.cutoffToTemperedCLM_constCoeffPDOCLM_eq_smulLeftCLM P
      (fun x hx ↦ hψU hx) hφU u, hφS_coe]; abel
  have hPφu_mem : (TemperedDistribution.constCoeffPDOCLM P
      (Distribution.cutoffToTemperedCLM φ u)).MemSobolev (min s (t - (N : ℝ) + 1)) 2 := by
    rw [hPφu]
    exact (hφPu.mono (min_le_left _ _)).add
      ((hψu.commutator_constCoeffPDOCLM_smulLeftCLM hP.totalDegree_le φS).mono (min_le_right _ _))
  have hgain := hP.memSobolev_add_of_memSobolev hφu_t hPφu_mem
  rwa [min_add, show t - (N : ℝ) + 1 + (N : ℝ) = t + 1 by ring] at hgain

/-- **Interior constant-coefficient elliptic regularity.** If `P` is elliptic of order `N`,
`Ω ⊆ ℝ^n` is open, `u ∈ 𝓓'(Ω, ℂ)`, and `P(D) u ∈ H^s_{\mathrm{loc}}(Ω, ℂ)`, then
`u ∈ H^{s + N}_{\mathrm{loc}}(Ω, ℂ)`. -/
theorem IsEllipticOfOrder.memLocalSobolev_add_of_constCoeffPDOCLM {P : MvPolynomial (Fin n) ℂ}
    (hP : P.IsEllipticOfOrder N) {Ω : Opens (EuclideanSpace ℝ (Fin n))} {s : ℝ} {u : 𝓓'(Ω, ℂ)}
    (hPu : Distribution.MemLocalSobolev Ω s (Distribution.constCoeffPDOCLM Ω P u)) :
    Distribution.MemLocalSobolev Ω (s + (N : ℝ)) u := by
  intro φ
  obtain ⟨χ_out, hχ_out_1, -⟩ :=
    TestFunction.exists_eventually_eq_one (n := ⊤) φ.hasCompactSupport φ.tsupport_subset
  obtain ⟨U, hU_open, hφU, hχU⟩ := mem_nhdsSet_iff_exists.mp hχ_out_1
  let W : Opens (EuclideanSpace ℝ (Fin n)) := ⟨U ∩ Ω, hU_open.inter Ω.isOpen⟩
  have hW_le : W ≤ Ω := inter_subset_right
  obtain ⟨s₀, hs₀⟩ := Distribution.exists_memSobolev_cutoffToTemperedCLM χ_out u
  let m : ℕ := ⌈s + (N : ℝ) - s₀⌉₊
  obtain ⟨χ, -, hχ0, hχ_step⟩ := TestFunction.exists_cutoff_chain (Ω := W)
    φ.hasCompactSupport (subset_inter hφU φ.tsupport_subset) m
  let η : Fin (m + 1) → 𝓓(Ω, ℝ) := fun i ↦ TestFunction.monoCLM ℝ (χ i)
  have hη_coe (i : Fin (m + 1)) :
      (η i : EuclideanSpace ℝ (Fin n) → ℝ) = (χ i : EuclideanSpace ℝ (Fin n) → ℝ) := by
    simp [η, TestFunction.monoCLM_apply, hW_le]
  have hη_last : (Distribution.cutoffToTemperedCLM (η (Fin.last m)) u).MemSobolev s₀ 2 := by
    have hmul : TestFunction.smulLeftCLM (η (Fin.last m)).contDiff χ_out = η (Fin.last m) := by
      ext x; simp only [TestFunction.smulLeftCLM_apply, smul_eq_mul]
      by_cases hx : x ∈ tsupport (η (Fin.last m) : EuclideanSpace ℝ (Fin n) → ℝ)
      · rw [hη_coe] at hx
        rw [hχU ((χ (Fin.last m)).tsupport_subset hx).1, mul_one]
      · rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]
    rw [← hmul, Distribution.cutoffToTemperedCLM_mul]
    let ψS : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
      (TestFunction.toSchwartzOnCLM Ω (η (Fin.last m))).postcompCLM Complex.ofRealCLM
    have hψS : (ψS : EuclideanSpace ℝ (Fin n) → ℂ) = fun x ↦ (η (Fin.last m) x : ℂ) :=
      funext fun _ ↦ by simp [ψS]
    simpa only [hψS] using hs₀.smulLeftCLM ψS
  have hboot : ∀ k : ℕ, (hk : k ≤ m) →
      (Distribution.cutoffToTemperedCLM (η ⟨m - k, by omega⟩) u).MemSobolev
        (min (s + (N : ℝ)) (s₀ + (k : ℝ))) 2 := by
    intro k
    induction k with
    | zero =>
      intro _
      have hidx : (⟨m - 0, by omega⟩ : Fin (m + 1)) = Fin.last m := by ext; simp
      rw [hidx]
      exact hη_last.mono (by simp)
    | succ k ih =>
      intro hk
      let j : Fin m := ⟨m - (k + 1), by omega⟩
      have hj_cast : j.castSucc = ⟨m - (k + 1), by omega⟩ := by ext; rfl
      have hj_succ : j.succ = ⟨m - k, by omega⟩ := by ext; dsimp [j]; omega
      have hstep_ev : ∀ᶠ x in 𝓝ˢ (tsupport (η j.castSucc : EuclideanSpace ℝ (Fin n) → ℝ)),
          η j.succ x = 1 := by
        rw [hη_coe j.castSucc]
        filter_upwards [hχ_step j] with x hx
        rw [show η j.succ x = χ j.succ x from congrFun (hη_coe j.succ) x]
        exact hx
      have hprev := ih (by omega)
      rw [← hj_succ] at hprev
      have hgain := hP.memSobolev_cutoff_min_add_one hstep_ev hprev (hPu (η j.castSucc))
      rw [hj_cast] at hgain
      refine hgain.mono ?_
      rw [Nat.cast_succ]
      rcases le_total (s + (N : ℝ)) (s₀ + (k : ℝ)) with hle | hle
      · rw [min_eq_left hle, min_eq_left (by linarith), min_eq_left (by linarith)]
      · rw [min_eq_right hle, add_assoc]
  have hη0 : (Distribution.cutoffToTemperedCLM (η 0) u).MemSobolev (s + (N : ℝ)) 2 := by
    have hfin := hboot m le_rfl
    have hidx : (⟨m - m, by omega⟩ : Fin (m + 1)) = 0 := by ext; simp
    rw [hidx] at hfin
    have hm_ge : s + (N : ℝ) ≤ s₀ + (m : ℝ) := by have := Nat.le_ceil (s + (N : ℝ) - s₀); linarith
    rwa [min_eq_left hm_ge] at hfin
  have hφ_mul : TestFunction.smulLeftCLM φ.contDiff (η 0) = φ := by
    obtain ⟨V, -, hφV, hχ0V⟩ := mem_nhdsSet_iff_exists.mp hχ0
    ext x; simp only [TestFunction.smulLeftCLM_apply, smul_eq_mul]
    by_cases hx : x ∈ tsupport (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    · rw [show η 0 x = 1 from (congrFun (hη_coe 0) x).trans (hχ0V (hφV hx)), mul_one]
    · rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]
  rw [← hφ_mul, Distribution.cutoffToTemperedCLM_mul]
  let φS : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
    (TestFunction.toSchwartzOnCLM Ω φ).postcompCLM Complex.ofRealCLM
  have hφS : (φS : EuclideanSpace ℝ (Fin n) → ℂ) = fun x ↦ (φ x : ℂ) := funext fun _ ↦ by
    simp [φS]
  simpa only [hφS] using hη0.smulLeftCLM φS

end EllipticRegularity

end MvPolynomial

/-! ### Section 4: Concrete Laplacian instantiation and singular non-vacuity witness -/

namespace Distribution

section LaplacianExamples

variable {n : ℕ}

/-- **Interior `+2` local Sobolev regularity for the negative distributional Laplacian `-Δ`.** -/
theorem memLocalSobolev_add_two_of_neg_laplacianCLM
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {u : 𝓓'(Ω, ℂ)} {s : ℝ}
    (h : MemLocalSobolev Ω s
      (-LineDeriv.laplacianCLM ℝ (EuclideanSpace ℝ (Fin n)) 𝓓'(Ω, ℂ) u)) :
    MemLocalSobolev Ω (s + 2) u := by
  have h' : MemLocalSobolev Ω s (constCoeffPDOCLM Ω (MvPolynomial.laplacianSymbol n) u) := by
    rwa [constCoeffPDOCLM_laplacianSymbol]
  simpa using
    (MvPolynomial.isEllipticOfOrder_laplacianSymbol n).memLocalSobolev_add_of_constCoeffPDOCLM h'

/-- **Singular non-vacuity witness for elliptic regularity.** For `n ≥ 1`, any open neighborhood
`Ω ⊆ ℝ^n` of `0`, and any `s : ℝ` with `2 * s < -n`, there exist genuinely singular distributions
`u, f ∈ 𝓓'(Ω, ℂ)` with `L_n(D) u = f`, `f ∈ H^s_{\mathrm{loc}}(Ω, ℂ)`,
`u ∈ H^{s + 2}_{\mathrm{loc}}(Ω, ℂ)`, and `u ∉ H^{n / 2 + 3}_{\mathrm{loc}}(Ω, ℂ)`. -/
theorem exists_laplacianSymbol_singular_pde [NeZero n]
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ Ω)
    {s : ℝ} (hs : 2 * s < -(n : ℝ)) :
    ∃ u f : 𝓓'(Ω, ℂ),
      constCoeffPDOCLM Ω (MvPolynomial.laplacianSymbol n) u = f ∧
      MemLocalSobolev Ω s f ∧
      MemLocalSobolev Ω (s + 2) u ∧
      ¬ MemLocalSobolev Ω ((n : ℝ) / 2 + 3) u := by
  let δ₀ : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ) := TemperedDistribution.delta 0
  let E_temp : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ) := TemperedDistribution.laplacianResolvent ℂ 1 δ₀
  have hres : TemperedDistribution.constCoeffPDOCLM (MvPolynomial.laplacianSymbol n) E_temp =
      δ₀ - E_temp := by
    rw [TemperedDistribution.constCoeffPDOCLM_laplacianSymbol]
    have h := TemperedDistribution.neg_laplacian_laplacianResolvent_add_smul (F := ℂ)
      (c := (1 : ℝ)) one_pos δ₀
    rw [one_smul] at h
    exact eq_sub_of_add_eq h
  let u : 𝓓'(Ω, ℂ) := TemperedDistribution.toDistributionOnLM Ω E_temp
  let f : 𝓓'(Ω, ℂ) := constCoeffPDOCLM Ω (MvPolynomial.laplacianSymbol n) u
  have hδ_to : TemperedDistribution.toDistributionOnLM Ω δ₀ = complexDelta Ω 0 := by
    ext φ; simp [δ₀]
  have hf_eq : f = complexDelta Ω 0 - u := by
    dsimp only [f, u]
    rw [TemperedDistribution.constCoeffPDOCLM_toDistributionOnLM, hres, map_sub, hδ_to]
  have hfin : finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  have hu_loc : MemLocalSobolev Ω (s + 2) u :=
    ((TemperedDistribution.memSobolev_delta (by rwa [hfin]) 0).laplacianResolvent
      one_pos).memLocalSobolev_toDistributionOnLM Ω
  have hf_loc : MemLocalSobolev Ω s f := by
    rw [hf_eq]
    exact (memLocalSobolev_delta (by rwa [hfin]) 0).sub (hu_loc.mono (by linarith))
  have hu_not_high : ¬ MemLocalSobolev Ω ((n : ℝ) / 2 + 3) u := by
    intro hu_high
    have hf_high : MemLocalSobolev Ω ((n : ℝ) / 2 + 1) f := by
      have h1 := memLocalSobolev_constCoeffPDOCLM
        (MvPolynomial.isEllipticOfOrder_laplacianSymbol n).totalDegree_le hu_high
      rwa [show ((n : ℝ) / 2 + 3) - ((2 : ℕ) : ℝ) = (n : ℝ) / 2 + 1 by push_cast; ring] at h1
    have hδ_high : MemLocalSobolev Ω ((n : ℝ) / 2 + 1) (complexDelta Ω 0) := by
      rw [← sub_add_cancel (complexDelta Ω 0) u, ← hf_eq]
      exact hf_high.add (hu_high.mono (by linarith))
    have hnt : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
      ⟨0, EuclideanSpace.single ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩ (1 : ℝ), fun h ↦ by
        have hval := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦
          v ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩) h
        simp [EuclideanSpace.single] at hval⟩
    exact not_memLocalSobolev_delta (by rw [hfin]; linarith) h0 hδ_high
  exact ⟨u, f, rfl, hf_loc, hu_loc, hu_not_high⟩

end LaplacianExamples

end Distribution
