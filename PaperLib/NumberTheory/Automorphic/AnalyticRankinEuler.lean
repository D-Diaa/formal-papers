module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import TauCeti.Combinatorics.Young.OfRowLens
public import TauCeti.Combinatorics.Young.Partitions
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Cauchy

import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Complete
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.FullColumns
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Symmetric

/-!
# Complex Analytic Convergence and Positivity of the Unramified Rankin-Selberg L-Factor

Complex analytic convergence (`Summable`, `HasSum`, and `tsum`), Kronecker diagonal tensor-product
determinant representation, graded and ungraded Schur-Cauchy expansions over partitions and
dominant polynomial coweights, Ramanujan-tempered and Jacquet-Shalika half-plane convergence,
contragredient self-dual strict positivity, boundary-pole divergence sharpness, and explicit
$\mathrm{GL}_2 \times \mathrm{GL}_2$ and $\mathrm{GL}_3 \times \mathrm{GL}_2$ evaluations for the
unramified Jacquet-Piatetski-Shapiro-Shalika local Rankin-Selberg Euler factor over $\mathbb{C}$.

## Main declarations

- `Automorphic.AnalyticRankin.localRankinEuler`, `Automorphic.AnalyticRankin.localRankinLFactor`,
  `Automorphic.AnalyticRankin.satakeTensorDiag`,
  `Automorphic.AnalyticRankin.inv_det_one_sub_smul_satakeTensorDiag`
- `Automorphic.AnalyticRankin.summable_norm_aeval_hsymm_mul_pow`,
  `Automorphic.AnalyticRankin.hasSum_aeval_hsymm_mul_pow`
- `Automorphic.AnalyticRankin.coweightDiagram`, `Automorphic.AnalyticRankin.coweightSchurComplex`,
  `Automorphic.AnalyticRankin.dominantCoweightDegEquiv`,
  `Automorphic.AnalyticRankin.hasSum_graded_schur_cauchy`,
  `Automorphic.AnalyticRankin.summable_coweight_schur_cauchy`,
  `Automorphic.AnalyticRankin.hasSum_coweight_schur_cauchy`
- `Automorphic.AnalyticRankin.hasSum_coweight_localRankinLFactor_of_tempered`,
  `Automorphic.AnalyticRankin.hasSum_coweight_localRankinLFactor_of_jacquetShalika`,
  `Automorphic.AnalyticRankin.im_localRankinEuler_star_eq_zero`,
  `Automorphic.AnalyticRankin.one_le_re_localRankinEuler_star`
- `Automorphic.AnalyticRankin.singleRowCoweight`,
  `Automorphic.AnalyticRankin.not_summable_coweight_of_boundary_pole`,
  `Automorphic.AnalyticRankin.not_summable_coweight_trivial_satake_at_zero`
-/

@[expose] public section

open Finset MvPolynomial

namespace Automorphic.AnalyticRankin

/-! ### Local Rankin-Selberg Euler factor and Kronecker diagonal Satake matrix -/

section EulerAndDeterminant

variable {n m : ℕ}

/-- Unramified local Rankin-Selberg Euler factor $\prod_{i, j} (1 - \alpha_i \beta_j z)^{-1}$. -/
noncomputable def localRankinEuler (α : Fin n → ℂ) (β : Fin m → ℂ) (z : ℂ) : ℂ :=
  (∏ i : Fin n, ∏ j : Fin m, (1 - α i * β j * z))⁻¹

/-- Definitional unfolding of `Automorphic.AnalyticRankin.localRankinEuler`. -/
theorem localRankinEuler_def (α : Fin n → ℂ) (β : Fin m → ℂ) (z : ℂ) :
    localRankinEuler α β z = (∏ i : Fin n, ∏ j : Fin m, (1 - α i * β j * z))⁻¹ :=
  rfl

/-- Unramified local Rankin-Selberg $L$-factor evaluated at $z = q^{-s}$. -/
noncomputable def localRankinLFactor (q : ℕ) (α : Fin n → ℂ) (β : Fin m → ℂ) (s : ℂ) : ℂ :=
  localRankinEuler α β ((q : ℂ) ^ (-s))

/-- Definitional unfolding of `Automorphic.AnalyticRankin.localRankinLFactor`. -/
theorem localRankinLFactor_def (q : ℕ) (α : Fin n → ℂ) (β : Fin m → ℂ) (s : ℂ) :
    localRankinLFactor q α β s = localRankinEuler α β ((q : ℂ) ^ (-s)) :=
  rfl

/-- Diagonal Kronecker tensor-product Satake matrix with diagonal entries $(i, j) \mapsto \alpha_i
\beta_j$. -/
def satakeTensorDiag (α : Fin n → ℂ) (β : Fin m → ℂ) :
    Matrix (Fin n × Fin m) (Fin n × Fin m) ℂ :=
  Matrix.diagonal fun p => α p.1 * β p.2

/-- Definitional unfolding of `Automorphic.AnalyticRankin.satakeTensorDiag`. -/
theorem satakeTensorDiag_def (α : Fin n → ℂ) (β : Fin m → ℂ) :
    satakeTensorDiag α β = Matrix.diagonal fun p => α p.1 * β p.2 :=
  rfl

/-- At $z = 0$, the local Rankin-Selberg Euler factor equals $1$. -/
@[simp]
theorem localRankinEuler_zero_right (α : Fin n → ℂ) (β : Fin m → ℂ) :
    localRankinEuler α β 0 = 1 := by
  simp [localRankinEuler]

/-- Distributing inversion over the double product in `localRankinEuler`. -/
theorem localRankinEuler_eq_prod_inv (α : Fin n → ℂ) (β : Fin m → ℂ) (z : ℂ) :
    localRankinEuler α β z = ∏ i : Fin n, ∏ j : Fin m, (1 - α i * β j * z)⁻¹ := by
  rw [localRankinEuler, ← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Finset.prod_inv_distrib]

/-- Symmetry of `localRankinEuler` under swapping the two Satake tuples. -/
theorem localRankinEuler_comm (α : Fin n → ℂ) (β : Fin m → ℂ) (z : ℂ) :
    localRankinEuler α β z = localRankinEuler β α z := by
  rw [localRankinEuler, localRankinEuler, Finset.prod_comm]
  congr 1
  refine Finset.prod_congr rfl fun j _ => Finset.prod_congr rfl fun i _ => ?_
  ring

/-- Complex conjugation commutes with `localRankinEuler`. -/
@[simp]
theorem localRankinEuler_star (α : Fin n → ℂ) (β : Fin m → ℂ) (z : ℂ) :
    localRankinEuler (star α) (star β) ((starRingEnd ℂ) z) =
      (starRingEnd ℂ) (localRankinEuler α β z) := by
  simp only [localRankinEuler, Pi.star_apply, Complex.star_def, map_inv₀, map_prod, map_sub,
    map_one, map_mul]

/-- Symmetry of `localRankinLFactor` under swapping the two Satake tuples. -/
theorem localRankinLFactor_comm (q : ℕ) (α : Fin n → ℂ) (β : Fin m → ℂ) (s : ℂ) :
    localRankinLFactor q α β s = localRankinLFactor q β α s :=
  localRankinEuler_comm α β ((q : ℂ) ^ (-s))

/-- Diagonal entry of `satakeTensorDiag` at index $p = (i, j)$. -/
@[simp]
theorem satakeTensorDiag_apply_same (α : Fin n → ℂ) (β : Fin m → ℂ) (p : Fin n × Fin m) :
    satakeTensorDiag α β p p = α p.1 * β p.2 := by
  simp [satakeTensorDiag]

/-- Off-diagonal entry of `satakeTensorDiag` vanishes. -/
theorem satakeTensorDiag_apply_of_ne (α : Fin n → ℂ) (β : Fin m → ℂ) {p q : Fin n × Fin m}
    (hpq : p ≠ q) : satakeTensorDiag α β p q = 0 :=
  Matrix.diagonal_apply_ne _ hpq

/-- The trace of `satakeTensorDiag` factors as the product of the individual Satake sums. -/
theorem satakeTensorDiag_trace (α : Fin n → ℂ) (β : Fin m → ℂ) :
    Matrix.trace (satakeTensorDiag α β) = (∑ i : Fin n, α i) * (∑ j : Fin m, β j) := by
  rw [satakeTensorDiag, Matrix.trace_diagonal, Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  dsimp only
  rw [← Finset.mul_sum]

/-- The determinant of `satakeTensorDiag` equals $(\prod_i \alpha_i)^m (\prod_j \beta_j)^n$. -/
theorem satakeTensorDiag_det (α : Fin n → ℂ) (β : Fin m → ℂ) :
    (satakeTensorDiag α β).det = (∏ i : Fin n, α i) ^ m * (∏ j : Fin m, β j) ^ n := by
  rw [satakeTensorDiag, Matrix.det_diagonal, Fintype.prod_prod_type]
  have hrow : ∀ i : Fin n, ∏ j : Fin m, α i * β j = α i ^ m * ∏ j : Fin m, β j := fun i => by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  simp only [hrow]
  rw [Finset.prod_mul_distrib, ← Finset.prod_pow, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]

/-- Characteristic determinant identity
$\det(I - z (\alpha \otimes \beta)) = \prod_{i, j} (1 - \alpha_i \beta_j z)$. -/
theorem det_one_sub_smul_satakeTensorDiag (α : Fin n → ℂ) (β : Fin m → ℂ) (z : ℂ) :
    (1 - z • satakeTensorDiag α β).det = ∏ i : Fin n, ∏ j : Fin m, (1 - α i * β j * z) := by
  have hdiag :
      (1 : Matrix (Fin n × Fin m) (Fin n × Fin m) ℂ) - z • satakeTensorDiag α β =
        Matrix.diagonal fun p : Fin n × Fin m => 1 - α p.1 * β p.2 * z := by
    ext p q
    by_cases hpq : p = q
    · subst hpq
      simp only [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.smul_apply,
        satakeTensorDiag_apply_same, smul_eq_mul, Matrix.diagonal_apply_eq]
      ring
    · simp [Matrix.one_apply_ne hpq, satakeTensorDiag_apply_of_ne α β hpq,
        Matrix.diagonal_apply_ne _ hpq]
  rw [hdiag, Matrix.det_diagonal, Fintype.prod_prod_type]

/-- Inverse characteristic determinant formula
$\det(I - z (\alpha \otimes \beta))^{-1} = L_{\mathrm{Euler}}(\alpha, \beta; z)$. -/
theorem inv_det_one_sub_smul_satakeTensorDiag (α : Fin n → ℂ) (β : Fin m → ℂ) (z : ℂ) :
    ((1 - z • satakeTensorDiag α β).det)⁻¹ = localRankinEuler α β z := by
  rw [det_one_sub_smul_satakeTensorDiag, localRankinEuler]

/-- Exact non-vanishing criterion for `localRankinEuler`. -/
theorem localRankinEuler_ne_zero_iff (α : Fin n → ℂ) (β : Fin m → ℂ) (z : ℂ) :
    localRankinEuler α β z ≠ 0 ↔ ∀ (i : Fin n) (j : Fin m), α i * β j * z ≠ 1 := by
  rw [localRankinEuler, ne_eq, inv_eq_zero, ← ne_eq, Finset.prod_ne_zero_iff]
  constructor
  · intro h i j hij
    have hi := h i (Finset.mem_univ i)
    rw [Finset.prod_ne_zero_iff] at hi
    exact hi j (Finset.mem_univ j) (sub_eq_zero.mpr hij.symm)
  · intro h i _
    rw [Finset.prod_ne_zero_iff]
    exact fun j _ hsub => h i j (sub_eq_zero.mp hsub).symm

/-- Non-vanishing of `localRankinEuler` whenever $\alpha_i \beta_j z \neq 1$ for all $i, j$. -/
theorem localRankinEuler_ne_zero {α : Fin n → ℂ} {β : Fin m → ℂ} {z : ℂ}
    (h : ∀ (i : Fin n) (j : Fin m), α i * β j * z ≠ 1) :
    localRankinEuler α β z ≠ 0 :=
  (localRankinEuler_ne_zero_iff α β z).mpr h

/-- Non-vanishing of `localRankinEuler` in the open polydisc $\|\alpha_i \beta_j z\| < 1$. -/
theorem localRankinEuler_ne_zero_of_norm_lt_one {α : Fin n → ℂ} {β : Fin m → ℂ} {z : ℂ}
    (h : ∀ (i : Fin n) (j : Fin m), ‖α i * β j * z‖ < 1) :
    localRankinEuler α β z ≠ 0 := by
  refine localRankinEuler_ne_zero fun i j heq => ?_
  have hnorm : ‖α i * β j * z‖ = 1 := by rw [heq, norm_one]
  exact (ne_of_lt (h i j)) hnorm

/-- Invertibility of $I - z (\alpha \otimes \beta)$ when $\alpha_i \beta_j z \neq 1$ for all
$i, j$. -/
theorem isUnit_one_sub_smul_satakeTensorDiag {α : Fin n → ℂ} {β : Fin m → ℂ} {z : ℂ}
    (h : ∀ (i : Fin n) (j : Fin m), α i * β j * z ≠ 1) :
    IsUnit (1 - z • satakeTensorDiag α β) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hdet
  refine localRankinEuler_ne_zero h ?_
  rw [← inv_det_one_sub_smul_satakeTensorDiag, hdet, inv_zero]

end EulerAndDeterminant

/-! ### Finite product of geometric series and complete homogeneous symmetric series -/

section GeometricProductSeries

private noncomputable def finsetPiAntidiagSum {ι 𝕜 : Type*} [DecidableEq ι] [CommSemiring 𝕜]
    (s : Finset ι) (ψ : ι → 𝕜) (d : ℕ) : 𝕜 :=
  ∑ κ ∈ Finset.piAntidiag s d, ∏ p ∈ s, ψ p ^ κ p

private theorem finsetPiAntidiagSum_empty {ι 𝕜 : Type*} [DecidableEq ι] [CommSemiring 𝕜]
    (ψ : ι → 𝕜) (d : ℕ) :
    finsetPiAntidiagSum (∅ : Finset ι) ψ d = if d = 0 then 1 else 0 := by
  rw [finsetPiAntidiagSum, Finset.piAntidiag_empty]
  split_ifs
  · simp
  · simp

private theorem finsetPiAntidiagSum_cons {ι 𝕜 : Type*} [DecidableEq ι] [CommSemiring 𝕜]
    {a : ι} {s : Finset ι} (ha : a ∉ s) (ψ : ι → 𝕜) (d : ℕ) :
    finsetPiAntidiagSum (Finset.cons a s ha) ψ d =
      ∑ kl ∈ Finset.antidiagonal d, ψ a ^ kl.1 * finsetPiAntidiagSum s ψ kl.2 := by
  rw [finsetPiAntidiagSum, Finset.piAntidiag_cons ha d, Finset.sum_disjiUnion]
  refine Finset.sum_congr rfl fun kl _ => ?_
  rw [Finset.sum_map, finsetPiAntidiagSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun κ hκ => ?_
  rw [Finset.prod_cons]
  have hκa : κ a = 0 := by
    by_contra hne
    exact ha ((Finset.mem_piAntidiag.mp hκ).2 a hne)
  have hfirst :
      ψ a ^ (addRightEmbedding (fun t => if t = a then kl.1 else 0) κ a) = ψ a ^ kl.1 := by
    simp [hκa]
  have hrest :
      ∏ p ∈ s, ψ p ^ (addRightEmbedding (fun t => if t = a then kl.1 else 0) κ p) =
        ∏ p ∈ s, ψ p ^ κ p := by
    refine Finset.prod_congr rfl fun p hp => ?_
    have hpa : p ≠ a := fun h => ha (h ▸ hp)
    simp [hpa]
  rw [hfirst, hrest]

private theorem summable_norm_and_hasSum_finsetPiAntidiagSum {ι 𝕜 : Type*} [DecidableEq ι]
    [RCLike 𝕜] (s : Finset ι) {ψ : ι → 𝕜} (hψ : ∀ p ∈ s, ‖ψ p‖ < 1) :
    (Summable fun d : ℕ => ‖finsetPiAntidiagSum s ψ d‖) ∧
      HasSum (fun d : ℕ => finsetPiAntidiagSum s ψ d) (∏ p ∈ s, (1 - ψ p)⁻¹) := by
  induction s using Finset.cons_induction with
  | empty =>
    have hnorm : (fun d : ℕ => ‖finsetPiAntidiagSum (∅ : Finset ι) ψ d‖) =
        fun d : ℕ => if d = 0 then (1 : ℝ) else 0 := by
      ext d
      rw [finsetPiAntidiagSum_empty]
      split_ifs
      · simp
      · simp
    have hval : (fun d : ℕ => finsetPiAntidiagSum (∅ : Finset ι) ψ d) =
        fun d : ℕ => if d = 0 then (1 : 𝕜) else 0 :=
      funext (finsetPiAntidiagSum_empty ψ)
    refine ⟨?_, ?_⟩
    · rw [hnorm]
      exact (hasSum_ite_eq 0 (1 : ℝ)).summable
    · rw [hval, Finset.prod_empty]
      exact hasSum_ite_eq 0 (1 : 𝕜)
  | cons a s ha ih =>
    have ha_lt : ‖ψ a‖ < 1 := hψ a (Finset.mem_cons_self a s)
    obtain ⟨hsum_s, hhas_s⟩ := ih fun p hp => hψ p (Finset.mem_cons_of_mem hp)
    have hsum_a : Summable fun k : ℕ => ‖ψ a ^ k‖ :=
      summable_norm_geometric_of_norm_lt_one ha_lt
    have hhas_a : HasSum (fun k : ℕ => ψ a ^ k) (1 - ψ a)⁻¹ :=
      hasSum_geometric_of_norm_lt_one ha_lt
    have hnorm_cons : Summable fun d : ℕ => ‖finsetPiAntidiagSum (Finset.cons a s ha) ψ d‖ := by
      simp_rw [finsetPiAntidiagSum_cons ha ψ]
      exact summable_norm_sum_mul_antidiagonal_of_summable_norm hsum_a hsum_s
    refine ⟨hnorm_cons, ?_⟩
    have htsum_eq :
        ∑' d : ℕ, finsetPiAntidiagSum (Finset.cons a s ha) ψ d =
          ∏ p ∈ Finset.cons a s ha, (1 - ψ p)⁻¹ := by
      simp_rw [finsetPiAntidiagSum_cons ha ψ]
      rw [← tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hsum_a hsum_s,
        hhas_a.tsum_eq, hhas_s.tsum_eq, Finset.prod_cons]
    rw [← htsum_eq]
    exact hnorm_cons.of_norm.hasSum

private theorem aeval_hsymm_eq_finsetPiAntidiagSum {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι]
    [CommSemiring 𝕜] (ψ : ι → 𝕜) (d : ℕ) :
    MvPolynomial.aeval ψ (MvPolynomial.hsymm ι 𝕜 d) = finsetPiAntidiagSum Finset.univ ψ d := by
  rw [TauCeti.hsymm_eq_sum_piAntidiag, map_sum, finsetPiAntidiagSum]
  refine Finset.sum_congr rfl fun κ _ => ?_
  simp [map_prod]

/-- Homogeneity scaling $h_d(\gamma) z^d = h_d(\gamma \cdot z)$ in any commutative semiring. -/
theorem aeval_hsymm_mul_pow_eq {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommSemiring R]
    (γ : ι → R) (z : R) (d : ℕ) :
    MvPolynomial.aeval γ (MvPolynomial.hsymm ι R d) * z ^ d =
      MvPolynomial.aeval (fun p : ι => γ p * z) (MvPolynomial.hsymm ι R d) := by
  rw [TauCeti.hsymm_eq_sum_piAntidiag, map_sum, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun κ hκ => ?_
  have hdeg : ∑ p : ι, κ p = d := (Finset.mem_piAntidiag.mp hκ).1
  rw [← hdeg, ← Finset.prod_pow_eq_pow_sum, map_prod, map_prod, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun p _ => by simp [mul_pow]

/-- Triangle-inequality majorant bound $\|h_d(\gamma) z^d\| \le h_d(\|\gamma \cdot z\|)$. -/
theorem norm_aeval_hsymm_mul_pow_le {ι : Type*} [Fintype ι] [DecidableEq ι] (γ : ι → ℂ) (z : ℂ)
    (d : ℕ) :
    ‖MvPolynomial.aeval γ (MvPolynomial.hsymm ι ℂ d) * z ^ d‖ ≤
      MvPolynomial.aeval (fun p : ι => ‖γ p * z‖) (MvPolynomial.hsymm ι ℝ d) := by
  rw [aeval_hsymm_mul_pow_eq, TauCeti.hsymm_eq_sum_piAntidiag, TauCeti.hsymm_eq_sum_piAntidiag,
    map_sum, map_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun κ _ => ?_)
  simp [norm_prod]

/-- Non-negativity of $h_d(r)$ for non-negative real tuples $r : \iota \to \mathbb{R}$. -/
theorem aeval_hsymm_real_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ι → ℝ}
    (hr : ∀ p : ι, 0 ≤ r p) (d : ℕ) :
    0 ≤ MvPolynomial.aeval r (MvPolynomial.hsymm ι ℝ d) := by
  rw [TauCeti.hsymm_eq_sum_piAntidiag, map_sum]
  refine Finset.sum_nonneg fun κ _ => ?_
  simp only [map_prod, map_pow, aeval_X]
  exact Finset.prod_nonneg fun p _ => pow_nonneg (hr p) (κ p)

/-- Real geometric-product identity $\sum_{d=0}^\infty h_d(r) = \prod_{p \in \iota} (1 - r_p)^{-1}$
for $|r_p| < 1$. -/
theorem hasSum_aeval_hsymm_real_of_abs_lt_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {r : ι → ℝ} (hr : ∀ p : ι, |r p| < 1) :
    HasSum (fun d : ℕ => MvPolynomial.aeval r (MvPolynomial.hsymm ι ℝ d))
      (∏ p : ι, (1 - r p)⁻¹) := by
  simp_rw [aeval_hsymm_eq_finsetPiAntidiagSum]
  exact (summable_norm_and_hasSum_finsetPiAntidiagSum Finset.univ fun p _ => by
    simpa [Real.norm_eq_abs] using hr p).2

/-- Absolute summability $\sum_{d=0}^\infty \|h_d(\gamma) z^d\| < \infty$ whenever
$\|\gamma_p z\| < 1$. -/
theorem summable_norm_aeval_hsymm_mul_pow {ι : Type*} [Fintype ι] [DecidableEq ι] {γ : ι → ℂ}
    {z : ℂ} (hγ : ∀ p : ι, ‖γ p * z‖ < 1) :
    Summable fun d : ℕ => ‖MvPolynomial.aeval γ (MvPolynomial.hsymm ι ℂ d) * z ^ d‖ := by
  have hmaj : Summable fun d : ℕ =>
      MvPolynomial.aeval (fun p : ι => ‖γ p * z‖) (MvPolynomial.hsymm ι ℝ d) := by
    refine (hasSum_aeval_hsymm_real_of_abs_lt_one fun p => ?_).summable
    rw [abs_of_nonneg (norm_nonneg _)]
    exact hγ p
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (norm_aeval_hsymm_mul_pow_le γ z) hmaj

/-- Complex finite-product geometric series identity
$\sum_{d=0}^\infty h_d(\gamma) z^d = \prod_{p \in \iota} (1 - \gamma_p z)^{-1}$ for
$\|\gamma_p z\| < 1$. -/
theorem hasSum_aeval_hsymm_mul_pow {ι : Type*} [Fintype ι] [DecidableEq ι] {γ : ι → ℂ} {z : ℂ}
    (hγ : ∀ p : ι, ‖γ p * z‖ < 1) :
    HasSum (fun d : ℕ => MvPolynomial.aeval γ (MvPolynomial.hsymm ι ℂ d) * z ^ d)
      (∏ p : ι, (1 - γ p * z)⁻¹) := by
  simp_rw [aeval_hsymm_mul_pow_eq, aeval_hsymm_eq_finsetPiAntidiagSum]
  exact (summable_norm_and_hasSum_finsetPiAntidiagSum Finset.univ fun p _ => hγ p).2

/-- `tsum` form of the complex finite-product geometric series identity for $h_d(\gamma) z^d$. -/
theorem tsum_aeval_hsymm_mul_pow {ι : Type*} [Fintype ι] [DecidableEq ι] {γ : ι → ℂ} {z : ℂ}
    (hγ : ∀ p : ι, ‖γ p * z‖ < 1) :
    ∑' d : ℕ, MvPolynomial.aeval γ (MvPolynomial.hsymm ι ℂ d) * z ^ d =
      ∏ p : ι, (1 - γ p * z)⁻¹ :=
  (hasSum_aeval_hsymm_mul_pow hγ).tsum_eq

end GeometricProductSeries

/-! ### Dominant coweight Schur evaluations and analytic complex Schur-Cauchy theorem -/

section AnalyticSchurCauchy

/-- Young diagram attached to the non-increasing Weyl rearrangement of a polynomial coweight
$\mu : \mathrm{Fin}\,n \to \mathbb{N}$. -/
def coweightDiagram {n : ℕ} (μ : Fin n → ℕ) : YoungDiagram :=
  YoungDiagram.ofRowLens ((List.ofFn μ).mergeSort fun a b => decide (a ≥ b))
    ((List.pairwise_mergeSort' (· ≥ ·) (List.ofFn μ)).sortedGE)

/-- On an antitone coweight $\mu$, `coweightDiagram` agrees with `YoungDiagram.ofRowLensFin`. -/
theorem coweightDiagram_of_antitone {n : ℕ} (μ : Fin n → ℕ) (hμ : Antitone μ) :
    coweightDiagram μ = YoungDiagram.ofRowLensFin μ hμ := by
  have hsort : (List.ofFn μ).mergeSort (fun a b => decide (a ≥ b)) = List.ofFn μ :=
    List.mergeSort_eq_self (· ≥ ·) hμ.sortedGE_ofFn.pairwise
  refine YoungDiagram.rowLen_injective (funext fun i => ?_)
  by_cases hi : i < n
  · have hlen : i < ((List.ofFn μ).mergeSort fun a b => decide (a ≥ b)).length := by simp [hi]
    have hr := YoungDiagram.rowLen_ofRowLens
      (w := (List.ofFn μ).mergeSort fun a b => decide (a ≥ b))
      (hw := (List.pairwise_mergeSort' (· ≥ ·) (List.ofFn μ)).sortedGE) ⟨i, hlen⟩
    have h1 : (coweightDiagram μ).rowLen i = μ ⟨i, hi⟩ := by simpa [coweightDiagram, hsort] using hr
    rw [h1]
    exact (YoungDiagram.rowLen_ofRowLensFin μ hμ ⟨i, hi⟩).symm
  · have hnotmem : ((i, 0) : ℕ × ℕ) ∉ coweightDiagram μ := by
      rw [coweightDiagram, YoungDiagram.mem_ofRowLens]
      rintro ⟨hlt, _⟩
      simp only [List.length_mergeSort, List.length_ofFn] at hlt
      omega
    have hzero : (coweightDiagram μ).rowLen i = 0 := by
      by_contra hne
      exact hnotmem (YoungDiagram.mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero hne))
    rw [hzero, YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le μ hμ (Nat.le_of_not_lt hi)]

/-- The zero coweight $0 : \mathrm{Fin}\,n \to \mathbb{N}$ gives the empty Young diagram $\bot$. -/
@[simp]
theorem coweightDiagram_zero (n : ℕ) : coweightDiagram (0 : Fin n → ℕ) = ⊥ := by
  rw [coweightDiagram_of_antitone 0 antitone_const]
  refine YoungDiagram.rowLen_injective (funext fun i => ?_)
  rw [YoungDiagram.rowLen_bot]
  by_cases hi : i < n
  · exact YoungDiagram.rowLen_ofRowLensFin (0 : Fin n → ℕ) antitone_const ⟨i, hi⟩
  · exact YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le 0 antitone_const (Nat.le_of_not_lt hi)

/-- Every `coweightDiagram` on `Fin n` has at most $n$ rows. -/
theorem colLen_zero_coweightDiagram_le {n : ℕ} (μ : Fin n → ℕ) :
    (coweightDiagram μ).colLen 0 ≤ n := by
  by_contra hlt
  have hmem : ((n, 0) : ℕ × ℕ) ∈ coweightDiagram μ :=
    YoungDiagram.mem_iff_lt_colLen.mpr (Nat.lt_of_not_le hlt)
  rw [coweightDiagram, YoungDiagram.mem_ofRowLens] at hmem
  obtain ⟨h, _⟩ := hmem
  simp only [List.length_mergeSort, List.length_ofFn] at h
  omega

/-- Cell count of `coweightDiagram` on an antitone coweight equals $\sum_i \mu_i$. -/
@[scoped simp]
theorem card_coweightDiagram_of_antitone {n : ℕ} {μ : Fin n → ℕ} (hμ : Antitone μ) :
    (coweightDiagram μ).card = ∑ i : Fin n, μ i := by
  rw [coweightDiagram_of_antitone μ hμ, YoungDiagram.card_ofRowLensFin]

/-- Complex Schur evaluation $s_\mu(\gamma) \in \mathbb{C}$ of `coweightDiagram μ` at $\gamma$. -/
noncomputable def coweightSchurComplex {n m : ℕ} (μ : Fin n → ℕ) (γ : Fin m → ℂ) : ℂ :=
  MvPolynomial.eval γ (TauCeti.diagramSchurPoly m ℂ (coweightDiagram μ))

/-- Definitional unfolding of `Automorphic.AnalyticRankin.coweightSchurComplex`. -/
theorem coweightSchurComplex_def {n m : ℕ} (μ : Fin n → ℕ) (γ : Fin m → ℂ) :
    coweightSchurComplex μ γ =
      MvPolynomial.eval γ (TauCeti.diagramSchurPoly m ℂ (coweightDiagram μ)) :=
  rfl

/-- Rewriting `coweightSchurComplex` via `YoungDiagram.ofRowLensFin` when $\mu$ is antitone. -/
theorem coweightSchurComplex_of_antitone {n m : ℕ} {μ : Fin n → ℕ} (hμ : Antitone μ)
    (γ : Fin m → ℂ) :
    coweightSchurComplex μ γ =
      MvPolynomial.eval γ (TauCeti.diagramSchurPoly m ℂ (YoungDiagram.ofRowLensFin μ hμ)) := by
  rw [coweightSchurComplex, coweightDiagram_of_antitone μ hμ]

/-- At the zero coweight $0 : \mathrm{Fin}\,n \to \mathbb{N}$, `coweightSchurComplex` is $1$. -/
@[simp]
theorem coweightSchurComplex_zero {n m : ℕ} (γ : Fin m → ℂ) :
    coweightSchurComplex (0 : Fin n → ℕ) γ = 1 := by
  simp [coweightSchurComplex]

/-- Contragredient conjugation identity $s_\mu(\overline{\gamma}) = \overline{s_\mu(\gamma)}$. -/
@[simp]
theorem coweightSchurComplex_star {n m : ℕ} (μ : Fin n → ℕ) (γ : Fin m → ℂ) :
    coweightSchurComplex μ (star γ) = star (coweightSchurComplex μ γ) := by
  rw [coweightSchurComplex, coweightSchurComplex, TauCeti.eval_diagramSchurPoly,
    TauCeti.eval_diagramSchurPoly, star_sum]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [star_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Pi.star_apply, star_pow]

/-- Central-character equivariance: shifting every entry of an antitone $\mu$ by $c \in \mathbb{N}$
multiplies `coweightSchurComplex μ α` by $(\prod_i \alpha_i)^c$. -/
theorem coweightSchurComplex_add_const {n : ℕ} {μ : Fin n → ℕ} (hμ : Antitone μ) (c : ℕ)
    (α : Fin n → ℂ) :
    coweightSchurComplex (fun i : Fin n => μ i + c) α =
      (∏ i : Fin n, α i) ^ c * coweightSchurComplex μ α := by
  have hμc : Antitone fun i : Fin n => μ i + c := fun _ _ hij => Nat.add_le_add_right (hμ hij) c
  rw [coweightSchurComplex_of_antitone hμc, coweightSchurComplex_of_antitone hμ]
  have hpoly := TauCeti.diagramSchurPoly_eq_prod_X_pow_mul_of_rowLen_eq_add ℂ
    (YoungDiagram.colLen_zero_ofRowLensFin_le μ hμ)
    (YoungDiagram.colLen_zero_ofRowLensFin_le (fun i => μ i + c) hμc)
    (fun j hj => by
      simpa using YoungDiagram.rowLen_ofRowLensFin (fun i => μ i + c) hμc ⟨j, hj⟩ |>.trans
        (congrArg (· + c) (YoungDiagram.rowLen_ofRowLensFin μ hμ ⟨j, hj⟩).symm))
  rw [hpoly]
  simp

/-- Bounded-tableau majorant inequality $|s_\mu(\gamma)| \le s_\mu(\|\gamma\|)$. -/
theorem norm_coweightSchurComplex_le {n m : ℕ} (μ : Fin n → ℕ) (γ : Fin m → ℂ) :
    ‖coweightSchurComplex μ γ‖ ≤
      MvPolynomial.eval (fun j : Fin m => ‖γ j‖)
        (TauCeti.diagramSchurPoly m ℝ (coweightDiagram μ)) := by
  rw [coweightSchurComplex, TauCeti.eval_diagramSchurPoly, TauCeti.eval_diagramSchurPoly]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun T _ => ?_)
  simp [norm_prod]

private theorem eval_diagramSchurPoly_real_nonneg {m : ℕ} (D : YoungDiagram) {r : Fin m → ℝ}
    (hr : ∀ j : Fin m, 0 ≤ r j) :
    0 ≤ MvPolynomial.eval r (TauCeti.diagramSchurPoly m ℝ D) := by
  rw [TauCeti.eval_diagramSchurPoly]
  exact Finset.sum_nonneg fun T _ => Finset.prod_nonneg fun j _ => pow_nonneg (hr j) _

/-- Bijection between degree-$d$ antitone coweights of $\mathrm{GL}_n$ and partitions of $d$ with
at most $n$ rows. -/
def dominantCoweightDegEquiv (n d : ℕ) :
    {f : Fin n → ℕ // Antitone f ∧ ∑ i : Fin n, f i = d} ≃
      {μ : d.Partition // (YoungDiagram.ofPartition μ).colLen 0 ≤ n} where
  toFun f :=
    ⟨(YoungDiagram.ofRowLensFin f.1 f.2.1).toPartition
        ((YoungDiagram.card_ofRowLensFin f.1 f.2.1).trans f.2.2),
      by
        rw [YoungDiagram.ofPartition_toPartition]
        exact YoungDiagram.colLen_zero_ofRowLensFin_le f.1 f.2.1⟩
  invFun μ :=
    ⟨fun i : Fin n => (YoungDiagram.ofPartition μ.1).rowLen i,
      ⟨fun _ _ h => (YoungDiagram.ofPartition μ.1).rowLen_anti _ _ h, by
        calc ∑ i : Fin n, (YoungDiagram.ofPartition μ.1).rowLen i
            = (YoungDiagram.ofRowLensFin (fun i : Fin n => (YoungDiagram.ofPartition μ.1).rowLen i)
                (fun _ _ h => (YoungDiagram.ofPartition μ.1).rowLen_anti _ _ h)).card :=
              (YoungDiagram.card_ofRowLensFin _ _).symm
          _ = (YoungDiagram.ofPartition μ.1).card := by
              rw [YoungDiagram.ofRowLensFin_rowLen _ μ.2]
          _ = d := YoungDiagram.card_ofPartition μ.1⟩⟩
  left_inv f := by
    ext i
    simp only [YoungDiagram.ofPartition_toPartition, YoungDiagram.rowLen_ofRowLensFin]
  right_inv μ := by
    ext1
    refine YoungDiagram.ofPartition_injective ?_
    rw [YoungDiagram.ofPartition_toPartition]
    exact YoungDiagram.ofRowLensFin_rowLen (YoungDiagram.ofPartition μ.1) μ.2

/-- The Young diagram of `dominantCoweightDegEquiv n d f` is `coweightDiagram f.1`. -/
theorem ofPartition_dominantCoweightDegEquiv {n d : ℕ}
    (f : {f : Fin n → ℕ // Antitone f ∧ ∑ i : Fin n, f i = d}) :
    YoungDiagram.ofPartition (dominantCoweightDegEquiv n d f).1 = coweightDiagram f.1 := by
  rw [coweightDiagram_of_antitone f.1 f.2.1]
  dsimp only [dominantCoweightDegEquiv]
  exact YoungDiagram.ofPartition_toPartition
    ((YoungDiagram.card_ofRowLensFin f.1 f.2.1).trans f.2.2)

private theorem sum_eval_diagramSchurPoly_coweightDeg_eq {n m d : ℕ} {R : Type*} [CommSemiring R]
    [TopologicalSpace R] (α : Fin n → R) (β : Fin m → R) :
    HasSum
      (fun f : {f : Fin n → ℕ // Antitone f ∧ ∑ i : Fin n, f i = d} =>
        MvPolynomial.eval α (TauCeti.diagramSchurPoly n R (coweightDiagram f.1)) *
          MvPolynomial.eval β (TauCeti.diagramSchurPoly m R (coweightDiagram f.1)))
      (∑ μ : d.Partition,
        MvPolynomial.aeval α (TauCeti.schurPoly (Fin n) R μ) *
          MvPolynomial.aeval β (TauCeti.schurPoly (Fin m) R μ)) := by
  classical
  have hrewrite : ∀ μ : d.Partition,
      MvPolynomial.aeval α (TauCeti.schurPoly (Fin n) R μ) *
          MvPolynomial.aeval β (TauCeti.schurPoly (Fin m) R μ) =
        MvPolynomial.eval α (TauCeti.diagramSchurPoly n R (YoungDiagram.ofPartition μ)) *
          MvPolynomial.eval β (TauCeti.diagramSchurPoly m R (YoungDiagram.ofPartition μ)) := by
    intro μ
    rw [TauCeti.schurPoly_eq_rename, TauCeti.schurPoly_eq_rename,
      TauCeti.rename_diagramSchurPoly, TauCeti.rename_diagramSchurPoly,
      MvPolynomial.aeval_eq_eval, MvPolynomial.aeval_eq_eval]
  have hpart :
      ∑ μ : d.Partition,
          MvPolynomial.aeval α (TauCeti.schurPoly (Fin n) R μ) *
            MvPolynomial.aeval β (TauCeti.schurPoly (Fin m) R μ) =
        ∑ μ : {μ : d.Partition // (YoungDiagram.ofPartition μ).colLen 0 ≤ n},
          MvPolynomial.eval α (TauCeti.diagramSchurPoly n R (YoungDiagram.ofPartition μ.1)) *
            MvPolynomial.eval β
              (TauCeti.diagramSchurPoly m R (YoungDiagram.ofPartition μ.1)) := by
    simp only [hrewrite]
    rw [← Fintype.sum_subtype_add_sum_subtype fun μ : d.Partition =>
      (YoungDiagram.ofPartition μ).colLen 0 ≤ n]
    have hvanish :
        ∑ μ : {μ : d.Partition // ¬(YoungDiagram.ofPartition μ).colLen 0 ≤ n},
          MvPolynomial.eval α (TauCeti.diagramSchurPoly n R (YoungDiagram.ofPartition μ.1)) *
            MvPolynomial.eval β (TauCeti.diagramSchurPoly m R (YoungDiagram.ofPartition μ.1)) =
          0 :=
      Fintype.sum_eq_zero _ fun μ => by
        rw [TauCeti.diagramSchurPoly_eq_zero_of_lt_colLen (not_le.mp μ.2), map_zero, zero_mul]
    rw [hvanish, add_zero]
  rw [hpart]
  have hfun :
      ((fun f : {f : Fin n → ℕ // Antitone f ∧ ∑ i : Fin n, f i = d} =>
          MvPolynomial.eval α (TauCeti.diagramSchurPoly n R (coweightDiagram f.1)) *
            MvPolynomial.eval β (TauCeti.diagramSchurPoly m R (coweightDiagram f.1))) ∘
        ⇑(dominantCoweightDegEquiv n d).symm) =
      fun μ : {μ : d.Partition // (YoungDiagram.ofPartition μ).colLen 0 ≤ n} =>
        MvPolynomial.eval α (TauCeti.diagramSchurPoly n R (YoungDiagram.ofPartition μ.1)) *
          MvPolynomial.eval β (TauCeti.diagramSchurPoly m R (YoungDiagram.ofPartition μ.1)) := by
    ext μ
    have hdiag := ofPartition_dominantCoweightDegEquiv ((dominantCoweightDegEquiv n d).symm μ)
    rw [Equiv.apply_symm_apply] at hdiag
    simp only [Function.comp_apply, ← hdiag]
  have hf : HasSum
      ((fun f : {f : Fin n → ℕ // Antitone f ∧ ∑ i : Fin n, f i = d} =>
          MvPolynomial.eval α (TauCeti.diagramSchurPoly n R (coweightDiagram f.1)) *
            MvPolynomial.eval β (TauCeti.diagramSchurPoly m R (coweightDiagram f.1))) ∘
        ⇑(dominantCoweightDegEquiv n d).symm)
      (∑ μ : {μ : d.Partition // (YoungDiagram.ofPartition μ).colLen 0 ≤ n},
        MvPolynomial.eval α (TauCeti.diagramSchurPoly n R (YoungDiagram.ofPartition μ.1)) *
          MvPolynomial.eval β (TauCeti.diagramSchurPoly m R (YoungDiagram.ofPartition μ.1))) := by
    rw [hfun]
    exact hasSum_fintype _
  exact (dominantCoweightDegEquiv n d).symm.hasSum_iff.mp hf

/-- Degree-$d$ matching between the finite sum over dominant coweights of $\mathrm{GL}_n$ and the
partition Schur sum for $\mathrm{GL}_n \times \mathrm{GL}_m$. -/
theorem sum_coweightSchurComplex_mul_eq_sum_partition {n m : ℕ} (α : Fin n → ℂ) (β : Fin m → ℂ)
    (d : ℕ) :
    HasSum
      (fun f : {f : Fin n → ℕ // Antitone f ∧ ∑ i : Fin n, f i = d} =>
        coweightSchurComplex f.1 α * coweightSchurComplex f.1 β)
      (∑ μ : d.Partition,
        MvPolynomial.aeval α (TauCeti.schurPoly (Fin n) ℂ μ) *
          MvPolynomial.aeval β (TauCeti.schurPoly (Fin m) ℂ μ)) :=
  sum_eval_diagramSchurPoly_coweightDeg_eq α β

/-- Absolute summability of the degree-graded complex Schur-Cauchy series for
$\|\alpha_i \beta_j z\| < 1$. -/
theorem summable_norm_graded_schur_cauchy {n m : ℕ} {α : Fin n → ℂ} {β : Fin m → ℂ} {z : ℂ}
    (h : ∀ (i : Fin n) (j : Fin m), ‖α i * β j * z‖ < 1) :
    Summable fun d : ℕ =>
      ‖(∑ μ : d.Partition,
          MvPolynomial.aeval α (TauCeti.schurPoly (Fin n) ℂ μ) *
            MvPolynomial.aeval β (TauCeti.schurPoly (Fin m) ℂ μ)) * z ^ d‖ := by
  simp only [TauCeti.sum_aeval_schurPoly_mul_aeval_schurPoly]
  exact summable_norm_aeval_hsymm_mul_pow fun p : Fin n × Fin m => h p.1 p.2

/-- Graded analytic complex Schur-Cauchy theorem: for $\|\alpha_i \beta_j z\| < 1$, the
degree-graded Schur series converges to `localRankinEuler α β z`. -/
theorem hasSum_graded_schur_cauchy {n m : ℕ} {α : Fin n → ℂ} {β : Fin m → ℂ} {z : ℂ}
    (h : ∀ (i : Fin n) (j : Fin m), ‖α i * β j * z‖ < 1) :
    HasSum
      (fun d : ℕ =>
        (∑ μ : d.Partition,
          MvPolynomial.aeval α (TauCeti.schurPoly (Fin n) ℂ μ) *
            MvPolynomial.aeval β (TauCeti.schurPoly (Fin m) ℂ μ)) * z ^ d)
      (localRankinEuler α β z) := by
  simp only [TauCeti.sum_aeval_schurPoly_mul_aeval_schurPoly]
  have hprod : (∏ p : Fin n × Fin m, (1 - (α p.1 * β p.2) * z)⁻¹) = localRankinEuler α β z := by
    rw [Fintype.prod_prod_type, localRankinEuler_eq_prod_inv]
  rw [← hprod]
  exact hasSum_aeval_hsymm_mul_pow fun p : Fin n × Fin m => h p.1 p.2

/-- `tsum` form of the graded analytic complex Schur-Cauchy theorem. -/
theorem tsum_graded_schur_cauchy {n m : ℕ} {α : Fin n → ℂ} {β : Fin m → ℂ} {z : ℂ}
    (h : ∀ (i : Fin n) (j : Fin m), ‖α i * β j * z‖ < 1) :
    ∑' d : ℕ,
      (∑ μ : d.Partition,
        MvPolynomial.aeval α (TauCeti.schurPoly (Fin n) ℂ μ) *
          MvPolynomial.aeval β (TauCeti.schurPoly (Fin m) ℂ μ)) * z ^ d =
      localRankinEuler α β z :=
  (hasSum_graded_schur_cauchy h).tsum_eq

private def coweightSigmaEquiv (n : ℕ) :
    {f : Fin n → ℕ // Antitone f} ≃
      Σ d : ℕ, {f : Fin n → ℕ // Antitone f ∧ ∑ i : Fin n, f i = d} where
  toFun f := ⟨∑ i : Fin n, f.1 i, ⟨f.1, f.2, rfl⟩⟩
  invFun p := ⟨p.2.1, p.2.2.1⟩
  left_inv _ := rfl
  right_inv := fun ⟨_, ⟨_, _, rfl⟩⟩ => rfl

/-- Ungraded norm-summability of the dominant coweight Schur-Cauchy series over
`{λ : Fin n → ℕ // Antitone λ}` whenever $\|\alpha_i \beta_j z\| < 1$. -/
theorem summable_norm_coweight_schur_cauchy {n m : ℕ} {α : Fin n → ℂ} {β : Fin m → ℂ} {z : ℂ}
    (h : ∀ (i : Fin n) (j : Fin m), ‖α i * β j * z‖ < 1) :
    Summable fun f : {f : Fin n → ℕ // Antitone f} =>
      ‖coweightSchurComplex f.1 α * coweightSchurComplex f.1 β * z ^ (∑ i : Fin n, f.1 i)‖ := by
  let maj : {f : Fin n → ℕ // Antitone f} → ℝ := fun f =>
    MvPolynomial.eval (fun i : Fin n => ‖α i‖)
        (TauCeti.diagramSchurPoly n ℝ (coweightDiagram f.1)) *
      MvPolynomial.eval (fun j : Fin m => ‖β j‖)
        (TauCeti.diagramSchurPoly m ℝ (coweightDiagram f.1)) *
      ‖z‖ ^ (∑ i : Fin n, f.1 i)
  have hle : ∀ f : {f : Fin n → ℕ // Antitone f},
      ‖coweightSchurComplex f.1 α * coweightSchurComplex f.1 β * z ^ (∑ i : Fin n, f.1 i)‖ ≤
        maj f := fun f => by
    rw [norm_mul, norm_mul, norm_pow]
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (norm_nonneg z) _)
    exact mul_le_mul (norm_coweightSchurComplex_le f.1 α) (norm_coweightSchurComplex_le f.1 β)
      (norm_nonneg _)
      (eval_diagramSchurPoly_real_nonneg (coweightDiagram f.1) fun _ => norm_nonneg _)
  have hmaj_fiber : ∀ d : ℕ,
      HasSum (fun g : {f : Fin n → ℕ // Antitone f ∧ ∑ i : Fin n, f i = d} => maj ⟨g.1, g.2.1⟩)
        (MvPolynomial.aeval (fun p : Fin n × Fin m => ‖α p.1‖ * ‖β p.2‖)
          (MvPolynomial.hsymm (Fin n × Fin m) ℝ d) * ‖z‖ ^ d) := fun d => by
    have hdeg := (sum_eval_diagramSchurPoly_coweightDeg_eq
      (fun i : Fin n => ‖α i‖) (fun j : Fin m => ‖β j‖) (d := d)).mul_right (‖z‖ ^ d)
    rw [TauCeti.sum_aeval_schurPoly_mul_aeval_schurPoly] at hdeg
    convert hdeg using 1
    ext g
    simp only [maj, g.2.2]
  have hmaj_deg_sum : Summable fun d : ℕ =>
      MvPolynomial.aeval (fun p : Fin n × Fin m => ‖α p.1‖ * ‖β p.2‖)
        (MvPolynomial.hsymm (Fin n × Fin m) ℝ d) * ‖z‖ ^ d := by
    simp_rw [aeval_hsymm_mul_pow_eq]
    have heq : (fun p : Fin n × Fin m => ‖α p.1‖ * ‖β p.2‖ * ‖z‖) =
        fun p : Fin n × Fin m => ‖α p.1 * β p.2 * z‖ := by
      ext p
      simp
    rw [heq]
    refine (hasSum_aeval_hsymm_real_of_abs_lt_one fun p => ?_).summable
    rw [abs_of_nonneg (norm_nonneg _)]
    exact h p.1 p.2
  have hmaj_sigma : Summable (maj ∘ (coweightSigmaEquiv n).symm) := by
    refine (summable_sigma_of_nonneg ?_).mpr ⟨fun d => (hmaj_fiber d).summable, ?_⟩
    · rintro ⟨d, g⟩
      exact mul_nonneg
        (mul_nonneg
          (eval_diagramSchurPoly_real_nonneg _ fun _ => norm_nonneg _)
          (eval_diagramSchurPoly_real_nonneg _ fun _ => norm_nonneg _))
        (pow_nonneg (norm_nonneg z) _)
    · have htsum : (fun d : ℕ => ∑' g : {f : Fin n → ℕ // Antitone f ∧ ∑ i : Fin n, f i = d},
          (maj ∘ (coweightSigmaEquiv n).symm) ⟨d, g⟩) =
          fun d : ℕ =>
            MvPolynomial.aeval (fun p : Fin n × Fin m => ‖α p.1‖ * ‖β p.2‖)
              (MvPolynomial.hsymm (Fin n × Fin m) ℝ d) * ‖z‖ ^ d :=
        funext fun d => (hmaj_fiber d).tsum_eq
      rwa [htsum]
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle
    ((coweightSigmaEquiv n).symm.summable_iff.mp hmaj_sigma)

/-- Ungraded summability of the dominant coweight Schur-Cauchy series over
`{λ : Fin n → ℕ // Antitone λ}` whenever $\|\alpha_i \beta_j z\| < 1$. -/
theorem summable_coweight_schur_cauchy {n m : ℕ} {α : Fin n → ℂ} {β : Fin m → ℂ} {z : ℂ}
    (h : ∀ (i : Fin n) (j : Fin m), ‖α i * β j * z‖ < 1) :
    Summable fun f : {f : Fin n → ℕ // Antitone f} =>
      coweightSchurComplex f.1 α * coweightSchurComplex f.1 β * z ^ (∑ i : Fin n, f.1 i) :=
  (summable_norm_coweight_schur_cauchy h).of_norm

/-- Ungraded analytic complex Schur-Cauchy theorem over dominant polynomial coweights
`{λ : Fin n → ℕ // Antitone λ}`: for $\|\alpha_i \beta_j z\| < 1$, the unconditional net sum
$\sum_\lambda s_\lambda(\alpha) s_\lambda(\beta) z^{|\lambda|}$ equals `localRankinEuler α β z`. -/
theorem hasSum_coweight_schur_cauchy {n m : ℕ} {α : Fin n → ℂ} {β : Fin m → ℂ} {z : ℂ}
    (h : ∀ (i : Fin n) (j : Fin m), ‖α i * β j * z‖ < 1) :
    HasSum
      (fun f : {f : Fin n → ℕ // Antitone f} =>
        coweightSchurComplex f.1 α * coweightSchurComplex f.1 β * z ^ (∑ i : Fin n, f.1 i))
      (localRankinEuler α β z) := by
  refine (coweightSigmaEquiv n).symm.hasSum_iff.mp ?_
  refine HasSum.sigma_of_hasSum (hasSum_graded_schur_cauchy h) ?_
    ((coweightSigmaEquiv n).symm.summable_iff.mpr (summable_coweight_schur_cauchy h))
  intro d
  have hfiber := (sum_coweightSchurComplex_mul_eq_sum_partition α β d).mul_right (z ^ d)
  convert hfiber using 1
  ext g
  simp only [Function.comp_apply, coweightSigmaEquiv, Equiv.coe_fn_symm_mk, g.2.2]

/-- `tsum` form of the ungraded analytic complex Schur-Cauchy theorem over dominant coweights. -/
theorem tsum_coweight_schur_cauchy {n m : ℕ} {α : Fin n → ℂ} {β : Fin m → ℂ} {z : ℂ}
    (h : ∀ (i : Fin n) (j : Fin m), ‖α i * β j * z‖ < 1) :
    ∑' f : {f : Fin n → ℕ // Antitone f},
      coweightSchurComplex f.1 α * coweightSchurComplex f.1 β * z ^ (∑ i : Fin n, f.1 i) =
      localRankinEuler α β z :=
  (hasSum_coweight_schur_cauchy h).tsum_eq

/-- Equal-rank $\mathrm{GL}_n \times \mathrm{GL}_n$ ungraded analytic Schur-Cauchy identity. -/
theorem hasSum_coweight_schur_cauchy_self_rank {n : ℕ} {α β : Fin n → ℂ} {z : ℂ}
    (h : ∀ i j : Fin n, ‖α i * β j * z‖ < 1) :
    HasSum
      (fun f : {f : Fin n → ℕ // Antitone f} =>
        coweightSchurComplex f.1 α * coweightSchurComplex f.1 β * z ^ (∑ i : Fin n, f.1 i))
      (localRankinEuler α β z) :=
  hasSum_coweight_schur_cauchy h

/-- Co-rank-one JPSS $\mathrm{GL}_n \times \mathrm{GL}_{n-1}$ ungraded analytic Schur-Cauchy
identity. -/
theorem hasSum_coweight_schur_cauchy_jpss_rank {n : ℕ} {α : Fin n → ℂ} {β : Fin (n - 1) → ℂ}
    {z : ℂ} (h : ∀ (i : Fin n) (j : Fin (n - 1)), ‖α i * β j * z‖ < 1) :
    HasSum
      (fun f : {f : Fin n → ℕ // Antitone f} =>
        coweightSchurComplex f.1 α * coweightSchurComplex f.1 β * z ^ (∑ i : Fin n, f.1 i))
      (localRankinEuler α β z) :=
  hasSum_coweight_schur_cauchy h

/-- Ungraded analytic Schur-Cauchy theorem indexed by
$\Sigma d : \mathbb{N},\; d.\mathrm{Partition}$. -/
theorem hasSum_sigma_partition_schur_cauchy {n m : ℕ} {α : Fin n → ℂ} {β : Fin m → ℂ} {z : ℂ}
    (h : ∀ (i : Fin n) (j : Fin m), ‖α i * β j * z‖ < 1) :
    HasSum
      (fun p : Σ d : ℕ, d.Partition =>
        MvPolynomial.aeval α (TauCeti.schurPoly (Fin n) ℂ p.2) *
          MvPolynomial.aeval β (TauCeti.schurPoly (Fin m) ℂ p.2) * z ^ p.1)
      (localRankinEuler α β z) := by
  have hmaj : Summable fun p : Σ d : ℕ, d.Partition =>
      MvPolynomial.aeval (fun i : Fin n => ‖α i‖) (TauCeti.schurPoly (Fin n) ℝ p.2) *
        MvPolynomial.aeval (fun j : Fin m => ‖β j‖) (TauCeti.schurPoly (Fin m) ℝ p.2) *
        ‖z‖ ^ p.1 := by
    refine (summable_sigma_of_nonneg ?_).mpr ⟨fun _ => (hasSum_fintype _).summable, ?_⟩
    · rintro ⟨d, μ⟩
      rw [TauCeti.schurPoly_eq_rename, TauCeti.schurPoly_eq_rename,
        TauCeti.rename_diagramSchurPoly, TauCeti.rename_diagramSchurPoly,
        MvPolynomial.aeval_eq_eval, MvPolynomial.aeval_eq_eval]
      exact mul_nonneg
        (mul_nonneg
          (eval_diagramSchurPoly_real_nonneg _ fun _ => norm_nonneg _)
          (eval_diagramSchurPoly_real_nonneg _ fun _ => norm_nonneg _))
        (pow_nonneg (norm_nonneg z) _)
    · have heq : (fun d : ℕ => ∑' μ : d.Partition,
          MvPolynomial.aeval (fun i : Fin n => ‖α i‖) (TauCeti.schurPoly (Fin n) ℝ μ) *
            MvPolynomial.aeval (fun j : Fin m => ‖β j‖) (TauCeti.schurPoly (Fin m) ℝ μ) *
            ‖z‖ ^ d) =
          fun d : ℕ =>
            MvPolynomial.aeval (fun q : Fin n × Fin m => ‖α q.1 * β q.2 * z‖)
              (MvPolynomial.hsymm (Fin n × Fin m) ℝ d) := by
        ext d
        rw [tsum_fintype, ← Finset.sum_mul, TauCeti.sum_aeval_schurPoly_mul_aeval_schurPoly,
          aeval_hsymm_mul_pow_eq]
        congr 1
        ext q
        simp
      rw [heq]
      refine (hasSum_aeval_hsymm_real_of_abs_lt_one fun q => ?_).summable
      rw [abs_of_nonneg (norm_nonneg _)]
      exact h q.1 q.2
  have hsum : Summable fun p : Σ d : ℕ, d.Partition =>
      MvPolynomial.aeval α (TauCeti.schurPoly (Fin n) ℂ p.2) *
        MvPolynomial.aeval β (TauCeti.schurPoly (Fin m) ℂ p.2) * z ^ p.1 := by
    refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_ hmaj)
    rintro ⟨d, μ⟩
    rw [norm_mul, norm_mul, norm_pow,
      TauCeti.schurPoly_eq_rename, TauCeti.schurPoly_eq_rename,
      TauCeti.schurPoly_eq_rename, TauCeti.schurPoly_eq_rename,
      TauCeti.rename_diagramSchurPoly, TauCeti.rename_diagramSchurPoly,
      TauCeti.rename_diagramSchurPoly, TauCeti.rename_diagramSchurPoly,
      MvPolynomial.aeval_eq_eval, MvPolynomial.aeval_eq_eval,
      MvPolynomial.aeval_eq_eval, MvPolynomial.aeval_eq_eval]
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (norm_nonneg z) _)
    refine mul_le_mul ?_ ?_ (norm_nonneg _)
      (eval_diagramSchurPoly_real_nonneg _ fun _ => norm_nonneg _)
    · rw [TauCeti.eval_diagramSchurPoly, TauCeti.eval_diagramSchurPoly]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun T _ => ?_)
      simp [norm_prod]
    · rw [TauCeti.eval_diagramSchurPoly, TauCeti.eval_diagramSchurPoly]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun T _ => ?_)
      simp [norm_prod]
  refine HasSum.sigma_of_hasSum (hasSum_graded_schur_cauchy h) ?_ hsum
  intro d
  rw [Finset.sum_mul]
  exact hasSum_fintype _

end AnalyticSchurCauchy

/-! ### Automorphic spectral regimes and contragredient self-dual positivity -/

section SpectralRegimesAndPositivity

/-- Under tempered Satake parameters $\|\alpha_i\| = \|\beta_j\| = 1$ and $q \ge 2$, each local root
product has norm $q^{-\mathrm{Re}(s)}$. -/
theorem norm_satake_prod_tempered_eq {n m q : ℕ} (hq : 2 ≤ q) {α : Fin n → ℂ} {β : Fin m → ℂ}
    (hα : ∀ i : Fin n, ‖α i‖ = 1) (hβ : ∀ j : Fin m, ‖β j‖ = 1) (s : ℂ) (i : Fin n)
    (j : Fin m) :
    ‖α i * β j * (q : ℂ) ^ (-s)‖ = (q : ℝ) ^ (-s.re) := by
  have hqpos : 0 < q := by omega
  rw [norm_mul, norm_mul, hα i, hβ j, one_mul, one_mul,
    Complex.norm_natCast_cpow_of_pos hqpos (-s), Complex.neg_re]

/-- Strict spectral contraction $\|\alpha_i \beta_j q^{-s}\| < 1$ on $\mathrm{Re}(s) > 0$ in the
tempered Ramanujan regime. -/
theorem norm_satake_prod_tempered_lt_one {n m q : ℕ} (hq : 2 ≤ q) {α : Fin n → ℂ}
    {β : Fin m → ℂ} (hα : ∀ i : Fin n, ‖α i‖ = 1) (hβ : ∀ j : Fin m, ‖β j‖ = 1) {s : ℂ}
    (hs : 0 < s.re) (i : Fin n) (j : Fin m) :
    ‖α i * β j * (q : ℂ) ^ (-s)‖ < 1 := by
  rw [norm_satake_prod_tempered_eq hq hα hβ s i j]
  have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
  exact Real.rpow_lt_one_of_one_lt_of_neg hq1 (neg_lt_zero.mpr hs)

/-- Non-vanishing of `localRankinLFactor` on $\mathrm{Re}(s) > 0$ in the tempered regime. -/
theorem localRankinLFactor_ne_zero_of_tempered {n m q : ℕ} (hq : 2 ≤ q) {α : Fin n → ℂ}
    {β : Fin m → ℂ} (hα : ∀ i : Fin n, ‖α i‖ = 1) (hβ : ∀ j : Fin m, ‖β j‖ = 1) {s : ℂ}
    (hs : 0 < s.re) :
    localRankinLFactor q α β s ≠ 0 :=
  localRankinEuler_ne_zero_of_norm_lt_one (norm_satake_prod_tempered_lt_one hq hα hβ hs)

/-- Ungraded summability of the coweight series on $\mathrm{Re}(s) > 0$ in the tempered regime. -/
theorem summable_coweight_localRankinLFactor_of_tempered {n m q : ℕ} (hq : 2 ≤ q)
    {α : Fin n → ℂ} {β : Fin m → ℂ} (hα : ∀ i : Fin n, ‖α i‖ = 1)
    (hβ : ∀ j : Fin m, ‖β j‖ = 1) {s : ℂ} (hs : 0 < s.re) :
    Summable fun f : {f : Fin n → ℕ // Antitone f} =>
      coweightSchurComplex f.1 α * coweightSchurComplex f.1 β *
        ((q : ℂ) ^ (-s)) ^ (∑ i : Fin n, f.1 i) :=
  summable_coweight_schur_cauchy (norm_satake_prod_tempered_lt_one hq hα hβ hs)

/-- Ungraded `HasSum` identity for `localRankinLFactor` on $\mathrm{Re}(s) > 0$ in the tempered
regime. -/
theorem hasSum_coweight_localRankinLFactor_of_tempered {n m q : ℕ} (hq : 2 ≤ q)
    {α : Fin n → ℂ} {β : Fin m → ℂ} (hα : ∀ i : Fin n, ‖α i‖ = 1)
    (hβ : ∀ j : Fin m, ‖β j‖ = 1) {s : ℂ} (hs : 0 < s.re) :
    HasSum
      (fun f : {f : Fin n → ℕ // Antitone f} =>
        coweightSchurComplex f.1 α * coweightSchurComplex f.1 β *
          ((q : ℂ) ^ (-s)) ^ (∑ i : Fin n, f.1 i))
      (localRankinLFactor q α β s) :=
  hasSum_coweight_schur_cauchy (norm_satake_prod_tempered_lt_one hq hα hβ hs)

/-- Strict spectral contraction $\|\alpha_i \beta_j q^{-s}\| < 1$ on $\mathrm{Re}(s) \ge 1$ under
the Jacquet-Shalika unitary bounds $\|\alpha_i\| < q^{1/2}$ and $\|\beta_j\| < q^{1/2}$. -/
theorem norm_satake_prod_jacquetShalika_lt_one {n m q : ℕ} (hq : 2 ≤ q) {α : Fin n → ℂ}
    {β : Fin m → ℂ} (hα : ∀ i : Fin n, ‖α i‖ < Real.sqrt q)
    (hβ : ∀ j : Fin m, ‖β j‖ < Real.sqrt q) {s : ℂ} (hs : 1 ≤ s.re) (i : Fin n) (j : Fin m) :
    ‖α i * β j * (q : ℂ) ^ (-s)‖ < 1 := by
  have hqpos : 0 < q := by omega
  have hqr_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hqpos
  have hqr_ge_one : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 1 ≤ q)
  rw [norm_mul, norm_mul, Complex.norm_natCast_cpow_of_pos hqpos (-s), Complex.neg_re]
  have hprod : ‖α i‖ * ‖β j‖ < (q : ℝ) := by
    calc
      ‖α i‖ * ‖β j‖ ≤ ‖α i‖ * Real.sqrt q :=
        mul_le_mul_of_nonneg_left (hβ j).le (norm_nonneg _)
      _ < Real.sqrt q * Real.sqrt q :=
        mul_lt_mul_of_pos_right (hα i) (Real.sqrt_pos.mpr hqr_pos)
      _ = (q : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg q)
  have hpow_pos : 0 < (q : ℝ) ^ (-s.re) := Real.rpow_pos_of_pos hqr_pos (-s.re)
  have hpow_le : (q : ℝ) ^ (-s.re) ≤ (q : ℝ)⁻¹ := by
    rw [← Real.rpow_neg_one (q : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le hqr_ge_one (neg_le_neg hs)
  calc
    ‖α i‖ * ‖β j‖ * (q : ℝ) ^ (-s.re) < (q : ℝ) * (q : ℝ) ^ (-s.re) :=
      mul_lt_mul_of_pos_right hprod hpow_pos
    _ ≤ (q : ℝ) * (q : ℝ)⁻¹ :=
      mul_le_mul_of_nonneg_left hpow_le (Nat.cast_nonneg q)
    _ = 1 := mul_inv_cancel₀ (ne_of_gt hqr_pos)

/-- Non-vanishing of `localRankinLFactor` on $\mathrm{Re}(s) \ge 1$ under Jacquet-Shalika bounds.
-/
theorem localRankinLFactor_ne_zero_of_jacquetShalika {n m q : ℕ} (hq : 2 ≤ q) {α : Fin n → ℂ}
    {β : Fin m → ℂ} (hα : ∀ i : Fin n, ‖α i‖ < Real.sqrt q)
    (hβ : ∀ j : Fin m, ‖β j‖ < Real.sqrt q) {s : ℂ} (hs : 1 ≤ s.re) :
    localRankinLFactor q α β s ≠ 0 :=
  localRankinEuler_ne_zero_of_norm_lt_one (norm_satake_prod_jacquetShalika_lt_one hq hα hβ hs)

/-- Ungraded summability of the coweight series on $\mathrm{Re}(s) \ge 1$ under Jacquet-Shalika
bounds. -/
theorem summable_coweight_localRankinLFactor_of_jacquetShalika {n m q : ℕ} (hq : 2 ≤ q)
    {α : Fin n → ℂ} {β : Fin m → ℂ} (hα : ∀ i : Fin n, ‖α i‖ < Real.sqrt q)
    (hβ : ∀ j : Fin m, ‖β j‖ < Real.sqrt q) {s : ℂ} (hs : 1 ≤ s.re) :
    Summable fun f : {f : Fin n → ℕ // Antitone f} =>
      coweightSchurComplex f.1 α * coweightSchurComplex f.1 β *
        ((q : ℂ) ^ (-s)) ^ (∑ i : Fin n, f.1 i) :=
  summable_coweight_schur_cauchy (norm_satake_prod_jacquetShalika_lt_one hq hα hβ hs)

/-- Ungraded `HasSum` identity for `localRankinLFactor` on $\mathrm{Re}(s) \ge 1$ under
Jacquet-Shalika bounds. -/
theorem hasSum_coweight_localRankinLFactor_of_jacquetShalika {n m q : ℕ} (hq : 2 ≤ q)
    {α : Fin n → ℂ} {β : Fin m → ℂ} (hα : ∀ i : Fin n, ‖α i‖ < Real.sqrt q)
    (hβ : ∀ j : Fin m, ‖β j‖ < Real.sqrt q) {s : ℂ} (hs : 1 ≤ s.re) :
    HasSum
      (fun f : {f : Fin n → ℕ // Antitone f} =>
        coweightSchurComplex f.1 α * coweightSchurComplex f.1 β *
          ((q : ℂ) ^ (-s)) ^ (∑ i : Fin n, f.1 i))
      (localRankinLFactor q α β s) :=
  hasSum_coweight_schur_cauchy (norm_satake_prod_jacquetShalika_lt_one hq hα hβ hs)

/-- Each contragredient self-dual coweight summand at real $x \in \mathbb{R}$ equals
$((‖s_\mu(\alpha)‖^2 x^{|\mu|} : \mathbb{R}) : \mathbb{C})$. -/
theorem coweightSchurComplex_mul_star_ofReal {n : ℕ} (μ : Fin n → ℕ) (α : Fin n → ℂ) (x : ℝ) :
    coweightSchurComplex μ α * coweightSchurComplex μ (star α) * (x : ℂ) ^ (∑ i : Fin n, μ i) =
      ((‖coweightSchurComplex μ α‖ ^ 2 * x ^ (∑ i : Fin n, μ i) : ℝ) : ℂ) := by
  rw [coweightSchurComplex_star, Complex.star_def, Complex.mul_conj']
  push_cast
  rfl

private theorem norm_self_dual_lt_one {n : ℕ} {α : Fin n → ℂ} {x : ℝ} (hx0 : 0 ≤ x)
    (hx : ∀ i j : Fin n, ‖α i‖ * ‖α j‖ * x < 1) (i j : Fin n) :
    ‖α i * (star α) j * (x : ℂ)‖ < 1 := by
  rw [norm_mul, norm_mul, Pi.star_apply, norm_star, Complex.norm_real, Real.norm_of_nonneg hx0]
  exact hx i j

/-- Reality of `localRankinEuler α (star α) x` for real $x \ge 0$ with $\|\alpha_i\| \|\alpha_j\| x
< 1$. -/
theorem im_localRankinEuler_star_eq_zero {n : ℕ} {α : Fin n → ℂ} {x : ℝ} (hx0 : 0 ≤ x)
    (hx : ∀ i j : Fin n, ‖α i‖ * ‖α j‖ * x < 1) :
    (localRankinEuler α (star α) (x : ℂ)).im = 0 := by
  have him := Complex.imCLM.hasSum (hasSum_coweight_schur_cauchy (norm_self_dual_lt_one hx0 hx))
  have hzero_fun :
      (fun f : {f : Fin n → ℕ // Antitone f} =>
          Complex.imCLM
            (coweightSchurComplex f.1 α * coweightSchurComplex f.1 (star α) *
              (x : ℂ) ^ (∑ i : Fin n, f.1 i))) =
        fun _ => (0 : ℝ) := by
    ext f
    rw [Complex.imCLM_apply, coweightSchurComplex_mul_star_ofReal, Complex.ofReal_im]
  rw [hzero_fun] at him
  exact him.unique hasSum_zero

/-- Real `HasSum` expansion of `(localRankinEuler α (star α) x).re` into non-negative squares
$\|s_\lambda(\alpha)\|^2 x^{|\lambda|}$. -/
theorem hasSum_re_localRankinEuler_star {n : ℕ} {α : Fin n → ℂ} {x : ℝ} (hx0 : 0 ≤ x)
    (hx : ∀ i j : Fin n, ‖α i‖ * ‖α j‖ * x < 1) :
    HasSum
      (fun f : {f : Fin n → ℕ // Antitone f} =>
        ‖coweightSchurComplex f.1 α‖ ^ 2 * x ^ (∑ i : Fin n, f.1 i))
      (localRankinEuler α (star α) (x : ℂ)).re := by
  have hre := Complex.reCLM.hasSum (hasSum_coweight_schur_cauchy (norm_self_dual_lt_one hx0 hx))
  have hfun :
      (fun f : {f : Fin n → ℕ // Antitone f} =>
          Complex.reCLM
            (coweightSchurComplex f.1 α * coweightSchurComplex f.1 (star α) *
              (x : ℂ) ^ (∑ i : Fin n, f.1 i))) =
        fun f => ‖coweightSchurComplex f.1 α‖ ^ 2 * x ^ (∑ i : Fin n, f.1 i) := by
    ext f
    rw [Complex.reCLM_apply, coweightSchurComplex_mul_star_ofReal, Complex.ofReal_re]
  rw [hfun] at hre
  exact hre

/-- Contragredient self-dual lower bound $\mathrm{Re}\,L_{\mathrm{Euler}}(\alpha, \overline{\alpha};
x) \ge 1$ for real $x \ge 0$ with $\|\alpha_i\| \|\alpha_j\| x < 1$. -/
theorem one_le_re_localRankinEuler_star {n : ℕ} {α : Fin n → ℂ} {x : ℝ} (hx0 : 0 ≤ x)
    (hx : ∀ i j : Fin n, ‖α i‖ * ‖α j‖ * x < 1) :
    1 ≤ (localRankinEuler α (star α) (x : ℂ)).re := by
  have hre := hasSum_re_localRankinEuler_star hx0 hx
  let f₀ : {f : Fin n → ℕ // Antitone f} := ⟨0, antitone_const⟩
  have hf₀ : ‖coweightSchurComplex f₀.1 α‖ ^ 2 * x ^ (∑ i : Fin n, f₀.1 i) = 1 := by simp [f₀]
  rw [← hf₀, ← hre.tsum_eq]
  exact hre.summable.le_tsum f₀ fun _ _ => mul_nonneg (sq_nonneg _) (pow_nonneg hx0 _)

/-- Strict positivity $\mathrm{Re}\,L_{\mathrm{Euler}}(\alpha, \overline{\alpha}; x) > 0$ for real
$x \ge 0$ with $\|\alpha_i\| \|\alpha_j\| x < 1$. -/
theorem re_localRankinEuler_star_pos {n : ℕ} {α : Fin n → ℂ} {x : ℝ} (hx0 : 0 ≤ x)
    (hx : ∀ i j : Fin n, ‖α i‖ * ‖α j‖ * x < 1) :
    0 < (localRankinEuler α (star α) (x : ℂ)).re :=
  lt_of_lt_of_le zero_lt_one (one_le_re_localRankinEuler_star hx0 hx)

private theorem natCast_cpow_neg_ofReal (q : ℕ) (σ : ℝ) :
    (q : ℂ) ^ (-(σ : ℂ)) = (((q : ℝ) ^ (-σ) : ℝ) : ℂ) := by
  have hcast : (-(σ : ℂ)) = ((-σ : ℝ) : ℂ) := by
    push_cast
    rfl
  have hq : (q : ℂ) = ((q : ℝ) : ℂ) := by norm_cast
  rw [hcast, hq, ← Complex.ofReal_cpow (Nat.cast_nonneg q) (-σ)]

/-- Under Jacquet-Shalika bounds, `localRankinLFactor q α (star α) σ` is real for real $\sigma \ge
1$. -/
theorem im_localRankinLFactor_star_eq_zero_of_jacquetShalika {n q : ℕ} (hq : 2 ≤ q)
    {α : Fin n → ℂ} (hα : ∀ i : Fin n, ‖α i‖ < Real.sqrt q) {σ : ℝ} (hσ : 1 ≤ σ) :
    (localRankinLFactor q α (star α) (σ : ℂ)).im = 0 := by
  rw [localRankinLFactor, natCast_cpow_neg_ofReal]
  refine im_localRankinEuler_star_eq_zero (Real.rpow_nonneg (Nat.cast_nonneg q) (-σ)) fun i j => ?_
  have hjs := norm_satake_prod_jacquetShalika_lt_one hq hα hα
    (s := (σ : ℂ)) (by simpa using hσ) i j
  rwa [norm_mul, norm_mul,
    Complex.norm_natCast_cpow_of_pos (by omega) (-(σ : ℂ)), Complex.neg_re, Complex.ofReal_re]
    at hjs

/-- Under Jacquet-Shalika bounds, $\mathrm{Re}\,L(\sigma, \pi_v \times \widetilde{\pi}_v) \ge 1$ for
every real $\sigma \ge 1$. -/
theorem one_le_re_localRankinLFactor_star_of_jacquetShalika {n q : ℕ} (hq : 2 ≤ q)
    {α : Fin n → ℂ} (hα : ∀ i : Fin n, ‖α i‖ < Real.sqrt q) {σ : ℝ} (hσ : 1 ≤ σ) :
    1 ≤ (localRankinLFactor q α (star α) (σ : ℂ)).re := by
  rw [localRankinLFactor, natCast_cpow_neg_ofReal]
  refine one_le_re_localRankinEuler_star (Real.rpow_nonneg (Nat.cast_nonneg q) (-σ)) fun i j => ?_
  have hjs := norm_satake_prod_jacquetShalika_lt_one hq hα hα
    (s := (σ : ℂ)) (by simpa using hσ) i j
  rwa [norm_mul, norm_mul,
    Complex.norm_natCast_cpow_of_pos (by omega) (-(σ : ℂ)), Complex.neg_re, Complex.ofReal_re]
    at hjs

end SpectralRegimesAndPositivity

/-! ### Boundary-pole divergence sharpness and concrete low-rank evaluations -/

section BoundarySharpnessAndWitnesses

/-- Single-row dominant coweight $(d, 0, \dots, 0) : \mathrm{Fin}\,n \to \mathbb{N}$. -/
def singleRowCoweight {n : ℕ} (d : ℕ) : Fin n → ℕ :=
  fun i => if (i : ℕ) = 0 then d else 0

/-- First coordinate of `singleRowCoweight d` equals $d$ for $n \ge 1$. -/
@[simp]
theorem singleRowCoweight_zero {n : ℕ} [NeZero n] (d : ℕ) :
    singleRowCoweight (n := n) d 0 = d := by
  simp [singleRowCoweight]

/-- Higher coordinates $i \neq 0$ of `singleRowCoweight d` vanish. -/
theorem singleRowCoweight_of_ne_zero {n : ℕ} [NeZero n] (d : ℕ) {i : Fin n} (hi : i ≠ 0) :
    singleRowCoweight d i = 0 := by
  have hval : (i : ℕ) ≠ 0 := fun h => hi (Fin.ext h)
  simp [singleRowCoweight, hval]

/-- Every `singleRowCoweight d` is antitone. -/
theorem antitone_singleRowCoweight {n : ℕ} (d : ℕ) :
    Antitone (singleRowCoweight (n := n) d) := by
  intro i j hij
  by_cases hj : (j : ℕ) = 0
  · have hi : (i : ℕ) = 0 := Nat.eq_zero_of_le_zero (hj ▸ hij)
    simp [singleRowCoweight, hi, hj]
  · simp [singleRowCoweight, hj]

/-- Total degree $\sum_i (d, 0, \dots, 0)_i = d$ for $n \ge 1$. -/
@[scoped simp]
theorem sum_singleRowCoweight {n : ℕ} [NeZero n] (d : ℕ) :
    ∑ i : Fin n, singleRowCoweight d i = d := by
  rw [Finset.sum_eq_single (0 : Fin n)]
  · exact singleRowCoweight_zero d
  · exact fun i _ hi => singleRowCoweight_of_ne_zero d hi
  · exact fun h0 => absurd (Finset.mem_univ (0 : Fin n)) h0

private theorem colLen_coweightDiagram_singleRowCoweight_le_one {n : ℕ} (d : ℕ) :
    (coweightDiagram (singleRowCoweight (n := n) d)).colLen 0 ≤ 1 := by
  rw [coweightDiagram_of_antitone _ (antitone_singleRowCoweight d)]
  by_contra hlt
  have hmem : ((1, 0) : ℕ × ℕ) ∈
      YoungDiagram.ofRowLensFin (singleRowCoweight (n := n) d) (antitone_singleRowCoweight d) :=
    YoungDiagram.mem_iff_lt_colLen.mpr (Nat.lt_of_not_le hlt)
  have hpos := YoungDiagram.mem_iff_lt_rowLen.mp hmem
  by_cases h1 : 1 < n
  · have hr := YoungDiagram.rowLen_ofRowLensFin (singleRowCoweight (n := n) d)
      (antitone_singleRowCoweight d) ⟨1, h1⟩
    simp only [singleRowCoweight, Nat.one_ne_zero, ↓reduceIte] at hr
    omega
  · have hr := YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le (singleRowCoweight (n := n) d)
      (antitone_singleRowCoweight d) (Nat.le_of_not_lt h1)
    omega

/-- On `singleRowCoweight d`, `coweightSchurComplex` coincides with $h_d(\gamma)$. -/
theorem coweightSchurComplex_singleRowCoweight_eq_hsymm {n m : ℕ} [NeZero n] (d : ℕ)
    (γ : Fin m → ℂ) :
    coweightSchurComplex (singleRowCoweight (n := n) d) γ =
      MvPolynomial.eval γ (MvPolynomial.hsymm (Fin m) ℂ d) := by
  rw [coweightSchurComplex,
    TauCeti.diagramSchurPoly_eq_hsymm_of_colLen_le_one
      (colLen_coweightDiagram_singleRowCoweight_le_one d),
    card_coweightDiagram_of_antitone (antitone_singleRowCoweight d),
    sum_singleRowCoweight]

/-- If $\gamma_0 = 1$ and every coordinate $\gamma_j$ is a non-negative real number in $\mathbb{C}$,
then $s_{(d, 0, \dots, 0)}(\gamma)$ is real and at least $1$. -/
theorem one_le_re_coweightSchurComplex_singleRowCoweight {n m : ℕ} [NeZero n] [NeZero m] (d : ℕ)
    {γ : Fin m → ℂ} (hγ0 : γ 0 = 1) (hγ_re : ∀ j : Fin m, 0 ≤ (γ j).re)
    (hγ_im : ∀ j : Fin m, (γ j).im = 0) :
    1 ≤ (coweightSchurComplex (singleRowCoweight (n := n) d) γ).re ∧
      (coweightSchurComplex (singleRowCoweight (n := n) d) γ).im = 0 := by
  have hcast : γ = fun j : Fin m => (((γ j).re : ℝ) : ℂ) :=
    funext fun j => Complex.ext rfl (hγ_im j)
  rw [coweightSchurComplex_singleRowCoweight_eq_hsymm, hcast, TauCeti.hsymm_eq_sum_piAntidiag,
    map_sum]
  have hreal_sum :
      (∑ κ ∈ Finset.piAntidiag (Finset.univ : Finset (Fin m)) d,
          MvPolynomial.eval (fun j : Fin m => (((γ j).re : ℝ) : ℂ))
            (∏ j : Fin m, (MvPolynomial.X j : MvPolynomial (Fin m) ℂ) ^ κ j)) =
        ((∑ κ ∈ Finset.piAntidiag (Finset.univ : Finset (Fin m)) d,
            ∏ j : Fin m, (γ j).re ^ κ j : ℝ) : ℂ) := by
    push_cast
    exact Finset.sum_congr rfl fun κ _ => by simp
  rw [hreal_sum, Complex.ofReal_re, Complex.ofReal_im]
  refine ⟨?_, rfl⟩
  have hmem : singleRowCoweight (n := m) d ∈ Finset.piAntidiag (Finset.univ : Finset (Fin m)) d :=
    Finset.mem_piAntidiag.mpr ⟨sum_singleRowCoweight d, fun j _ => Finset.mem_univ j⟩
  have hval : ∏ j : Fin m, (γ j).re ^ singleRowCoweight (n := m) d j = 1 := by
    rw [Finset.prod_eq_single (0 : Fin m)]
    · rw [singleRowCoweight_zero, hγ0, Complex.one_re, one_pow]
    · intro j _ hj
      rw [singleRowCoweight_of_ne_zero d hj, pow_zero]
    · exact fun h0 => absurd (Finset.mem_univ (0 : Fin m)) h0
  rw [← hval]
  exact Finset.single_le_sum (f := fun κ : Fin m → ℕ => ∏ j : Fin m, (γ j).re ^ κ j)
    (fun κ _ => Finset.prod_nonneg fun j _ => pow_nonneg (hγ_re j) (κ j)) hmem

/-- Sharpness of $\|\alpha_i \beta_j z\| < 1$: at $\alpha_0 = 1$, $\beta_0 = 1$, $z = 1$ with
non-negative real Satake coordinates ($n, m \ge 1$), the ungraded coweight series diverges. -/
theorem not_summable_coweight_of_boundary_pole {n m : ℕ} [NeZero n] [NeZero m]
    {α : Fin n → ℂ} {β : Fin m → ℂ} (hα0 : α 0 = 1) (hβ0 : β 0 = 1)
    (hα_re : ∀ i : Fin n, 0 ≤ (α i).re) (hα_im : ∀ i : Fin n, (α i).im = 0)
    (hβ_re : ∀ j : Fin m, 0 ≤ (β j).re) (hβ_im : ∀ j : Fin m, (β j).im = 0) :
    ¬Summable fun f : {f : Fin n → ℕ // Antitone f} =>
      coweightSchurComplex f.1 α * coweightSchurComplex f.1 β * (1 : ℂ) ^ (∑ i : Fin n, f.1 i) := by
  intro hsum
  let emb : ℕ → {f : Fin n → ℕ // Antitone f} := fun d =>
    ⟨singleRowCoweight d, antitone_singleRowCoweight d⟩
  have hinj : Function.Injective emb := fun d₁ d₂ h => by
    simpa [emb] using congrFun (congrArg Subtype.val h) (0 : Fin n)
  have htend := (hsum.comp_injective hinj).tendsto_atTop_zero
  have hge_one : ∀ d : ℕ,
      1 ≤ ‖coweightSchurComplex (emb d).1 α * coweightSchurComplex (emb d).1 β *
        (1 : ℂ) ^ (∑ i : Fin n, (emb d).1 i)‖ := fun d => by
    obtain ⟨h1α, _⟩ := one_le_re_coweightSchurComplex_singleRowCoweight (n := n) d hα0 hα_re hα_im
    obtain ⟨h1β, _⟩ := one_le_re_coweightSchurComplex_singleRowCoweight (n := n) d hβ0 hβ_re hβ_im
    rw [one_pow, mul_one, norm_mul]
    simpa using mul_le_mul (h1α.trans (Complex.re_le_norm _)) (h1β.trans (Complex.re_le_norm _))
      zero_le_one (norm_nonneg _)
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨N, hN⟩ := htend (1 / 2) (by norm_num)
  have hlt := hN N le_rfl
  rw [dist_zero_right, Function.comp_apply] at hlt
  linarith [hge_one N]

/-- Boundary-pole divergence at $s = 0$ for trivial Satake parameters $\alpha = 1$ and $\beta = 1$.
-/
theorem not_summable_coweight_trivial_satake_at_zero {n m : ℕ} [NeZero n] [NeZero m] (q : ℕ) :
    ¬Summable fun f : {f : Fin n → ℕ // Antitone f} =>
      coweightSchurComplex f.1 (fun _ : Fin n => (1 : ℂ)) *
        coweightSchurComplex f.1 (fun _ : Fin m => (1 : ℂ)) *
        ((q : ℂ) ^ (-(0 : ℂ))) ^ (∑ i : Fin n, f.1 i) := by
  simp only [neg_zero, Complex.cpow_zero]
  exact not_summable_coweight_of_boundary_pole rfl rfl
    (fun _ => by simp) (fun _ => by simp) (fun _ => by simp) (fun _ => by simp)

/-- Concrete $\mathrm{GL}_2 \times \mathrm{GL}_2$ evaluation
$L_{\mathrm{Euler}}((i, -i), (i, -i); 1/2) = 16/9$. -/
theorem localRankinEuler_gl2_gl2_I :
    localRankinEuler ![Complex.I, -Complex.I] ![Complex.I, -Complex.I] (1 / 2 : ℂ) =
      (16 / 9 : ℂ) := by
  rw [localRankinEuler, Fin.prod_univ_two, Fin.prod_univ_two, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  norm_num [Complex.ext_iff]

/-- Concrete $\mathrm{GL}_2 \times \mathrm{GL}_2$ evaluation of `localRankinLFactor` at $q = 2$,
$\alpha = \beta = (i, -i)$, and $s = 1$. -/
theorem localRankinLFactor_gl2_gl2_two_one :
    localRankinLFactor 2 ![Complex.I, -Complex.I] ![Complex.I, -Complex.I] 1 = (16 / 9 : ℂ) := by
  rw [localRankinLFactor]
  push_cast
  rw [Complex.cpow_neg_one, ← one_div]
  exact localRankinEuler_gl2_gl2_I

/-- Concrete $\mathrm{GL}_2 \times \mathrm{GL}_2$ characteristic determinant at $\alpha = \beta =
(i, -i)$ and $z = 1/2$. -/
theorem det_one_sub_half_satakeTensorDiag_gl2_gl2 :
    (1 - (1 / 2 : ℂ) • satakeTensorDiag ![Complex.I, -Complex.I] ![Complex.I, -Complex.I]).det =
      (9 / 16 : ℂ) := by
  rw [det_one_sub_smul_satakeTensorDiag, Fin.prod_univ_two, Fin.prod_univ_two, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  norm_num [Complex.ext_iff]

/-- Convergent infinite coweight Schur-Cauchy sum for $\mathrm{GL}_2 \times \mathrm{GL}_2$ at
$\alpha = \beta = (i, -i)$ and $z = 1/2$. -/
theorem hasSum_coweight_gl2_gl2_I :
    HasSum (fun f : {f : Fin 2 → ℕ // Antitone f} =>
      coweightSchurComplex f.1 ![Complex.I, -Complex.I] *
        coweightSchurComplex f.1 ![Complex.I, -Complex.I] *
        (1 / 2 : ℂ) ^ (∑ i : Fin 2, f.1 i)) (16 / 9 : ℂ) := by
  rw [← localRankinEuler_gl2_gl2_I]
  refine hasSum_coweight_schur_cauchy fun i j => ?_
  have hnorm : ∀ k : Fin 2, ‖(![Complex.I, -Complex.I] : Fin 2 → ℂ) k‖ = 1 := fun k => by
    fin_cases k
    · simp
    · simp
  rw [norm_mul, norm_mul, hnorm i, hnorm j]
  norm_num

/-- Concrete JPSS $\mathrm{GL}_3 \times \mathrm{GL}_2$ evaluation
$L_{\mathrm{Euler}}((1, i, -i), (1, -1); 1/2) = 64/75$. -/
theorem localRankinEuler_gl3_gl2_witness :
    localRankinEuler ![1, Complex.I, -Complex.I] ![1, -1] (1 / 2 : ℂ) = (64 / 75 : ℂ) := by
  rw [localRankinEuler, Fin.prod_univ_three, Fin.prod_univ_two, Fin.prod_univ_two,
    Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_fin_one]
  ring_nf
  simp only [Complex.I_sq]
  norm_num

/-- Concrete JPSS $\mathrm{GL}_3 \times \mathrm{GL}_2$ evaluation of `localRankinLFactor` at
$q = 2$, $\alpha = (1, i, -i)$, $\beta = (1, -1)$, and $s = 1$. -/
theorem localRankinLFactor_gl3_gl2_two_one :
    localRankinLFactor 2 ![1, Complex.I, -Complex.I] ![1, -1] 1 = (64 / 75 : ℂ) := by
  rw [localRankinLFactor]
  push_cast
  rw [Complex.cpow_neg_one, ← one_div]
  exact localRankinEuler_gl3_gl2_witness

/-- Concrete JPSS $\mathrm{GL}_3 \times \mathrm{GL}_2$ characteristic determinant at
$\alpha = (1, i, -i)$, $\beta = (1, -1)$, and $z = 1/2$. -/
theorem det_one_sub_half_satakeTensorDiag_gl3_gl2 :
    (1 - (1 / 2 : ℂ) • satakeTensorDiag ![1, Complex.I, -Complex.I] ![1, -1]).det =
      (75 / 64 : ℂ) := by
  rw [det_one_sub_smul_satakeTensorDiag, Fin.prod_univ_three, Fin.prod_univ_two,
    Fin.prod_univ_two, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_fin_one]
  ring_nf
  simp only [Complex.I_sq]
  norm_num

/-- Convergent infinite coweight Schur-Cauchy sum for JPSS $\mathrm{GL}_3 \times \mathrm{GL}_2$ at
$\alpha = (1, i, -i)$, $\beta = (1, -1)$, and $z = 1/2$. -/
theorem hasSum_coweight_gl3_gl2_witness :
    HasSum
      (fun f : {f : Fin 3 → ℕ // Antitone f} =>
        coweightSchurComplex f.1 ![1, Complex.I, -Complex.I] *
          coweightSchurComplex f.1 ![1, -1] *
          (1 / 2 : ℂ) ^ (∑ i : Fin 3, f.1 i))
      (64 / 75 : ℂ) := by
  rw [← localRankinEuler_gl3_gl2_witness]
  refine hasSum_coweight_schur_cauchy fun i j => ?_
  have hi : ‖(![1, Complex.I, -Complex.I] : Fin 3 → ℂ) i‖ = 1 := by
    fin_cases i
    · simp
    · simp
    · simp
  have hj : ‖(![1, -1] : Fin 2 → ℂ) j‖ = 1 := by
    fin_cases j
    · simp
    · simp
  rw [norm_mul, norm_mul, hi, hj]
  norm_num

/-- Standard-representation Schur value $s_{(1, 0)}(1, i) = 1 + i$ on $\mathrm{GL}_2$. -/
theorem coweightSchurComplex_gl2_std :
    coweightSchurComplex ![1, 0] ![1, Complex.I] = 1 + Complex.I := by
  have h10 : (![1, 0] : Fin 2 → ℕ) = singleRowCoweight 1 := by
    ext i
    fin_cases i
    · rfl
    · rfl
  rw [h10, coweightSchurComplex_singleRowCoweight_eq_hsymm, TauCeti.eval_hsymm_fin_two,
    Finset.sum_range_succ, Finset.sum_range_one]
  simp
  ring

/-- Determinant-representation Schur value $s_{(1, 1)}(i, -i) = 1$ on $\mathrm{GL}_2$. -/
theorem coweightSchurComplex_gl2_det :
    coweightSchurComplex ![1, 1] ![Complex.I, -Complex.I] = 1 := by
  have h11 : (![1, 1] : Fin 2 → ℕ) = fun i : Fin 2 => (0 : Fin 2 → ℕ) i + 1 := by
    ext i
    fin_cases i
    · rfl
    · rfl
  have hshift := coweightSchurComplex_add_const (μ := (0 : Fin 2 → ℕ)) antitone_const 1
    ![Complex.I, -Complex.I]
  rw [h11, hshift, coweightSchurComplex_zero, Fin.prod_univ_two]
  simp

/-- JPSS rank-truncation witness: the three-row determinant coweight $(1, 1, 1)$ of $\mathrm{GL}_3$
evaluates to $0$ on $\mathrm{GL}_2$ because its Young diagram has $3 > 2$ rows. -/
theorem coweightSchurComplex_gl3_gl2_vanish (β : Fin 2 → ℂ) :
    coweightSchurComplex ![1, 1, 1] β = 0 := by
  have h111 : (![1, 1, 1] : Fin 3 → ℕ) = fun _ => 1 := by
    ext i
    fin_cases i
    · rfl
    · rfl
    · rfl
  have hanti : Antitone (![1, 1, 1] : Fin 3 → ℕ) := h111 ▸ antitone_const
  rw [coweightSchurComplex_of_antitone hanti]
  have hlt : 2 < (YoungDiagram.ofRowLensFin ![1, 1, 1] hanti).colLen 0 := by
    rw [← YoungDiagram.mem_iff_lt_colLen, YoungDiagram.mem_iff_lt_rowLen]
    have hr : (YoungDiagram.ofRowLensFin (![1, 1, 1] : Fin 3 → ℕ) hanti).rowLen (2 : Fin 3) =
        (![1, 1, 1] : Fin 3 → ℕ) 2 :=
      YoungDiagram.rowLen_ofRowLensFin (![1, 1, 1] : Fin 3 → ℕ) hanti 2
    have hval : (![1, 1, 1] : Fin 3 → ℕ) 2 = 1 := rfl
    change 0 < (YoungDiagram.ofRowLensFin (![1, 1, 1] : Fin 3 → ℕ) hanti).rowLen (2 : Fin 3)
    rw [hr, hval]
    exact Nat.zero_lt_one
  rw [TauCeti.diagramSchurPoly_eq_zero_of_lt_colLen hlt, map_zero]

/-- Explicit vector form of `singleRowCoweight` on `Fin 2` at degree $3$. -/
theorem singleRowCoweight_fin2_three : singleRowCoweight (n := 2) 3 = ![3, 0] := by
  ext i
  fin_cases i
  · rfl
  · rfl

/-- Explicit vector form of `singleRowCoweight` on `Fin 3` at degree $2$. -/
theorem singleRowCoweight_fin3_two : singleRowCoweight (n := 3) 2 = ![2, 0, 0] := by
  ext i
  fin_cases i
  · rfl
  · rfl
  · rfl

/-- At degree $d = 0$, `dominantCoweightDegEquiv` sends $0$ to `Nat.Partition.indiscrete 0`. -/
theorem dominantCoweightDegEquiv_zero_apply (n : ℕ) :
    (dominantCoweightDegEquiv n 0 ⟨0, antitone_const, by simp⟩).1 =
      Nat.Partition.indiscrete 0 :=
  Subsingleton.elim _ _

/-- At degree $d = 1$ ($n \ge 1$), `dominantCoweightDegEquiv` sends `singleRowCoweight 1` to
`Nat.Partition.indiscrete 1`. -/
theorem dominantCoweightDegEquiv_one_singleRow (n : ℕ) [NeZero n] :
    (dominantCoweightDegEquiv n 1
        ⟨singleRowCoweight 1, antitone_singleRowCoweight 1, sum_singleRowCoweight 1⟩).1 =
      Nat.Partition.indiscrete 1 :=
  Subsingleton.elim _ _

end BoundarySharpnessAndWitnesses

end Automorphic.AnalyticRankin
