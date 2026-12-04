module

public import PaperLib.NumericalAnalysis.LinearAlgebra.MatrixPhi.PatersonStockmeyer

import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Data.Nat.Choose.Cast
import PaperLib.NumericalAnalysis.TimeIntegration.ExponentialIntegrator.AugmentedMatrix
import TauCeti.Analysis.Matrix.Normed

/-!
# Scaling-and-Modified-Squaring and Scaling-and-Sum Evaluation of $\varphi_1$

This module develops the functional identities and numerical evaluation algorithms for $\varphi_1$
and its matrix-vector action $\varphi_1(A) b$:

1. **$\varphi_1$-series addition, doubling, and scaling identities**: the invertibility-free
   addition identity $(\alpha + \beta)\varphi_1((\alpha + \beta)a) =
   \beta \exp(\alpha a)\varphi_1(\beta a) + \alpha \varphi_1(\alpha a)$ via the Cauchy product
   and binomial theorem, its divided form for $\alpha + \beta \ne 0$, the doubling identity
   $\varphi_1(2a) = \frac{1}{2}\varphi_1(a)(\exp(a) + 1)$, the iterated scaling-and-squaring
   factorization $\varphi_1(A) = 2^{-s}\varphi_1(2^{-s}A)\prod_{j=0}^{s-1}(\exp(2^{j-s}A)+1)$,
   and the scaling-and-sum factorization
   $\varphi_1(A) = s^{-1}\varphi_1(s^{-1}A)\sum_{j=0}^{s-1}\exp(j s^{-1} A)$, together with
   norm-instance-free matrix specializations.
2. **Block $2 \times 2$ matrix exponential and exponential Euler identity**: exact characterization
   of $\exp\begin{pmatrix} A & I \\ 0 & 0 \end{pmatrix}$ via
   `_root_.NumericalAnalysis.augmentedBlockMatrix` ($p = 1$) and the exponential Euler forcing
   identity $\exp(hA)y + h\varphi_1(hA)v = y + h\varphi_1(hA)(Ay + v)$.
3. **Scaling-and-modified-squaring and scaling-and-sum algorithms**: truncated-Taylor
   scaling-and-modified-squaring `PaperLib.NumericalAnalysis.phiScalingSquaring`, tail-recursive
   loop `PaperLib.NumericalAnalysis.phiSquaringLoopAux` /
   `PaperLib.NumericalAnalysis.phiScalingSquaringLoop`, scaling-and-sum
   `PaperLib.NumericalAnalysis.phiScalingSum`, matrix-vector recurrence
   `PaperLib.NumericalAnalysis.phiScalingSumLoop` /
   `PaperLib.NumericalAnalysis.phiScalingSumVec`, exact loop equivalences, exact algebraic
   telescoping identities $A \cdot \Phi_{m,s}^{\mathrm{sq}}(A) = \tilde{T}_m(2^{-s}A)^{2^s} - I$
   and $A \cdot \Phi_{m,s}^{\mathrm{vec}}(A, b) = (\tilde{T}_m(s^{-1}A)^s - I)b$, and
   nontrivial `Fin 2` witnesses.

## Main definitions

- `PaperLib.NumericalAnalysis.phiSquaringFactorProd`,
  `PaperLib.NumericalAnalysis.phiSquaringLoopAux`,
  `PaperLib.NumericalAnalysis.phiScalingSquaring`,
  `PaperLib.NumericalAnalysis.phiScalingSquaringLoop`:
  squaring-factor product, tail-recursive loop accumulator, and scaling-and-modified-squaring
  approximants for $\varphi_1$.
- `PaperLib.NumericalAnalysis.phiScalingSum`, `PaperLib.NumericalAnalysis.phiScalingSumIter`,
  `PaperLib.NumericalAnalysis.phiScalingSumLoop`, `PaperLib.NumericalAnalysis.phiScalingSumVec`:
  scaling-and-sum evaluator and matrix-vector recurrence.

## Main results

- `PaperLib.NumericalAnalysis.mul_phiSquaringFactorProd`,
  `PaperLib.NumericalAnalysis.phiSquaringFactorProd_mul`: squaring-factor telescoping identities.
- `PaperLib.NumericalAnalysis.smul_phiSeries_one_add_smul`,
  `PaperLib.NumericalAnalysis.phiSeries_one_add_smul_eq`,
  `PaperLib.NumericalAnalysis.two_smul_phiSeries_one_two_smul`,
  `PaperLib.NumericalAnalysis.phiSeries_one_two_smul`,
  `PaperLib.NumericalAnalysis.two_smul_phiSeries_one_two_smul_real`,
  `PaperLib.NumericalAnalysis.phiSeries_one_two_smul_real`,
  `PaperLib.NumericalAnalysis.two_smul_phiSeries_one_two_smul_complex`,
  `PaperLib.NumericalAnalysis.phiSeries_one_two_smul_complex`,
  `PaperLib.NumericalAnalysis.phiSeries_one_two_pow_smul`,
  `PaperLib.NumericalAnalysis.phiSeries_one_eq_scaling_squaring`,
  `PaperLib.NumericalAnalysis.nsmul_phiSeries_one_nsmul`,
  `PaperLib.NumericalAnalysis.nsmul_phiSeries_one_nsmul_succ`,
  `PaperLib.NumericalAnalysis.phiSeries_one_eq_scaling_sum`,
  `PaperLib.NumericalAnalysis.matrix_smul_phiSeries_one_add_smul`,
  `PaperLib.NumericalAnalysis.matrix_phiSeries_one_eq_scaling_squaring`,
  `PaperLib.NumericalAnalysis.matrix_phiSeries_one_eq_scaling_sum`:
  $\varphi_1$ addition, doubling, scaling-squaring, and scaling-sum identities.
- `PaperLib.NumericalAnalysis.exp_fromBlocks_one_zero_zero`,
  `PaperLib.NumericalAnalysis.exp_smul_fromBlocks_one_zero_zero`,
  `PaperLib.NumericalAnalysis.exp_smul_mulVec_add_phiSeries`: block $2 \times 2$ exponential and
  Euler forcing identities.
- `PaperLib.NumericalAnalysis.phiScalingSquaringLoop_eq_phiScalingSquaring`,
  `PaperLib.NumericalAnalysis.mul_phiScalingSquaring`,
  `PaperLib.NumericalAnalysis.phiScalingSquaring_mul`,
  `PaperLib.NumericalAnalysis.mul_phiSeries_one_sub_phiScalingSquaring`:
  scaling-and-modified-squaring loop equivalence and telescoping.
- `PaperLib.NumericalAnalysis.phiScalingSumLoop_eq_phiScalingSumVec`,
  `PaperLib.NumericalAnalysis.mul_phiScalingSum`, `PaperLib.NumericalAnalysis.phiScalingSum_mul`,
  `PaperLib.NumericalAnalysis.mulVec_phiScalingSumVec`,
  `PaperLib.NumericalAnalysis.mulVec_phiScalingSquaring`:
  scaling-and-sum matrix-vector loop equivalence and telescoping.
- `PaperLib.NumericalAnalysis.exists_nonDiag_phiScalingSquaring_fin_two`,
  `PaperLib.NumericalAnalysis.exists_nonDiag_exp_fromBlocks_fin_two`,
  `PaperLib.NumericalAnalysis.exists_nonDiag_phiScalingSumVec_fin_two`:
  nontrivial `Fin 2` witnesses.

## References

- M. Hochbruck and A. Ostermann, *Exponential integrators*, Acta Numerica **19** (2010), 209–286,
  `doi:10.1017/s0962492910000048`.
- A. H. Al-Mohy and N. J. Higham, *Computing the Action of the Matrix Exponential, with an
  Application to Exponential Integrators*, SIAM Journal on Scientific Computing **33** (2011),
  no. 2, 488–511, `doi:10.1137/100788860`.
- N. J. Higham, *Functions of Matrices: Theory and Computation*, Society for Industrial and
  Applied Mathematics (SIAM), Philadelphia, PA, 2008, `doi:10.1137/1.9780898717778`.
-/

public section

open scoped Matrix Topology

namespace PaperLib.NumericalAnalysis

open _root_.NumericalAnalysis

/-! ### Algebraic Squaring-Factor Product and Loop Accumulator -/

section SquaringFactorProd

variable {𝔸 : Type*} [Semiring 𝔸]

/-- Product of repeated-squaring correction factors $\prod_{j=0}^{s-1} (e^{2^j} + 1)$
associated with an element `e : 𝔸`. -/
def phiSquaringFactorProd (e : 𝔸) : ℕ → 𝔸
  | 0 => 1
  | k + 1 => phiSquaringFactorProd e k * (e ^ (2 ^ k) + 1)

@[simp, grind =]
theorem phiSquaringFactorProd_zero (e : 𝔸) : phiSquaringFactorProd e 0 = 1 := by rfl

@[simp, grind =]
theorem phiSquaringFactorProd_succ (e : 𝔸) (k : ℕ) :
    phiSquaringFactorProd e (k + 1) = phiSquaringFactorProd e k * (e ^ (2 ^ k) + 1) := by rfl

/-- At `s = 1`, `phiSquaringFactorProd e 1` equals `e + 1`. -/
theorem phiSquaringFactorProd_one (e : 𝔸) : phiSquaringFactorProd e 1 = e + 1 := by simp

/-- At `e = 1`, `phiSquaringFactorProd 1 s = (2 ^ s : ℕ) • (1 : 𝔸)`. -/
@[simp, grind =]
theorem phiSquaringFactorProd_one_base (s : ℕ) :
    phiSquaringFactorProd (1 : 𝔸) s = (2 ^ s : ℕ) • (1 : 𝔸) := by
  induction s with
  | zero => simp
  | succ k ih =>
    rw [phiSquaringFactorProd_succ, ih, one_pow, one_add_one_eq_two, nsmul_eq_mul,
      nsmul_eq_mul, mul_assoc, one_mul, pow_succ, Nat.cast_mul, Nat.cast_ofNat, mul_one]

/-- If `e` commutes with `y`, then `phiSquaringFactorProd e s` commutes with `y`. -/
theorem commute_phiSquaringFactorProd {e y : 𝔸} (h : Commute e y) (s : ℕ) :
    Commute (phiSquaringFactorProd e s) y := by
  induction s with
  | zero => exact Commute.one_left y
  | succ k ih => exact ih.mul_left ((h.pow_left (2 ^ k)).add_left (Commute.one_left y))

/-- Every element `e` commutes with `phiSquaringFactorProd e s`. -/
theorem commute_phiSquaringFactorProd_self (e : 𝔸) (s : ℕ) :
    Commute (phiSquaringFactorProd e s) e := commute_phiSquaringFactorProd (Commute.refl e) s

/-- Auxiliary tail-recursive accumulator for the scaling-and-modified-squaring loop:
at each step, `Ttilde ↦ Ttilde ^ 2` and `Y ↦ (2 : ℚ)⁻¹ • (Y * (Ttilde ^ 2 + 1))`. -/
def phiSquaringLoopAux [Algebra ℚ 𝔸] (Ttilde Y : 𝔸) : ℕ → 𝔸
  | 0 => Y
  | k + 1 => phiSquaringLoopAux (Ttilde ^ 2) ((2 : ℚ)⁻¹ • (Y * (Ttilde ^ 2 + 1))) k

@[simp, grind =] theorem phiSquaringLoopAux_zero [Algebra ℚ 𝔸] (Ttilde Y : 𝔸) :
    phiSquaringLoopAux Ttilde Y 0 = Y := by rfl

@[simp, grind =] theorem phiSquaringLoopAux_succ [Algebra ℚ 𝔸] (Ttilde Y : 𝔸) (k : ℕ) :
    phiSquaringLoopAux Ttilde Y (k + 1) =
      phiSquaringLoopAux (Ttilde ^ 2) ((2 : ℚ)⁻¹ • (Y * (Ttilde ^ 2 + 1))) k := by rfl

end SquaringFactorProd

section SquaringFactorTelescope

variable {𝔸 : Type*} [Ring 𝔸]

/-- Exact left telescoping identity for `phiSquaringFactorProd`:
`(e - 1) * phiSquaringFactorProd e s = e ^ (2 ^ s) - 1`. -/
theorem mul_phiSquaringFactorProd (e : 𝔸) (s : ℕ) :
    (e - 1) * phiSquaringFactorProd e s = e ^ (2 ^ s) - 1 := by
  induction s with
  | zero => simp
  | succ k ih =>
    rw [phiSquaringFactorProd_succ, ← mul_assoc, ih, pow_succ, pow_mul]
    have hsq : ∀ z : 𝔸, (z - 1) * (z + 1) = z ^ 2 - 1 := fun z ↦ by
      rw [sub_mul, mul_add, one_mul, mul_one, sq]; abel
    exact hsq (e ^ (2 ^ k))

/-- Exact right telescoping identity for `phiSquaringFactorProd`:
`phiSquaringFactorProd e s * (e - 1) = e ^ (2 ^ s) - 1`. -/
theorem phiSquaringFactorProd_mul (e : 𝔸) (s : ℕ) :
    phiSquaringFactorProd e s * (e - 1) = e ^ (2 ^ s) - 1 := by
  rw [((commute_phiSquaringFactorProd_self e s).sub_right (Commute.one_right _)).eq,
    mul_phiSquaringFactorProd]

end SquaringFactorTelescope

/-! ### $\varphi_1$-Series Addition, Doubling, and Scaling Identities -/

section PhiAdditionScaling

private theorem rat_smul_comm_algebra {𝕜 𝔸 : Type*} [Semiring 𝔸] [Algebra ℚ 𝔸]
    [CommSemiring 𝕜] [Algebra 𝕜 𝔸] (q : ℚ) (c : 𝕜) (x : 𝔸) :
    q • (c • x) = c • (q • x) := by
  rw [← smul_one_mul q (c • x), Algebra.mul_smul_comm, smul_one_mul]

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℚ 𝔸] [CompleteSpace 𝔸]

/-- **Invertibility-free $\varphi_1$-series addition identity**: for all commuting scalars
$\alpha, \beta \in \mathbb{k}$ and any $a \in \mathbb{A}$,
$(\alpha + \beta)\varphi_1((\alpha + \beta)a) =
\beta \exp(\alpha a)\varphi_1(\beta a) + \alpha \varphi_1(\alpha a)$,
without requiring $\alpha + \beta \ne 0$ or invertibility of $a$. -/
theorem smul_phiSeries_one_add_smul {𝕜 : Type*} [CommSemiring 𝕜] [Algebra 𝕜 𝔸]
    (α β : 𝕜) (a : 𝔸) :
    (α + β) • phiSeries 1 ((α + β) • a) =
      β • (NormedSpace.exp (α • a) * phiSeries 1 (β • a)) + α • phiSeries 1 (α • a) := by
  let f : ℕ → 𝔸 := fun i ↦ ((i.factorial : ℚ)⁻¹) • (α • a) ^ i
  let g : ℕ → 𝔸 := fun j ↦ (((j + 1).factorial : ℚ)⁻¹) • (β • a) ^ j
  have hf_norm : Summable fun i : ℕ ↦ ‖f i‖ :=
    NormedSpace.norm_expSeries_summable' (𝕂 := ℚ) (α • a)
  have hg_norm : Summable fun j : ℕ ↦ ‖g j‖ := norm_summable_phiSeries_term 1 (β • a)
  have hprod : HasSum (fun n : ℕ ↦ ∑ k ∈ Finset.range (n + 1), f k * g (n - k))
      (NormedSpace.exp (α • a) * phiSeries 1 (β • a)) := by
    convert hasSum_sum_range_mul_of_summable_norm hf_norm hg_norm
    · rw [NormedSpace.exp_eq_tsum_rat]
    · rw [phiSeries_def]
  have hterm₁ : HasSum (fun n : ℕ ↦ β • ∑ k ∈ Finset.range (n + 1), f k * g (n - k))
      (β • (NormedSpace.exp (α • a) * phiSeries 1 (β • a))) := by
    simpa only [← Algebra.smul_def] using hprod.mul_left (algebraMap 𝕜 𝔸 β)
  have hterm₂ : HasSum (fun n : ℕ ↦ α • ((((n + 1).factorial : ℚ)⁻¹) • (α • a) ^ n))
      (α • phiSeries 1 (α • a)) := by
    simpa only [← Algebra.smul_def] using (hasSum_phiSeries 1 (α • a)).mul_left (algebraMap 𝕜 𝔸 α)
  have hlhs : HasSum (fun n : ℕ ↦ (α + β) • ((((n + 1).factorial : ℚ)⁻¹) • ((α + β) • a) ^ n))
      ((α + β) • phiSeries 1 ((α + β) • a)) := by
    simpa only [← Algebra.smul_def] using
      (hasSum_phiSeries 1 ((α + β) • a)).mul_left (algebraMap 𝕜 𝔸 (α + β))
  have hcongr : (fun n : ℕ ↦ (α + β) • ((((n + 1).factorial : ℚ)⁻¹) • ((α + β) • a) ^ n)) =
      fun n : ℕ ↦ β • (∑ k ∈ Finset.range (n + 1), f k * g (n - k)) +
        α • ((((n + 1).factorial : ℚ)⁻¹) • (α • a) ^ n) := by
    funext n
    have hcoeff (k : ℕ) (hk : k ≤ n) :
        ((k.factorial : ℚ)⁻¹) * (((n - k + 1).factorial : ℚ)⁻¹) =
          (((n + 1).factorial : ℚ)⁻¹) * ((Nat.choose (n + 1) k : ℕ) : ℚ) := by
      have hch : ((Nat.choose (n + 1) k : ℕ) : ℚ) =
          ((n + 1).factorial : ℚ) / ((k.factorial : ℚ) * ((n + 1 - k).factorial : ℚ)) :=
        Nat.cast_choose ℚ (by omega)
      have hsub : n + 1 - k = n - k + 1 := by omega
      have hn1 : ((n + 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hk0 : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hnk0 : ((n - k + 1).factorial : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      rw [hch, hsub]; field_simp
    have hfk (k : ℕ) (hk : k ≤ n) :
        β • (f k * g (n - k)) =
          (((k.factorial : ℚ)⁻¹) * (((n - k + 1).factorial : ℚ)⁻¹)) •
            ((α ^ k * β ^ (n - k + 1)) • a ^ n) := by
      dsimp only [f, g]
      simp_rw [smul_pow, rat_smul_comm_algebra]
      rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_smul, smul_smul,
        Algebra.mul_smul_comm, Algebra.smul_mul_assoc, ← pow_add, show k + (n - k) = n by omega,
        smul_smul, ← pow_succ', mul_comm (β ^ (n - k + 1)) (α ^ k),
        mul_comm (((n - k + 1).factorial : ℚ)⁻¹), ← rat_smul_comm_algebra]
    have hsum_bin : (∑ k ∈ Finset.range (n + 1), β • (f k * g (n - k))) =
        (((n + 1).factorial : ℚ)⁻¹) •
          ((∑ k ∈ Finset.range (n + 1), α ^ k * β ^ (n + 1 - k) * Nat.choose (n + 1) k) •
            a ^ n) := by
      calc ∑ k ∈ Finset.range (n + 1), β • (f k * g (n - k))
          = ∑ k ∈ Finset.range (n + 1),
              (((k.factorial : ℚ)⁻¹) * (((n - k + 1).factorial : ℚ)⁻¹)) •
                ((α ^ k * β ^ (n - k + 1)) • a ^ n) :=
              Finset.sum_congr rfl fun k hk ↦ hfk k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
        _ = ∑ k ∈ Finset.range (n + 1), (((n + 1).factorial : ℚ)⁻¹) •
              ((α ^ k * β ^ (n + 1 - k) * Nat.choose (n + 1) k) • a ^ n) := by
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
            rw [hcoeff k hk', mul_smul, rat_smul_comm_algebra, Nat.cast_smul_eq_nsmul,
              show n + 1 - k = n - k + 1 by omega, smul_comm ((n + 1).choose k : ℕ),
              ← Nat.cast_smul_eq_nsmul 𝕜, smul_smul,
              mul_comm ((Nat.choose (n + 1) k : ℕ) : 𝕜) (α ^ k * β ^ (n - k + 1))]
        _ = (((n + 1).factorial : ℚ)⁻¹) •
              ((∑ k ∈ Finset.range (n + 1), α ^ k * β ^ (n + 1 - k) * Nat.choose (n + 1) k) •
                a ^ n) := by rw [← Finset.smul_sum, ← Finset.sum_smul]
    rw [Finset.smul_sum, hsum_bin, smul_pow, ← rat_smul_comm_algebra, smul_smul, ← pow_succ',
      smul_pow, ← rat_smul_comm_algebra, smul_smul, ← pow_succ', ← smul_add, ← add_smul,
      add_pow α β (n + 1), Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one,
      Nat.choose_self, Nat.cast_one, mul_one]
  exact hlhs.unique ((hterm₁.add hterm₂).congr_fun fun n ↦ congr_fun hcongr n)

/-- Divided $\varphi_1$-series addition identity when $\alpha + \beta \ne 0$ in a field `𝕜` acting
on `𝔸`. -/
theorem phiSeries_one_add_smul_eq {𝕜 : Type*} [Field 𝕜] [Algebra 𝕜 𝔸]
    {α β : 𝕜} (h : α + β ≠ 0) (a : 𝔸) :
    phiSeries 1 ((α + β) • a) =
      (α + β)⁻¹ • (β • (NormedSpace.exp (α • a) * phiSeries 1 (β • a)) +
        α • phiSeries 1 (α • a)) := by
  rw [← smul_phiSeries_one_add_smul, inv_smul_smul₀ h]

/-- **$\varphi_1$-series doubling identity** (rational scalar form):
`(2 : ℚ) • phiSeries 1 ((2 : ℚ) • a) = phiSeries 1 a * (NormedSpace.exp a + 1)`. -/
theorem two_smul_phiSeries_one_two_smul (a : 𝔸) :
    (2 : ℚ) • phiSeries 1 ((2 : ℚ) • a) = phiSeries 1 a * (NormedSpace.exp a + 1) := by
  have h := smul_phiSeries_one_add_smul (1 : ℚ) (1 : ℚ) a
  simp only [one_add_one_eq_two, one_smul] at h
  have hcomm : NormedSpace.exp a * phiSeries 1 a = phiSeries 1 a * NormedSpace.exp a :=
    ((commute_phiSeries_self 1 a).exp_right).eq.symm
  rw [h, hcomm, mul_add, mul_one]

/-- Divided $\varphi_1$-series doubling identity (rational scalar form):
`phiSeries 1 ((2 : ℚ) • a) = (2 : ℚ)⁻¹ • (phiSeries 1 a * (NormedSpace.exp a + 1))`. -/
theorem phiSeries_one_two_smul (a : 𝔸) :
    phiSeries 1 ((2 : ℚ) • a) = (2 : ℚ)⁻¹ • (phiSeries 1 a * (NormedSpace.exp a + 1)) := by
  rw [← two_smul_phiSeries_one_two_smul, inv_smul_smul₀ (by norm_num)]

/-- Iterated $\varphi_1$-series dyadic scaling formula:
`phiSeries 1 (((2 ^ s : ℕ) : ℚ) • a)` equals
`((2 ^ s : ℕ) : ℚ)⁻¹ • (phiSeries 1 a * phiSquaringFactorProd (NormedSpace.exp a) s)`. -/
theorem phiSeries_one_two_pow_smul (s : ℕ) (a : 𝔸) :
    phiSeries 1 (((2 ^ s : ℕ) : ℚ) • a) =
      ((2 ^ s : ℕ) : ℚ)⁻¹ • (phiSeries 1 a * phiSquaringFactorProd (NormedSpace.exp a) s) := by
  induction s with
  | zero => simp
  | succ k ih =>
    have hpow : (((2 ^ (k + 1) : ℕ) : ℚ) • a) = (2 : ℚ) • (((2 ^ k : ℕ) : ℚ) • a) := by
      rw [pow_succ', Nat.cast_mul, Nat.cast_ofNat, mul_smul]
    have hexp : NormedSpace.exp (((2 ^ k : ℕ) : ℚ) • a) = NormedSpace.exp a ^ (2 ^ k) := by
      rw [Nat.cast_smul_eq_nsmul, NormedSpace.exp_nsmul]
    rw [hpow, phiSeries_one_two_smul, ih, hexp, Algebra.smul_mul_assoc, smul_smul,
      mul_assoc (phiSeries 1 a), ← phiSquaringFactorProd_succ, pow_succ', Nat.cast_mul,
      Nat.cast_ofNat, mul_inv_rev, mul_comm (2 : ℚ)⁻¹]

/-- **Exact scaling-and-modified-squaring representation of $\varphi_1$**: for all `s : ℕ`,
$\varphi_1(A) = 2^{-s} \varphi_1(2^{-s} A) \prod_{j=0}^{s-1} (\exp(2^{j-s} A) + 1)$. -/
theorem phiSeries_one_eq_scaling_squaring (s : ℕ) (A : 𝔸) :
    phiSeries 1 A =
      ((2 ^ s : ℕ) : ℚ)⁻¹ •
        (phiSeries 1 (((2 ^ s : ℕ) : ℚ)⁻¹ • A) *
          phiSquaringFactorProd (NormedSpace.exp (((2 ^ s : ℕ) : ℚ)⁻¹ • A)) s) := by
  have h := phiSeries_one_two_pow_smul s (((2 ^ s : ℕ) : ℚ)⁻¹ • A)
  rwa [smul_inv_smul₀ (by positivity)] at h

/-- Step recurrence for natural-number scaling of $\varphi_1$:
`(s + 1) • phiSeries 1 ((s + 1) • a)` equals
`NormedSpace.exp (s • a) * phiSeries 1 a + s • phiSeries 1 (s • a)`. -/
theorem nsmul_phiSeries_one_nsmul_succ (s : ℕ) (a : 𝔸) :
    (s + 1) • phiSeries 1 ((s + 1) • a) =
      NormedSpace.exp (s • a) * phiSeries 1 a + s • phiSeries 1 (s • a) := by
  simpa only [← Nat.cast_add_one, Nat.cast_smul_eq_nsmul, one_smul] using
    smul_phiSeries_one_add_smul (s : ℚ) (1 : ℚ) a

/-- **Natural-number scaling-and-sum identity for $\varphi_1$**: for all `s : ℕ`,
`s • phiSeries 1 (s • a) = phiSeries 1 a * ∑ j ∈ Finset.range s, NormedSpace.exp (j • a)`. -/
theorem nsmul_phiSeries_one_nsmul (s : ℕ) (a : 𝔸) :
    s • phiSeries 1 (s • a) =
      phiSeries 1 a * ∑ j ∈ Finset.range s, NormedSpace.exp (j • a) := by
  induction s with
  | zero => simp
  | succ k ih =>
    have hcomm : NormedSpace.exp (k • a) * phiSeries 1 a =
        phiSeries 1 a * NormedSpace.exp (k • a) :=
      (((commute_phiSeries_self 1 a).smul_right k).exp_right).eq.symm
    rw [nsmul_phiSeries_one_nsmul_succ, ih, hcomm, Finset.sum_range_succ, mul_add, add_comm]

/-- **Exact scaling-and-sum representation of $\varphi_1$**: for every `1 ≤ s`, letting
`Y = (s : ℚ)⁻¹ • A`,
`phiSeries 1 A = (s : ℚ)⁻¹ • (phiSeries 1 Y * ∑ j ∈ Finset.range s, NormedSpace.exp ((j : ℚ) • Y))`.
-/
theorem phiSeries_one_eq_scaling_sum {s : ℕ} (hs : 1 ≤ s) (A : 𝔸) :
    phiSeries 1 A =
      (s : ℚ)⁻¹ •
        (phiSeries 1 ((s : ℚ)⁻¹ • A) *
          ∑ j ∈ Finset.range s, NormedSpace.exp ((j : ℚ) • ((s : ℚ)⁻¹ • A))) := by
  let Y : 𝔸 := (s : ℚ)⁻¹ • A
  have hs0 : (s : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h := nsmul_phiSeries_one_nsmul s Y
  rw [← Nat.cast_smul_eq_nsmul ℚ s, ← Nat.cast_smul_eq_nsmul ℚ s, smul_inv_smul₀ hs0] at h
  have hsum : (∑ j ∈ Finset.range s, NormedSpace.exp (j • Y)) =
      ∑ j ∈ Finset.range s, NormedSpace.exp ((j : ℚ) • Y) :=
    Finset.sum_congr rfl fun j _ ↦ by rw [Nat.cast_smul_eq_nsmul]
  rw [hsum] at h; rw [← h, inv_smul_smul₀ hs0]

end PhiAdditionScaling

section PhiDoublingRealComplex

/-- Real-scalar doubling identity for $\varphi_1$ in any complete real normed algebra. -/
theorem two_smul_phiSeries_one_two_smul_real {𝔸 : Type*}
    [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] (a : 𝔸) :
    (2 : ℝ) • phiSeries 1 ((2 : ℝ) • a) = phiSeries 1 a * (NormedSpace.exp a + 1) := by
  let _ : NormedAlgebra ℚ 𝔸 := NormedAlgebra.restrictScalars ℚ ℝ 𝔸
  have h2 : ∀ x : 𝔸, (2 : ℝ) • x = (2 : ℚ) • x := fun x ↦ by
    rw [show (2 : ℝ) = (2 : ℚ) • (1 : ℝ) by norm_num, smul_one_smul]
  rw [h2, h2]
  exact two_smul_phiSeries_one_two_smul a

/-- Divided real-scalar doubling identity for $\varphi_1$ in any complete real normed algebra. -/
theorem phiSeries_one_two_smul_real {𝔸 : Type*}
    [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] (a : 𝔸) :
    phiSeries 1 ((2 : ℝ) • a) = (2 : ℝ)⁻¹ • (phiSeries 1 a * (NormedSpace.exp a + 1)) := by
  rw [← two_smul_phiSeries_one_two_smul_real, inv_smul_smul₀ (by norm_num)]

/-- Complex-scalar doubling identity for $\varphi_1$ in any complete complex normed algebra. -/
theorem two_smul_phiSeries_one_two_smul_complex {𝔸 : Type*}
    [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸] (a : 𝔸) :
    (2 : ℂ) • phiSeries 1 ((2 : ℂ) • a) = phiSeries 1 a * (NormedSpace.exp a + 1) := by
  let _ : NormedAlgebra ℚ 𝔸 := NormedAlgebra.restrictScalars ℚ ℂ 𝔸
  have h2 : ∀ x : 𝔸, (2 : ℂ) • x = (2 : ℚ) • x := fun x ↦ by
    rw [show (2 : ℂ) = (2 : ℚ) • (1 : ℂ) by norm_num, smul_one_smul]
  rw [h2, h2]
  exact two_smul_phiSeries_one_two_smul a

/-- Divided complex-scalar doubling identity for $\varphi_1$ in any complete complex normed
algebra. -/
theorem phiSeries_one_two_smul_complex {𝔸 : Type*}
    [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸] (a : 𝔸) :
    phiSeries 1 ((2 : ℂ) • a) = (2 : ℂ)⁻¹ • (phiSeries 1 a * (NormedSpace.exp a + 1)) := by
  rw [← two_smul_phiSeries_one_two_smul_complex, inv_smul_smul₀ (by norm_num)]

end PhiDoublingRealComplex

section MatrixPhiAdditionScaling

variable {n R : Type*} [Fintype n] [DecidableEq n]
  [NormedRing R] [NormedAlgebra ℚ R] [CompleteSpace R]

/-- Norm-instance-free matrix $\varphi_1$ addition identity. -/
theorem matrix_smul_phiSeries_one_add_smul {𝕜 : Type*} [CommSemiring 𝕜] [Algebra 𝕜 R]
    (α β : 𝕜) (A : Matrix n n R) :
    (α + β) • phiSeries 1 ((α + β) • A) =
      β • (NormedSpace.exp (α • A) * phiSeries 1 (β • A)) + α • phiSeries 1 (α • A) :=
  open scoped Matrix.Norms.Operator in smul_phiSeries_one_add_smul α β A

/-- Norm-instance-free matrix scaling-and-modified-squaring representation of $\varphi_1$. -/
theorem matrix_phiSeries_one_eq_scaling_squaring (s : ℕ) (A : Matrix n n R) :
    phiSeries 1 A =
      ((2 ^ s : ℕ) : ℚ)⁻¹ •
        (phiSeries 1 (((2 ^ s : ℕ) : ℚ)⁻¹ • A) *
          phiSquaringFactorProd (NormedSpace.exp (((2 ^ s : ℕ) : ℚ)⁻¹ • A)) s) :=
  open scoped Matrix.Norms.Operator in phiSeries_one_eq_scaling_squaring s A

/-- Norm-instance-free matrix scaling-and-sum representation of $\varphi_1$. -/
theorem matrix_phiSeries_one_eq_scaling_sum {s : ℕ} (hs : 1 ≤ s) (A : Matrix n n R) :
    phiSeries 1 A =
      (s : ℚ)⁻¹ •
        (phiSeries 1 ((s : ℚ)⁻¹ • A) *
          ∑ j ∈ Finset.range s, NormedSpace.exp ((j : ℚ) • ((s : ℚ)⁻¹ • A))) :=
  open scoped Matrix.Norms.Operator in phiSeries_one_eq_scaling_sum hs A

end MatrixPhiAdditionScaling

/-! ### Block $2 \times 2$ Matrix Exponential and Exponential Euler Identity -/

section BlockExpAndEuler

private def finTwoProdEquivSum (n : Type*) : Fin 2 × n ≃ n ⊕ n where
  toFun x := if x.1 = 0 then Sum.inl x.2 else Sum.inr x.2
  invFun := Sum.elim (fun i ↦ (0, i)) (fun i ↦ (1, i))
  left_inv x := by rcases x with ⟨i, a⟩; fin_cases i <;> rfl
  right_inv x := by rcases x with a | a <;> rfl

private theorem continuous_reindex_finTwo {n R : Type*} [Fintype n] [NonUnitalNonAssocSemiring R]
    [TopologicalSpace R] :
    Continuous (Matrix.reindexRingEquiv R (finTwoProdEquivSum n)) := by
  rw [Matrix.coe_reindexRingEquiv]
  refine continuous_pi fun x ↦ continuous_pi fun y ↦ ?_
  change Continuous fun a : Matrix (Fin 2 × n) (Fin 2 × n) R ↦
    a ((finTwoProdEquivSum n).symm x) ((finTwoProdEquivSum n).symm y)
  exact continuous_id.matrix_elem _ _

private theorem map_exp_reindex_finTwo {n R : Type*} [Fintype n] [DecidableEq n]
    [NormedRing R] [NormedAlgebra ℚ R] [CompleteSpace R]
    (M : Matrix (Fin 2 × n) (Fin 2 × n) R) :
    Matrix.reindexRingEquiv R (finTwoProdEquivSum n) (NormedSpace.exp M) =
      NormedSpace.exp (Matrix.reindexRingEquiv R (finTwoProdEquivSum n) M) :=
  open scoped Matrix.Norms.Operator in
  NormedSpace.map_exp (Matrix.reindexRingEquiv R (finTwoProdEquivSum n))
    continuous_reindex_finTwo M

private theorem reindex_finTwo_eq_fromBlocks {n R : Type*} [Fintype n]
    [NonUnitalNonAssocSemiring R] (M : Matrix (Fin 2 × n) (Fin 2 × n) R) :
    Matrix.reindexRingEquiv R (finTwoProdEquivSum n) M =
      Matrix.fromBlocks (extractBlock M 0 0) (extractBlock M 0 1)
        (extractBlock M 1 0) (extractBlock M 1 1) := by
  ext x y; rcases x with i | i <;> rcases y with j | j <;>
    simp [finTwoProdEquivSum, Matrix.reindexRingEquiv, Matrix.reindex_apply,
      Matrix.submatrix_apply, extractBlock_apply]

/-- **Block $2 \times 2$ exponential identity** (via `augmentedBlockMatrix (p := 1) A`):
$\exp\begin{pmatrix} A & I \\ 0 & 0 \end{pmatrix} =
\begin{pmatrix} \exp(A) & \varphi_1(A) \\ 0 & I \end{pmatrix}$ without exposing matrix norm
instances. -/
theorem exp_fromBlocks_one_zero_zero {n R : Type*} [Fintype n] [DecidableEq n]
    [NormedRing R] [NormedAlgebra ℚ R] [CompleteSpace R] (A : Matrix n n R) :
    NormedSpace.exp (Matrix.fromBlocks A (1 : Matrix n n R) 0 0) =
      Matrix.fromBlocks (NormedSpace.exp A) (phiSeries 1 A) (0 : Matrix n n R) 1 := by
  have hmap := map_exp_reindex_finTwo (augmentedBlockMatrix (p := 1) A)
  have haug : Matrix.reindexRingEquiv R (finTwoProdEquivSum n) (augmentedBlockMatrix (p := 1) A) =
      Matrix.fromBlocks A (1 : Matrix n n R) (0 : Matrix n n R) 0 := by
    rw [reindex_finTwo_eq_fromBlocks]; simp [extractBlock_augmentedBlockMatrix]
  rw [haug] at hmap
  rw [← hmap, reindex_finTwo_eq_fromBlocks, extractBlock_exp_augmentedBlockMatrix_zero_zero,
    extractBlock_exp_augmentedBlockMatrix_zero_col, Fin.val_one,
    extractBlock_exp_augmentedBlockMatrix_pos 1 A (r := 1) (by decide) 0,
    extractBlock_exp_augmentedBlockMatrix_pos 1 A (r := 1) (by decide) 1]
  simp

/-- Scaled block $2 \times 2$ exponential identity:
$\exp\left(h \begin{pmatrix} A & I \\ 0 & 0 \end{pmatrix}\right) =
\begin{pmatrix} \exp(hA) & h\varphi_1(hA) \\ 0 & I \end{pmatrix}$. -/
theorem exp_smul_fromBlocks_one_zero_zero {n 𝕜 : Type*} [Fintype n] [DecidableEq n]
    [NormedCommRing 𝕜] [NormedAlgebra ℚ 𝕜] [CompleteSpace 𝕜] (h : 𝕜) (A : Matrix n n 𝕜) :
    NormedSpace.exp (h • Matrix.fromBlocks A (1 : Matrix n n 𝕜) 0 0) =
      Matrix.fromBlocks (NormedSpace.exp (h • A)) (h • phiSeries 1 (h • A))
        (0 : Matrix n n 𝕜) 1 := by
  have hmap := map_exp_reindex_finTwo (h • augmentedBlockMatrix (p := 1) A)
  have haug : Matrix.reindexRingEquiv 𝕜 (finTwoProdEquivSum n)
      (h • augmentedBlockMatrix (p := 1) A) =
      h • Matrix.fromBlocks A (1 : Matrix n n 𝕜) (0 : Matrix n n 𝕜) 0 := by
    rw [reindex_finTwo_eq_fromBlocks]
    simp [extractBlock_augmentedBlockMatrix, Matrix.fromBlocks_smul]
  rw [haug] at hmap
  rw [← hmap, reindex_finTwo_eq_fromBlocks,
    extractBlock_exp_smul_augmentedBlockMatrix_zero_col 1 h A 0,
    extractBlock_exp_smul_augmentedBlockMatrix_zero_col 1 h A 1,
    extractBlock_exp_smul_augmentedBlockMatrix_pos 1 h A (r := 1) (by decide) 0,
    extractBlock_exp_smul_augmentedBlockMatrix_pos 1 h A (r := 1) (by decide) 1]
  simp

/-- **Exponential Euler forcing identity**: for any step size `h`, matrix `A`, state `y`, and
forcing vector `v`,
$\exp(hA)y + h\varphi_1(hA)v = y + h\varphi_1(hA)(Ay + v)$. -/
theorem exp_smul_mulVec_add_phiSeries {n 𝕜 : Type*} [Fintype n] [DecidableEq n]
    [NormedCommRing 𝕜] [NormedAlgebra ℚ 𝕜] [CompleteSpace 𝕜]
    (h : 𝕜) (A : Matrix n n 𝕜) (y v : n → 𝕜) :
    NormedSpace.exp (h • A) *ᵥ y + h • (phiSeries 1 (h • A) *ᵥ v) =
      y + h • (phiSeries 1 (h • A) *ᵥ (A *ᵥ y + v)) := by
  have hrec := matrix_phiSeries_succ_mul 0 (h • A)
  rw [zero_add, matrix_phiSeries_zero, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul] at hrec
  have hmul : h • (phiSeries 1 (h • A) *ᵥ (A *ᵥ y)) = NormedSpace.exp (h • A) *ᵥ y - y := by
    rw [Matrix.mulVec_mulVec, ← Matrix.smul_mulVec, ← Matrix.mul_smul, hrec,
      Matrix.sub_mulVec, Matrix.one_mulVec]
  rw [Matrix.mulVec_add, smul_add, hmul]; abel

end BlockExpAndEuler

/-! ### Scaling-and-Modified-Squaring Algorithm and Exact Telescoping -/

section ScalingSquaringAlgorithm

variable {𝔸 : Type*} [Semiring 𝔸] [Algebra ℚ 𝔸]

/-- Scaling-and-modified-squaring Taylor approximation of $\varphi_1(a)$ with Taylor degree `m`
and scaling parameter `s`: for `s = 0` this is `phiTaylor m a`, and for `s ≥ 1` it is
`((2 ^ s : ℕ) : ℚ)⁻¹ • (phiTaylor m x * phiSquaringFactorProd (expTaylor m x) s)` where
`x = ((2 ^ s : ℕ) : ℚ)⁻¹ • a`. -/
def phiScalingSquaring (a : 𝔸) (m s : ℕ) : 𝔸 :=
  if s = 0 then phiTaylor m a
  else
    let x := ((2 ^ s : ℕ) : ℚ)⁻¹ • a
    ((2 ^ s : ℕ) : ℚ)⁻¹ • (phiTaylor m x * phiSquaringFactorProd (expTaylor m x) s)

/-- Definitional unfolding of `phiScalingSquaring`. -/
theorem phiScalingSquaring_def (a : 𝔸) (m s : ℕ) :
    phiScalingSquaring a m s =
      if s = 0 then phiTaylor m a
      else
        let x := ((2 ^ s : ℕ) : ℚ)⁻¹ • a
        ((2 ^ s : ℕ) : ℚ)⁻¹ • (phiTaylor m x * phiSquaringFactorProd (expTaylor m x) s) := by rfl

@[simp, grind =] theorem phiScalingSquaring_zero (a : 𝔸) (m : ℕ) :
    phiScalingSquaring a m 0 = phiTaylor m a := by simp [phiScalingSquaring_def]

/-- Closed-form expression of `phiScalingSquaring` valid for every `s : ℕ` (including `s = 0`). -/
theorem phiScalingSquaring_eq (a : 𝔸) (m s : ℕ) :
    phiScalingSquaring a m s =
      ((2 ^ s : ℕ) : ℚ)⁻¹ •
        (phiTaylor m (((2 ^ s : ℕ) : ℚ)⁻¹ • a) *
          phiSquaringFactorProd (expTaylor m (((2 ^ s : ℕ) : ℚ)⁻¹ • a)) s) := by
  cases s with | zero => simp | succ k => simp [phiScalingSquaring_def]

/-- Evaluation of `phiScalingSquaring` at `0` equals `1`. -/
@[simp, grind =]
theorem phiScalingSquaring_apply_zero (m s : ℕ) : phiScalingSquaring (0 : 𝔸) m s = 1 := by
  rw [phiScalingSquaring_eq, smul_zero, phiTaylor_apply_zero, expTaylor_apply_zero, one_mul,
    phiSquaringFactorProd_one_base, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul,
    inv_mul_cancel₀ (by positivity), one_smul]

/-- Commutation preservation for `phiScalingSquaring`. -/
theorem commute_phiScalingSquaring {a y : 𝔸} (h : Commute a y) (m s : ℕ) :
    Commute (phiScalingSquaring a m s) y := by
  rw [phiScalingSquaring_eq]
  exact ((commute_phiTaylor m (h.smul_left _)).mul_left
    (commute_phiSquaringFactorProd (commute_expTaylor m (h.smul_left _)) s)).smul_left _

/-- Every element `a` commutes with `phiScalingSquaring a m s`. -/
theorem commute_phiScalingSquaring_self (a : 𝔸) (m s : ℕ) :
    Commute (phiScalingSquaring a m s) a := commute_phiScalingSquaring (Commute.refl a) m s

/-- Loop implementation of the scaling-and-modified-squaring method (`s = 0` gives
`phiTaylor m a`, and for `s ≥ 1`, initializes `Y₀ = expTaylor m x + 1`, runs `s - 1` steps of
`phiSquaringLoopAux`, and returns `(2 : ℚ)⁻¹ • (phiTaylor m x * Y)`). -/
def phiScalingSquaringLoop (a : 𝔸) (m s : ℕ) : 𝔸 :=
  if s = 0 then phiTaylor m a
  else
    let x := ((2 ^ s : ℕ) : ℚ)⁻¹ • a
    (2 : ℚ)⁻¹ • (phiTaylor m x * phiSquaringLoopAux (expTaylor m x) (expTaylor m x + 1) (s - 1))

/-- Definitional unfolding of `phiScalingSquaringLoop`. -/
theorem phiScalingSquaringLoop_def (a : 𝔸) (m s : ℕ) :
    phiScalingSquaringLoop a m s =
      if s = 0 then phiTaylor m a
      else
        let x := ((2 ^ s : ℕ) : ℚ)⁻¹ • a
        (2 : ℚ)⁻¹ •
          (phiTaylor m x *
            phiSquaringLoopAux (expTaylor m x) (expTaylor m x + 1) (s - 1)) := by rfl

@[simp, grind =]
theorem phiScalingSquaringLoop_zero (a : 𝔸) (m : ℕ) :
    phiScalingSquaringLoop a m 0 = phiTaylor m a := by simp [phiScalingSquaringLoop_def]

/-- Positive-step evaluation of `phiScalingSquaringLoop`. -/
theorem phiScalingSquaringLoop_succ (a : 𝔸) (m s : ℕ) :
    phiScalingSquaringLoop a m (s + 1) =
      let x := ((2 ^ (s + 1) : ℕ) : ℚ)⁻¹ • a
      (2 : ℚ)⁻¹ • (phiTaylor m x * phiSquaringLoopAux (expTaylor m x) (expTaylor m x + 1) s) := by
  simp [phiScalingSquaringLoop_def]

private theorem phiSquaringLoopAux_eq_inv_smul_prod (e : 𝔸) (k j : ℕ) :
    phiSquaringLoopAux (e ^ (2 ^ j)) (((2 ^ j : ℕ) : ℚ)⁻¹ • phiSquaringFactorProd e (j + 1)) k =
      ((2 ^ (j + k) : ℕ) : ℚ)⁻¹ • phiSquaringFactorProd e (j + k + 1) := by
  induction k generalizing j with
  | zero => simp
  | succ k ih =>
    rw [phiSquaringLoopAux_succ, ← pow_mul, ← pow_succ, Algebra.smul_mul_assoc, smul_smul,
      ← phiSquaringFactorProd_succ]
    have hinv : (2 : ℚ)⁻¹ * ((2 ^ j : ℕ) : ℚ)⁻¹ = ((2 ^ (j + 1) : ℕ) : ℚ)⁻¹ := by
      rw [pow_succ', Nat.cast_mul, Nat.cast_ofNat, mul_inv_rev, mul_comm (2 : ℚ)⁻¹]
    rw [hinv]
    simpa only [add_assoc, add_comm 1 k] using ih (j + 1)

/-- Exact equivalence between the iterative loop `phiScalingSquaringLoop` and
`phiScalingSquaring` for all `1 ≤ s`. -/
theorem phiScalingSquaringLoop_eq_phiScalingSquaring (a : 𝔸) (m : ℕ) {s : ℕ} (hs : 1 ≤ s) :
    phiScalingSquaringLoop a m s = phiScalingSquaring a m s := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
  rw [Nat.succ_eq_add_one, phiScalingSquaringLoop_succ, phiScalingSquaring_eq]
  let x := ((2 ^ (k + 1) : ℕ) : ℚ)⁻¹ • a
  have haux := phiSquaringLoopAux_eq_inv_smul_prod (expTaylor m x) k 0
  simp only [pow_zero, pow_one, Nat.cast_one, inv_one, one_smul, zero_add,
    phiSquaringFactorProd_one] at haux
  dsimp only
  rw [haux, Algebra.mul_smul_comm, smul_smul]
  congr 1
  rw [pow_succ', Nat.cast_mul, Nat.cast_ofNat, mul_inv_rev, mul_comm (2 : ℚ)⁻¹]

/-- Evaluation of `phiScalingSquaringLoop` at `0` equals `1`. -/
@[simp, grind =]
theorem phiScalingSquaringLoop_apply_zero (m s : ℕ) : phiScalingSquaringLoop (0 : 𝔸) m s = 1 := by
  cases s with
  | zero => simp
  | succ k => rw [phiScalingSquaringLoop_eq_phiScalingSquaring _ _ (Nat.succ_pos k)]; simp

end ScalingSquaringAlgorithm

section ScalingSquaringTelescope

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℚ 𝔸]

/-- **Exact left telescoping identity for `phiScalingSquaring`**:
`a * phiScalingSquaring a m s = (expTaylor m (((2 ^ s : ℕ) : ℚ)⁻¹ • a)) ^ (2 ^ s) - 1`
for every `s : ℕ`. -/
theorem mul_phiScalingSquaring (a : 𝔸) (m s : ℕ) :
    a * phiScalingSquaring a m s = (expTaylor m (((2 ^ s : ℕ) : ℚ)⁻¹ • a)) ^ (2 ^ s) - 1 := by
  rw [phiScalingSquaring_eq, Algebra.mul_smul_comm, ← mul_assoc, ← smul_mul_assoc,
    ← smul_mul_assoc,
    show (((2 ^ s : ℕ) : ℚ)⁻¹ • a) * phiTaylor m (((2 ^ s : ℕ) : ℚ)⁻¹ • a) =
      expTaylor m (((2 ^ s : ℕ) : ℚ)⁻¹ • a) - 1 by rw [expTaylor_def, add_sub_cancel_right],
    mul_phiSquaringFactorProd]

/-- **Exact right telescoping identity for `phiScalingSquaring`**:
`phiScalingSquaring a m s * a = (expTaylor m (((2 ^ s : ℕ) : ℚ)⁻¹ • a)) ^ (2 ^ s) - 1`
for every `s : ℕ`. -/
theorem phiScalingSquaring_mul (a : 𝔸) (m s : ℕ) :
    phiScalingSquaring a m s * a = (expTaylor m (((2 ^ s : ℕ) : ℚ)⁻¹ • a)) ^ (2 ^ s) - 1 := by
  rw [(commute_phiScalingSquaring_self a m s).eq, mul_phiScalingSquaring]

/-- Exact algebraic remainder linkage for `phiScalingSquaring` in a complete normed `ℚ`-algebra:
`a * (phiSeries 1 a - phiScalingSquaring a m s) =
  NormedSpace.exp a - (expTaylor m (((2 ^ s : ℕ) : ℚ)⁻¹ • a)) ^ (2 ^ s)`. -/
theorem mul_phiSeries_one_sub_phiScalingSquaring
    {𝔹 : Type*} [NormedRing 𝔹] [NormedAlgebra ℚ 𝔹] [CompleteSpace 𝔹] (a : 𝔹) (m s : ℕ) :
    a * (phiSeries 1 a - phiScalingSquaring a m s) =
      NormedSpace.exp a - (expTaylor m (((2 ^ s : ℕ) : ℚ)⁻¹ • a)) ^ (2 ^ s) := by
  have hrec := mul_phiSeries_succ 0 a
  rw [zero_add, phiSeries_zero, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul] at hrec
  rw [mul_sub, hrec, mul_phiScalingSquaring]; abel

end ScalingSquaringTelescope

/-! ### Scaling-and-Sum Algorithm, Matrix-Vector Loop, and Exact Telescoping -/

section ScalingSumAlgorithm

variable {𝔸 : Type*} [Semiring 𝔸] [Algebra ℚ 𝔸]

/-- Scaling-and-sum Taylor approximation of $\varphi_1(a)$ with Taylor degree `m` and scaling
parameter `s`: if `s = 0` then `phiTaylor m a`, else
`(s : ℚ)⁻¹ • (phiTaylor m y * ∑ j ∈ Finset.range s, expTaylor m y ^ j)` where `y = (s : ℚ)⁻¹ • a`.
-/
def phiScalingSum (a : 𝔸) (m s : ℕ) : 𝔸 :=
  if s = 0 then phiTaylor m a
  else
    let y := (s : ℚ)⁻¹ • a
    (s : ℚ)⁻¹ • (phiTaylor m y * ∑ j ∈ Finset.range s, expTaylor m y ^ j)

/-- Definitional unfolding of `phiScalingSum`. -/
theorem phiScalingSum_def (a : 𝔸) (m s : ℕ) :
    phiScalingSum a m s =
      if s = 0 then phiTaylor m a
      else
        let y := (s : ℚ)⁻¹ • a
        (s : ℚ)⁻¹ • (phiTaylor m y * ∑ j ∈ Finset.range s, expTaylor m y ^ j) := by rfl

@[simp, grind =]
theorem phiScalingSum_zero (a : 𝔸) (m : ℕ) :
    phiScalingSum a m 0 = phiTaylor m a := by simp [phiScalingSum_def]

@[simp, grind =]
theorem phiScalingSum_one (a : 𝔸) (m : ℕ) :
    phiScalingSum a m 1 = phiTaylor m a := by simp [phiScalingSum_def]

/-- Evaluation of `phiScalingSum` for positive scaling `1 ≤ s`. -/
theorem phiScalingSum_of_pos (a : 𝔸) (m : ℕ) {s : ℕ} (hs : 1 ≤ s) :
    phiScalingSum a m s =
      let y := (s : ℚ)⁻¹ • a
      (s : ℚ)⁻¹ • (phiTaylor m y * ∑ j ∈ Finset.range s, expTaylor m y ^ j) := by
  rw [phiScalingSum_def, ite_eq_right (fun h ↦ by omega)]

/-- Evaluation of `phiScalingSum` at `0` equals `1`. -/
@[simp, grind =]
theorem phiScalingSum_apply_zero (m s : ℕ) : phiScalingSum (0 : 𝔸) m s = 1 := by
  by_cases hs : s = 0
  · subst hs; simp
  · rw [phiScalingSum_of_pos _ _ (Nat.pos_of_ne_zero hs)]
    simp only [smul_zero, phiTaylor_apply_zero, expTaylor_apply_zero, one_pow, Finset.sum_const,
      Finset.card_range, one_mul, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hs : (s : ℚ) ≠ 0), one_smul]

/-- Commutation preservation for `phiScalingSum`. -/
theorem commute_phiScalingSum {a y : 𝔸} (h : Commute a y) (m s : ℕ) :
    Commute (phiScalingSum a m s) y := by
  by_cases hs : s = 0
  · subst hs; rw [phiScalingSum_zero]; exact commute_phiTaylor m h
  · rw [phiScalingSum_of_pos _ _ (Nat.pos_of_ne_zero hs)]
    refine ((commute_phiTaylor m (h.smul_left _)).mul_left ?_).smul_left _
    exact Commute.sum_left _ _ _ fun j _ ↦ (commute_expTaylor m (h.smul_left _)).pow_left j

/-- Every element `a` commutes with `phiScalingSum a m s`. -/
theorem commute_phiScalingSum_self (a : 𝔸) (m s : ℕ) :
    Commute (phiScalingSum a m s) a := commute_phiScalingSum (Commute.refl a) m s

end ScalingSumAlgorithm

section ScalingSumTelescope

private theorem sub_one_mul_sum_range_pow {𝔸 : Type*} [Ring 𝔸] (e : 𝔸) (s : ℕ) :
    (e - 1) * ∑ j ∈ Finset.range s, e ^ j = e ^ s - 1 := by
  rw [Finset.mul_sum]
  have hterm : (fun j : ℕ ↦ (e - 1) * e ^ j) = fun j : ℕ ↦ e ^ (j + 1) - e ^ j := by
    funext j; rw [sub_mul, one_mul, ← pow_succ']
  rw [Finset.sum_congr rfl fun j _ ↦ congr_fun hterm j, Finset.sum_range_sub, pow_zero]

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℚ 𝔸]

/-- **Exact left telescoping identity for `phiScalingSum`**: for `1 ≤ s`,
`a * phiScalingSum a m s = (expTaylor m ((s : ℚ)⁻¹ • a)) ^ s - 1`. -/
theorem mul_phiScalingSum (a : 𝔸) (m : ℕ) {s : ℕ} (hs : 1 ≤ s) :
    a * phiScalingSum a m s = expTaylor m ((s : ℚ)⁻¹ • a) ^ s - 1 := by
  rw [phiScalingSum_of_pos a m hs, Algebra.mul_smul_comm, ← mul_assoc, ← smul_mul_assoc,
    ← smul_mul_assoc,
    show ((s : ℚ)⁻¹ • a) * phiTaylor m ((s : ℚ)⁻¹ • a) = expTaylor m ((s : ℚ)⁻¹ • a) - 1 by
      rw [expTaylor_def, add_sub_cancel_right],
    sub_one_mul_sum_range_pow]

/-- **Exact right telescoping identity for `phiScalingSum`**: for `1 ≤ s`,
`phiScalingSum a m s * a = (expTaylor m ((s : ℚ)⁻¹ • a)) ^ s - 1`. -/
theorem phiScalingSum_mul (a : 𝔸) (m : ℕ) {s : ℕ} (hs : 1 ≤ s) :
    phiScalingSum a m s * a = expTaylor m ((s : ℚ)⁻¹ • a) ^ s - 1 := by
  rw [(commute_phiScalingSum_self a m s).eq, mul_phiScalingSum a m hs]

end ScalingSumTelescope

section MatrixScalingSum

variable {n R : Type*} [Fintype n] [DecidableEq n]

section SemiringMat

variable [Semiring R] [Algebra ℚ R]

/-- Recurrence iterate `b_i` for the scaling-and-sum matrix-vector algorithm:
`b_0 = phiTaylor m ((s : ℚ)⁻¹ • A) *ᵥ b` and
`b_{i+1} = expTaylor m ((s : ℚ)⁻¹ • A) *ᵥ b_i`. -/
def phiScalingSumIter (A : Matrix n n R) (b : n → R) (m s : ℕ) : ℕ → (n → R)
  | 0 => phiTaylor m ((s : ℚ)⁻¹ • A) *ᵥ b
  | i + 1 => expTaylor m ((s : ℚ)⁻¹ • A) *ᵥ phiScalingSumIter A b m s i

@[simp, grind =] theorem phiScalingSumIter_zero (A : Matrix n n R) (b : n → R) (m s : ℕ) :
    phiScalingSumIter A b m s 0 = phiTaylor m ((s : ℚ)⁻¹ • A) *ᵥ b := by rfl

@[simp, grind =] theorem phiScalingSumIter_succ (A : Matrix n n R) (b : n → R) (m s i : ℕ) :
    phiScalingSumIter A b m s (i + 1) =
      expTaylor m ((s : ℚ)⁻¹ • A) *ᵥ phiScalingSumIter A b m s i := by rfl

/-- Loop implementation of the scaling-and-sum matrix-vector algorithm computing
`(s : ℚ)⁻¹ • ∑ i ∈ Finset.range s, b_i` for `s ≥ 1` (and `phiTaylor m A *ᵥ b` for `s = 0`). -/
def phiScalingSumLoop (A : Matrix n n R) (b : n → R) (m s : ℕ) : n → R :=
  if s = 0 then phiTaylor m A *ᵥ b
  else (s : ℚ)⁻¹ • ∑ i ∈ Finset.range s, phiScalingSumIter A b m s i

/-- Definitional unfolding of `phiScalingSumLoop`. -/
theorem phiScalingSumLoop_def (A : Matrix n n R) (b : n → R) (m s : ℕ) :
    phiScalingSumLoop A b m s =
      if s = 0 then phiTaylor m A *ᵥ b
      else (s : ℚ)⁻¹ • ∑ i ∈ Finset.range s, phiScalingSumIter A b m s i := by rfl

@[simp, grind =] theorem phiScalingSumLoop_zero (A : Matrix n n R) (b : n → R) (m : ℕ) :
    phiScalingSumLoop A b m 0 = phiTaylor m A *ᵥ b := by simp [phiScalingSumLoop_def]

/-- Positive-step evaluation of `phiScalingSumLoop`. -/
theorem phiScalingSumLoop_of_pos (A : Matrix n n R) (b : n → R) (m : ℕ) {s : ℕ} (hs : 1 ≤ s) :
    phiScalingSumLoop A b m s =
      (s : ℚ)⁻¹ • ∑ i ∈ Finset.range s, phiScalingSumIter A b m s i := by
  rw [phiScalingSumLoop_def, ite_eq_right (fun h ↦ by omega)]

/-- Direct matrix-vector product `phiScalingSum A m s *ᵥ b`. -/
def phiScalingSumVec (A : Matrix n n R) (b : n → R) (m s : ℕ) : n → R :=
  phiScalingSum A m s *ᵥ b

/-- Definitional unfolding of `phiScalingSumVec`. -/
theorem phiScalingSumVec_def (A : Matrix n n R) (b : n → R) (m s : ℕ) :
    phiScalingSumVec A b m s = phiScalingSum A m s *ᵥ b := by rfl

@[simp, grind =] theorem phiScalingSumVec_zero (A : Matrix n n R) (b : n → R) (m : ℕ) :
    phiScalingSumVec A b m 0 = phiTaylor m A *ᵥ b := by simp [phiScalingSumVec_def]

@[simp, grind =] theorem phiScalingSumVec_one (A : Matrix n n R) (b : n → R) (m : ℕ) :
    phiScalingSumVec A b m 1 = phiTaylor m A *ᵥ b := by simp [phiScalingSumVec_def]

@[simp, grind =] theorem phiScalingSumVec_zero_vec (A : Matrix n n R) (m s : ℕ) :
    phiScalingSumVec A 0 m s = 0 := by simp [phiScalingSumVec_def]

@[simp, grind =] theorem phiScalingSumVec_zero_mat (b : n → R) (m s : ℕ) :
    phiScalingSumVec 0 b m s = b := by simp [phiScalingSumVec_def]

private theorem phiScalingSumIter_eq (A : Matrix n n R) (b : n → R) (m s i : ℕ) :
    phiScalingSumIter A b m s i =
      (phiTaylor m ((s : ℚ)⁻¹ • A) * expTaylor m ((s : ℚ)⁻¹ • A) ^ i) *ᵥ b := by
  let Y := (s : ℚ)⁻¹ • A
  have hcomm : Commute (expTaylor m Y) (phiTaylor m Y) :=
    commute_expTaylor m (commute_phiTaylor_self m Y).symm
  induction i with
  | zero => simp
  | succ k ih =>
    rw [phiScalingSumIter_succ, ih, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
      hcomm.eq, Matrix.mul_assoc, ← pow_succ']

/-- Exact equivalence between the iterative matrix-vector recurrence `phiScalingSumLoop` and
`phiScalingSumVec` for all `1 ≤ s`. -/
theorem phiScalingSumLoop_eq_phiScalingSumVec (A : Matrix n n R) (b : n → R) (m : ℕ)
    {s : ℕ} (hs : 1 ≤ s) :
    phiScalingSumLoop A b m s = phiScalingSumVec A b m s := by
  rw [phiScalingSumLoop_of_pos A b m hs, phiScalingSumVec_def, phiScalingSum_of_pos A m hs,
    Matrix.smul_mulVec]
  congr 1
  simp_rw [phiScalingSumIter_eq, ← Matrix.sum_mulVec, ← Matrix.mul_sum]

end SemiringMat

section RingMat

variable [Ring R] [Algebra ℚ R]

/-- **Exact telescoping identity for `phiScalingSumVec`**: for all `1 ≤ s`,
`A *ᵥ phiScalingSumVec A b m s = (expTaylor m ((s : ℚ)⁻¹ • A) ^ s - 1) *ᵥ b`. -/
theorem mulVec_phiScalingSumVec (A : Matrix n n R) (b : n → R) (m : ℕ) {s : ℕ} (hs : 1 ≤ s) :
    A *ᵥ phiScalingSumVec A b m s = (expTaylor m ((s : ℚ)⁻¹ • A) ^ s - 1) *ᵥ b := by
  rw [phiScalingSumVec_def, Matrix.mulVec_mulVec, mul_phiScalingSum A m hs]

/-- **Exact telescoping identity for matrix-vector `phiScalingSquaring`**: for all `s : ℕ`,
`A *ᵥ (phiScalingSquaring A m s *ᵥ b)` equals
`(expTaylor m (((2 ^ s : ℕ) : ℚ)⁻¹ • A) ^ (2 ^ s) - 1) *ᵥ b`. -/
theorem mulVec_phiScalingSquaring (A : Matrix n n R) (b : n → R) (m s : ℕ) :
    A *ᵥ (phiScalingSquaring A m s *ᵥ b) =
      (expTaylor m (((2 ^ s : ℕ) : ℚ)⁻¹ • A) ^ (2 ^ s) - 1) *ᵥ b := by
  rw [Matrix.mulVec_mulVec, mul_phiScalingSquaring]

end RingMat

end MatrixScalingSum

/-! ### Nontrivial `Fin 2` Witnesses -/

section Witnesses

private def ssFibMat : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 0 else 1

private theorem ssFibMat_pow_nonneg (k : ℕ) (i j : Fin 2) : 0 ≤ (ssFibMat ^ k) i j := by
  induction k generalizing i j with
  | zero => fin_cases i <;> fin_cases j <;> simp
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    refine Finset.sum_nonneg fun l _ ↦ mul_nonneg (ih i l) ?_
    fin_cases l <;> fin_cases j <;> norm_num [ssFibMat]

/-- Nontrivial `Fin 2` witness for `phiScalingSquaring` and `phiScalingSquaringLoop`:
on the non-diagonal, non-triangular matrix `ssFibMat`, `phiScalingSquaringLoop A 1 1` matches
`phiScalingSquaring A 1 1`, `s = 0` strictly differs from `s = 1`, and the exact telescoping
identity `A * phiScalingSquaring A 1 1 = (expTaylor 1 ((2 : ℚ)⁻¹ • A)) ^ 2 - 1 ≠ 0` holds. -/
theorem exists_nonDiag_phiScalingSquaring_fin_two :
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ,
      A 0 1 ≠ 0 ∧ A 1 0 ≠ 0 ∧
      phiScalingSquaringLoop A 1 1 = phiScalingSquaring A 1 1 ∧
      phiScalingSquaring A 1 0 ≠ phiScalingSquaring A 1 1 ∧
      A * phiScalingSquaring A 1 1 =
        (expTaylor 1 (((2 : ℕ) : ℚ)⁻¹ • A)) ^ 2 - 1 ∧
      A * phiScalingSquaring A 1 1 ≠ 0 := by
  refine ⟨ssFibMat, by simp [ssFibMat], by simp [ssFibMat],
    phiScalingSquaringLoop_eq_phiScalingSquaring ssFibMat 1 le_rfl, ?_, ?_, ?_⟩
  · intro heq
    have hent := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) heq
    rw [phiScalingSquaring_zero, phiScalingSquaring_eq] at hent
    simp only [pow_one, phiSquaringFactorProd_one, expTaylor_def, phiTaylor_def,
      Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
      Nat.factorial, Nat.reduceAdd, Nat.cast_ofNat, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Rat.smul_def, Rat.cast_inv,
      Rat.cast_ofNat] at hent; norm_num [ssFibMat] at hent
  · simpa only [pow_one] using mul_phiScalingSquaring ssFibMat 1 1
  · intro hzero
    have htel := mul_phiScalingSquaring ssFibMat 1 1
    rw [hzero, pow_one] at htel
    have hent := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1) htel.symm
    simp only [Matrix.sub_apply, sq, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply,
      zero_ne_one, ↓reduceIte, sub_zero, expTaylor_def, phiTaylor_def, Finset.sum_range_succ,
      Finset.range_zero, Finset.sum_empty, zero_add, pow_zero, pow_one, Nat.factorial,
      Nat.reduceAdd, Nat.cast_ofNat, Matrix.add_apply, Matrix.smul_apply, Rat.smul_def,
      Rat.cast_inv, Rat.cast_ofNat, Matrix.zero_apply] at hent; norm_num [ssFibMat] at hent

private theorem ssFibMat_phiSeries_entry_pos (j : ℕ) : 0 < phiSeries j ssFibMat 0 1 := by
  have hsum : HasSum (fun k : ℕ ↦ (((k + j).factorial : ℚ)⁻¹) • (ssFibMat ^ k) 0 1)
      (phiSeries j ssFibMat 0 1) := by
    simpa only [Matrix.smul_apply] using matrix_phiSeries_entry_hasSum j ssFibMat 0 1
  have hnn : ∀ k : ℕ, 0 ≤ (((k + j).factorial : ℚ)⁻¹) • (ssFibMat ^ k) 0 1 := fun k ↦ by
    rw [Rat.smul_def, Rat.cast_inv, Rat.cast_natCast]
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (ssFibMat_pow_nonneg k 0 1)
  have h1 : (0 : ℝ) < (((1 + j).factorial : ℚ)⁻¹) • (ssFibMat ^ 1) 0 1 := by
    rw [pow_one, Rat.smul_def, Rat.cast_inv, Rat.cast_natCast]
    exact mul_pos (inv_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos _))) (by norm_num [ssFibMat])
  exact (lt_of_lt_of_le h1 (hsum.summable.le_tsum 1 fun k _ ↦ hnn k)).trans_eq hsum.tsum_eq

/-- Nontrivial `Fin 2` witness for the $2 \times 2$ block matrix exponential identity
`exp_fromBlocks_one_zero_zero`. -/
theorem exists_nonDiag_exp_fromBlocks_fin_two :
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ,
      A 0 1 ≠ 0 ∧ A 1 0 ≠ 0 ∧
      NormedSpace.exp (Matrix.fromBlocks A (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0) =
        Matrix.fromBlocks (NormedSpace.exp A) (phiSeries 1 A) (0 : Matrix (Fin 2) (Fin 2) ℝ) 1 ∧
      (NormedSpace.exp
          (Matrix.fromBlocks A (1 : Matrix (Fin 2) (Fin 2) ℝ) (0 : Matrix (Fin 2) (Fin 2) ℝ) 0))
        (Sum.inl 0) (Sum.inr 1) ≠ 0 ∧
      NormedSpace.exp A ≠ 1 := by
  refine ⟨ssFibMat, by simp [ssFibMat], by simp [ssFibMat],
    exp_fromBlocks_one_zero_zero ssFibMat, ?_, ?_⟩
  · rw [exp_fromBlocks_one_zero_zero, Matrix.fromBlocks_apply₁₂]
    exact ne_of_gt (ssFibMat_phiSeries_entry_pos 1)
  · intro heq
    have hent := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1) heq
    have hpos : 0 < NormedSpace.exp ssFibMat 0 1 := by
      simpa only [matrix_phiSeries_zero] using ssFibMat_phiSeries_entry_pos 0
    rw [hent, Matrix.one_apply_ne zero_ne_one] at hpos
    exact lt_irrefl (0 : ℝ) hpos

/-- Nontrivial `Fin 2` witness for `phiScalingSumLoop`, `phiScalingSumVec`, and
`mulVec_phiScalingSumVec` at `m = 1, s = 2`. -/
theorem exists_nonDiag_phiScalingSumVec_fin_two :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (b : Fin 2 → ℝ),
      A 0 1 ≠ 0 ∧ A 1 0 ≠ 0 ∧
      phiScalingSumLoop A b 1 2 = phiScalingSumVec A b 1 2 ∧
      A *ᵥ phiScalingSumVec A b 1 2 = (expTaylor 1 ((2 : ℚ)⁻¹ • A) ^ 2 - 1) *ᵥ b ∧
      A *ᵥ phiScalingSumVec A b 1 2 ≠ 0 := by
  refine ⟨ssFibMat, fun _ ↦ 1, by simp [ssFibMat], by simp [ssFibMat],
    phiScalingSumLoop_eq_phiScalingSumVec ssFibMat (fun _ ↦ 1) 1 (by decide),
    mulVec_phiScalingSumVec ssFibMat (fun _ ↦ 1) 1 (by decide), ?_⟩
  rw [mulVec_phiScalingSumVec ssFibMat (fun _ ↦ 1) 1 (by decide)]
  intro hzero
  have hent := congrFun hzero 0
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.sub_apply, sq, Matrix.mul_apply,
    Matrix.one_apply, zero_ne_one, ↓reduceIte, sub_zero, mul_one, expTaylor_def, phiTaylor_def,
    Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero, pow_one,
    Nat.factorial, Nat.reduceAdd, Nat.cast_one, inv_one, one_smul, Nat.cast_ofNat,
    Matrix.add_apply, Matrix.smul_apply, Rat.smul_def, Rat.cast_inv, Rat.cast_ofNat,
    Pi.zero_apply] at hent
  norm_num [ssFibMat] at hent

end Witnesses

end PaperLib.NumericalAnalysis
