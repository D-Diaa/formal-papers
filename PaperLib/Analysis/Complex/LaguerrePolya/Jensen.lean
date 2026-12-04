module

public import PaperLib.Analysis.Complex.LaguerrePolya.Differential

import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Normed.Group.Tannery
import TauCeti.Analysis.Calculus.Deriv.Polynomial
import TauCeti.Analysis.Complex.IteratedDeriv

/-!
# Jensen Polynomials and Jensen's Characterization

This module introduces the complex and real Jensen polynomials (`PaperLib.Complex.jensenPolyC`,
`PaperLib.Complex.jensenPoly`) of functions `f : ℂ → ℂ`, establishes their differential-operator and
factorial-multiplier representations, proves locally uniform convergence on `ℂ` of the rescaled
Jensen approximants $J_n(f; z / n) \to f(z)$ for entire functions via Tannery dominated
convergence, and proves Jensen's characterization of the Laguerre–Pólya classes $\mathcal{LP}$,
$\mathcal{LP}_{\mathrm{I}}^-$, and $\mathcal{LP}_{\mathrm{I}}$.

## Main declarations

- Polynomial convergence helper:
  `PaperLib.Polynomial.tendstoLocallyUniformlyOn_aeval_of_tendsto_coeff`.
- Complex and real Jensen polynomials: `PaperLib.Complex.jensenPolyC`,
  `PaperLib.Complex.jensenPolyC_def`,
  `PaperLib.Complex.jensenPoly`, `PaperLib.Complex.jensenPoly_def`,
  `PaperLib.Complex.coeff_jensenPolyC`,
  `PaperLib.Complex.coeff_jensenPoly`, `PaperLib.Complex.natDegree_jensenPolyC_le`,
  `PaperLib.Complex.natDegree_jensenPoly_le`, `PaperLib.Complex.jensenPolyC_zero_right`,
  `PaperLib.Complex.jensenPolyC_zero_left`, `PaperLib.Complex.jensenPoly_zero_right`,
  `PaperLib.Complex.jensenPoly_zero_left`, `PaperLib.Complex.jensenPolyC_smul`,
  `PaperLib.Complex.jensenPoly_smul_real`,
  `PaperLib.Complex.jensenPolyC_comp_neg`, `PaperLib.Complex.jensenPoly_comp_neg`,
  `PaperLib.Complex.map_jensenPoly_eq_jensenPolyC`,
  `PaperLib.Complex.aeval_jensenPoly_eq_eval_jensenPolyC`.
- Differential-operator, multiplier, and locally uniform approximation theorems:
  `PaperLib.Complex.eval_jensenPolyC_eq_diffOp`, `PaperLib.Complex.eval_jensenPolyC_div_eq_diffOp`,
  `PaperLib.Complex.jensenPolyC_eval_eq_factorialMultiplierTransform`,
  `PaperLib.Complex.jensenPoly_aeval_eq_factorialMultiplierTransform`,
  `PaperLib.Complex.jensenPolyC_exp`, `PaperLib.Complex.jensenPoly_exp`,
  `PaperLib.Complex.tendstoLocallyUniformlyOn_jensenPolyC_div`,
  `PaperLib.Complex.tendstoLocallyUniformlyOn_jensenPoly_div`.
- Jensen's characterization of the Laguerre–Pólya classes:
  `PaperLib.Complex.IsLaguerrePolya.splits_jensenPoly`,
  `PaperLib.Complex.IsLaguerrePolyaINeg.isNonposRoots_jensenPoly`,
  `PaperLib.Complex.isLaguerrePolya_iff_forall_splits_jensenPoly`,
  `PaperLib.Complex.isLaguerrePolyaINeg_iff_forall_isNonposRoots_jensenPoly`,
  `PaperLib.Complex.isLaguerrePolyaI_iff_forall_isNonposRoots_jensenPoly`,
  `PaperLib.Complex.isLaguerrePolyaI_iff_forall_jensenPoly`.
-/

public section

open Filter Topology
open scoped Polynomial

/-! ### 1. Coefficientwise locally uniform convergence of bounded-degree polynomials -/

namespace PaperLib.Polynomial

open _root_.Polynomial

/-- If a family of real polynomials `Q` of uniformly bounded degree `≤ d` converges
coefficientwise to `Q_lim` (also of degree `≤ d`) along a filter `l`, then the complex polynomial
functions `z ↦ aeval z (Q m)` converge locally uniformly on `ℂ` to `z ↦ aeval z Q_lim`. -/
theorem tendstoLocallyUniformlyOn_aeval_of_tendsto_coeff {ι : Type*} {l : Filter ι}
    {Q : ι → ℝ[X]} {Q_lim : ℝ[X]} {d : ℕ}
    (hQ : ∀ m, (Q m).natDegree ≤ d) (hQ_lim : Q_lim.natDegree ≤ d)
    (hcoeff : ∀ k ≤ d, Tendsto (fun m ↦ (Q m).coeff k) l (𝓝 (Q_lim.coeff k))) :
    TendstoLocallyUniformlyOn (fun m (z : ℂ) ↦ aeval z (Q m))
      (fun z : ℂ ↦ aeval z Q_lim) l Set.univ := by
  have haeval_eq : ∀ (p : ℝ[X]), p.natDegree ≤ d → ∀ z : ℂ,
      aeval z p = ∑ k ∈ Finset.range (d + 1), ((p.coeff k : ℝ) : ℂ) * z ^ k := by
    intro p hp z
    conv_lhs => rw [as_sum_range_C_mul_X_pow' p (Nat.lt_succ_of_le hp)]
    rw [map_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [map_mul, aeval_C, map_pow, aeval_X, Complex.coe_algebraMap]
  rw [PaperLib.Complex.tendstoLocallyUniformlyOn_univ_iff_forall_isCompact]
  intro K hK
  have hsum : ∀ n ≤ d + 1, TendstoUniformlyOn
      (fun m (z : ℂ) ↦ ∑ k ∈ Finset.range n, (((Q m).coeff k : ℝ) : ℂ) * z ^ k)
      (fun z : ℂ ↦ ∑ k ∈ Finset.range n, ((Q_lim.coeff k : ℝ) : ℂ) * z ^ k) l K := by
    intro n hn
    induction n with
    | zero =>
      rw [Metric.tendstoUniformlyOn_iff]
      exact fun _ hε ↦ Eventually.of_forall fun _ _ _ ↦ by simpa using hε
    | succ k ih =>
      obtain ⟨R, hKR⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp hK.isBounded
      set M : ℝ := max (R ^ k) 1
      have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
      have hterm : TendstoUniformlyOn
          (fun m (z : ℂ) ↦ (((Q m).coeff k : ℝ) : ℂ) * z ^ k)
          (fun z : ℂ ↦ ((Q_lim.coeff k : ℝ) : ℂ) * z ^ k) l K := by
        rw [Metric.tendstoUniformlyOn_iff]
        intro ε hε
        refine (Metric.tendsto_nhds.mp (hcoeff k (by omega)) (ε / M) (div_pos hε hM_pos)).mono
          fun m hm z hz ↦ ?_
        have hzk : ‖z‖ ^ k ≤ M := (pow_le_pow_left₀ (norm_nonneg z)
          (mem_closedBall_zero_iff.mp (hKR hz)) k).trans (le_max_left _ _)
        rw [dist_eq_norm, ← sub_mul, norm_mul, norm_pow, ← Complex.ofReal_sub,
          Complex.norm_real, Real.norm_eq_abs, ← Real.dist_eq, dist_comm]
        exact (mul_le_mul_of_nonneg_left hzk dist_nonneg).trans_lt
          ((mul_lt_mul_of_pos_right hm hM_pos).trans_eq (div_mul_cancel₀ ε hM_pos.ne'))
      simp only [Finset.sum_range_succ]
      exact (ih (by omega)).add hterm
  exact ((hsum (d + 1) le_rfl).congr (Eventually.of_forall fun m z _ ↦
    (haeval_eq (Q m) (hQ m) z).symm)).congr_right fun z _ ↦ (haeval_eq Q_lim hQ_lim z).symm

end PaperLib.Polynomial

/-! ### 2. Complex and real Jensen polynomials -/

namespace PaperLib.Complex

open _root_.Complex

section JensenDefs

/-- The `n`-th complex Jensen polynomial of `f : ℂ → ℂ`, defined by
$J_n(f; X) = \sum_{k=0}^n \binom{n}{k} f^{(k)}(0) X^k \in \mathbb{C}[X]$. -/
noncomputable def jensenPolyC (f : ℂ → ℂ) (n : ℕ) : ℂ[X] :=
  ∑ k ∈ Finset.range (n + 1),
    Polynomial.C ((n.choose k : ℂ) * iteratedDeriv k f 0) * Polynomial.X ^ k

/-- Definitional expansion of `PaperLib.Complex.jensenPolyC`. -/
lemma jensenPolyC_def (f : ℂ → ℂ) (n : ℕ) :
    jensenPolyC f n = ∑ k ∈ Finset.range (n + 1),
      Polynomial.C ((n.choose k : ℂ) * iteratedDeriv k f 0) * Polynomial.X ^ k := by rfl

/-- The `n`-th real Jensen polynomial of `f : ℂ → ℂ`, defined by
$J_n(f; X) = \sum_{k=0}^n \binom{n}{k} \mathrm{Re}(f^{(k)}(0)) X^k \in \mathbb{R}[X]$. -/
noncomputable def jensenPoly (f : ℂ → ℂ) (n : ℕ) : ℝ[X] :=
  ∑ k ∈ Finset.range (n + 1),
    Polynomial.C ((n.choose k : ℝ) * (iteratedDeriv k f 0).re) * Polynomial.X ^ k

/-- Definitional expansion of `PaperLib.Complex.jensenPoly`. -/
lemma jensenPoly_def (f : ℂ → ℂ) (n : ℕ) :
    jensenPoly f n = ∑ k ∈ Finset.range (n + 1),
      Polynomial.C ((n.choose k : ℝ) * (iteratedDeriv k f 0).re) * Polynomial.X ^ k := by rfl

/-- Unconditional `k`-th coefficient formula for `PaperLib.Complex.jensenPolyC`: for `n < k`,
`Nat.choose n k = 0` makes both sides zero. -/
@[simp, grind =]
lemma coeff_jensenPolyC (f : ℂ → ℂ) (n k : ℕ) :
    (jensenPolyC f n).coeff k = (n.choose k : ℂ) * iteratedDeriv k f 0 := by
  rw [jensenPolyC_def, Polynomial.finsetSum_coeff]
  simp only [Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coeff_monomial_apply,
    Finset.sum_ite_eq', Finset.mem_range]
  split_ifs with hk
  · rfl
  · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul]

/-- Unconditional `k`-th coefficient formula for `PaperLib.Complex.jensenPoly`: for `n < k`,
`Nat.choose n k = 0` makes both sides zero. -/
@[simp, grind =]
lemma coeff_jensenPoly (f : ℂ → ℂ) (n k : ℕ) :
    (jensenPoly f n).coeff k = (n.choose k : ℝ) * (iteratedDeriv k f 0).re := by
  rw [jensenPoly_def, Polynomial.finsetSum_coeff]
  simp only [Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coeff_monomial_apply,
    Finset.sum_ite_eq', Finset.mem_range]
  split_ifs with hk
  · rfl
  · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul]

/-- The complex Jensen polynomial `jensenPolyC f n` has degree at most `n`. -/
lemma natDegree_jensenPolyC_le (f : ℂ → ℂ) (n : ℕ) : (jensenPolyC f n).natDegree ≤ n :=
  Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ by
    simp [Nat.choose_eq_zero_of_lt hk]

/-- The real Jensen polynomial `jensenPoly f n` has degree at most `n`. -/
lemma natDegree_jensenPoly_le (f : ℂ → ℂ) (n : ℕ) : (jensenPoly f n).natDegree ≤ n :=
  Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ by
    simp [Nat.choose_eq_zero_of_lt hk]

/-- The `0`-th complex Jensen polynomial of `f` is the constant polynomial `C (f 0)`. -/
@[simp, grind =]
lemma jensenPolyC_zero_right (f : ℂ → ℂ) : jensenPolyC f 0 = Polynomial.C (f 0) := by
  ext k; cases k <;> simp

/-- Every complex Jensen polynomial of the zero function is `0`. -/
@[simp, grind =]
lemma jensenPolyC_zero_left (n : ℕ) : jensenPolyC 0 n = 0 := by
  ext k; change (jensenPolyC (fun _ : ℂ ↦ (0 : ℂ)) n).coeff k = 0; simp

/-- The `0`-th real Jensen polynomial of `f` is the constant polynomial `C (f 0).re`. -/
@[simp, grind =]
lemma jensenPoly_zero_right (f : ℂ → ℂ) : jensenPoly f 0 = Polynomial.C (f 0).re := by
  ext k; cases k <;> simp

/-- Every real Jensen polynomial of the zero function is `0`. -/
@[simp, grind =]
lemma jensenPoly_zero_left (n : ℕ) : jensenPoly 0 n = 0 := by
  ext k; change (jensenPoly (fun _ : ℂ ↦ (0 : ℂ)) n).coeff k = 0; simp

/-- Complex scalar multiplication pulls out of `PaperLib.Complex.jensenPolyC`. -/
lemma jensenPolyC_smul (c : ℂ) (f : ℂ → ℂ) (n : ℕ) :
    jensenPolyC (fun z ↦ c * f z) n = Polynomial.C c * jensenPolyC f n := by
  ext k
  have hsmul : (fun z : ℂ ↦ c * f z) = c • f := rfl
  rw [coeff_jensenPolyC, Polynomial.coeff_C_mul, coeff_jensenPolyC, hsmul,
    iteratedDeriv_const_smul_field, smul_eq_mul]
  ring

/-- Real scalar multiplication pulls out of `PaperLib.Complex.jensenPoly`. -/
lemma jensenPoly_smul_real (c : ℝ) (f : ℂ → ℂ) (n : ℕ) :
    jensenPoly (fun z ↦ (c : ℂ) * f z) n = Polynomial.C c * jensenPoly f n := by
  ext k
  have hsmul : (fun z : ℂ ↦ (c : ℂ) * f z) = (c : ℂ) • f := rfl
  rw [coeff_jensenPoly, Polynomial.coeff_C_mul, coeff_jensenPoly, hsmul,
    iteratedDeriv_const_smul_field, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  ring

/-- Precomposing `f` with negation composes `PaperLib.Complex.jensenPolyC` with `-X`. -/
theorem jensenPolyC_comp_neg (f : ℂ → ℂ) (n : ℕ) :
    jensenPolyC (fun z ↦ f (-z)) n = (jensenPolyC f n).comp (-Polynomial.X) := by
  rw [show (-Polynomial.X : ℂ[X]) = Polynomial.C (-1 : ℂ) * Polynomial.X by simp]
  ext k
  rw [coeff_jensenPolyC, Polynomial.comp_C_mul_X_coeff, coeff_jensenPolyC,
    iteratedDeriv_comp_neg, neg_zero, smul_eq_mul]
  ring

/-- Precomposing `f` with negation composes `PaperLib.Complex.jensenPoly` with `-X`. -/
theorem jensenPoly_comp_neg (f : ℂ → ℂ) (n : ℕ) :
    jensenPoly (fun z ↦ f (-z)) n = (jensenPoly f n).comp (-Polynomial.X) := by
  rw [show (-Polynomial.X : ℝ[X]) = Polynomial.C (-1 : ℝ) * Polynomial.X by simp]
  ext k
  have hpow : (-1 : ℂ) ^ k = (((-1 : ℝ) ^ k : ℝ) : ℂ) := by push_cast; rfl
  rw [coeff_jensenPoly, Polynomial.comp_C_mul_X_coeff, coeff_jensenPoly,
    iteratedDeriv_comp_neg, neg_zero, smul_eq_mul, hpow, Complex.re_ofReal_mul]
  ring

/-- For a real-entire function `f`, mapping `jensenPoly f n` along `algebraMap ℝ ℂ` recovers
`jensenPolyC f n`. -/
theorem map_jensenPoly_eq_jensenPolyC {f : ℂ → ℂ} (hf : IsRealEntire f) (n : ℕ) :
    (jensenPoly f n).map (algebraMap ℝ ℂ) = jensenPolyC f n := by
  ext k
  rw [Polynomial.coeff_map, coeff_jensenPoly, coeff_jensenPolyC, Complex.coe_algebraMap,
    Complex.ofReal_mul, Complex.ofReal_natCast, ← hf.iteratedDeriv_zero_re k]

/-- For a real-entire function `f`, evaluating `jensenPoly f n` at `z : ℂ` via `Polynomial.aeval`
equals `(jensenPolyC f n).eval z`. -/
theorem aeval_jensenPoly_eq_eval_jensenPolyC {f : ℂ → ℂ} (hf : IsRealEntire f) (n : ℕ) (z : ℂ) :
    Polynomial.aeval z (jensenPoly f n) = (jensenPolyC f n).eval z := by
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, map_jensenPoly_eq_jensenPolyC hf]

end JensenDefs

/-! ### 3. Differential-operator representation, multiplier identity, and rescaled convergence -/

section JensenApprox

/-- Evaluating `jensenPolyC f n` at `z` equals `PaperLib.Polynomial.diffOp ((1 + X) ^ n) z f 0`. -/
theorem eval_jensenPolyC_eq_diffOp (f : ℂ → ℂ) (n : ℕ) (z : ℂ) :
    (jensenPolyC f n).eval z = PaperLib.Polynomial.diffOp ((1 + Polynomial.X) ^ n) z f 0 := by
  have hdeg1 : (1 + Polynomial.X : ℂ[X]).natDegree = 1 := by compute_degree!
  have hdeg : ((1 + Polynomial.X : ℂ[X]) ^ n).natDegree = n := by
    rw [Polynomial.natDegree_pow, hdeg1, mul_one]
  rw [jensenPolyC_def, Polynomial.eval_finsetSum, PaperLib.Polynomial.diffOp_def, hdeg]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.coeff_one_add_X_pow]
  ring

/-- For `1 ≤ n`, evaluating `jensenPolyC f n` at `z / n` equals
`PaperLib.Polynomial.diffOp ((1 + C (n : ℂ)⁻¹ * X) ^ n) z f 0`. -/
theorem eval_jensenPolyC_div_eq_diffOp (f : ℂ → ℂ) {n : ℕ} (hn : 1 ≤ n) (z : ℂ) :
    (jensenPolyC f n).eval (z / (n : ℂ)) =
      PaperLib.Polynomial.diffOp ((1 + Polynomial.C (n : ℂ)⁻¹ * Polynomial.X) ^ n) z f 0 := by
  have hn_ne : n ≠ 0 := by omega
  have hcomp : (1 + Polynomial.C (n : ℂ)⁻¹ * Polynomial.X : ℂ[X]) ^ n =
      ((1 + Polynomial.X : ℂ[X]) ^ n).comp (Polynomial.C (n : ℂ)⁻¹ * Polynomial.X) := by
    rw [Polynomial.pow_comp, Polynomial.add_comp, Polynomial.one_comp, Polynomial.X_comp]
  have hdeg1 : (1 + Polynomial.C (n : ℂ)⁻¹ * Polynomial.X : ℂ[X]).natDegree = 1 := by
    compute_degree!
  have hdeg : ((1 + Polynomial.C (n : ℂ)⁻¹ * Polynomial.X : ℂ[X]) ^ n).natDegree = n := by
    rw [Polynomial.natDegree_pow, hdeg1, mul_one]
  rw [jensenPolyC_def, Polynomial.eval_finsetSum, PaperLib.Polynomial.diffOp_def, hdeg]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hcomp, Polynomial.comp_C_mul_X_coeff, Polynomial.coeff_one_add_X_pow,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    div_eq_mul_inv, mul_pow]
  ring

/-- For every complex polynomial `P : ℂ[X]`, `jensenPolyC (fun z ↦ P.eval z) n` coincides with
`PaperLib.Polynomial.factorialMultiplierTransform ((1 + X) ^ n) P`. -/
theorem jensenPolyC_eval_eq_factorialMultiplierTransform (P : ℂ[X]) (n : ℕ) :
    jensenPolyC (fun z ↦ P.eval z) n =
      PaperLib.Polynomial.factorialMultiplierTransform ((1 + Polynomial.X) ^ n) P := by
  ext k
  rw [coeff_jensenPolyC, Polynomial.iteratedDeriv_eval_zero,
    PaperLib.Polynomial.coeff_factorialMultiplierTransform, Polynomial.coeff_one_add_X_pow]
  ring

/-- For every real polynomial `P : ℝ[X]`, `jensenPoly (fun z ↦ aeval z P) n` coincides with
`PaperLib.Polynomial.factorialMultiplierTransform ((1 + X) ^ n) P`. -/
theorem jensenPoly_aeval_eq_factorialMultiplierTransform (P : ℝ[X]) (n : ℕ) :
    jensenPoly (fun z ↦ Polynomial.aeval z P) n =
      PaperLib.Polynomial.factorialMultiplierTransform ((1 + Polynomial.X) ^ n) P := by
  have heq : (fun z : ℂ ↦ Polynomial.aeval z P) =
      fun z : ℂ ↦ (P.map (algebraMap ℝ ℂ)).eval z := by
    ext z; rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
  ext k
  rw [coeff_jensenPoly, heq, Polynomial.iteratedDeriv_eval_zero, Polynomial.coeff_map,
    Complex.coe_algebraMap, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re,
    PaperLib.Polynomial.coeff_factorialMultiplierTransform, Polynomial.coeff_one_add_X_pow]
  ring

private lemma iteratedDeriv_exp_eq (k : ℕ) : iteratedDeriv k Complex.exp = Complex.exp := by
  induction k with
  | zero => simp
  | succ k ih => rw [iteratedDeriv_succ, ih, Complex.deriv_exp]

/-- The `n`-th complex Jensen polynomial of `Complex.exp` is `(1 + X) ^ n`. -/
theorem jensenPolyC_exp (n : ℕ) :
    jensenPolyC Complex.exp n = (1 + Polynomial.X) ^ n := by
  ext k
  rw [coeff_jensenPolyC, iteratedDeriv_exp_eq, Complex.exp_zero, mul_one,
    Polynomial.coeff_one_add_X_pow]

/-- The `n`-th real Jensen polynomial of `Complex.exp` is `(1 + X) ^ n`. -/
theorem jensenPoly_exp (n : ℕ) :
    jensenPoly Complex.exp n = (1 + Polynomial.X) ^ n := by
  ext k
  rw [coeff_jensenPoly, iteratedDeriv_exp_eq, Complex.exp_zero, Complex.one_re, mul_one,
    Polynomial.coeff_one_add_X_pow]

private noncomputable def jensenMultiplier (m k : ℕ) : ℝ :=
  (m.descFactorial k : ℝ) / (m : ℝ) ^ k

private lemma jensenMultiplier_nonneg (m k : ℕ) : 0 ≤ jensenMultiplier m k := by
  unfold jensenMultiplier; positivity

private lemma jensenMultiplier_le_one {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    jensenMultiplier m k ≤ 1 := by
  unfold jensenMultiplier
  rw [div_le_one (pow_pos (by positivity : (0 : ℝ) < m) k)]
  exact_mod_cast Nat.descFactorial_le_pow m k

private lemma jensenMultiplier_eq_zero_of_lt {m k : ℕ} (hmk : m < k) :
    jensenMultiplier m k = 0 := by
  unfold jensenMultiplier; rw [Nat.descFactorial_eq_zero_iff_lt.mpr hmk, Nat.cast_zero, zero_div]

private lemma tendsto_jensenMultiplier_succ (k : ℕ) :
    Tendsto (fun n : ℕ ↦ jensenMultiplier (n + 1) k) atTop (𝓝 1) := by
  induction k with
  | zero => simp [jensenMultiplier]
  | succ k ih =>
    have hfactor : Tendsto (fun n : ℕ ↦ 1 - (k : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 1) := by
      have hdiv : Tendsto (fun n : ℕ ↦ (k : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using tendsto_const_nhds.sub hdiv
    refine (by simpa using hfactor.mul ih :
        Tendsto (fun n : ℕ ↦ (1 - (k : ℝ) / ((n : ℝ) + 1)) * jensenMultiplier (n + 1) k)
          atTop (𝓝 1)).congr' ?_
    filter_upwards [eventually_ge_atTop k] with n hn
    have hn_pos : ((n : ℝ) + 1) ≠ 0 := by positivity
    have hsub : ((n + 1 - k : ℕ) : ℝ) = (n : ℝ) + 1 - (k : ℝ) := by
      exact_mod_cast Nat.cast_sub (Nat.le_succ_of_le hn)
    unfold jensenMultiplier
    rw [Nat.descFactorial_succ, Nat.cast_mul, hsub, Nat.cast_add_one, pow_succ']
    field_simp [hn_pos]

/-- **Locally uniform convergence of rescaled complex Jensen approximants**: for any entire
function `f : ℂ → ℂ`, the rescaled Jensen polynomials `(jensenPolyC f (n + 1)).eval (z / (n + 1))`
converge locally uniformly on `ℂ` to `f`. -/
theorem tendstoLocallyUniformlyOn_jensenPolyC_div {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    TendstoLocallyUniformlyOn
      (fun (n : ℕ) (z : ℂ) ↦ (jensenPolyC f (n + 1)).eval (z / ((n : ℂ) + 1)))
      f atTop Set.univ := by
  rw [tendstoLocallyUniformlyOn_univ_iff_forall_isCompact]
  intro K hK
  obtain ⟨R, hKR⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp hK.isBounded
  set R₀ : ℝ := max R 1
  have hR₀_nonneg : 0 ≤ R₀ := le_trans zero_le_one (le_max_right R 1)
  have hK_R₀ : ∀ z ∈ K, ‖z‖ ≤ R₀ := fun z hz ↦
    (mem_closedBall_zero_iff.mp (hKR hz)).trans (le_max_left R 1)
  let a : ℕ → ℂ := fun k ↦ (k.factorial : ℂ)⁻¹ * iteratedDeriv k f 0
  let bound : ℕ → ℝ := fun k ↦ ‖a k‖ * R₀ ^ k
  have hbound_nonneg : ∀ k, 0 ≤ bound k := fun k ↦ mul_nonneg (norm_nonneg _) (by positivity)
  have hsum_bound : Summable bound := by
    have hts := (Complex.hasSum_taylorSeries_of_entire hf 0 (R₀ : ℂ)).summable.norm
    refine hts.congr fun k ↦ ?_
    simp only [bound, a, sub_zero, smul_eq_mul, norm_mul, norm_inv, Complex.norm_natCast,
      norm_pow, Complex.norm_real, Real.norm_of_nonneg hR₀_nonneg]
    ring
  let err : ℕ → ℝ := fun n ↦ ∑' k : ℕ, (1 - jensenMultiplier (n + 1) k) * bound k
  have herr_tendsto : Tendsto err atTop (𝓝 0) := by
    have hdom := tendsto_tsum_of_dominated_convergence (G := ℝ)
      (f := fun (n : ℕ) (k : ℕ) ↦ (1 - jensenMultiplier (n + 1) k) * bound k)
      (g := fun _ ↦ 0) hsum_bound
      (fun k ↦ by
        have h1 : Tendsto (fun n : ℕ ↦ 1 - jensenMultiplier (n + 1) k) atTop (𝓝 (1 - 1)) :=
          tendsto_const_nhds.sub (tendsto_jensenMultiplier_succ k)
        simpa using h1.mul_const (bound k))
      (Eventually.of_forall fun n k ↦ by
        have hμ0 := jensenMultiplier_nonneg (n + 1) k
        have hμ1 := jensenMultiplier_le_one (Nat.succ_le_succ (Nat.zero_le n)) k
        rw [Real.norm_of_nonneg (mul_nonneg (by linarith) (hbound_nonneg k))]
        exact mul_le_of_le_one_left (hbound_nonneg k) (by linarith))
    simpa [err] using hdom
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  refine (herr_tendsto.eventually (gt_mem_nhds hε)).mono fun n hn z hz ↦ ?_
  set m : ℕ := n + 1
  have hm1 : 1 ≤ m := Nat.succ_le_succ (Nat.zero_le n)
  have hzR₀ : ‖z‖ ≤ R₀ := hK_R₀ z hz
  let gz : ℕ → ℂ := fun k ↦ a k * z ^ k
  have hgz_norm : ∀ k, ‖gz k‖ ≤ bound k := fun k ↦ by
    simp only [gz, bound, norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hzR₀ k) (norm_nonneg _)
  have hgz_sum : Summable gz :=
    Summable.of_norm (hsum_bound.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hgz_norm)
  have hfz : ∑' k : ℕ, gz k = f z := by
    simpa [gz, a] using Complex.taylorSeries_eq_of_entire' 0 z hf
  have hterm_eq : ∀ k : ℕ,
      (m.choose k : ℂ) * iteratedDeriv k f 0 * (z / (m : ℂ)) ^ k =
        (jensenMultiplier m k : ℂ) * gz k := fun k ↦ by
    have hfac_ne : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    have hdesc : (m.descFactorial k : ℂ) = (k.factorial : ℂ) * (m.choose k : ℂ) := by
      exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose m k
    simp only [jensenMultiplier, gz, a, Complex.ofReal_div, Complex.ofReal_pow,
      Complex.ofReal_natCast, div_pow, hdesc]
    field_simp [hfac_ne]
  have heval_eq : (jensenPolyC f m).eval (z / (m : ℂ)) =
      ∑' k : ℕ, (jensenMultiplier m k : ℂ) * gz k := by
    rw [jensenPolyC_def, Polynomial.eval_finsetSum,
      tsum_eq_sum (s := Finset.range (m + 1)) fun k hk ↦ by
        rw [Finset.mem_range, not_lt] at hk
        rw [jensenMultiplier_eq_zero_of_lt hk, Complex.ofReal_zero, zero_mul]]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, hterm_eq]
  have hμgz_sum : Summable (fun k ↦ (jensenMultiplier m k : ℂ) * gz k) :=
    summable_of_ne_finset_zero (s := Finset.range (m + 1)) fun k hk ↦ by
      rw [Finset.mem_range, not_lt] at hk
      rw [jensenMultiplier_eq_zero_of_lt hk, Complex.ofReal_zero, zero_mul]
  have h1μ_norm : ∀ k, ‖(1 : ℂ) - (jensenMultiplier m k : ℂ)‖ * ‖gz k‖ ≤
      (1 - jensenMultiplier m k) * bound k := fun k ↦ by
    have hμ1 := jensenMultiplier_le_one hm1 k
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_of_nonneg (by linarith)]
    exact mul_le_mul_of_nonneg_left (hgz_norm k) (by linarith)
  have herr_sum : Summable (fun k ↦ (1 - jensenMultiplier m k) * bound k) :=
    hsum_bound.of_nonneg_of_le
      (fun k ↦ mul_nonneg (by linarith [jensenMultiplier_le_one hm1 k]) (hbound_nonneg k))
      (fun k ↦ mul_le_of_le_one_left (hbound_nonneg k) (by linarith [jensenMultiplier_nonneg m k]))
  have hdiff_sum : Summable (fun k ↦ ‖(1 - (jensenMultiplier m k : ℂ)) * gz k‖) :=
    herr_sum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ by rw [norm_mul]; exact h1μ_norm k
  have hm_cast : ((n : ℂ) + 1) = (m : ℂ) := by push_cast [m]; rfl
  calc
    dist (f z) ((jensenPolyC f m).eval (z / ((n : ℂ) + 1)))
      = ‖f z - (jensenPolyC f m).eval (z / (m : ℂ))‖ := by rw [dist_eq_norm, hm_cast]
    _ = ‖∑' k : ℕ, ((1 - (jensenMultiplier m k : ℂ)) * gz k)‖ := by
      rw [← hfz, heval_eq, ← hgz_sum.tsum_sub hμgz_sum]
      exact congrArg norm (tsum_congr fun k ↦ by ring)
    _ ≤ ∑' k : ℕ, ‖(1 - (jensenMultiplier m k : ℂ)) * gz k‖ :=
      norm_tsum_le_tsum_norm hdiff_sum
    _ ≤ err n := hdiff_sum.tsum_le_tsum (fun k ↦ by rw [norm_mul]; exact h1μ_norm k) herr_sum
    _ < ε := hn

/-- **Locally uniform convergence of rescaled real Jensen approximants**: for any real-entire
function `f : ℂ → ℂ`, the rescaled real Jensen polynomials
`aeval z ((jensenPoly f (n + 1)).comp (C ((n + 1)⁻¹) * X))` converge locally uniformly on `ℂ`
to `f`. -/
theorem tendstoLocallyUniformlyOn_jensenPoly_div {f : ℂ → ℂ} (hf : IsRealEntire f) :
    TendstoLocallyUniformlyOn
      (fun (n : ℕ) (z : ℂ) ↦
        Polynomial.aeval z ((jensenPoly f (n + 1)).comp (Polynomial.C (((n : ℝ) + 1)⁻¹) *
          Polynomial.X)))
      f atTop Set.univ := by
  refine (tendstoLocallyUniformlyOn_jensenPolyC_div hf.differentiable).congr fun n z _ ↦ ?_
  dsimp only
  rw [Polynomial.aeval_comp, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
    aeval_jensenPoly_eq_eval_jensenPolyC hf, Complex.coe_algebraMap, Complex.ofReal_inv,
    Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_one, div_eq_inv_mul]

end JensenApprox

/-! ### 4. Jensen's characterization of the Laguerre–Pólya classes -/

section JensenCharacterization

private lemma tendstoLocallyUniformlyOn_iteratedDeriv_univ {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ}
    (hF : ∀ m, Differentiable ℂ (F m))
    (hconv : TendstoLocallyUniformlyOn F f atTop Set.univ) (k : ℕ) :
    TendstoLocallyUniformlyOn (fun m ↦ iteratedDeriv k (F m)) (iteratedDeriv k f)
      atTop Set.univ := by
  induction k with
  | zero => simpa using hconv
  | succ k ih =>
    have hF_k : ∀ᶠ m in atTop, DifferentiableOn ℂ (iteratedDeriv k (F m)) Set.univ :=
      Eventually.of_forall fun m ↦ ((hF m).iteratedDeriv k).differentiableOn
    simpa [iteratedDeriv_succ, Function.comp_def] using ih.deriv hF_k isOpen_univ

private lemma isNonposRoots_one_add_X_pow (n : ℕ) :
    PaperLib.Polynomial.IsNonposRoots ((1 + Polynomial.X : ℝ[X]) ^ n) := by
  rw [add_comm, ← Polynomial.C_1]
  exact (PaperLib.Polynomial.isNonposRoots_X_add_C zero_le_one).pow n

private lemma tendstoLocallyUniformlyOn_aeval_jensenPoly_of_tendsto {p : ℕ → ℝ[X]} {f : ℂ → ℂ}
    (hconv : TendstoLocallyUniformlyOn (fun m z ↦ Polynomial.aeval z (p m)) f atTop Set.univ)
    (n : ℕ) :
    TendstoLocallyUniformlyOn
      (fun m (z : ℂ) ↦ Polynomial.aeval z (jensenPoly (fun w ↦ Polynomial.aeval w (p m)) n))
      (fun z : ℂ ↦ Polynomial.aeval z (jensenPoly f n)) atTop Set.univ := by
  refine PaperLib.Polynomial.tendstoLocallyUniformlyOn_aeval_of_tendsto_coeff
    (fun m ↦ natDegree_jensenPoly_le _ n) (natDegree_jensenPoly_le f n) fun k _ ↦ ?_
  simp only [coeff_jensenPoly]
  have hdk := tendstoLocallyUniformlyOn_iteratedDeriv_univ
    (fun m ↦ (p m).differentiable_aeval) hconv k
  have hre := (Complex.continuous_re.tendsto _).comp (hdk.tendsto_at (Set.mem_univ (0 : ℂ)))
  exact hre.const_mul (n.choose k : ℝ)

/-- Every Jensen polynomial of a function in `PaperLib.Complex.IsLaguerrePolya` splits over `ℝ`. -/
theorem IsLaguerrePolya.splits_jensenPoly {f : ℂ → ℂ} (hf : IsLaguerrePolya f) (n : ℕ) :
    (jensenPoly f n).Splits := by
  rcases (isLaguerrePolya_iff f).mp hf with ⟨_, p, hp, hconv⟩
  refine PaperLib.Polynomial.splits_of_tendstoLocallyUniformlyOn (fun m ↦ ?_)
    (tendstoLocallyUniformlyOn_aeval_jensenPoly_of_tendsto hconv n)
  rw [jensenPoly_aeval_eq_factorialMultiplierTransform]
  exact (isNonposRoots_one_add_X_pow n).splits_factorialMultiplierTransform (hp m)

/-- Every Jensen polynomial of a function in `IsLaguerrePolyaINeg` has nonpositive real
roots (`PaperLib.Polynomial.IsNonposRoots`). -/
theorem IsLaguerrePolyaINeg.isNonposRoots_jensenPoly {f : ℂ → ℂ} (hf : IsLaguerrePolyaINeg f)
    (n : ℕ) : PaperLib.Polynomial.IsNonposRoots (jensenPoly f n) := by
  rcases (isLaguerrePolyaINeg_iff f).mp hf with ⟨_, p, hp, hconv⟩
  refine PaperLib.Polynomial.isNonposRoots_of_tendstoLocallyUniformlyOn (fun m ↦ ?_)
    (tendstoLocallyUniformlyOn_aeval_jensenPoly_of_tendsto hconv n)
  rw [jensenPoly_aeval_eq_factorialMultiplierTransform]
  exact (isNonposRoots_one_add_X_pow n).factorialMultiplierTransform (hp m)

/-- **Jensen's characterization of $\mathcal{LP}$**: a real-entire function `f : ℂ → ℂ` belongs to
`IsLaguerrePolya` if and only if every real Jensen polynomial `jensenPoly f n` splits over
`ℝ`. -/
theorem isLaguerrePolya_iff_forall_splits_jensenPoly {f : ℂ → ℂ} (hf : IsRealEntire f) :
    IsLaguerrePolya f ↔ ∀ n : ℕ, (jensenPoly f n).Splits :=
  ⟨fun hLP n ↦ hLP.splits_jensenPoly n, fun hj ↦ (isLaguerrePolya_iff f).mpr ⟨hf,
    fun n ↦ (jensenPoly f (n + 1)).comp (Polynomial.C (((n : ℝ) + 1)⁻¹) * Polynomial.X),
    fun n ↦ (hj (n + 1)).comp_of_natDegree_le_one
      ((Polynomial.natDegree_C_mul_le _ Polynomial.X).trans (by simp)),
    tendstoLocallyUniformlyOn_jensenPoly_div hf⟩⟩

/-- **Jensen's characterization of $\mathcal{LP}_{\mathrm{I}}^-$**: a real-entire function
`f : ℂ → ℂ` belongs to `IsLaguerrePolyaINeg` if and only if every real Jensen polynomial
`jensenPoly f n` satisfies `PaperLib.Polynomial.IsNonposRoots`. -/
theorem isLaguerrePolyaINeg_iff_forall_isNonposRoots_jensenPoly {f : ℂ → ℂ}
    (hf : IsRealEntire f) :
    IsLaguerrePolyaINeg f ↔ ∀ n : ℕ, PaperLib.Polynomial.IsNonposRoots (jensenPoly f n) :=
  ⟨fun hLP n ↦ hLP.isNonposRoots_jensenPoly n, fun hj ↦ (isLaguerrePolyaINeg_iff f).mpr ⟨hf,
    fun n ↦ (jensenPoly f (n + 1)).comp (Polynomial.C (((n : ℝ) + 1)⁻¹) * Polynomial.X),
    fun n ↦ (hj (n + 1)).comp_C_mul_X (by positivity),
    tendstoLocallyUniformlyOn_jensenPoly_div hf⟩⟩

/-- **Jensen's characterization of $\mathcal{LP}_{\mathrm{I}}$ (reflection form)**: a real-entire
function `f : ℂ → ℂ` belongs to `PaperLib.Complex.IsLaguerrePolyaI` if and only if either every
`jensenPoly f n` satisfies `IsNonposRoots`, or every `(jensenPoly f n).comp (-X)`
satisfies `PaperLib.Polynomial.IsNonposRoots`. -/
theorem isLaguerrePolyaI_iff_forall_isNonposRoots_jensenPoly {f : ℂ → ℂ}
    (hf : IsRealEntire f) :
    IsLaguerrePolyaI f ↔
      (∀ n : ℕ, PaperLib.Polynomial.IsNonposRoots (jensenPoly f n)) ∨
        (∀ n : ℕ, PaperLib.Polynomial.IsNonposRoots ((jensenPoly f n).comp (-Polynomial.X))) := by
  rw [isLaguerrePolyaI_iff, isLaguerrePolyaINeg_iff_forall_isNonposRoots_jensenPoly hf,
    isLaguerrePolyaINeg_iff_forall_isNonposRoots_jensenPoly hf.comp_neg]
  simp only [jensenPoly_comp_neg]

/-- **Jensen's characterization of $\mathcal{LP}_{\mathrm{I}}$**: a real-entire function
`f : ℂ → ℂ` belongs to `IsLaguerrePolyaI` if and only if either every `jensenPoly f n`
has nonpositive real roots, or every `jensenPoly f n` splits over `ℝ` with all roots
nonnegative. -/
theorem isLaguerrePolyaI_iff_forall_jensenPoly {f : ℂ → ℂ} (hf : IsRealEntire f) :
    IsLaguerrePolyaI f ↔
      (∀ n : ℕ, PaperLib.Polynomial.IsNonposRoots (jensenPoly f n)) ∨
        (∀ n : ℕ, (jensenPoly f n).Splits ∧ ∀ r ∈ (jensenPoly f n).roots, 0 ≤ r) := by
  rw [isLaguerrePolyaI_iff_forall_isNonposRoots_jensenPoly hf]
  simp only [PaperLib.Polynomial.isNonposRoots_comp_neg_iff]

end JensenCharacterization

end PaperLib.Complex
