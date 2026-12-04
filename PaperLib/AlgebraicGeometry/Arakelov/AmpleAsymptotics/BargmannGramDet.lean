module

public import Mathlib.Algebra.Order.Antidiag.Finsupp
public import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.NatAntidiagonal
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Data.Nat.Choose.Sum

/-!
# Bargmann–Bombieri and Fubini–Study Monomial Metrics and Closed-Form Gram Determinants

On projective space $\mathbb{P}^d_{\mathbb{Z}}$ of relative dimension $d \ge 0$, the integral
global section lattice $H^0(\mathbb{P}^d_{\mathbb{Z}}, \mathcal{O}(k)) \cong
\mathbb{Z}[X_0, \dots, X_d]_k$ of homogeneous degree-$k$ polynomials is freely generated over
$\mathbb{Z}$ by the monomial basis $\{ X^\alpha \}_{\alpha}$, indexed by multi-indices
$\alpha \in \mathbb{N}^{d + 1}$ with $\sum_{i = 0}^d \alpha_i = k$ (formalized via
`(Finset.univ : Finset (Fin (d + 1))).finsuppAntidiag k` of rank $\binom{k + d}{d}$).

Unitary $U(d + 1)$-invariance on $\mathbb{P}^d(\mathbb{C})$ makes the monomial basis pairwise
orthogonal under both the **Bargmann–Bombieri** inner product and the **Fubini–Study**
probability-normalized $L^2$ inner product of Gillet and Soulé and of Bost, Gillet, and Soulé:
$\lVert X^\alpha \rVert_{\mathrm{BB}}^2 = (\prod_{i = 0}^d \alpha_i!) / k!$ and
$\lVert X^\alpha \rVert_{\mathrm{FS}}^2 = d!\,(\prod_{i = 0}^d \alpha_i!) / (k + d)! =
\binom{k + d}{d}^{-1} \lVert X^\alpha \rVert_{\mathrm{BB}}^2$.

This module establishes the monomial norm bounds, diagonal Gram determinants, constant-shift and
toric Hermitian twists, ample small-minima exponential decay, closed-form log-Gram-determinant
expansions, fiberwise marginal reduction to 1D binomial log-factorial sums, explicit degree
$0, 1, 2, 3$ values on $\mathbb{P}^1_{\mathbb{Z}}$ and $\mathbb{P}^2_{\mathbb{Z}}$, and
exponential norm blowup under negative metric twists $\lambda < 0$.

## Main declarations

- `multinomialFactorialProd`, `multinomialFactorialProd_pos`,
  `multinomialFactorialProd_single_mem_finsuppAntidiag`, `multinomialFactorialProd_choose_pos`,
  `multinomialFactorialProd_le_factorial_of_sum_eq`,
  `multinomialFactorialProd_card_finsuppAntidiag`: factorial product $\prod_{i = 0}^d \alpha_i!$,
  multinomial divisibility into $k!$, and stars-and-bars rank $\binom{k + d}{d}$.
- `bombieriSqWeight`, `bombieriWeight`, `fubiniStudySqWeight`, `fubiniStudyWeight`,
  `fubiniStudySqWeight_mul_choose_eq_bombieriSqWeight`,
  `fubiniStudyWeight_mul_sqrt_choose_eq_bombieriWeight`,
  `fubiniStudyWeight_bounds_of_mem_finsuppAntidiag`,
  `fubiniStudyWeight_rpow_neg_half_factorial_le`: monomial $L^2$ norms, proportionality by
  $\binom{k + d}{d}$, unit-ball upper bounds, and factorial/multinomial lower bounds.
- `twistedFSWeight`, `toricFSWeight`, `twistedFSWeight_eventually_le_inv_choose`,
  `fubiniStudyArithChi`, `bombieriArithChi`, `fubiniStudyArithChi_eq_half_sum_log_add_twist`,
  `fubiniStudyArithChi_sub_bombieriArithChi`,
  `fubiniStudyArithChi_sub_bombieriArithChi_tendsto_zero`: ample small-minima decay, closed-form
  log-factorial expansion, covolume difference $\frac{1}{2}\binom{k + d}{d}\log\binom{k + d}{d}$,
  and $o(k^{d + 1})$ asymptotic equivalence.
- `fubiniStudyLogSum`, `fubiniStudy_sum_log_factorial_eval_eq`,
  `fubiniStudy_sum_log_factorial_eq_sum_range`, `fubiniStudyLogSum_eq_one_var_sum`:
  coordinate-independent marginal sums and canonical 1D binomial reduction for $d \ge 1$.
- `fubiniStudyArithChi_p1_deg_two_zero`, `fubiniStudyArithChi_p2_deg_two_zero`,
  `twistedFSWeight_single_tendsto_atTop_of_neg`: concrete evaluations on
  $\mathbb{P}^1_{\mathbb{Z}}, \mathbb{P}^2_{\mathbb{Z}}$ and negative-twist norm blowup.
-/

@[expose] public section

namespace AlgebraicGeometry.Arakelov.AmpleAsymptotics

/-!
## Section 1. Multinomial Factorial Products and Monomial Basis Combinatorics
-/

/-- The **multinomial factorial product** $\prod_{i = 0}^d (\alpha_i)!$ attached to a multi-index
`α : Fin (d + 1) →₀ ℕ` in $d + 1$ homogeneous variables. -/
def multinomialFactorialProd (d : ℕ) (α : Fin (d + 1) →₀ ℕ) : ℕ :=
  ∏ i : Fin (d + 1), (α i).factorial

/-- At the zero multi-index, `multinomialFactorialProd d 0 = 1`. -/
@[scoped simp] theorem multinomialFactorialProd_zero (d : ℕ) :
    multinomialFactorialProd d 0 = 1 := by simp [multinomialFactorialProd]

/-- At `Finsupp.single i k`, `multinomialFactorialProd d (Finsupp.single i k) = k.factorial`. -/
@[scoped simp] theorem multinomialFactorialProd_single (d : ℕ) (i : Fin (d + 1)) (k : ℕ) :
    multinomialFactorialProd d (Finsupp.single i k) = k.factorial := by
  unfold multinomialFactorialProd
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ hj
    rw [Finsupp.single_eq_of_ne hj]
    rfl
  · exact fun hi ↦ False.elim (hi (Finset.mem_univ i))

/-- Every multinomial factorial product $\prod_i (\alpha_i)!$ is strictly positive. -/
theorem multinomialFactorialProd_pos (d : ℕ) (α : Fin (d + 1) →₀ ℕ) :
    0 < multinomialFactorialProd d α := Finset.prod_pos fun i _ ↦ Nat.factorial_pos (α i)

/-- Permutation invariance of `multinomialFactorialProd` under `σ : Fin (d + 1) ≃ Fin (d + 1)`. -/
theorem multinomialFactorialProd_equivCongrLeft (d : ℕ) (σ : Fin (d + 1) ≃ Fin (d + 1))
    (α : Fin (d + 1) →₀ ℕ) :
    multinomialFactorialProd d (Finsupp.equivCongrLeft σ α) = multinomialFactorialProd d α := by
  unfold multinomialFactorialProd
  have hrew : ∀ i : Fin (d + 1),
      (Finsupp.equivCongrLeft σ α i).factorial = (α (σ.symm i)).factorial := fun _ ↦ by simp
  simp_rw [hrew]
  exact Equiv.prod_comp σ.symm fun i ↦ (α i).factorial

/-- Fundamental multinomial identity: `multinomialFactorialProd d α * Nat.multinomial univ α`
equals `(∑ i, α i).factorial`. -/
theorem multinomialFactorialProd_mul_multinomial (d : ℕ) (α : Fin (d + 1) →₀ ℕ) :
    multinomialFactorialProd d α * Nat.multinomial Finset.univ α =
      (∑ i : Fin (d + 1), α i).factorial :=
  Nat.multinomial_spec Finset.univ α

/-- When `∑ i, α i = k`, `multinomialFactorialProd d α * Nat.multinomial Finset.univ α = k!`. -/
theorem multinomialFactorialProd_mul_multinomial_of_sum_eq {d k : ℕ} {α : Fin (d + 1) →₀ ℕ}
    (hα : ∑ i : Fin (d + 1), α i = k) :
    multinomialFactorialProd d α * Nat.multinomial Finset.univ α = k.factorial := by
  rw [multinomialFactorialProd_mul_multinomial, hα]

/-- Exact divisibility `(∏ i, (α i)!) ∣ k!` whenever `∑ i, α i = k`. -/
theorem multinomialFactorialProd_dvd_factorial_of_sum_eq {d k : ℕ} {α : Fin (d + 1) →₀ ℕ}
    (hα : ∑ i : Fin (d + 1), α i = k) :
    multinomialFactorialProd d α ∣ k.factorial :=
  ⟨Nat.multinomial Finset.univ α, (multinomialFactorialProd_mul_multinomial_of_sum_eq hα).symm⟩

/-- Upper bound `∏ i, (α i)! ≤ k!` whenever `∑ i, α i = k`, since `Nat.multinomial univ α ≥ 1`. -/
theorem multinomialFactorialProd_le_factorial_of_sum_eq {d k : ℕ} {α : Fin (d + 1) →₀ ℕ}
    (hα : ∑ i : Fin (d + 1), α i = k) :
    multinomialFactorialProd d α ≤ k.factorial :=
  Nat.le_of_dvd (Nat.factorial_pos k) (multinomialFactorialProd_dvd_factorial_of_sum_eq hα)

/-- Membership in `Finset.univ.finsuppAntidiag k` is equivalent to `∑ i, α i = k`. -/
theorem multinomialFactorialProd_mem_finsuppAntidiag_iff {d k : ℕ} {α : Fin (d + 1) →₀ ℕ} :
    α ∈ (Finset.univ : Finset (Fin (d + 1))).finsuppAntidiag k ↔
      ∑ i : Fin (d + 1), α i = k := by
  rw [Finset.mem_finsuppAntidiag]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, Finset.subset_univ _⟩⟩

/-- Every pure power multi-index `Finsupp.single i k` lies in `Finset.univ.finsuppAntidiag k`. -/
theorem multinomialFactorialProd_single_mem_finsuppAntidiag (d k : ℕ) (i : Fin (d + 1)) :
    Finsupp.single i k ∈ (Finset.univ : Finset (Fin (d + 1))).finsuppAntidiag k := by simp

/-- Upper bound `∏ i, (α i)! ≤ k!` for every `α ∈ Finset.univ.finsuppAntidiag k`. -/
theorem multinomialFactorialProd_le_factorial_of_mem_finsuppAntidiag {d k : ℕ}
    {α : Fin (d + 1) →₀ ℕ} (hα : α ∈ (Finset.univ : Finset (Fin (d + 1))).finsuppAntidiag k) :
    multinomialFactorialProd d α ≤ k.factorial :=
  multinomialFactorialProd_le_factorial_of_sum_eq
    (multinomialFactorialProd_mem_finsuppAntidiag_iff.mp hα)

/-- Stars-and-bars rank formula: `(Finset.univ.finsuppAntidiag k).card = (k + d).choose d`. -/
theorem multinomialFactorialProd_card_finsuppAntidiag (d k : ℕ) :
    ((Finset.univ : Finset (Fin (d + 1))).finsuppAntidiag k).card = (k + d).choose d := by
  rw [Finset.card_finsuppAntidiag_nat_eq_choose, Finset.card_univ, Fintype.card_fin,
      show d + 1 + k - 1 = d + k by omega, add_comm d k, Nat.choose_symm_add]

/-- Positivity of the projective section-space rank `(k + d).choose d`. -/
theorem multinomialFactorialProd_choose_pos (d k : ℕ) : 0 < (k + d).choose d :=
  Nat.choose_pos (Nat.le_add_left d k)

/-- Polynomial rank bound `(k + d).choose d ≤ (k + 1) ^ d` for all `d, k : ℕ`, proved by nested
Pascal induction without Stirling approximations. -/
theorem multinomialFactorialProd_choose_le_pow (d k : ℕ) :
    (k + d).choose d ≤ (k + 1) ^ d := by
  induction d generalizing k with
  | zero => simp
  | succ d ihd =>
    induction k with
    | zero => simp
    | succ k ihk =>
      rw [show k + 1 + (d + 1) = (k + (d + 1)) + 1 by omega, Nat.choose_succ_succ]
      have h1 : (k + (d + 1)).choose d ≤ (k + 1 + 1) ^ d := by
        rw [show k + (d + 1) = (k + 1) + d by omega]
        exact ihd (k + 1)
      have h2 : (k + (d + 1)).choose (d + 1) ≤ (k + 1) * (k + 1 + 1) ^ d := by
        calc (k + (d + 1)).choose (d + 1)
            ≤ (k + 1) ^ (d + 1) := ihk
          _ = (k + 1) * (k + 1) ^ d := by rw [pow_succ']
          _ ≤ (k + 1) * (k + 1 + 1) ^ d :=
            Nat.mul_le_mul_left (k + 1) (Nat.pow_le_pow_left (Nat.le_succ (k + 1)) d)
      calc (k + (d + 1)).choose d + (k + (d + 1)).choose (d + 1)
          ≤ (k + 1 + 1) ^ d + (k + 1) * (k + 1 + 1) ^ d := Nat.add_le_add h1 h2
        _ = (k + 1 + 1) ^ (d + 1) := by
          rw [pow_succ']
          ring

/-- Every multinomial coefficient satisfies `Nat.multinomial s f ≤ s.card ^ (∑ i ∈ s, f i)`. -/
theorem multinomialFactorialProd_multinomial_le_card_pow {n : ℕ} (s : Finset (Fin n))
    (f : Fin n → ℕ) : Nat.multinomial s f ≤ s.card ^ (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Nat.multinomial_insert ha, Finset.card_insert_of_notMem ha, Finset.sum_insert ha]
    set m := ∑ i ∈ s, f i
    calc (f a + m).choose (f a) * Nat.multinomial s f
        ≤ (f a + m).choose (f a) * s.card ^ m := Nat.mul_le_mul_left _ ih
      _ = 1 ^ f a * s.card ^ (f a + m - f a) * (f a + m).choose (f a) := by
          rw [one_pow, one_mul, Nat.add_sub_cancel_left, mul_comm]
      _ ≤ ∑ j ∈ Finset.range (f a + m + 1),
            1 ^ j * s.card ^ (f a + m - j) * (f a + m).choose j :=
          Finset.single_le_sum (f := fun j ↦ 1 ^ j * s.card ^ (f a + m - j) * (f a + m).choose j)
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (by omega))
      _ = (1 + s.card) ^ (f a + m) := (add_pow 1 s.card (f a + m)).symm
      _ = (s.card + 1) ^ (f a + m) := by rw [add_comm 1 s.card]

/-- Lower bound `k.factorial ≤ (d + 1) ^ k * multinomialFactorialProd d α` when `∑ i, α i = k`. -/
theorem multinomialFactorialProd_factorial_le_pow_mul_of_sum_eq {d k : ℕ}
    {α : Fin (d + 1) →₀ ℕ} (hα : ∑ i : Fin (d + 1), α i = k) :
    k.factorial ≤ (d + 1) ^ k * multinomialFactorialProd d α := by
  have hm : Nat.multinomial Finset.univ α ≤ (d + 1) ^ k := by
    simpa [hα] using
      multinomialFactorialProd_multinomial_le_card_pow (Finset.univ : Finset (Fin (d + 1))) α
  rw [← multinomialFactorialProd_mul_multinomial_of_sum_eq hα, mul_comm]
  exact Nat.mul_le_mul_right _ hm

/-!
## Section 2. Bombieri and Fubini–Study Monomial Squared Norms and $L^2$ Weights
-/

/-- Bargmann–Bombieri squared monomial weight $(\prod_{i = 0}^d \alpha_i!) / k!$. -/
noncomputable def bombieriSqWeight (d k : ℕ) (α : Fin (d + 1) →₀ ℕ) : ℝ :=
  (multinomialFactorialProd d α : ℝ) / (k.factorial : ℝ)

/-- Bargmann–Bombieri monomial $L^2$ weight $\sqrt{(\prod_{i = 0}^d \alpha_i!) / k!}$. -/
noncomputable def bombieriWeight (d k : ℕ) (α : Fin (d + 1) →₀ ℕ) : ℝ :=
  Real.sqrt (bombieriSqWeight d k α)

/-- Fubini–Study squared monomial weight $d!\,(\prod_{i = 0}^d \alpha_i!) / (k + d)!$. -/
noncomputable def fubiniStudySqWeight (d k : ℕ) (α : Fin (d + 1) →₀ ℕ) : ℝ :=
  ((multinomialFactorialProd d α * d.factorial : ℕ) : ℝ) / ((k + d).factorial : ℝ)

/-- Fubini–Study monomial $L^2$ weight $\sqrt{d!\,(\prod_{i = 0}^d \alpha_i!) / (k + d)!}$. -/
noncomputable def fubiniStudyWeight (d k : ℕ) (α : Fin (d + 1) →₀ ℕ) : ℝ :=
  Real.sqrt (fubiniStudySqWeight d k α)

/-- Pure power monomials $X_i^k$ have unit Bombieri squared norm. -/
@[scoped simp] theorem bombieriSqWeight_single (d k : ℕ) (i : Fin (d + 1)) :
    bombieriSqWeight d k (Finsupp.single i k) = 1 := by
  unfold bombieriSqWeight
  rw [multinomialFactorialProd_single]
  exact div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))

/-- Pure power monomials $X_i^k$ have unit Bombieri norm. -/
@[scoped simp] theorem bombieriWeight_single (d k : ℕ) (i : Fin (d + 1)) :
    bombieriWeight d k (Finsupp.single i k) = 1 := by
  simp [bombieriWeight]

/-- At degree `0` and the zero multi-index, `bombieriWeight d 0 0 = 1`. -/
@[scoped simp] theorem bombieriWeight_zero_zero (d : ℕ) : bombieriWeight d 0 0 = 1 := by
  simp [bombieriWeight, bombieriSqWeight]

/-- At degree `0` and the zero multi-index, `fubiniStudyWeight d 0 0 = 1`. -/
@[scoped simp] theorem fubiniStudyWeight_zero_zero (d : ℕ) : fubiniStudyWeight d 0 0 = 1 := by
  unfold fubiniStudyWeight fubiniStudySqWeight
  rw [multinomialFactorialProd_zero, one_mul, zero_add,
      div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)), Real.sqrt_one]

/-- Strict positivity `0 < bombieriSqWeight d k α` for all `d, k, α`. -/
theorem bombieriSqWeight_pos (d k : ℕ) (α : Fin (d + 1) →₀ ℕ) : 0 < bombieriSqWeight d k α :=
  div_pos (Nat.cast_pos.mpr (multinomialFactorialProd_pos d α))
    (Nat.cast_pos.mpr (Nat.factorial_pos k))

/-- Strict positivity `0 < bombieriWeight d k α` for all `d, k, α`. -/
theorem bombieriWeight_pos (d k : ℕ) (α : Fin (d + 1) →₀ ℕ) : 0 < bombieriWeight d k α :=
  Real.sqrt_pos.mpr (bombieriSqWeight_pos d k α)

/-- Squaring `bombieriWeight d k α` recovers `bombieriSqWeight d k α`. -/
theorem bombieriWeight_sq (d k : ℕ) (α : Fin (d + 1) →₀ ℕ) :
    bombieriWeight d k α ^ 2 = bombieriSqWeight d k α :=
  Real.sq_sqrt (bombieriSqWeight_pos d k α).le

/-- Strict positivity `0 < fubiniStudySqWeight d k α` for all `d, k, α`. -/
theorem fubiniStudySqWeight_pos (d k : ℕ) (α : Fin (d + 1) →₀ ℕ) :
    0 < fubiniStudySqWeight d k α :=
  div_pos (Nat.cast_pos.mpr (Nat.mul_pos (multinomialFactorialProd_pos d α) (Nat.factorial_pos d)))
    (Nat.cast_pos.mpr (Nat.factorial_pos (k + d)))

/-- Strict positivity `0 < fubiniStudyWeight d k α` for all `d, k, α`. -/
theorem fubiniStudyWeight_pos (d k : ℕ) (α : Fin (d + 1) →₀ ℕ) : 0 < fubiniStudyWeight d k α :=
  Real.sqrt_pos.mpr (fubiniStudySqWeight_pos d k α)

/-- Squaring `fubiniStudyWeight d k α` recovers `fubiniStudySqWeight d k α`. -/
theorem fubiniStudyWeight_sq (d k : ℕ) (α : Fin (d + 1) →₀ ℕ) :
    fubiniStudyWeight d k α ^ 2 = fubiniStudySqWeight d k α :=
  Real.sq_sqrt (fubiniStudySqWeight_pos d k α).le

/-- Coordinate permutation invariance of `fubiniStudyWeight`. -/
theorem fubiniStudyWeight_equivCongrLeft (d k : ℕ) (σ : Fin (d + 1) ≃ Fin (d + 1))
    (α : Fin (d + 1) →₀ ℕ) :
    fubiniStudyWeight d k (Finsupp.equivCongrLeft σ α) = fubiniStudyWeight d k α := by
  unfold fubiniStudyWeight fubiniStudySqWeight
  rw [multinomialFactorialProd_equivCongrLeft]

/-- **Exact squared-norm proportionality identity**: multiplying `fubiniStudySqWeight` by the rank
`((k + d).choose d : ℝ)` yields `bombieriSqWeight`. -/
theorem fubiniStudySqWeight_mul_choose_eq_bombieriSqWeight (d k : ℕ) (α : Fin (d + 1) →₀ ℕ) :
    ((k + d).choose d : ℝ) * fubiniStudySqWeight d k α = bombieriSqWeight d k α := by
  unfold fubiniStudySqWeight bombieriSqWeight
  have hfac : ((k + d).factorial : ℝ) =
      ((k + d).choose d : ℝ) * (k.factorial : ℝ) * (d.factorial : ℝ) := by
    exact_mod_cast (Nat.add_choose_mul_factorial_mul_factorial k d).symm
  have hd_ne : (d.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
  have hk_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hch_ne : ((k + d).choose d : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (multinomialFactorialProd_choose_pos d k)).ne'
  rw [Nat.cast_mul, hfac]
  field_simp [hd_ne, hk_ne, hch_ne]

/-- **Exact $L^2$-norm proportionality identity**:
`Real.sqrt ((k + d).choose d : ℝ) * fubiniStudyWeight d k α = bombieriWeight d k α`. -/
theorem fubiniStudyWeight_mul_sqrt_choose_eq_bombieriWeight (d k : ℕ) (α : Fin (d + 1) →₀ ℕ) :
    Real.sqrt ((k + d).choose d : ℝ) * fubiniStudyWeight d k α = bombieriWeight d k α := by
  unfold fubiniStudyWeight bombieriWeight
  rw [← Real.sqrt_mul (Nat.cast_nonneg _), fubiniStudySqWeight_mul_choose_eq_bombieriSqWeight]

/-- Division form `fubiniStudySqWeight d k α = bombieriSqWeight d k α / ((k + d).choose d : ℝ)`. -/
theorem fubiniStudySqWeight_eq_bombieriSqWeight_div_choose (d k : ℕ) (α : Fin (d + 1) →₀ ℕ) :
    fubiniStudySqWeight d k α = bombieriSqWeight d k α / ((k + d).choose d : ℝ) := by
  rw [← fubiniStudySqWeight_mul_choose_eq_bombieriSqWeight d k α]
  exact (mul_div_cancel_left₀ _
    (Nat.cast_pos.mpr (multinomialFactorialProd_choose_pos d k)).ne').symm

/-- Division form `fubiniStudyWeight d k α = bombieriWeight d k α / √((k + d).choose d)`. -/
theorem fubiniStudyWeight_eq_bombieriWeight_div_sqrt_choose (d k : ℕ) (α : Fin (d + 1) →₀ ℕ) :
    fubiniStudyWeight d k α = bombieriWeight d k α / Real.sqrt ((k + d).choose d : ℝ) := by
  have hpos : 0 < Real.sqrt ((k + d).choose d : ℝ) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr (multinomialFactorialProd_choose_pos d k))
  rw [← fubiniStudyWeight_mul_sqrt_choose_eq_bombieriWeight d k α]
  exact (mul_div_cancel_left₀ _ hpos.ne').symm

/-- Closed form `fubiniStudySqWeight d k (Finsupp.single i k) = 1 / ((k + d).choose d : ℝ)`. -/
theorem fubiniStudySqWeight_single (d k : ℕ) (i : Fin (d + 1)) :
    fubiniStudySqWeight d k (Finsupp.single i k) = 1 / ((k + d).choose d : ℝ) := by
  rw [fubiniStudySqWeight_eq_bombieriSqWeight_div_choose, bombieriSqWeight_single]

/-- Closed form `fubiniStudyWeight d k (Finsupp.single i k) = 1 / √((k + d).choose d)`. -/
theorem fubiniStudyWeight_single (d k : ℕ) (i : Fin (d + 1)) :
    fubiniStudyWeight d k (Finsupp.single i k) = 1 / Real.sqrt ((k + d).choose d : ℝ) := by
  rw [fubiniStudyWeight_eq_bombieriWeight_div_sqrt_choose, bombieriWeight_single]

/-- Unconditional metric comparison `fubiniStudySqWeight d k α ≤ bombieriSqWeight d k α`. -/
theorem fubiniStudySqWeight_le_bombieriSqWeight (d k : ℕ) (α : Fin (d + 1) →₀ ℕ) :
    fubiniStudySqWeight d k α ≤ bombieriSqWeight d k α := by
  rw [← fubiniStudySqWeight_mul_choose_eq_bombieriSqWeight d k α]
  exact le_mul_of_one_le_left (fubiniStudySqWeight_pos d k α).le
    (by exact_mod_cast multinomialFactorialProd_choose_pos d k)

/-- Unconditional $L^2$ metric comparison `fubiniStudyWeight d k α ≤ bombieriWeight d k α`. -/
theorem fubiniStudyWeight_le_bombieriWeight (d k : ℕ) (α : Fin (d + 1) →₀ ℕ) :
    fubiniStudyWeight d k α ≤ bombieriWeight d k α :=
  Real.sqrt_le_sqrt (fubiniStudySqWeight_le_bombieriSqWeight d k α)

/-- On `(Finset.univ : Finset (Fin (d + 1))).finsuppAntidiag k`, `bombieriWeight d k α ≤ 1`. -/
theorem bombieriWeight_le_one_of_mem_finsuppAntidiag {d k : ℕ} {α : Fin (d + 1) →₀ ℕ}
    (hα : α ∈ (Finset.univ : Finset (Fin (d + 1))).finsuppAntidiag k) :
    bombieriWeight d k α ≤ 1 := by
  refine Real.sqrt_le_one.mpr ?_
  unfold bombieriSqWeight
  rw [div_le_one (Nat.cast_pos.mpr (Nat.factorial_pos k))]
  exact_mod_cast multinomialFactorialProd_le_factorial_of_mem_finsuppAntidiag hα

/-- On `(Finset.univ : Finset (Fin (d + 1))).finsuppAntidiag k`, `fubiniStudyWeight d k α ≤ 1`. -/
theorem fubiniStudyWeight_le_one_of_mem_finsuppAntidiag {d k : ℕ} {α : Fin (d + 1) →₀ ℕ}
    (hα : α ∈ (Finset.univ : Finset (Fin (d + 1))).finsuppAntidiag k) :
    fubiniStudyWeight d k α ≤ 1 :=
  (fubiniStudyWeight_le_bombieriWeight d k α).trans
    (bombieriWeight_le_one_of_mem_finsuppAntidiag hα)

/-- **Complete unit-ball and comparison theorem** for `α ∈ Finset.univ.finsuppAntidiag k`. -/
theorem fubiniStudyWeight_bounds_of_mem_finsuppAntidiag {d k : ℕ} {α : Fin (d + 1) →₀ ℕ}
    (hα : α ∈ (Finset.univ : Finset (Fin (d + 1))).finsuppAntidiag k) :
    0 < fubiniStudyWeight d k α ∧ fubiniStudyWeight d k α ≤ bombieriWeight d k α ∧
      bombieriWeight d k α ≤ 1 ∧ fubiniStudyWeight d k α ≤ 1 :=
  ⟨fubiniStudyWeight_pos d k α, fubiniStudyWeight_le_bombieriWeight d k α,
   bombieriWeight_le_one_of_mem_finsuppAntidiag hα,
   fubiniStudyWeight_le_one_of_mem_finsuppAntidiag hα⟩

/-- Factorial reciprocal lower bound `(k.factorial : ℝ)⁻¹ ≤ bombieriSqWeight d k α`. -/
theorem bombieriSqWeight_inv_factorial_le (d k : ℕ) (α : Fin (d + 1) →₀ ℕ) :
    ((k.factorial : ℝ))⁻¹ ≤ bombieriSqWeight d k α := by
  rw [bombieriSqWeight, inv_eq_one_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast multinomialFactorialProd_pos d α)
    (Nat.cast_nonneg _)

/-- Factorial reciprocal lower bound `((k + d).factorial : ℝ)⁻¹ ≤ fubiniStudySqWeight d k α`. -/
theorem fubiniStudySqWeight_inv_factorial_le (d k : ℕ) (α : Fin (d + 1) →₀ ℕ) :
    (((k + d).factorial : ℝ))⁻¹ ≤ fubiniStudySqWeight d k α := by
  rw [fubiniStudySqWeight, inv_eq_one_div]
  exact div_le_div_of_nonneg_right
    (by exact_mod_cast Nat.mul_pos (multinomialFactorialProd_pos d α) (Nat.factorial_pos d))
    (Nat.cast_nonneg _)

/-- Fractional-power lower bound
`((k + d).factorial : ℝ) ^ (-(1 / 2 : ℝ)) ≤ fubiniStudyWeight d k α`. -/
theorem fubiniStudyWeight_rpow_neg_half_factorial_le (d k : ℕ) (α : Fin (d + 1) →₀ ℕ) :
    ((k + d).factorial : ℝ) ^ (-(1 / 2 : ℝ)) ≤ fubiniStudyWeight d k α := by
  rw [Real.rpow_neg (Nat.cast_nonneg _), ← Real.sqrt_eq_rpow, ← Real.sqrt_inv]
  exact Real.sqrt_le_sqrt (fubiniStudySqWeight_inv_factorial_le d k α)

/-- Unconditional reciprocal-factorial lower bound
`((k + d).factorial : ℝ)⁻¹ ≤ fubiniStudyWeight d k α`. -/
theorem fubiniStudyWeight_inv_factorial_le (d k : ℕ) (α : Fin (d + 1) →₀ ℕ) :
    (((k + d).factorial : ℝ))⁻¹ ≤ fubiniStudyWeight d k α := by
  have hinv_sqrt : (Real.sqrt ((k + d).factorial : ℝ))⁻¹ ≤ fubiniStudyWeight d k α := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (Nat.cast_nonneg _)]
    exact fubiniStudyWeight_rpow_neg_half_factorial_le d k α
  refine le_trans ?_ hinv_sqrt
  have hpos : (0 : ℝ) < Real.sqrt ((k + d).factorial : ℝ) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos (k + d)))
  have hge1 : (1 : ℝ) ≤ ((k + d).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_pos (k + d)
  have hsq : Real.sqrt ((k + d).factorial : ℝ) * 1 ≤
      Real.sqrt ((k + d).factorial : ℝ) * Real.sqrt ((k + d).factorial : ℝ) :=
    mul_le_mul_of_nonneg_left (Real.one_le_sqrt.mpr hge1) hpos.le
  rw [mul_one, Real.mul_self_sqrt (Nat.cast_nonneg _)] at hsq
  exact inv_anti₀ hpos hsq

/-- Exponential multinomial lower bound `((d + 1 : ℝ) ^ k)⁻¹ ≤ bombieriSqWeight d k α` for every
`α ∈ Finset.univ.finsuppAntidiag k`. -/
theorem bombieriSqWeight_inv_pow_le_of_mem_finsuppAntidiag {d k : ℕ} {α : Fin (d + 1) →₀ ℕ}
    (hα : α ∈ (Finset.univ : Finset (Fin (d + 1))).finsuppAntidiag k) :
    (((d + 1 : ℝ) ^ k))⁻¹ ≤ bombieriSqWeight d k α := by
  unfold bombieriSqWeight
  have hnat : (k.factorial : ℝ) ≤ (d + 1 : ℝ) ^ k * (multinomialFactorialProd d α : ℝ) := by
    exact_mod_cast multinomialFactorialProd_factorial_le_pow_mul_of_sum_eq
      (multinomialFactorialProd_mem_finsuppAntidiag_iff.mp hα)
  rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (Nat.cast_pos.mpr (Nat.factorial_pos k))]
  linarith

/-- Exponential lower bound
`((k + d).choose d : ℝ)⁻¹ * (d + 1 : ℝ) ^ (-(k : ℝ)) ≤ fubiniStudySqWeight d k α` for every
`α ∈ Finset.univ.finsuppAntidiag k`. -/
theorem fubiniStudySqWeight_choose_inv_mul_rpow_neg_le {d k : ℕ} {α : Fin (d + 1) →₀ ℕ}
    (hα : α ∈ (Finset.univ : Finset (Fin (d + 1))).finsuppAntidiag k) :
    (((k + d).choose d : ℝ))⁻¹ * (d + 1 : ℝ) ^ (-(k : ℝ)) ≤ fubiniStudySqWeight d k α := by
  rw [fubiniStudySqWeight_eq_bombieriSqWeight_div_choose, div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg _))
  rw [Real.rpow_neg (by positivity), Real.rpow_natCast]
  exact bombieriSqWeight_inv_pow_le_of_mem_finsuppAntidiag hα

/-- On $\mathbb{P}^1$ (`d = 1`), every degree-$k$ monomial satisfies the dyadic lower bound
`(((k + 1).choose 1 : ℝ))⁻¹ * (2 : ℝ) ^ (-(k : ℝ)) ≤ fubiniStudySqWeight 1 k α`. -/
theorem fubiniStudySqWeight_p1_choose_inv_mul_two_rpow_neg_le {k : ℕ} {α : Fin 2 →₀ ℕ}
    (hα : α ∈ (Finset.univ : Finset (Fin 2)).finsuppAntidiag k) :
    (((k + 1).choose 1 : ℝ))⁻¹ * (2 : ℝ) ^ (-(k : ℝ)) ≤ fubiniStudySqWeight 1 k α := by
  have h := fubiniStudySqWeight_choose_inv_mul_rpow_neg_le (d := 1) (k := k) hα
  rw [show ((1 : ℕ) + 1 : ℝ) = 2 by norm_num] at h
  exact h

/-- Fubini–Study diagonal Gram determinant $\prod_{\lvert \alpha \rvert = k}
\lVert X^\alpha \rVert_{\mathrm{FS}}^2$ on $H^0(\mathbb{P}^d_{\mathbb{Z}}, \mathcal{O}(k))$. -/
noncomputable def fubiniStudyGramDet (d k : ℕ) : ℝ :=
  ∏ α ∈ (Finset.univ : Finset (Fin (d + 1))).finsuppAntidiag k, fubiniStudySqWeight d k α

/-- Bargmann–Bombieri diagonal Gram determinant $\prod_{\lvert \alpha \rvert = k}
\lVert X^\alpha \rVert_{\mathrm{BB}}^2$ on $H^0(\mathbb{P}^d_{\mathbb{Z}}, \mathcal{O}(k))$. -/
noncomputable def bombieriGramDet (d k : ℕ) : ℝ :=
  ∏ α ∈ (Finset.univ : Finset (Fin (d + 1))).finsuppAntidiag k, bombieriSqWeight d k α

/-- Strict positivity of `fubiniStudyGramDet d k`. -/
theorem fubiniStudyGramDet_pos (d k : ℕ) : 0 < fubiniStudyGramDet d k :=
  Finset.prod_pos fun α _ ↦ fubiniStudySqWeight_pos d k α

/-- Strict positivity of `bombieriGramDet d k`. -/
theorem bombieriGramDet_pos (d k : ℕ) : 0 < bombieriGramDet d k :=
  Finset.prod_pos fun α _ ↦ bombieriSqWeight_pos d k α

/-- Scaling relation $\binom{k + d}{d}^{\binom{k + d}{d}} \det G_{\mathrm{FS}}(d, k) =
\det G_{\mathrm{BB}}(d, k)$. -/
theorem fubiniStudyGramDet_mul_choose_pow_eq_bombieriGramDet (d k : ℕ) :
    ((k + d).choose d : ℝ) ^ ((k + d).choose d) * fubiniStudyGramDet d k =
      bombieriGramDet d k := by
  unfold fubiniStudyGramDet bombieriGramDet
  have hpow : ((k + d).choose d : ℝ) ^ ((k + d).choose d) =
      ∏ _α ∈ (Finset.univ : Finset (Fin (d + 1))).finsuppAntidiag k, ((k + d).choose d : ℝ) := by
    rw [Finset.prod_const, multinomialFactorialProd_card_finsuppAntidiag]
  rw [hpow, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun α _ ↦ fubiniStudySqWeight_mul_choose_eq_bombieriSqWeight d k α

/-!
## Section 3. Twisted and Toric Hermitian Metrics and Closed-Form Log-Gram-Determinants
-/

/-- Constant-twist Fubini–Study monomial $L^2$ weight $e^{-k\lambda} \lVert X^\alpha \rVert$. -/
noncomputable def twistedFSWeight (d k : ℕ) (lam : ℝ) (α : Fin (d + 1) →₀ ℕ) : ℝ :=
  Real.exp (-(k : ℝ) * lam) * fubiniStudyWeight d k α

/-- Constant-twist Bombieri monomial $L^2$ weight $e^{-k\lambda} \lVert X^\alpha \rVert$. -/
noncomputable def bombieriTwistedWeight (d k : ℕ) (lam : ℝ) (α : Fin (d + 1) →₀ ℕ) : ℝ :=
  Real.exp (-(k : ℝ) * lam) * bombieriWeight d k α

/-- Toric-twisted Fubini–Study monomial $L^2$ weight with diagonal weights `μ`. -/
noncomputable def toricFSWeight (d k : ℕ) (μ : Fin (d + 1) → ℝ) (α : Fin (d + 1) →₀ ℕ) : ℝ :=
  Real.exp (-∑ i : Fin (d + 1), μ i * (α i : ℝ)) * fubiniStudyWeight d k α

/-- Untwisted specialization `twistedFSWeight d k 0 α = fubiniStudyWeight d k α`. -/
@[scoped simp] theorem twistedFSWeight_zero_twist (d k : ℕ) (α : Fin (d + 1) →₀ ℕ) :
    twistedFSWeight d k 0 α = fubiniStudyWeight d k α := by simp [twistedFSWeight]

/-- At degree `0` and the zero multi-index, `twistedFSWeight d 0 lam 0 = 1`. -/
@[scoped simp] theorem twistedFSWeight_zero_deg (d : ℕ) (lam : ℝ) :
    twistedFSWeight d 0 lam 0 = 1 := by simp [twistedFSWeight]

/-- Untwisted specialization `toricFSWeight d k 0 α = fubiniStudyWeight d k α`. -/
@[scoped simp] theorem toricFSWeight_zero_twist (d k : ℕ) (α : Fin (d + 1) →₀ ℕ) :
    toricFSWeight d k 0 α = fubiniStudyWeight d k α := by simp [toricFSWeight]

/-- Strict positivity `0 < twistedFSWeight d k lam α` for all `d, k, lam, α`. -/
theorem twistedFSWeight_pos (d k : ℕ) (lam : ℝ) (α : Fin (d + 1) →₀ ℕ) :
    0 < twistedFSWeight d k lam α :=
  mul_pos (Real.exp_pos _) (fubiniStudyWeight_pos d k α)

/-- Strict positivity `0 < bombieriTwistedWeight d k lam α` for all `d, k, lam, α`. -/
theorem bombieriTwistedWeight_pos (d k : ℕ) (lam : ℝ) (α : Fin (d + 1) →₀ ℕ) :
    0 < bombieriTwistedWeight d k lam α :=
  mul_pos (Real.exp_pos _) (bombieriWeight_pos d k α)

/-- Strict positivity `0 < toricFSWeight d k μ α` for all `d, k, μ, α`. -/
theorem toricFSWeight_pos (d k : ℕ) (μ : Fin (d + 1) → ℝ) (α : Fin (d + 1) →₀ ℕ) :
    0 < toricFSWeight d k μ α :=
  mul_pos (Real.exp_pos _) (fubiniStudyWeight_pos d k α)

/-- Multiplicativity of `twistedFSWeight` under addition of metric shifts. -/
theorem twistedFSWeight_add_twist (d k : ℕ) (lam₁ lam₂ : ℝ) (α : Fin (d + 1) →₀ ℕ) :
    twistedFSWeight d k (lam₁ + lam₂) α =
      Real.exp (-(k : ℝ) * lam₁) * twistedFSWeight d k lam₂ α := by
  unfold twistedFSWeight
  rw [show -(k : ℝ) * (lam₁ + lam₂) = -(k : ℝ) * lam₁ + -(k : ℝ) * lam₂ by ring,
      Real.exp_add, mul_assoc]

/-- Antitonicity of `twistedFSWeight` with respect to the metric twist `lam`. -/
theorem twistedFSWeight_anti_twist (d k : ℕ) {lam₁ lam₂ : ℝ} (hlam : lam₁ ≤ lam₂)
    (α : Fin (d + 1) →₀ ℕ) :
    twistedFSWeight d k lam₂ α ≤ twistedFSWeight d k lam₁ α := by
  unfold twistedFSWeight
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (fubiniStudyWeight_pos d k α).le
  nlinarith [Nat.cast_nonneg (α := ℝ) k]

/-- Proportionality between twisted Fubini–Study and twisted Bombieri monomial norms. -/
theorem twistedFSWeight_mul_sqrt_choose_eq_bombieriTwistedWeight (d k : ℕ) (lam : ℝ)
    (α : Fin (d + 1) →₀ ℕ) :
    Real.sqrt ((k + d).choose d : ℝ) * twistedFSWeight d k lam α =
      bombieriTwistedWeight d k lam α := by
  unfold twistedFSWeight bombieriTwistedWeight
  rw [mul_left_comm, fubiniStudyWeight_mul_sqrt_choose_eq_bombieriWeight]

/-- Constant toric weights `fun _ ↦ lam` agree with `twistedFSWeight d k lam α` on degree-$k$
monomials `α ∈ Finset.univ.finsuppAntidiag k`. -/
theorem toricFSWeight_const_eq_twistedFSWeight {d k : ℕ} (lam : ℝ) {α : Fin (d + 1) →₀ ℕ}
    (hα : α ∈ (Finset.univ : Finset (Fin (d + 1))).finsuppAntidiag k) :
    toricFSWeight d k (fun _ ↦ lam) α = twistedFSWeight d k lam α := by
  unfold toricFSWeight twistedFSWeight
  have hsum : ∑ i : Fin (d + 1), (α i : ℝ) = (k : ℝ) := by
    exact_mod_cast multinomialFactorialProd_mem_finsuppAntidiag_iff.mp hα
  rw [← Finset.mul_sum, hsum, mul_comm lam (k : ℝ), neg_mul]

/-- If `∀ i, lam ≤ μ i`, then `toricFSWeight d k μ α ≤ twistedFSWeight d k lam α` for every
`α ∈ Finset.univ.finsuppAntidiag k`. -/
theorem toricFSWeight_le_twistedFSWeight_of_forall_ge {d k : ℕ} {lam : ℝ}
    {μ : Fin (d + 1) → ℝ} (hμ : ∀ i : Fin (d + 1), lam ≤ μ i) {α : Fin (d + 1) →₀ ℕ}
    (hα : α ∈ (Finset.univ : Finset (Fin (d + 1))).finsuppAntidiag k) :
    toricFSWeight d k μ α ≤ twistedFSWeight d k lam α := by
  rw [← toricFSWeight_const_eq_twistedFSWeight lam hα]
  unfold toricFSWeight
  refine mul_le_mul_of_nonneg_right ?_ (fubiniStudyWeight_pos d k α).le
  exact Real.exp_le_exp.mpr (neg_le_neg (Finset.sum_le_sum fun i _ ↦
    mul_le_mul_of_nonneg_right (hμ i) (Nat.cast_nonneg (α i))))

/-- Polynomial-times-exponential decay lemma: for every `N : ℕ` and `0 < lam`,
`((k : ℝ) + 1) ^ N * Real.exp (-(k : ℝ) * lam) → 0` as `k → ∞`. -/
theorem twistedFSWeight_tendsto_pow_mul_exp_neg (N : ℕ) {lam : ℝ} (hlam : 0 < lam) :
    Filter.Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1) ^ N * Real.exp (-(k : ℝ) * lam))
      Filter.atTop (nhds 0) := by
  have hg : Filter.Tendsto (fun k : ℕ ↦ lam * ((k : ℝ) + 1)) Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop hlam
      (Filter.tendsto_atTop_add_const_right Filter.atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
  have hscale := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero N).comp hg).const_mul
    (Real.exp lam / lam ^ N)
  rw [mul_zero] at hscale
  refine hscale.congr fun k ↦ ?_
  dsimp only [Function.comp_def]
  have hexp : Real.exp lam * Real.exp (-(lam * ((k : ℝ) + 1))) = Real.exp (-(k : ℝ) * lam) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc Real.exp lam / lam ^ N * ((lam * ((k : ℝ) + 1)) ^ N * Real.exp (-(lam * ((k : ℝ) + 1))))
      = (lam ^ N / lam ^ N) * ((k : ℝ) + 1) ^ N *
          (Real.exp lam * Real.exp (-(lam * ((k : ℝ) + 1)))) := by
        rw [mul_pow]
        ring
    _ = ((k : ℝ) + 1) ^ N * Real.exp (-(k : ℝ) * lam) := by
        rw [div_self (pow_ne_zero N hlam.ne'), one_mul, hexp]

/-- **Ample exponential small-minima decay with polynomial margin**: for any `d M : ℕ` and any
`0 < lam`, eventually for large `k`, every `α ∈ Finset.univ.finsuppAntidiag k` satisfies
`((k : ℝ) + 1) ^ M * twistedFSWeight d k lam α ≤ 1 / ((k + d).choose d : ℝ)`. -/
theorem twistedFSWeight_eventually_pow_mul_le_inv_choose (d M : ℕ) {lam : ℝ} (hlam : 0 < lam) :
    ∀ᶠ k : ℕ in Filter.atTop,
      ∀ α ∈ (Finset.univ : Finset (Fin (d + 1))).finsuppAntidiag k,
        ((k : ℝ) + 1) ^ M * twistedFSWeight d k lam α ≤ 1 / ((k + d).choose d : ℝ) := by
  have hev : ∀ᶠ k : ℕ in Filter.atTop,
      ((k : ℝ) + 1) ^ (M + d) * Real.exp (-(k : ℝ) * lam) < 1 :=
    (twistedFSWeight_tendsto_pow_mul_exp_neg (M + d) hlam).eventually (gt_mem_nhds zero_lt_one)
  refine hev.mono fun k hk α hα ↦ ?_
  rw [le_div_iff₀ (Nat.cast_pos.mpr (multinomialFactorialProd_choose_pos d k))]
  have hch_le : ((k + d).choose d : ℝ) ≤ ((k : ℝ) + 1) ^ d := by
    exact_mod_cast multinomialFactorialProd_choose_le_pow d k
  have hw_le : fubiniStudyWeight d k α ≤ 1 := fubiniStudyWeight_le_one_of_mem_finsuppAntidiag hα
  calc ((k : ℝ) + 1) ^ M * twistedFSWeight d k lam α * ((k + d).choose d : ℝ)
      = ((k : ℝ) + 1) ^ M * ((k + d).choose d : ℝ) * Real.exp (-(k : ℝ) * lam) *
          fubiniStudyWeight d k α := by
        unfold twistedFSWeight
        ring
    _ ≤ ((k : ℝ) + 1) ^ M * ((k : ℝ) + 1) ^ d * Real.exp (-(k : ℝ) * lam) * 1 := by
        have hstep1 : ((k : ℝ) + 1) ^ M * ((k + d).choose d : ℝ) * Real.exp (-(k : ℝ) * lam) ≤
            ((k : ℝ) + 1) ^ M * ((k : ℝ) + 1) ^ d * Real.exp (-(k : ℝ) * lam) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hch_le (by positivity)) (Real.exp_pos _).le
        exact mul_le_mul hstep1 hw_le (fubiniStudyWeight_pos d k α).le (by positivity)
    _ = ((k : ℝ) + 1) ^ (M + d) * Real.exp (-(k : ℝ) * lam) := by rw [pow_add, mul_one]
    _ ≤ 1 := hk.le

/-- **Small-minima reciprocal-rank bound** (`M = 0`): for `0 < lam`, eventually for large `k`,
`∀ α ∈ Finset.univ.finsuppAntidiag k, twistedFSWeight d k lam α ≤ 1 / ((k + d).choose d : ℝ)`. -/
theorem twistedFSWeight_eventually_le_inv_choose (d : ℕ) {lam : ℝ} (hlam : 0 < lam) :
    ∀ᶠ k : ℕ in Filter.atTop,
      ∀ α ∈ (Finset.univ : Finset (Fin (d + 1))).finsuppAntidiag k,
        twistedFSWeight d k lam α ≤ 1 / ((k + d).choose d : ℝ) := by
  refine (twistedFSWeight_eventually_pow_mul_le_inv_choose d 0 hlam).mono fun k hk α hα ↦ ?_
  simpa using hk α hα

/-- For `0 < lam`, eventually for large `k`, every monomial has `twistedFSWeight d k lam α ≤ 1`. -/
theorem twistedFSWeight_eventually_le_one (d : ℕ) {lam : ℝ} (hlam : 0 < lam) :
    ∀ᶠ k : ℕ in Filter.atTop,
      ∀ α ∈ (Finset.univ : Finset (Fin (d + 1))).finsuppAntidiag k,
        twistedFSWeight d k lam α ≤ 1 := by
  refine (twistedFSWeight_eventually_le_inv_choose d hlam).mono fun k hk α hα ↦ ?_
  have h1 : (1 : ℝ) ≤ ((k + d).choose d : ℝ) := by
    exact_mod_cast multinomialFactorialProd_choose_pos d k
  exact (hk α hα).trans (div_le_one_of_le₀ h1 (Nat.cast_nonneg _))

/-- For any strictly positive toric weight vector (`∀ i, 0 < μ i`), eventually for large `k`,
`∀ α ∈ Finset.univ.finsuppAntidiag k, toricFSWeight d k μ α ≤ 1 / ((k + d).choose d : ℝ)`. -/
theorem toricFSWeight_eventually_le_inv_choose (d : ℕ) {μ : Fin (d + 1) → ℝ}
    (hμ : ∀ i : Fin (d + 1), 0 < μ i) :
    ∀ᶠ k : ℕ in Filter.atTop,
      ∀ α ∈ (Finset.univ : Finset (Fin (d + 1))).finsuppAntidiag k,
        toricFSWeight d k μ α ≤ 1 / ((k + d).choose d : ℝ) := by
  let lam := Finset.univ.inf' Finset.univ_nonempty μ
  have hlam : 0 < lam := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hμ i
  have hle : ∀ i : Fin (d + 1), lam ≤ μ i := fun i ↦ Finset.inf'_le μ (Finset.mem_univ i)
  refine (twistedFSWeight_eventually_le_inv_choose d hlam).mono fun k hk α hα ↦ ?_
  exact (toricFSWeight_le_twistedFSWeight_of_forall_ge hle hα).trans (hk α hα)

/-- Untwisted Fubini–Study log-factorial sum over `Finset.univ.finsuppAntidiag k`. -/
noncomputable def fubiniStudyLogSum (d k : ℕ) : ℝ :=
  ∑ α ∈ (Finset.univ : Finset (Fin (d + 1))).finsuppAntidiag k,
    Real.log (((k + d).factorial : ℝ) / ((multinomialFactorialProd d α * d.factorial : ℕ) : ℝ))

/-- Untwisted Bombieri log-factorial sum over `Finset.univ.finsuppAntidiag k`. -/
noncomputable def bombieriLogSum (d k : ℕ) : ℝ :=
  ∑ α ∈ (Finset.univ : Finset (Fin (d + 1))).finsuppAntidiag k,
    Real.log ((k.factorial : ℝ) / (multinomialFactorialProd d α : ℝ))

/-- Fubini–Study Arakelov Euler characteristic on degree-$k$ global sections. -/
noncomputable def fubiniStudyArithChi (d k : ℕ) (lam : ℝ) : ℝ :=
  -∑ α ∈ (Finset.univ : Finset (Fin (d + 1))).finsuppAntidiag k,
    Real.log (twistedFSWeight d k lam α)

/-- Bargmann–Bombieri Arakelov Euler characteristic. -/
noncomputable def bombieriArithChi (d k : ℕ) (lam : ℝ) : ℝ :=
  -∑ α ∈ (Finset.univ : Finset (Fin (d + 1))).finsuppAntidiag k,
    Real.log (bombieriTwistedWeight d k lam α)

/-- Toric Fubini–Study Arakelov Euler characteristic. -/
noncomputable def fubiniStudyToricArithChi (d k : ℕ) (μ : Fin (d + 1) → ℝ) : ℝ :=
  -∑ α ∈ (Finset.univ : Finset (Fin (d + 1))).finsuppAntidiag k, Real.log (toricFSWeight d k μ α)

/-- At degree `0`, `fubiniStudyLogSum d 0 = 0`. -/
@[scoped simp] theorem fubiniStudyLogSum_zero (d : ℕ) : fubiniStudyLogSum d 0 = 0 := by
  unfold fubiniStudyLogSum
  rw [Finset.finsuppAntidiag_zero, Finset.sum_singleton, multinomialFactorialProd_zero,
      one_mul, zero_add, div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)), Real.log_one]

/-- At degree `0`, `fubiniStudyArithChi d 0 lam = 0` for every twist `lam`. -/
@[scoped simp] theorem fubiniStudyArithChi_zero_deg (d : ℕ) (lam : ℝ) :
    fubiniStudyArithChi d 0 lam = 0 := by simp [fubiniStudyArithChi, Finset.finsuppAntidiag_zero]

/-- At degree `0`, `bombieriArithChi d 0 lam = 0` for every twist `lam`. -/
@[scoped simp] theorem bombieriArithChi_zero_deg (d : ℕ) (lam : ℝ) :
    bombieriArithChi d 0 lam = 0 := by
  simp [bombieriArithChi, bombieriTwistedWeight, Finset.finsuppAntidiag_zero]

/-- Pointwise logarithm identity for `twistedFSWeight`. -/
theorem twistedFSWeight_neg_log (d k : ℕ) (lam : ℝ) (α : Fin (d + 1) →₀ ℕ) :
    -Real.log (twistedFSWeight d k lam α) =
      (1 / 2 : ℝ) *
        Real.log (((k + d).factorial : ℝ) /
          ((multinomialFactorialProd d α * d.factorial : ℕ) : ℝ)) +
        (k : ℝ) * lam := by
  unfold twistedFSWeight fubiniStudyWeight fubiniStudySqWeight
  have hnum_pos : (0 : ℝ) < ((multinomialFactorialProd d α * d.factorial : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.mul_pos (multinomialFactorialProd_pos d α) (Nat.factorial_pos d))
  have hden_pos : (0 : ℝ) < ((k + d).factorial : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos (k + d))
  have hsq_pos : 0 < ((multinomialFactorialProd d α * d.factorial : ℕ) : ℝ) /
      ((k + d).factorial : ℝ) := div_pos hnum_pos hden_pos
  rw [Real.log_mul (Real.exp_pos _).ne' (Real.sqrt_pos.mpr hsq_pos).ne', Real.log_exp,
      Real.log_sqrt hsq_pos.le, Real.log_div hnum_pos.ne' hden_pos.ne',
      Real.log_div hden_pos.ne' hnum_pos.ne']
  ring

/-- Pointwise logarithm identity for `bombieriTwistedWeight`. -/
theorem bombieriTwistedWeight_neg_log (d k : ℕ) (lam : ℝ) (α : Fin (d + 1) →₀ ℕ) :
    -Real.log (bombieriTwistedWeight d k lam α) =
      (1 / 2 : ℝ) * Real.log ((k.factorial : ℝ) / (multinomialFactorialProd d α : ℝ)) +
        (k : ℝ) * lam := by
  unfold bombieriTwistedWeight bombieriWeight bombieriSqWeight
  have hnum_pos : (0 : ℝ) < (multinomialFactorialProd d α : ℝ) :=
    Nat.cast_pos.mpr (multinomialFactorialProd_pos d α)
  have hden_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hsq_pos : 0 < (multinomialFactorialProd d α : ℝ) / (k.factorial : ℝ) :=
    div_pos hnum_pos hden_pos
  rw [Real.log_mul (Real.exp_pos _).ne' (Real.sqrt_pos.mpr hsq_pos).ne', Real.log_exp,
      Real.log_sqrt hsq_pos.le, Real.log_div hnum_pos.ne' hden_pos.ne',
      Real.log_div hden_pos.ne' hnum_pos.ne']
  ring

/-- **Exact Closed-Form Log-Factorial Expansion** of `fubiniStudyArithChi` in terms of
`(k + d)! / (d! * ∏_i α_i!)` and the metric shift `((k + d).choose d : ℝ) * k * lam`. -/
theorem fubiniStudyArithChi_eq_half_sum_log_add_twist (d k : ℕ) (lam : ℝ) :
    fubiniStudyArithChi d k lam =
      (1 / 2 : ℝ) *
        (∑ α ∈ (Finset.univ : Finset (Fin (d + 1))).finsuppAntidiag k,
          Real.log (((k + d).factorial : ℝ) /
            ((multinomialFactorialProd d α * d.factorial : ℕ) : ℝ))) +
        ((k + d).choose d : ℝ) * (k : ℝ) * lam := by
  unfold fubiniStudyArithChi
  rw [← Finset.sum_neg_distrib]
  simp_rw [twistedFSWeight_neg_log]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      multinomialFactorialProd_card_finsuppAntidiag, nsmul_eq_mul, mul_assoc]

/-- Closed-form log-factorial expansion of `bombieriArithChi`. -/
theorem bombieriArithChi_eq_half_sum_log_add_twist (d k : ℕ) (lam : ℝ) :
    bombieriArithChi d k lam =
      (1 / 2 : ℝ) *
        (∑ α ∈ (Finset.univ : Finset (Fin (d + 1))).finsuppAntidiag k,
          Real.log ((k.factorial : ℝ) / (multinomialFactorialProd d α : ℝ))) +
        ((k + d).choose d : ℝ) * (k : ℝ) * lam := by
  unfold bombieriArithChi
  rw [← Finset.sum_neg_distrib]
  simp_rw [bombieriTwistedWeight_neg_log]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      multinomialFactorialProd_card_finsuppAntidiag, nsmul_eq_mul, mul_assoc]

/-- Untwisted `fubiniStudyArithChi` equals `-(1 / 2) * Real.log (fubiniStudyGramDet d k)`. -/
theorem fubiniStudyArithChi_zero_twist_eq_neg_half_log_gramDet (d k : ℕ) :
    fubiniStudyArithChi d k 0 = -(1 / 2 : ℝ) * Real.log (fubiniStudyGramDet d k) := by
  unfold fubiniStudyArithChi fubiniStudyGramDet
  rw [Real.log_prod fun α _ ↦ (fubiniStudySqWeight_pos d k α).ne']
  simp_rw [twistedFSWeight_zero_twist]
  unfold fubiniStudyWeight
  have hrew : ∀ α : Fin (d + 1) →₀ ℕ,
      Real.log (Real.sqrt (fubiniStudySqWeight d k α)) =
        (1 / 2 : ℝ) * Real.log (fubiniStudySqWeight d k α) := fun α ↦ by
    rw [Real.log_sqrt (fubiniStudySqWeight_pos d k α).le]
    ring
  simp_rw [hrew, ← Finset.mul_sum]
  ring

/-- Nonnegativity `0 ≤ bombieriLogSum d k` for all `d, k : ℕ`. -/
theorem bombieriLogSum_nonneg (d k : ℕ) : 0 ≤ bombieriLogSum d k := by
  unfold bombieriLogSum
  refine Finset.sum_nonneg fun α hα ↦ Real.log_nonneg ?_
  rw [one_le_div (Nat.cast_pos.mpr (multinomialFactorialProd_pos d α))]
  exact_mod_cast multinomialFactorialProd_le_factorial_of_mem_finsuppAntidiag hα

/-- Nonnegativity `0 ≤ fubiniStudyLogSum d k` for all `d, k : ℕ`. -/
theorem fubiniStudyLogSum_nonneg (d k : ℕ) : 0 ≤ fubiniStudyLogSum d k := by
  unfold fubiniStudyLogSum
  refine Finset.sum_nonneg fun α hα ↦ Real.log_nonneg ?_
  rw [one_le_div
    (Nat.cast_pos.mpr (Nat.mul_pos (multinomialFactorialProd_pos d α) (Nat.factorial_pos d)))]
  have hle : multinomialFactorialProd d α * d.factorial ≤ (k + d).factorial := by
    rw [← Nat.add_choose_mul_factorial_mul_factorial k d]
    have h1 : 1 * multinomialFactorialProd d α ≤ (k + d).choose d * k.factorial :=
      Nat.mul_le_mul (multinomialFactorialProd_choose_pos d k)
        (multinomialFactorialProd_le_factorial_of_mem_finsuppAntidiag hα)
    rw [one_mul] at h1
    exact Nat.mul_le_mul_right d.factorial h1
  exact_mod_cast hle

/-- **Exact Bombieri vs. Fubini–Study Covolume Difference Formula**:
`fubiniStudyArithChi d k lam - bombieriArithChi d k lam` equals
`(1 / 2) * ((k + d).choose d : ℝ) * Real.log ((k + d).choose d : ℝ)`, independent of `lam`. -/
theorem fubiniStudyArithChi_sub_bombieriArithChi (d k : ℕ) (lam : ℝ) :
    fubiniStudyArithChi d k lam - bombieriArithChi d k lam =
      (1 / 2 : ℝ) * ((k + d).choose d : ℝ) * Real.log ((k + d).choose d : ℝ) := by
  unfold fubiniStudyArithChi bombieriArithChi
  have hch_pos : (0 : ℝ) < ((k + d).choose d : ℝ) :=
    Nat.cast_pos.mpr (multinomialFactorialProd_choose_pos d k)
  have hdiff : ∀ α : Fin (d + 1) →₀ ℕ,
      Real.log (bombieriTwistedWeight d k lam α) - Real.log (twistedFSWeight d k lam α) =
        (1 / 2 : ℝ) * Real.log ((k + d).choose d : ℝ) := fun α ↦ by
    rw [← twistedFSWeight_mul_sqrt_choose_eq_bombieriTwistedWeight d k lam α,
        Real.log_mul (Real.sqrt_pos.mpr hch_pos).ne' (twistedFSWeight_pos d k lam α).ne',
        Real.log_sqrt (Nat.cast_nonneg _)]
    ring
  have hsum : -∑ α ∈ (Finset.univ : Finset (Fin (d + 1))).finsuppAntidiag k,
        Real.log (twistedFSWeight d k lam α) -
      -∑ α ∈ (Finset.univ : Finset (Fin (d + 1))).finsuppAntidiag k,
        Real.log (bombieriTwistedWeight d k lam α) =
      ∑ α ∈ (Finset.univ : Finset (Fin (d + 1))).finsuppAntidiag k,
        (Real.log (bombieriTwistedWeight d k lam α) - Real.log (twistedFSWeight d k lam α)) := by
    rw [Finset.sum_sub_distrib]
    ring
  rw [hsum]
  simp_rw [hdiff]
  rw [Finset.sum_const, multinomialFactorialProd_card_finsuppAntidiag, nsmul_eq_mul]
  ring

/-- Difference of untwisted log-factorial sums:
`fubiniStudyLogSum d k - bombieriLogSum d k` equals
`((k + d).choose d : ℝ) * Real.log ((k + d).choose d : ℝ)`. -/
theorem fubiniStudyLogSum_sub_bombieriLogSum (d k : ℕ) :
    fubiniStudyLogSum d k - bombieriLogSum d k =
      ((k + d).choose d : ℝ) * Real.log ((k + d).choose d : ℝ) := by
  have h := fubiniStudyArithChi_sub_bombieriArithChi d k 0
  rw [fubiniStudyArithChi_eq_half_sum_log_add_twist,
      bombieriArithChi_eq_half_sum_log_add_twist] at h
  unfold fubiniStudyLogSum bombieriLogSum
  linarith

/-- **Asymptotic Equivalence at Arithmetic Hilbert–Samuel Scale $k^{d + 1} / (d + 1)!$**:
`((d + 1).factorial : ℝ) * (fubiniStudyArithChi d k lam - bombieriArithChi d k lam) / k ^ (d + 1)`
tends to `0` as `k → ∞`. -/
theorem fubiniStudyArithChi_sub_bombieriArithChi_tendsto_zero (d : ℕ) (lam : ℝ) :
    Filter.Tendsto
      (fun k : ℕ ↦
        ((d + 1).factorial : ℝ) *
          (fubiniStudyArithChi d k lam - bombieriArithChi d k lam) / (k : ℝ) ^ (d + 1))
      Filter.atTop (nhds 0) := by
  have hlog0 : Filter.Tendsto (fun k : ℕ ↦ Real.log ((k : ℝ) + 1) / (k : ℝ))
      Filter.atTop (nhds 0) := by
    refine ((Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp
      (Filter.tendsto_atTop_add_const_right Filter.atTop (1 : ℝ) tendsto_natCast_atTop_atTop)).congr
      fun k ↦ ?_
    dsimp only [Function.comp_def]
    ring
  let C : ℝ := ((d + 1).factorial : ℝ) * (1 / 2 : ℝ) * (2 : ℝ) ^ d * (d : ℝ)
  have hupper_tend : Filter.Tendsto (fun k : ℕ ↦ C * (Real.log ((k : ℝ) + 1) / (k : ℝ)))
      Filter.atTop (nhds 0) := by simpa using hlog0.const_mul C
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_tend ?_ ?_
  · refine Filter.Eventually.of_forall fun k ↦ ?_
    rw [fubiniStudyArithChi_sub_bombieriArithChi]
    have hlog_nonneg : 0 ≤ Real.log ((k + d).choose d : ℝ) :=
      Real.log_nonneg (by exact_mod_cast multinomialFactorialProd_choose_pos d k)
    positivity
  · refine (Filter.eventually_ge_atTop 1).mono fun k hk ↦ ?_
    rw [fubiniStudyArithChi_sub_bombieriArithChi]
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have hkpow_pos : (0 : ℝ) < (k : ℝ) ^ d := pow_pos hk_pos d
    have hch_real : ((k + d).choose d : ℝ) ≤ (2 : ℝ) ^ d * (k : ℝ) ^ d := by
      exact_mod_cast (multinomialFactorialProd_choose_le_pow d k).trans
        ((Nat.pow_le_pow_left (by omega) d).trans_eq (Nat.mul_pow 2 k d))
    have hch_le_pow1 : ((k + d).choose d : ℝ) ≤ ((k : ℝ) + 1) ^ d := by
      exact_mod_cast multinomialFactorialProd_choose_le_pow d k
    have hlog_le : Real.log ((k + d).choose d : ℝ) ≤ (d : ℝ) * Real.log ((k : ℝ) + 1) :=
      (Real.log_le_log (Nat.cast_pos.mpr (multinomialFactorialProd_choose_pos d k))
        hch_le_pow1).trans_eq (Real.log_pow ((k : ℝ) + 1) d)
    have hlog_nonneg : 0 ≤ Real.log ((k + d).choose d : ℝ) :=
      Real.log_nonneg (by exact_mod_cast multinomialFactorialProd_choose_pos d k)
    have hprod_le : ((k + d).choose d : ℝ) * Real.log ((k + d).choose d : ℝ) ≤
        ((2 : ℝ) ^ d * (k : ℝ) ^ d) * ((d : ℝ) * Real.log ((k : ℝ) + 1)) :=
      mul_le_mul hch_real hlog_le hlog_nonneg (by positivity)
    calc ((d + 1).factorial : ℝ) *
          ((1 / 2 : ℝ) * ((k + d).choose d : ℝ) * Real.log ((k + d).choose d : ℝ)) /
          (k : ℝ) ^ (d + 1)
        = (((d + 1).factorial : ℝ) * (1 / 2 : ℝ)) *
            (((k + d).choose d : ℝ) * Real.log ((k + d).choose d : ℝ)) /
            ((k : ℝ) ^ d * (k : ℝ)) := by
          rw [pow_succ]
          ring
      _ ≤ (((d + 1).factorial : ℝ) * (1 / 2 : ℝ)) *
            (((2 : ℝ) ^ d * (k : ℝ) ^ d) * ((d : ℝ) * Real.log ((k : ℝ) + 1))) /
            ((k : ℝ) ^ d * (k : ℝ)) :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hprod_le (by positivity)) (by positivity)
      _ = C * (Real.log ((k : ℝ) + 1) / (k : ℝ)) := by
          dsimp only [C]
          field_simp [hk_pos.ne', hkpow_pos.ne']

/-!
## Section 4. Fiberwise Marginal Reduction to 1D Binomial Sums and Toric Barycenter Formula
-/

/-- Coordinate-permutation symmetry of marginal sums over `Finset.univ.finsuppAntidiag k`: for any
`f : ℕ → ℝ` and `i, i' : Fin (d + 1)`, `∑ α, f (α i) = ∑ α, f (α i')`. -/
theorem fubiniStudy_sum_finsuppAntidiag_eval_eq (d k : ℕ) (f : ℕ → ℝ) (i i' : Fin (d + 1)) :
    (∑ α ∈ (Finset.univ : Finset (Fin (d + 1))).finsuppAntidiag k, f (α i)) =
      ∑ α ∈ (Finset.univ : Finset (Fin (d + 1))).finsuppAntidiag k, f (α i') := by
  let σ : Fin (d + 1) ≃ Fin (d + 1) := Equiv.swap i i'
  refine Finset.sum_equiv (Finsupp.equivCongrLeft σ) (fun α ↦ ?_) (fun α _ ↦ ?_)
  · rw [multinomialFactorialProd_mem_finsuppAntidiag_iff,
        multinomialFactorialProd_mem_finsuppAntidiag_iff]
    have hrew : ∀ j : Fin (d + 1), Finsupp.equivCongrLeft σ α j = α (σ.symm j) := fun j ↦ by
      rw [Finsupp.equivCongrLeft_apply, Finsupp.equivMapDomain_apply]
    simp_rw [hrew]
    rw [Equiv.sum_comp σ.symm fun j ↦ α j]
  · rw [Finsupp.equivCongrLeft_apply, Finsupp.equivMapDomain_apply]
    dsimp only [σ]
    rw [Equiv.symm_swap, Equiv.swap_apply_right]

/-- **Coordinate independence of marginal log-factorial sums**: summing `Real.log ((α i)!)` over
`Finset.univ.finsuppAntidiag k` is independent of `i : Fin (d + 1)`. -/
theorem fubiniStudy_sum_log_factorial_eval_eq (d k : ℕ) (i i' : Fin (d + 1)) :
    (∑ α ∈ (Finset.univ : Finset (Fin (d + 1))).finsuppAntidiag k,
        Real.log ((α i).factorial : ℝ)) =
      ∑ α ∈ (Finset.univ : Finset (Fin (d + 1))).finsuppAntidiag k,
        Real.log ((α i').factorial : ℝ) :=
  fubiniStudy_sum_finsuppAntidiag_eval_eq d k (fun j ↦ Real.log (j.factorial : ℝ)) i i'

/-- Barycentric exponent sum identity: `(d + 1) * ∑_{|α| = k} α_i = \binom{k + d}{d} * k`. -/
theorem fubiniStudy_sum_eval_cast_eq (d k : ℕ) (i : Fin (d + 1)) :
    (d + 1 : ℝ) *
        (∑ α ∈ (Finset.univ : Finset (Fin (d + 1))).finsuppAntidiag k, (α i : ℝ)) =
      ((k + d).choose d : ℝ) * (k : ℝ) := by
  have hall : ∀ j : Fin (d + 1),
      (∑ α ∈ (Finset.univ : Finset (Fin (d + 1))).finsuppAntidiag k, (α j : ℝ)) =
        ∑ α ∈ (Finset.univ : Finset (Fin (d + 1))).finsuppAntidiag k, (α i : ℝ) :=
    fun j ↦ fubiniStudy_sum_finsuppAntidiag_eval_eq d k (fun m : ℕ ↦ (m : ℝ)) j i
  have htot : (∑ j : Fin (d + 1),
        ∑ α ∈ (Finset.univ : Finset (Fin (d + 1))).finsuppAntidiag k, (α j : ℝ)) =
      ((k + d).choose d : ℝ) * (k : ℝ) := by
    rw [Finset.sum_comm]
    have hinner : ∀ α ∈ (Finset.univ : Finset (Fin (d + 1))).finsuppAntidiag k,
        (∑ j : Fin (d + 1), (α j : ℝ)) = (k : ℝ) := fun α hα ↦ by
      exact_mod_cast multinomialFactorialProd_mem_finsuppAntidiag_iff.mp hα
    rw [Finset.sum_congr rfl hinner, Finset.sum_const,
        multinomialFactorialProd_card_finsuppAntidiag, nsmul_eq_mul]
  rw [← htot]
  simp_rw [hall]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
      Nat.cast_one]

/-- **Toric Barycenter Shift Formula**: twisting the Fubini–Study metric by diagonal toric weights
`μ : Fin (d + 1) → ℝ` shifts `fubiniStudyArithChi d k 0` by the arithmetic mean
$\bar{\mu} = \frac{1}{d + 1} \sum_{i = 0}^d \mu_i$ multiplied by $\binom{k + d}{d} k$. -/
theorem fubiniStudyToricArithChi_eq_barycenter_shift (d k : ℕ) (μ : Fin (d + 1) → ℝ) :
    fubiniStudyToricArithChi d k μ =
      fubiniStudyArithChi d k 0 +
        ((k + d).choose d : ℝ) * (k : ℝ) * ((∑ i : Fin (d + 1), μ i) / (d + 1 : ℝ)) := by
  unfold fubiniStudyToricArithChi fubiniStudyArithChi
  have hlog : ∀ α : Fin (d + 1) →₀ ℕ,
      Real.log (toricFSWeight d k μ α) =
        -(∑ i : Fin (d + 1), μ i * (α i : ℝ)) + Real.log (fubiniStudyWeight d k α) := fun α ↦ by
    unfold toricFSWeight
    rw [Real.log_mul (Real.exp_pos _).ne' (fubiniStudyWeight_pos d k α).ne', Real.log_exp]
  simp_rw [hlog, twistedFSWeight_zero_twist, Finset.sum_add_distrib]
  have hd_ne : (d + 1 : ℝ) ≠ 0 := by positivity
  have htor : (∑ α ∈ (Finset.univ : Finset (Fin (d + 1))).finsuppAntidiag k,
        ∑ i : Fin (d + 1), μ i * (α i : ℝ)) =
      ((k + d).choose d : ℝ) * (k : ℝ) * ((∑ i : Fin (d + 1), μ i) / (d + 1 : ℝ)) := by
    rw [Finset.sum_comm]
    have hcoord : ∀ i : Fin (d + 1),
        (∑ α ∈ (Finset.univ : Finset (Fin (d + 1))).finsuppAntidiag k, μ i * (α i : ℝ)) =
          μ i * (((k + d).choose d : ℝ) * (k : ℝ) / (d + 1 : ℝ)) := fun i ↦ by
      rw [← Finset.mul_sum]
      have hdiv : (∑ α ∈ (Finset.univ : Finset (Fin (d + 1))).finsuppAntidiag k, (α i : ℝ)) =
          ((k + d).choose d : ℝ) * (k : ℝ) / (d + 1 : ℝ) := by
        rw [eq_div_iff hd_ne, mul_comm, fubiniStudy_sum_eval_cast_eq d k i]
      rw [hdiv]
    simp_rw [hcoord, ← Finset.sum_mul]
    ring
  rw [Finset.sum_neg_distrib, htor]
  ring

/-- Marginal hyperplane slice cardinality `(m + d - 1).choose (d - 1)` when `1 ≤ d`. -/
theorem fubiniStudy_card_erase_finsuppAntidiag {d : ℕ} (hd : 1 ≤ d) (i : Fin (d + 1)) (m : ℕ) :
    (((Finset.univ : Finset (Fin (d + 1))).erase i).finsuppAntidiag m).card =
      (m + d - 1).choose (d - 1) := by
  rw [Finset.card_finsuppAntidiag_nat_eq_choose,
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
      show d + 1 - 1 + m - 1 = (d - 1) + m by omega, ← Nat.choose_symm_add,
      show (d - 1) + m = m + d - 1 by omega]

/-- **Fiberwise Marginal 1D Binomial Reduction** for `f : ℕ → ℝ` when `1 ≤ d`. -/
theorem fubiniStudy_sum_finsuppAntidiag_eq_sum_range {d : ℕ} (hd : 1 ≤ d) (k : ℕ)
    (f : ℕ → ℝ) (i : Fin (d + 1)) :
    (∑ α ∈ (Finset.univ : Finset (Fin (d + 1))).finsuppAntidiag k, f (α i)) =
      ∑ j ∈ Finset.range (k + 1), ((k - j + d - 1).choose (d - 1) : ℝ) * f j := by
  let S : Finset (Fin (d + 1) →₀ ℕ) := (Finset.univ : Finset (Fin (d + 1))).finsuppAntidiag k
  let s : Finset (Fin (d + 1)) := (Finset.univ : Finset (Fin (d + 1))).erase i
  have hmaps : ∀ α ∈ S, α i ∈ Finset.range (k + 1) := fun α hα ↦ by
    have hsum := multinomialFactorialProd_mem_finsuppAntidiag_iff.mp hα
    have hle : α i ≤ k := hsum ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    rw [Finset.mem_range]
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hcongr : (∑ α ∈ S with α i = j, f (α i)) = ∑ α ∈ S with α i = j, f j :=
    Finset.sum_congr rfl fun α hα ↦ by rw [(Finset.mem_filter.mp hα).2]
  rw [hcongr, Finset.sum_const, nsmul_eq_mul]
  congr 1
  have hcard : ({α ∈ S | α i = j} : Finset (Fin (d + 1) →₀ ℕ)).card =
      (s.finsuppAntidiag (k - j)).card := by
    refine Finset.card_bij (fun α _ ↦ α.update i 0) ?_ ?_ ?_
    · intro α hα
      rcases Finset.mem_filter.mp hα with ⟨hαS, hαi⟩
      have hsum := multinomialFactorialProd_mem_finsuppAntidiag_iff.mp hαS
      rw [Finset.mem_finsuppAntidiag]
      refine ⟨?_, fun m hm ↦ ?_⟩
      · have herase : (∑ m ∈ s, α.update i 0 m) = ∑ m ∈ s, α m :=
          Finset.sum_congr rfl fun m hm ↦ by simp [Finset.ne_of_mem_erase hm]
        rw [herase]
        have hsplit := Finset.add_sum_erase (Finset.univ : Finset (Fin (d + 1)))
          (fun m ↦ α m) (Finset.mem_univ i)
        dsimp only [s]
        omega
      · rw [Finsupp.mem_support_iff] at hm
        refine Finset.mem_erase.mpr ⟨fun hmi ↦ hm ?_, Finset.mem_univ m⟩
        subst hmi
        simp
    · intro α₁ hα₁ α₂ hα₂ hupd
      ext m
      by_cases hmi : m = i
      · rw [hmi, (Finset.mem_filter.mp hα₁).2, (Finset.mem_filter.mp hα₂).2]
      · simpa [hmi] using Finsupp.ext_iff.mp hupd m
    · intro β hβ
      rcases Finset.mem_finsuppAntidiag.mp hβ with ⟨hβsum, hβsupp⟩
      refine ⟨β.update i j, ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨?_, by simp⟩
        rw [multinomialFactorialProd_mem_finsuppAntidiag_iff,
            ← Finset.add_sum_erase (Finset.univ : Finset (Fin (d + 1))) _ (Finset.mem_univ i)]
        have herase : (∑ m ∈ s, β.update i j m) = ∑ m ∈ s, β m :=
          Finset.sum_congr rfl fun m hm ↦ by simp [Finset.ne_of_mem_erase hm]
        dsimp only [s] at herase hβsum
        rw [herase, hβsum]
        simp [hj_le]
      · ext m
        by_cases hmi : m = i
        · subst hmi
          have hβ0 : β m = 0 := Finsupp.notMem_support_iff.mp fun hm ↦
            (Finset.notMem_erase m Finset.univ) (hβsupp hm)
          simp [hβ0]
        · simp [hmi]
  rw [hcard]
  exact congrArg Nat.cast (fubiniStudy_card_erase_finsuppAntidiag hd i (k - j))

/-- **Marginal Log-Factorial 1D Binomial Identity** when `1 ≤ d`. -/
theorem fubiniStudy_sum_log_factorial_eq_sum_range {d : ℕ} (hd : 1 ≤ d) (k : ℕ)
    (i : Fin (d + 1)) :
    (∑ α ∈ (Finset.univ : Finset (Fin (d + 1))).finsuppAntidiag k,
        Real.log ((α i).factorial : ℝ)) =
      ∑ j ∈ Finset.range (k + 1),
        ((k - j + d - 1).choose (d - 1) : ℝ) * Real.log (j.factorial : ℝ) :=
  fubiniStudy_sum_finsuppAntidiag_eq_sum_range hd k (fun j ↦ Real.log (j.factorial : ℝ)) i

/-- **Canonical 1-Variable Reduction Identity** for `fubiniStudyLogSum d k` when `1 ≤ d`. -/
theorem fubiniStudyLogSum_eq_one_var_sum {d : ℕ} (hd : 1 ≤ d) (k : ℕ) :
    fubiniStudyLogSum d k =
      ((k + d).choose d : ℝ) * Real.log (((k + d).factorial : ℝ) / (d.factorial : ℝ)) -
        (d + 1 : ℝ) *
          ∑ j ∈ Finset.range (k + 1),
            ((k - j + d - 1).choose (d - 1) : ℝ) * Real.log (j.factorial : ℝ) := by
  unfold fubiniStudyLogSum
  have hterm : ∀ α : Fin (d + 1) →₀ ℕ,
      Real.log (((k + d).factorial : ℝ) / ((multinomialFactorialProd d α * d.factorial : ℕ) : ℝ)) =
        Real.log (((k + d).factorial : ℝ) / (d.factorial : ℝ)) -
          ∑ i : Fin (d + 1), Real.log ((α i).factorial : ℝ) := fun α ↦ by
    have hkd_ne : ((k + d).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k + d))
    have hd_ne : (d.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
    have hm_ne : (multinomialFactorialProd d α : ℝ) ≠ 0 :=
      (Nat.cast_pos.mpr (multinomialFactorialProd_pos d α)).ne'
    rw [Nat.cast_mul, mul_comm, ← div_div, Real.log_div (div_ne_zero hkd_ne hd_ne) hm_ne]
    congr 1
    unfold multinomialFactorialProd
    rw [Nat.cast_prod, Real.log_prod fun i _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (α i))]
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, Finset.sum_const,
      multinomialFactorialProd_card_finsuppAntidiag, nsmul_eq_mul, Finset.sum_comm]
  congr 1
  simp_rw [fubiniStudy_sum_log_factorial_eq_sum_range hd k]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
      Nat.cast_one]

/-- Canonical 1-variable reduction identity for `bombieriLogSum d k` when `1 ≤ d`. -/
theorem bombieriLogSum_eq_one_var_sum {d : ℕ} (hd : 1 ≤ d) (k : ℕ) :
    bombieriLogSum d k =
      ((k + d).choose d : ℝ) * Real.log (k.factorial : ℝ) -
        (d + 1 : ℝ) *
          ∑ j ∈ Finset.range (k + 1),
            ((k - j + d - 1).choose (d - 1) : ℝ) * Real.log (j.factorial : ℝ) := by
  unfold bombieriLogSum
  have hterm : ∀ α : Fin (d + 1) →₀ ℕ,
      Real.log ((k.factorial : ℝ) / (multinomialFactorialProd d α : ℝ)) =
        Real.log (k.factorial : ℝ) -
          ∑ i : Fin (d + 1), Real.log ((α i).factorial : ℝ) := fun α ↦ by
    rw [Real.log_div (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
          (Nat.cast_pos.mpr (multinomialFactorialProd_pos d α)).ne']
    congr 1
    unfold multinomialFactorialProd
    rw [Nat.cast_prod, Real.log_prod fun i _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (α i))]
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, Finset.sum_const,
      multinomialFactorialProd_card_finsuppAntidiag, nsmul_eq_mul, Finset.sum_comm]
  congr 1
  simp_rw [fubiniStudy_sum_log_factorial_eq_sum_range hd k]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
      Nat.cast_one]

/-- Canonical 1-variable formula for `fubiniStudyArithChi d k lam` when `1 ≤ d`. -/
theorem fubiniStudyArithChi_eq_one_var_sum {d : ℕ} (hd : 1 ≤ d) (k : ℕ) (lam : ℝ) :
    fubiniStudyArithChi d k lam =
      (1 / 2 : ℝ) * ((k + d).choose d : ℝ) *
          Real.log (((k + d).factorial : ℝ) / (d.factorial : ℝ)) -
        ((d + 1 : ℝ) / 2) *
          (∑ j ∈ Finset.range (k + 1),
            ((k - j + d - 1).choose (d - 1) : ℝ) * Real.log (j.factorial : ℝ)) +
        ((k + d).choose d : ℝ) * (k : ℝ) * lam := by
  rw [fubiniStudyArithChi_eq_half_sum_log_add_twist]
  have h := fubiniStudyLogSum_eq_one_var_sum hd k
  unfold fubiniStudyLogSum at h
  rw [h]
  ring

/-- On $\mathbb{P}^0$ (`d = 0`), `fubiniStudyLogSum 0 k = 0` for all `k : ℕ`, witnessing sharpness
of `1 ≤ d` in `fubiniStudyLogSum_eq_one_var_sum` (at `d = 0, k = 3` the 1D sum is `-log 2 ≠ 0`). -/
theorem fubiniStudyLogSum_zero_dim (k : ℕ) : fubiniStudyLogSum 0 k = 0 := by
  unfold fubiniStudyLogSum
  refine Finset.sum_eq_zero fun α hα ↦ ?_
  have h0 : α 0 = k := by simpa using multinomialFactorialProd_mem_finsuppAntidiag_iff.mp hα
  have hprod : multinomialFactorialProd 0 α = k.factorial := by simp [multinomialFactorialProd, h0]
  rw [hprod, Nat.factorial_zero, mul_one, add_zero,
      div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)), Real.log_one]

/-!
## Section 5. Concrete Producers (`d = 1, 2` at `k = 0, 1, 2, 3`) and Negative-Twist Divergence
-/

/-- Exact evaluation `fubiniStudyLogSum d 1 = (d + 1) * Real.log (d + 1)` for all `d : ℕ`. -/
theorem fubiniStudyLogSum_deg_one (d : ℕ) :
    fubiniStudyLogSum d 1 = (d + 1 : ℝ) * Real.log (d + 1 : ℝ) := by
  cases d with
  | zero =>
    rw [fubiniStudyLogSum_zero_dim]
    simp
  | succ d' =>
    rw [fubiniStudyLogSum_eq_one_var_sum (Nat.succ_pos d') 1]
    have hch : ((1 + (d' + 1)).choose (d' + 1) : ℝ) = ((d' + 1 : ℕ) + 1 : ℝ) := by
      rw [add_comm 1 (d' + 1), Nat.choose_succ_self_right (d' + 1)]
      push_cast
      ring
    have hdiv : (((1 + (d' + 1)).factorial : ℝ) / ((d' + 1).factorial : ℝ)) =
        ((d' + 1 : ℕ) + 1 : ℝ) := by
      rw [show 1 + (d' + 1) = (d' + 1) + 1 by omega, Nat.factorial_succ, Nat.cast_mul,
          mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (d' + 1)))]
      push_cast
      ring
    have hsum : (∑ j ∈ Finset.range 2,
          ((1 - j + (d' + 1) - 1).choose (d' + 1 - 1) : ℝ) * Real.log (j.factorial : ℝ)) = 0 := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
      simp
    rw [hch, hdiv, hsum]
    ring

/-- At degree `k = 1`, `bombieriLogSum d 1 = 0` for all `d : ℕ`. -/
theorem bombieriLogSum_deg_one (d : ℕ) : bombieriLogSum d 1 = 0 := by
  have hsub := fubiniStudyLogSum_sub_bombieriLogSum d 1
  rw [fubiniStudyLogSum_deg_one, add_comm 1 d, Nat.choose_succ_self_right d,
      Nat.cast_add, Nat.cast_one] at hsub
  linarith

/-- Closed-form `fubiniStudyArithChi d 1 lam` for arbitrary `d : ℕ` and `lam`. -/
theorem fubiniStudyArithChi_deg_one (d : ℕ) (lam : ℝ) :
    fubiniStudyArithChi d 1 lam =
      (1 / 2 : ℝ) * (d + 1 : ℝ) * Real.log (d + 1 : ℝ) + (d + 1 : ℝ) * lam := by
  rw [fubiniStudyArithChi_eq_half_sum_log_add_twist]
  have h := fubiniStudyLogSum_deg_one d
  unfold fubiniStudyLogSum at h
  rw [h, add_comm 1 d, Nat.choose_succ_self_right d, Nat.cast_add, Nat.cast_one]
  ring

/-- Closed-form `bombieriArithChi d 1 lam = (d + 1 : ℝ) * lam`. -/
theorem bombieriArithChi_deg_one (d : ℕ) (lam : ℝ) :
    bombieriArithChi d 1 lam = (d + 1 : ℝ) * lam := by
  rw [bombieriArithChi_eq_half_sum_log_add_twist]
  have h := bombieriLogSum_deg_one d
  unfold bombieriLogSum at h
  rw [h, add_comm 1 d, Nat.choose_succ_self_right d, Nat.cast_add, Nat.cast_one]
  ring

/-- Concrete evaluation on $\mathbb{P}^1_{\mathbb{Z}}$ at `k = 1, lam = 0`. -/
theorem fubiniStudyArithChi_p1_deg_one_zero : fubiniStudyArithChi 1 1 0 = Real.log 2 := by
  rw [fubiniStudyArithChi_deg_one]
  norm_num

/-- Concrete evaluation of `fubiniStudyLogSum` on $\mathbb{P}^1_{\mathbb{Z}}$ at `k = 2`. -/
theorem fubiniStudyLogSum_p1_deg_two :
    fubiniStudyLogSum 1 2 = 3 * Real.log 6 - 2 * Real.log 2 := by
  rw [fubiniStudyLogSum_eq_one_var_sum (by decide : 1 ≤ 1) 2,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [Nat.factorial, Nat.choose]

/-- **Concrete Producer on $\mathbb{P}^1_{\mathbb{Z}}$ at `k = 2, lam = 0`**. -/
theorem fubiniStudyArithChi_p1_deg_two_zero :
    fubiniStudyArithChi 1 2 0 = (3 / 2 : ℝ) * Real.log 6 - Real.log 2 := by
  rw [fubiniStudyArithChi_eq_one_var_sum (by decide : 1 ≤ 1) 2 0,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [Nat.factorial, Nat.choose]

/-- Twisted evaluation on $\mathbb{P}^1_{\mathbb{Z}}$ at `k = 2`. -/
theorem fubiniStudyArithChi_p1_deg_two (lam : ℝ) :
    fubiniStudyArithChi 1 2 lam = (3 / 2 : ℝ) * Real.log 6 - Real.log 2 + 6 * lam := by
  rw [fubiniStudyArithChi_eq_half_sum_log_add_twist]
  have h := fubiniStudyLogSum_p1_deg_two
  unfold fubiniStudyLogSum at h
  rw [h]
  norm_num [Nat.choose]
  ring

/-- Bombieri evaluation on $\mathbb{P}^1_{\mathbb{Z}}$ at `k = 2, lam = 0`. -/
theorem bombieriArithChi_p1_deg_two_zero :
    bombieriArithChi 1 2 0 = (1 / 2 : ℝ) * Real.log 2 := by
  rw [bombieriArithChi_eq_half_sum_log_add_twist]
  have h := bombieriLogSum_eq_one_var_sum (by decide : 1 ≤ 1) 2
  unfold bombieriLogSum at h
  rw [h, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_zero]
  norm_num [Nat.factorial, Nat.choose]
  ring

/-- Concrete evaluation on $\mathbb{P}^1_{\mathbb{Z}}$ at `k = 3, lam = 0`. -/
theorem fubiniStudyArithChi_p1_deg_three_zero :
    fubiniStudyArithChi 1 3 0 = 2 * Real.log 24 - Real.log 2 - Real.log 6 := by
  rw [fubiniStudyArithChi_eq_one_var_sum (by decide : 1 ≤ 1) 3 0,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [Nat.factorial, Nat.choose]
  ring

/-- Explicit Fubini–Study squared norms of pure vs. mixed quadratic monomials on $\mathbb{P}^1$. -/
theorem fubiniStudySqWeight_p1_deg_two_pure_and_mixed :
    fubiniStudySqWeight 1 2 (Finsupp.single 0 2) = 1 / 3 ∧
      fubiniStudySqWeight 1 2 (Finsupp.single 0 1 + Finsupp.single 1 1) = 1 / 6 := by
  refine ⟨?_, ?_⟩
  · rw [fubiniStudySqWeight_single]
    norm_num [Nat.choose]
  · unfold fubiniStudySqWeight multinomialFactorialProd
    rw [Fin.prod_univ_two]
    norm_num [Nat.factorial]

/-- Concrete evaluation on $\mathbb{P}^2_{\mathbb{Z}}$ at `k = 1, lam = 0`. -/
theorem fubiniStudyArithChi_p2_deg_one_zero :
    fubiniStudyArithChi 2 1 0 = (3 / 2 : ℝ) * Real.log 3 := by
  rw [fubiniStudyArithChi_deg_one]
  norm_num

/-- Concrete evaluation on $\mathbb{P}^2_{\mathbb{Z}}$ at `k = 2, lam = 0`. -/
theorem fubiniStudyArithChi_p2_deg_two_zero :
    fubiniStudyArithChi 2 2 0 = 3 * Real.log 12 - (3 / 2 : ℝ) * Real.log 2 := by
  rw [fubiniStudyArithChi_eq_one_var_sum (by decide : 1 ≤ 2) 2 0,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [Nat.factorial, Nat.choose]

/-- Bombieri evaluation on $\mathbb{P}^2_{\mathbb{Z}}$ at `k = 2, lam = 0`. -/
theorem bombieriArithChi_p2_deg_two_zero :
    bombieriArithChi 2 2 0 = (3 / 2 : ℝ) * Real.log 2 := by
  rw [bombieriArithChi_eq_half_sum_log_add_twist]
  have h := bombieriLogSum_eq_one_var_sum (by decide : 1 ≤ 2) 2
  unfold bombieriLogSum at h
  rw [h, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_zero]
  norm_num [Nat.factorial, Nat.choose]
  ring

/-- Concrete evaluation on $\mathbb{P}^2_{\mathbb{Z}}$ at `k = 3, lam = 0`. -/
theorem fubiniStudyArithChi_p2_deg_three_zero :
    fubiniStudyArithChi 2 3 0 = 5 * Real.log 60 - 3 * Real.log 2 - (3 / 2 : ℝ) * Real.log 6 := by
  rw [fubiniStudyArithChi_eq_one_var_sum (by decide : 1 ≤ 2) 3 0,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [Nat.factorial, Nat.choose]
  ring

/-- Closed-form twisted Fubini–Study norm of any pure power monomial `Finsupp.single i k`:
`twistedFSWeight d k lam (Finsupp.single i k) = Real.exp (-(k : ℝ) * lam) / √((k + d).choose d)`. -/
theorem twistedFSWeight_single_eq (d k : ℕ) (lam : ℝ) (i : Fin (d + 1)) :
    twistedFSWeight d k lam (Finsupp.single i k) =
      Real.exp (-(k : ℝ) * lam) / Real.sqrt ((k + d).choose d : ℝ) := by
  unfold twistedFSWeight
  rw [fubiniStudyWeight_single, mul_one_div]

/-- Under a negative metric shift `lam < 0`, the pure power monomial `Finsupp.single 0 k` has norm
`Real.exp ((k : ℝ) * |lam|) / Real.sqrt ((k + d).choose d : ℝ)`. -/
theorem twistedFSWeight_single_of_neg (d k : ℕ) {lam : ℝ} (hlam : lam < 0) :
    twistedFSWeight d k lam (Finsupp.single 0 k) =
      Real.exp ((k : ℝ) * |lam|) / Real.sqrt ((k + d).choose d : ℝ) := by
  rw [twistedFSWeight_single_eq, abs_of_neg hlam]
  ring_nf

/-- **Negative-Twist Exponential Divergence Counterexample**: for every `d : ℕ` and `lam < 0`, the
twisted Fubini–Study norm of $X_0^k$ (`Finsupp.single 0 k`) diverges exponentially to `+∞` as
`k → ∞`, violating small-section boundedness `w ≤ 1`. -/
theorem twistedFSWeight_single_tendsto_atTop_of_neg (d : ℕ) {lam : ℝ} (hlam : lam < 0) :
    Filter.Tendsto (fun k : ℕ ↦ twistedFSWeight d k lam (Finsupp.single 0 k))
      Filter.atTop Filter.atTop := by
  let u : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1) ^ d * Real.exp (-(k : ℝ) * (-lam))
  have hu_tend : Filter.Tendsto u Filter.atTop (nhds 0) :=
    twistedFSWeight_tendsto_pow_mul_exp_neg d (neg_pos.mpr hlam)
  have hu_nhds : Filter.Tendsto u Filter.atTop (nhdsWithin 0 (Set.Ioi 0)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within u hu_tend
      (Filter.Eventually.of_forall fun k ↦ mul_pos (by positivity) (Real.exp_pos _))
  refine Filter.tendsto_atTop_mono (fun k ↦ ?_) (tendsto_inv_nhdsGT_zero.comp hu_nhds)
  dsimp only [Function.comp_def, u]
  rw [twistedFSWeight_single_eq]
  have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hpow_ge1 : (1 : ℝ) ≤ ((k : ℝ) + 1) ^ d := one_le_pow₀ hk1
  have hpow_nonneg : (0 : ℝ) ≤ ((k : ℝ) + 1) ^ d := by positivity
  have hsqrt_le : Real.sqrt ((k + d).choose d : ℝ) ≤ ((k : ℝ) + 1) ^ d := by
    have hch_le : ((k + d).choose d : ℝ) ≤ ((k : ℝ) + 1) ^ d := by
      exact_mod_cast multinomialFactorialProd_choose_le_pow d k
    refine (Real.sqrt_le_sqrt hch_le).trans ?_
    have hpos_pow : 0 < Real.sqrt (((k : ℝ) + 1) ^ d) := Real.sqrt_pos.mpr (by positivity)
    have hsq : Real.sqrt (((k : ℝ) + 1) ^ d) * 1 ≤
        Real.sqrt (((k : ℝ) + 1) ^ d) * Real.sqrt (((k : ℝ) + 1) ^ d) :=
      mul_le_mul_of_nonneg_left (Real.one_le_sqrt.mpr hpow_ge1) hpos_pow.le
    rw [mul_one, Real.mul_self_sqrt hpow_nonneg] at hsq
    exact hsq
  have hsqrt_pos : 0 < Real.sqrt ((k + d).choose d : ℝ) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr (multinomialFactorialProd_choose_pos d k))
  calc (((k : ℝ) + 1) ^ d * Real.exp (-(k : ℝ) * (-lam)))⁻¹
      = Real.exp (-(k : ℝ) * lam) / ((k : ℝ) + 1) ^ d := by
        rw [mul_inv, ← Real.exp_neg, show -(-(k : ℝ) * -lam) = -(k : ℝ) * lam by ring,
            mul_comm, div_eq_mul_inv]
    _ ≤ Real.exp (-(k : ℝ) * lam) / Real.sqrt ((k + d).choose d : ℝ) :=
        div_le_div_of_nonneg_left (Real.exp_pos _).le hsqrt_pos hsqrt_le

/-- Explicit violation of `w ≤ 1` whenever `lam < 0`. -/
theorem twistedFSWeight_exists_gt_one_of_neg (d : ℕ) {lam : ℝ} (hlam : lam < 0) :
    ∃ k : ℕ,
      Finsupp.single (0 : Fin (d + 1)) k ∈ (Finset.univ : Finset (Fin (d + 1))).finsuppAntidiag k ∧
        1 < twistedFSWeight d k lam (Finsupp.single 0 k) := by
  rcases ((twistedFSWeight_single_tendsto_atTop_of_neg d hlam).eventually
      (Filter.eventually_gt_atTop 1)).exists with ⟨k, hk⟩
  exact ⟨k, multinomialFactorialProd_single_mem_finsuppAntidiag d k 0, hk⟩

end AlgebraicGeometry.Arakelov.AmpleAsymptotics
