module

public import PaperLib.Analysis.Approximation.MuntzSzasz

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.MeasureTheory.Integral.ExpDecay

/-!
# Widder's $L^2([0, 1])$ Hausdorff Moment Theorem and Shifted Half-Line Equivalence

This module formalizes Widder's necessary and sufficient criterion for the Hausdorff moment problem
in $L^2([0, 1], \mathbb{R})$ together with its isometric half-line shifted-exponential Laplace
equivalence in $L^2((0, \infty), \mathbb{R})$:

* **Hausdorff binomial difference weights**: for a sequence $m : \mathbb{N} \to \mathbb{R}$ and
  $j \le k$, $\lambda_{k, j}(m) = \binom{k}{j} \sum_{l=0}^{k-j} (-1)^l \binom{k-j}{l} m_{j+l}$
  (`MeasureTheory.hausdorffLambda`), its reflected alternating-sum identity
  (`MeasureTheory.hausdorffLambda_eq_alt_sum`), its binomial inversion formula
  $\sum_{j=0}^k \binom{j}{d} \lambda_{k, j}(m) = \binom{k}{d} m_d$
  (`MeasureTheory.sum_choose_mul_hausdorffLambda`), and its Bernstein integral representation for
  $L^2([0, 1])$ moment sequences (`MeasureTheory.hausdorffLambda_eq_integral`).
* **Widder's $L^2([0, 1])$ Hausdorff moment characterization**: sharp norm necessity
  $(k + 1) \sum_{j=0}^k \lambda_{k, j}(m)^2 \le \lVert g\rVert^2$
  (`MeasureTheory.hausdorffLambda_sum_sq_le_norm_sq`), uniqueness via Müntz–Szász polynomial
  density (`MeasureTheory.eq_of_unitInterval_moments_eq`), quantitative weak-$*$ sufficiency
  constructing $g \in L^2([0, 1])$ with $\lVert g\rVert^2 \le B$ from Bernstein polynomial
  approximants (`MeasureTheory.exists_lp_two_unitInterval_moments_of_hausdorffLambda_le`,
  `MeasureTheory.exists_lp_two_unitInterval_moments_norm_sq_le_iff`), and the strict-bound
  characterizations (`MeasureTheory.hausdorff_moment_l2_unitInterval_iff`,
  `MeasureTheory.hausdorff_moment_l2_unitInterval_existsUnique_iff`).
* **Shifted half-line exponential equivalence**: isometric change of variables $x = \mathrm{e}^{-t}$
  between $L^2((0, \infty))$ and weighted integrals on $[0, 1]$
  (`MeasureTheory.integral_Ioi_sq_eq_integral_Icc_inv_mul_sq_neg_log`) and necessary and sufficient
  conditions for $\int_0^\infty \mathrm{e}^{-(n + 1/2) t} \nu(t)\,\mathrm{d}t = m_n$ with
  $\nu \in L^2((0, \infty))$ (`MeasureTheory.hausdorff_moment_l2_halfLine_iff`,
  `MeasureTheory.hausdorff_moment_l2_halfLine_existsUnique_iff`,
  `MeasureTheory.exists_lp_two_halfLine_moments_norm_sq_le_iff`).
* **Benchmarks and witnesses**: closed-form evaluation for $m_n = (n + 1)^{-1}$ attaining constant
  energy $1$ at every level $k$ (`MeasureTheory.hausdorffLambda_inv_succ`,
  `MeasureTheory.sum_sq_hausdorffLambda_inv_succ`), and divergence $(k + 1)$ for $m_n = 1$
  refuting $L^2$ solvability (`MeasureTheory.hausdorffLambda_const_one`,
  `MeasureTheory.sum_sq_hausdorffLambda_const_one`,
  `MeasureTheory.not_exists_lp_two_unitInterval_moments_const_one`,
  `MeasureTheory.not_exists_lp_two_halfLine_moments_const_one`).

## Main declarations

* `MeasureTheory.hausdorffLambda`, `MeasureTheory.hausdorffLambda_eq_alt_sum`,
  `MeasureTheory.sum_choose_mul_hausdorffLambda`: Hausdorff binomial difference weights, reflected
  alternating-sum form, and binomial moment inversion.
* `MeasureTheory.hausdorffLambda_eq_integral`, `MeasureTheory.hausdorffLambda_sum_sq_le_norm_sq`,
  `MeasureTheory.eq_of_unitInterval_moments_eq`,
  `MeasureTheory.exists_lp_two_unitInterval_moments_of_hausdorffLambda_le`,
  `MeasureTheory.existsUnique_lp_two_unitInterval_moments_of_hausdorffLambda_le`,
  `MeasureTheory.exists_lp_two_unitInterval_moments_norm_sq_le_iff`,
  `MeasureTheory.hausdorff_moment_l2_unitInterval_iff`,
  `MeasureTheory.hausdorff_moment_l2_unitInterval_existsUnique_iff`: Widder's $L^2([0, 1])$
  Hausdorff moment theorem and uniqueness.
* `MeasureTheory.integrableOn_Icc_inv_mul_sq_neg_log`,
  `MeasureTheory.integral_Ioi_sq_eq_integral_Icc_inv_mul_sq_neg_log`,
  `MeasureTheory.eq_of_halfLine_shifted_laplace_eq`,
  `MeasureTheory.exists_lp_two_halfLine_moments_norm_sq_le_iff`,
  `MeasureTheory.hausdorff_moment_l2_halfLine_iff`,
  `MeasureTheory.hausdorff_moment_l2_halfLine_existsUnique_iff`: half-line shifted exponential
  moment characterization on $(0, \infty)$.
* `MeasureTheory.hausdorffLambda_inv_succ`, `MeasureTheory.sum_sq_hausdorffLambda_inv_succ`,
  `MeasureTheory.hausdorffLambda_const_one`, `MeasureTheory.sum_sq_hausdorffLambda_const_one`,
  `MeasureTheory.not_exists_lp_two_unitInterval_moments_const_one`,
  `MeasureTheory.not_exists_lp_two_halfLine_moments_const_one`: positive benchmark and negative
  $L^2$ witnesses.
-/

public section

noncomputable section

open Filter Function Metric Real Set Topology
open scoped InnerProductSpace ENNReal

namespace MeasureTheory

/-! ### Hausdorff Binomial Difference Weights and Combinatorial Inversion -/

/-- Hausdorff binomial difference weight
$\lambda_{k, j}(m) = \binom{k}{j} \sum_{l=0}^{k-j} (-1)^l \binom{k-j}{l} m_{j+l}$
associated with a sequence $m : \mathbb{N} \to \mathbb{R}$ and indices $k, j \in \mathbb{N}$. -/
@[expose] def hausdorffLambda (m : ℕ → ℝ) (k j : ℕ) : ℝ :=
  (Nat.choose k j : ℝ) *
    ∑ l ∈ Finset.range (k - j + 1), (-1 : ℝ) ^ l * (Nat.choose (k - j) l : ℝ) * m (j + l)

/-- Definitional equation for `hausdorffLambda`. -/
theorem hausdorffLambda_def (m : ℕ → ℝ) (k j : ℕ) :
    hausdorffLambda m k j = (Nat.choose k j : ℝ) *
      ∑ l ∈ Finset.range (k - j + 1), (-1 : ℝ) ^ l * (Nat.choose (k - j) l : ℝ) * m (j + l) := rfl

@[simp, grind =]
theorem hausdorffLambda_self (m : ℕ → ℝ) (k : ℕ) : hausdorffLambda m k k = m k := by
  simp [hausdorffLambda_def]

@[simp, grind =]
theorem hausdorffLambda_of_lt (m : ℕ → ℝ) {k j : ℕ} (h : k < j) :
    hausdorffLambda m k j = 0 := by
  simp [hausdorffLambda_def, Nat.choose_eq_zero_of_lt h]

@[simp, grind =]
theorem hausdorffLambda_zero_seq (k j : ℕ) : hausdorffLambda 0 k j = 0 := by
  simp [hausdorffLambda_def]

/-- Additivity of `hausdorffLambda` in the moment sequence $m$. -/
theorem hausdorffLambda_add (m₁ m₂ : ℕ → ℝ) (k j : ℕ) :
    hausdorffLambda (m₁ + m₂) k j = hausdorffLambda m₁ k j + hausdorffLambda m₂ k j := by
  simp only [hausdorffLambda_def, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- Scalar homogeneity of `hausdorffLambda` in the moment sequence $m$. -/
theorem hausdorffLambda_const_mul (c : ℝ) (m : ℕ → ℝ) (k j : ℕ) :
    hausdorffLambda (fun n ↦ c * m n) k j = c * hausdorffLambda m k j := by
  simp only [hausdorffLambda_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Reflected alternating-sum representation of `hausdorffLambda` for $j \le k$:
$\lambda_{k, j}(m) = \binom{k}{j} \sum_{l=0}^{k-j} (-1)^{k-j+l} \binom{k-j}{l} m_{k-l}$. -/
theorem hausdorffLambda_eq_alt_sum (m : ℕ → ℝ) {k j : ℕ} (hjk : j ≤ k) :
    hausdorffLambda m k j = (Nat.choose k j : ℝ) *
      ∑ l ∈ Finset.range (k - j + 1),
        (-1 : ℝ) ^ (k - j + l) * (Nat.choose (k - j) l : ℝ) * m (k - l) := by
  rw [hausdorffLambda_def, ← Finset.sum_range_reflect _ (k - j + 1)]
  congr 1
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hle : l ≤ k - j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
  have hsign : (-1 : ℝ) ^ (k - j - l) = (-1 : ℝ) ^ (k - j + l) := by
    rw [show k - j + l = (k - j - l) + 2 * l by omega, pow_add, pow_mul, neg_one_sq, one_pow,
      mul_one]
  rw [show k - j + 1 - 1 - l = k - j - l by omega, show j + (k - j - l) = k - l by omega,
    hsign, Nat.choose_symm hle]

/-- Binomial moment inversion for `hausdorffLambda`: for $d \le k$,
$\sum_{j=0}^k \binom{j}{d} \lambda_{k, j}(m) = \binom{k}{d} m_d$. -/
theorem sum_choose_mul_hausdorffLambda (m : ℕ → ℝ) {k d : ℕ} (hdk : d ≤ k) :
    ∑ j ∈ Finset.range (k + 1), (Nat.choose j d : ℝ) * hausdorffLambda m k j =
      (Nat.choose k d : ℝ) * m d := by
  simp only [hausdorffLambda_def, ← mul_assoc, Finset.mul_sum]
  rw [Finset.sum_sigma']
  have hbij : (∑ p ∈ (Finset.range (k + 1)).sigma (fun j ↦ Finset.range (k - j + 1)),
        (Nat.choose p.1 d : ℝ) * (Nat.choose k p.1 : ℝ) * (-1 : ℝ) ^ p.2 *
          (Nat.choose (k - p.1) p.2 : ℝ) * m (p.1 + p.2)) =
      ∑ q ∈ (Finset.range (k + 1)).sigma (fun s ↦ Finset.range (s + 1)),
        (Nat.choose q.2 d : ℝ) * (Nat.choose k q.2 : ℝ) * (-1 : ℝ) ^ (q.1 - q.2) *
          (Nat.choose (k - q.2) (q.1 - q.2) : ℝ) * m q.1 := by
    refine Finset.sum_bij (fun p _ ↦ ⟨p.1 + p.2, p.1⟩) (fun p hp ↦ ?_) (fun p₁ _ p₂ _ h ↦ ?_)
      (fun q hq ↦ ?_) (fun _ _ ↦ by simp)
    · rcases p with ⟨j, l⟩
      rcases Finset.mem_sigma.mp hp with ⟨hj, hl⟩
      dsimp at hj hl
      have h1 := Finset.mem_range.mp hj; have h2 := Finset.mem_range.mp hl
      exact Finset.mem_sigma.mpr
        ⟨Finset.mem_range.mpr (by dsimp; omega), Finset.mem_range.mpr (by dsimp; omega)⟩
    · rcases p₁ with ⟨j₁, l₁⟩; rcases p₂ with ⟨j₂, l₂⟩
      injection h with hs hj
      dsimp at hj hs; subst hj
      have hl : l₁ = l₂ := by omega
      subst hl; rfl
    · rcases q with ⟨s, j⟩
      rcases Finset.mem_sigma.mp hq with ⟨hs, hj⟩
      dsimp at hs hj
      have h1 := Finset.mem_range.mp hs; have h2 := Finset.mem_range.mp hj
      refine ⟨⟨j, s - j⟩, Finset.mem_sigma.mpr
        ⟨Finset.mem_range.mpr (by dsimp; omega), Finset.mem_range.mpr (by dsimp; omega)⟩, ?_⟩
      exact congrArg (fun x ↦ (⟨x, j⟩ : Σ _ : ℕ, ℕ)) (by dsimp; omega)
  rw [hbij, Finset.sum_sigma]
  have hinner (s : ℕ) (hs : s ∈ Finset.range (k + 1)) :
      (∑ j ∈ Finset.range (s + 1), (Nat.choose j d : ℝ) * (Nat.choose k j : ℝ) *
          (-1 : ℝ) ^ (s - j) * (Nat.choose (k - j) (s - j) : ℝ) * m s) =
        if s = d then (Nat.choose k d : ℝ) * m d else 0 := by
    have hsk : s ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    rcases lt_or_ge s d with hlt | hds
    · simp only [hlt.ne, ↓reduceIte]
      exact Finset.sum_eq_zero fun j hj ↦ by
        simp [Nat.choose_eq_zero_of_lt (lt_of_le_of_lt
          (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hlt)]
    · rw [show s + 1 = d + (s - d + 1) by omega, Finset.sum_range_add]
      have hpre : (∑ j ∈ Finset.range d, (Nat.choose j d : ℝ) * (Nat.choose k j : ℝ) *
            (-1 : ℝ) ^ (s - j) * (Nat.choose (k - j) (s - j) : ℝ) * m s) = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by simp [Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hj)]
      rw [hpre, zero_add]
      have htail : (∑ i ∈ Finset.range (s - d + 1),
            (Nat.choose (d + i) d : ℝ) * (Nat.choose k (d + i) : ℝ) *
              (-1 : ℝ) ^ (s - (d + i)) * (Nat.choose (k - (d + i)) (s - (d + i)) : ℝ) * m s) =
          (Nat.choose k s : ℝ) * (Nat.choose s d : ℝ) * m s *
            ∑ i ∈ Finset.range (s - d + 1),
              (-1 : ℝ) ^ (s - d - i) * (Nat.choose (s - d) i : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hle : i ≤ s - d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have hc1 := (Nat.choose_mul (n := k) (show d + i ≤ s by omega)).symm
        have hc2 : s.choose (d + i) * (d + i).choose d = s.choose d * (s - d).choose i := by
          simpa [Nat.add_sub_cancel_left] using (Nat.choose_mul (Nat.le_add_right d i))
        have hc : (Nat.choose (d + i) d : ℝ) * (Nat.choose k (d + i) : ℝ) *
              (Nat.choose (k - (d + i)) (s - (d + i)) : ℝ) =
            (Nat.choose k s : ℝ) * (Nat.choose s d : ℝ) * (Nat.choose (s - d) i : ℝ) := by
          norm_cast
          calc (d + i).choose d * k.choose (d + i) * (k - (d + i)).choose (s - (d + i))
              = (k.choose (d + i) * (k - (d + i)).choose (s - (d + i))) * (d + i).choose d := by
                ring
            _ = k.choose s * (s.choose (d + i) * (d + i).choose d) := by rw [hc1, mul_assoc]
            _ = k.choose s * s.choose d * (s - d).choose i := by rw [hc2, mul_assoc]
        have hsub : s - (d + i) = s - d - i := by omega
        calc (Nat.choose (d + i) d : ℝ) * (Nat.choose k (d + i) : ℝ) *
              (-1 : ℝ) ^ (s - (d + i)) * (Nat.choose (k - (d + i)) (s - (d + i)) : ℝ) * m s
            = ((Nat.choose (d + i) d : ℝ) * (Nat.choose k (d + i) : ℝ) *
                (Nat.choose (k - (d + i)) (s - (d + i)) : ℝ)) *
                ((-1 : ℝ) ^ (s - d - i) * m s) := by rw [hsub]; ring
          _ = (Nat.choose k s : ℝ) * (Nat.choose s d : ℝ) * m s *
                ((-1 : ℝ) ^ (s - d - i) * (Nat.choose (s - d) i : ℝ)) := by rw [hc]; ring
      have halt : (∑ i ∈ Finset.range (s - d + 1),
            (-1 : ℝ) ^ (s - d - i) * (Nat.choose (s - d) i : ℝ)) = (0 : ℝ) ^ (s - d) := by
        have hpow := add_pow (1 : ℝ) (-1 : ℝ) (s - d)
        rw [add_neg_cancel] at hpow
        rw [hpow]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [one_pow, one_mul]
      rw [htail, halt]
      by_cases hsd : s = d
      · subst hsd; simp
      · simp [hsd, zero_pow (show s - d ≠ 0 by omega)]
  rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq']
  simp [Finset.mem_range.mpr (Nat.lt_succ_of_le hdk)]

/-! ### Finite Sum, Euler Beta, and Bernstein Polynomial Helpers -/

private lemma integral_range_sum {μ : Measure ℝ} (n : ℕ) {f : ℕ → ℝ → ℝ}
    (hf : ∀ i < n, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ Finset.range n, f i x) ∂μ = ∑ i ∈ Finset.range n, ∫ x, f i x ∂μ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hint_sum : Integrable (fun x ↦ ∑ i ∈ Finset.range n, f i x) μ := by
      clear ih
      induction n with
      | zero => simp
      | succ m ihm =>
        simp_rw [Finset.sum_range_succ]
        exact (ihm fun i hi ↦ hf i (by omega)).add (hf m (by omega))
    simp_rw [Finset.sum_range_succ]
    rw [integral_add hint_sum (hf n (Nat.lt_succ_self n)), ih fun i hi ↦ hf i (by omega)]

private lemma tendsto_range_sum {α : Type*} {l : Filter α} (n : ℕ) {f : ℕ → α → ℝ} {a : ℕ → ℝ}
    (hf : ∀ i < n, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x ↦ ∑ i ∈ Finset.range n, f i x) l (𝓝 (∑ i ∈ Finset.range n, a i)) := by
  induction n with
  | zero => simp [tendsto_const_nhds]
  | succ n ih =>
    simp_rw [Finset.sum_range_succ]
    exact (ih fun i hi ↦ hf i (by omega)).add (hf n (Nat.lt_succ_self n))

private lemma tendsto_range_prod {α : Type*} {l : Filter α} (n : ℕ) {f : ℕ → α → ℝ} {a : ℕ → ℝ}
    (hf : ∀ i < n, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x ↦ ∏ i ∈ Finset.range n, f i x) l (𝓝 (∏ i ∈ Finset.range n, a i)) := by
  induction n with
  | zero => simp [tendsto_const_nhds]
  | succ n ih =>
    simp_rw [Finset.prod_range_succ]
    exact (ih fun i hi ↦ hf i (by omega)).mul (hf n (Nat.lt_succ_self n))

private lemma prod_range_div_pow (r : ℕ) (a : ℕ → ℝ) (b : ℝ) :
    (∏ i ∈ Finset.range r, a i) / b ^ r = ∏ i ∈ Finset.range r, (a i / b) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ, pow_succ, ← div_mul_div_comm, ih]

private lemma bernsteinBasis_nonneg (k j : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ (Nat.choose k j : ℝ) * x ^ j * (1 - x) ^ (k - j) :=
  mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx.1 _))
    (pow_nonneg (sub_nonneg.mpr hx.2) _)

private lemma sum_bernsteinBasis_eq_one (k : ℕ) (x : ℝ) :
    ∑ j ∈ Finset.range (k + 1), (Nat.choose k j : ℝ) * x ^ j * (1 - x) ^ (k - j) = 1 := by
  have h := add_pow x (1 - x) k
  rw [add_sub_cancel, one_pow] at h
  conv_rhs => rw [h]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma integral_Icc_pow_mul_one_sub_pow (a b : ℕ) :
    ∫ x in Set.Icc (0 : ℝ) 1, x ^ a * (1 - x) ^ b =
      ((a.factorial : ℝ) * (b.factorial : ℝ)) / ((a + b + 1).factorial : ℝ) := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  induction b generalizing a with
  | zero =>
    simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, add_zero, integral_pow,
      one_pow, zero_pow (Nat.succ_ne_zero a), sub_zero, Nat.factorial_succ]
    push_cast
    have ha1 : ((a : ℝ) + 1) ≠ 0 := by positivity
    have haf : (a.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero a)
    field_simp
  | succ b ih =>
    let F : ℝ → ℝ := fun x ↦ x ^ (a + 1) * (1 - x) ^ (b + 1)
    let F' : ℝ → ℝ := fun x ↦
      ((a + 1 : ℕ) : ℝ) * (x ^ a * (1 - x) ^ (b + 1)) -
        ((b + 1 : ℕ) : ℝ) * (x ^ (a + 1) * (1 - x) ^ b)
    have hderiv (x : ℝ) (_ : x ∈ Set.uIcc (0 : ℝ) 1) : HasDerivAt F (F' x) x := by
      have h1 := hasDerivAt_pow (a + 1) x
      have h2 := ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).pow (b + 1)
      exact (h1.mul h2).congr_deriv (by dsimp [F']; ring)
    have hint1 : IntervalIntegrable (fun x : ℝ ↦ ((a + 1 : ℕ) : ℝ) * (x ^ a * (1 - x) ^ (b + 1)))
        volume 0 1 := Continuous.intervalIntegrable (by fun_prop) 0 1
    have hint2 : IntervalIntegrable (fun x : ℝ ↦ ((b + 1 : ℕ) : ℝ) * (x ^ (a + 1) * (1 - x) ^ b))
        volume 0 1 := Continuous.intervalIntegrable (by fun_prop) 0 1
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hint1.sub hint2)
    have hF01 : F 1 - F 0 = 0 := by simp [F, zero_pow (Nat.succ_ne_zero _)]
    rw [hF01, intervalIntegral.integral_sub hint1 hint2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, sub_eq_zero] at hftc
    have ha_pos : (((a + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
    have heq : (∫ x in (0 : ℝ)..1, x ^ a * (1 - x) ^ (b + 1)) =
        (((b + 1 : ℕ) : ℝ) / ((a + 1 : ℕ) : ℝ)) *
          ∫ x in (0 : ℝ)..1, x ^ (a + 1) * (1 - x) ^ b := by
      rw [div_mul_eq_mul_div, eq_div_iff ha_pos, mul_comm, hftc]
    rw [heq, ih (a + 1), show a + 1 + b + 1 = a + (b + 1) + 1 by omega,
      Nat.factorial_succ a, Nat.factorial_succ b]
    push_cast
    have hden : (((a + (b + 1) + 1).factorial : ℝ)) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have ha1 : ((a : ℝ) + 1) ≠ 0 := by positivity
    field_simp

private lemma integral_Icc_bernsteinBasis {k j : ℕ} (hjk : j ≤ k) :
    ∫ x in Set.Icc (0 : ℝ) 1, (Nat.choose k j : ℝ) * x ^ j * (1 - x) ^ (k - j) =
      1 / ((k : ℝ) + 1) := by
  have heq : (fun x : ℝ ↦ (Nat.choose k j : ℝ) * x ^ j * (1 - x) ^ (k - j)) =
      fun x : ℝ ↦ (Nat.choose k j : ℝ) * (x ^ j * (1 - x) ^ (k - j)) := by ext x; ring
  rw [heq, integral_const_mul, integral_Icc_pow_mul_one_sub_pow, show j + (k - j) + 1 = k + 1 by
    omega]
  have hfac : (Nat.choose k j : ℝ) * ((j.factorial : ℝ) * ((k - j).factorial : ℝ)) =
      (k.factorial : ℝ) := by
    rw [← mul_assoc]; exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjk
  rw [← mul_div_assoc, hfac, Nat.factorial_succ]
  push_cast
  have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
  field_simp

private lemma mul_integral_Icc_pow_mul_bernsteinBasis {k j : ℕ} (hjk : j ≤ k) (r : ℕ) :
    ((k : ℝ) + 1) *
        (∫ x in Set.Icc (0 : ℝ) 1, x ^ r * ((Nat.choose k j : ℝ) * x ^ j * (1 - x) ^ (k - j))) =
      (Nat.choose (j + r) r : ℝ) / (Nat.choose (k + r + 1) r : ℝ) := by
  have heq : (fun x : ℝ ↦ x ^ r * ((Nat.choose k j : ℝ) * x ^ j * (1 - x) ^ (k - j))) =
      fun x : ℝ ↦ (Nat.choose k j : ℝ) * (x ^ (j + r) * (1 - x) ^ (k - j)) := by
    ext x; rw [pow_add]; ring
  rw [heq, integral_const_mul, integral_Icc_pow_mul_one_sub_pow,
    show j + r + (k - j) + 1 = k + r + 1 by omega]
  have hnat : (k + 1) * k.choose j * (j + r).factorial * (k - j).factorial *
      (k + r + 1).choose r = (j + r).choose r * (k + r + 1).factorial := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (Nat.factorial_pos j) (Nat.factorial_pos r))
    have hc1 := Nat.choose_mul_factorial_mul_factorial hjk
    have hc2 : (k + r + 1).choose r * r.factorial * (k + 1).factorial = (k + r + 1).factorial := by
      simpa [show k + r + 1 - r = k + 1 by omega] using
        Nat.choose_mul_factorial_mul_factorial (show r ≤ k + r + 1 by omega)
    have hc3 := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left r j)
    calc (k + 1) * k.choose j * (j + r).factorial * (k - j).factorial *
          (k + r + 1).choose r * (j.factorial * r.factorial)
        = (j + r).factorial * ((k + r + 1).choose r * r.factorial *
            ((k + 1) * (k.choose j * j.factorial * (k - j).factorial))) := by ring
      _ = (j + r).factorial * ((k + r + 1).choose r * r.factorial * (k + 1).factorial) := by
          rw [hc1, ← Nat.factorial_succ]
      _ = (j + r).factorial * (k + r + 1).factorial := by rw [hc2]
      _ = ((j + r).choose r * r.factorial * j.factorial) * (k + r + 1).factorial := by
          simpa using congrArg (· * (k + r + 1).factorial) hc3.symm
      _ = (j + r).choose r * (k + r + 1).factorial * (j.factorial * r.factorial) := by ring
  have hcast := congrArg (Nat.cast (R := ℝ)) hnat
  push_cast at hcast
  have hden1 : (((k + r + 1).factorial : ℝ)) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hden2 : (Nat.choose (k + r + 1) r : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  rw [← mul_assoc, ← mul_div_assoc, div_eq_div_iff hden1 hden2]
  linarith

/-! ### Integrability, Inner Products, and Necessity in $L^2([0, 1])$ -/

private lemma integrableOn_Icc_continuous_mul_lp {p : ℝ → ℝ} (hp : Continuous p)
    (g : Lp ℝ 2 unitIntervalMeasure) :
    IntegrableOn (fun x : ℝ ↦ p x * g x) (Set.Icc (0 : ℝ) 1) volume := by
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  have hg : Integrable g unitIntervalMeasure := (Lp.memLp g).integrable one_le_two
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hp.continuousOn : ContinuousOn p (Set.Icc (0 : ℝ) 1))
  refine (hg.norm.const_mul C).mono' (hp.aestronglyMeasurable.mul hg.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hC x hx) (norm_nonneg _)

private lemma integrableOn_Icc_continuous_mul_sq_lp {p : ℝ → ℝ} (hp : Continuous p)
    (g : Lp ℝ 2 unitIntervalMeasure) :
    IntegrableOn (fun x : ℝ ↦ p x * (g x) ^ 2) (Set.Icc (0 : ℝ) 1) volume := by
  have hg2 : IntegrableOn (fun x : ℝ ↦ (g x) ^ 2) (Set.Icc (0 : ℝ) 1) volume :=
    (Lp.memLp g).integrable_sq
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hp.continuousOn : ContinuousOn p (Set.Icc (0 : ℝ) 1))
  refine (hg2.const_mul M).mono' (hp.aestronglyMeasurable.mul hg2.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  rw [Real.norm_eq_abs, abs_mul, abs_sq]
  exact mul_le_mul_of_nonneg_right (hM x hx) (sq_nonneg _)

/-- For any $g \in L^2([0, 1])$ and $n \in \mathbb{N}$, $x \mapsto x^n g(x)$ is integrable on
$[0, 1]$. -/
theorem integrableOn_Icc_pow_mul_lp (g : Lp ℝ 2 unitIntervalMeasure) (n : ℕ) :
    IntegrableOn (fun x : ℝ ↦ x ^ n * g x) (Set.Icc (0 : ℝ) 1) volume :=
  integrableOn_Icc_continuous_mul_lp (continuous_pow n) g

private lemma inner_muntzPowerLp_nat_eq_integral (g : Lp ℝ 2 unitIntervalMeasure) (n : ℕ) :
    ⟪muntzPowerLp (n : ℝ) (by linarith [Nat.cast_nonneg (α := ℝ) n]), g⟫_ℝ =
      ∫ x in Set.Icc (0 : ℝ) 1, x ^ n * g x := by
  rw [L2.inner_def]
  change ∫ x in Set.Icc (0 : ℝ) 1,
      ⟪muntzPowerLp (n : ℝ) (by linarith [Nat.cast_nonneg (α := ℝ) n]) x, g x⟫_ℝ = _
  refine integral_congr_ae ?_
  filter_upwards [coeFn_muntzPowerLp (n : ℝ) (by linarith [Nat.cast_nonneg (α := ℝ) n])] with x hx
  rw [hx, Real.rpow_natCast, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial,
    RCLike.re_to_real, mul_comm]

private lemma norm_sq_lp_eq_integral {μ : Measure ℝ} (g : Lp ℝ 2 μ) :
    ‖g‖ ^ 2 = ∫ x, (g x) ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

/-- Bernstein integral representation of `hausdorffLambda` for $L^2([0, 1])$ moments:
if $m_n = \int_0^1 x^n g(x)\,\mathrm{d}x$ for all $n \in \mathbb{N}$, then for all $k, j \in
\mathbb{N}$, $\lambda_{k, j}(m) = \int_0^1 \binom{k}{j} x^j (1 - x)^{k - j} g(x)\,\mathrm{d}x$. -/
theorem hausdorffLambda_eq_integral {g : Lp ℝ 2 unitIntervalMeasure} {m : ℕ → ℝ}
    (hm : ∀ n : ℕ, ∫ x in Set.Icc (0 : ℝ) 1, x ^ n * g x = m n) (k j : ℕ) :
    hausdorffLambda m k j =
      ∫ x in Set.Icc (0 : ℝ) 1, (Nat.choose k j : ℝ) * x ^ j * (1 - x) ^ (k - j) * g x := by
  have hexp (x : ℝ) : (Nat.choose k j : ℝ) * x ^ j * (1 - x) ^ (k - j) * g x =
      (Nat.choose k j : ℝ) * ∑ l ∈ Finset.range (k - j + 1),
        ((-1 : ℝ) ^ l * (Nat.choose (k - j) l : ℝ)) * (x ^ (j + l) * g x) := by
    have hbin : (1 - x) ^ (k - j) = ∑ l ∈ Finset.range (k - j + 1),
        (-1 : ℝ) ^ l * (Nat.choose (k - j) l : ℝ) * x ^ l := by
      rw [sub_eq_add_neg, add_comm, add_pow]
      exact Finset.sum_congr rfl fun l _ ↦ by
        rw [one_pow, mul_one, neg_eq_neg_one_mul, mul_pow]; ring
    rw [hbin]
    simp only [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [pow_add]; ring
  simp_rw [hexp]
  rw [integral_const_mul, integral_range_sum (k - j + 1) fun l _ ↦
    (integrableOn_Icc_pow_mul_lp g (j + l)).const_mul _, hausdorffLambda_def]
  congr 1
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [integral_const_mul, hm (j + l), mul_assoc]

/-- Necessity and sharp $L^2([0, 1])$ norm bound in Widder's Hausdorff moment theorem:
if $g \in L^2([0, 1])$ has moments $m_n = \int_0^1 x^n g(x)\,\mathrm{d}x$, then for every
$k \in \mathbb{N}$, $(k + 1) \sum_{j=0}^k \lambda_{k, j}(m)^2 \le \lVert g\rVert^2$. -/
theorem hausdorffLambda_sum_sq_le_norm_sq {g : Lp ℝ 2 unitIntervalMeasure} {m : ℕ → ℝ}
    (hm : ∀ n : ℕ, ∫ x in Set.Icc (0 : ℝ) 1, x ^ n * g x = m n) (k : ℕ) :
    ((k : ℝ) + 1) * ∑ j ∈ Finset.range (k + 1), (hausdorffLambda m k j) ^ 2 ≤ ‖g‖ ^ 2 := by
  have hterm (j : ℕ) (hj : j ∈ Finset.range (k + 1)) :
      ((k : ℝ) + 1) * (hausdorffLambda m k j) ^ 2 ≤
        ∫ x in Set.Icc (0 : ℝ) 1,
          ((Nat.choose k j : ℝ) * x ^ j * (1 - x) ^ (k - j)) * (g x) ^ 2 := by
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    let p : ℝ → ℝ := fun x ↦ (Nat.choose k j : ℝ) * x ^ j * (1 - x) ^ (k - j)
    let c : ℝ := ((k : ℝ) + 1) * hausdorffLambda m k j
    have hp_cont : Continuous p := by dsimp [p]; fun_prop
    have hint_pg2 := integrableOn_Icc_continuous_mul_sq_lp hp_cont g
    have hint_pg := integrableOn_Icc_continuous_mul_lp hp_cont g
    have hint_p : IntegrableOn p (Set.Icc (0 : ℝ) 1) volume := hp_cont.integrableOn_Icc
    have hint_sub : IntegrableOn (fun x ↦ p x * (g x) ^ 2 - (2 * c) * (p x * g x))
        (Set.Icc (0 : ℝ) 1) volume := hint_pg2.sub (hint_pg.const_mul (2 * c))
    have hquad_nn : 0 ≤ ∫ x in Set.Icc (0 : ℝ) 1, p x * (g x - c) ^ 2 := by
      refine integral_nonneg_of_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
      exact mul_nonneg (bernsteinBasis_nonneg k j hx) (sq_nonneg _)
    have hquad_eq (x : ℝ) : p x * (g x - c) ^ 2 =
        (p x * (g x) ^ 2 - (2 * c) * (p x * g x)) + c ^ 2 * p x := by ring
    simp_rw [hquad_eq] at hquad_nn
    rw [integral_add hint_sub (hint_p.const_mul _),
      integral_sub hint_pg2 (hint_pg.const_mul _), integral_const_mul, integral_const_mul,
      (hausdorffLambda_eq_integral hm k j).symm, integral_Icc_bernsteinBasis hjk] at hquad_nn
    have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
    have hsimp : 2 * c * hausdorffLambda m k j - c ^ 2 * (1 / ((k : ℝ) + 1)) =
        ((k : ℝ) + 1) * (hausdorffLambda m k j) ^ 2 := by dsimp [c]; field_simp; ring
    linarith
  rw [Finset.mul_sum, norm_sq_lp_eq_integral g]
  change (∑ i ∈ Finset.range (k + 1), ((k : ℝ) + 1) * hausdorffLambda m k i ^ 2) ≤
    ∫ x in Set.Icc (0 : ℝ) 1, (g x) ^ 2
  refine (Finset.sum_le_sum hterm).trans_eq ?_
  rw [← integral_range_sum (k + 1) fun j _ ↦
    integrableOn_Icc_continuous_mul_sq_lp (by fun_prop) g]
  refine setIntegral_congr_fun measurableSet_Icc fun x _ ↦ ?_
  rw [← Finset.sum_mul, sum_bernsteinBasis_eq_one, one_mul]

/-! ### Uniqueness and Sufficiency in $L^2([0, 1])$ -/

/-- Uniqueness for the $L^2([0, 1])$ Hausdorff moment problem: two elements of $L^2([0, 1])$ with
identical polynomial moments $\int_0^1 x^n g(x)\,\mathrm{d}x$ for all $n \in \mathbb{N}$ are
equal. -/
theorem eq_of_unitInterval_moments_eq {g₁ g₂ : Lp ℝ 2 unitIntervalMeasure}
    (h : ∀ n : ℕ, ∫ x in Set.Icc (0 : ℝ) 1, x ^ n * g₁ x =
      ∫ x in Set.Icc (0 : ℝ) 1, x ^ n * g₂ x) : g₁ = g₂ := by
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  let d : Lp ℝ 2 unitIntervalMeasure := g₁ - g₂
  have horth (n : ℕ) :
      ⟪muntzPowerLp (n : ℝ) (by linarith [Nat.cast_nonneg (α := ℝ) n]), d⟫_ℝ = 0 := by
    rw [inner_sub_right, inner_muntzPowerLp_nat_eq_integral, inner_muntzPowerLp_nat_eq_integral,
      h n, sub_self]
  let lam : ℕ → ℝ := fun k ↦ ((k + 1 : ℕ) : ℝ)
  have hinj : Function.Injective lam := fun _ _ hab ↦ Nat.succ_injective (Nat.cast_injective hab)
  have hpos : ∀ k, 0 < lam k := fun _ ↦ by dsimp [lam]; positivity
  have hnot_sum : ¬ Summable (fun k ↦ 1 / lam k) := fun hsum ↦
    Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).mp (by simpa [lam] using hsum))
  have hdense := (topologicalClosure_span_muntzPowerLp_eq_top_iff hinj hpos).mpr hnot_sum
  let φ : Lp ℝ 2 unitIntervalMeasure →L[ℝ] ℝ := InnerProductSpace.toDual ℝ _ d
  let Ksub : Submodule ℝ (Lp ℝ 2 unitIntervalMeasure) := LinearMap.ker φ.toLinearMap
  have hK_closed : IsClosed (Ksub : Set (Lp ℝ 2 unitIntervalMeasure)) :=
    isClosed_singleton.preimage φ.continuous
  have hker_le : (Submodule.span ℝ (Set.range fun k ↦
      muntzPowerLp (lam k) (by linarith [hpos k]))).topologicalClosure ≤ Ksub := by
    refine Submodule.topologicalClosure_minimal _ ?_ hK_closed
    rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    change ⟪d, muntzPowerLp ((k + 1 : ℕ) : ℝ) _⟫_ℝ = 0
    rw [real_inner_comm]; exact horth (k + 1)
  rw [hdense] at hker_le
  exact sub_eq_zero.mp (inner_self_eq_zero.mp (hker_le Submodule.mem_top))

private lemma factorial_mul_choose_eq_prod_sub (k d : ℕ) :
    d.factorial * k.choose d = ∏ i ∈ Finset.range d, (k - i) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.prod_range_succ, Nat.factorial_succ]
    calc (d + 1) * d.factorial * k.choose (d + 1)
        = d.factorial * (k.choose (d + 1) * (d + 1)) := by ring
      _ = d.factorial * (k.choose d * (k - d)) := by rw [Nat.choose_succ_right_eq]
      _ = (d.factorial * k.choose d) * (k - d) := by ring
      _ = (∏ i ∈ Finset.range d, (k - i)) * (k - d) := by rw [ih]

private lemma tendsto_choose_div_choose_add_one {r d : ℕ} (hdr : d ≤ r) :
    Tendsto (fun k : ℕ ↦ (Nat.choose k d : ℝ) / (Nat.choose (k + r + 1) r : ℝ))
      atTop (𝓝 (if d = r then 1 else 0)) := by
  have hden_lim : Tendsto
      (fun k : ℕ ↦ (Nat.choose (k + r + 1) r : ℝ) / ((k : ℝ) + 1) ^ r)
      atTop (𝓝 (1 / (r.factorial : ℝ))) := by
    have heq (k : ℕ) : (Nat.choose (k + r + 1) r : ℝ) / ((k : ℝ) + 1) ^ r =
        (1 / (r.factorial : ℝ)) *
          ∏ i ∈ Finset.range r, (1 + ((r : ℝ) - (i : ℝ)) / ((k : ℝ) + 1)) := by
      have hfac := congrArg (Nat.cast (R := ℝ)) (factorial_mul_choose_eq_prod_sub (k + r + 1) r)
      rw [Nat.cast_mul, Nat.cast_prod] at hfac
      have hprod : (∏ i ∈ Finset.range r, ((k + r + 1 - i : ℕ) : ℝ)) =
          ∏ i ∈ Finset.range r, (((k : ℝ) + 1) + ((r : ℝ) - (i : ℝ))) :=
        Finset.prod_congr rfl fun i hi ↦ by
          have := Finset.mem_range.mp hi; rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [hprod] at hfac
      have hrf : (r.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
      have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
      have hc : (Nat.choose (k + r + 1) r : ℝ) = (1 / (r.factorial : ℝ)) *
          ∏ i ∈ Finset.range r, (((k : ℝ) + 1) + ((r : ℝ) - (i : ℝ))) := by
        rw [one_div_mul_eq_div, eq_div_iff hrf, mul_comm, hfac]
      rw [hc, mul_div_assoc, prod_range_div_pow]
      exact congrArg _ (Finset.prod_congr rfl fun _ _ ↦ by rw [add_div, div_self hk1])
    simp_rw [heq]
    have h0 (c : ℝ) : Tendsto (fun k : ℕ ↦ c / ((k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
    have h1_add (c : ℝ) : Tendsto (fun k : ℕ ↦ 1 + c / ((k : ℝ) + 1)) atTop (𝓝 1) := by
      simpa only [add_zero] using tendsto_const_nhds.add (h0 c)
    have hlim : Tendsto
        (fun k : ℕ ↦ (1 / (r.factorial : ℝ)) *
          ∏ i ∈ Finset.range r, (1 + ((r : ℝ) - (i : ℝ)) / ((k : ℝ) + 1)))
        atTop (𝓝 ((1 / (r.factorial : ℝ)) * ∏ _i ∈ Finset.range r, (1 : ℝ))) :=
      tendsto_const_nhds.mul (tendsto_range_prod r fun i _ ↦ h1_add ((r : ℝ) - (i : ℝ)))
    rwa [Finset.prod_const_one, mul_one] at hlim
  have hnum_lim : Tendsto
      (fun k : ℕ ↦ (Nat.choose k d : ℝ) / ((k : ℝ) + 1) ^ r)
      atTop (𝓝 (if d = r then 1 / (r.factorial : ℝ) else 0)) := by
    have h0 (c : ℝ) : Tendsto (fun k : ℕ ↦ c / ((k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
    have h1_sub (c : ℝ) : Tendsto (fun k : ℕ ↦ 1 - c / ((k : ℝ) + 1)) atTop (𝓝 1) := by
      simpa only [sub_zero] using tendsto_const_nhds.sub (h0 c)
    have hprod_lim : Tendsto
        (fun k : ℕ ↦ (1 / (d.factorial : ℝ)) *
          (∏ i ∈ Finset.range d, (1 - ((i : ℝ) + 1) / ((k : ℝ) + 1))) *
            (1 / ((k : ℝ) + 1)) ^ (r - d))
        atTop (𝓝 ((1 / (d.factorial : ℝ)) * (∏ _i ∈ Finset.range d, (1 : ℝ)) *
          (if d = r then 1 else 0))) := by
      refine (tendsto_const_nhds.mul (tendsto_range_prod d fun i _ ↦ ?_)).mul ?_
      · exact h1_sub ((i : ℝ) + 1)
      · by_cases hdr_eq : d = r
        · subst hdr_eq; simp
        · simp only [hdr_eq, ↓reduceIte]
          rw [← zero_pow (show r - d ≠ 0 by omega)]
          exact (h0 1).pow (r - d)
    have htarg : (1 / (d.factorial : ℝ)) * (∏ _i ∈ Finset.range d, (1 : ℝ)) *
        (if d = r then 1 else 0) = if d = r then 1 / (r.factorial : ℝ) else 0 := by
      split_ifs with h <;> simp [h]
    rw [htarg] at hprod_lim
    refine hprod_lim.congr' ?_
    filter_upwards [eventually_ge_atTop d] with k hkd
    have hfac := congrArg (Nat.cast (R := ℝ)) (factorial_mul_choose_eq_prod_sub k d)
    rw [Nat.cast_mul, Nat.cast_prod] at hfac
    have hprod : (∏ i ∈ Finset.range d, ((k - i : ℕ) : ℝ)) =
        ∏ i ∈ Finset.range d, (((k : ℝ) + 1) - ((i : ℝ) + 1)) :=
      Finset.prod_congr rfl fun i hi ↦ by
        have := Finset.mem_range.mp hi; rw [Nat.cast_sub (by omega)]; ring
    rw [hprod] at hfac
    have hdf : (d.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
    have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
    have hc : (Nat.choose k d : ℝ) = (1 / (d.factorial : ℝ)) *
        ∏ i ∈ Finset.range d, (((k : ℝ) + 1) - ((i : ℝ) + 1)) := by
      rw [one_div_mul_eq_div, eq_div_iff hdf, mul_comm, hfac]
    have hpow_inv : (1 / ((k : ℝ) + 1)) ^ (r - d) = (((k : ℝ) + 1) ^ (r - d))⁻¹ := by
      rw [one_div, inv_pow]
    rw [hc, show ((k : ℝ) + 1) ^ r = ((k : ℝ) + 1) ^ d * ((k : ℝ) + 1) ^ (r - d) by
      rw [← pow_add, Nat.add_sub_of_le hdr], div_mul_eq_div_div, mul_div_assoc,
      prod_range_div_pow, hpow_inv, ← div_eq_mul_inv]
    congr 2
    exact Finset.prod_congr rfl fun _ _ ↦ by rw [sub_div, div_self hk1]
  have hrf_ne : (1 / (r.factorial : ℝ)) ≠ 0 :=
    one_div_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r))
  have hquot := hnum_lim.div hden_lim hrf_ne
  have hval : (if d = r then 1 / (r.factorial : ℝ) else 0) / (1 / (r.factorial : ℝ)) =
      if d = r then 1 else 0 := by
    split_ifs with h
    · exact div_self hrf_ne
    · exact zero_div _
  rw [hval] at hquot
  refine hquot.congr fun k ↦ ?_
  rw [Pi.div_apply]
  exact div_div_div_cancel_right₀ (by positivity : ((k : ℝ) + 1) ^ r ≠ 0) _ _

private def hausdorffBernsteinApproxFun (m : ℕ → ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (k + 1),
    ((k : ℝ) + 1) * hausdorffLambda m k j * ((Nat.choose k j : ℝ) * x ^ j * (1 - x) ^ (k - j))

private lemma memLp_hausdorffBernsteinApproxFun (m : ℕ → ℝ) (k : ℕ) :
    MemLp (hausdorffBernsteinApproxFun m k) 2 unitIntervalMeasure := by
  have hcont : Continuous (hausdorffBernsteinApproxFun m k) := by
    unfold hausdorffBernsteinApproxFun; fun_prop
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hcont.continuousOn : ContinuousOn (hausdorffBernsteinApproxFun m k) (Set.Icc (0 : ℝ) 1))
  refine MemLp.of_bound hcont.aestronglyMeasurable C ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  exact hC x hx

private def hausdorffBernsteinApproxLp (m : ℕ → ℝ) (k : ℕ) : Lp ℝ 2 unitIntervalMeasure :=
  (memLp_hausdorffBernsteinApproxFun m k).toLp (hausdorffBernsteinApproxFun m k)

private lemma norm_sq_hausdorffBernsteinApproxLp_le (m : ℕ → ℝ) (k : ℕ) :
    ‖hausdorffBernsteinApproxLp m k‖ ^ 2 ≤
      ((k : ℝ) + 1) * ∑ j ∈ Finset.range (k + 1), (hausdorffLambda m k j) ^ 2 := by
  rw [norm_sq_lp_eq_integral]
  have hpt (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
      (hausdorffBernsteinApproxFun m k x) ^ 2 ≤
        ∑ j ∈ Finset.range (k + 1),
          (((k : ℝ) + 1) * hausdorffLambda m k j) ^ 2 *
            ((Nat.choose k j : ℝ) * x ^ j * (1 - x) ^ (k - j)) := by
    let p : ℕ → ℝ := fun j ↦ (Nat.choose k j : ℝ) * x ^ j * (1 - x) ^ (k - j)
    let a : ℕ → ℝ := fun j ↦ ((k : ℝ) + 1) * hausdorffLambda m k j
    let G : ℝ := hausdorffBernsteinApproxFun m k x
    have hnn : 0 ≤ ∑ j ∈ Finset.range (k + 1), p j * (a j - G) ^ 2 :=
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (bernsteinBasis_nonneg k j hx) (sq_nonneg _)
    have hexp : (∑ j ∈ Finset.range (k + 1), p j * (a j - G) ^ 2) =
        (∑ j ∈ Finset.range (k + 1), a j ^ 2 * p j) -
          2 * G * (∑ j ∈ Finset.range (k + 1), a j * p j) +
          G ^ 2 * (∑ j ∈ Finset.range (k + 1), p j) := by
      have h1 : ∀ j, p j * (a j - G) ^ 2 = (a j ^ 2 * p j - (2 * G) * (a j * p j)) + G ^ 2 * p j :=
        fun _ ↦ by ring
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hsum_p : ∑ j ∈ Finset.range (k + 1), p j = 1 := sum_bernsteinBasis_eq_one k x
    have hsum_ap : ∑ j ∈ Finset.range (k + 1), a j * p j = G := rfl
    rw [hexp, hsum_p, hsum_ap] at hnn; linarith
  have hae : (fun x ↦ (hausdorffBernsteinApproxLp m k x) ^ 2) ≤ᵐ[unitIntervalMeasure]
      fun x ↦ ∑ j ∈ Finset.range (k + 1),
        (((k : ℝ) + 1) * hausdorffLambda m k j) ^ 2 *
          ((Nat.choose k j : ℝ) * x ^ j * (1 - x) ^ (k - j)) := by
    filter_upwards [MemLp.coeFn_toLp (memLp_hausdorffBernsteinApproxFun m k),
      ae_restrict_mem measurableSet_Icc] with x hx_coe hx
    change ((memLp_hausdorffBernsteinApproxFun m k).toLp _ x) ^ 2 ≤ _
    rw [hx_coe]; exact hpt x hx
  refine (integral_mono_ae (Lp.memLp _).integrable_sq
    (Continuous.integrableOn_Icc (by fun_prop)) hae).trans_eq ?_
  rw [integral_range_sum (k + 1) fun j _ ↦ Continuous.integrableOn_Icc (by fun_prop),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  change ∫ x in Set.Icc (0 : ℝ) 1, (((k : ℝ) + 1) * hausdorffLambda m k j) ^ 2 *
    ((Nat.choose k j : ℝ) * x ^ j * (1 - x) ^ (k - j)) = _
  rw [integral_const_mul, integral_Icc_bernsteinBasis hjk]
  have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
  field_simp

private lemma moment_hausdorffBernsteinApproxLp_eq (m : ℕ → ℝ) {k r : ℕ} (hrk : r ≤ k) :
    ∫ x in Set.Icc (0 : ℝ) 1, x ^ r * hausdorffBernsteinApproxLp m k x =
      ∑ d ∈ Finset.range (r + 1),
        (Nat.choose r d : ℝ) *
          ((Nat.choose k d : ℝ) / (Nat.choose (k + r + 1) r : ℝ)) * m d := by
  have hae : (fun x : ℝ ↦ x ^ r * hausdorffBernsteinApproxLp m k x) =ᵐ[unitIntervalMeasure]
      fun x : ℝ ↦ ∑ j ∈ Finset.range (k + 1), hausdorffLambda m k j *
        (((k : ℝ) + 1) * (x ^ r * ((Nat.choose k j : ℝ) * x ^ j * (1 - x) ^ (k - j)))) := by
    filter_upwards [MemLp.coeFn_toLp (memLp_hausdorffBernsteinApproxFun m k)] with x hx
    change x ^ r * (memLp_hausdorffBernsteinApproxFun m k).toLp _ x = _
    rw [hx, hausdorffBernsteinApproxFun, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  change ∫ x, x ^ r * hausdorffBernsteinApproxLp m k x ∂unitIntervalMeasure = _
  rw [integral_congr_ae hae, integral_range_sum (k + 1) fun j _ ↦
    Continuous.integrableOn_Icc (by fun_prop)]
  have hstep1 : (∑ j ∈ Finset.range (k + 1),
        ∫ x in Set.Icc (0 : ℝ) 1, hausdorffLambda m k j *
          (((k : ℝ) + 1) * (x ^ r * ((Nat.choose k j : ℝ) * x ^ j * (1 - x) ^ (k - j))))) =
      ∑ j ∈ Finset.range (k + 1),
        hausdorffLambda m k j * ((Nat.choose (j + r) r : ℝ) / (Nat.choose (k + r + 1) r : ℝ)) :=
    Finset.sum_congr rfl fun j hj ↦ by
      rw [integral_const_mul, integral_const_mul,
        mul_integral_Icc_pow_mul_bernsteinBasis (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) r]
  change (∑ j ∈ Finset.range (k + 1),
      ∫ x in Set.Icc (0 : ℝ) 1, hausdorffLambda m k j *
        (((k : ℝ) + 1) * (x ^ r * ((Nat.choose k j : ℝ) * x ^ j * (1 - x) ^ (k - j))))) = _
  rw [hstep1]
  have hvand (j : ℕ) : (Nat.choose (j + r) r : ℝ) =
      ∑ d ∈ Finset.range (r + 1), (Nat.choose r d : ℝ) * (Nat.choose j d : ℝ) := by
    have hv := Nat.add_choose_eq j r r
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b ↦ j.choose a * r.choose b) r] at hv
    have hcast := congrArg (Nat.cast (R := ℝ)) hv
    rw [Nat.cast_sum] at hcast; rw [hcast]
    exact Finset.sum_congr rfl fun d hd ↦ by
      rw [Nat.choose_symm (Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)), Nat.cast_mul, mul_comm]
  simp_rw [hvand, div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hdr : d ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
  have hinner : (∑ x ∈ Finset.range (k + 1),
        hausdorffLambda m k x *
          ((Nat.choose r d : ℝ) * (Nat.choose x d : ℝ) * (Nat.choose (k + r + 1) r : ℝ)⁻¹)) =
      ((Nat.choose r d : ℝ) * (Nat.choose (k + r + 1) r : ℝ)⁻¹) *
        ∑ x ∈ Finset.range (k + 1), (Nat.choose x d : ℝ) * hausdorffLambda m k x := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hinner, sum_choose_mul_hausdorffLambda m (hdr.trans hrk)]; ring

private lemma tendsto_moment_hausdorffBernsteinApproxLp (m : ℕ → ℝ) (r : ℕ) :
    Tendsto (fun k : ℕ ↦ ∫ x in Set.Icc (0 : ℝ) 1, x ^ r * hausdorffBernsteinApproxLp m k x)
      atTop (𝓝 (m r)) := by
  have hsum_lim : Tendsto
      (fun k : ℕ ↦ ∑ d ∈ Finset.range (r + 1),
        (Nat.choose r d : ℝ) *
          ((Nat.choose k d : ℝ) / (Nat.choose (k + r + 1) r : ℝ)) * m d)
      atTop (𝓝 (∑ d ∈ Finset.range (r + 1),
        (Nat.choose r d : ℝ) * (if d = r then 1 else 0) * m d)) :=
    tendsto_range_sum (r + 1) fun d hd ↦
      (tendsto_const_nhds.mul (tendsto_choose_div_choose_add_one (Nat.le_of_lt_succ hd))).mul
        tendsto_const_nhds
  have hval : (∑ d ∈ Finset.range (r + 1),
      (Nat.choose r d : ℝ) * (if d = r then 1 else 0) * m d) = m r := by
    have hite : ∀ d ∈ Finset.range (r + 1),
        (Nat.choose r d : ℝ) * (if d = r then 1 else 0) * m d =
          if d = r then m r else 0 := fun d _ ↦ by split_ifs with h <;> simp [h]
    rw [Finset.sum_congr rfl hite, Finset.sum_ite_eq']
    simp
  rw [hval] at hsum_lim
  refine hsum_lim.congr' ?_
  filter_upwards [eventually_ge_atTop r] with k hrk
  exact (moment_hausdorffBernsteinApproxLp_eq m hrk).symm

/-- Quantitative sufficiency in Widder's $L^2([0, 1])$ Hausdorff moment theorem:
if $(k + 1) \sum_{j=0}^k \lambda_{k, j}(m)^2 \le B$ for every $k \in \mathbb{N}$, then there exists
$g \in L^2([0, 1])$ with $\lVert g\rVert^2 \le B$ and $\int_0^1 x^n g(x)\,\mathrm{d}x = m_n$ for
all $n \in \mathbb{N}$. -/
theorem exists_lp_two_unitInterval_moments_of_hausdorffLambda_le {m : ℕ → ℝ} {B : ℝ}
    (hB : ∀ k : ℕ, ((k : ℝ) + 1) * ∑ j ∈ Finset.range (k + 1), (hausdorffLambda m k j) ^ 2 ≤ B) :
    ∃ g : Lp ℝ 2 unitIntervalMeasure,
      ‖g‖ ^ 2 ≤ B ∧ ∀ n : ℕ, ∫ x in Set.Icc (0 : ℝ) 1, x ^ n * g x = m n := by
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  let H := Lp ℝ 2 unitIntervalMeasure
  have hB0 : 0 ≤ B := le_trans (by positivity) (hB 0)
  let φ : ℕ → WeakDual ℝ H := fun k ↦
    StrongDual.toWeakDual (InnerProductSpace.toDual ℝ H (hausdorffBernsteinApproxLp m k))
  let K : Set (WeakDual ℝ H) :=
    WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ H) (Real.sqrt B)
  have hK_comp : IsCompact K := WeakDual.isCompact_closedBall 0 (Real.sqrt B)
  have hφ_mem (k : ℕ) : φ k ∈ K := by
    change WeakDual.toStrongDual (φ k) ∈ Metric.closedBall (0 : StrongDual ℝ H) (Real.sqrt B)
    rw [Metric.mem_closedBall, dist_zero_right]
    change ‖InnerProductSpace.toDual ℝ H (hausdorffBernsteinApproxLp m k)‖ ≤ Real.sqrt B
    rw [LinearIsometryEquiv.norm_map]
    exact Real.le_sqrt_of_sq_le ((norm_sq_hausdorffBernsteinApproxLp_le m k).trans (hB k))
  have hle_prin : Filter.map φ atTop ≤ 𝓟 K := by
    rw [Filter.le_principal_iff, Filter.mem_map]
    exact Filter.Eventually.of_forall hφ_mem
  obtain ⟨φ₀, hφ₀_K, hφ₀_cl⟩ := hK_comp.exists_clusterPt hle_prin
  let g : H := (InnerProductSpace.toDual ℝ H).symm (WeakDual.toStrongDual φ₀)
  have hg_norm : ‖g‖ ^ 2 ≤ B := by
    have hnorm : ‖g‖ ≤ Real.sqrt B := by
      rw [LinearIsometryEquiv.norm_map]
      simpa [K, Metric.mem_closedBall, dist_zero_right] using hφ₀_K
    calc ‖g‖ ^ 2 ≤ (Real.sqrt B) ^ 2 := sq_le_sq' (by linarith [norm_nonneg g]) hnorm
      _ = B := Real.sq_sqrt hB0
  refine ⟨g, hg_norm, fun r ↦ ?_⟩
  let pr : H := muntzPowerLp (r : ℝ) (by linarith [Nat.cast_nonneg (α := ℝ) r])
  have heval_cont : Continuous (fun ψ : WeakDual ℝ H ↦ ψ pr) :=
    WeakBilin.eval_continuous (topDualPairing ℝ H) pr
  have hcl_eval : ClusterPt (φ₀ pr) (Filter.map (fun k ↦ (φ k) pr) atTop) := by
    rw [show (fun k ↦ (φ k) pr) = (fun ψ : WeakDual ℝ H ↦ ψ pr) ∘ φ from rfl, ← Filter.map_map]
    exact hφ₀_cl.map heval_cont.continuousAt tendsto_map
  have hlim_eval : Tendsto (fun k ↦ (φ k) pr) atTop (𝓝 (m r)) := by
    have heq : (fun k ↦ (φ k) pr) =
        fun k ↦ ∫ x in Set.Icc (0 : ℝ) 1, x ^ r * hausdorffBernsteinApproxLp m k x := by
      ext k
      change ⟪hausdorffBernsteinApproxLp m k, pr⟫_ℝ = _
      rw [real_inner_comm]
      exact inner_muntzPowerLp_nat_eq_integral (hausdorffBernsteinApproxLp m k) r
    rw [heq]; exact tendsto_moment_hausdorffBernsteinApproxLp m r
  have hφ₀_eq : φ₀ pr = m r :=
    eq_of_nhds_neBot (hcl_eval.neBot.mono (inf_le_inf_left _ hlim_eval))
  rw [← inner_muntzPowerLp_nat_eq_integral g r, real_inner_comm,
    InnerProductSpace.toDual_symm_apply]
  exact hφ₀_eq

/-- Unique existence of the $L^2([0, 1])$ moment solution with norm bound $\lVert g\rVert^2 \le B$
under Widder's uniform bound. -/
theorem existsUnique_lp_two_unitInterval_moments_of_hausdorffLambda_le {m : ℕ → ℝ} {B : ℝ}
    (hB : ∀ k : ℕ, ((k : ℝ) + 1) * ∑ j ∈ Finset.range (k + 1), (hausdorffLambda m k j) ^ 2 ≤ B) :
    ∃! g : Lp ℝ 2 unitIntervalMeasure,
      ‖g‖ ^ 2 ≤ B ∧ ∀ n : ℕ, ∫ x in Set.Icc (0 : ℝ) 1, x ^ n * g x = m n := by
  obtain ⟨g, hgB, hgm⟩ := exists_lp_two_unitInterval_moments_of_hausdorffLambda_le hB
  exact ⟨g, ⟨hgB, hgm⟩, fun g' ⟨_, hg'm⟩ ↦
    eq_of_unitInterval_moments_eq fun n ↦ (hg'm n).trans (hgm n).symm⟩

/-- Quantitative Widder $L^2([0, 1])$ Hausdorff moment equivalence: there exists
$g \in L^2([0, 1])$ with $\lVert g\rVert^2 \le B$ and moments $m_n$ if and only if
$(k + 1) \sum_{j=0}^k \lambda_{k, j}(m)^2 \le B$ for every $k \in \mathbb{N}$. -/
theorem exists_lp_two_unitInterval_moments_norm_sq_le_iff {m : ℕ → ℝ} {B : ℝ} :
    (∃ g : Lp ℝ 2 unitIntervalMeasure,
      ‖g‖ ^ 2 ≤ B ∧ ∀ n : ℕ, ∫ x in Set.Icc (0 : ℝ) 1, x ^ n * g x = m n) ↔
      ∀ k : ℕ, ((k : ℝ) + 1) * ∑ j ∈ Finset.range (k + 1), (hausdorffLambda m k j) ^ 2 ≤ B :=
  ⟨fun ⟨_, hgB, hgm⟩ k ↦ (hausdorffLambda_sum_sq_le_norm_sq hgm k).trans hgB,
   exists_lp_two_unitInterval_moments_of_hausdorffLambda_le⟩

/-- Widder's $L^2([0, 1])$ Hausdorff moment theorem (strict upper-bound form):
there exists $L > 0$ such that $(k + 1) \sum_{j=0}^k \lambda_{k, j}(m)^2 < L$ for all
$k \in \mathbb{N}$ if and only if $m$ is the moment sequence of an $L^2([0, 1])$ function. -/
theorem hausdorff_moment_l2_unitInterval_iff {m : ℕ → ℝ} :
    (∃ L > (0 : ℝ),
      ∀ k : ℕ, ((k : ℝ) + 1) * ∑ j ∈ Finset.range (k + 1), (hausdorffLambda m k j) ^ 2 < L) ↔
      ∃ g : Lp ℝ 2 unitIntervalMeasure, ∀ n : ℕ, ∫ x in Set.Icc (0 : ℝ) 1, x ^ n * g x = m n := by
  refine ⟨fun ⟨L, _, hL⟩ ↦ ?_, fun ⟨g, hgm⟩ ↦ ?_⟩
  · obtain ⟨g, _, hgm⟩ :=
      exists_lp_two_unitInterval_moments_of_hausdorffLambda_le fun k ↦ (hL k).le
    exact ⟨g, hgm⟩
  · exact ⟨‖g‖ ^ 2 + 1, by positivity,
      fun k ↦ by linarith [hausdorffLambda_sum_sq_le_norm_sq hgm k]⟩

/-- Unique-existence form of Widder's $L^2([0, 1])$ Hausdorff moment theorem. -/
theorem hausdorff_moment_l2_unitInterval_existsUnique_iff {m : ℕ → ℝ} :
    (∃ L > (0 : ℝ),
      ∀ k : ℕ, ((k : ℝ) + 1) * ∑ j ∈ Finset.range (k + 1), (hausdorffLambda m k j) ^ 2 < L) ↔
      ∃! g : Lp ℝ 2 unitIntervalMeasure,
        ∀ n : ℕ, ∫ x in Set.Icc (0 : ℝ) 1, x ^ n * g x = m n := by
  rw [hausdorff_moment_l2_unitInterval_iff]
  exact ⟨fun ⟨g, hgm⟩ ↦ ⟨g, hgm, fun g' hg' ↦
    eq_of_unitInterval_moments_eq fun n ↦ (hg' n).trans (hgm n).symm⟩,
    fun ⟨g, hgm, _⟩ ↦ ⟨g, hgm⟩⟩

/-! ### Half-Line Shifted Exponential Equivalence on $(0, \infty)$ -/

private lemma image_exp_neg_Ioi :
    (fun t : ℝ ↦ Real.exp (-t)) '' Set.Ioi (0 : ℝ) = Set.Ioo (0 : ℝ) 1 := by
  ext x; simp only [Set.mem_image, Set.mem_Ioi, Set.mem_Ioo]
  exact ⟨fun ⟨t, ht, hx⟩ ↦ hx ▸ ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)⟩,
    fun ⟨hx0, hx1⟩ ↦ ⟨-Real.log x, neg_pos.mpr (Real.log_neg hx0 hx1), by
      rw [neg_neg, Real.exp_log hx0]⟩⟩

private lemma image_neg_log_Ioo :
    (fun x : ℝ ↦ -Real.log x) '' Set.Ioo (0 : ℝ) 1 = Set.Ioi (0 : ℝ) := by
  ext t; simp only [Set.mem_image, Set.mem_Ioo, Set.mem_Ioi]
  exact ⟨fun ⟨x, ⟨hx0, hx1⟩, ht⟩ ↦ ht ▸ neg_pos.mpr (Real.log_neg hx0 hx1),
    fun ht ↦ ⟨Real.exp (-t), ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)⟩, by
      rw [Real.log_exp, neg_neg]⟩⟩

private lemma hasDerivWithinAt_exp_neg_Ioi :
    ∀ t ∈ Set.Ioi (0 : ℝ),
      HasDerivWithinAt (fun u : ℝ ↦ Real.exp (-u)) (-Real.exp (-t)) (Set.Ioi 0) t :=
  fun t _ ↦ mul_neg_one (Real.exp (-t)) ▸ ((hasDerivAt_neg t).exp).hasDerivWithinAt

private lemma injOn_exp_neg_Ioi : Set.InjOn (fun u : ℝ ↦ Real.exp (-u)) (Set.Ioi (0 : ℝ)) :=
  fun _ _ _ _ h ↦ neg_injective (Real.exp_injective h)

private lemma hasDerivWithinAt_neg_log_Ioo :
    ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivWithinAt (fun y : ℝ ↦ -Real.log y) (-x⁻¹) (Set.Ioo 0 1) x :=
  fun _ hx ↦ ((Real.hasDerivAt_log hx.1.ne').neg).hasDerivWithinAt

private lemma injOn_neg_log_Ioo : Set.InjOn (fun y : ℝ ↦ -Real.log y) (Set.Ioo (0 : ℝ) 1) :=
  fun x hx y hy h ↦ by rw [← Real.exp_log hx.1, neg_injective h, Real.exp_log hy.1]

private lemma qmp_neg_log_Ioo :
    QuasiMeasurePreserving (fun x : ℝ ↦ -Real.log x)
      (volume.restrict (Set.Ioo (0 : ℝ) 1)) (volume.restrict (Set.Ioi (0 : ℝ))) := by
  have hm : Measurable (fun x : ℝ ↦ -Real.log x) := measurable_log.neg
  refine ⟨hm.aemeasurable, Measure.AbsolutelyContinuous.mk fun A hA h0 ↦ ?_⟩
  rw [Measure.map_apply hm hA, ← lintegral_indicator_one (hm hA)]
  have hlin := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
    hasDerivWithinAt_neg_log_Ioo injOn_neg_log_Ioo (A.indicator 1)
  rw [image_neg_log_Ioo, lintegral_indicator_one hA, h0] at hlin
  have hle : ∫⁻ x in Set.Ioo (0 : ℝ) 1, ((fun y : ℝ ↦ -Real.log y) ⁻¹' A).indicator 1 x ≤
      ∫⁻ x in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (|-x⁻¹|) * A.indicator 1 (-Real.log x) := by
    refine setLIntegral_mono' measurableSet_Ioo fun x hx ↦ ?_
    rw [abs_neg, abs_of_pos (inv_pos.mpr hx.1)]
    by_cases hxA : -Real.log x ∈ A
    · have hxpre : x ∈ (fun y : ℝ ↦ -Real.log y) ⁻¹' A := hxA
      simp only [Set.indicator_of_mem hxpre, Set.indicator_of_mem hxA, Pi.one_apply, mul_one,
        ENNReal.one_le_ofReal]
      exact (one_le_inv₀ hx.1).mpr hx.2.le
    · have hxpre : x ∉ (fun y : ℝ ↦ -Real.log y) ⁻¹' A := hxA
      simp [Set.indicator_of_notMem hxpre, Set.indicator_of_notMem hxA]
  exact nonpos_iff_eq_zero.mp (hle.trans_eq hlin.symm)

private lemma qmp_exp_neg_Ioi :
    QuasiMeasurePreserving (fun t : ℝ ↦ Real.exp (-t))
      (volume.restrict (Set.Ioi (0 : ℝ))) (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
  have hm : Measurable (fun t : ℝ ↦ Real.exp (-t)) := Real.measurable_exp.comp measurable_neg
  refine ⟨hm.aemeasurable, Measure.AbsolutelyContinuous.mk fun B hB h0 ↦ ?_⟩
  rw [Measure.map_apply hm hB, ← lintegral_indicator_one (hm hB)]
  have hlin := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi
    hasDerivWithinAt_exp_neg_Ioi injOn_exp_neg_Ioi (B.indicator (1 : ℝ → ℝ≥0∞))
  rw [image_exp_neg_Ioi, lintegral_indicator_one hB, h0] at hlin
  have hm_abs : Measurable (fun t : ℝ ↦ |-Real.exp (-t)|) :=
    Continuous.measurable (by fun_prop)
  have hm_ind : Measurable (fun t : ℝ ↦ B.indicator (1 : ℝ → ℝ≥0∞) (Real.exp (-t))) :=
    ((measurable_const (a := (1 : ℝ≥0∞))).indicator hB).comp hm
  have hae_zero := (lintegral_eq_zero_iff (hm_abs.ennreal_ofReal.mul hm_ind)).mp hlin.symm
  have hae_ind : ((fun t : ℝ ↦ Real.exp (-t)) ⁻¹' B).indicator (1 : ℝ → ℝ≥0∞) =ᵐ[
      volume.restrict (Set.Ioi (0 : ℝ))] 0 := by
    filter_upwards [hae_zero] with t ht
    change ENNReal.ofReal (|-Real.exp (-t)|) * B.indicator (1 : ℝ → ℝ≥0∞) (Real.exp (-t)) = 0
      at ht
    rw [mul_eq_zero] at ht
    have hexp_ne : ENNReal.ofReal (|-Real.exp (-t)|) ≠ 0 := by
      rw [abs_neg, abs_of_pos (Real.exp_pos _), ne_eq, ENNReal.ofReal_eq_zero, not_le]
      exact Real.exp_pos _
    have hval := ht.resolve_left hexp_ne
    by_cases htB : Real.exp (-t) ∈ B
    · rw [Set.indicator_of_mem htB, Pi.one_apply] at hval
      exact False.elim (one_ne_zero hval)
    · have htpre : t ∉ (fun u : ℝ ↦ Real.exp (-u)) ⁻¹' B := htB
      simp [Set.indicator_of_notMem htpre]
  rw [lintegral_congr_ae hae_ind]; simp

/-- For $\nu \in L^2((0, \infty))$ and $n \in \mathbb{N}$,
$t \mapsto \mathrm{e}^{-(n + 1/2) t} \nu(t)$ is integrable on $(0, \infty)$. -/
theorem integrableOn_Ioi_exp_neg_add_half_mul_lp
    (ν : Lp ℝ 2 (volume.restrict (Set.Ioi (0 : ℝ)))) (n : ℕ) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-(((n : ℝ) + 1 / 2) * t)) * ν t) (Set.Ioi (0 : ℝ))
      volume := by
  let c : ℝ := (n : ℝ) + 1 / 2
  have hc : 0 < 2 * c := by dsimp [c]; positivity
  have hexp_mem : MemLp (fun t : ℝ ↦ Real.exp (-(c * t))) 2
      (volume.restrict (Set.Ioi (0 : ℝ))) := by
    rw [memLp_two_iff_integrable_sq (Continuous.aestronglyMeasurable (by fun_prop))]
    refine (exp_neg_integrableOn_Ioi 0 hc).congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
    dsimp only; rw [sq, ← Real.exp_add]; congr 1; ring
  exact hexp_mem.integrable_mul (Lp.memLp ν)

/-- For $\nu \in L^2((0, \infty))$, the pulled-back energy density
$x \mapsto x^{-1} \nu(-\log x)^2$ is integrable on $[0, 1]$. -/
theorem integrableOn_Icc_inv_mul_sq_neg_log
    (ν : Lp ℝ 2 (volume.restrict (Set.Ioi (0 : ℝ)))) :
    IntegrableOn (fun x : ℝ ↦ x⁻¹ * (ν (-Real.log x)) ^ 2) (Set.Icc (0 : ℝ) 1) volume := by
  let fn : ℝ → ℝ := ν
  change IntegrableOn (fun x : ℝ ↦ x⁻¹ * (fn (-Real.log x)) ^ 2) (Set.Icc (0 : ℝ) 1) volume
  rw [integrableOn_Icc_iff_integrableOn_Ioo]
  have hν2 : IntegrableOn (fun t : ℝ ↦ (fn t) ^ 2) (Set.Ioi (0 : ℝ)) volume :=
    (Lp.memLp ν).integrable_sq
  rw [← image_neg_log_Ioo, integrableOn_image_iff_integrableOn_abs_deriv_smul
    measurableSet_Ioo hasDerivWithinAt_neg_log_Ioo injOn_neg_log_Ioo] at hν2
  exact hν2.congr_fun (fun x hx ↦ by simp [abs_of_pos (inv_pos.mpr hx.1)]) measurableSet_Ioo

/-- Isometric change-of-variables identity between $L^2((0, \infty))$ and weighted integrals on
$[0, 1]$ under $x = \mathrm{e}^{-t}$ ($t = -\log x$):
$\int_0^\infty \nu(t)^2\,\mathrm{d}t = \int_0^1 x^{-1} \nu(-\log x)^2\,\mathrm{d}x$. -/
theorem integral_Ioi_sq_eq_integral_Icc_inv_mul_sq_neg_log
    (ν : Lp ℝ 2 (volume.restrict (Set.Ioi (0 : ℝ)))) :
    ∫ t in Set.Ioi (0 : ℝ), (ν t) ^ 2 =
      ∫ x in Set.Icc (0 : ℝ) 1, x⁻¹ * (ν (-Real.log x)) ^ 2 := by
  let fn : ℝ → ℝ := ν
  change ∫ t in Set.Ioi (0 : ℝ), (fn t) ^ 2 =
    ∫ x in Set.Icc (0 : ℝ) 1, x⁻¹ * (fn (-Real.log x)) ^ 2
  rw [integral_Icc_eq_integral_Ioo, ← image_neg_log_Ioo,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
      hasDerivWithinAt_neg_log_Ioo injOn_neg_log_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ by simp [abs_of_pos (inv_pos.mpr hx.1)]

private lemma memLp_pullback_halfLine (ν : Lp ℝ 2 (volume.restrict (Set.Ioi (0 : ℝ)))) :
    MemLp (fun x : ℝ ↦ (Real.sqrt x)⁻¹ * ν (-Real.log x)) 2 unitIntervalMeasure := by
  have hmeas_Ioo : AEStronglyMeasurable (fun x : ℝ ↦ (Real.sqrt x)⁻¹ * ν (-Real.log x))
      (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    (Real.continuous_sqrt.measurable.inv.aestronglyMeasurable).mul
      ((Lp.memLp ν).aestronglyMeasurable.comp_quasiMeasurePreserving qmp_neg_log_Ioo)
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ (Real.sqrt x)⁻¹ * ν (-Real.log x))
      unitIntervalMeasure := by
    change AEStronglyMeasurable _ (volume.restrict (Set.Icc (0 : ℝ) 1))
    rwa [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
  rw [memLp_two_iff_integrable_sq hmeas]
  change IntegrableOn (fun x : ℝ ↦ ((Real.sqrt x)⁻¹ * ν (-Real.log x)) ^ 2)
    (Set.Icc (0 : ℝ) 1) volume
  rw [integrableOn_Icc_iff_integrableOn_Ioo]
  exact ((integrableOn_Icc_iff_integrableOn_Ioo).mp
    (integrableOn_Icc_inv_mul_sq_neg_log ν)).congr_fun
    (fun x hx ↦ by dsimp only; rw [mul_pow, inv_pow, Real.sq_sqrt hx.1.le]) measurableSet_Ioo

private def pullbackHalfLineToUnitInterval (ν : Lp ℝ 2 (volume.restrict (Set.Ioi (0 : ℝ)))) :
    Lp ℝ 2 unitIntervalMeasure :=
  (memLp_pullback_halfLine ν).toLp (fun x : ℝ ↦ (Real.sqrt x)⁻¹ * ν (-Real.log x))

private lemma norm_sq_pullbackHalfLineToUnitInterval
    (ν : Lp ℝ 2 (volume.restrict (Set.Ioi (0 : ℝ)))) :
    ‖pullbackHalfLineToUnitInterval ν‖ ^ 2 = ‖ν‖ ^ 2 := by
  rw [norm_sq_lp_eq_integral, norm_sq_lp_eq_integral,
    integral_Ioi_sq_eq_integral_Icc_inv_mul_sq_neg_log]
  have hae : (fun x : ℝ ↦ (pullbackHalfLineToUnitInterval ν x) ^ 2) =ᵐ[unitIntervalMeasure]
      fun x : ℝ ↦ ((Real.sqrt x)⁻¹ * ν (-Real.log x)) ^ 2 := by
    filter_upwards [MemLp.coeFn_toLp (memLp_pullback_halfLine ν)] with x hx
    change ((memLp_pullback_halfLine ν).toLp _ x) ^ 2 = _
    rw [hx]
  rw [integral_congr_ae hae]
  change ∫ x in Set.Icc (0 : ℝ) 1, ((Real.sqrt x)⁻¹ * ν (-Real.log x)) ^ 2 = _
  rw [integral_Icc_eq_integral_Ioo, integral_Icc_eq_integral_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ by
    rw [mul_pow, inv_pow, Real.sq_sqrt hx.1.le]

private lemma moment_pullbackHalfLineToUnitInterval
    (ν : Lp ℝ 2 (volume.restrict (Set.Ioi (0 : ℝ)))) (n : ℕ) :
    ∫ x in Set.Icc (0 : ℝ) 1, x ^ n * pullbackHalfLineToUnitInterval ν x =
      ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(((n : ℝ) + 1 / 2) * t)) * ν t := by
  let fn : ℝ → ℝ := ν
  have hae : (fun x : ℝ ↦ x ^ n * pullbackHalfLineToUnitInterval ν x) =ᵐ[unitIntervalMeasure]
      fun x : ℝ ↦ x ^ n * ((Real.sqrt x)⁻¹ * fn (-Real.log x)) := by
    filter_upwards [MemLp.coeFn_toLp (memLp_pullback_halfLine ν)] with x hx
    change x ^ n * (memLp_pullback_halfLine ν).toLp _ x = _
    rw [hx]
  change ∫ x, x ^ n * pullbackHalfLineToUnitInterval ν x ∂unitIntervalMeasure =
    ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(((n : ℝ) + 1 / 2) * t)) * fn t
  rw [integral_congr_ae hae]
  change ∫ x in Set.Icc (0 : ℝ) 1, x ^ n * ((Real.sqrt x)⁻¹ * fn (-Real.log x)) = _
  rw [integral_Icc_eq_integral_Ioo, ← image_exp_neg_Ioi,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      hasDerivWithinAt_exp_neg_Ioi injOn_exp_neg_Ioi]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  have hsqrt : Real.sqrt (Real.exp (-t)) = Real.exp (-(t / 2)) := by
    rw [show -t = -(t / 2) + -(t / 2) by ring, Real.exp_add, ← sq,
      Real.sqrt_sq (Real.exp_pos _).le]
  simp only [abs_neg, abs_of_pos (Real.exp_pos _), smul_eq_mul, hsqrt, ← Real.exp_neg, neg_neg,
    Real.log_exp, ← Real.exp_nat_mul]
  calc Real.exp (-t) * (Real.exp ((n : ℝ) * -t) * (Real.exp (t / 2) * fn t))
      = (Real.exp (-t) * Real.exp ((n : ℝ) * -t) * Real.exp (t / 2)) * fn t := by ring
    _ = Real.exp (-(((n : ℝ) + 1 / 2) * t)) * fn t := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 2; ring

private lemma memLp_pushforward_unitInterval (g : Lp ℝ 2 unitIntervalMeasure) :
    MemLp (fun t : ℝ ↦ Real.exp (-(t / 2)) * g (Real.exp (-t))) 2
      (volume.restrict (Set.Ioi (0 : ℝ))) := by
  have hg_meas_Ioo : AEStronglyMeasurable g (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
    have hg_meas : AEStronglyMeasurable g (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
      (Lp.memLp g).aestronglyMeasurable
    rwa [← Measure.restrict_congr_set Ioo_ae_eq_Icc] at hg_meas
  have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ Real.exp (-(t / 2)) * g (Real.exp (-t)))
      (volume.restrict (Set.Ioi (0 : ℝ))) :=
    (Continuous.aestronglyMeasurable (by fun_prop)).mul
      (hg_meas_Ioo.comp_quasiMeasurePreserving qmp_exp_neg_Ioi)
  rw [memLp_two_iff_integrable_sq hmeas]
  let fn : ℝ → ℝ := g
  have hg2 : IntegrableOn (fun x : ℝ ↦ (fn x) ^ 2) (Set.Ioo (0 : ℝ) 1) volume :=
    (integrableOn_Icc_iff_integrableOn_Ioo).mp (Lp.memLp g).integrable_sq
  rw [← image_exp_neg_Ioi, integrableOn_image_iff_integrableOn_abs_deriv_smul
    measurableSet_Ioi hasDerivWithinAt_exp_neg_Ioi injOn_exp_neg_Ioi] at hg2
  refine hg2.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
  dsimp only [fn]
  simp only [abs_neg, abs_of_pos (Real.exp_pos _), smul_eq_mul, mul_pow, sq (Real.exp _),
    ← Real.exp_add]
  congr 2; ring

private def pushforwardUnitIntervalToHalfLine (g : Lp ℝ 2 unitIntervalMeasure) :
    Lp ℝ 2 (volume.restrict (Set.Ioi (0 : ℝ))) :=
  (memLp_pushforward_unitInterval g).toLp (fun t : ℝ ↦ Real.exp (-(t / 2)) * g (Real.exp (-t)))

private lemma norm_sq_pushforwardUnitIntervalToHalfLine (g : Lp ℝ 2 unitIntervalMeasure) :
    ‖pushforwardUnitIntervalToHalfLine g‖ ^ 2 = ‖g‖ ^ 2 := by
  let fn : ℝ → ℝ := g
  rw [norm_sq_lp_eq_integral, norm_sq_lp_eq_integral]
  change ∫ t in Set.Ioi (0 : ℝ), (pushforwardUnitIntervalToHalfLine g t) ^ 2 =
    ∫ x in Set.Icc (0 : ℝ) 1, (fn x) ^ 2
  rw [integral_Icc_eq_integral_Ioo, ← image_exp_neg_Ioi,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      hasDerivWithinAt_exp_neg_Ioi injOn_exp_neg_Ioi]
  refine integral_congr_ae ?_
  filter_upwards [MemLp.coeFn_toLp (memLp_pushforward_unitInterval g)] with t ht
  change ((memLp_pushforward_unitInterval g).toLp _ t) ^ 2 = _
  rw [ht]
  simp only [fn, abs_neg, abs_of_pos (Real.exp_pos _), smul_eq_mul, mul_pow, sq (Real.exp _),
    ← Real.exp_add]
  congr 2; ring

private lemma moment_pushforwardUnitIntervalToHalfLine (g : Lp ℝ 2 unitIntervalMeasure) (n : ℕ) :
    ∫ t in Set.Ioi (0 : ℝ),
        Real.exp (-(((n : ℝ) + 1 / 2) * t)) * pushforwardUnitIntervalToHalfLine g t =
      ∫ x in Set.Icc (0 : ℝ) 1, x ^ n * g x := by
  let fn : ℝ → ℝ := g
  have hae : (fun t : ℝ ↦ Real.exp (-(((n : ℝ) + 1 / 2) * t)) *
        pushforwardUnitIntervalToHalfLine g t) =ᵐ[volume.restrict (Set.Ioi (0 : ℝ))]
      fun t : ℝ ↦ |-Real.exp (-t)| • ((fun x : ℝ ↦ x ^ n * fn x) (Real.exp (-t))) := by
    filter_upwards [MemLp.coeFn_toLp (memLp_pushforward_unitInterval g)] with t ht
    change Real.exp (-(((n : ℝ) + 1 / 2) * t)) * (memLp_pushforward_unitInterval g).toLp _ t = _
    rw [ht]
    simp only [fn, abs_neg, abs_of_pos (Real.exp_pos _), smul_eq_mul, ← Real.exp_nat_mul]
    calc Real.exp (-(((n : ℝ) + 1 / 2) * t)) * (Real.exp (-(t / 2)) * g (Real.exp (-t)))
        = (Real.exp (-(((n : ℝ) + 1 / 2) * t)) * Real.exp (-(t / 2))) * g (Real.exp (-t)) := by
          ring
      _ = (Real.exp (-t) * Real.exp ((n : ℝ) * -t)) * g (Real.exp (-t)) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 2; ring
      _ = Real.exp (-t) * (Real.exp ((n : ℝ) * -t) * g (Real.exp (-t))) := by ring
  rw [integral_congr_ae hae,
    ← integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      hasDerivWithinAt_exp_neg_Ioi injOn_exp_neg_Ioi (fun x : ℝ ↦ x ^ n * fn x),
    image_exp_neg_Ioi, ← integral_Icc_eq_integral_Ioo]

/-- Uniqueness for the shifted half-line exponential moment problem in $L^2((0, \infty))$:
two elements of $L^2((0, \infty))$ with identical moments
$\int_0^\infty \mathrm{e}^{-(n + 1/2) t} \nu(t)\,\mathrm{d}t$ for all $n \in \mathbb{N}$ are
equal. -/
theorem eq_of_halfLine_shifted_laplace_eq
    {ν₁ ν₂ : Lp ℝ 2 (volume.restrict (Set.Ioi (0 : ℝ)))}
    (h : ∀ n : ℕ, ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(((n : ℝ) + 1 / 2) * t)) * ν₁ t =
      ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(((n : ℝ) + 1 / 2) * t)) * ν₂ t) : ν₁ = ν₂ := by
  have hg_eq : pullbackHalfLineToUnitInterval ν₁ = pullbackHalfLineToUnitInterval ν₂ :=
    eq_of_unitInterval_moments_eq fun n ↦ by
      rw [moment_pullbackHalfLineToUnitInterval, moment_pullbackHalfLineToUnitInterval, h n]
  have hcoe_eq : (pullbackHalfLineToUnitInterval ν₁ : ℝ → ℝ) =ᵐ[unitIntervalMeasure]
      (pullbackHalfLineToUnitInterval ν₂ : ℝ → ℝ) := hg_eq ▸ EventuallyEq.rfl
  have hae_Icc : (fun x : ℝ ↦ (Real.sqrt x)⁻¹ * ν₁ (-Real.log x)) =ᵐ[unitIntervalMeasure]
      fun x : ℝ ↦ (Real.sqrt x)⁻¹ * ν₂ (-Real.log x) :=
    (MemLp.coeFn_toLp (memLp_pullback_halfLine ν₁)).symm.trans
      (hcoe_eq.trans (MemLp.coeFn_toLp (memLp_pullback_halfLine ν₂)))
  have hae_Ioo : (fun x : ℝ ↦ ν₁ (-Real.log x)) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)]
      fun x : ℝ ↦ ν₂ (-Real.log x) := by
    have hae' : (fun x : ℝ ↦ (Real.sqrt x)⁻¹ * ν₁ (-Real.log x)) =ᵐ[
        volume.restrict (Set.Ioo (0 : ℝ) 1)]
        fun x : ℝ ↦ (Real.sqrt x)⁻¹ * ν₂ (-Real.log x) := by
      change _ =ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)] _ at hae_Icc
      rwa [← Measure.restrict_congr_set Ioo_ae_eq_Icc] at hae_Icc
    filter_upwards [hae', ae_restrict_mem measurableSet_Ioo] with x hx hx_mem
    exact mul_left_cancel₀ (inv_ne_zero (Real.sqrt_pos.mpr hx_mem.1).ne') hx
  refine Lp.ext ?_
  filter_upwards [qmp_exp_neg_Ioi.ae_eq_comp hae_Ioo] with t ht
  simpa [Function.comp_apply, Real.log_exp] using ht

/-- Quantitative shifted half-line moment equivalence in $L^2((0, \infty))$:
there exists $\nu \in L^2((0, \infty))$ with $\lVert\nu\rVert^2 \le B$ and
$\int_0^\infty \mathrm{e}^{-(n + 1/2) t} \nu(t)\,\mathrm{d}t = m_n$ for all $n \in \mathbb{N}$ if
and only if $(k + 1) \sum_{j=0}^k \lambda_{k, j}(m)^2 \le B$ for every $k \in \mathbb{N}$. -/
theorem exists_lp_two_halfLine_moments_norm_sq_le_iff {m : ℕ → ℝ} {B : ℝ} :
    (∃ ν : Lp ℝ 2 (volume.restrict (Set.Ioi (0 : ℝ))),
      ‖ν‖ ^ 2 ≤ B ∧ ∀ n : ℕ,
        ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(((n : ℝ) + 1 / 2) * t)) * ν t = m n) ↔
      ∀ k : ℕ, ((k : ℝ) + 1) * ∑ j ∈ Finset.range (k + 1), (hausdorffLambda m k j) ^ 2 ≤ B := by
  rw [← exists_lp_two_unitInterval_moments_norm_sq_le_iff]
  refine ⟨fun ⟨ν, hνB, hνm⟩ ↦ ⟨pullbackHalfLineToUnitInterval ν, ?_, fun n ↦ ?_⟩,
    fun ⟨g, hgB, hgm⟩ ↦ ⟨pushforwardUnitIntervalToHalfLine g, ?_, fun n ↦ ?_⟩⟩
  · rwa [norm_sq_pullbackHalfLineToUnitInterval]
  · rw [moment_pullbackHalfLineToUnitInterval, hνm n]
  · rwa [norm_sq_pushforwardUnitIntervalToHalfLine]
  · rw [moment_pushforwardUnitIntervalToHalfLine, hgm n]

/-- Shifted half-line exponential equivalence for Widder's $L^2$ Hausdorff moment criterion:
there exists $L > 0$ such that $(k + 1) \sum_{j=0}^k \lambda_{k, j}(m)^2 < L$ for all
$k \in \mathbb{N}$ if and only if there exists $\nu \in L^2((0, \infty))$ satisfying
$\int_0^\infty \mathrm{e}^{-(n + 1/2) t} \nu(t)\,\mathrm{d}t = m_n$ for all $n \in \mathbb{N}$. -/
theorem hausdorff_moment_l2_halfLine_iff {m : ℕ → ℝ} :
    (∃ L > (0 : ℝ),
      ∀ k : ℕ, ((k : ℝ) + 1) * ∑ j ∈ Finset.range (k + 1), (hausdorffLambda m k j) ^ 2 < L) ↔
      ∃ ν : Lp ℝ 2 (volume.restrict (Set.Ioi (0 : ℝ))),
        ∀ n : ℕ, ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(((n : ℝ) + 1 / 2) * t)) * ν t = m n := by
  rw [hausdorff_moment_l2_unitInterval_iff]
  refine ⟨fun ⟨g, hgm⟩ ↦ ⟨pushforwardUnitIntervalToHalfLine g, fun n ↦ ?_⟩,
    fun ⟨ν, hνm⟩ ↦ ⟨pullbackHalfLineToUnitInterval ν, fun n ↦ ?_⟩⟩
  · rw [moment_pushforwardUnitIntervalToHalfLine, hgm n]
  · rw [moment_pullbackHalfLineToUnitInterval, hνm n]

/-- Unique-existence form of the shifted half-line exponential moment theorem in
$L^2((0, \infty))$. -/
theorem hausdorff_moment_l2_halfLine_existsUnique_iff {m : ℕ → ℝ} :
    (∃ L > (0 : ℝ),
      ∀ k : ℕ, ((k : ℝ) + 1) * ∑ j ∈ Finset.range (k + 1), (hausdorffLambda m k j) ^ 2 < L) ↔
      ∃! ν : Lp ℝ 2 (volume.restrict (Set.Ioi (0 : ℝ))),
        ∀ n : ℕ, ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(((n : ℝ) + 1 / 2) * t)) * ν t = m n := by
  rw [hausdorff_moment_l2_halfLine_iff]
  exact ⟨fun ⟨ν, hνm⟩ ↦ ⟨ν, hνm, fun ν' hν' ↦
    eq_of_halfLine_shifted_laplace_eq fun n ↦ (hν' n).trans (hνm n).symm⟩,
    fun ⟨ν, hνm, _⟩ ↦ ⟨ν, hνm⟩⟩

/-! ### Benchmarks and Positive / Negative Witnesses -/

/-- For the harmonic moment sequence $m_n = (n + 1)^{-1}$ (moments of $g \equiv 1$ on $[0, 1]$),
every Hausdorff weight with $j \le k$ equals $\lambda_{k, j}(m) = (k + 1)^{-1}$. -/
theorem hausdorffLambda_inv_succ {k j : ℕ} (hjk : j ≤ k) :
    hausdorffLambda (fun n ↦ 1 / ((n : ℝ) + 1)) k j = 1 / ((k : ℝ) + 1) := by
  let g : Lp ℝ 2 unitIntervalMeasure := muntzPowerLp 0 (by norm_num)
  have hgm (n : ℕ) : ∫ x in Set.Icc (0 : ℝ) 1, x ^ n * g x = 1 / ((n : ℝ) + 1) := by
    rw [← MeasureTheory.inner_muntzPowerLp_nat_eq_integral,
      inner_muntzPowerLp (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by norm_num), add_zero]
  rw [MeasureTheory.hausdorffLambda_eq_integral hgm k j]
  have hae : (fun x : ℝ ↦ (Nat.choose k j : ℝ) * x ^ j * (1 - x) ^ (k - j) * g x) =ᵐ[
      unitIntervalMeasure]
      fun x : ℝ ↦ (Nat.choose k j : ℝ) * x ^ j * (1 - x) ^ (k - j) := by
    filter_upwards [coeFn_muntzPowerLp 0 (by norm_num)] with x hx
    rw [hx, Real.rpow_zero, mul_one]
  change ∫ x, (Nat.choose k j : ℝ) * x ^ j * (1 - x) ^ (k - j) * g x ∂unitIntervalMeasure = _
  rw [integral_congr_ae hae]
  exact MeasureTheory.integral_Icc_bernsteinBasis hjk

/-- Exact unit-energy identity for $m_n = (n + 1)^{-1}$: for every $k \in \mathbb{N}$,
$(k + 1) \sum_{j=0}^k \lambda_{k, j}(m)^2 = 1$. -/
theorem sum_sq_hausdorffLambda_inv_succ (k : ℕ) :
    ((k : ℝ) + 1) * ∑ j ∈ Finset.range (k + 1),
      (hausdorffLambda (fun n ↦ 1 / ((n : ℝ) + 1)) k j) ^ 2 = 1 := by
  have hcongr : (∑ j ∈ Finset.range (k + 1),
        (hausdorffLambda (fun n ↦ 1 / ((n : ℝ) + 1)) k j) ^ 2) =
      ∑ _j ∈ Finset.range (k + 1), (1 / ((k : ℝ) + 1)) ^ 2 :=
    Finset.sum_congr rfl fun j hj ↦ by
      rw [hausdorffLambda_inv_succ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
  rw [hcongr, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
  field_simp

/-- For the constant moment sequence $m_n = 1$ (moments of the Dirac mass $\delta_1$),
$\lambda_{k, j}(1) = 1$ if $j = k$ and $0$ if $j < k$. -/
theorem hausdorffLambda_const_one {k j : ℕ} (hjk : j ≤ k) :
    hausdorffLambda (fun _ ↦ (1 : ℝ)) k j = if j = k then 1 else 0 := by
  by_cases h : j = k
  · subst h; simp
  · simp only [h, ↓reduceIte, hausdorffLambda_def]
    have hbin : (∑ l ∈ Finset.range (k - j + 1),
          (-1 : ℝ) ^ l * (Nat.choose (k - j) l : ℝ) * (1 : ℝ)) = ((-1 : ℝ) + 1) ^ (k - j) := by
      rw [add_pow]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [one_pow]; ring
    rw [hbin, neg_add_cancel, zero_pow (show k - j ≠ 0 by omega), mul_zero]

/-- Linearly growing Widder energy for the constant moment sequence $m_n = 1$:
$(k + 1) \sum_{j=0}^k \lambda_{k, j}(1)^2 = k + 1$ for every $k \in \mathbb{N}$. -/
theorem sum_sq_hausdorffLambda_const_one (k : ℕ) :
    ((k : ℝ) + 1) * ∑ j ∈ Finset.range (k + 1),
      (hausdorffLambda (fun _ ↦ (1 : ℝ)) k j) ^ 2 = (k : ℝ) + 1 := by
  have hcongr : (∑ j ∈ Finset.range (k + 1), (hausdorffLambda (fun _ ↦ (1 : ℝ)) k j) ^ 2) =
      ∑ j ∈ Finset.range (k + 1), if j = k then (1 : ℝ) else 0 :=
    Finset.sum_congr rfl fun j hj ↦ by
      rw [hausdorffLambda_const_one (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
      split_ifs <;> norm_num
  rw [hcongr, Finset.sum_ite_eq']
  simp

/-- Negative $L^2([0, 1])$ witness: no $g \in L^2([0, 1])$ has constant moments
$\int_0^1 x^n g(x)\,\mathrm{d}x = 1$ for all $n \in \mathbb{N}$. -/
theorem not_exists_lp_two_unitInterval_moments_const_one :
    ¬ ∃ g : Lp ℝ 2 unitIntervalMeasure,
      ∀ n : ℕ, ∫ x in Set.Icc (0 : ℝ) 1, x ^ n * g x = 1 := by
  rintro ⟨g, hgm⟩
  obtain ⟨k, hk⟩ := exists_nat_gt (‖g‖ ^ 2)
  have hle := hausdorffLambda_sum_sq_le_norm_sq hgm k
  rw [sum_sq_hausdorffLambda_const_one] at hle
  linarith

/-- Negative $L^2((0, \infty))$ witness: no $\nu \in L^2((0, \infty))$ satisfies
$\int_0^\infty \mathrm{e}^{-(n + 1/2) t} \nu(t)\,\mathrm{d}t = 1$ for all $n \in \mathbb{N}$. -/
theorem not_exists_lp_two_halfLine_moments_const_one :
    ¬ ∃ ν : Lp ℝ 2 (volume.restrict (Set.Ioi (0 : ℝ))),
      ∀ n : ℕ, ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(((n : ℝ) + 1 / 2) * t)) * ν t = 1 := by
  rw [← hausdorff_moment_l2_halfLine_iff, hausdorff_moment_l2_unitInterval_iff]
  exact not_exists_lp_two_unitInterval_moments_const_one

end MeasureTheory

end

end
