module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.RingTheory.Polynomial.Chebyshev

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Topology.Algebra.Polynomial

/-!
# Ultraspherical-Weighted Jackson Kernels and Sharp Moment Asymptotics

Ultraspherical-weighted Fejér–Jackson kernels on $[0, \pi]$ with weight $\sin^\mu \theta$:
$$
  \mathscr{D}_{k,s,\mu}(\theta)
    = A_{k,s,\mu}^{-1} \left(\frac{\sin(k\theta/2)}{\sin(\theta/2)}\right)^{2s},
  \qquad
  A_{k,s,\mu} = \int_0^\pi \left(\frac{\sin(k\theta/2)}{\sin(\theta/2)}\right)^{2s}
    \sin^\mu\theta\,d\theta,
$$
realized continuously on $\mathbb{R}$ via $U_{k-1}(\cos(\theta/2))^{2s}$, with exact
cosine-polynomial representation of degree $\le s(k-1)$, two-sided normalization asymptotics
$A_{k,s,\mu} \asymp k^{2s - \mu - 1}$ ($2s > \mu + 1$), and sharp two-sided moment asymptotics
$\int_0^\gamma \theta^\beta \mathscr{D}_{k,s,\mu}(\theta)\sin^\mu\theta\,d\theta \asymp k^{-\beta}$
($\mu \ge 0$, $\beta > -(\mu+1)$, $0 < \gamma \le \pi$, $2s > \max(0,\beta) + \mu + 1$).

Tail estimates on $[\delta, \pi]$, second-moment $\sin^2(\theta/2)$ asymptotics, sub-threshold
divergence ($2s \le \mu + 3$), critical logarithmic lower bounds ($2s = \beta + \mu + 1$), and
boundary counterexamples live in `PaperLib.Analysis.Approximation.Jackson.WeightedAsymptotics`.

## Main declarations

* `Real.weightedJacksonFactor`, `Real.weightedJacksonNormConst`, `Real.weightedJacksonKernel`,
  `Real.weightedJacksonFactorCosinePoly`, `Real.weightedJacksonCosinePoly`,
  `Real.natDegree_weightedJacksonCosinePoly_le`, `Real.eval_cos_weightedJacksonCosinePoly`.
* `Real.weightedJacksonNormConst_pos`, `Real.integral_weightedJacksonKernel_mul_sin_rpow`,
  `Real.integral_weightedJacksonKernel_mul_sin_pow`.
* `Real.weightedJacksonNormLowerConst`, `Real.weightedJacksonNormUpperConst`,
  `Real.le_weightedJacksonNormConst`, `Real.weightedJacksonNormConst_le`,
  `Real.exists_pos_weightedJacksonNormConst_bounds`.
* `Real.weightedJacksonMomentLowerConst`, `Real.weightedJacksonMomentUpperConst`,
  `Real.le_integral_rpow_mul_weightedJacksonKernel`,
  `Real.integral_rpow_mul_weightedJacksonKernel_le`,
  `Real.exists_pos_integral_rpow_mul_weightedJacksonKernel_bounds`,
  `Real.exists_pos_integral_rpow_mul_weightedJacksonKernel_mul_sin_pow_bounds`.
-/

public section
noncomputable section

open MeasureTheory Polynomial Set
open scoped Polynomial Real

namespace Real

/-! ### Unnormalized Fejér–Jackson factor and cosine-polynomial representation -/

/-- Unnormalized Fejér–Jackson factor $(\sin(k\theta/2)/\sin(\theta/2))^{2s}$, extended
continuously to $\mathbb{R}$ via $U_{k-1}(\cos(\theta/2))^{2s}$. -/
def weightedJacksonFactor (k s : ℕ) (θ : ℝ) : ℝ :=
  ((Polynomial.Chebyshev.U ℝ ((k : ℤ) - 1)).eval (Real.cos (θ / 2))) ^ (2 * s)

theorem weightedJacksonFactor_def (k s : ℕ) :
    weightedJacksonFactor k s = fun θ ↦
      ((Polynomial.Chebyshev.U ℝ ((k : ℤ) - 1)).eval (Real.cos (θ / 2))) ^ (2 * s) := by rfl

@[grind =] theorem weightedJacksonFactor_apply (k s : ℕ) (θ : ℝ) :
    weightedJacksonFactor k s θ =
      ((Polynomial.Chebyshev.U ℝ ((k : ℤ) - 1)).eval (Real.cos (θ / 2))) ^ (2 * s) := by rfl

@[simp, grind =] theorem weightedJacksonFactor_zero_right (k : ℕ) (θ : ℝ) :
    weightedJacksonFactor k 0 θ = 1 := by simp [weightedJacksonFactor]

@[simp, grind =] theorem weightedJacksonFactor_one_left (s : ℕ) (θ : ℝ) :
    weightedJacksonFactor 1 s θ = 1 := by simp [weightedJacksonFactor]

@[simp, grind =] theorem weightedJacksonFactor_zero_left {s : ℕ} (hs : s ≠ 0) (θ : ℝ) :
    weightedJacksonFactor 0 s θ = 0 := by
  simp [weightedJacksonFactor, zero_pow (by omega : 2 * s ≠ 0)]

@[simp, grind =] theorem weightedJacksonFactor_at_zero (k s : ℕ) :
    weightedJacksonFactor k s 0 = (k : ℝ) ^ (2 * s) := by
  simp [weightedJacksonFactor, Polynomial.Chebyshev.U_eval_one]

@[simp, grind =] theorem weightedJacksonFactor_neg (k s : ℕ) (θ : ℝ) :
    weightedJacksonFactor k s (-θ) = weightedJacksonFactor k s θ := by
  simp [weightedJacksonFactor, neg_div]

/-- Nonnegativity of `weightedJacksonFactor k s θ`. -/
theorem weightedJacksonFactor_nonneg (k s : ℕ) (θ : ℝ) : 0 ≤ weightedJacksonFactor k s θ := by
  rw [weightedJacksonFactor_apply, pow_mul]; exact pow_nonneg (sq_nonneg _) s

/-- Continuity of `weightedJacksonFactor k s` on `ℝ`. -/
@[fun_prop] theorem continuous_weightedJacksonFactor (k s : ℕ) :
    Continuous (weightedJacksonFactor k s) := by
  unfold weightedJacksonFactor
  exact ((Polynomial.Chebyshev.U ℝ ((k : ℤ) - 1)).continuous.comp
    (Real.continuous_cos.comp (continuous_id.div_const 2))).pow (2 * s)

/-- Quotient formula `weightedJacksonFactor k s θ = (sin (k * θ / 2) / sin (θ / 2)) ^ (2 * s)`. -/
theorem weightedJacksonFactor_eq_div_pow (k s : ℕ) {θ : ℝ} (hsin : Real.sin (θ / 2) ≠ 0) :
    weightedJacksonFactor k s θ = (Real.sin ((k : ℝ) * θ / 2) / Real.sin (θ / 2)) ^ (2 * s) := by
  rw [weightedJacksonFactor_apply]; congr 1
  have hU := Polynomial.Chebyshev.U_real_cos (θ := θ / 2) (n := (k : ℤ) - 1)
  rw [show ((((k : ℤ) - 1 : ℤ) : ℝ) + 1) * (θ / 2) = (k : ℝ) * θ / 2 by push_cast; ring] at hU
  exact eq_div_of_mul_eq hsin hU

/-- Pointwise bound `weightedJacksonFactor k s θ ≤ (k : ℝ) ^ (2 * s)` for all `θ : ℝ`. -/
theorem weightedJacksonFactor_le_pow (k s : ℕ) (θ : ℝ) :
    weightedJacksonFactor k s θ ≤ (k : ℝ) ^ (2 * s) := by
  have hU : ∀ m : ℕ, |((Polynomial.Chebyshev.U ℝ (m : ℤ)).eval (Real.cos (θ / 2)))| ≤
      (m : ℝ) + 1 := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      have hrec : Polynomial.Chebyshev.U ℝ ((m + 1 : ℕ) : ℤ) =
          Polynomial.X * Polynomial.Chebyshev.U ℝ (m : ℤ) +
            Polynomial.Chebyshev.T ℝ ((m + 1 : ℕ) : ℤ) := by
        simpa [Nat.cast_add, Nat.cast_one] using Polynomial.Chebyshev.U_eq_X_mul_U_add_T ℝ (m : ℤ)
      rw [hrec, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
        Polynomial.Chebyshev.T_real_cos]
      calc |Real.cos (θ / 2) * (Polynomial.Chebyshev.U ℝ (m : ℤ)).eval (Real.cos (θ / 2)) +
              Real.cos (((m + 1 : ℕ) : ℤ) * (θ / 2))|
          ≤ |Real.cos (θ / 2)| * |(Polynomial.Chebyshev.U ℝ (m : ℤ)).eval (Real.cos (θ / 2))| +
              |Real.cos (((m + 1 : ℕ) : ℤ) * (θ / 2))| :=
            (abs_add_le _ _).trans_eq (by rw [abs_mul])
        _ ≤ 1 * ((m : ℝ) + 1) + 1 := by
            gcongr; exacts [Real.abs_cos_le_one _, Real.abs_cos_le_one _]
        _ = ((m + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
  rw [weightedJacksonFactor_apply, pow_mul, pow_mul]
  apply pow_le_pow_left₀ (sq_nonneg _)
  cases k with
  | zero => simp
  | succ m =>
    rw [show ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) by omega, ← sq_abs]
    have hUm : |((Polynomial.Chebyshev.U ℝ (m : ℤ)).eval (Real.cos (θ / 2)))| ≤
        ((m + 1 : ℕ) : ℝ) := by simpa [Nat.cast_add, Nat.cast_one] using hU m
    nlinarith [abs_nonneg ((Polynomial.Chebyshev.U ℝ (m : ℤ)).eval (Real.cos (θ / 2)))]

private def evenHalfPoly (p : ℝ[X]) : ℝ[X] :=
  ∑ i ∈ Finset.range (p.natDegree / 2 + 1), Polynomial.C (p.coeff (2 * i)) * Polynomial.X ^ i

private lemma natDegree_evenHalfPoly_le (p : ℝ[X]) :
    (evenHalfPoly p).natDegree ≤ p.natDegree / 2 :=
  (Polynomial.natDegree_sum_le _ _).trans <| Finset.sup_le fun _ hi ↦
    (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))

private lemma eval_sq_evenHalfPoly_of_even {p : ℝ[X]} (hp : ∀ x : ℝ, p.eval (-x) = p.eval x)
    (x : ℝ) : (evenHalfPoly p).eval (x ^ 2) = p.eval x := by
  have eval_sum' : ∀ (s : Finset ℕ) (f : ℕ → ℝ[X]) (y : ℝ),
      (∑ i ∈ s, f i).eval y = ∑ i ∈ s, (f i).eval y := fun s f y ↦ by
    classical
    induction s using Finset.induction with
    | empty => simp | insert a s ha ih => simp [Finset.sum_insert ha, ih]
  unfold evenHalfPoly; rw [eval_sum']
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    ← pow_mul]
  have hhalf : p.eval x = (1 / 2 : ℝ) * (p.eval x + p.eval (-x)) := by rw [hp]; ring
  rw [hhalf, Polynomial.eval_eq_sum_range (p := p) x, Polynomial.eval_eq_sum_range (p := p) (-x),
    ← Finset.sum_add_distrib, Finset.mul_sum]
  have hfilt : ∑ n ∈ Finset.range (p.natDegree + 1),
        (1 / 2 : ℝ) * (p.coeff n * x ^ n + p.coeff n * (-x) ^ n) =
      ∑ n ∈ (Finset.range (p.natDegree + 1)).filter Even, p.coeff n * x ^ n := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun n _ ↦ ?_
    split_ifs with he
    · rcases he with ⟨m, rfl⟩
      rw [neg_eq_neg_one_mul, mul_pow, show (-1 : ℝ) ^ (m + m) = 1 by rw [← two_mul, pow_mul]; simp]
      ring
    · rcases Nat.not_even_iff_odd.mp he with ⟨m, rfl⟩
      rw [neg_eq_neg_one_mul, mul_pow, show (-1 : ℝ) ^ (2 * m + 1) = -1 by simp [pow_add, pow_mul]]
      ring
  rw [hfilt]
  refine Finset.sum_nbij' (fun i ↦ 2 * i) (fun n ↦ n / 2)
    (fun i hi ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by have := Finset.mem_range.mp hi; omega), ⟨i, by omega⟩⟩)
    (fun n hn ↦ Finset.mem_range.mpr
      (by have := Finset.mem_range.mp (Finset.mem_filter.mp hn).1; omega))
    (fun _ _ ↦ by omega)
    (fun _ hn ↦ by rcases (Finset.mem_filter.mp hn).2 with ⟨m, hm⟩; omega) (fun _ _ ↦ rfl)

/-- Polynomial in $\cos\theta$ of degree $\le s(k - 1)$ representing `weightedJacksonFactor`. -/
def weightedJacksonFactorCosinePoly (k s : ℕ) : ℝ[X] :=
  ((evenHalfPoly ((Polynomial.Chebyshev.U ℝ ((k : ℤ) - 1)) ^ 2)).comp
    (Polynomial.C (1 / 2 : ℝ) * (1 + Polynomial.X))) ^ s

/-- Degree bound `natDegree ≤ s * (k - 1)` for `weightedJacksonFactorCosinePoly k s`. -/
theorem natDegree_weightedJacksonFactorCosinePoly_le (k s : ℕ) :
    (weightedJacksonFactorCosinePoly k s).natDegree ≤ s * (k - 1) := by
  unfold weightedJacksonFactorCosinePoly
  refine Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left _ ?_)
  have hlin : (Polynomial.C (1 / 2 : ℝ) * (1 + Polynomial.X)).natDegree ≤ 1 :=
    Polynomial.natDegree_mul_le.trans <| by
      rw [Polynomial.natDegree_C, zero_add]
      exact (Polynomial.natDegree_add_le (1 : ℝ[X]) Polynomial.X).trans (by simp)
  have hcomp : ((evenHalfPoly ((Polynomial.Chebyshev.U ℝ ((k : ℤ) - 1)) ^ 2)).comp
      (Polynomial.C (1 / 2 : ℝ) * (1 + Polynomial.X))).natDegree ≤
      ((Polynomial.Chebyshev.U ℝ ((k : ℤ) - 1)) ^ 2).natDegree / 2 :=
    Polynomial.natDegree_comp_le.trans <|
      (Nat.mul_le_mul_left _ hlin).trans (by rw [mul_one]; exact natDegree_evenHalfPoly_le _)
  have hsq := Polynomial.natDegree_pow_le (p := Polynomial.Chebyshev.U ℝ ((k : ℤ) - 1)) (n := 2)
  have hdeg : (Polynomial.Chebyshev.U ℝ ((k : ℤ) - 1)).natDegree ≤ k - 1 := by
    cases k with
    | zero => simp
    | succ m =>
      rw [show ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) by omega, Polynomial.Chebyshev.natDegree_U_natCast]
      omega
  omega

@[simp, grind =] theorem eval_cos_weightedJacksonFactorCosinePoly (k s : ℕ) (θ : ℝ) :
    (weightedJacksonFactorCosinePoly k s).eval (Real.cos θ) = weightedJacksonFactor k s θ := by
  unfold weightedJacksonFactorCosinePoly
  rw [Polynomial.eval_pow, Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_X, weightedJacksonFactor_apply,
    pow_mul]
  congr 1
  rw [show (1 / 2 : ℝ) * (1 + Real.cos θ) = Real.cos (θ / 2) ^ 2 by
    have h := Real.cos_sq (θ / 2); rw [show 2 * (θ / 2) = θ by ring] at h; linarith]
  have heven : ∀ x : ℝ, ((Polynomial.Chebyshev.U ℝ ((k : ℤ) - 1)) ^ 2).eval (-x) =
      ((Polynomial.Chebyshev.U ℝ ((k : ℤ) - 1)) ^ 2).eval x := fun x ↦ by
    simp only [Polynomial.eval_pow]
    cases k with
    | zero => simp
    | succ m =>
      rw [show ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) by omega, Polynomial.Chebyshev.U_eval_neg, mul_pow]
      rcases Int.units_eq_one_or (m : ℤ).negOnePow with h | h <;> simp [h]
  rw [eval_sq_evenHalfPoly_of_even heven (Real.cos (θ / 2)), Polynomial.eval_pow]

/-! ### Elementary trigonometric, integrability, and tail-bound helpers -/

private lemma sin_nonneg_Icc {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) Real.pi) : 0 ≤ Real.sin θ :=
  Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2

private lemma sin_half_pos_Ioc {θ : ℝ} (hθ : θ ∈ Ioc (0 : ℝ) Real.pi) : 0 < Real.sin (θ / 2) :=
  Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.1]) (by linarith [hθ.2, Real.pi_pos])

private lemma div_pi_le_sin_half {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ Real.pi) :
    θ / Real.pi ≤ Real.sin (θ / 2) := by
  linarith [Real.mul_le_sin (x := θ / 2) (by linarith) (by linarith),
    show 2 / Real.pi * (θ / 2) = θ / Real.pi by ring]

private lemma rpow_sin_continuousOn {μ : ℝ} (hμ : 0 ≤ μ) :
    ContinuousOn (fun θ : ℝ ↦ Real.sin θ ^ μ) (Icc 0 Real.pi) :=
  (Real.continuous_rpow_const hμ).comp_continuousOn Real.continuous_sin.continuousOn

private lemma integral_subinterval_le {f : ℝ → ℝ} {a b c d : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (hcd : c ≤ d) (hint : IntervalIntegrable f volume a d) (hnn : ∀ θ ∈ Icc a d, 0 ≤ f θ) :
    ∫ θ in b..c, f θ ≤ ∫ θ in a..d, f θ := by
  have hb := mem_uIcc.mpr (Or.inl ⟨hab, hbc.trans hcd⟩)
  have hc := mem_uIcc.mpr (Or.inl ⟨hab.trans hbc, hcd⟩)
  have h1 := hint.mono_set (uIcc_subset_uIcc_left hb)
  have h2 := hint.mono_set (uIcc_subset_uIcc hb hc)
  have h3 := hint.mono_set (uIcc_subset_uIcc_right hc)
  have hsp1 := (intervalIntegral.integral_add_adjacent_intervals h1 h2).symm
  have hsp2 := (intervalIntegral.integral_add_adjacent_intervals (h1.trans h2) h3).symm
  have hnn1 : 0 ≤ ∫ θ in a..b, f θ :=
    intervalIntegral.integral_nonneg hab fun θ hθ ↦ hnn θ ⟨hθ.1, hθ.2.trans (hbc.trans hcd)⟩
  have hnn3 : 0 ≤ ∫ θ in c..d, f θ :=
    intervalIntegral.integral_nonneg hcd fun θ hθ ↦ hnn θ ⟨(hab.trans hbc).trans hθ.1, hθ.2⟩
  linarith

/-- Pointwise decay bound `weightedJacksonFactor k s θ ≤ π ^ (2 * s) * θ ^ (-2 * s)` on `(0, π]`. -/
theorem weightedJacksonFactor_le_pi_rpow (k s : ℕ) {θ : ℝ}
    (hθ₀ : 0 < θ) (hθ₁ : θ ≤ Real.pi) :
    weightedJacksonFactor k s θ ≤ Real.pi ^ (2 * s) * θ ^ (-(2 * (s : ℝ))) := by
  have hsin_pos := sin_half_pos_Ioc ⟨hθ₀, hθ₁⟩
  rw [weightedJacksonFactor_eq_div_pow k s hsin_pos.ne']
  have h1 : |Real.sin ((k : ℝ) * θ / 2) / Real.sin (θ / 2)| ≤ Real.pi / θ := by
    rw [abs_div, abs_of_pos hsin_pos, div_le_div_iff₀ hsin_pos hθ₀]
    calc |Real.sin ((k : ℝ) * θ / 2)| * θ ≤ 1 * θ := by gcongr; exact Real.abs_sin_le_one _
      _ = Real.pi * (θ / Real.pi) := by field_simp
      _ ≤ Real.pi * Real.sin (θ / 2) := by gcongr; exact div_pi_le_sin_half hθ₀.le hθ₁
  have h2 : (Real.sin ((k : ℝ) * θ / 2) / Real.sin (θ / 2)) ^ (2 * s) ≤
      (Real.pi / θ) ^ (2 * s) := by
    rw [pow_mul, pow_mul, ← sq_abs]
    exact pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀ (abs_nonneg _) h1 2) s
  refine h2.trans_eq ?_
  rw [div_pow, div_eq_mul_inv, ← Real.rpow_natCast θ (2 * s), ← Real.rpow_neg hθ₀.le]
  push_cast; rfl

/-- Interval integrability of `weightedJacksonFactor k s θ * Real.sin θ ^ μ` on
`[a, b] ⊆ [0, π]`. -/
theorem intervalIntegrable_weightedJacksonFactor_mul_sin_rpow {k s : ℕ} {μ : ℝ} (hμ : 0 ≤ μ)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ Real.pi) :
    IntervalIntegrable (fun θ ↦ weightedJacksonFactor k s θ * Real.sin θ ^ μ) volume a b := by
  refine ContinuousOn.intervalIntegrable ?_; rw [uIcc_of_le hab]
  exact (continuous_weightedJacksonFactor k s).continuousOn.mul
    ((rpow_sin_continuousOn hμ).mono (Icc_subset_Icc ha hb))

/-- Interval integrability of `θ ^ β * weightedJacksonFactor k s θ * Real.sin θ ^ μ` on `[0, γ]`
for `0 ≤ μ`, `-(μ + 1) < β`, and `0 ≤ γ ≤ π`. -/
theorem intervalIntegrable_rpow_mul_weightedJacksonFactor_mul_sin_rpow {k s : ℕ} {μ β : ℝ}
    (hμ : 0 ≤ μ) (hβ : -(μ + 1) < β) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ Real.pi) :
    IntervalIntegrable
      (fun θ ↦ θ ^ β * weightedJacksonFactor k s θ * Real.sin θ ^ μ) volume 0 γ := by
  have hint_rpow : IntervalIntegrable (fun θ : ℝ ↦ θ ^ (β + μ)) volume 0 γ :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have hmeas : AEStronglyMeasurable
      (fun θ ↦ θ ^ β * weightedJacksonFactor k s θ * Real.sin θ ^ μ)
      (volume.restrict (uIoc 0 γ)) := by
    have hcont : ContinuousOn
        (fun θ ↦ θ ^ β * weightedJacksonFactor k s θ * Real.sin θ ^ μ) (Ioo 0 γ) :=
      ((ContinuousOn.rpow_const continuousOn_id (fun x (hx : x ∈ Ioo 0 γ) ↦
        Or.inl hx.1.ne')).mul (continuous_weightedJacksonFactor k s).continuousOn).mul
        ((rpow_sin_continuousOn hμ).mono (Ioo_subset_Icc_self.trans (Icc_subset_Icc le_rfl hγ₁)))
    rw [uIoc_of_le hγ₀, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact hcont.aestronglyMeasurable measurableSet_Ioo
  rw [intervalIntegrable_iff] at hint_rpow ⊢
  refine Integrable.mono' (hint_rpow.const_mul ((k : ℝ) ^ (2 * s))) hmeas ?_; rw [uIoc_of_le hγ₀]
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
  have hsin_nn := sin_nonneg_Icc ⟨hθ.1.le, hθ.2.trans hγ₁⟩
  rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg hθ.1.le _)
    (weightedJacksonFactor_nonneg k s θ)) (Real.rpow_nonneg hsin_nn _))]
  calc θ ^ β * weightedJacksonFactor k s θ * Real.sin θ ^ μ
      ≤ θ ^ β * (k : ℝ) ^ (2 * s) * θ ^ μ := by
        have := Real.rpow_nonneg hθ.1.le β; have := Real.rpow_nonneg hsin_nn μ
        gcongr; exacts [weightedJacksonFactor_le_pow k s θ, Real.sin_le hθ.1.le]
    _ = (k : ℝ) ^ (2 * s) * θ ^ (β + μ) := by rw [Real.rpow_add hθ.1]; ring

/-! ### Normalization constant and normalized weighted Jackson kernel -/

/-- Ultraspherical normalization constant
$A_{k,s,\mu} = \int_0^\pi \bigl(\frac{\sin(k\theta/2)}{\sin(\theta/2)}\bigr)^{2s}
\sin^\mu\theta\,d\theta$. -/
def weightedJacksonNormConst (k s : ℕ) (μ : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..Real.pi, weightedJacksonFactor k s θ * Real.sin θ ^ μ

theorem weightedJacksonNormConst_def (k s : ℕ) (μ : ℝ) :
    weightedJacksonNormConst k s μ =
      ∫ θ in (0 : ℝ)..Real.pi, weightedJacksonFactor k s θ * Real.sin θ ^ μ := by rfl

/-- Normalized ultraspherical-weighted Jackson kernel
$\mathscr{D}_{k,s,\mu}(\theta) = A_{k,s,\mu}^{-1}
\bigl(\frac{\sin(k\theta/2)}{\sin(\theta/2)}\bigr)^{2s}$. -/
def weightedJacksonKernel (k s : ℕ) (μ θ : ℝ) : ℝ :=
  (weightedJacksonNormConst k s μ)⁻¹ * weightedJacksonFactor k s θ

theorem weightedJacksonKernel_def (k s : ℕ) (μ : ℝ) :
    weightedJacksonKernel k s μ =
      fun θ ↦ (weightedJacksonNormConst k s μ)⁻¹ * weightedJacksonFactor k s θ := by rfl

@[grind =] theorem weightedJacksonKernel_apply (k s : ℕ) (μ θ : ℝ) :
    weightedJacksonKernel k s μ θ =
      (weightedJacksonNormConst k s μ)⁻¹ * weightedJacksonFactor k s θ := by rfl

@[simp, grind =] theorem weightedJacksonKernel_neg (k s : ℕ) (μ θ : ℝ) :
    weightedJacksonKernel k s μ (-θ) = weightedJacksonKernel k s μ θ := by
  rw [weightedJacksonKernel_apply, weightedJacksonKernel_apply, weightedJacksonFactor_neg]

/-- Continuity of `weightedJacksonKernel k s μ` on `ℝ`. -/
@[fun_prop] theorem continuous_weightedJacksonKernel (k s : ℕ) (μ : ℝ) :
    Continuous (weightedJacksonKernel k s μ) :=
  continuous_const.mul (continuous_weightedJacksonFactor k s)

/-- Explicit polynomial in $\cos\theta$ of degree $\le s(k - 1)$ representing
`Real.weightedJacksonKernel k s μ`. -/
def weightedJacksonCosinePoly (k s : ℕ) (μ : ℝ) : ℝ[X] :=
  Polynomial.C (weightedJacksonNormConst k s μ)⁻¹ * weightedJacksonFactorCosinePoly k s

theorem weightedJacksonCosinePoly_def (k s : ℕ) (μ : ℝ) :
    weightedJacksonCosinePoly k s μ =
      Polynomial.C (weightedJacksonNormConst k s μ)⁻¹ * weightedJacksonFactorCosinePoly k s := by
  rfl

/-- Degree bound `natDegree ≤ s * (k - 1)` for `weightedJacksonCosinePoly k s μ`. -/
theorem natDegree_weightedJacksonCosinePoly_le (k s : ℕ) (μ : ℝ) :
    (weightedJacksonCosinePoly k s μ).natDegree ≤ s * (k - 1) :=
  (Polynomial.natDegree_C_mul_le _ _).trans (natDegree_weightedJacksonFactorCosinePoly_le k s)

@[simp, grind =] theorem eval_cos_weightedJacksonCosinePoly (k s : ℕ) (μ θ : ℝ) :
    (weightedJacksonCosinePoly k s μ).eval (Real.cos θ) = weightedJacksonKernel k s μ θ := by
  rw [weightedJacksonCosinePoly_def, Polynomial.eval_mul, Polynomial.eval_C,
    eval_cos_weightedJacksonFactorCosinePoly, weightedJacksonKernel_apply]

/-- Nonnegativity of `weightedJacksonNormConst k s μ`. -/
theorem weightedJacksonNormConst_nonneg (k s : ℕ) (μ : ℝ) :
    0 ≤ weightedJacksonNormConst k s μ :=
  intervalIntegral.integral_nonneg Real.pi_pos.le fun θ hθ ↦
    mul_nonneg (weightedJacksonFactor_nonneg k s θ) (Real.rpow_nonneg (sin_nonneg_Icc hθ) _)

/-- Nonnegativity of `weightedJacksonKernel k s μ θ`. -/
theorem weightedJacksonKernel_nonneg (k s : ℕ) (μ θ : ℝ) :
    0 ≤ weightedJacksonKernel k s μ θ :=
  mul_nonneg (inv_nonneg.mpr (weightedJacksonNormConst_nonneg k s μ))
    (weightedJacksonFactor_nonneg k s θ)

/-- Factoring the normalization constant out of a weighted `weightedJacksonKernel` integral. -/
theorem integral_mul_weightedJacksonKernel_mul_sin_rpow (k s : ℕ) (μ a b : ℝ) (w : ℝ → ℝ) :
    (∫ θ in a..b, w θ * weightedJacksonKernel k s μ θ * Real.sin θ ^ μ) =
      (weightedJacksonNormConst k s μ)⁻¹ *
        ∫ θ in a..b, w θ * weightedJacksonFactor k s θ * Real.sin θ ^ μ := by
  rw [← intervalIntegral.integral_const_mul]; congr 1; ext θ
  simp only [weightedJacksonKernel_apply]; ring

/-- Factoring the normalization constant out of an unweighted `weightedJacksonKernel` integral. -/
theorem integral_weightedJacksonKernel_mul_sin_rpow_eq_inv_mul (k s : ℕ) (μ a b : ℝ) :
    (∫ θ in a..b, weightedJacksonKernel k s μ θ * Real.sin θ ^ μ) =
      (weightedJacksonNormConst k s μ)⁻¹ *
        ∫ θ in a..b, weightedJacksonFactor k s θ * Real.sin θ ^ μ := by
  simpa [one_mul] using integral_mul_weightedJacksonKernel_mul_sin_rpow k s μ a b (fun _ ↦ 1)

/-! ### Sharp two-sided unnormalized moment and normalization-constant asymptotics -/

/-- Lower bound on the unnormalized $\beta$-moment of `weightedJacksonFactor` on $[0, \gamma]$
for `1 ≤ k`, `0 ≤ μ`, `-(μ + 1) < β`, and `0 < γ ≤ π`. -/
theorem le_integral_rpow_mul_weightedJacksonFactor {k s : ℕ} (hk : 1 ≤ k) {μ β γ : ℝ}
    (hμ : 0 ≤ μ) (hβ : -(μ + 1) < β) (hγ₀ : 0 < γ) (hγ₁ : γ ≤ Real.pi) :
    ((2 / Real.pi) ^ (2 * (s : ℝ) + μ) * (min (γ / 2) (Real.pi / 2)) ^ (β + μ + 1) /
        (β + μ + 1)) * (k : ℝ) ^ (2 * (s : ℝ) - β - μ - 1) ≤
      ∫ θ in (0 : ℝ)..γ, θ ^ β * weightedJacksonFactor k s θ * Real.sin θ ^ μ := by
  set a : ℝ := min (γ / 2) (Real.pi / 2)
  have ha_pos : 0 < a := lt_min (half_pos hγ₀) (half_pos Real.pi_pos)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  set t : ℝ := a / (k : ℝ)
  have ht_pos : 0 < t := div_pos ha_pos hk_pos
  have ht_le_a : t ≤ a :=
    (div_le_div_of_nonneg_left ha_pos.le zero_lt_one (Nat.one_le_cast.mpr hk)).trans_eq (div_one _)
  have ht_le_γ : t ≤ γ := ht_le_a.trans ((min_le_left _ _).trans (by linarith))
  have ht_le_pi2 : t ≤ Real.pi / 2 := ht_le_a.trans (min_le_right _ _)
  have hint_full :=
    intervalIntegrable_rpow_mul_weightedJacksonFactor_mul_sin_rpow (k := k) (s := s)
      hμ hβ hγ₀.le hγ₁
  have hsub := integral_subinterval_le le_rfl ht_pos.le ht_le_γ hint_full fun θ hθ ↦
    mul_nonneg (mul_nonneg (Real.rpow_nonneg hθ.1 _) (weightedJacksonFactor_nonneg k s θ))
      (Real.rpow_nonneg (sin_nonneg_Icc ⟨hθ.1, hθ.2.trans hγ₁⟩) _)
  have hmono : ∫ θ in (0 : ℝ)..t,
        ((2 / Real.pi) ^ (2 * (s : ℝ) + μ) * (k : ℝ) ^ (2 * s)) * θ ^ (β + μ) ≤
      ∫ θ in (0 : ℝ)..t, θ ^ β * weightedJacksonFactor k s θ * Real.sin θ ^ μ := by
    refine intervalIntegral.integral_mono_on_of_le_Ioo ht_pos.le
      ((intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul _)
      (hint_full.mono_set (uIcc_subset_uIcc_left (mem_uIcc.mpr (Or.inl ⟨ht_pos.le, ht_le_γ⟩))))
      fun θ hθ ↦ ?_
    have hθ_pos : 0 < θ := hθ.1
    have hsin_half_pos := sin_half_pos_Ioc ⟨hθ_pos, by linarith [Real.pi_pos, hθ.2, ht_le_pi2]⟩
    have hkθ_le : (k : ℝ) * θ / 2 ≤ Real.pi / 2 := by
      have := (mul_le_mul_of_nonneg_left hθ.2.le hk_pos.le).trans_eq (mul_div_cancel₀ a hk_pos.ne')
      linarith [min_le_right (γ / 2) (Real.pi / 2)]
    have hfac_ge : (2 / Real.pi) ^ (2 * s) * (k : ℝ) ^ (2 * s) ≤ weightedJacksonFactor k s θ := by
      rw [weightedJacksonFactor_eq_div_pow k s hsin_half_pos.ne', ← mul_pow]
      refine pow_le_pow_left₀ (by positivity) ((le_div_iff₀ hsin_half_pos).mpr ?_) (2 * s)
      calc 2 / Real.pi * (k : ℝ) * Real.sin (θ / 2) ≤ 2 / Real.pi * (k : ℝ) * (θ / 2) := by
            gcongr; exact Real.sin_le (by linarith)
        _ = 2 / Real.pi * ((k : ℝ) * θ / 2) := by ring
        _ ≤ Real.sin ((k : ℝ) * θ / 2) := Real.mul_le_sin (by positivity) hkθ_le
    have hsin_ge : (2 / Real.pi) ^ μ * θ ^ μ ≤ Real.sin θ ^ μ := by
      rw [← Real.mul_rpow (by positivity) hθ_pos.le]
      exact Real.rpow_le_rpow (by positivity)
        (Real.mul_le_sin hθ_pos.le (hθ.2.le.trans ht_le_pi2)) hμ
    have hfac_rpow : (2 / Real.pi) ^ (2 * (s : ℝ) + μ) =
        (2 / Real.pi) ^ (2 * s) * (2 / Real.pi) ^ μ := by
      rw [Real.rpow_add (by positivity), show (2 * (s : ℝ)) = ((2 * s : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_natCast]
    have := Real.rpow_nonneg hθ_pos.le β; have := weightedJacksonFactor_nonneg k s θ
    have : 0 ≤ (2 / Real.pi) ^ μ * θ ^ μ := by positivity
    calc ((2 / Real.pi) ^ (2 * (s : ℝ) + μ) * (k : ℝ) ^ (2 * s)) * θ ^ (β + μ)
        = θ ^ β * ((2 / Real.pi) ^ (2 * s) * (k : ℝ) ^ (2 * s)) *
            ((2 / Real.pi) ^ μ * θ ^ μ) := by rw [hfac_rpow, Real.rpow_add hθ_pos]; ring
      _ ≤ θ ^ β * weightedJacksonFactor k s θ * Real.sin θ ^ μ := by gcongr
  rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith : (-1 : ℝ) < β + μ)),
    Real.zero_rpow (by linarith : β + μ + 1 ≠ 0), sub_zero,
    Real.div_rpow ha_pos.le hk_pos.le _] at hmono
  have hk_pow : (k : ℝ) ^ (2 * s) / (k : ℝ) ^ (β + μ + 1) =
      (k : ℝ) ^ (2 * (s : ℝ) - β - μ - 1) := by
    rw [← Real.rpow_natCast (k : ℝ) (2 * s), ← Real.rpow_sub hk_pos]; congr 1; push_cast; ring
  have heq : (2 / Real.pi) ^ (2 * (s : ℝ) + μ) * (k : ℝ) ^ (2 * s) *
      (a ^ (β + μ + 1) / (k : ℝ) ^ (β + μ + 1) / (β + μ + 1)) =
      ((2 / Real.pi) ^ (2 * (s : ℝ) + μ) * a ^ (β + μ + 1) / (β + μ + 1)) *
        (k : ℝ) ^ (2 * (s : ℝ) - β - μ - 1) := by rw [← hk_pow]; ring
  linarith

/-- Strict positivity of `weightedJacksonNormConst k s μ` for `1 ≤ k` and `0 ≤ μ`. -/
theorem weightedJacksonNormConst_pos {k : ℕ} (hk : 1 ≤ k) (s : ℕ) {μ : ℝ} (hμ : 0 ≤ μ) :
    0 < weightedJacksonNormConst k s μ := by
  have h := le_integral_rpow_mul_weightedJacksonFactor (k := k) (s := s) hk hμ (β := 0)
    (by linarith) Real.pi_pos le_rfl
  simp only [Real.rpow_zero, one_mul, zero_add, min_self, sub_zero] at h
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hpos : 0 < (2 / Real.pi) ^ (2 * (s : ℝ) + μ) * (Real.pi / 2) ^ (μ + 1) / (μ + 1) *
      (k : ℝ) ^ (2 * (s : ℝ) - μ - 1) := by positivity
  exact lt_of_lt_of_le hpos (by simpa [weightedJacksonNormConst_def] using h)

/-- Unit-mass normalization of `weightedJacksonKernel k s μ` against `Real.sin θ ^ μ`. -/
theorem integral_weightedJacksonKernel_mul_sin_rpow {k : ℕ} (hk : 1 ≤ k) (s : ℕ) {μ : ℝ}
    (hμ : 0 ≤ μ) :
    ∫ θ in (0 : ℝ)..Real.pi, weightedJacksonKernel k s μ θ * Real.sin θ ^ μ = 1 := by
  rw [integral_weightedJacksonKernel_mul_sin_rpow_eq_inv_mul, ← weightedJacksonNormConst_def,
    inv_mul_cancel₀ (weightedJacksonNormConst_pos hk s hμ).ne']

/-- Natural-power specialization of unit-mass normalization against `Real.sin θ ^ m`. -/
theorem integral_weightedJacksonKernel_mul_sin_pow {k : ℕ} (hk : 1 ≤ k) (s m : ℕ) :
    ∫ θ in (0 : ℝ)..Real.pi, weightedJacksonKernel k s (m : ℝ) θ * Real.sin θ ^ m = 1 := by
  simpa [Real.rpow_natCast] using
    integral_weightedJacksonKernel_mul_sin_rpow hk s (Nat.cast_nonneg m)

/-- Upper bound on the unnormalized $\beta$-moment of `weightedJacksonFactor` on $[0, \gamma]$
for `1 ≤ k`, `0 ≤ μ`, `-(μ + 1) < β`, `β + μ + 1 < 2 * s`, and `0 < γ ≤ π`. -/
theorem integral_rpow_mul_weightedJacksonFactor_le {k s : ℕ} (hk : 1 ≤ k) {μ β γ : ℝ}
    (hμ : 0 ≤ μ) (hβ : -(μ + 1) < β) (hs : β + μ + 1 < 2 * (s : ℝ))
    (hγ₀ : 0 < γ) (hγ₁ : γ ≤ Real.pi) :
    ∫ θ in (0 : ℝ)..γ, θ ^ β * weightedJacksonFactor k s θ * Real.sin θ ^ μ ≤
      (1 / (β + μ + 1) + Real.pi ^ (2 * s) / (2 * (s : ℝ) - β - μ - 1)) *
        (k : ℝ) ^ (2 * (s : ℝ) - β - μ - 1) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hint_full :=
    intervalIntegrable_rpow_mul_weightedJacksonFactor_mul_sin_rpow (k := k) (s := s)
      hμ hβ hγ₀.le hγ₁
  set c : ℝ := min γ (1 / (k : ℝ))
  have hc_pos : 0 < c := lt_min hγ₀ (one_div_pos.mpr hk_pos)
  have hc_le_γ : c ≤ γ := min_le_left _ _
  have hint₁ := hint_full.mono_set
    (uIcc_subset_uIcc_left (mem_uIcc.mpr (Or.inl ⟨hc_pos.le, hc_le_γ⟩)))
  have hint₂ := hint_full.mono_set
    (uIcc_subset_uIcc_right (mem_uIcc.mpr (Or.inl ⟨hc_pos.le, hc_le_γ⟩)))
  rw [(intervalIntegral.integral_add_adjacent_intervals hint₁ hint₂).symm]
  have hpart1 : ∫ θ in (0 : ℝ)..c, θ ^ β * weightedJacksonFactor k s θ * Real.sin θ ^ μ ≤
      (1 / (β + μ + 1)) * (k : ℝ) ^ (2 * (s : ℝ) - β - μ - 1) := by
    have hle1 : ∫ θ in (0 : ℝ)..c, θ ^ β * weightedJacksonFactor k s θ * Real.sin θ ^ μ ≤
        ∫ θ in (0 : ℝ)..c, (k : ℝ) ^ (2 * s) * θ ^ (β + μ) := by
      refine intervalIntegral.integral_mono_on_of_le_Ioo hc_pos.le hint₁
        ((intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul _) fun θ hθ ↦ ?_
      have hsin_nn := sin_nonneg_Icc ⟨hθ.1.le, (hθ.2.le.trans hc_le_γ).trans hγ₁⟩
      have := Real.rpow_nonneg hθ.1.le β; have := Real.rpow_nonneg hsin_nn μ
      calc θ ^ β * weightedJacksonFactor k s θ * Real.sin θ ^ μ
          ≤ θ ^ β * (k : ℝ) ^ (2 * s) * θ ^ μ := by
            gcongr; exacts [weightedJacksonFactor_le_pow k s θ, Real.sin_le hθ.1.le]
        _ = (k : ℝ) ^ (2 * s) * θ ^ (β + μ) := by rw [Real.rpow_add hθ.1]; ring
    refine hle1.trans ?_
    rw [intervalIntegral.integral_const_mul,
      integral_rpow (Or.inl (by linarith : (-1 : ℝ) < β + μ)),
      Real.zero_rpow (by linarith : β + μ + 1 ≠ 0), sub_zero]
    have hβμ1 : 0 < β + μ + 1 := by linarith
    have hc_pow := Real.rpow_le_rpow hc_pos.le (min_le_right γ (1 / (k : ℝ))) hβμ1.le
    have hk_comb : (k : ℝ) ^ (2 * s) * (1 / (k : ℝ)) ^ (β + μ + 1) =
        (k : ℝ) ^ (2 * (s : ℝ) - β - μ - 1) := by
      rw [one_div, Real.inv_rpow hk_pos.le, ← Real.rpow_natCast (k : ℝ) (2 * s),
        ← Real.rpow_neg hk_pos.le, ← Real.rpow_add hk_pos]; congr 1; push_cast; ring
    calc (k : ℝ) ^ (2 * s) * (c ^ (β + μ + 1) / (β + μ + 1))
        ≤ (k : ℝ) ^ (2 * s) * ((1 / (k : ℝ)) ^ (β + μ + 1) / (β + μ + 1)) := by gcongr
      _ = (1 / (β + μ + 1)) * (k : ℝ) ^ (2 * (s : ℝ) - β - μ - 1) := by rw [← hk_comb]; ring
  have hpart2 : ∫ θ in c..γ, θ ^ β * weightedJacksonFactor k s θ * Real.sin θ ^ μ ≤
      (Real.pi ^ (2 * s) / (2 * (s : ℝ) - β - μ - 1)) * (k : ℝ) ^ (2 * (s : ℝ) - β - μ - 1) := by
    by_cases hγ_le : γ ≤ 1 / (k : ℝ)
    · rw [show c = γ from min_eq_left hγ_le, intervalIntegral.integral_same]
      have : 0 < 2 * (s : ℝ) - β - μ - 1 := by linarith
      positivity
    · push Not at hγ_le
      have hc_eq : c = 1 / (k : ℝ) := min_eq_right hγ_le.le
      have h0_notin : (0 : ℝ) ∉ uIcc c γ := by rw [uIcc_of_le hc_le_γ, mem_Icc]; intro h; linarith
      have hdom : IntervalIntegrable
          (fun θ : ℝ ↦ Real.pi ^ (2 * s) * θ ^ (β + μ - 2 * (s : ℝ))) volume c γ := by
        refine (ContinuousOn.intervalIntegrable ?_).const_mul _; rw [uIcc_of_le hc_le_γ]
        exact ContinuousOn.rpow_const continuousOn_id
          (fun x (hx : x ∈ Icc c γ) ↦ Or.inl (lt_of_lt_of_le hc_pos hx.1).ne')
      have hle2 : ∫ θ in c..γ, θ ^ β * weightedJacksonFactor k s θ * Real.sin θ ^ μ ≤
          ∫ θ in c..γ, Real.pi ^ (2 * s) * θ ^ (β + μ - 2 * (s : ℝ)) := by
        refine intervalIntegral.integral_mono_on hc_le_γ hint₂ hdom fun θ hθ ↦ ?_
        have hθ₀ : 0 < θ := lt_of_lt_of_le hc_pos hθ.1
        have hθ₁ : θ ≤ Real.pi := hθ.2.trans hγ₁
        have hsin_nn := sin_nonneg_Icc ⟨hθ₀.le, hθ₁⟩
        have := Real.rpow_nonneg hθ₀.le β; have := Real.rpow_nonneg hsin_nn μ
        calc θ ^ β * weightedJacksonFactor k s θ * Real.sin θ ^ μ
            ≤ θ ^ β * (Real.pi ^ (2 * s) * θ ^ (-(2 * (s : ℝ)))) * θ ^ μ := by
              gcongr; exacts [weightedJacksonFactor_le_pi_rpow k s hθ₀ hθ₁, Real.sin_le hθ₀.le]
          _ = Real.pi ^ (2 * s) * (θ ^ β * θ ^ μ * θ ^ (-(2 * (s : ℝ)))) := by ring
          _ = Real.pi ^ (2 * s) * θ ^ (β + μ - 2 * (s : ℝ)) := by
              rw [← Real.rpow_add hθ₀, ← Real.rpow_add hθ₀, sub_eq_add_neg]
      refine hle2.trans ?_
      rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inr ⟨by linarith, h0_notin⟩)]
      set α : ℝ := 2 * (s : ℝ) - β - μ - 1
      have hα_pos : 0 < α := by simp only [α]; linarith
      rw [show β + μ - 2 * (s : ℝ) + 1 = -α by simp only [α]; ring,
        show (γ ^ (-α) - c ^ (-α)) / (-α) = (c ^ (-α) - γ ^ (-α)) / α by
          field_simp [hα_pos.ne']; ring]
      have hc_pow : c ^ (-α) = (k : ℝ) ^ α := by
        rw [hc_eq, one_div, Real.inv_rpow hk_pos.le, ← Real.rpow_neg hk_pos.le, neg_neg]
      calc Real.pi ^ (2 * s) * ((c ^ (-α) - γ ^ (-α)) / α)
          ≤ Real.pi ^ (2 * s) * (c ^ (-α) / α) := by gcongr; linarith [Real.rpow_nonneg hγ₀.le (-α)]
        _ = (Real.pi ^ (2 * s) / α) * (k : ℝ) ^ α := by rw [hc_pow]; ring
  linarith

/-- Explicit positive lower constant for `Real.weightedJacksonNormConst k s μ`. -/
def weightedJacksonNormLowerConst (s : ℕ) (μ : ℝ) : ℝ :=
  (2 / Real.pi) ^ (2 * (s : ℝ) + μ) * (Real.pi / 2) ^ (μ + 1) / (μ + 1)

theorem weightedJacksonNormLowerConst_def (s : ℕ) (μ : ℝ) :
    weightedJacksonNormLowerConst s μ =
      (2 / Real.pi) ^ (2 * (s : ℝ) + μ) * (Real.pi / 2) ^ (μ + 1) / (μ + 1) := by rfl

/-- Positivity of `weightedJacksonNormLowerConst s μ` for `0 ≤ μ`. -/
theorem weightedJacksonNormLowerConst_pos (s : ℕ) {μ : ℝ} (hμ : 0 ≤ μ) :
    0 < weightedJacksonNormLowerConst s μ := by rw [weightedJacksonNormLowerConst_def]; positivity

/-- Explicit positive upper constant for `Real.weightedJacksonNormConst k s μ`. -/
def weightedJacksonNormUpperConst (s : ℕ) (μ : ℝ) : ℝ :=
  1 / (μ + 1) + Real.pi ^ (2 * s) / (2 * (s : ℝ) - μ - 1)

theorem weightedJacksonNormUpperConst_def (s : ℕ) (μ : ℝ) :
    weightedJacksonNormUpperConst s μ =
      1 / (μ + 1) + Real.pi ^ (2 * s) / (2 * (s : ℝ) - μ - 1) := by rfl

/-- Positivity of `weightedJacksonNormUpperConst s μ` for `0 ≤ μ` and `μ + 1 < 2 * s`. -/
theorem weightedJacksonNormUpperConst_pos (s : ℕ) {μ : ℝ} (hμ : 0 ≤ μ)
    (hs : μ + 1 < 2 * (s : ℝ)) : 0 < weightedJacksonNormUpperConst s μ := by
  rw [weightedJacksonNormUpperConst_def]
  have : 0 < 2 * (s : ℝ) - μ - 1 := by linarith
  positivity

/-- Lower bound $A_{k,s,\mu} \ge c_{s,\mu} k^{2s - \mu - 1}$ for `1 ≤ k` and `0 ≤ μ`. -/
theorem le_weightedJacksonNormConst {k : ℕ} (hk : 1 ≤ k) (s : ℕ) {μ : ℝ} (hμ : 0 ≤ μ) :
    weightedJacksonNormLowerConst s μ * (k : ℝ) ^ (2 * (s : ℝ) - μ - 1) ≤
      weightedJacksonNormConst k s μ := by
  simpa [weightedJacksonNormConst_def, weightedJacksonNormLowerConst_def] using
    le_integral_rpow_mul_weightedJacksonFactor (k := k) (s := s) hk hμ (β := 0)
      (by linarith) Real.pi_pos le_rfl

/-- Upper bound $A_{k,s,\mu} \le C_{s,\mu} k^{2s - \mu - 1}$ for `1 ≤ k`, `0 ≤ μ`,
`μ + 1 < 2 * s`. -/
theorem weightedJacksonNormConst_le {k : ℕ} (hk : 1 ≤ k) (s : ℕ) {μ : ℝ} (hμ : 0 ≤ μ)
    (hs : μ + 1 < 2 * (s : ℝ)) :
    weightedJacksonNormConst k s μ ≤
      weightedJacksonNormUpperConst s μ * (k : ℝ) ^ (2 * (s : ℝ) - μ - 1) := by
  simpa [weightedJacksonNormConst_def, weightedJacksonNormUpperConst_def] using
    integral_rpow_mul_weightedJacksonFactor_le (k := k) (s := s) hk hμ (β := 0)
      (by linarith) (by linarith) Real.pi_pos le_rfl

/-- Two-sided asymptotics $A_{k,s,\mu} \asymp k^{2s - \mu - 1}$ for `0 ≤ μ` and `μ + 1 < 2 * s`. -/
theorem exists_pos_weightedJacksonNormConst_bounds (s : ℕ) {μ : ℝ} (hμ : 0 ≤ μ)
    (hs : μ + 1 < 2 * (s : ℝ)) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ k : ℕ, 1 ≤ k →
      c₁ * (k : ℝ) ^ (2 * (s : ℝ) - μ - 1) ≤ weightedJacksonNormConst k s μ ∧
        weightedJacksonNormConst k s μ ≤ c₂ * (k : ℝ) ^ (2 * (s : ℝ) - μ - 1) :=
  ⟨weightedJacksonNormLowerConst s μ, weightedJacksonNormLowerConst_pos s hμ,
    weightedJacksonNormUpperConst s μ, weightedJacksonNormUpperConst_pos s hμ hs,
    fun _ hk ↦ ⟨le_weightedJacksonNormConst hk s hμ, weightedJacksonNormConst_le hk s hμ hs⟩⟩

/-! ### Sharp two-sided moment asymptotics -/

/-- Explicit positive lower constant for the normalized $\beta$-moment on $[0, \gamma]$. -/
def weightedJacksonMomentLowerConst (s : ℕ) (μ β γ : ℝ) : ℝ :=
  ((2 / Real.pi) ^ (2 * (s : ℝ) + μ) * (min (γ / 2) (Real.pi / 2)) ^ (β + μ + 1) / (β + μ + 1)) /
    weightedJacksonNormUpperConst s μ

theorem weightedJacksonMomentLowerConst_def (s : ℕ) (μ β γ : ℝ) :
    weightedJacksonMomentLowerConst s μ β γ =
      ((2 / Real.pi) ^ (2 * (s : ℝ) + μ) * (min (γ / 2) (Real.pi / 2)) ^ (β + μ + 1) /
        (β + μ + 1)) / weightedJacksonNormUpperConst s μ := by rfl

/-- Positivity of `weightedJacksonMomentLowerConst s μ β γ`. -/
theorem weightedJacksonMomentLowerConst_pos (s : ℕ) {μ β γ : ℝ} (hμ : 0 ≤ μ)
    (hβ : -(μ + 1) < β) (hs : μ + 1 < 2 * (s : ℝ)) (hγ₀ : 0 < γ) :
    0 < weightedJacksonMomentLowerConst s μ β γ := by
  rw [weightedJacksonMomentLowerConst_def]
  have := lt_min (half_pos hγ₀) (half_pos Real.pi_pos)
  have := weightedJacksonNormUpperConst_pos s hμ hs
  have : 0 < β + μ + 1 := by linarith
  positivity

/-- Explicit positive upper constant for the normalized $\beta$-moment on $[0, \gamma]$. -/
def weightedJacksonMomentUpperConst (s : ℕ) (μ β : ℝ) : ℝ :=
  (1 / (β + μ + 1) + Real.pi ^ (2 * s) / (2 * (s : ℝ) - β - μ - 1)) /
    weightedJacksonNormLowerConst s μ

theorem weightedJacksonMomentUpperConst_def (s : ℕ) (μ β : ℝ) :
    weightedJacksonMomentUpperConst s μ β =
      (1 / (β + μ + 1) + Real.pi ^ (2 * s) / (2 * (s : ℝ) - β - μ - 1)) /
        weightedJacksonNormLowerConst s μ := by rfl

/-- Positivity of `weightedJacksonMomentUpperConst s μ β`. -/
theorem weightedJacksonMomentUpperConst_pos (s : ℕ) {μ β : ℝ} (hμ : 0 ≤ μ)
    (hβ : -(μ + 1) < β) (hs : β + μ + 1 < 2 * (s : ℝ)) :
    0 < weightedJacksonMomentUpperConst s μ β := by
  rw [weightedJacksonMomentUpperConst_def]
  have := weightedJacksonNormLowerConst_pos s hμ
  have : 0 < β + μ + 1 := by linarith
  have : 0 < 2 * (s : ℝ) - β - μ - 1 := by linarith
  positivity

private lemma div_normUpper_mul_rpow_le_inv_normConst_mul {k s : ℕ} (hk : 1 ≤ k) {μ β c I : ℝ}
    (hμ : 0 ≤ μ) (hs : μ + 1 < 2 * (s : ℝ)) (hc : 0 ≤ c)
    (hI : c * (k : ℝ) ^ (2 * (s : ℝ) - β - μ - 1) ≤ I) :
    (c / weightedJacksonNormUpperConst s μ) * (k : ℝ) ^ (-β) ≤
      (weightedJacksonNormConst k s μ)⁻¹ * I := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hU_pos := weightedJacksonNormUpperConst_pos s hμ hs
  rw [le_inv_mul_iff₀ (weightedJacksonNormConst_pos hk s hμ)]
  have hA_le := weightedJacksonNormConst_le hk s hμ hs
  have hrhs_nn : 0 ≤ c / weightedJacksonNormUpperConst s μ * (k : ℝ) ^ (-β) := by positivity
  calc weightedJacksonNormConst k s μ * (c / weightedJacksonNormUpperConst s μ * (k : ℝ) ^ (-β))
      ≤ (weightedJacksonNormUpperConst s μ * (k : ℝ) ^ (2 * (s : ℝ) - μ - 1)) *
          (c / weightedJacksonNormUpperConst s μ * (k : ℝ) ^ (-β)) := by gcongr
    _ = c * ((k : ℝ) ^ (2 * (s : ℝ) - μ - 1) * (k : ℝ) ^ (-β)) := by field_simp [hU_pos.ne']
    _ = c * (k : ℝ) ^ (2 * (s : ℝ) - β - μ - 1) := by
        rw [← Real.rpow_add hk_pos]; congr 2; ring
    _ ≤ I := hI

private lemma inv_normConst_mul_le_div_normLower_mul_rpow {k s : ℕ} (hk : 1 ≤ k) {μ β C I : ℝ}
    (hμ : 0 ≤ μ) (hC : 0 ≤ C) (hI : I ≤ C * (k : ℝ) ^ (2 * (s : ℝ) - β - μ - 1)) :
    (weightedJacksonNormConst k s μ)⁻¹ * I ≤
      (C / weightedJacksonNormLowerConst s μ) * (k : ℝ) ^ (-β) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hL_pos := weightedJacksonNormLowerConst_pos s hμ
  rw [inv_mul_le_iff₀ (weightedJacksonNormConst_pos hk s hμ)]
  have hA_ge := le_weightedJacksonNormConst hk s hμ
  have hrhs_nn : 0 ≤ C / weightedJacksonNormLowerConst s μ * (k : ℝ) ^ (-β) := by positivity
  calc I ≤ C * (k : ℝ) ^ (2 * (s : ℝ) - β - μ - 1) := hI
    _ = C * ((k : ℝ) ^ (2 * (s : ℝ) - μ - 1) * (k : ℝ) ^ (-β)) := by
        rw [← Real.rpow_add hk_pos]; congr 2; ring
    _ = (weightedJacksonNormLowerConst s μ * (k : ℝ) ^ (2 * (s : ℝ) - μ - 1)) *
          (C / weightedJacksonNormLowerConst s μ * (k : ℝ) ^ (-β)) := by field_simp [hL_pos.ne']
    _ ≤ weightedJacksonNormConst k s μ *
          (C / weightedJacksonNormLowerConst s μ * (k : ℝ) ^ (-β)) := by gcongr

/-- Sharp lower bound on the normalized $\beta$-moment for `0 ≤ μ`, `-(μ + 1) < β`,
`μ + 1 < 2 * s`, `0 < γ ≤ π`, and `1 ≤ k`. -/
theorem le_integral_rpow_mul_weightedJacksonKernel {k : ℕ} (hk : 1 ≤ k) (s : ℕ) {μ β γ : ℝ}
    (hμ : 0 ≤ μ) (hβ : -(μ + 1) < β) (hs : μ + 1 < 2 * (s : ℝ))
    (hγ₀ : 0 < γ) (hγ₁ : γ ≤ Real.pi) :
    weightedJacksonMomentLowerConst s μ β γ * (k : ℝ) ^ (-β) ≤
      ∫ θ in (0 : ℝ)..γ, θ ^ β * weightedJacksonKernel k s μ θ * Real.sin θ ^ μ := by
  rw [integral_mul_weightedJacksonKernel_mul_sin_rpow, weightedJacksonMomentLowerConst_def]
  have := lt_min (half_pos hγ₀) (half_pos Real.pi_pos)
  have : 0 < β + μ + 1 := by linarith
  exact div_normUpper_mul_rpow_le_inv_normConst_mul hk hμ hs (by positivity)
    (le_integral_rpow_mul_weightedJacksonFactor hk hμ hβ hγ₀ hγ₁)

/-- Sharp upper bound on the normalized $\beta$-moment for `0 ≤ μ`, `-(μ + 1) < β`,
`β + μ + 1 < 2 * s`, `0 < γ ≤ π`, and `1 ≤ k`. -/
theorem integral_rpow_mul_weightedJacksonKernel_le {k : ℕ} (hk : 1 ≤ k) (s : ℕ) {μ β γ : ℝ}
    (hμ : 0 ≤ μ) (hβ : -(μ + 1) < β) (hs : β + μ + 1 < 2 * (s : ℝ))
    (hγ₀ : 0 < γ) (hγ₁ : γ ≤ Real.pi) :
    ∫ θ in (0 : ℝ)..γ, θ ^ β * weightedJacksonKernel k s μ θ * Real.sin θ ^ μ ≤
      weightedJacksonMomentUpperConst s μ β * (k : ℝ) ^ (-β) := by
  rw [integral_mul_weightedJacksonKernel_mul_sin_rpow, weightedJacksonMomentUpperConst_def]
  have : 0 < β + μ + 1 := by linarith
  have : 0 < 2 * (s : ℝ) - β - μ - 1 := by linarith
  exact inv_normConst_mul_le_div_normLower_mul_rpow hk hμ (by positivity)
    (integral_rpow_mul_weightedJacksonFactor_le hk hμ hβ hs hγ₀ hγ₁)

/-- Sharp two-sided moment asymptotics
$\int_0^\gamma \theta^\beta \mathscr{D}_{k,s,\mu}(\theta) \sin^\mu\theta\,d\theta \asymp k^{-\beta}$
under the sharp necessary and sufficient threshold `max 0 β + μ + 1 < 2 * s`. -/
theorem exists_pos_integral_rpow_mul_weightedJacksonKernel_bounds (s : ℕ) {μ β γ : ℝ}
    (hμ : 0 ≤ μ) (hβ : -(μ + 1) < β) (hs : max 0 β + μ + 1 < 2 * (s : ℝ))
    (hγ₀ : 0 < γ) (hγ₁ : γ ≤ Real.pi) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ k : ℕ, 1 ≤ k →
      c₁ * (k : ℝ) ^ (-β) ≤
          ∫ θ in (0 : ℝ)..γ, θ ^ β * weightedJacksonKernel k s μ θ * Real.sin θ ^ μ ∧
        ∫ θ in (0 : ℝ)..γ, θ ^ β * weightedJacksonKernel k s μ θ * Real.sin θ ^ μ ≤
          c₂ * (k : ℝ) ^ (-β) := by
  have hs₀ : μ + 1 < 2 * (s : ℝ) := lt_of_le_of_lt (by linarith [le_max_left (0 : ℝ) β]) hs
  have hsβ : β + μ + 1 < 2 * (s : ℝ) := lt_of_le_of_lt (by linarith [le_max_right (0 : ℝ) β]) hs
  exact ⟨weightedJacksonMomentLowerConst s μ β γ,
    weightedJacksonMomentLowerConst_pos s hμ hβ hs₀ hγ₀,
    weightedJacksonMomentUpperConst s μ β, weightedJacksonMomentUpperConst_pos s hμ hβ hsβ,
    fun _ hk ↦ ⟨le_integral_rpow_mul_weightedJacksonKernel hk s hμ hβ hs₀ hγ₀ hγ₁,
      integral_rpow_mul_weightedJacksonKernel_le hk s hμ hβ hsβ hγ₀ hγ₁⟩⟩

/-- Natural-power specialization of sharp two-sided moment asymptotics for `Real.sin θ ^ m`. -/
theorem exists_pos_integral_rpow_mul_weightedJacksonKernel_mul_sin_pow_bounds (s m : ℕ) {β γ : ℝ}
    (hβ : -((m : ℝ) + 1) < β) (hs : max 0 β + (m : ℝ) + 1 < 2 * (s : ℝ))
    (hγ₀ : 0 < γ) (hγ₁ : γ ≤ Real.pi) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ k : ℕ, 1 ≤ k →
      c₁ * (k : ℝ) ^ (-β) ≤
          ∫ θ in (0 : ℝ)..γ, θ ^ β * weightedJacksonKernel k s (m : ℝ) θ * Real.sin θ ^ m ∧
        ∫ θ in (0 : ℝ)..γ, θ ^ β * weightedJacksonKernel k s (m : ℝ) θ * Real.sin θ ^ m ≤
          c₂ * (k : ℝ) ^ (-β) := by
  simpa [Real.rpow_natCast] using
    exists_pos_integral_rpow_mul_weightedJacksonKernel_bounds s (Nat.cast_nonneg m) hβ hs hγ₀ hγ₁

end Real
