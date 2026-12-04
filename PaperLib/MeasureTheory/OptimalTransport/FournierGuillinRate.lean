module

public import PaperLib.MeasureTheory.OptimalTransport.EmpiricalWassersteinConcentration
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace

import PaperLib.MeasureTheory.OptimalTransport.FournierGuillinTail
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Fournier–Guillin Quantitative Empirical $W_1$ Concentration Rates

Dimension-explicit non-asymptotic concentration rates for empirical $1$-Wasserstein distances
(`TauCeti.wassersteinEDist 1`) on finite-dimensional Euclidean spaces `EuclideanSpace ℝ (Fin d)`
($d \ge 1$) under stretched-exponential tail bounds with exponent $a > 1$, following N. Fournier
and A. Guillin (*Probab. Theory Relat. Fields* **162** (2015), no. 3, 707–738, Theorem 2),
together with sample-complexity and confidence-ball bounds, and
base-case and hypothesis-sharpness results proved under standard Lean axioms:

1. **Dimension-dependent rate function** (`MeasureTheory.fournierGuillinOneRate`):
   $f_1(x) = x^2$, $f_2(x) = (x / \log(2 + 1 / x))^2$, and $f_d(x) = x^d$ for $d \ge 3$, with
   simplification rules, strict positivity, monotonicity on $(0, \infty)$, and strict
   two-dimensional logarithmic shrinkage $f_2(x) < x^2$ on $(0, 1]$
   (`MeasureTheory.fournierGuillinOneRate_two_lt_sq`).
2. **Light-tail bridge and Fournier–Guillin $W_1$ tail pillar**:
   `MeasureTheory.fournierGuillin_integrability_implies_hasLightTail` connects the quantitative
   exponential moment bound $\int \exp(\gamma \|u\|^a)\,\mathrm{d}P(u) \le A$ to
   `MeasureTheory.HasLightTail P`, and `MeasureTheory.fournierGuillin_wassersteinEDist_one_tail`
   proves Fournier and Guillin's uniform-in-$(N, x)$ non-asymptotic $W_1$ concentration
   inequality for $a > 1$ from first principles
   (`PaperLib.MeasureTheory.OptimalTransport.FournierGuillinTail`),
   accompanied by quantile and coverage bounds
   (`MeasureTheory.fournierGuillin_wassersteinEDist_one_quantile`,
   `MeasureTheory.fournierGuillin_wassersteinEDist_one_coverage`).
3. **Dirac base case and $a > 1$ threshold sharpness under standard Lean axioms**:
   `MeasureTheory.wassersteinEDist_one_dirac_uniformProbMeasure` computes the exact empirical $W_1$
   distance from a Dirac measure $\delta_{x_0}$ (`N⁻¹ * ∑ i, dist x₀ (ξ i)`), yielding exact zero
   tail probability under $\delta_{x_0}^{\otimes N}$, while
   `MeasureTheory.exists_probabilityMeasure_rpow_half_not_fournierGuillin_one_tail` constructs a
   Borel probability measure on $\mathbb{R}^1$ satisfying
   $\int \exp(\tfrac{1}{2} \|u\|^{1/2})\,\mathrm{d}P \le 7$ that refutes exponential-in-$N$
   concentration at scale $x = 1$, establishing sharpness of $a > 1$.

## Main declarations

- `MeasureTheory.fournierGuillinOneRate`, `MeasureTheory.fournierGuillinOneRate_def`,
  `MeasureTheory.fournierGuillinOneRate_zero`, `MeasureTheory.fournierGuillinOneRate_one`,
  `MeasureTheory.fournierGuillinOneRate_two`, `MeasureTheory.fournierGuillinOneRate_of_three_le`,
  `MeasureTheory.fournierGuillinOneRate_nonneg`, `MeasureTheory.fournierGuillinOneRate_pos`,
  `MeasureTheory.fournierGuillinOneRate_mono`, `MeasureTheory.fournierGuillinOneRate_two_lt_sq`
- `MeasureTheory.fournierGuillin_integrability_implies_hasLightTail`
- `MeasureTheory.fournierGuillin_wassersteinEDist_one_tail`
- `MeasureTheory.fournierGuillin_wassersteinEDist_one_quantile`,
  `MeasureTheory.fournierGuillin_wassersteinEDist_one_coverage`
- `MeasureTheory.wassersteinEDist_one_dirac_uniformProbMeasure`,
  `MeasureTheory.measure_pi_dirac_wassersteinEDist_one_ge_eq_zero`,
  `MeasureTheory.exists_probabilityMeasure_rpow_half_not_fournierGuillin_one_tail`
-/

@[expose] public section

noncomputable section

open Filter Function ProbabilityTheory Set Topology
open scoped ENNReal NNReal

namespace MeasureTheory

/-! ### 1. Dimension-dependent Fournier–Guillin $W_1$ rate function -/

section RateFunction

/-- Dimension-dependent small-deviation rate function $f_d(x)$ governing empirical $1$-Wasserstein
concentration on $\mathbb{R}^d$: $f_d(x) = x^2$ for $d \le 1$,
$f_2(x) = (x / \log(2 + 1 / x))^2$ for $d = 2$, and $f_d(x) = x^d$ for $d \ge 3$. -/
def fournierGuillinOneRate (d : ℕ) (x : ℝ) : ℝ :=
  if d ≤ 1 then x ^ 2 else if d = 2 then (x / Real.log (2 + 1 / x)) ^ 2 else x ^ d

/-- Definitional equation for `MeasureTheory.fournierGuillinOneRate`. -/
theorem fournierGuillinOneRate_def (d : ℕ) (x : ℝ) :
    fournierGuillinOneRate d x =
      if d ≤ 1 then x ^ 2 else if d = 2 then (x / Real.log (2 + 1 / x)) ^ 2 else x ^ d :=
  rfl

@[simp, grind =]
theorem fournierGuillinOneRate_zero (x : ℝ) : fournierGuillinOneRate 0 x = x ^ 2 := rfl

@[simp, grind =]
theorem fournierGuillinOneRate_one (x : ℝ) : fournierGuillinOneRate 1 x = x ^ 2 := rfl

@[simp, grind =]
theorem fournierGuillinOneRate_two (x : ℝ) :
    fournierGuillinOneRate 2 x = (x / Real.log (2 + 1 / x)) ^ 2 := rfl

/-- Evaluation of `MeasureTheory.fournierGuillinOneRate` in dimension $d \ge 3$. -/
@[simp, grind =]
theorem fournierGuillinOneRate_of_three_le {d : ℕ} (hd : 3 ≤ d) (x : ℝ) :
    fournierGuillinOneRate d x = x ^ d := by
  have hd1 : ¬ d ≤ 1 := by omega
  have hd2 : d ≠ 2 := by omega
  simp [fournierGuillinOneRate_def, hd1, hd2]

private lemma log_two_add_one_div_pos {x : ℝ} (hx : 0 < x) : 0 < Real.log (2 + 1 / x) :=
  Real.log_pos (by linarith [one_div_pos.2 hx])

/-- `MeasureTheory.fournierGuillinOneRate d x` is nonnegative for all $d \in \mathbb{N}$ and
$x \ge 0$. -/
theorem fournierGuillinOneRate_nonneg (d : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ fournierGuillinOneRate d x := by
  rw [fournierGuillinOneRate_def]
  split_ifs
  · positivity
  · positivity
  · exact pow_nonneg hx d

/-- `MeasureTheory.fournierGuillinOneRate d x` is strictly positive whenever $1 \le d$ and
$0 < x$. -/
theorem fournierGuillinOneRate_pos {d : ℕ} (hd : 1 ≤ d) {x : ℝ} (hx : 0 < x) :
    0 < fournierGuillinOneRate d x := by
  rcases (by omega : d = 1 ∨ d = 2 ∨ 3 ≤ d) with rfl | rfl | hd3
  · rw [fournierGuillinOneRate_one]; positivity
  · rw [fournierGuillinOneRate_two]
    exact pow_pos (div_pos hx (log_two_add_one_div_pos hx)) 2
  · rw [fournierGuillinOneRate_of_three_le hd3]
    exact pow_pos hx d

/-- `MeasureTheory.fournierGuillinOneRate d` is monotone on $(0, \infty)$ for every $1 \le d$. -/
theorem fournierGuillinOneRate_mono {d : ℕ} (hd : 1 ≤ d) {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    fournierGuillinOneRate d x ≤ fournierGuillinOneRate d y := by
  have hy : 0 < y := hx.trans_le hxy
  rcases (by omega : d = 1 ∨ d = 2 ∨ 3 ≤ d) with rfl | rfl | hd3
  · rw [fournierGuillinOneRate_one, fournierGuillinOneRate_one]
    exact pow_le_pow_left₀ hx.le hxy 2
  · rw [fournierGuillinOneRate_two, fournierGuillinOneRate_two]
    have hlog_le : Real.log (2 + 1 / y) ≤ Real.log (2 + 1 / x) :=
      Real.log_le_log (by positivity) (add_le_add_right (one_div_le_one_div_of_le hx hxy) 2)
    have hdiv_le : x / Real.log (2 + 1 / x) ≤ y / Real.log (2 + 1 / y) :=
      div_le_div₀ hy.le hxy (log_two_add_one_div_pos hy) hlog_le
    exact pow_le_pow_left₀ (div_pos hx (log_two_add_one_div_pos hx)).le hdiv_le 2
  · rw [fournierGuillinOneRate_of_three_le hd3, fournierGuillinOneRate_of_three_le hd3]
    exact pow_le_pow_left₀ hx.le hxy d

/-- **Critical two-dimensional logarithmic penalty**: for every $x \in (0, 1]$,
$\log(2 + 1 / x) \ge \log 3 > 1$, so `fournierGuillinOneRate 2 x < x ^ 2`. -/
theorem fournierGuillinOneRate_two_lt_sq {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) :
    fournierGuillinOneRate 2 x < x ^ 2 := by
  rw [fournierGuillinOneRate_two]
  have hinv : 1 ≤ 1 / x := one_le_one_div hx hx1
  have hexp_lt : Real.exp 1 < 2 + 1 / x :=
    calc Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
      _ ≤ 3 := by norm_num
      _ ≤ 2 + 1 / x := by linarith
  have hlog_gt : 1 < Real.log (2 + 1 / x) :=
    (Real.log_exp 1).symm.trans_lt (Real.log_lt_log (Real.exp_pos 1) hexp_lt)
  have hdiv_lt : x / Real.log (2 + 1 / x) < x := div_lt_self hx hlog_gt
  exact pow_lt_pow_left₀ hdiv_lt (div_pos hx (zero_lt_one.trans hlog_gt)).le two_ne_zero

end RateFunction

/-! ### 2. Light-tail bridge, Fournier–Guillin tail theorem, and quantile corollaries -/

section FournierGuillinPillar

/-- Any quantitative exponential norm-power moment bound
$\int \exp(\gamma \|u\|^a)\,\mathrm{d}P(u) \le A$ with $a > 0$ and $\gamma > 0$ implies
`MeasureTheory.HasLightTail P`. -/
theorem fournierGuillin_integrability_implies_hasLightTail {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] {P : Measure E} {a γ A : ℝ} (ha : 0 < a) (hγ : 0 < γ)
    (hlight : ∫⁻ u, ENNReal.ofReal (Real.exp (γ * ‖u‖ ^ a)) ∂P ≤ ENNReal.ofReal A) :
    HasLightTail P :=
  (hasLightTail_iff P).2 ⟨a, ha, γ, hγ, hlight.trans_lt ENNReal.ofReal_lt_top⟩

/-- **Fournier–Guillin Non-Asymptotic $W_1$ Empirical Concentration**
(N. Fournier and A. Guillin, *On the rate of convergence in Wasserstein distance of the empirical
measure*, *Probability Theory and Related Fields* (*Probab. Theory Related Fields* / PTRF,
Springer) **162** (2015), no. 3–4, 707–738, Theorem 2, case $p = 1$, $\alpha = a > 1$): for any
Borel probability measure $P$ on $\mathbb{R}^d$ ($d \ge 1$) satisfying
$\int \exp(\gamma \|u\|^a)\,\mathrm{d}P(u) \le A$ for some $a > 1$, $\gamma > 0$, $A > 0$, there
exist constants $C_1 > 0$ and $C_2 > 0$ depending only on $(d, a, \gamma, A)$ such that for every
sample size $N \ge 1$ and every $x > 0$,
$$P^{\otimes N}\bigl\{\xi \in (\mathbb{R}^d)^N : W_1(P, \hat{P}_\xi) \ge x\bigr\} \le
  C_1 \exp\!\bigl(-C_2 N \min\{f_d(x),\, x^a\}\bigr),$$
where $f_1(x) = x^2$, $f_2(x) = (x / \log(2 + 1/x))^2$, and $f_d(x) = x^d$ for $d \ge 3$. -/
theorem fournierGuillin_wassersteinEDist_one_tail
    {d : ℕ} (hd : 1 ≤ d) {P : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure P] {a γ A : ℝ} (ha : 1 < a) (hγ : 0 < γ) (hA : 0 < A)
    (hlight : ∫⁻ u, ENNReal.ofReal (Real.exp (γ * ‖u‖ ^ a)) ∂P ≤ ENNReal.ofReal A) :
    ∃ C₁ > (0 : ℝ), ∃ C₂ > (0 : ℝ), ∀ (N : ℕ), 1 ≤ N → ∀ (x : ℝ), 0 < x →
      (Measure.pi fun _ : Fin N ↦ P)
        {ξ : Fin N → EuclideanSpace ℝ (Fin d) |
          ENNReal.ofReal x ≤
            TauCeti.wassersteinEDist 1 P (uniformProbMeasure ξ)} ≤
        ENNReal.ofReal (C₁ * Real.exp
          (-C₂ * (N : ℝ) * min (fournierGuillinOneRate d x) (x ^ a))) := by
  obtain ⟨C₁, hC₁, C₂, hC₂, htail⟩ :=
    PaperLib.MeasureTheory.fournierGuillin_wassersteinEDist_one_tail_aux hd ha hγ hA hlight
  refine ⟨C₁, hC₁, C₂, hC₂, fun N hN x hx0 ↦ ?_⟩
  have hr : PaperLib.MeasureTheory.fgOneRate d x = fournierGuillinOneRate d x := by
    rw [PaperLib.MeasureTheory.fgOneRate_def, fournierGuillinOneRate_def]
  simpa only [hr] using htail N hN x hx0

/-- **Fournier–Guillin sample-complexity / quantile bound**: under the hypotheses of
`MeasureTheory.fournierGuillin_wassersteinEDist_one_tail`, there exist $C_1 > 0$ and $C_2 > 0$
such that for every radius $\varepsilon > 0$, confidence tolerance $\delta > 0$, and sample size
$N \ge \max\bigl(1,
  \lceil \log(C_1 / \delta) / (C_2 \min(f_d(\varepsilon), \varepsilon^a)) \rceil\bigr)$,
the empirical $W_1$ deviation probability above $\varepsilon$ is at most $\delta$. -/
theorem fournierGuillin_wassersteinEDist_one_quantile
    {d : ℕ} (hd : 1 ≤ d) {P : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure P] {a γ A : ℝ} (ha : 1 < a) (hγ : 0 < γ) (hA : 0 < A)
    (hlight : ∫⁻ u, ENNReal.ofReal (Real.exp (γ * ‖u‖ ^ a)) ∂P ≤ ENNReal.ofReal A) :
    ∃ C₁ > (0 : ℝ), ∃ C₂ > (0 : ℝ),
      ∀ {ε δ : ℝ}, 0 < ε → 0 < δ → ∀ {N : ℕ},
        max 1 ⌈Real.log (C₁ / δ) /
          (C₂ * min (fournierGuillinOneRate d ε) (ε ^ a))⌉₊ ≤ N →
        (Measure.pi fun _ : Fin N ↦ P)
          {ξ : Fin N → EuclideanSpace ℝ (Fin d) |
            ENNReal.ofReal ε ≤
              TauCeti.wassersteinEDist 1 P (uniformProbMeasure ξ)} ≤
          ENNReal.ofReal δ := by
  obtain ⟨C₁, hC₁, C₂, hC₂, htail⟩ :=
    fournierGuillin_wassersteinEDist_one_tail hd ha hγ hA hlight
  refine ⟨C₁, hC₁, C₂, hC₂, fun {ε δ} hε hδ {N} hN ↦ ?_⟩
  have hN1 : 1 ≤ N := (le_max_left _ _).trans hN
  let r : ℝ := min (fournierGuillinOneRate d ε) (ε ^ a)
  have hr : 0 < r := lt_min (fournierGuillinOneRate_pos hd hε) (Real.rpow_pos_of_pos hε a)
  have hC₂r : 0 < C₂ * r := mul_pos hC₂ hr
  have hceil : Real.log (C₁ / δ) / (C₂ * r) ≤ (N : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hN)
  have hlog : Real.log (C₁ / δ) ≤ C₂ * (N : ℝ) * r := by
    have h1 := (div_le_iff₀ hC₂r).1 hceil
    linarith
  have hexp : C₁ * Real.exp (-C₂ * (N : ℝ) * r) ≤ δ := by
    have hneg : -C₂ * (N : ℝ) * r ≤ Real.log (δ / C₁) := by
      rw [Real.log_div hδ.ne' hC₁.ne']
      rw [Real.log_div hC₁.ne' hδ.ne'] at hlog
      linarith
    calc C₁ * Real.exp (-C₂ * (N : ℝ) * r)
        ≤ C₁ * Real.exp (Real.log (δ / C₁)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hneg) hC₁.le
      _ = C₁ * (δ / C₁) := by rw [Real.exp_log (div_pos hδ hC₁)]
      _ = δ := mul_div_cancel₀ δ hC₁.ne'
  exact (htail N hN1 ε hε).trans (ENNReal.ofReal_le_ofReal hexp)

/-- **Fournier–Guillin empirical $W_1$ confidence-ball coverage**: under the hypotheses of
`MeasureTheory.fournierGuillin_wassersteinEDist_one_tail`, there exist $C_1 > 0$ and $C_2 > 0$
such that for every $\varepsilon > 0$, $\delta > 0$, and
$N \ge \max\bigl(1,
  \lceil \log(C_1 / \delta) / (C_2 \min(f_d(\varepsilon), \varepsilon^a)) \rceil\bigr)$,
the empirical $W_1$-ball of radius $\varepsilon$ covers $P$ with probability at least $1 - \delta$.
-/
theorem fournierGuillin_wassersteinEDist_one_coverage
    {d : ℕ} (hd : 1 ≤ d) {P : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure P] {a γ A : ℝ} (ha : 1 < a) (hγ : 0 < γ) (hA : 0 < A)
    (hlight : ∫⁻ u, ENNReal.ofReal (Real.exp (γ * ‖u‖ ^ a)) ∂P ≤ ENNReal.ofReal A) :
    ∃ C₁ > (0 : ℝ), ∃ C₂ > (0 : ℝ),
      ∀ {ε δ : ℝ}, 0 < ε → 0 < δ → ∀ {N : ℕ},
        max 1 ⌈Real.log (C₁ / δ) /
          (C₂ * min (fournierGuillinOneRate d ε) (ε ^ a))⌉₊ ≤ N →
        ENNReal.ofReal (1 - δ) ≤
          (Measure.pi fun _ : Fin N ↦ P)
            {ξ : Fin N → EuclideanSpace ℝ (Fin d) |
              TauCeti.wassersteinEDist 1 P (uniformProbMeasure ξ) < ENNReal.ofReal ε} := by
  obtain ⟨C₁, hC₁, C₂, hC₂, hquant⟩ :=
    fournierGuillin_wassersteinEDist_one_quantile hd ha hγ hA hlight
  refine ⟨C₁, hC₁, C₂, hC₂, fun {ε δ} hε hδ {N} hN ↦ ?_⟩
  rcases le_or_gt 1 δ with hδ1 | hδ1
  · rw [ENNReal.ofReal_eq_zero.2 (by linarith)]
    exact zero_le
  · let μN : Measure (Fin N → EuclideanSpace ℝ (Fin d)) := Measure.pi fun _ : Fin N ↦ P
    let G : Set (Fin N → EuclideanSpace ℝ (Fin d)) :=
      {ξ | TauCeti.wassersteinEDist 1 P (uniformProbMeasure ξ) < ENNReal.ofReal ε}
    have hcompl : μN Gᶜ ≤ ENNReal.ofReal δ := by
      have hGeq : Gᶜ = {ξ | ENNReal.ofReal ε ≤
          TauCeti.wassersteinEDist 1 P (uniformProbMeasure ξ)} := by
        ext ξ; simp [G]
      rw [hGeq]
      exact hquant hε hδ hN
    have huniv : (1 : ℝ≥0∞) ≤ μN G + μN Gᶜ := by
      rw [← measure_univ (μ := μN), ← union_compl_self G]
      exact measure_union_le G Gᶜ
    have hsum : ENNReal.ofReal (1 - δ) + ENNReal.ofReal δ = 1 := by
      rw [← ENNReal.ofReal_add (by linarith) hδ.le, sub_add_cancel, ENNReal.ofReal_one]
    exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).1
      (hsum.trans_le (huniv.trans (add_le_add le_rfl hcompl)))

end FournierGuillinPillar

/-! ### 3. Dirac base case and $a > 1$ threshold sharpness under standard Lean axioms -/

section BaseCaseAndSharpness

/-- **Exact empirical $W_1$ formula from a Dirac measure**: on any pseudometric space with
measurable singletons, for every $N \ge 1$, center $x_0$, and sample $\xi : \mathrm{Fin}\,N \to X$,
`W_1(dirac x₀, uniformProbMeasure ξ) = ofReal (N⁻¹ * ∑ i, dist x₀ (ξ i))`. -/
theorem wassersteinEDist_one_dirac_uniformProbMeasure {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [MeasurableSingletonClass X] {N : ℕ} (hN : 1 ≤ N) (x₀ : X)
    (ξ : Fin N → X) :
    TauCeti.wassersteinEDist 1 (Measure.dirac x₀) (uniformProbMeasure ξ) =
      ENNReal.ofReal ((N : ℝ)⁻¹ * ∑ i : Fin N, dist x₀ (ξ i)) := by
  have hN_pos : 0 < N := Nat.lt_of_lt_of_le zero_lt_one hN
  have : Nonempty (Fin N) := ⟨⟨0, hN_pos⟩⟩
  have hdirac : Measure.dirac x₀ = finiteProbMeasure (fun _ : Unit ↦ x₀) (fun _ ↦ 1) := by
    rw [finiteProbMeasure_def]; simp
  have hw : IsWeightVec (fun _ : Unit ↦ (1 : ℝ)) := ⟨fun _ ↦ zero_le_one, by simp⟩
  have hv : IsWeightVec (fun _ : Fin N ↦ (N : ℝ)⁻¹) := by
    simpa [Fintype.card_fin] using (isWeightVec_uniform (ι := Fin N))
  obtain ⟨W, hW, hWeq⟩ := exists_isDiscreteCoupling_wassersteinEDist_rpow_eq (p := 1)
    one_ne_zero ENNReal.one_ne_top (fun _ : Unit ↦ x₀) ξ hw hv
  simp only [ENNReal.toReal_one, ENNReal.rpow_one, Fintype.univ_punit, Finset.sum_singleton] at hWeq
  rw [hdirac, uniformProbMeasure_def, Fintype.card_fin, hWeq]
  have hcol : ∀ j : Fin N, W () j = (N : ℝ)⁻¹ := fun j ↦ by
    simpa [Fintype.univ_punit, Finset.sum_singleton] using hW.2.2 j
  simp_rw [hcol, edist_dist, ← ENNReal.ofReal_mul (inv_nonneg.2 (Nat.cast_nonneg N))]
  rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦
    mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg N)) dist_nonneg, ← Finset.mul_sum]

/-- **Unconditional Dirac base case**: under standard Lean axioms, when $P = \delta_{x_0}$, the
empirical $W_1$ deviation event $\{W_1(\delta_{x_0}, \hat{P}_\xi) \ge x\}$ has product measure $0$
for every $N \ge 1$ and $x > 0$. -/
theorem measure_pi_dirac_wassersteinEDist_one_ge_eq_zero {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [MeasurableSingletonClass X] {N : ℕ} (hN : 1 ≤ N) (x₀ : X) {x : ℝ}
    (hx : 0 < x) :
    (Measure.pi fun _ : Fin N ↦ Measure.dirac x₀)
      {ξ : Fin N → X |
        ENNReal.ofReal x ≤
          TauCeti.wassersteinEDist 1 (Measure.dirac x₀) (uniformProbMeasure ξ)} = 0 := by
  have hsub : {ξ : Fin N → X | ENNReal.ofReal x ≤
        TauCeti.wassersteinEDist 1 (Measure.dirac x₀) (uniformProbMeasure ξ)} ⊆
      ⋃ i : Fin N, (Function.eval i : (Fin N → X) → X) ⁻¹' ({x₀}ᶜ : Set X) := by
    intro ξ hξ
    rw [mem_ofPred_eq, wassersteinEDist_one_dirac_uniformProbMeasure hN x₀ ξ] at hξ
    by_contra hnot
    simp only [mem_iUnion, mem_preimage, mem_compl_iff, mem_singleton_iff, not_exists,
      Classical.not_not] at hnot
    have hzero : ((N : ℝ)⁻¹ * ∑ i : Fin N, dist x₀ (ξ i)) = 0 := by
      simp [hnot]
    rw [hzero, ENNReal.ofReal_zero] at hξ
    exact not_le_of_gt (ENNReal.ofReal_pos.2 hx) hξ
  refine le_antisymm ((measure_mono hsub).trans ?_) zero_le
  refine (measure_iUnion_fintype_le _ _).trans_eq ?_
  have hterm : ∀ i : Fin N, (Measure.pi fun _ : Fin N ↦ Measure.dirac x₀)
      ((Function.eval i : (Fin N → X) → X) ⁻¹' ({x₀}ᶜ : Set X)) = 0 := fun i ↦ by
    rw [(MeasureTheory.measurePreserving_eval (fun _ : Fin N ↦ Measure.dirac x₀) i).measure_preimage
      (measurableSet_singleton x₀).compl.nullMeasurableSet]
    simp
  exact Finset.sum_eq_zero fun i _ ↦ hterm i

/-- **Sharpness of the exponent threshold $a > 1$ under standard Lean axioms**: there exists a Borel
probability measure $P$ on `EuclideanSpace ℝ (Fin 1)` satisfying the stretched-exponential moment
bound $\int \exp(\tfrac{1}{2} \|u\|^{1/2})\,\mathrm{d}P(u) \le 7$ ($a = 1 / 2 \in (0, 1)$) for which
no constants $C_1, C_2 > 0$ satisfy the exponential-in-$N$ Fournier–Guillin bound at scale $x = 1$.
-/
theorem exists_probabilityMeasure_rpow_half_not_fournierGuillin_one_tail :
    ∃ (P : Measure (EuclideanSpace ℝ (Fin 1))) (_ : IsProbabilityMeasure P),
      ∫⁻ u, ENNReal.ofReal (Real.exp ((1 / 2 : ℝ) * ‖u‖ ^ (1 / 2 : ℝ))) ∂P ≤
          ENNReal.ofReal 7 ∧
        ¬ ∃ C₁ > (0 : ℝ), ∃ C₂ > (0 : ℝ), ∀ (N : ℕ), 1 ≤ N →
          (Measure.pi fun _ : Fin N ↦ P)
            {ξ : Fin N → EuclideanSpace ℝ (Fin 1) |
              ENNReal.ofReal 1 ≤
                TauCeti.wassersteinEDist 1 P (uniformProbMeasure ξ)} ≤
            ENNReal.ofReal (C₁ * Real.exp
              (-C₂ * (N : ℝ) * min (fournierGuillinOneRate 1 1) ((1 : ℝ) ^ (1 / 2 : ℝ)))) := by
  let atom : ℕ → EuclideanSpace ℝ (Fin 1) :=
    fun n ↦ PiLp.single 2 (0 : Fin 1) (((n : ℝ) + 1) ^ 2)
  let P : Measure (EuclideanSpace ℝ (Fin 1)) :=
    Measure.sum fun n : ℕ ↦ ((2 : ℝ≥0∞)⁻¹) ^ (n + 1) • Measure.dirac (atom n)
  have hprob : IsProbabilityMeasure P := by
    refine ⟨?_⟩
    rw [Measure.sum_apply _ MeasurableSet.univ]
    simp only [smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ,
      Pi.one_apply, smul_eq_mul, mul_one, pow_succ, ENNReal.tsum_mul_right,
      ENNReal.tsum_geometric, show (1 : ℝ≥0∞) - 2⁻¹ = 2⁻¹ by norm_num]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  have hatom_norm : ∀ n : ℕ, ‖atom n‖ = ((n : ℝ) + 1) ^ 2 := fun n ↦ by
    dsimp only [atom]
    rw [PiLp.norm_single, Real.norm_of_nonneg (by positivity)]
  have hexp_half_le : Real.exp (1 / 2 : ℝ) ≤ 7 / 4 := by
    by_contra hlt
    push Not at hlt
    have hsq : (7 / 4 : ℝ) ^ 2 < Real.exp (1 / 2 : ℝ) ^ 2 :=
      pow_lt_pow_left₀ hlt (by norm_num) two_ne_zero
    have hexp1 : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
      rw [sq, ← Real.exp_add]; norm_num
    linarith [Real.exp_one_lt_d9]
  have hlight_half :
      ∫⁻ u, ENNReal.ofReal (Real.exp ((1 / 2 : ℝ) * ‖u‖ ^ (1 / 2 : ℝ))) ∂P ≤
        ENNReal.ofReal 7 := by
    have hmeas : Measurable fun u : EuclideanSpace ℝ (Fin 1) ↦
        ENNReal.ofReal (Real.exp ((1 / 2 : ℝ) * ‖u‖ ^ (1 / 2 : ℝ))) :=
      ENNReal.measurable_ofReal.comp
        (Real.continuous_exp.measurable.comp ((measurable_norm.pow_const _).const_mul _))
    rw [lintegral_sum_measure]
    have hterm_le : ∀ n : ℕ,
        ∫⁻ u, ENNReal.ofReal (Real.exp ((1 / 2 : ℝ) * ‖u‖ ^ (1 / 2 : ℝ))) ∂
            (((2 : ℝ≥0∞)⁻¹) ^ (n + 1) • Measure.dirac (atom n)) ≤
          ENNReal.ofReal (7 / 8 : ℝ) ^ (n + 1) := fun n ↦ by
      rw [lintegral_smul_measure, lintegral_dirac' _ hmeas, smul_eq_mul, hatom_norm n]
      have hrpow : (((n : ℝ) + 1) ^ 2) ^ (1 / 2 : ℝ) = (n : ℝ) + 1 := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]
        norm_num
      have hexp_n : Real.exp ((1 / 2 : ℝ) * ((n : ℝ) + 1)) ≤ (7 / 4 : ℝ) ^ (n + 1) := by
        have hmul : (1 / 2 : ℝ) * ((n : ℝ) + 1) = ((n + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) := by
          push_cast; ring
        rw [hmul, Real.exp_nat_mul]
        exact pow_le_pow_left₀ (Real.exp_pos _).le hexp_half_le (n + 1)
      have hprod : ((2 : ℝ≥0∞)⁻¹) ^ (n + 1) * ENNReal.ofReal ((7 / 4 : ℝ) ^ (n + 1)) =
          ENNReal.ofReal (7 / 8 : ℝ) ^ (n + 1) := by
        have h2inv : ((2 : ℝ≥0∞)⁻¹) = ENNReal.ofReal (1 / 2 : ℝ) := by
          rw [one_div, ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]
        rw [h2inv, ← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_pow (by norm_num),
          ← ENNReal.ofReal_mul (by positivity), ← mul_pow]
        norm_num
      rw [hrpow, ← hprod]
      exact mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal hexp_n) zero_le
    calc ∑' n : ℕ, ∫⁻ u, ENNReal.ofReal (Real.exp ((1 / 2 : ℝ) * ‖u‖ ^ (1 / 2 : ℝ))) ∂
            (((2 : ℝ≥0∞)⁻¹) ^ (n + 1) • Measure.dirac (atom n))
        ≤ ∑' n : ℕ, ENNReal.ofReal (7 / 8 : ℝ) ^ (n + 1) := tsum_le_tsum hterm_le
      _ = ENNReal.ofReal (7 / 8 : ℝ) * (1 - ENNReal.ofReal (7 / 8 : ℝ))⁻¹ := by
          simp_rw [pow_succ', ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
      _ = ENNReal.ofReal 7 := by
          have hsub : (1 : ℝ≥0∞) - ENNReal.ofReal (7 / 8 : ℝ) = ENNReal.ofReal (1 / 8 : ℝ) := by
            rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num)]
            norm_num
          rw [hsub, ← ENNReal.ofReal_inv_of_pos (by norm_num),
            ← ENNReal.ofReal_mul (by norm_num)]
          norm_num
  refine ⟨P, hprob, hlight_half, ?_⟩
  rintro ⟨C₁, hC₁, C₂, hC₂, hbound⟩
  have hlt_tail : HasLightTail P :=
    fournierGuillin_integrability_implies_hasLightTail (by norm_num) (by norm_num) hlight_half
  have hmom1 : ∫⁻ u, ENNReal.ofReal (‖u‖ ^ (1 : ℝ)) ∂P < ⊤ :=
    hlt_tail.lintegral_norm_rpow_lt_top zero_le_one
  let M₁ : ℝ := (∫⁻ u, ENNReal.ofReal (‖u‖ ^ (1 : ℝ)) ∂P).toReal + 1
  have hM₁_pos : 0 < M₁ := by dsimp only [M₁]; positivity
  have hed0 : Measurable fun y : EuclideanSpace ℝ (Fin 1) ↦ edist 0 y :=
    measurable_edist.comp (measurable_const.prodMk measurable_id)
  have hW_dirac_P : TauCeti.wassersteinEDist 1 (Measure.dirac 0) P ≤ ENNReal.ofReal M₁ := by
    rw [TauCeti.wassersteinEDist_dirac_left measurable_edist 1,
      eLpNorm_one_eq_lintegral_eNorm hed0.aestronglyMeasurable]
    have hlint : ∫⁻ u, ‖edist (0 : EuclideanSpace ℝ (Fin 1)) u‖ₑ ∂P =
        ∫⁻ u, ENNReal.ofReal (‖u‖ ^ (1 : ℝ)) ∂P :=
      lintegral_congr fun u ↦ by
        simp [edist_dist, dist_zero_left, Real.rpow_one]
    rw [hlint, ← ENNReal.ofReal_toReal hmom1.ne]
    exact ENNReal.ofReal_le_ofReal (by dsimp only [M₁]; linarith)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hdecay : ∀ N : ℕ, 1 ≤ N →
      Real.exp (-(Real.sqrt ((1 + M₁) * (N : ℝ)) + 2) * Real.log 2) ≤
        C₁ * Real.exp (-C₂ * (N : ℝ)) := by
    intro N hN
    have hN_pos : 0 < N := Nat.lt_of_lt_of_le zero_lt_one hN
    have hN_real : (0 : ℝ) < N := Nat.cast_pos.2 hN_pos
    let i₀ : Fin N := ⟨0, hN_pos⟩
    have : Nonempty (Fin N) := ⟨i₀⟩
    let m : ℕ := ⌈Real.sqrt ((1 + M₁) * (N : ℝ))⌉₊
    have hm_ge : (1 + M₁) * (N : ℝ) ≤ ((m : ℝ) + 1) ^ 2 := by
      have h1 : Real.sqrt ((1 + M₁) * (N : ℝ)) ≤ (m : ℝ) + 1 :=
        (Nat.le_ceil _).trans (by linarith)
      have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
      rwa [Real.sq_sqrt (by positivity)] at hsq
    let ev0 : (Fin N → EuclideanSpace ℝ (Fin 1)) → EuclideanSpace ℝ (Fin 1) := Function.eval i₀
    have hsub : ev0 ⁻¹' {atom m} ⊆
        {ξ : Fin N → EuclideanSpace ℝ (Fin 1) |
          ENNReal.ofReal 1 ≤ TauCeti.wassersteinEDist 1 P (uniformProbMeasure ξ)} := by
      intro ξ hξ
      have := isProbabilityMeasure_uniformProbMeasure (ι := Fin N) ξ
      have hξ0 : ξ i₀ = atom m := hξ
      have hW_emp : ENNReal.ofReal (1 + M₁) ≤
          TauCeti.wassersteinEDist 1 (Measure.dirac 0) (uniformProbMeasure ξ) := by
        rw [wassersteinEDist_one_dirac_uniformProbMeasure hN 0 ξ]
        refine ENNReal.ofReal_le_ofReal ?_
        have hsingle : dist 0 (ξ i₀) ≤ ∑ i : Fin N, dist 0 (ξ i) :=
          Finset.single_le_sum (fun _ _ ↦ dist_nonneg) (Finset.mem_univ i₀)
        have hd0 : (1 + M₁) * (N : ℝ) ≤ dist 0 (ξ i₀) := by
          rw [hξ0, dist_zero_left, hatom_norm m]
          exact hm_ge
        calc 1 + M₁ = (N : ℝ)⁻¹ * ((1 + M₁) * (N : ℝ)) := by field_simp [hN_real.ne']
          _ ≤ (N : ℝ)⁻¹ * dist 0 (ξ i₀) :=
              mul_le_mul_of_nonneg_left hd0 (inv_nonneg.2 hN_real.le)
          _ ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, dist 0 (ξ i) :=
              mul_le_mul_of_nonneg_left hsingle (inv_nonneg.2 hN_real.le)
      have htri := TauCeti.wassersteinEDist_triangle measurable_edist le_rfl
        (Measure.dirac 0) P (uniformProbMeasure ξ)
      have hadd := hW_emp.trans (htri.trans (add_le_add hW_dirac_P le_rfl))
      rw [ENNReal.ofReal_add zero_le_one hM₁_pos.le, add_comm (ENNReal.ofReal M₁)] at hadd
      exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).1 hadd
    have hP_atom :
        ENNReal.ofReal (Real.exp (-(Real.sqrt ((1 + M₁) * (N : ℝ)) + 2) * Real.log 2)) ≤
          P {atom m} := by
      rw [Measure.sum_apply _ (measurableSet_singleton (atom m))]
      have hle_tsum :
          (((2 : ℝ≥0∞)⁻¹) ^ (m + 1) • Measure.dirac (atom m)) {atom m} ≤
            ∑' n : ℕ, (((2 : ℝ≥0∞)⁻¹) ^ (n + 1) • Measure.dirac (atom n)) {atom m} :=
        le_tsum (fun n : ℕ ↦
          (((2 : ℝ≥0∞)⁻¹) ^ (n + 1) • Measure.dirac (atom n)) {atom m}) m
      have hterm_m :
          (((2 : ℝ≥0∞)⁻¹) ^ (m + 1) • Measure.dirac (atom m)) {atom m} =
            ((2 : ℝ≥0∞)⁻¹) ^ (m + 1) := by simp
      rw [hterm_m] at hle_tsum
      refine le_trans ?_ hle_tsum
      have h2pow : ((2 : ℝ≥0∞)⁻¹) ^ (m + 1) =
          ENNReal.ofReal (Real.exp (-((m + 1 : ℕ) : ℝ) * Real.log 2)) := by
        have h2inv : ((2 : ℝ≥0∞)⁻¹) = ENNReal.ofReal (Real.exp (-Real.log 2)) := by
          rw [Real.exp_neg, Real.exp_log zero_lt_two, ENNReal.ofReal_inv_of_pos zero_lt_two,
            ENNReal.ofReal_ofNat]
        rw [h2inv, ← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul]
        congr 2; ring
      rw [h2pow]
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
      have hm_lt : (m : ℝ) < Real.sqrt ((1 + M₁) * (N : ℝ)) + 1 :=
        Nat.ceil_lt_add_one (Real.sqrt_nonneg _)
      have hm1_le : ((m + 1 : ℕ) : ℝ) ≤ Real.sqrt ((1 + M₁) * (N : ℝ)) + 2 := by
        push_cast; linarith
      nlinarith
    have heval : (Measure.pi fun _ : Fin N ↦ P) (ev0 ⁻¹' {atom m}) = P {atom m} :=
      (MeasureTheory.measurePreserving_eval (fun _ : Fin N ↦ P) i₀).measure_preimage
        (measurableSet_singleton (atom m)).nullMeasurableSet
    have hmin1 : min (fournierGuillinOneRate 1 1) ((1 : ℝ) ^ (1 / 2 : ℝ)) = 1 := by
      rw [fournierGuillinOneRate_one, one_pow, Real.one_rpow, min_self]
    have hbN := hbound N hN
    rw [hmin1, mul_one] at hbN
    have hle_ofReal := (hP_atom.trans_eq heval.symm).trans ((measure_mono hsub).trans hbN)
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hle_ofReal
  let K : ℝ := Real.sqrt (1 + M₁) * Real.log 2
  let B : ℝ := 2 * Real.log 2
  have hK_pos : 0 < K := by dsimp only [K]; positivity
  have hB_pos : 0 < B := by dsimp only [B]; positivity
  let m₀ : ℕ := max 1 ⌈(K + C₁ + B + 1) / C₂⌉₊
  have hm₀_ge1 : 1 ≤ m₀ := le_max_left _ _
  have hm₀_real : (1 : ℝ) ≤ (m₀ : ℝ) := by exact_mod_cast hm₀_ge1
  have hm₀_ceil : (K + C₁ + B + 1) / C₂ ≤ (m₀ : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 ⌈(K + C₁ + B + 1) / C₂⌉₊)
  have hC₂m₀ : K + C₁ + B + 1 ≤ C₂ * (m₀ : ℝ) := by
    have h1 := (div_le_iff₀ hC₂).1 hm₀_ceil
    linarith
  let N : ℕ := m₀ ^ 2
  have hN_ge1 : 1 ≤ N := by dsimp only [N]; nlinarith
  have hdec := hdecay N hN_ge1
  have hsqrtN : Real.sqrt ((1 + M₁) * (N : ℝ)) = Real.sqrt (1 + M₁) * (m₀ : ℝ) := by
    dsimp only [N]
    rw [Nat.cast_pow, Real.sqrt_mul (by positivity), Real.sqrt_sq (Nat.cast_nonneg m₀)]
  have hexp_prod := mul_le_mul_of_nonneg_left hdec (Real.exp_pos (C₂ * (N : ℝ))).le
  have hlhs : Real.exp (C₂ * (N : ℝ)) *
      Real.exp (-(Real.sqrt ((1 + M₁) * (N : ℝ)) + 2) * Real.log 2) =
      Real.exp (C₂ * (m₀ : ℝ) ^ 2 - K * (m₀ : ℝ) - B) := by
    rw [← Real.exp_add, hsqrtN]
    dsimp only [N, K, B]
    congr 1; push_cast; ring
  have hrhs : Real.exp (C₂ * (N : ℝ)) * (C₁ * Real.exp (-C₂ * (N : ℝ))) = C₁ := by
    rw [mul_left_comm, ← Real.exp_add, show C₂ * (N : ℝ) + -C₂ * (N : ℝ) = 0 by ring,
      Real.exp_zero, mul_one]
  rw [hlhs, hrhs] at hexp_prod
  have hlin : C₂ * (m₀ : ℝ) ^ 2 - K * (m₀ : ℝ) - B + 1 ≤ C₁ :=
    (Real.add_one_le_exp _).trans hexp_prod
  have hquad : C₁ + B + 1 ≤ (m₀ : ℝ) * (C₂ * (m₀ : ℝ) - K) := by
    calc C₁ + B + 1 = 1 * (C₁ + B + 1) := (one_mul _).symm
      _ ≤ (m₀ : ℝ) * (C₂ * (m₀ : ℝ) - K) :=
          mul_le_mul hm₀_real (by linarith) (by positivity) (by linarith)
  nlinarith

end BaseCaseAndSharpness

end MeasureTheory

end
