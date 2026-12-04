module

public import PaperLib.Probability.Combinatorics.RandomIntersectionGraph.Inhomogeneous.Limit

import TauCeti.Combinatorics.SimpleGraph.Measurable

/-!
# Inhomogeneous Random Intersection Graphs: Exact Conditional PGF and Analytic Bounds

This module provides the exact conditional probability generating function representation of the
typical vertex degree in $G(P_1, P_2, n, m)$ together with the elementary analytic inequalities
used to pass to the compound mixed-Poisson limit (`Inhomogeneous.DegreeLimit`):

1. **Elementary analytic inequalities**: `abs_pow_sub_pow_le`, `abs_one_sub_pow_sub_exp_le`,
   `one_sub_prod_le_sum`, `sum_sub_sq_le_one_sub_prod`, `abs_one_sub_prod_sub_sum_le`, and
   `abs_one_add_sub_exp_le_sq`.
2. **Conditional neighbor probability** (`ProbabilityTheory.inhomogeneousRIGCondAdjProb`):
   $$q(x, y_0, u_0) = \int \Bigl(1 - \prod_{i : u_0(i) < p(x_i, y_0)}
     (1 - p(x_i, y))\Bigr)\,\mathrm{d}P_2(y),$$
   with measurability, `[0, 1]` range bounds, and zero-feature simplification.
3. **Exact finite-$n$ degree PGF identity** (`ProbabilityTheory.pgf_inhomogeneousRIGDegreeLaw_eq`):
   for every $n \ge 1$ and $t \in \mathbb{R}$,
   $$\mathrm{pgf}(d_{n, m}, t) = \int \bigl(1 - (1 - t) q(x, y_0, u_0)\bigr)^{n - 1}\,
     \mathrm{d}(P_1^{\otimes m} \otimes P_2 \otimes \mathrm{Unif}(0, 1)^{\otimes m}).$$

## Main declarations

- `ProbabilityTheory.abs_pow_sub_pow_le`, `ProbabilityTheory.abs_one_sub_pow_sub_exp_le`,
  `ProbabilityTheory.one_sub_prod_le_sum`, `ProbabilityTheory.sum_sub_sq_le_one_sub_prod`,
  `ProbabilityTheory.abs_one_sub_prod_sub_sum_le`, `ProbabilityTheory.abs_one_add_sub_exp_le_sq`.
- `ProbabilityTheory.inhomogeneousRIGCondAdjProb`,
  `ProbabilityTheory.inhomogeneousRIGCondAdjProb_def`,
  `ProbabilityTheory.inhomogeneousRIGCondAdjProb_zero_m`,
  `ProbabilityTheory.measurable_inhomogeneousRIGCondAdjProb`,
  `ProbabilityTheory.inhomogeneousRIGCondAdjProb_mem_Icc`.
- `ProbabilityTheory.pgf_inhomogeneousRIGDegreeLaw_eq`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Nat Topology

namespace ProbabilityTheory

/-! ### 1. Elementary Analytic Approximation Bounds -/

section AnalyticBounds

/-- Power difference bound on `[0, 1]`: for `a, b ∈ [0, 1]` and `N : ℕ`,
`|a ^ N - b ^ N| ≤ N * |a - b|`. -/
theorem abs_pow_sub_pow_le {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (N : ℕ) : |a ^ N - b ^ N| ≤ (N : ℝ) * |a - b| := by
  induction N with
  | zero => simp
  | succ k ih =>
    have hsplit : a ^ (k + 1) - b ^ (k + 1) = a * (a ^ k - b ^ k) + (a - b) * b ^ k := by ring
    rw [hsplit]
    calc |a * (a ^ k - b ^ k) + (a - b) * b ^ k|
        ≤ |a * (a ^ k - b ^ k)| + |(a - b) * b ^ k| := abs_add_le _ _
      _ = a * |a ^ k - b ^ k| + |a - b| * b ^ k := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha0, abs_of_nonneg (pow_nonneg hb0 k)]
      _ ≤ 1 * ((k : ℝ) * |a - b|) + |a - b| * 1 := by
          gcongr
          exact pow_le_one₀ hb0 hb1
      _ = ((k + 1 : ℕ) : ℝ) * |a - b| := by push_cast; ring

/-- Exponential-to-power comparison: for `0 ≤ u ≤ 1` and `N : ℕ`,
`|(1 - u) ^ N - exp (-(N * u))| ≤ N * u ^ 2`. -/
theorem abs_one_sub_pow_sub_exp_le {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (N : ℕ) :
    |(1 - u) ^ N - Real.exp (-((N : ℝ) * u))| ≤ (N : ℝ) * u ^ 2 := by
  have hexp_pow : Real.exp (-((N : ℝ) * u)) = (Real.exp (-u)) ^ N := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  rw [hexp_pow]
  have h1 : 0 ≤ 1 - u := sub_nonneg.mpr hu1
  have h2 : 1 - u ≤ 1 := by linarith
  have h3 : 0 ≤ Real.exp (-u) := (Real.exp_pos _).le
  have h4 : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu0)
  have hstep := abs_pow_sub_pow_le h1 h2 h3 h4 N
  have hexp_ge : 1 - u ≤ Real.exp (-u) := by linarith [Real.add_one_le_exp (-u)]
  have hexp_le : Real.exp (-u) ≤ 1 - u + u ^ 2 := by
    have hsq : Real.exp (-u) * (1 + u) ≤ 1 := by
      have h1u : 1 + u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
      calc Real.exp (-u) * (1 + u) ≤ Real.exp (-u) * Real.exp u := by
            gcongr
        _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hpos : 0 < 1 + u := by linarith
    have hdiv : Real.exp (-u) ≤ 1 / (1 + u) := (le_div_iff₀ hpos).mpr hsq
    have hfrac : 1 / (1 + u) ≤ 1 - u + u ^ 2 := by
      rw [div_le_iff₀ hpos]
      nlinarith [pow_nonneg hu0 3]
    exact hdiv.trans hfrac
  have hdiff : |(1 - u) - Real.exp (-u)| ≤ u ^ 2 := by
    rw [abs_of_nonpos (sub_nonpos.mpr hexp_ge)]; linarith
  calc |(1 - u) ^ N - Real.exp (-u) ^ N|
      ≤ (N : ℝ) * |(1 - u) - Real.exp (-u)| := hstep
    _ ≤ (N : ℝ) * u ^ 2 := by gcongr

/-- Inclusion–exclusion linearization error for finite products: for any finite set `s` and
`r : ι → ℝ` with `0 ≤ r i ≤ 1`,
`0 ≤ (∑ i ∈ s, r i) - (1 - ∏ i ∈ s, (1 - r i))` and
`|(1 - ∏ i ∈ s, (1 - r i)) - ∑ i ∈ s, r i| ≤ (∑ i ∈ s, r i) ^ 2`. -/
theorem one_sub_prod_le_sum {ι : Type*} (s : Finset ι) {r : ι → ℝ}
    (hr0 : ∀ i ∈ s, 0 ≤ r i) (hr1 : ∀ i ∈ s, r i ≤ 1) :
    1 - ∏ i ∈ s, (1 - r i) ≤ ∑ i ∈ s, r i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have ha0 : 0 ≤ r a := hr0 a (Finset.mem_insert_self a s)
    have ha1 : r a ≤ 1 := hr1 a (Finset.mem_insert_self a s)
    have hprod_le : ∏ i ∈ s, (1 - r i) ≤ 1 :=
      Finset.prod_le_one₀ (fun i hi ↦ sub_nonneg.mpr (hr1 i (Finset.mem_insert_of_mem hi)))
        (fun i hi ↦ by linarith [hr0 i (Finset.mem_insert_of_mem hi)])
    have hprod_nn : 0 ≤ ∏ i ∈ s, (1 - r i) :=
      Finset.prod_nonneg fun i hi ↦ sub_nonneg.mpr (hr1 i (Finset.mem_insert_of_mem hi))
    have ih' := ih (fun i hi ↦ hr0 i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hr1 i (Finset.mem_insert_of_mem hi))
    nlinarith

/-- Second-order lower bound on `1 - ∏ i ∈ s, (1 - r i)` for `r i ∈ [0, 1]`:
`∑ i ∈ s, r i - (∑ i ∈ s, r i) ^ 2 ≤ 1 - ∏ i ∈ s, (1 - r i)`. -/
theorem sum_sub_sq_le_one_sub_prod {ι : Type*} (s : Finset ι) {r : ι → ℝ}
    (hr0 : ∀ i ∈ s, 0 ≤ r i) (hr1 : ∀ i ∈ s, r i ≤ 1) :
    (∑ i ∈ s, r i) - (∑ i ∈ s, r i) ^ 2 ≤ 1 - ∏ i ∈ s, (1 - r i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have ha0 : 0 ≤ r a := hr0 a (Finset.mem_insert_self a s)
    have ha1 : r a ≤ 1 := hr1 a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∑ i ∈ s, r i :=
      Finset.sum_nonneg fun i hi ↦ hr0 i (Finset.mem_insert_of_mem hi)
    have hprod_ge : 1 - ∑ i ∈ s, r i ≤ ∏ i ∈ s, (1 - r i) := by
      linarith [one_sub_prod_le_sum s (fun i hi ↦ hr0 i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hr1 i (Finset.mem_insert_of_mem hi))]
    have ih' := ih (fun i hi ↦ hr0 i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hr1 i (Finset.mem_insert_of_mem hi))
    nlinarith [sq_nonneg (r a), mul_nonneg ha0 hs0]

/-- Combined absolute linearization bound for `1 - ∏ i ∈ s, (1 - r i)`:
`|(1 - ∏ i ∈ s, (1 - r i)) - ∑ i ∈ s, r i| ≤ (∑ i ∈ s, r i) ^ 2`. -/
theorem abs_one_sub_prod_sub_sum_le {ι : Type*} (s : Finset ι) {r : ι → ℝ}
    (hr0 : ∀ i ∈ s, 0 ≤ r i) (hr1 : ∀ i ∈ s, r i ≤ 1) :
    |(1 - ∏ i ∈ s, (1 - r i)) - ∑ i ∈ s, r i| ≤ (∑ i ∈ s, r i) ^ 2 := by
  have hle := one_sub_prod_le_sum s hr0 hr1
  have hge := sum_sub_sq_le_one_sub_prod s hr0 hr1
  rw [abs_of_nonpos (sub_nonpos.mpr hle)]
  linarith

/-- One-step exponential comparison `|1 + a - exp a| ≤ a ^ 2` for `|a| ≤ 1 / 2`. -/
theorem abs_one_add_sub_exp_le_sq {a : ℝ} (ha : |a| ≤ 1 / 2) :
    |1 + a - Real.exp a| ≤ a ^ 2 := by
  have hge : 1 + a ≤ Real.exp a := by linarith [Real.add_one_le_exp a]
  rw [abs_of_nonpos (sub_nonpos.mpr hge)]
  have hle : Real.exp a ≤ 1 + a + a ^ 2 := by
    have hbound := Real.exp_bound (x := a) (n := 2)
      (by linarith [(abs_le.mp ha).1, (abs_le.mp ha).2]) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one, pow_one, Nat.factorial_one, zero_add] at hbound
    have hrem : |a| ^ 2 * ((2 + 1 : ℕ) / ((2 : ℕ).factorial * (2 : ℕ) : ℝ)) ≤ a ^ 2 := by
      rw [sq_abs]
      have hfac : ((2 + 1 : ℕ) / ((2 : ℕ).factorial * (2 : ℕ) : ℝ)) = 3 / 4 := by norm_num
      rw [hfac]
      nlinarith [sq_nonneg a]
    have h1 := (abs_le.mp hbound).2
    linarith
  linarith

end AnalyticBounds

/-! ### 2. Exact Conditional PGF Identity for `inhomogeneousRIGDegreeLaw` -/

section ExactPGF

/-- Conditional probability that an independent vertex with weight law `P₂` shares at least one
feature with vertex `0` given feature weights `x : Fin m → ℝ`, root vertex weight `y₀ : ℝ`, and
root edge uniforms `u₀ : Fin m → ℝ`. -/
noncomputable def inhomogeneousRIGCondAdjProb (P₂ : Measure ℝ) (n m : ℕ)
    (x : Fin m → ℝ) (y₀ : ℝ) (u₀ : Fin m → ℝ) : ℝ :=
  ∫ y : ℝ, (1 - ∏ i : Fin m,
    if u₀ i < inhomogeneousEdgeProb (x i) y₀ n m then 1 - inhomogeneousEdgeProb (x i) y n m
    else 1) ∂P₂

/-- Definitional unfolding of `ProbabilityTheory.inhomogeneousRIGCondAdjProb`. -/
theorem inhomogeneousRIGCondAdjProb_def (P₂ : Measure ℝ) (n m : ℕ)
    (x : Fin m → ℝ) (y₀ : ℝ) (u₀ : Fin m → ℝ) :
    inhomogeneousRIGCondAdjProb P₂ n m x y₀ u₀ =
      ∫ y : ℝ, (1 - ∏ i : Fin m,
        if u₀ i < inhomogeneousEdgeProb (x i) y₀ n m then 1 - inhomogeneousEdgeProb (x i) y n m
        else 1) ∂P₂ := rfl

/-- With `m = 0` features, the conditional adjacency probability vanishes identically. -/
@[simp]
theorem inhomogeneousRIGCondAdjProb_zero_m (P₂ : Measure ℝ) (n : ℕ)
    (x : Fin 0 → ℝ) (y₀ : ℝ) (u₀ : Fin 0 → ℝ) :
    inhomogeneousRIGCondAdjProb P₂ n 0 x y₀ u₀ = 0 := by
  simp [inhomogeneousRIGCondAdjProb_def]

private lemma measurable_condAdjIntegrand (n m : ℕ) :
    Measurable fun p : ((Fin m → ℝ) × ℝ × (Fin m → ℝ)) × ℝ ↦
      (1 : ℝ) - ∏ i : Fin m,
        if p.1.2.2 i < inhomogeneousEdgeProb (p.1.1 i) p.1.2.1 n m then
          1 - inhomogeneousEdgeProb (p.1.1 i) p.2 n m
        else 1 := by
  refine measurable_const.sub (Finset.measurable_prod Finset.univ fun i _ ↦ ?_)
  have h1 : Measurable fun p : ((Fin m → ℝ) × ℝ × (Fin m → ℝ)) × ℝ ↦
      inhomogeneousEdgeProb (p.1.1 i) p.1.2.1 n m :=
    (measurable_inhomogeneousEdgeProb n m).comp
      (show Measurable fun p : ((Fin m → ℝ) × ℝ × (Fin m → ℝ)) × ℝ ↦
        (p.1.1 i, p.1.2.1) by fun_prop)
  have hcond : MeasurableSet {p : ((Fin m → ℝ) × ℝ × (Fin m → ℝ)) × ℝ |
      p.1.2.2 i < inhomogeneousEdgeProb (p.1.1 i) p.1.2.1 n m} :=
    measurableSet_lt
      (show Measurable fun p : ((Fin m → ℝ) × ℝ × (Fin m → ℝ)) × ℝ ↦ p.1.2.2 i by fun_prop) h1
  have h2 : Measurable fun p : ((Fin m → ℝ) × ℝ × (Fin m → ℝ)) × ℝ ↦
      1 - inhomogeneousEdgeProb (p.1.1 i) p.2 n m :=
    measurable_const.sub ((measurable_inhomogeneousEdgeProb n m).comp
      (show Measurable fun p : ((Fin m → ℝ) × ℝ × (Fin m → ℝ)) × ℝ ↦
        (p.1.1 i, p.2) by fun_prop))
  exact Measurable.ite hcond h2 measurable_const

/-- Measurability of `inhomogeneousRIGCondAdjProb` as a function of `(x, y₀, u₀)`. -/
theorem measurable_inhomogeneousRIGCondAdjProb (P₂ : Measure ℝ) [SFinite P₂] (n m : ℕ) :
    Measurable fun p : (Fin m → ℝ) × ℝ × (Fin m → ℝ) ↦
      inhomogeneousRIGCondAdjProb P₂ n m p.1 p.2.1 p.2.2 :=
  (measurable_condAdjIntegrand n m).stronglyMeasurable.integral_prod_right.measurable

/-- `inhomogeneousRIGCondAdjProb` lies in `[0, 1]` whenever `P₂` is a probability measure supported
on `[0, ∞)` and `x ≥ 0`. -/
theorem inhomogeneousRIGCondAdjProb_mem_Icc {P₂ : Measure ℝ} [IsProbabilityMeasure P₂]
    (hP₂ : P₂ (Set.Iio 0) = 0) (n m : ℕ) {x : Fin m → ℝ} (hx : ∀ i, 0 ≤ x i)
    (y₀ : ℝ) (u₀ : Fin m → ℝ) :
    inhomogeneousRIGCondAdjProb P₂ n m x y₀ u₀ ∈ Set.Icc (0 : ℝ) 1 := by
  have hae : ∀ᵐ y ∂P₂, 0 ≤ y := by rw [ae_iff]; convert hP₂ using 2; ext y; simp
  have hbound : ∀ᵐ y ∂P₂,
      (1 - ∏ i : Fin m,
        if u₀ i < inhomogeneousEdgeProb (x i) y₀ n m then
          1 - inhomogeneousEdgeProb (x i) y n m
        else 1) ∈ Set.Icc (0 : ℝ) 1 := hae.mono fun y hy ↦ by
    have hprod_nn : 0 ≤ ∏ i : Fin m,
        if u₀ i < inhomogeneousEdgeProb (x i) y₀ n m then
          1 - inhomogeneousEdgeProb (x i) y n m
        else 1 := Finset.prod_nonneg fun i _ ↦ by
      split_ifs
      · exact sub_nonneg.mpr (inhomogeneousEdgeProb_le_one (x i) y n m)
      · exact zero_le_one
    have hprod_le : ∏ i : Fin m,
        (if u₀ i < inhomogeneousEdgeProb (x i) y₀ n m then
          1 - inhomogeneousEdgeProb (x i) y n m
        else 1) ≤ 1 := Finset.prod_le_one₀
      (fun i _ ↦ by
        split_ifs
        · exact sub_nonneg.mpr (inhomogeneousEdgeProb_le_one (x i) y n m)
        · exact zero_le_one)
      (fun i _ ↦ by
        split_ifs
        · linarith [inhomogeneousEdgeProb_nonneg (hx i) hy (n := n) (m := m)]
        · exact le_rfl)
    exact ⟨by linarith, by linarith⟩
  have hint : Integrable (fun y : ℝ ↦ 1 - ∏ i : Fin m,
      if u₀ i < inhomogeneousEdgeProb (x i) y₀ n m then
        1 - inhomogeneousEdgeProb (x i) y n m
      else 1) P₂ := by
    have hm : Measurable fun y : ℝ ↦ 1 - ∏ i : Fin m,
        if u₀ i < inhomogeneousEdgeProb (x i) y₀ n m then
          1 - inhomogeneousEdgeProb (x i) y n m
        else 1 :=
      (measurable_condAdjIntegrand n m).comp
        ((measurable_const (a := (x, y₀, u₀))).prodMk measurable_id)
    exact Integrable.of_mem_Icc 0 1 hm.aemeasurable hbound
  refine ⟨integral_nonneg_of_ae (hbound.mono fun y hy ↦ hy.1), ?_⟩
  calc inhomogeneousRIGCondAdjProb P₂ n m x y₀ u₀
      ≤ ∫ _ : ℝ, (1 : ℝ) ∂P₂ :=
        integral_mono_ae hint (integrable_const (1 : ℝ)) (hbound.mono fun y hy ↦ hy.2)
    _ = 1 := by simp

/-- **Exact PGF representation of `inhomogeneousRIGDegreeLaw`**: for `n ≥ 1`, `P₁, P₂` probability
measures supported on `[0, ∞)`, and any `t ∈ ℝ`,
$$\mathrm{pgf}(d_{n, m}, t) = \int \bigl(1 - (1 - t) q(x, y_0, u_0)\bigr)^{n - 1}\,
  \mathrm{d}(P_1^{\otimes m} \otimes P_2 \otimes \mathrm{Unif}(0, 1)^{\otimes m}).$$ -/
theorem pgf_inhomogeneousRIGDegreeLaw_eq {P₁ P₂ : Measure ℝ}
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    (hP₁ : P₁ (Set.Iio 0) = 0) (hP₂ : P₂ (Set.Iio 0) = 0)
    {n : ℕ} (hn : 0 < n) (m : ℕ) (t : ℝ) :
    TauCeti.Probability.pgf id (inhomogeneousRIGDegreeLaw P₁ P₂ n m ⟨0, hn⟩) t =
      ∫ p : (Fin m → ℝ) × ℝ × (Fin m → ℝ),
        (1 - (1 - t) * inhomogeneousRIGCondAdjProb P₂ n m p.1 p.2.1 p.2.2) ^ (n - 1)
      ∂((Measure.pi fun _ : Fin m ↦ P₁).prod
        (P₂.prod (Measure.pi fun _ : Fin m ↦ TauCeti.Probability.uniformMeasure 0 1))) := by
  let μU : Measure ℝ := TauCeti.Probability.uniformMeasure 0 1
  let μX : Measure (Fin m → ℝ) := Measure.pi fun _ : Fin m ↦ P₁
  let μU0 : Measure (Fin m → ℝ) := Measure.pi fun _ : Fin m ↦ μU
  let μBase : Measure ((Fin m → ℝ) × ℝ × (Fin m → ℝ)) := μX.prod (P₂.prod μU0)
  let μOne : Measure (ℝ × (Fin m → ℝ)) := P₂.prod μU0
  let μRest : Measure (Fin (n - 1) → ℝ × (Fin m → ℝ)) := Measure.pi fun _ : Fin (n - 1) ↦ μOne
  -- Equivalence re-indexing `(Fin n → ℝ)` and `(Fin m × Fin n → ℝ)` into vertex `0` and
  -- `Fin (n - 1)`.
  let eFin : Fin n ≃ Option (Fin (n - 1)) :=
    (finCongr (Nat.succ_pred_eq_of_pos hn).symm).trans (finSuccEquiv (n - 1))
  let toProd : ((Fin m → ℝ) × ℝ × (Fin m → ℝ)) × (Fin (n - 1) → ℝ × (Fin m → ℝ)) →
      (Fin m → ℝ) × (Fin n → ℝ) × (Fin m × Fin n → ℝ) :=
    fun z ↦
      (z.1.1,
        fun j ↦ Option.elim' z.1.2.1 (fun k ↦ (z.2 k).1) (eFin j),
        fun ij ↦ Option.elim' (z.1.2.2 ij.1) (fun k ↦ (z.2 k).2 ij.1) (eFin ij.2))
  have htoProd_meas : Measurable toProd := by
    refine Measurable.prodMk (measurable_fst.comp measurable_fst) (Measurable.prodMk ?_ ?_)
    · refine measurable_pi_iff.mpr fun j ↦ ?_
      cases eFin j with
      | none => exact measurable_fst.comp (measurable_snd.comp measurable_fst)
      | some k => exact measurable_fst.comp ((measurable_pi_apply k).comp measurable_snd)
    · refine measurable_pi_iff.mpr fun ij ↦ ?_
      cases eFin ij.2 with
      | none =>
          exact (measurable_pi_apply ij.1).comp
            (measurable_snd.comp (measurable_snd.comp measurable_fst))
      | some k =>
          exact (measurable_pi_apply ij.1).comp
            (measurable_snd.comp ((measurable_pi_apply k).comp measurable_snd))
  -- `toProd` pushes `μBase.prod μRest` to `inhomogeneousThresholdProdMeasure P₁ P₂ n m`.
  have htoProd_mp : MeasurePreserving toProd (μBase.prod μRest)
      (inhomogeneousThresholdProdMeasure P₁ P₂ n m) := by
    refine ⟨htoProd_meas, ?_⟩
    rw [inhomogeneousThresholdProdMeasure_def]
    symm
    refine Measure.prod_eq fun A B hA hB ↦ ?_
    rw [Measure.map_apply htoProd_meas (hA.prod hB)]
    let toYU : (ℝ × (Fin m → ℝ)) × (Fin (n - 1) → ℝ × (Fin m → ℝ)) →
        (Fin n → ℝ) × (Fin m × Fin n → ℝ) :=
      fun w ↦
        (fun j ↦ Option.elim' w.1.1 (fun k ↦ (w.2 k).1) (eFin j),
          fun ij ↦ Option.elim' (w.1.2 ij.1) (fun k ↦ (w.2 k).2 ij.1) (eFin ij.2))
    have htoYU_meas : Measurable toYU := by
      refine Measurable.prodMk (measurable_pi_iff.mpr fun j ↦ ?_)
        (measurable_pi_iff.mpr fun ij ↦ ?_)
      · cases eFin j with
        | none => exact measurable_fst.comp measurable_fst
        | some k => exact measurable_fst.comp ((measurable_pi_apply k).comp measurable_snd)
      · cases eFin ij.2 with
        | none => exact (measurable_pi_apply ij.1).comp (measurable_snd.comp measurable_fst)
        | some k =>
            exact (measurable_pi_apply ij.1).comp
              (measurable_snd.comp ((measurable_pi_apply k).comp measurable_snd))
    have htoYU_map : (μOne.prod μRest).map toYU =
        (Measure.pi fun _ : Fin n ↦ P₂).prod (Measure.pi fun _ : Fin m × Fin n ↦ μU) := by
      let assemble : (ℝ × (Fin m → ℝ)) × (Fin (n - 1) → ℝ × (Fin m → ℝ)) →
          Fin n → ℝ × (Fin m → ℝ) :=
        fun w j ↦ Option.elim' w.1 (fun k ↦ w.2 k) (eFin j)
      have hassemble_meas : Measurable assemble := by
        refine measurable_pi_iff.mpr fun j ↦ ?_
        dsimp only [assemble]
        cases eFin j with
        | none => exact measurable_fst
        | some k => exact (measurable_pi_apply k).comp measurable_snd
      have hassemble_map : (μOne.prod μRest).map assemble = Measure.pi fun _ : Fin n ↦ μOne := by
        symm
        refine Measure.pi_eq fun s hs ↦ ?_
        rw [Measure.map_apply hassemble_meas (MeasurableSet.univ_pi hs)]
        have hpre : assemble ⁻¹' Set.univ.pi s =
            s (eFin.symm none) ×ˢ Set.univ.pi fun k : Fin (n - 1) ↦ s (eFin.symm (some k)) := by
          ext ⟨w1, w2⟩
          simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod, assemble]
          constructor
          · intro h
            refine ⟨by simpa using h (eFin.symm none),
              fun k ↦ by simpa using h (eFin.symm (some k))⟩
          · rintro ⟨h0, hk⟩ j
            cases hj : eFin j with
            | none =>
                have : j = eFin.symm none := eFin.injective (by simp [hj])
                simpa [this] using h0
            | some k =>
                have : j = eFin.symm (some k) := eFin.injective (by simp [hj])
                simpa [this] using hk k
        rw [hpre, Measure.prod_prod, Measure.pi_pi]
        have hprod : ∏ j : Fin n, μOne (s j) =
            μOne (s (eFin.symm none)) * ∏ k : Fin (n - 1), μOne (s (eFin.symm (some k))) := by
          rw [← eFin.symm.prod_comp (fun j ↦ μOne (s j)), Fintype.prod_option]
        exact hprod.symm
      let split : (Fin n → ℝ × (Fin m → ℝ)) → (Fin n → ℝ) × (Fin n → Fin m → ℝ) :=
        fun f ↦ (fun j ↦ (f j).1, fun j ↦ (f j).2)
      have hsplit_mp : MeasurePreserving split (Measure.pi fun _ : Fin n ↦ μOne)
          ((Measure.pi fun _ : Fin n ↦ P₂).prod (Measure.pi fun _ : Fin n ↦ μU0)) :=
        measurePreserving_arrowProdEquivProdArrow ℝ (Fin m → ℝ) (Fin n)
          (fun _ : Fin n ↦ P₂) (fun _ : Fin n ↦ μU0)
      let uncurryU : (Fin n → Fin m → ℝ) → (Fin m × Fin n → ℝ) := fun f ij ↦ f ij.2 ij.1
      have huncurry_meas : Measurable uncurryU :=
        measurable_pi_iff.mpr fun ij ↦
          (measurable_pi_apply ij.1).comp (measurable_pi_apply ij.2)
      have huncurry_map : (Measure.pi fun _ : Fin n ↦ μU0).map uncurryU =
          Measure.pi fun _ : Fin m × Fin n ↦ μU := by
        symm
        refine Measure.pi_eq fun s hs ↦ ?_
        rw [Measure.map_apply huncurry_meas (MeasurableSet.univ_pi hs)]
        have hpre : uncurryU ⁻¹' Set.univ.pi s =
            Set.univ.pi fun j : Fin n ↦ Set.univ.pi fun i : Fin m ↦ s (i, j) := by
          ext f
          simp only [Set.mem_preimage, Set.mem_univ_pi, Prod.forall, uncurryU]
          exact ⟨fun h j i ↦ h i j, fun h i j ↦ h j i⟩
        rw [hpre, Measure.pi_pi]
        have hpi_each : ∀ j : Fin n,
            μU0 (Set.univ.pi fun i : Fin m ↦ s (i, j)) = ∏ i : Fin m, μU (s (i, j)) :=
          fun j ↦ Measure.pi_pi _ _
        simp_rw [hpi_each]
        rw [Fintype.prod_prod_type_right]
      have hcomp : toYU = Prod.map id uncurryU ∘ split ∘ assemble := by
        funext w
        refine Prod.ext ?_ ?_
        · funext j; simp only [toYU, Function.comp_apply, Prod.map_apply, id_eq, split, assemble]
          cases eFin j <;> rfl
        · funext ⟨i, j⟩
          simp only [toYU, Function.comp_apply, Prod.map_apply, id_eq, uncurryU, split, assemble]
          cases eFin j <;> rfl
      have hprod_map :
          ((Measure.pi fun _ : Fin n ↦ P₂).prod (Measure.pi fun _ : Fin n ↦ μU0)).map
            (Prod.map id uncurryU) =
          (Measure.pi fun _ : Fin n ↦ P₂).prod (Measure.pi fun _ : Fin m × Fin n ↦ μU) := by
        rw [← Measure.map_prod_map _ _ measurable_id huncurry_meas, Measure.map_id, huncurry_map]
      rw [hcomp, ← Measure.map_map (measurable_id.prodMap huncurry_meas)
          (hsplit_mp.measurable.comp hassemble_meas),
        ← Measure.map_map hsplit_mp.measurable hassemble_meas, hassemble_map, hsplit_mp.map_eq,
        hprod_map]
    have hpre_assoc : toProd ⁻¹' (A ×ˢ B) =
        (MeasurableEquiv.prodAssoc (α := Fin m → ℝ) (β := ℝ × (Fin m → ℝ))
          (γ := Fin (n - 1) → ℝ × (Fin m → ℝ))) ⁻¹' (A ×ˢ (toYU ⁻¹' B)) := by
      ext ⟨⟨x, y, u⟩, r⟩; rfl
    have hmp_assoc := measurePreserving_prodAssoc μX μOne μRest
    rw [hpre_assoc, hmp_assoc.measure_preimage (hA.prod (htoYU_meas hB)).nullMeasurableSet,
      Measure.prod_prod, ← Measure.map_apply htoYU_meas hB, htoYU_map]
  -- Express `pgf` as an integral over `μBase.prod μRest`.
  have hdeg_eq : ∀ z : ((Fin m → ℝ) × ℝ × (Fin m → ℝ)) × (Fin (n - 1) → ℝ × (Fin m → ℝ)),
      ((SimpleGraph.inhomogeneousBipartiteToSimpleGraph
          (inhomogeneousThresholdBipartite (toProd z).1 (toProd z).2.1
            (Function.curry (toProd z).2.2))).neighborSet ⟨0, hn⟩).ncard =
        ∑ k : Fin (n - 1),
          if ∃ i : Fin m, z.1.2.2 i < inhomogeneousEdgeProb (z.1.1 i) z.1.2.1 n m ∧
              (z.2 k).2 i < inhomogeneousEdgeProb (z.1.1 i) (z.2 k).1 n m
          then (1 : ℕ) else 0 := by
    intro z
    rw [SimpleGraph.ncard_neighborSet, ← SimpleGraph.card_neighborFinset_eq_degree]
    have he0 : eFin ⟨0, hn⟩ = none := by
      simp [eFin, finCongr, finSuccEquiv]
    have hbij : ((SimpleGraph.inhomogeneousBipartiteToSimpleGraph
          (inhomogeneousThresholdBipartite (toProd z).1 (toProd z).2.1
            (Function.curry (toProd z).2.2))).neighborFinset ⟨0, hn⟩).card =
        (Finset.univ.filter fun k : Fin (n - 1) ↦
          ∃ i : Fin m, z.1.2.2 i < inhomogeneousEdgeProb (z.1.1 i) z.1.2.1 n m ∧
            (z.2 k).2 i < inhomogeneousEdgeProb (z.1.1 i) (z.2 k).1 n m).card := by
      refine Finset.card_bij (fun v hv ↦ Option.get (eFin v) ?_) ?_ ?_ ?_
      · rw [Option.isSome_iff_ne_none]
        intro hnone
        have hvne : v ≠ ⟨0, hn⟩ := (SimpleGraph.mem_neighborFinset _ _ _ |>.mp hv).1.symm
        exact hvne (eFin.injective (hnone.trans he0.symm))
      · intro v hv
        simp only [SimpleGraph.mem_neighborFinset,
          SimpleGraph.inhomogeneousBipartiteToSimpleGraph_adj,
          inhomogeneousThresholdBipartite_apply, Function.curry_apply,
          Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
        rcases hv.2 with ⟨i, h0, hv'⟩
        have hsome : ∃ k, eFin v = some k := Option.ne_none_iff_exists'.mp fun hnone ↦
          hv.1 (eFin.injective (he0.trans hnone.symm))
        rcases hsome with ⟨k, hk⟩
        refine ⟨i, ?_, ?_⟩
        · simpa [toProd, he0] using h0
        · simpa [toProd, hk] using hv'
      · intro v₁ hv₁ v₂ hv₂ hEq
        have h1 : (eFin v₁).isSome := Option.isSome_iff_ne_none.mpr fun hnone ↦
          (SimpleGraph.mem_neighborFinset _ _ _ |>.mp hv₁).1.symm
            (eFin.injective (hnone.trans he0.symm))
        have h2 : (eFin v₂).isSome := Option.isSome_iff_ne_none.mpr fun hnone ↦
          (SimpleGraph.mem_neighborFinset _ _ _ |>.mp hv₂).1.symm
            (eFin.injective (hnone.trans he0.symm))
        exact eFin.injective (by rw [← Option.some_get h1, ← Option.some_get h2, hEq])
      · intro k hk
        refine ⟨eFin.symm (some k), ?_, by simp⟩
        simp only [SimpleGraph.mem_neighborFinset,
          SimpleGraph.inhomogeneousBipartiteToSimpleGraph_adj,
          inhomogeneousThresholdBipartite_apply, Function.curry_apply,
          Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
        refine ⟨fun hEq ↦ by
            have := congrArg eFin hEq
            simp [he0] at this, ?_⟩
        rcases hk with ⟨i, h0, hk'⟩
        exact ⟨i, by simpa [toProd, he0] using h0, by simpa [toProd] using hk'⟩
    rw [hbij, Finset.card_filter]
  -- Measurability of the event `{z | k is adjacent to 0}` on `μBase.prod μRest`.
  have hmeas_adj_k : ∀ k : Fin (n - 1), MeasurableSet {z :
      ((Fin m → ℝ) × ℝ × (Fin m → ℝ)) × (Fin (n - 1) → ℝ × (Fin m → ℝ)) |
      ∃ i : Fin m, z.1.2.2 i < inhomogeneousEdgeProb (z.1.1 i) z.1.2.1 n m ∧
        (z.2 k).2 i < inhomogeneousEdgeProb (z.1.1 i) (z.2 k).1 n m} := by
    intro k
    have heq : {z : ((Fin m → ℝ) × ℝ × (Fin m → ℝ)) × (Fin (n - 1) → ℝ × (Fin m → ℝ)) |
        ∃ i : Fin m, z.1.2.2 i < inhomogeneousEdgeProb (z.1.1 i) z.1.2.1 n m ∧
          (z.2 k).2 i < inhomogeneousEdgeProb (z.1.1 i) (z.2 k).1 n m} =
        ⋃ i : Fin m,
          {z | z.1.2.2 i < inhomogeneousEdgeProb (z.1.1 i) z.1.2.1 n m} ∩
          {z | (z.2 k).2 i < inhomogeneousEdgeProb (z.1.1 i) (z.2 k).1 n m} := by
      ext z; simp
    rw [heq]
    refine MeasurableSet.iUnion fun i ↦ MeasurableSet.inter ?_ ?_
    · have hp1 : Measurable fun z :
          ((Fin m → ℝ) × ℝ × (Fin m → ℝ)) × (Fin (n - 1) → ℝ × (Fin m → ℝ)) ↦
          inhomogeneousEdgeProb (z.1.1 i) z.1.2.1 n m :=
        (measurable_inhomogeneousEdgeProb n m).comp
          (show Measurable fun z :
              ((Fin m → ℝ) × ℝ × (Fin m → ℝ)) × (Fin (n - 1) → ℝ × (Fin m → ℝ)) ↦
            (z.1.1 i, z.1.2.1) by fun_prop)
      exact measurableSet_lt
        (show Measurable fun z :
            ((Fin m → ℝ) × ℝ × (Fin m → ℝ)) × (Fin (n - 1) → ℝ × (Fin m → ℝ)) ↦
          z.1.2.2 i by fun_prop) hp1
    · have hp2 : Measurable fun z :
          ((Fin m → ℝ) × ℝ × (Fin m → ℝ)) × (Fin (n - 1) → ℝ × (Fin m → ℝ)) ↦
          inhomogeneousEdgeProb (z.1.1 i) (z.2 k).1 n m :=
        (measurable_inhomogeneousEdgeProb n m).comp
          (show Measurable fun z :
              ((Fin m → ℝ) × ℝ × (Fin m → ℝ)) × (Fin (n - 1) → ℝ × (Fin m → ℝ)) ↦
            (z.1.1 i, (z.2 k).1) by fun_prop)
      exact measurableSet_lt
        (show Measurable fun z :
            ((Fin m → ℝ) × ℝ × (Fin m → ℝ)) × (Fin (n - 1) → ℝ × (Fin m → ℝ)) ↦
          (z.2 k).2 i by fun_prop) hp2
  have hmeas_sum : Measurable fun z :
      ((Fin m → ℝ) × ℝ × (Fin m → ℝ)) × (Fin (n - 1) → ℝ × (Fin m → ℝ)) ↦
      ∑ k : Fin (n - 1),
        if ∃ i : Fin m, z.1.2.2 i < inhomogeneousEdgeProb (z.1.1 i) z.1.2.1 n m ∧
            (z.2 k).2 i < inhomogeneousEdgeProb (z.1.1 i) (z.2 k).1 n m
        then (1 : ℕ) else 0 :=
    Finset.measurable_sum Finset.univ fun k _ ↦
      Measurable.ite (hmeas_adj_k k) measurable_const measurable_const
  -- Rewrite `pgf` via `htoProd_mp`, Fubini, and product factorization over `Fin (n - 1)`.
  have hlaw : inhomogeneousRIGDegreeLaw P₁ P₂ n m ⟨0, hn⟩ =
      (μBase.prod μRest).map fun z ↦ ∑ k : Fin (n - 1),
        if ∃ i : Fin m, z.1.2.2 i < inhomogeneousEdgeProb (z.1.1 i) z.1.2.1 n m ∧
            (z.2 k).2 i < inhomogeneousEdgeProb (z.1.1 i) (z.2 k).1 n m
        then (1 : ℕ) else 0 := by
    rw [inhomogeneousRIGDegreeLaw_eq_map_ncard, inhomogeneousRIGMeasure_def,
      inhomogeneousRIGBipartiteMeasure_def, ← htoProd_mp.map_eq,
      Measure.map_map (measurable_of_finite _)
        SimpleGraph.measurable_inhomogeneousBipartiteToSimpleGraph,
      Measure.map_map
        ((measurable_of_finite _).comp SimpleGraph.measurable_inhomogeneousBipartiteToSimpleGraph)
        (measurable_inhomogeneousThresholdBipartite n m),
      Measure.map_map (((measurable_of_finite _).comp
        SimpleGraph.measurable_inhomogeneousBipartiteToSimpleGraph).comp
        (measurable_inhomogeneousThresholdBipartite n m)) htoProd_meas]
    congr 1
    funext z
    exact hdeg_eq z
  rw [TauCeti.Probability.pgf_def, hlaw, integral_map hmeas_sum.aemeasurable (by fun_prop)]
  simp only [id_eq]
  have hpow_prod (z : ((Fin m → ℝ) × ℝ × (Fin m → ℝ)) × (Fin (n - 1) → ℝ × (Fin m → ℝ))) :
      t ^ (∑ k : Fin (n - 1),
          if ∃ i : Fin m, z.1.2.2 i < inhomogeneousEdgeProb (z.1.1 i) z.1.2.1 n m ∧
              (z.2 k).2 i < inhomogeneousEdgeProb (z.1.1 i) (z.2 k).1 n m
          then (1 : ℕ) else 0) =
        ∏ k : Fin (n - 1),
          if ∃ i : Fin m, z.1.2.2 i < inhomogeneousEdgeProb (z.1.1 i) z.1.2.1 n m ∧
              (z.2 k).2 i < inhomogeneousEdgeProb (z.1.1 i) (z.2 k).1 n m
          then t else 1 := by
    rw [← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    split_ifs <;> simp
  simp_rw [hpow_prod]
  -- Fubini over `μBase.prod μRest`.
  have hmeas_int : Measurable fun z :
      ((Fin m → ℝ) × ℝ × (Fin m → ℝ)) × (Fin (n - 1) → ℝ × (Fin m → ℝ)) ↦
      ∏ k : Fin (n - 1),
        if ∃ i : Fin m, z.1.2.2 i < inhomogeneousEdgeProb (z.1.1 i) z.1.2.1 n m ∧
            (z.2 k).2 i < inhomogeneousEdgeProb (z.1.1 i) (z.2 k).1 n m
        then t else 1 :=
    Finset.measurable_prod Finset.univ fun k _ ↦
      Measurable.ite (hmeas_adj_k k) measurable_const measurable_const
  have hint_prod : Integrable (fun z :
      ((Fin m → ℝ) × ℝ × (Fin m → ℝ)) × (Fin (n - 1) → ℝ × (Fin m → ℝ)) ↦
      ∏ k : Fin (n - 1),
        if ∃ i : Fin m, z.1.2.2 i < inhomogeneousEdgeProb (z.1.1 i) z.1.2.1 n m ∧
            (z.2 k).2 i < inhomogeneousEdgeProb (z.1.1 i) (z.2 k).1 n m
        then t else 1) (μBase.prod μRest) := by
    refine Integrable.of_bound hmeas_int.aestronglyMeasurable ((max |t| 1) ^ (n - 1))
      (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_eq_abs, Finset.abs_prod]
    calc ∏ k : Fin (n - 1), |if ∃ i : Fin m,
            z.1.2.2 i < inhomogeneousEdgeProb (z.1.1 i) z.1.2.1 n m ∧
            (z.2 k).2 i < inhomogeneousEdgeProb (z.1.1 i) (z.2 k).1 n m
            then t else 1|
        ≤ ∏ _k : Fin (n - 1), max |t| 1 := by
          refine Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun k _ ↦ ?_
          split_ifs
          · exact le_max_left _ _
          · simp
      _ = (max |t| 1) ^ (n - 1) := by simp
  rw [integral_prod _ hint_prod]
  -- For a.e. `p = (x, y₀, u₀)` (specifically `∀ i, 0 ≤ x i`), evaluate the inner `μRest` integral.
  have hae_x : ∀ᵐ p ∂μBase, ∀ i : Fin m, 0 ≤ p.1 i := by
    have hset : MeasurableSet {x : Fin m → ℝ | ∀ i : Fin m, 0 ≤ x i} := by
      have : {x : Fin m → ℝ | ∀ i : Fin m, 0 ≤ x i} = ⋂ i : Fin m, {x | 0 ≤ x i} := by
        ext x; simp
      rw [this]
      exact MeasurableSet.iInter fun i ↦ measurableSet_le measurable_const (measurable_pi_apply i)
    have hpi : ∀ᵐ x ∂μX, ∀ i : Fin m, 0 ≤ x i := by
      rw [ae_all_iff]
      intro i
      have h1 : ∀ᵐ x : ℝ ∂P₁, 0 ≤ x := by rw [ae_iff]; convert hP₁ using 2; ext x; simp
      have hmp := MeasureTheory.measurePreserving_eval (fun _ : Fin m ↦ P₁) i
      exact (ae_map_iff (measurable_pi_apply i).aemeasurable
        (measurableSet_le measurable_const measurable_id)).mp (hmp.map_eq.symm ▸ h1)
    have hmp := measurePreserving_fst (μ := μX) (ν := P₂.prod μU0)
    exact (ae_map_iff measurable_fst.aemeasurable hset).mp (hmp.map_eq.symm ▸ hpi)
  refine integral_congr_ae (hae_x.mono fun p hp ↦ ?_)
  dsimp only
  -- Factor the `μRest` product integral over `k : Fin (n - 1)`.
  rw [integral_fintype_prod_eq_prod (μ := fun _ : Fin (n - 1) ↦ μOne)
      (f := fun (_ : Fin (n - 1)) (w : ℝ × (Fin m → ℝ)) ↦
        if ∃ i : Fin m, p.2.2 i < inhomogeneousEdgeProb (p.1 i) p.2.1 n m ∧
            w.2 i < inhomogeneousEdgeProb (p.1 i) w.1 n m
        then t else 1),
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  -- Evaluate the single-vertex integral over `μOne = P₂.prod μU0`.
  let f1 : ℝ × (Fin m → ℝ) → ℝ := fun w ↦
    if ∃ i : Fin m, p.2.2 i < inhomogeneousEdgeProb (p.1 i) p.2.1 n m ∧
        w.2 i < inhomogeneousEdgeProb (p.1 i) w.1 n m
    then t else 1
  have hf1_eq (w : ℝ × (Fin m → ℝ)) :
      f1 w = 1 - (1 - t) * (1 - ∏ i : Fin m,
        if p.2.2 i < inhomogeneousEdgeProb (p.1 i) p.2.1 n m then
          (if w.2 i < inhomogeneousEdgeProb (p.1 i) w.1 n m then (0 : ℝ) else 1)
        else 1) := by
    by_cases hex : ∃ i : Fin m, p.2.2 i < inhomogeneousEdgeProb (p.1 i) p.2.1 n m ∧
        w.2 i < inhomogeneousEdgeProb (p.1 i) w.1 n m
    · have hprod0 : (∏ i : Fin m,
          if p.2.2 i < inhomogeneousEdgeProb (p.1 i) p.2.1 n m then
            (if w.2 i < inhomogeneousEdgeProb (p.1 i) w.1 n m then (0 : ℝ) else 1)
          else 1) = 0 := by
        rcases hex with ⟨i, hi1, hi2⟩
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi1, hi2])
      simp [f1, hex, hprod0]
    · have hprod1 : (∏ i : Fin m,
          if p.2.2 i < inhomogeneousEdgeProb (p.1 i) p.2.1 n m then
            (if w.2 i < inhomogeneousEdgeProb (p.1 i) w.1 n m then (0 : ℝ) else 1)
          else 1) = 1 := by
        refine Finset.prod_eq_one fun i _ ↦ ?_
        split_ifs with h1 h2
        · exact absurd ⟨i, h1, h2⟩ hex
        · rfl
        · rfl
      simp [f1, hex, hprod1]
  have hf1_int : Integrable f1 (P₂.prod μU0) := by
    have hset : MeasurableSet {w : ℝ × (Fin m → ℝ) |
        ∃ i : Fin m, p.2.2 i < inhomogeneousEdgeProb (p.1 i) p.2.1 n m ∧
          w.2 i < inhomogeneousEdgeProb (p.1 i) w.1 n m} := by
      have : {w : ℝ × (Fin m → ℝ) |
          ∃ i : Fin m, p.2.2 i < inhomogeneousEdgeProb (p.1 i) p.2.1 n m ∧
            w.2 i < inhomogeneousEdgeProb (p.1 i) w.1 n m} =
          ⋃ i : Fin m,
            {w : ℝ × (Fin m → ℝ) | p.2.2 i < inhomogeneousEdgeProb (p.1 i) p.2.1 n m} ∩
            {w : ℝ × (Fin m → ℝ) | w.2 i < inhomogeneousEdgeProb (p.1 i) w.1 n m} := by
        ext w; simp
      rw [this]
      refine MeasurableSet.iUnion fun i ↦ MeasurableSet.inter ?_ ?_
      · exact MeasurableSet.const _
      · have hp : Measurable fun w : ℝ × (Fin m → ℝ) ↦
            inhomogeneousEdgeProb (p.1 i) w.1 n m :=
          (measurable_inhomogeneousEdgeProb n m).comp
            (show Measurable fun w : ℝ × (Fin m → ℝ) ↦ (p.1 i, w.1) by fun_prop)
        exact measurableSet_lt ((measurable_pi_apply i).comp measurable_snd) hp
    refine Integrable.of_bound
      (Measurable.ite hset measurable_const measurable_const).aestronglyMeasurable
      (max |t| 1) (ae_of_all _ fun w ↦ ?_)
    dsimp only [f1]
    split_ifs
    · exact le_max_left _ _
    · simp
  rw [integral_prod f1 hf1_int]
  have hae_y : ∀ᵐ y ∂P₂, 0 ≤ y := by rw [ae_iff]; convert hP₂ using 2; ext y; simp
  have hinner : ∀ᵐ y ∂P₂, (∫ u : Fin m → ℝ, f1 (y, u) ∂μU0) =
      1 - (1 - t) * (1 - ∏ i : Fin m,
        if p.2.2 i < inhomogeneousEdgeProb (p.1 i) p.2.1 n m then
          1 - inhomogeneousEdgeProb (p.1 i) y n m
        else 1) := hae_y.mono fun y hy ↦ by
    have hcongr : (fun u : Fin m → ℝ ↦ f1 (y, u)) = fun u ↦
        1 - (1 - t) * (1 - ∏ i : Fin m,
          if p.2.2 i < inhomogeneousEdgeProb (p.1 i) p.2.1 n m then
            (if u i < inhomogeneousEdgeProb (p.1 i) y n m then (0 : ℝ) else 1)
          else 1) := funext fun u ↦ hf1_eq (y, u)
    rw [hcongr]
    let gU : (Fin m → ℝ) → ℝ := fun u ↦ ∏ i : Fin m,
        if p.2.2 i < inhomogeneousEdgeProb (p.1 i) p.2.1 n m then
          (if u i < inhomogeneousEdgeProb (p.1 i) y n m then (0 : ℝ) else 1)
        else 1
    have hprod_int : Integrable gU μU0 := by
      have hm : Measurable gU :=
        Finset.measurable_prod Finset.univ fun i _ ↦ by
          by_cases h1 : p.2.2 i < inhomogeneousEdgeProb (p.1 i) p.2.1 n m
          · simp only [h1, ↓reduceIte]
            exact Measurable.ite (measurableSet_lt (measurable_pi_apply i) measurable_const)
              measurable_const measurable_const
          · simp only [h1, ↓reduceIte]; exact measurable_const
      refine Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun u ↦ ?_)
      rw [Real.norm_eq_abs, Finset.abs_prod]
      exact Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ by split_ifs <;> simp
    have hsub_int : Integrable (fun u ↦ (1 : ℝ) - gU u) μU0 :=
      (integrable_const (1 : ℝ)).sub hprod_int
    change ∫ u : Fin m → ℝ, (1 : ℝ) - (1 - t) * (1 - gU u) ∂μU0 = _
    rw [integral_sub (integrable_const (1 : ℝ)) (hsub_int.const_mul (1 - t)),
      integral_const_mul, integral_sub (integrable_const (1 : ℝ)) hprod_int,
      integral_const, probReal_univ, one_smul]
    congr 2
    have hgU_int : ∫ u, gU u ∂μU0 = ∏ i : Fin m, ∫ ui : ℝ,
        (if p.2.2 i < inhomogeneousEdgeProb (p.1 i) p.2.1 n m then
          (if ui < inhomogeneousEdgeProb (p.1 i) y n m then (0 : ℝ) else 1)
        else 1) ∂μU :=
      integral_fintype_prod_eq_prod (μ := fun _ : Fin m ↦ μU)
        (f := fun i (ui : ℝ) ↦
          if p.2.2 i < inhomogeneousEdgeProb (p.1 i) p.2.1 n m then
            (if ui < inhomogeneousEdgeProb (p.1 i) y n m then (0 : ℝ) else 1)
          else 1)
    rw [hgU_int]
    congr 1
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    by_cases h1 : p.2.2 i < inhomogeneousEdgeProb (p.1 i) p.2.1 n m
    · simp only [h1, ↓reduceIte]
      have hsplit : (fun ui : ℝ ↦
            if ui < inhomogeneousEdgeProb (p.1 i) y n m then (0 : ℝ) else 1) =
          fun ui ↦ 1 - (Set.Iio (inhomogeneousEdgeProb (p.1 i) y n m)).indicator
            (fun _ : ℝ ↦ (1 : ℝ)) ui := by
        funext ui; simp only [Set.indicator_apply, Set.mem_Iio]; split_ifs <;> norm_num
      have hind_int : Integrable ((Set.Iio (inhomogeneousEdgeProb (p.1 i) y n m)).indicator
          (fun _ : ℝ ↦ (1 : ℝ))) μU :=
        (integrable_const (1 : ℝ)).indicator measurableSet_Iio
      rw [hsplit, integral_sub (integrable_const (1 : ℝ)) hind_int,
        integral_const, probReal_univ, one_smul, integral_indicator_const _ measurableSet_Iio,
        smul_eq_mul, mul_one]
      congr 1
      exact uniformMeasure_zero_one_real_Iio
        (inhomogeneousEdgeProb_nonneg (hp i) hy) (inhomogeneousEdgeProb_le_one (p.1 i) y n m)
    · simp [h1]
  rw [integral_congr_ae hinner]
  have hcond_int : Integrable (fun y : ℝ ↦ 1 - ∏ i : Fin m,
      if p.2.2 i < inhomogeneousEdgeProb (p.1 i) p.2.1 n m then
        1 - inhomogeneousEdgeProb (p.1 i) y n m
      else 1) P₂ := by
    have hm : Measurable fun y : ℝ ↦ 1 - ∏ i : Fin m,
        if p.2.2 i < inhomogeneousEdgeProb (p.1 i) p.2.1 n m then
          1 - inhomogeneousEdgeProb (p.1 i) y n m
        else 1 :=
      (measurable_condAdjIntegrand n m).comp ((measurable_const (a := p)).prodMk measurable_id)
    refine Integrable.of_mem_Icc 0 1 hm.aemeasurable (hae_y.mono fun y hy ↦ ?_)
    have hprod_nn : 0 ≤ ∏ i : Fin m,
        if p.2.2 i < inhomogeneousEdgeProb (p.1 i) p.2.1 n m then
          1 - inhomogeneousEdgeProb (p.1 i) y n m
        else 1 := Finset.prod_nonneg fun i _ ↦ by
      split_ifs
      · exact sub_nonneg.mpr (inhomogeneousEdgeProb_le_one (p.1 i) y n m)
      · exact zero_le_one
    have hprod_le : ∏ i : Fin m,
        (if p.2.2 i < inhomogeneousEdgeProb (p.1 i) p.2.1 n m then
          1 - inhomogeneousEdgeProb (p.1 i) y n m
        else 1) ≤ 1 := Finset.prod_le_one₀
      (fun i _ ↦ by
        split_ifs
        · exact sub_nonneg.mpr (inhomogeneousEdgeProb_le_one (p.1 i) y n m)
        · exact zero_le_one)
      (fun i _ ↦ by
        split_ifs
        · linarith [inhomogeneousEdgeProb_nonneg (hp i) hy (n := n) (m := m)]
        · exact le_rfl)
    exact ⟨by linarith, by linarith⟩
  rw [integral_sub (integrable_const _) (hcond_int.const_mul _), integral_const_mul,
    integral_const, probReal_univ, one_smul, inhomogeneousRIGCondAdjProb_def]

end ExactPGF

end ProbabilityTheory
