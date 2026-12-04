module

public import PaperLib.Statistics.Clustering.Standardization
public import TauCeti.Data.Fin.Tuple.OrderStatistic

/-!
# Central Order-Statistic Sample Median and Finite-Sample Mean Bounds

This module develops the central order-statistic sample median
`ProbabilityTheory.centralSampleMedian` of a nonempty finite real tuple `x : Fin K → ℝ`
(`[NeZero K]`), defined directly on top of `TauCeti.orderStatistic` as the midpoint of the two
central order statistics at ranks `⌊(K - 1) / 2⌋` and `⌊K / 2⌋`, together with extremal and linear
properties of `ProbabilityTheory.sampleMean` extending
`PaperLib.Statistics.Clustering.Standardization`.

## Main declarations

- `ProbabilityTheory.centralSampleMedian`, `ProbabilityTheory.centralSampleMedian_def`: central
  order-statistic sample median of a nonempty finite real sample.
- `ProbabilityTheory.centralSampleMedian_const`,
  `ProbabilityTheory.centralSampleMedian_comp_perm`, `ProbabilityTheory.centralSampleMedian_mono`,
  `ProbabilityTheory.centralSampleMedian_affine`, `ProbabilityTheory.centralSampleMedian_add_const`,
  `ProbabilityTheory.centralSampleMedian_smul`, `ProbabilityTheory.centralSampleMedian_neg`:
  permutation invariance, monotonicity, positive affine equivariance, and sign antisymmetry.
- `ProbabilityTheory.centralSampleMedian_two_mul_add_one`,
  `ProbabilityTheory.centralSampleMedian_two_mul`, `ProbabilityTheory.centralSampleMedian_fin_one`,
  `ProbabilityTheory.centralSampleMedian_fin_two`,
  `ProbabilityTheory.centralSampleMedian_fin_two_eq_sampleMean`: odd/even rank specializations and
  small-sample evaluations.
- `ProbabilityTheory.le_centralSampleMedian_of_forall_le`,
  `ProbabilityTheory.centralSampleMedian_le_of_forall_le`,
  `ProbabilityTheory.centralSampleMedian_pos_of_forall_pos`,
  `ProbabilityTheory.centralSampleMedian_nonneg_of_forall_nonneg`,
  `ProbabilityTheory.measurable_centralSampleMedian`: range bracketing, sign preservation, and
  Borel measurability.
- `ProbabilityTheory.exists_centralSampleMedian_sub_ne`,
  `ProbabilityTheory.exists_centralSampleMedian_ne_sampleMean`: nontrivial `Fin 3` witnesses showing
  non-additivity of the sample median and its separation from the sample mean.
- `ProbabilityTheory.le_sampleMean_of_forall_le`, `ProbabilityTheory.sampleMean_le_of_forall_le`,
  `ProbabilityTheory.sampleMean_pos_of_forall_pos`,
  `ProbabilityTheory.sampleMean_nonneg_of_forall_nonneg`, `ProbabilityTheory.sampleMean_mono`,
  `ProbabilityTheory.sampleMean_add`, `ProbabilityTheory.sampleMean_neg`,
  `ProbabilityTheory.sampleMean_sub`: extremal bounds, monotonicity, and linearity of
  `ProbabilityTheory.sampleMean` (complementing `ProbabilityTheory.sampleMean_const_mul` from
  `PaperLib.Statistics.Clustering.Standardization`).
-/

@[expose] public section

namespace ProbabilityTheory

section OrderStatisticHelpers

private lemma orderStatistic_const {K : ℕ} (k : Fin K) (c : ℝ) :
    TauCeti.orderStatistic k (fun _ : Fin K ↦ c) = c := by
  rw [TauCeti.orderStatistic_def]

private lemma orderStatistic_mono {K : ℕ} (k : Fin K) {x y : Fin K → ℝ} (h : ∀ i, x i ≤ y i) :
    TauCeti.orderStatistic k x ≤ TauCeti.orderStatistic k y := by
  rw [TauCeti.orderStatistic_le_iff]
  have hy : (k : ℕ) < Finset.card (Finset.univ.filter fun i : Fin K ↦
      y i ≤ TauCeti.orderStatistic k y) :=
    (TauCeti.orderStatistic_le_iff k y (TauCeti.orderStatistic k y)).mp le_rfl
  exact lt_of_lt_of_le hy <| Finset.card_le_card fun i hi ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact (h i).trans hi

private lemma orderStatistic_neg {K : ℕ} (k : Fin K) (x : Fin K → ℝ) :
    TauCeti.orderStatistic k (-x) = -TauCeti.orderStatistic k.rev x := by
  refine eq_of_forall_ge_iff fun t ↦ ?_
  rw [TauCeti.orderStatistic_le_iff, neg_le, ← not_lt, TauCeti.orderStatistic_lt_iff]
  have hcompl :
      Finset.card (Finset.univ.filter fun i : Fin K ↦ x i < -t) +
        Finset.card (Finset.univ.filter fun i : Fin K ↦ ¬ x i < -t) = K := by
    simpa [Fintype.card_fin] using
      Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin K)))
        (p := fun i : Fin K ↦ x i < -t)
  have hfilter :
      (Finset.univ.filter fun i : Fin K ↦ (-x) i ≤ t) =
        Finset.univ.filter fun i : Fin K ↦ ¬ x i < -t := by
    ext i
    simp [Pi.neg_apply, neg_le, not_lt]
  rw [hfilter, Fin.val_rev]
  omega

end OrderStatisticHelpers

section CentralSampleMedian

/-- The central order-statistic sample median of a nonempty finite real sample `x : Fin K → ℝ`,
defined as the average of the `⌊(K - 1) / 2⌋`-th and `⌊K / 2⌋`-th order statistics. For odd
`K = 2m + 1` both ranks coincide with `m`; for even `K = 2m` it averages the two central ranks
`m - 1` and `m`. -/
noncomputable def centralSampleMedian {K : ℕ} [NeZero K] (x : Fin K → ℝ) : ℝ :=
  (TauCeti.orderStatistic ⟨(K - 1) / 2, by have := NeZero.pos K; omega⟩ x +
    TauCeti.orderStatistic ⟨K / 2, by have := NeZero.pos K; omega⟩ x) / 2

/-- Unfolding lemma for `ProbabilityTheory.centralSampleMedian`. -/
lemma centralSampleMedian_def {K : ℕ} [NeZero K] (x : Fin K → ℝ) :
    centralSampleMedian x =
      (TauCeti.orderStatistic ⟨(K - 1) / 2, by have := NeZero.pos K; omega⟩ x +
        TauCeti.orderStatistic ⟨K / 2, by have := NeZero.pos K; omega⟩ x) / 2 :=
  rfl

/-- On any nonempty finite index set `Fin K`, the central sample median preserves constants. -/
@[simp]
lemma centralSampleMedian_const {K : ℕ} [NeZero K] (c : ℝ) :
    centralSampleMedian (fun _ : Fin K ↦ c) = c := by
  rw [centralSampleMedian_def, orderStatistic_const, orderStatistic_const]
  ring

/-- The central sample median is invariant under arbitrary permutations of the sample indices. -/
@[simp, grind =]
lemma centralSampleMedian_comp_perm {K : ℕ} [NeZero K] (x : Fin K → ℝ) (σ : Equiv.Perm (Fin K)) :
    centralSampleMedian (x ∘ σ) = centralSampleMedian x := by
  simp [centralSampleMedian_def]

/-- Coordinatewise monotonicity of `ProbabilityTheory.centralSampleMedian`. -/
theorem centralSampleMedian_mono {K : ℕ} [NeZero K] {x y : Fin K → ℝ} (h : ∀ i, x i ≤ y i) :
    centralSampleMedian x ≤ centralSampleMedian y := by
  rw [centralSampleMedian_def, centralSampleMedian_def]
  have h₁ := orderStatistic_mono ⟨(K - 1) / 2, by have := NeZero.pos K; omega⟩ h
  have h₂ := orderStatistic_mono ⟨K / 2, by have := NeZero.pos K; omega⟩ h
  linarith

/-- Positive affine equivariance of `ProbabilityTheory.centralSampleMedian`: for `0 ≤ a` and
`b ∈ ℝ`, applying `t ↦ a * t + b` coordinatewise transforms the median by `a * · + b`. -/
theorem centralSampleMedian_affine {K : ℕ} [NeZero K] {a : ℝ} (ha : 0 ≤ a) (b : ℝ)
    (x : Fin K → ℝ) :
    centralSampleMedian (fun i ↦ a * x i + b) = a * centralSampleMedian x + b := by
  have hf : Monotone (fun t : ℝ ↦ a * t + b) := fun _ _ h ↦
    add_le_add (mul_le_mul_of_nonneg_left h ha) le_rfl
  change centralSampleMedian ((fun t : ℝ ↦ a * t + b) ∘ x) = a * centralSampleMedian x + b
  rw [centralSampleMedian_def, centralSampleMedian_def,
    TauCeti.orderStatistic_comp_of_monotone _ hf, TauCeti.orderStatistic_comp_of_monotone _ hf]
  ring

/-- Translation equivariance of `ProbabilityTheory.centralSampleMedian`. -/
theorem centralSampleMedian_add_const {K : ℕ} [NeZero K] (x : Fin K → ℝ) (b : ℝ) :
    centralSampleMedian (fun i ↦ x i + b) = centralSampleMedian x + b := by
  simpa using centralSampleMedian_affine (zero_le_one (α := ℝ)) b x

/-- Positive homogeneity of `ProbabilityTheory.centralSampleMedian` under nonnegative scaling. -/
theorem centralSampleMedian_smul {K : ℕ} [NeZero K] {a : ℝ} (ha : 0 ≤ a) (x : Fin K → ℝ) :
    centralSampleMedian (fun i ↦ a * x i) = a * centralSampleMedian x := by
  simpa using centralSampleMedian_affine ha 0 x

/-- Sign antisymmetry of `ProbabilityTheory.centralSampleMedian`: negating all observations negates
the central sample median. -/
theorem centralSampleMedian_neg {K : ℕ} [NeZero K] (x : Fin K → ℝ) :
    centralSampleMedian (-x) = -centralSampleMedian x := by
  rw [centralSampleMedian_def, centralSampleMedian_def, orderStatistic_neg, orderStatistic_neg]
  have hrev₁ : (⟨(K - 1) / 2, by have := NeZero.pos K; omega⟩ : Fin K).rev =
      ⟨K / 2, by have := NeZero.pos K; omega⟩ := by
    ext
    simp only [Fin.val_rev]
    have := NeZero.pos K
    omega
  have hrev₂ : (⟨K / 2, by have := NeZero.pos K; omega⟩ : Fin K).rev =
      ⟨(K - 1) / 2, by have := NeZero.pos K; omega⟩ := by
    ext
    simp only [Fin.val_rev]
    have := NeZero.pos K
    omega
  rw [hrev₁, hrev₂]
  ring

/-- For odd sample size `2 * m + 1`, the central sample median equals the `m`-th order statistic. -/
theorem centralSampleMedian_two_mul_add_one (m : ℕ) (x : Fin (2 * m + 1) → ℝ) :
    centralSampleMedian x = TauCeti.orderStatistic ⟨m, by omega⟩ x := by
  rw [centralSampleMedian_def]
  have h₁ : (⟨(2 * m + 1 - 1) / 2, by omega⟩ : Fin (2 * m + 1)) = ⟨m, by omega⟩ := by
    ext; dsimp; omega
  have h₂ : (⟨(2 * m + 1) / 2, by omega⟩ : Fin (2 * m + 1)) = ⟨m, by omega⟩ := by
    ext; dsimp; omega
  rw [h₁, h₂]
  ring

/-- For even sample size `2 * m` (`[NeZero m]`), the central sample median equals the average of
the `(m - 1)`-th and `m`-th order statistics. -/
theorem centralSampleMedian_two_mul (m : ℕ) [NeZero m] (x : Fin (2 * m) → ℝ) :
    centralSampleMedian x =
      (TauCeti.orderStatistic ⟨m - 1, by have := NeZero.pos m; omega⟩ x +
        TauCeti.orderStatistic ⟨m, by have := NeZero.pos m; omega⟩ x) / 2 := by
  rw [centralSampleMedian_def]
  have h₁ : (⟨(2 * m - 1) / 2, by have := NeZero.pos m; omega⟩ : Fin (2 * m)) =
      ⟨m - 1, by have := NeZero.pos m; omega⟩ := by
    ext; dsimp; have := NeZero.pos m; omega
  have h₂ : (⟨(2 * m) / 2, by have := NeZero.pos m; omega⟩ : Fin (2 * m)) =
      ⟨m, by have := NeZero.pos m; omega⟩ := by
    ext; dsimp; have := NeZero.pos m; omega
  rw [h₁, h₂]

/-- Uniform lower bound: if every coordinate of `x` is at least `c`, then so is
`ProbabilityTheory.centralSampleMedian x`. -/
theorem le_centralSampleMedian_of_forall_le {K : ℕ} [NeZero K] {c : ℝ} {x : Fin K → ℝ}
    (h : ∀ i, c ≤ x i) : c ≤ centralSampleMedian x := by
  simpa [centralSampleMedian_const] using centralSampleMedian_mono h

/-- Uniform upper bound: if every coordinate of `x` is at most `c`, then so is
`ProbabilityTheory.centralSampleMedian x`. -/
theorem centralSampleMedian_le_of_forall_le {K : ℕ} [NeZero K] {c : ℝ} {x : Fin K → ℝ}
    (h : ∀ i, x i ≤ c) : centralSampleMedian x ≤ c := by
  simpa [centralSampleMedian_const] using centralSampleMedian_mono h

/-- Strict positivity preservation: if every coordinate of `x` is strictly positive, then
`ProbabilityTheory.centralSampleMedian x` is strictly positive. -/
theorem centralSampleMedian_pos_of_forall_pos {K : ℕ} [NeZero K] {x : Fin K → ℝ}
    (h : ∀ i, 0 < x i) : 0 < centralSampleMedian x := by
  have hmin : 0 < Finset.univ.inf' Finset.univ_nonempty x :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ h i
  exact lt_of_lt_of_le hmin <|
    le_centralSampleMedian_of_forall_le fun i ↦ Finset.inf'_le x (Finset.mem_univ i)

/-- Nonnegativity preservation: if every coordinate of `x` is nonnegative, then
`ProbabilityTheory.centralSampleMedian x` is nonnegative. -/
theorem centralSampleMedian_nonneg_of_forall_nonneg {K : ℕ} [NeZero K] {x : Fin K → ℝ}
    (h : ∀ i, 0 ≤ x i) : 0 ≤ centralSampleMedian x :=
  le_centralSampleMedian_of_forall_le h

/-- The central sample median is a Borel measurable function on `Fin K → ℝ`. -/
@[fun_prop]
theorem measurable_centralSampleMedian {K : ℕ} [NeZero K] :
    Measurable (centralSampleMedian : (Fin K → ℝ) → ℝ) := by
  change Measurable fun x : Fin K → ℝ ↦
    (TauCeti.orderStatistic ⟨(K - 1) / 2, by have := NeZero.pos K; omega⟩ x +
      TauCeti.orderStatistic ⟨K / 2, by have := NeZero.pos K; omega⟩ x) / 2
  exact ((TauCeti.measurable_orderStatistic _).add
    (TauCeti.measurable_orderStatistic _)).div_const 2

/-- For a singleton sample `![a]`, the central sample median equals `a`. -/
theorem centralSampleMedian_fin_one (a : ℝ) : centralSampleMedian ![a] = a := by
  have hconst : (![a] : Fin 1 → ℝ) = fun _ ↦ a := by
    ext i
    fin_cases i
    rfl
  rw [hconst, centralSampleMedian_const]

/-- For a two-element sample `![a, b]`, the central sample median equals the arithmetic mean
`(a + b) / 2`. -/
theorem centralSampleMedian_fin_two (a b : ℝ) : centralSampleMedian ![a, b] = (a + b) / 2 := by
  rw [centralSampleMedian_def]
  have h₀ : TauCeti.orderStatistic (⟨(2 - 1) / 2, by omega⟩ : Fin 2) ![a, b] = min a b := by
    change TauCeti.orderStatistic (0 : Fin 2) ![a, b] = min a b
    rw [TauCeti.orderStatistic_zero]
    refine le_antisymm ?_ ?_
    · exact le_min
        (Finset.inf'_le (![a, b] : Fin 2 → ℝ) (Finset.mem_univ (0 : Fin 2)))
        (Finset.inf'_le (![a, b] : Fin 2 → ℝ) (Finset.mem_univ (1 : Fin 2)))
    · refine (Finset.le_inf'_iff Finset.univ_nonempty (![a, b] : Fin 2 → ℝ)).mpr fun i _ ↦ ?_
      fin_cases i
      · exact min_le_left a b
      · exact min_le_right a b
  have h₁ : TauCeti.orderStatistic (⟨2 / 2, by omega⟩ : Fin 2) ![a, b] = max a b := by
    change TauCeti.orderStatistic (Fin.last 1) ![a, b] = max a b
    rw [TauCeti.orderStatistic_last]
    refine le_antisymm ?_ ?_
    · refine (Finset.sup'_le_iff Finset.univ_nonempty (![a, b] : Fin 2 → ℝ)).mpr fun i _ ↦ ?_
      fin_cases i
      · exact le_max_left a b
      · exact le_max_right a b
    · exact max_le
        (Finset.le_sup' (![a, b] : Fin 2 → ℝ) (Finset.mem_univ (0 : Fin 2)))
        (Finset.le_sup' (![a, b] : Fin 2 → ℝ) (Finset.mem_univ (1 : Fin 2)))
  rw [h₀, h₁, min_add_max]

/-- For any two-element sample `![a, b]`, the central sample median coincides with the sample mean.
-/
theorem centralSampleMedian_fin_two_eq_sampleMean (a b : ℝ) :
    centralSampleMedian ![a, b] = sampleMean ![a, b] := by
  rw [centralSampleMedian_fin_two, sampleMean_apply, Fin.sum_univ_two, Fintype.card_fin]
  norm_num

private lemma centralSampleMedian_fin_three_eq {x : Fin 3 → ℝ} {v : ℝ}
    {i j : Fin 3} (hij : i ≠ j) (hi : x i ≤ v) (hj : x j ≤ v)
    {k : Fin 3} (hk : ∀ l : Fin 3, x l < v → l = k) :
    centralSampleMedian x = v := by
  rw [centralSampleMedian_two_mul_add_one 1 x]
  refine le_antisymm ?_ ?_
  · rw [TauCeti.orderStatistic_le_iff]
    have hsub : ({i, j} : Finset (Fin 3)) ⊆ Finset.univ.filter fun l : Fin 3 ↦ x l ≤ v := by
      intro l hl
      simp only [Finset.mem_insert, Finset.mem_singleton] at hl
      rcases hl with rfl | rfl <;> simp [hi, hj]
    have hcard : 2 ≤ Finset.card (Finset.univ.filter fun l : Fin 3 ↦ x l ≤ v) := by
      simpa [Finset.card_pair hij] using Finset.card_le_card hsub
    exact lt_of_lt_of_le (by decide : (1 : ℕ) < 2) hcard
  · refine not_lt.mp fun h ↦ ?_
    rw [TauCeti.orderStatistic_lt_iff] at h
    have hsub : (Finset.univ.filter fun l : Fin 3 ↦ x l < v) ⊆ {k} := by
      intro l hl
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
      simp [hk l hl]
    have hcard : Finset.card (Finset.univ.filter fun l : Fin 3 ↦ x l < v) ≤ 1 := by
      simpa using Finset.card_le_card hsub
    exact not_lt_of_ge hcard h

/-- Non-additivity witness on `Fin 3 → ℝ`: `centralSampleMedian` does not distribute over vector
subtraction, exhibited by `x = ![0, 1, 2]` and `y = ![2, 0, 1]` where `x - y = ![-2, 1, 1]` has
median `1 ≠ 1 - 1 = 0`. -/
theorem exists_centralSampleMedian_sub_ne :
    ∃ x y : Fin 3 → ℝ,
      centralSampleMedian (x - y) ≠ centralSampleMedian x - centralSampleMedian y := by
  let x : Fin 3 → ℝ := ![0, 1, 2]
  let y : Fin 3 → ℝ := ![2, 0, 1]
  have hx : centralSampleMedian x = 1 :=
    centralSampleMedian_fin_three_eq (i := 0) (j := 1) (k := 0) (by decide)
      (by norm_num [x]) (by norm_num [x]) fun l hl ↦ by
        fin_cases l
        · rfl
        · norm_num [x] at hl
        · norm_num [x] at hl
  have hy : centralSampleMedian y = 1 :=
    centralSampleMedian_fin_three_eq (i := 1) (j := 2) (k := 1) (by decide)
      (by norm_num [y]) (by norm_num [y]) fun l hl ↦ by
        fin_cases l
        · norm_num [y] at hl
        · rfl
        · norm_num [y] at hl
  have hxy : centralSampleMedian (x - y) = 1 :=
    centralSampleMedian_fin_three_eq (i := 1) (j := 2) (k := 0) (by decide)
      (by norm_num [x, y]) (by norm_num [x, y]) fun l hl ↦ by
        fin_cases l
        · rfl
        · norm_num [x, y] at hl
        · norm_num [x, y] at hl
  refine ⟨x, y, ?_⟩
  rw [hx, hy, hxy]
  norm_num

/-- Non-tautology witness on `Fin 3 → ℝ`: `centralSampleMedian` and `sampleMean` differ on the
skewed tuple `![0, 0, 3]`, which has median `0` and sample mean `1`. -/
theorem exists_centralSampleMedian_ne_sampleMean :
    ∃ x : Fin 3 → ℝ, centralSampleMedian x ≠ sampleMean x := by
  let x : Fin 3 → ℝ := ![0, 0, 3]
  have hmed : centralSampleMedian x = 0 :=
    centralSampleMedian_fin_three_eq (i := 0) (j := 1) (k := 0) (by decide)
      (by norm_num [x]) (by norm_num [x]) fun l hl ↦ by
        fin_cases l <;> norm_num [x] at hl
  have hmean : sampleMean x = 1 := by
    rw [sampleMean_apply, Fin.sum_univ_three, Fintype.card_fin]
    norm_num [x]
  refine ⟨x, ?_⟩
  rw [hmed, hmean]
  norm_num

end CentralSampleMedian

section SampleMeanBounds

variable {ι : Type*} [Fintype ι]

/-- Uniform lower bound for `ProbabilityTheory.sampleMean` on a nonempty finite index type. -/
theorem le_sampleMean_of_forall_le [Nonempty ι] {c : ℝ} {x : ι → ℝ} (h : ∀ i, c ≤ x i) :
    c ≤ sampleMean x := by
  have hcard : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  rw [sampleMean_apply, le_div_iff₀ hcard]
  calc
    c * (Fintype.card ι : ℝ) = ∑ _i : ι, c := by simp [mul_comm]
    _ ≤ ∑ i : ι, x i := Finset.sum_le_sum fun i _ ↦ h i

/-- Uniform upper bound for `ProbabilityTheory.sampleMean` on a nonempty finite index type. -/
theorem sampleMean_le_of_forall_le [Nonempty ι] {c : ℝ} {x : ι → ℝ} (h : ∀ i, x i ≤ c) :
    sampleMean x ≤ c := by
  have hcard : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  rw [sampleMean_apply, div_le_iff₀ hcard]
  calc
    ∑ i : ι, x i ≤ ∑ _i : ι, c := Finset.sum_le_sum fun i _ ↦ h i
    _ = c * (Fintype.card ι : ℝ) := by simp [mul_comm]

/-- Strict positivity preservation for `ProbabilityTheory.sampleMean` on a nonempty finite index
type. -/
theorem sampleMean_pos_of_forall_pos [Nonempty ι] {x : ι → ℝ} (h : ∀ i, 0 < x i) :
    0 < sampleMean x := by
  have hcard : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  rw [sampleMean_apply]
  exact div_pos (Finset.sum_pos (fun i _ ↦ h i) Finset.univ_nonempty) hcard

/-- Nonnegativity preservation for `ProbabilityTheory.sampleMean` (including when `ι` is empty,
where `sampleMean x = 0`). -/
theorem sampleMean_nonneg_of_forall_nonneg {x : ι → ℝ} (h : ∀ i, 0 ≤ x i) :
    0 ≤ sampleMean x := by
  rw [sampleMean_apply]
  exact div_nonneg (Finset.sum_nonneg fun i _ ↦ h i) (Nat.cast_nonneg _)

/-- Coordinatewise monotonicity of `ProbabilityTheory.sampleMean`. -/
theorem sampleMean_mono {x y : ι → ℝ} (h : ∀ i, x i ≤ y i) :
    sampleMean x ≤ sampleMean y := by
  rw [sampleMean_apply, sampleMean_apply]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ ↦ h i) (Nat.cast_nonneg _)

/-- Additivity of `ProbabilityTheory.sampleMean`. -/
theorem sampleMean_add (x y : ι → ℝ) : sampleMean (x + y) = sampleMean x + sampleMean y := by
  simp only [sampleMean_apply, Pi.add_apply, Finset.sum_add_distrib, add_div]

/-- Sign antisymmetry of `ProbabilityTheory.sampleMean`. -/
theorem sampleMean_neg (x : ι → ℝ) : sampleMean (-x) = -sampleMean x := by
  simp only [sampleMean_apply, Pi.neg_apply, Finset.sum_neg_distrib, neg_div]

/-- Subtractivity of `ProbabilityTheory.sampleMean`. -/
theorem sampleMean_sub (x y : ι → ℝ) : sampleMean (x - y) = sampleMean x - sampleMean y := by
  simp only [sampleMean_apply, Pi.sub_apply, Finset.sum_sub_distrib, sub_div]

end SampleMeanBounds

end ProbabilityTheory
