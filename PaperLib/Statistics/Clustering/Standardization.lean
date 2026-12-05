module

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Empirical Feature Centering and $\ell_2$ Standardization

Finite-sample centering, centered $\ell_2$ norm, coordinatewise $\ell_2$ standardization, and
rowwise matrix standardization on finite real sample spaces `(x : ι → ℝ)` (`[Fintype ι]`),
handling empty index types and constant vectors cleanly via totalized real division (`0 / 0 = 0`).

## Main declarations

- `ProbabilityTheory.finsetSampleMean`, `ProbabilityTheory.sampleMean`: empirical sample means over
  a `Finset ι` and over `[Fintype ι]`.
- `ProbabilityTheory.centerVec`, `ProbabilityTheory.centeredL2Norm`: centered feature vector
  `i ↦ x i - sampleMean x` and its Euclidean norm `√(∑ i, centerVec x i ^ 2)`.
- `ProbabilityTheory.standardizeVec`, `ProbabilityTheory.standardizeRows`: coordinatewise $\ell_2$
  vector standardization and rowwise matrix standardization.
- `ProbabilityTheory.centeredL2Norm_ne_zero_iff_exists_ne`,
  `ProbabilityTheory.standardizeVec_eq_zero_iff_const`,
  `ProbabilityTheory.norm_toLp_standardizeVec_eq_one_iff`: exact non-degeneracy, vanishing, and
  unit-sphere normalization characterizations.
-/

@[expose] public section

namespace ProbabilityTheory

section FinsetMean
variable {ι : Type*}

/-- Empirical sample mean $(|s|)^{-1} \sum_{i \in s} x_i$ over a finite subset $s$, returning $0$
when $s = \emptyset$ by totalized division. -/
noncomputable def finsetSampleMean (s : Finset ι) (x : ι → ℝ) : ℝ :=
  (∑ i ∈ s, x i) / (s.card : ℝ)

/-- Unfolding lemma for `ProbabilityTheory.finsetSampleMean`. -/
lemma finsetSampleMean_def (s : Finset ι) :
    finsetSampleMean s = fun x ↦ (∑ i ∈ s, x i) / (s.card : ℝ) := rfl

/-- Pointwise evaluation of `ProbabilityTheory.finsetSampleMean`. -/
@[simp, grind =]
lemma finsetSampleMean_apply (s : Finset ι) (x : ι → ℝ) :
    finsetSampleMean s x = (∑ i ∈ s, x i) / (s.card : ℝ) := rfl

/-- On the empty finset, `ProbabilityTheory.finsetSampleMean` evaluates to $0$. -/
lemma finsetSampleMean_empty (x : ι → ℝ) : finsetSampleMean (∅ : Finset ι) x = 0 := by simp

/-- On a singleton finset `{i}`, `ProbabilityTheory.finsetSampleMean` returns `x i`. -/
lemma finsetSampleMean_singleton (i : ι) (x : ι → ℝ) : finsetSampleMean {i} x = x i := by simp

/-- On any nonempty finset, `ProbabilityTheory.finsetSampleMean` preserves constants. -/
lemma finsetSampleMean_const {s : Finset ι} (hs : s.Nonempty) (c : ℝ) :
    finsetSampleMean s (fun _ ↦ c) = c := by
  have hcard : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.card_ne_zero
  simp [finsetSampleMean_apply, hcard]

/-- Constant-shift equivariance of `ProbabilityTheory.finsetSampleMean` on nonempty finsets. -/
lemma finsetSampleMean_add_const {s : Finset ι} (hs : s.Nonempty) (x : ι → ℝ) (c : ℝ) :
    finsetSampleMean s (fun i ↦ x i + c) = finsetSampleMean s x + c := by
  have hcard : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.card_ne_zero
  simp only [finsetSampleMean_apply, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
    add_div]
  rw [mul_div_cancel_left₀ c hcard]

/-- Linear scaling equivariance of `ProbabilityTheory.finsetSampleMean`. -/
lemma finsetSampleMean_const_mul (s : Finset ι) (c : ℝ) (x : ι → ℝ) :
    finsetSampleMean s (fun i ↦ c * x i) = c * finsetSampleMean s x := by
  simp [finsetSampleMean_apply, ← Finset.mul_sum, mul_div_assoc]
end FinsetMean

section StandardizationDefs
variable {ι : Type*} [Fintype ι]

/-- Empirical sample mean $|\iota|^{-1} \sum_{i \in \iota} x_i$, evaluating to $0$ when $\iota$
is empty via totalized real division. -/
noncomputable def sampleMean (x : ι → ℝ) : ℝ := (∑ i, x i) / (Fintype.card ι : ℝ)

/-- Unfolding lemma for `ProbabilityTheory.sampleMean`. -/
lemma sampleMean_def :
    (sampleMean : (ι → ℝ) → ℝ) = fun x ↦ (∑ i, x i) / (Fintype.card ι : ℝ) := rfl

/-- Pointwise evaluation of `ProbabilityTheory.sampleMean`. -/
@[simp, grind =]
lemma sampleMean_apply (x : ι → ℝ) : sampleMean x = (∑ i, x i) / (Fintype.card ι : ℝ) := rfl

/-- Bridge expressing `ProbabilityTheory.sampleMean` as `finsetSampleMean Finset.univ`. -/
lemma sampleMean_eq_finsetSampleMean_univ (x : ι → ℝ) :
    sampleMean x = finsetSampleMean Finset.univ x := by
  simp [sampleMean_apply, finsetSampleMean_apply]

/-- Over an empty index type, `ProbabilityTheory.sampleMean` equals $0$. -/
@[grind =]
lemma sampleMean_of_isEmpty [IsEmpty ι] (x : ι → ℝ) : sampleMean x = 0 := by simp

/-- Reindexing along a bijection preserves `ProbabilityTheory.sampleMean`. -/
lemma sampleMean_comp_equiv {ι' : Type*} [Fintype ι'] (e : ι' ≃ ι) (x : ι → ℝ) :
    sampleMean (x ∘ e) = sampleMean x := by
  simp only [sampleMean_apply, Function.comp_apply, Fintype.card_congr e]
  rw [e.sum_comp x]

/-- Centered feature vector $i \mapsto x_i - \bar{x}$. -/
noncomputable def centerVec (x : ι → ℝ) : ι → ℝ := fun i ↦ x i - sampleMean x

/-- Unfolding lemma for `ProbabilityTheory.centerVec`. -/
lemma centerVec_def (x : ι → ℝ) : centerVec x = fun i ↦ x i - sampleMean x := rfl

/-- Pointwise evaluation of `ProbabilityTheory.centerVec`. -/
@[simp, grind =]
lemma centerVec_apply (x : ι → ℝ) (i : ι) : centerVec x i = x i - sampleMean x := rfl

/-- Over an empty index type, `ProbabilityTheory.centerVec` is identically zero. -/
@[grind =]
lemma centerVec_of_isEmpty [IsEmpty ι] (x : ι → ℝ) : centerVec x = 0 := Subsingleton.elim _ _

/-- Reindexing commutes with `ProbabilityTheory.centerVec`. -/
lemma centerVec_comp_equiv {ι' : Type*} [Fintype ι'] (e : ι' ≃ ι) (x : ι → ℝ) :
    centerVec (x ∘ e) = centerVec x ∘ e := by
  ext i; simp only [centerVec_apply, Function.comp_apply, sampleMean_comp_equiv]

/-- Euclidean $\ell_2$ norm $\sqrt{\sum_{i \in \iota} (x_i - \bar{x})^2}$ of the centered vector. -/
noncomputable def centeredL2Norm (x : ι → ℝ) : ℝ := √(∑ i, centerVec x i ^ 2)

/-- Unfolding lemma for `ProbabilityTheory.centeredL2Norm`. -/
lemma centeredL2Norm_def :
    (centeredL2Norm : (ι → ℝ) → ℝ) = fun x ↦ √(∑ i, centerVec x i ^ 2) := rfl

/-- Pointwise evaluation of `ProbabilityTheory.centeredL2Norm`. -/
@[simp, grind =]
lemma centeredL2Norm_apply (x : ι → ℝ) : centeredL2Norm x = √(∑ i, centerVec x i ^ 2) := rfl

/-- Nonnegativity of `ProbabilityTheory.centeredL2Norm`. -/
lemma centeredL2Norm_nonneg (x : ι → ℝ) : 0 ≤ centeredL2Norm x := Real.sqrt_nonneg _

/-- Sum of squared centered coordinates equals the square of `ProbabilityTheory.centeredL2Norm`. -/
lemma sum_sq_centerVec (x : ι → ℝ) : ∑ i, centerVec x i ^ 2 = centeredL2Norm x ^ 2 := by
  rw [centeredL2Norm_apply, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]

/-- Over an empty index type, `ProbabilityTheory.centeredL2Norm` equals $0$. -/
@[grind =]
lemma centeredL2Norm_of_isEmpty [IsEmpty ι] (x : ι → ℝ) : centeredL2Norm x = 0 := by simp

/-- Reindexing preserves `ProbabilityTheory.centeredL2Norm`. -/
lemma centeredL2Norm_comp_equiv {ι' : Type*} [Fintype ι'] (e : ι' ≃ ι) (x : ι → ℝ) :
    centeredL2Norm (x ∘ e) = centeredL2Norm x := by
  simp only [centeredL2Norm_apply, centerVec_comp_equiv, Function.comp_apply]
  rw [e.sum_comp fun i ↦ centerVec x i ^ 2]

/-- $\ell_2$-standardized feature vector $i \mapsto (x_i - \bar{x}) / \|\tilde{x}\|_2$, totalized
to $0$ when $x$ is constant (`centeredL2Norm x = 0`). -/
noncomputable def standardizeVec (x : ι → ℝ) : ι → ℝ :=
  fun i ↦ centerVec x i / centeredL2Norm x

/-- Unfolding lemma for `ProbabilityTheory.standardizeVec`. -/
lemma standardizeVec_def (x : ι → ℝ) :
    standardizeVec x = fun i ↦ centerVec x i / centeredL2Norm x := rfl

/-- Pointwise evaluation of `ProbabilityTheory.standardizeVec`. -/
@[simp, grind =]
lemma standardizeVec_apply (x : ι → ℝ) (i : ι) :
    standardizeVec x i = centerVec x i / centeredL2Norm x := rfl

/-- Over an empty index type, `ProbabilityTheory.standardizeVec` is identically zero. -/
@[grind =]
lemma standardizeVec_of_isEmpty [IsEmpty ι] (x : ι → ℝ) : standardizeVec x = 0 :=
  Subsingleton.elim _ _

/-- Reindexing commutes with `ProbabilityTheory.standardizeVec`. -/
lemma standardizeVec_comp_equiv {ι' : Type*} [Fintype ι'] (e : ι' ≃ ι) (x : ι → ℝ) :
    standardizeVec (x ∘ e) = standardizeVec x ∘ e := by
  ext i
  simp only [standardizeVec_apply, Function.comp_apply, centeredL2Norm_comp_equiv]
  rw [centerVec_comp_equiv, Function.comp_apply]

/-- Rowwise $\ell_2$ standardization of a real data matrix $X \in \mathbb{R}^{\kappa \times \iota}$.
-/
noncomputable def standardizeRows {κ : Type*} (X : Matrix κ ι ℝ) : Matrix κ ι ℝ :=
  Matrix.of fun k i ↦ standardizeVec (X k) i

/-- Unfolding lemma for `ProbabilityTheory.standardizeRows`. -/
lemma standardizeRows_def {κ : Type*} (X : Matrix κ ι ℝ) :
    standardizeRows X = Matrix.of fun k i ↦ standardizeVec (X k) i := rfl

/-- Entrywise evaluation of `ProbabilityTheory.standardizeRows`. -/
@[simp, grind =]
lemma standardizeRows_apply {κ : Type*} (X : Matrix κ ι ℝ) (k : κ) (i : ι) :
    standardizeRows X k i = standardizeVec (X k) i := rfl
end StandardizationDefs

section StandardizationTheorems

variable {ι : Type*} [Fintype ι]

/-- On a nonempty finite index type, `ProbabilityTheory.sampleMean` preserves constants. -/
lemma sampleMean_const [Nonempty ι] (c : ℝ) : sampleMean (fun _ : ι ↦ c) = c := by
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp [sampleMean_apply, hcard]

/-- Constant-shift equivariance of `ProbabilityTheory.sampleMean` on nonempty finite types. -/
lemma sampleMean_add_const [Nonempty ι] (x : ι → ℝ) (c : ℝ) :
    sampleMean (fun i ↦ x i + c) = sampleMean x + c := by
  simpa only [sampleMean_eq_finsetSampleMean_univ] using
    finsetSampleMean_add_const (s := (Finset.univ : Finset ι)) Finset.univ_nonempty x c

/-- Linear scaling equivariance of `ProbabilityTheory.sampleMean`. -/
lemma sampleMean_const_mul (c : ℝ) (x : ι → ℝ) :
    sampleMean (fun i ↦ c * x i) = c * sampleMean x := by
  simpa only [sampleMean_eq_finsetSampleMean_univ] using
    finsetSampleMean_const_mul (Finset.univ : Finset ι) c x

/-- Centering any constant vector produces the zero vector (including when $\iota$ is empty). -/
theorem centerVec_const (c : ℝ) : centerVec (fun _ : ι ↦ c) = 0 := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact centerVec_of_isEmpty _
  · ext i; simp only [centerVec_apply, Pi.zero_apply]; rw [sampleMean_const, sub_self]

/-- Shift invariance of `ProbabilityTheory.centerVec`. -/
theorem centerVec_add_const (x : ι → ℝ) (c : ℝ) : centerVec (fun i ↦ x i + c) = centerVec x := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact Subsingleton.elim _ _
  · ext i; simp only [centerVec_apply]; rw [sampleMean_add_const]; ring

/-- Scaling equivariance of `ProbabilityTheory.centerVec`. -/
theorem centerVec_const_mul (c : ℝ) (x : ι → ℝ) :
    centerVec (fun i ↦ c * x i) = fun i ↦ c * centerVec x i := by
  ext i; simp only [centerVec_apply, sampleMean_const_mul]; ring

/-- The centered coordinates sum unconditionally to zero. -/
theorem sum_centerVec (x : ι → ℝ) : ∑ i, centerVec x i = 0 := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp
  · have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp only [centerVec_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, sampleMean_apply]
    rw [mul_div_cancel₀ _ hcard, sub_self]

/-- The empirical mean of `ProbabilityTheory.centerVec x` vanishes unconditionally. -/
theorem sampleMean_centerVec (x : ι → ℝ) : sampleMean (centerVec x) = 0 := by
  rw [sampleMean_apply, sum_centerVec, zero_div]

/-- Centered $\ell_2$ norm of any constant vector vanishes. -/
theorem centeredL2Norm_const (c : ℝ) : centeredL2Norm (fun _ : ι ↦ c) = 0 := by
  rw [centeredL2Norm_apply, centerVec_const]; simp

/-- Shift invariance of `ProbabilityTheory.centeredL2Norm`. -/
theorem centeredL2Norm_add_const (x : ι → ℝ) (c : ℝ) :
    centeredL2Norm (fun i ↦ x i + c) = centeredL2Norm x := by
  rw [centeredL2Norm_apply, centerVec_add_const, centeredL2Norm_apply]

/-- Positive homogeneity of `ProbabilityTheory.centeredL2Norm`: scaling $x$ by $c$ scales the
centered $\ell_2$ norm by $|c|$. -/
theorem centeredL2Norm_const_mul (c : ℝ) (x : ι → ℝ) :
    centeredL2Norm (fun i ↦ c * x i) = |c| * centeredL2Norm x := by
  simp only [centeredL2Norm_apply, centerVec_const_mul, mul_pow, ← Finset.mul_sum]
  rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

/-- `ProbabilityTheory.centeredL2Norm x = 0` holds if and only if all coordinates of $x$ are
pairwise equal. -/
theorem centeredL2Norm_eq_zero_iff_const (x : ι → ℝ) :
    centeredL2Norm x = 0 ↔ ∀ i j, x i = x j := by
  constructor
  · intro h0 i j
    have hsum0 : ∑ k, centerVec x k ^ 2 = 0 := by
      simpa [centeredL2Norm_apply, Real.sqrt_eq_zero (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
        using h0
    have hterm : ∀ k, centerVec x k = 0 := fun k ↦ by
      have hk := (Finset.sum_eq_zero_iff_of_nonneg fun l _ ↦ sq_nonneg (centerVec x l)).mp hsum0 k
        (Finset.mem_univ k)
      exact sq_eq_zero_iff.mp hk
    exact (sub_eq_zero.mp (hterm i)).trans (sub_eq_zero.mp (hterm j)).symm
  · intro hconst
    rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
    · exact centeredL2Norm_of_isEmpty x
    · rw [show x = fun _ ↦ x i₀ from funext fun i ↦ hconst i i₀]
      exact centeredL2Norm_const (x i₀)

/-- `ProbabilityTheory.centeredL2Norm x ≠ 0` holds if and only if $x$ takes at least two distinct
values. -/
theorem centeredL2Norm_ne_zero_iff_exists_ne (x : ι → ℝ) :
    centeredL2Norm x ≠ 0 ↔ ∃ i j, x i ≠ x j := by
  have h := not_congr (centeredL2Norm_eq_zero_iff_const x)
  push Not at h; exact h

/-- `0 < ProbabilityTheory.centeredL2Norm x` holds if and only if $x$ takes at least two distinct
values. -/
theorem centeredL2Norm_pos_iff_exists_ne (x : ι → ℝ) :
    0 < centeredL2Norm x ↔ ∃ i j, x i ≠ x j := by
  rw [← centeredL2Norm_ne_zero_iff_exists_ne]
  exact ⟨ne_of_gt, fun h ↦ lt_of_le_of_ne (centeredL2Norm_nonneg x) h.symm⟩

/-- Whenever all coordinates of $x$ agree, `ProbabilityTheory.standardizeVec x = 0`. -/
theorem standardizeVec_of_forall_eq {x : ι → ℝ} (hconst : ∀ i j, x i = x j) :
    standardizeVec x = 0 := by
  ext i
  have h0 : centeredL2Norm x = 0 := (centeredL2Norm_eq_zero_iff_const x).mpr hconst
  rw [standardizeVec_apply, h0, div_zero, Pi.zero_apply]

/-- Standardizing any constant vector produces the zero vector. -/
theorem standardizeVec_const (c : ℝ) : standardizeVec (fun _ : ι ↦ c) = 0 :=
  standardizeVec_of_forall_eq fun _ _ ↦ rfl

/-- `ProbabilityTheory.standardizeVec x = 0` holds if and only if all coordinates of $x$ are
pairwise equal. -/
theorem standardizeVec_eq_zero_iff_const (x : ι → ℝ) :
    standardizeVec x = 0 ↔ ∀ i j, x i = x j := by
  constructor
  · intro h0
    by_cases hnorm : centeredL2Norm x = 0
    · exact (centeredL2Norm_eq_zero_iff_const x).mp hnorm
    · exfalso
      have hsum : ∑ i, centerVec x i ^ 2 = 0 := Finset.sum_eq_zero fun i _ ↦ by
        have hi : centerVec x i / centeredL2Norm x = 0 := by
          simpa [standardizeVec_apply] using congrFun h0 i
        rcases div_eq_zero_iff.mp hi with hci | hn0
        · rw [hci, zero_pow two_ne_zero]
        · exact absurd hn0 hnorm
      exact hnorm (by rw [centeredL2Norm_apply, hsum, Real.sqrt_zero])
  · exact standardizeVec_of_forall_eq

/-- Shift invariance of `ProbabilityTheory.standardizeVec`. -/
theorem standardizeVec_add_const (x : ι → ℝ) (c : ℝ) :
    standardizeVec (fun i ↦ x i + c) = standardizeVec x := by
  ext i
  rw [standardizeVec_apply, centerVec_add_const, centeredL2Norm_add_const, standardizeVec_apply]

/-- Positive scaling invariance of `ProbabilityTheory.standardizeVec`. -/
theorem standardizeVec_const_mul_pos {c : ℝ} (hc : 0 < c) (x : ι → ℝ) :
    standardizeVec (fun i ↦ c * x i) = standardizeVec x := by
  ext i
  simp only [standardizeVec_apply, centerVec_const_mul, centeredL2Norm_const_mul, abs_of_pos hc]
  exact mul_div_mul_left _ _ hc.ne'

/-- Negative scaling flips the sign of `ProbabilityTheory.standardizeVec`. -/
theorem standardizeVec_const_mul_neg {c : ℝ} (hc : c < 0) (x : ι → ℝ) :
    standardizeVec (fun i ↦ c * x i) = -standardizeVec x := by
  ext i
  simp only [standardizeVec_apply, Pi.neg_apply, centerVec_const_mul, centeredL2Norm_const_mul,
    abs_of_neg hc]
  rw [show c * centerVec x i / (-c * centeredL2Norm x) =
    -(((-c) * centerVec x i) / ((-c) * centeredL2Norm x)) by ring,
    mul_div_mul_left _ _ (neg_pos.mpr hc).ne']

/-- Standardized coordinates always sum to zero. -/
theorem sum_standardizeVec (x : ι → ℝ) : ∑ i, standardizeVec x i = 0 := by
  simp only [standardizeVec_apply, ← Finset.sum_div, sum_centerVec, zero_div]

/-- The empirical mean of `ProbabilityTheory.standardizeVec x` vanishes unconditionally. -/
theorem sampleMean_standardizeVec (x : ι → ℝ) : sampleMean (standardizeVec x) = 0 := by
  rw [sampleMean_apply, sum_standardizeVec, zero_div]

/-- For any nonconstant vector $x$, the standardized coordinates have squared $\ell_2$ sum $1$. -/
theorem sum_sq_standardizeVec_of_exists_ne {x : ι → ℝ} (hx : ∃ i j, x i ≠ x j) :
    ∑ i, standardizeVec x i ^ 2 = 1 := by
  have hne : centeredL2Norm x ≠ 0 := (centeredL2Norm_ne_zero_iff_exists_ne x).mpr hx
  simp only [standardizeVec_apply, div_pow, ← Finset.sum_div, sum_sq_centerVec]
  exact div_self (pow_ne_zero 2 hne)

/-- For any nonconstant vector $x$, `WithLp.toLp 2 (standardizeVec x)` lies on the unit sphere of
`EuclideanSpace ℝ ι`. -/
theorem norm_toLp_standardizeVec_of_exists_ne {x : ι → ℝ} (hx : ∃ i j, x i ≠ x j) :
    ‖WithLp.toLp 2 (standardizeVec x)‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  simp only [Real.norm_eq_abs, sq_abs]
  rw [sum_sq_standardizeVec_of_exists_ne hx, Real.sqrt_one]

/-- `WithLp.toLp 2 (standardizeVec x)` has unit Euclidean norm if and only if $x$ takes at least two
distinct values. -/
theorem norm_toLp_standardizeVec_eq_one_iff (x : ι → ℝ) :
    ‖WithLp.toLp 2 (standardizeVec x)‖ = 1 ↔ ∃ i j, x i ≠ x j := by
  constructor
  · intro h1
    by_contra hconst
    push Not at hconst
    rw [standardizeVec_of_forall_eq hconst, WithLp.toLp_zero, norm_zero] at h1
    exact zero_ne_one h1
  · exact norm_toLp_standardizeVec_of_exists_ne

/-- Every row of `ProbabilityTheory.standardizeRows X` sums to zero. -/
theorem sum_row_standardizeRows {κ : Type*} (X : Matrix κ ι ℝ) (k : κ) :
    ∑ i, standardizeRows X k i = 0 := by
  simp only [standardizeRows_apply, sum_standardizeVec]

/-- Every row of `ProbabilityTheory.standardizeRows X` has sample mean zero. -/
theorem sampleMean_row_standardizeRows {κ : Type*} (X : Matrix κ ι ℝ) (k : κ) :
    sampleMean (standardizeRows X k) = 0 := by
  rw [sampleMean_apply, sum_row_standardizeRows, zero_div]

/-- Every nonconstant row of `ProbabilityTheory.standardizeRows X` has squared $\ell_2$ norm $1$. -/
theorem sum_sq_row_standardizeRows {κ : Type*} (X : Matrix κ ι ℝ) {k : κ}
    (hk : ∃ i j, X k i ≠ X k j) : ∑ i, standardizeRows X k i ^ 2 = 1 := by
  simp only [standardizeRows_apply, sum_sq_standardizeVec_of_exists_ne hk]

/-- Every constant row of `ProbabilityTheory.standardizeRows X` vanishes identically. -/
theorem row_standardizeRows_eq_zero {κ : Type*} (X : Matrix κ ι ℝ) {k : κ}
    (hk : ∀ i j, X k i = X k j) : standardizeRows X k = 0 := by
  ext i
  have hrow := standardizeVec_of_forall_eq hk
  rw [standardizeRows_apply, hrow, Pi.zero_apply]

end StandardizationTheorems

section Witnesses

/-- Non-vacuity witness on $\mathrm{Fin}\,2 \to \mathbb{R}$ exhibiting a nonconstant vector
`![0, 2]` whose standardized form has unit $\ell_2$ norm and zero sample mean. -/
theorem exists_nontrivial_standardizeVec_unit_norm :
    ∃ x : Fin 2 → ℝ,
      ‖WithLp.toLp 2 (standardizeVec x)‖ = 1 ∧ sampleMean (standardizeVec x) = 0 :=
  ⟨![0, 2], norm_toLp_standardizeVec_of_exists_ne ⟨0, 1, by norm_num⟩, sampleMean_standardizeVec _⟩

/-- Non-tautology witness on $\mathrm{Fin}\,2 \to \mathbb{R}$ exhibiting a constant vector whose
centered $\ell_2$ norm and standardized vector vanish. -/
theorem exists_nontrivial_standardizeVec_eq_zero :
    ∃ x : Fin 2 → ℝ, standardizeVec x = 0 ∧ centeredL2Norm x = 0 :=
  ⟨fun _ ↦ 3, standardizeVec_const 3, centeredL2Norm_const 3⟩

/-- Matrix row-standardization witness on $\mathrm{Fin}\,2 \times \mathrm{Fin}\,2$ separating a
unit-norm nonconstant row from a zeroed constant row. -/
theorem exists_nontrivial_standardizeRows_row_split :
    ∃ X : Matrix (Fin 2) (Fin 2) ℝ,
      ∑ i, standardizeRows X 0 i ^ 2 = 1 ∧ standardizeRows X 1 = 0 := by
  refine ⟨Matrix.of (fun k i ↦ if k = 0 then (if i = 0 then 0 else 2) else 3), ?_, ?_⟩
  · exact sum_sq_row_standardizeRows _ ⟨0, 1, by norm_num⟩
  · exact row_standardizeRows_eq_zero _ fun i j ↦ by simp

end Witnesses

end ProbabilityTheory
