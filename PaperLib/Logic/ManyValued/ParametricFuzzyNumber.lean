module

public import PaperLib.Logic.ManyValued.FuzzyNumber

/-!
# Goetschel–Voxman Parametric Fuzzy Numbers and Supremum Hausdorff Metric

This module develops the parametric endpoint representation of real fuzzy numbers due to
Goetschel and Voxman, together with fuzzy addition, sign-splitting real scalar multiplication, the
supremum Hausdorff metric, completeness of the fuzzy number space, and the level-set bridge from
admissible fuzzy sets on `ℝ`:

1. **Parametric fuzzy numbers** (`FuzzySet.ParametricFuzzyNumber`): pairs `(lower, upper)` of
   functions `unitInterval → ℝ` such that `lower` is monotone nondecreasing, `upper` is antitone
   nonincreasing, both are left-continuous on `Set.Ioc (0 : unitInterval) 1`, and
   `lower μ ≤ upper μ` for all `μ : unitInterval`.
2. **Algebraic operations and cone distributivity**: crisp embedding
   `FuzzySet.ParametricFuzzyNumber.crisp`, fuzzy addition (`AddCommMonoid`), sign-splitting scalar
   multiplication by `ℝ`, non-existence of additive inverses for non-crisp fuzzy numbers, and
   distributivity over same-sign scalar sums.
3. **Supremum Hausdorff metric and completeness**: `MetricSpace` and `CompleteSpace` instances on
   `FuzzySet.ParametricFuzzyNumber`, translation invariance, absolute homogeneity, subadditivity,
   and the bridge `FuzzySet.IsAdmissibleFuzzySet.toParametricFuzzyNumber` from admissible fuzzy
   sets on `ℝ`.

## Main declarations

- `FuzzySet.ParametricFuzzyNumber`, `FuzzySet.ParametricFuzzyNumber.crisp`,
  `FuzzySet.ParametricFuzzyNumber.instAddCommMonoid`,
  `FuzzySet.ParametricFuzzyNumber.instSMulReal`.
- `FuzzySet.ParametricFuzzyNumber.no_add_inverse_of_noncrisp`,
  `FuzzySet.ParametricFuzzyNumber.add_smul_of_nonneg`,
  `FuzzySet.ParametricFuzzyNumber.add_smul_of_nonpos`,
  `FuzzySet.ParametricFuzzyNumber.smul_add`,
  `FuzzySet.ParametricFuzzyNumber.mul_smul`.
- `FuzzySet.ParametricFuzzyNumber.instMetricSpace`,
  `FuzzySet.ParametricFuzzyNumber.instCompleteSpace`,
  `FuzzySet.ParametricFuzzyNumber.dist_add_right`,
  `FuzzySet.ParametricFuzzyNumber.dist_smul`,
  `FuzzySet.ParametricFuzzyNumber.dist_add_add_le`,
  `FuzzySet.ParametricFuzzyNumber.dist_smul_sub_smul_le`,
  `FuzzySet.IsAdmissibleFuzzySet.toParametricFuzzyNumber`.
-/

@[expose] public section

open Filter Set Topology
open scoped unitInterval

namespace FuzzySet

/-- A real fuzzy number in Goetschel–Voxman parametric form, represented by its lower and upper
$\alpha$-cut endpoint functions `lower, upper : I → ℝ`. -/
@[ext]
structure ParametricFuzzyNumber where
  /-- Lower endpoint function `μ ↦ p̲(μ)`. -/
  lower : I → ℝ
  /-- Upper endpoint function `μ ↦ p̄(μ)`. -/
  upper : I → ℝ
  /-- The lower endpoint function is nondecreasing on `[0, 1]`. -/
  monotone_lower : Monotone lower
  /-- The upper endpoint function is nonincreasing on `[0, 1]`. -/
  antitone_upper : Antitone upper
  /-- The lower endpoint function is left-continuous on `(0, 1]`. -/
  leftContinuous_lower : ∀ μ ∈ Ioc (0 : I) 1, ContinuousWithinAt lower (Iic μ) μ
  /-- The upper endpoint function is left-continuous on `(0, 1]`. -/
  leftContinuous_upper : ∀ μ ∈ Ioc (0 : I) 1, ContinuousWithinAt upper (Iic μ) μ
  /-- Every $\alpha$-cut interval is nonempty (`p̲(μ) ≤ p̄(μ)`). -/
  lower_le_upper : ∀ μ : I, lower μ ≤ upper μ

namespace ParametricFuzzyNumber

section OrderBounds

/-- For every `p : ParametricFuzzyNumber` and `μ : I`, `p.lower 0 ≤ p.lower μ`. -/
lemma lower_zero_le (p : ParametricFuzzyNumber) (μ : I) : p.lower 0 ≤ p.lower μ :=
  p.monotone_lower (Subtype.coe_le_coe.mp μ.2.1)

/-- For every `p : ParametricFuzzyNumber` and `μ : I`, `p.upper μ ≤ p.upper 0`. -/
lemma le_upper_zero (p : ParametricFuzzyNumber) (μ : I) : p.upper μ ≤ p.upper 0 :=
  p.antitone_upper (Subtype.coe_le_coe.mp μ.2.1)

/-- Every endpoint value `p.lower μ` lies in `[p.lower 0, p.upper 0]`. -/
lemma lower_mem_Icc (p : ParametricFuzzyNumber) (μ : I) :
    p.lower μ ∈ Icc (p.lower 0) (p.upper 0) :=
  ⟨p.lower_zero_le μ, (p.lower_le_upper μ).trans (p.le_upper_zero μ)⟩

/-- Every endpoint value `p.upper μ` lies in `[p.lower 0, p.upper 0]`. -/
lemma upper_mem_Icc (p : ParametricFuzzyNumber) (μ : I) :
    p.upper μ ∈ Icc (p.lower 0) (p.upper 0) :=
  ⟨(p.lower_zero_le μ).trans (p.lower_le_upper μ), p.le_upper_zero μ⟩

/-- The absolute value of `p.lower μ` is bounded by `max |p.lower 0| |p.upper 0|`. -/
lemma abs_lower_le (p : ParametricFuzzyNumber) (μ : I) :
    |p.lower μ| ≤ max |p.lower 0| |p.upper 0| := by
  rw [abs_le]
  refine ⟨?_, ?_⟩
  · linarith [neg_abs_le (p.lower 0), p.lower_zero_le μ, le_max_left |p.lower 0| |p.upper 0|]
  · exact ((p.lower_le_upper μ).trans (p.le_upper_zero μ)).trans
      ((le_abs_self _).trans (le_max_right _ _))

/-- The absolute value of `p.upper μ` is bounded by `max |p.lower 0| |p.upper 0|`. -/
lemma abs_upper_le (p : ParametricFuzzyNumber) (μ : I) :
    |p.upper μ| ≤ max |p.lower 0| |p.upper 0| := by
  rw [abs_le]
  refine ⟨?_, ?_⟩
  · have h1 := (p.lower_zero_le μ).trans (p.lower_le_upper μ)
    linarith [neg_abs_le (p.lower 0), le_max_left |p.lower 0| |p.upper 0|]
  · exact (p.le_upper_zero μ).trans ((le_abs_self _).trans (le_max_right _ _))

end OrderBounds

section Algebra

/-- Embed a real number `c : ℝ` as a crisp parametric fuzzy number `(c, c)`. -/
def crisp (c : ℝ) : ParametricFuzzyNumber where
  lower _ := c
  upper _ := c
  monotone_lower _ _ _ := le_rfl
  antitone_upper _ _ _ := le_rfl
  leftContinuous_lower _ _ := continuousWithinAt_const
  leftContinuous_upper _ _ := continuousWithinAt_const
  lower_le_upper _ := le_rfl

/-- Lower endpoint of `crisp c`. -/
@[simp, grind =] lemma crisp_lower (c : ℝ) (μ : I) : (crisp c).lower μ = c := rfl

/-- Upper endpoint of `crisp c`. -/
@[simp, grind =] lemma crisp_upper (c : ℝ) (μ : I) : (crisp c).upper μ = c := rfl

/-- The crisp zero fuzzy number `0 = crisp 0`. -/
instance instZero : Zero ParametricFuzzyNumber where
  zero := crisp 0

/-- Lower endpoint of `0 : ParametricFuzzyNumber`. -/
@[simp, grind =] lemma zero_lower (μ : I) : (0 : ParametricFuzzyNumber).lower μ = 0 := rfl

/-- Upper endpoint of `0 : ParametricFuzzyNumber`. -/
@[simp, grind =] lemma zero_upper (μ : I) : (0 : ParametricFuzzyNumber).upper μ = 0 := rfl

/-- `ParametricFuzzyNumber` is inhabited by `0`. -/
instance instInhabited : Inhabited ParametricFuzzyNumber where
  default := 0

/-- Pointwise $\alpha$-cut addition `p + q` of parametric fuzzy numbers. -/
instance instAdd : Add ParametricFuzzyNumber where
  add p q :=
    { lower := fun μ ↦ p.lower μ + q.lower μ
      upper := fun μ ↦ p.upper μ + q.upper μ
      monotone_lower := p.monotone_lower.add q.monotone_lower
      antitone_upper := p.antitone_upper.add q.antitone_upper
      leftContinuous_lower := fun μ hμ ↦
        (p.leftContinuous_lower μ hμ).add (q.leftContinuous_lower μ hμ)
      leftContinuous_upper := fun μ hμ ↦
        (p.leftContinuous_upper μ hμ).add (q.leftContinuous_upper μ hμ)
      lower_le_upper := fun μ ↦ add_le_add (p.lower_le_upper μ) (q.lower_le_upper μ) }

/-- Lower endpoint of `p + q`. -/
@[simp, grind =] lemma add_lower (p q : ParametricFuzzyNumber) (μ : I) :
    (p + q).lower μ = p.lower μ + q.lower μ := rfl

/-- Upper endpoint of `p + q`. -/
@[simp, grind =] lemma add_upper (p q : ParametricFuzzyNumber) (μ : I) :
    (p + q).upper μ = p.upper μ + q.upper μ := rfl

/-- Commutative additive monoid structure on `ParametricFuzzyNumber`. -/
instance instAddCommMonoid : AddCommMonoid ParametricFuzzyNumber where
  add_assoc p q r := by ext μ <;> simp [add_assoc]
  zero_add p := by ext μ <;> simp
  add_zero p := by ext μ <;> simp
  add_comm p q := by ext μ <;> simp [add_comm]
  nsmul n p :=
    { lower := fun μ ↦ (n : ℝ) * p.lower μ
      upper := fun μ ↦ (n : ℝ) * p.upper μ
      monotone_lower := fun _ _ h ↦
        mul_le_mul_of_nonneg_left (p.monotone_lower h) (Nat.cast_nonneg n)
      antitone_upper := fun _ _ h ↦
        mul_le_mul_of_nonneg_left (p.antitone_upper h) (Nat.cast_nonneg n)
      leftContinuous_lower := fun μ hμ ↦ continuousWithinAt_const.mul (p.leftContinuous_lower μ hμ)
      leftContinuous_upper := fun μ hμ ↦ continuousWithinAt_const.mul (p.leftContinuous_upper μ hμ)
      lower_le_upper := fun μ ↦ mul_le_mul_of_nonneg_left (p.lower_le_upper μ) (Nat.cast_nonneg n) }
  nsmul_zero p := by ext μ <;> change ((0 : ℕ) : ℝ) * _ = 0 <;> simp
  nsmul_succ n p := by
    ext μ <;> change ((n + 1 : ℕ) : ℝ) * _ = (n : ℝ) * _ + _ <;> push_cast <;> ring

/-- Lower endpoint of `(n : ℕ) • p`. -/
@[simp, grind =] lemma nsmul_lower (n : ℕ) (p : ParametricFuzzyNumber) (μ : I) :
    (n • p).lower μ = (n : ℝ) * p.lower μ := rfl

/-- Upper endpoint of `(n : ℕ) • p`. -/
@[simp, grind =] lemma nsmul_upper (n : ℕ) (p : ParametricFuzzyNumber) (μ : I) :
    (n • p).upper μ = (n : ℝ) * p.upper μ := rfl

/-- Sign-splitting real scalar multiplication `γ • p` on `ParametricFuzzyNumber`. -/
noncomputable instance instSMulReal : SMul ℝ ParametricFuzzyNumber where
  smul γ p :=
    { lower := fun μ ↦ if 0 ≤ γ then γ * p.lower μ else γ * p.upper μ
      upper := fun μ ↦ if 0 ≤ γ then γ * p.upper μ else γ * p.lower μ
      monotone_lower := by
        intro μ₁ μ₂ h
        split_ifs with hγ
        · exact mul_le_mul_of_nonneg_left (p.monotone_lower h) hγ
        · exact mul_le_mul_of_nonpos_left (p.antitone_upper h) (le_of_not_ge hγ)
      antitone_upper := by
        intro μ₁ μ₂ h
        split_ifs with hγ
        · exact mul_le_mul_of_nonneg_left (p.antitone_upper h) hγ
        · exact mul_le_mul_of_nonpos_left (p.monotone_lower h) (le_of_not_ge hγ)
      leftContinuous_lower := by
        intro μ hμ
        split_ifs with hγ
        · exact continuousWithinAt_const.mul (p.leftContinuous_lower μ hμ)
        · exact continuousWithinAt_const.mul (p.leftContinuous_upper μ hμ)
      leftContinuous_upper := by
        intro μ hμ
        split_ifs with hγ
        · exact continuousWithinAt_const.mul (p.leftContinuous_upper μ hμ)
        · exact continuousWithinAt_const.mul (p.leftContinuous_lower μ hμ)
      lower_le_upper := by
        intro μ
        split_ifs with hγ
        · exact mul_le_mul_of_nonneg_left (p.lower_le_upper μ) hγ
        · exact mul_le_mul_of_nonpos_left (p.lower_le_upper μ) (le_of_not_ge hγ) }

/-- Lower endpoint of `γ • p`. -/
lemma smul_lower (γ : ℝ) (p : ParametricFuzzyNumber) (μ : I) :
    (γ • p).lower μ = if 0 ≤ γ then γ * p.lower μ else γ * p.upper μ := rfl

/-- Upper endpoint of `γ • p`. -/
lemma smul_upper (γ : ℝ) (p : ParametricFuzzyNumber) (μ : I) :
    (γ • p).upper μ = if 0 ≤ γ then γ * p.upper μ else γ * p.lower μ := rfl

/-- Lower endpoint of `γ • p` for nonnegative `γ ≥ 0`. -/
@[simp] lemma smul_lower_of_nonneg {γ : ℝ} (hγ : 0 ≤ γ) (p : ParametricFuzzyNumber) (μ : I) :
    (γ • p).lower μ = γ * p.lower μ := ite_eq_left_iff.mpr fun h ↦ absurd hγ h

/-- Upper endpoint of `γ • p` for nonnegative `γ ≥ 0`. -/
@[simp] lemma smul_upper_of_nonneg {γ : ℝ} (hγ : 0 ≤ γ) (p : ParametricFuzzyNumber) (μ : I) :
    (γ • p).upper μ = γ * p.upper μ := ite_eq_left_iff.mpr fun h ↦ absurd hγ h

/-- Lower endpoint of `γ • p` for negative `γ < 0`. -/
lemma smul_lower_of_neg {γ : ℝ} (hγ : γ < 0) (p : ParametricFuzzyNumber) (μ : I) :
    (γ • p).lower μ = γ * p.upper μ := ite_eq_right fun h ↦ absurd h (not_le.mpr hγ)

/-- Upper endpoint of `γ • p` for negative `γ < 0`. -/
lemma smul_upper_of_neg {γ : ℝ} (hγ : γ < 0) (p : ParametricFuzzyNumber) (μ : I) :
    (γ • p).upper μ = γ * p.lower μ := ite_eq_right fun h ↦ absurd h (not_le.mpr hγ)

/-- Zero scalar multiplication yields `0`. -/
@[simp, grind =] lemma zero_smul (p : ParametricFuzzyNumber) : (0 : ℝ) • p = 0 := by
  ext μ <;> simp

/-- Scalar multiplication of `0` yields `0`. -/
@[simp, grind =] lemma smul_zero (γ : ℝ) : γ • (0 : ParametricFuzzyNumber) = 0 := by
  ext μ <;> simp [smul_lower, smul_upper]

/-- Unit scalar multiplication `1 • p = p`. -/
@[simp, grind =] lemma one_smul (p : ParametricFuzzyNumber) : (1 : ℝ) • p = p := by
  ext μ <;> simp

/-- A non-crisp parametric fuzzy number admits no additive inverse in `ParametricFuzzyNumber`. -/
theorem no_add_inverse_of_noncrisp {p : ParametricFuzzyNumber}
    (h : ∃ μ : I, p.lower μ < p.upper μ) : ¬ ∃ q : ParametricFuzzyNumber, p + q = 0 := by
  rintro ⟨q, hpq⟩
  obtain ⟨μ, hμ⟩ := h
  have hlo : p.lower μ + q.lower μ = 0 := congr_arg (fun r ↦ r.lower μ) hpq
  have hhi : p.upper μ + q.upper μ = 0 := congr_arg (fun r ↦ r.upper μ) hpq
  linarith [q.lower_le_upper μ]

/-- Distributivity `(a + b) • p = a • p + b • p` holds when `0 ≤ a` and `0 ≤ b`. -/
theorem add_smul_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (p : ParametricFuzzyNumber) :
    (a + b) • p = a • p + b • p := by
  ext μ <;> simp [add_nonneg ha hb, ha, hb, add_mul]

/-- Distributivity `(a + b) • p = a • p + b • p` holds when `a ≤ 0` and `b ≤ 0`. -/
theorem add_smul_of_nonpos {a b : ℝ} (ha : a ≤ 0) (hb : b ≤ 0) (p : ParametricFuzzyNumber) :
    (a + b) • p = a • p + b • p := by
  ext μ
  · by_cases hab : 0 ≤ a + b <;> by_cases ha' : 0 ≤ a <;> by_cases hb' : 0 ≤ b <;>
      simp only [smul_lower, add_lower, hab, ha', hb', ↓reduceIte] <;>
      nlinarith [p.lower_le_upper μ]
  · by_cases hab : 0 ≤ a + b <;> by_cases ha' : 0 ≤ a <;> by_cases hb' : 0 ≤ b <;>
      simp only [smul_upper, add_upper, hab, ha', hb', ↓reduceIte] <;>
      nlinarith [p.lower_le_upper μ]

/-- Left distributivity `γ • (p + q) = γ • p + γ • q` holds for all `γ : ℝ`. -/
theorem smul_add (γ : ℝ) (p q : ParametricFuzzyNumber) :
    γ • (p + q) = γ • p + γ • q := by
  ext μ <;> by_cases hγ : 0 ≤ γ <;>
    simp only [smul_lower, smul_upper, add_lower, add_upper, hγ, ↓reduceIte] <;> ring

/-- Associativity `(a * b) • p = a • (b • p)` holds for all `a, b : ℝ`. -/
theorem mul_smul (a b : ℝ) (p : ParametricFuzzyNumber) :
    (a * b) • p = a • (b • p) := by
  rcases lt_trichotomy a 0 with ha | rfl | ha <;>
    rcases lt_trichotomy b 0 with hb | rfl | hb
  · have hab : 0 < a * b := mul_pos_of_neg_of_neg ha hb
    ext μ <;>
      simp [smul_lower_of_nonneg hab.le, smul_upper_of_nonneg hab.le,
        smul_lower_of_neg ha, smul_upper_of_neg ha,
        smul_lower_of_neg hb, smul_upper_of_neg hb, mul_assoc]
  · simp
  · have hab : a * b < 0 := mul_neg_of_neg_of_pos ha hb
    ext μ <;>
      simp [smul_lower_of_neg hab, smul_upper_of_neg hab,
        smul_lower_of_neg ha, smul_upper_of_neg ha,
        smul_lower_of_nonneg hb.le, smul_upper_of_nonneg hb.le, mul_assoc]
  · simp
  · simp
  · simp
  · have hab : a * b < 0 := mul_neg_of_pos_of_neg ha hb
    ext μ <;>
      simp [smul_lower_of_neg hab, smul_upper_of_neg hab,
        smul_lower_of_nonneg ha.le, smul_upper_of_nonneg ha.le,
        smul_lower_of_neg hb, smul_upper_of_neg hb, mul_assoc]
  · simp
  · have hab : 0 < a * b := mul_pos ha hb
    ext μ <;>
      simp [smul_lower_of_nonneg hab.le, smul_upper_of_nonneg hab.le,
        smul_lower_of_nonneg ha.le, smul_upper_of_nonneg ha.le,
        smul_lower_of_nonneg hb.le, smul_upper_of_nonneg hb.le, mul_assoc]

end Algebra

section Metric

private lemma levelDist_bddAbove (p q : ParametricFuzzyNumber) :
    BddAbove (range fun μ : I ↦ max |p.lower μ - q.lower μ| |p.upper μ - q.upper μ|) := by
  refine ⟨max |p.lower 0| |p.upper 0| + max |q.lower 0| |q.upper 0|, ?_⟩
  rintro _ ⟨μ, rfl⟩
  simp only [max_le_iff]
  refine ⟨?_, ?_⟩
  · exact (abs_sub _ _).trans (add_le_add (p.abs_lower_le μ) (q.abs_lower_le μ))
  · exact (abs_sub _ _).trans (add_le_add (p.abs_upper_le μ) (q.abs_upper_le μ))

/-- Supremum Hausdorff metric `⨆ μ : I, max |p̲(μ) - q̲(μ)| |p̄(μ) - q̄(μ)|` on
`ParametricFuzzyNumber`. -/
noncomputable instance instMetricSpace : MetricSpace ParametricFuzzyNumber where
  dist p q := ⨆ μ : I, max |p.lower μ - q.lower μ| |p.upper μ - q.upper μ|
  dist_self p := by simp
  dist_comm p q := by
    congr 1; ext μ
    simp [abs_sub_comm]
  dist_triangle p q r := by
    refine ciSup_le fun μ ↦ ?_
    have hlo : |p.lower μ - r.lower μ| ≤
        max |p.lower μ - q.lower μ| |p.upper μ - q.upper μ| +
        max |q.lower μ - r.lower μ| |q.upper μ - r.upper μ| :=
      (abs_sub_le _ (q.lower μ) _).trans (add_le_add (le_max_left _ _) (le_max_left _ _))
    have hhi : |p.upper μ - r.upper μ| ≤
        max |p.lower μ - q.lower μ| |p.upper μ - q.upper μ| +
        max |q.lower μ - r.lower μ| |q.upper μ - r.upper μ| :=
      (abs_sub_le _ (q.upper μ) _).trans (add_le_add (le_max_right _ _) (le_max_right _ _))
    exact (max_le hlo hhi).trans
      (add_le_add (le_ciSup (levelDist_bddAbove p q) μ) (le_ciSup (levelDist_bddAbove q r) μ))
  eq_of_dist_eq_zero {p q} h := by
    ext μ
    · have h0 : max |p.lower μ - q.lower μ| |p.upper μ - q.upper μ| ≤ 0 := by
        rw [← h]; exact le_ciSup (levelDist_bddAbove p q) μ
      exact sub_eq_zero.mp (abs_nonpos_iff.mp ((le_max_left _ _).trans h0))
    · have h0 : max |p.lower μ - q.lower μ| |p.upper μ - q.upper μ| ≤ 0 := by
        rw [← h]; exact le_ciSup (levelDist_bddAbove p q) μ
      exact sub_eq_zero.mp (abs_nonpos_iff.mp ((le_max_right _ _).trans h0))

/-- Definitional unfolding of `dist` on `ParametricFuzzyNumber`. -/
lemma dist_def (p q : ParametricFuzzyNumber) :
    dist p q = ⨆ μ : I, max |p.lower μ - q.lower μ| |p.upper μ - q.upper μ| := rfl

/-- Pointwise lower-endpoint difference is bounded by `dist p q`. -/
lemma abs_lower_sub_le_dist (p q : ParametricFuzzyNumber) (μ : I) :
    |p.lower μ - q.lower μ| ≤ dist p q := by
  rw [dist_def]
  exact (le_max_left _ _).trans (le_ciSup (levelDist_bddAbove p q) μ)

/-- Pointwise upper-endpoint difference is bounded by `dist p q`. -/
lemma abs_upper_sub_le_dist (p q : ParametricFuzzyNumber) (μ : I) :
    |p.upper μ - q.upper μ| ≤ dist p q := by
  rw [dist_def]
  exact (le_max_right _ _).trans (le_ciSup (levelDist_bddAbove p q) μ)

/-- `dist p q ≤ C` if and only if both endpoint differences are at most `C` at every
level `μ : I`. -/
theorem dist_le_iff {p q : ParametricFuzzyNumber} {C : ℝ} :
    dist p q ≤ C ↔ ∀ μ : I, |p.lower μ - q.lower μ| ≤ C ∧ |p.upper μ - q.upper μ| ≤ C := by
  refine ⟨fun h μ ↦ ⟨(abs_lower_sub_le_dist p q μ).trans h,
    (abs_upper_sub_le_dist p q μ).trans h⟩, fun h ↦ ?_⟩
  rw [dist_def]
  exact ciSup_le fun μ ↦ max_le (h μ).1 (h μ).2

/-- Right translation invariance `dist (p + r) (q + r) = dist p q`. -/
@[simp] theorem dist_add_right (p q r : ParametricFuzzyNumber) :
    dist (p + r) (q + r) = dist p q := by
  simp only [dist_def, add_lower, add_upper, add_sub_add_right_eq_sub]

/-- Left translation invariance `dist (r + p) (r + q) = dist p q`. -/
@[simp] theorem dist_add_left (p q r : ParametricFuzzyNumber) :
    dist (r + p) (r + q) = dist p q := by
  rw [add_comm r p, add_comm r q, dist_add_right]

/-- Subadditivity `dist (p₁ + q₁) (p₂ + q₂) ≤ dist p₁ p₂ + dist q₁ q₂`. -/
theorem dist_add_add_le (p₁ q₁ p₂ q₂ : ParametricFuzzyNumber) :
    dist (p₁ + q₁) (p₂ + q₂) ≤ dist p₁ p₂ + dist q₁ q₂ := by
  calc
    dist (p₁ + q₁) (p₂ + q₂) ≤ dist (p₁ + q₁) (p₂ + q₁) + dist (p₂ + q₁) (p₂ + q₂) :=
      dist_triangle _ _ _
    _ = dist p₁ p₂ + dist q₁ q₂ := by
      rw [dist_add_right, dist_add_left]

/-- Absolute homogeneity `dist (k • p) (k • q) = |k| * dist p q`. -/
@[simp] theorem dist_smul (k : ℝ) (p q : ParametricFuzzyNumber) :
    dist (k • p) (k • q) = |k| * dist p q := by
  refine le_antisymm ?_ ?_
  · rw [dist_le_iff]
    intro μ
    simp only [smul_lower, smul_upper]
    split_ifs with hk
    · rw [abs_of_nonneg hk]
      refine ⟨?_, ?_⟩
      · rw [← mul_sub, abs_mul, abs_of_nonneg hk]
        exact mul_le_mul_of_nonneg_left (abs_lower_sub_le_dist p q μ) hk
      · rw [← mul_sub, abs_mul, abs_of_nonneg hk]
        exact mul_le_mul_of_nonneg_left (abs_upper_sub_le_dist p q μ) hk
    · refine ⟨?_, ?_⟩
      · rw [← mul_sub, abs_mul]
        exact mul_le_mul_of_nonneg_left (abs_upper_sub_le_dist p q μ) (abs_nonneg k)
      · rw [← mul_sub, abs_mul]
        exact mul_le_mul_of_nonneg_left (abs_lower_sub_le_dist p q μ) (abs_nonneg k)
  · rcases eq_or_ne k 0 with rfl | hk0
    · simp
    · have habs : 0 < |k| := abs_pos.mpr hk0
      rw [← le_div_iff₀' habs, dist_def]
      refine ciSup_le fun μ ↦ ?_
      have hlo : |p.lower μ - q.lower μ| ≤ dist (k • p) (k • q) / |k| := by
        rw [le_div_iff₀' habs, ← abs_mul, mul_sub]
        by_cases hk : 0 ≤ k
        · simpa [smul_lower_of_nonneg hk] using abs_lower_sub_le_dist (k • p) (k • q) μ
        · simpa [smul_upper_of_neg (lt_of_not_ge hk)] using
            abs_upper_sub_le_dist (k • p) (k • q) μ
      have hhi : |p.upper μ - q.upper μ| ≤ dist (k • p) (k • q) / |k| := by
        rw [le_div_iff₀' habs, ← abs_mul, mul_sub]
        by_cases hk : 0 ≤ k
        · simpa [smul_upper_of_nonneg hk] using abs_upper_sub_le_dist (k • p) (k • q) μ
        · simpa [smul_lower_of_neg (lt_of_not_ge hk)] using
            abs_lower_sub_le_dist (k • p) (k • q) μ
      exact max_le hlo hhi

/-- Distance of `k • p` to `0` is `|k| * dist p 0`. -/
@[simp] theorem dist_smul_zero (k : ℝ) (p : ParametricFuzzyNumber) :
    dist (k • p) 0 = |k| * dist p 0 := by
  simpa using dist_smul k p 0

/-- Distance between two scalar multiples of the same fuzzy number `p` satisfies
`dist (a • p) (b • p) ≤ |a - b| * dist p 0`. -/
theorem dist_smul_sub_smul_le (a b : ℝ) (p : ParametricFuzzyNumber) :
    dist (a • p) (b • p) ≤ |a - b| * dist p 0 := by
  rw [dist_le_iff]
  intro μ
  have hlo0 : |p.lower μ| ≤ dist p 0 := by simpa using abs_lower_sub_le_dist p 0 μ
  have hhi0 : |p.upper μ| ≤ dist p 0 := by simpa using abs_upper_sub_le_dist p 0 μ
  simp only [smul_lower, smul_upper]
  split_ifs with ha hb hb2
  · refine ⟨?_, ?_⟩
    · rw [← sub_mul, abs_mul]
      exact mul_le_mul_of_nonneg_left hlo0 (abs_nonneg _)
    · rw [← sub_mul, abs_mul]
      exact mul_le_mul_of_nonneg_left hhi0 (abs_nonneg _)
  · have hb_neg : b < 0 := lt_of_not_ge hb
    have hab : |a| + |b| = |a - b| := by
      rw [abs_of_nonneg ha, abs_of_neg hb_neg, abs_of_nonneg (by linarith)]
      ring
    refine ⟨?_, ?_⟩
    · calc
        |a * p.lower μ - b * p.upper μ| ≤ |a * p.lower μ| + |b * p.upper μ| := abs_sub _ _
        _ = |a| * |p.lower μ| + |b| * |p.upper μ| := by simp [abs_mul]
        _ ≤ |a| * dist p 0 + |b| * dist p 0 := by gcongr
        _ = |a - b| * dist p 0 := by rw [← add_mul, hab]
    · calc
        |a * p.upper μ - b * p.lower μ| ≤ |a * p.upper μ| + |b * p.lower μ| := abs_sub _ _
        _ = |a| * |p.upper μ| + |b| * |p.lower μ| := by simp [abs_mul]
        _ ≤ |a| * dist p 0 + |b| * dist p 0 := by gcongr
        _ = |a - b| * dist p 0 := by rw [← add_mul, hab]
  · have ha_neg : a < 0 := lt_of_not_ge ha
    have hab : |a| + |b| = |a - b| := by
      rw [abs_of_neg ha_neg, abs_of_nonneg hb2, abs_of_nonpos (by linarith)]
      ring
    refine ⟨?_, ?_⟩
    · calc
        |a * p.upper μ - b * p.lower μ| ≤ |a * p.upper μ| + |b * p.lower μ| := abs_sub _ _
        _ = |a| * |p.upper μ| + |b| * |p.lower μ| := by simp [abs_mul]
        _ ≤ |a| * dist p 0 + |b| * dist p 0 := by gcongr
        _ = |a - b| * dist p 0 := by rw [← add_mul, hab]
    · calc
        |a * p.lower μ - b * p.upper μ| ≤ |a * p.lower μ| + |b * p.upper μ| := abs_sub _ _
        _ = |a| * |p.lower μ| + |b| * |p.upper μ| := by simp [abs_mul]
        _ ≤ |a| * dist p 0 + |b| * dist p 0 := by gcongr
        _ = |a - b| * dist p 0 := by rw [← add_mul, hab]
  · refine ⟨?_, ?_⟩
    · rw [← sub_mul, abs_mul]
      exact mul_le_mul_of_nonneg_left hhi0 (abs_nonneg _)
    · rw [← sub_mul, abs_mul]
      exact mul_le_mul_of_nonneg_left hlo0 (abs_nonneg _)

/-- Distance between crisp numbers equals their real distance `|a - b|`. -/
@[simp] theorem dist_crisp (a b : ℝ) : dist (crisp a) (crisp b) = |a - b| := by
  refine le_antisymm ?_ ?_
  · rw [dist_le_iff]
    intro _; exact ⟨le_rfl, le_rfl⟩
  · simpa using abs_lower_sub_le_dist (crisp a) (crisp b) 0

/-- `ParametricFuzzyNumber` is a complete metric space under the supremum Hausdorff distance. -/
instance instCompleteSpace : CompleteSpace ParametricFuzzyNumber := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hlo_cauchy : ∀ μ : I, CauchySeq (fun n ↦ (u n).lower μ) := by
    intro μ
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hu ε hε
    exact ⟨N, fun m hm n hn ↦
      (abs_lower_sub_le_dist (u m) (u n) μ).trans_lt (hN m hm n hn)⟩
  have hhi_cauchy : ∀ μ : I, CauchySeq (fun n ↦ (u n).upper μ) := by
    intro μ
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hu ε hε
    exact ⟨N, fun m hm n hn ↦
      (abs_upper_sub_le_dist (u m) (u n) μ).trans_lt (hN m hm n hn)⟩
  choose lo hlo using fun μ ↦ cauchySeq_tendsto_of_complete (hlo_cauchy μ)
  choose hi hhi using fun μ ↦ cauchySeq_tendsto_of_complete (hhi_cauchy μ)
  have hlo_unif : TendstoUniformly (fun n μ ↦ (u n).lower μ) lo atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    rw [Metric.cauchySeq_iff] at hu
    obtain ⟨N, hN⟩ := hu (ε / 2) (half_pos hε)
    rw [eventually_atTop]
    refine ⟨N, fun n hn μ ↦ ?_⟩
    have hlim : Tendsto (fun m ↦ dist ((u n).lower μ) ((u m).lower μ)) atTop
        (𝓝 (dist ((u n).lower μ) (lo μ))) :=
      tendsto_const_nhds.dist (hlo μ)
    have hle : dist (lo μ) ((u n).lower μ) ≤ ε / 2 := by
      rw [dist_comm]
      refine le_of_tendsto hlim ?_
      rw [eventually_atTop]
      refine ⟨N, fun m hm ↦ ?_⟩
      rw [Real.dist_eq]
      exact (abs_lower_sub_le_dist (u n) (u m) μ).trans (hN n hn m hm).le
    exact hle.trans_lt (half_lt_self hε)
  have hhi_unif : TendstoUniformly (fun n μ ↦ (u n).upper μ) hi atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    rw [Metric.cauchySeq_iff] at hu
    obtain ⟨N, hN⟩ := hu (ε / 2) (half_pos hε)
    rw [eventually_atTop]
    refine ⟨N, fun n hn μ ↦ ?_⟩
    have hlim : Tendsto (fun m ↦ dist ((u n).upper μ) ((u m).upper μ)) atTop
        (𝓝 (dist ((u n).upper μ) (hi μ))) :=
      tendsto_const_nhds.dist (hhi μ)
    have hle : dist (hi μ) ((u n).upper μ) ≤ ε / 2 := by
      rw [dist_comm]
      refine le_of_tendsto hlim ?_
      rw [eventually_atTop]
      refine ⟨N, fun m hm ↦ ?_⟩
      rw [Real.dist_eq]
      exact (abs_upper_sub_le_dist (u n) (u m) μ).trans (hN n hn m hm).le
    exact hle.trans_lt (half_lt_self hε)
  let pLim : ParametricFuzzyNumber :=
    { lower := lo
      upper := hi
      monotone_lower := fun μ₁ μ₂ h ↦
        le_of_tendsto_of_tendsto (hlo μ₁) (hlo μ₂)
          (Eventually.of_forall fun n ↦ (u n).monotone_lower h)
      antitone_upper := fun μ₁ μ₂ h ↦
        le_of_tendsto_of_tendsto (hhi μ₂) (hhi μ₁)
          (Eventually.of_forall fun n ↦ (u n).antitone_upper h)
      leftContinuous_lower := by
        intro μ hμ
        rw [Metric.continuousWithinAt_iff]
        intro ε hε
        obtain ⟨N, hN⟩ := eventually_atTop.mp
          ((Metric.tendstoUniformly_iff.mp hlo_unif) (ε / 3) (by positivity))
        obtain ⟨δ, hδ, hcont⟩ := Metric.continuousWithinAt_iff.mp
          ((u N).leftContinuous_lower μ hμ) (ε / 3) (by positivity)
        refine ⟨δ, hδ, fun ν hν hdist ↦ ?_⟩
        have h1 : dist (lo ν) ((u N).lower ν) < ε / 3 := hN N le_rfl ν
        have h2 : dist ((u N).lower ν) ((u N).lower μ) < ε / 3 := hcont hν hdist
        have h3 : dist ((u N).lower μ) (lo μ) < ε / 3 := by
          rw [dist_comm]; exact hN N le_rfl μ
        linarith [dist_triangle4 (lo ν) ((u N).lower ν) ((u N).lower μ) (lo μ)]
      leftContinuous_upper := by
        intro μ hμ
        rw [Metric.continuousWithinAt_iff]
        intro ε hε
        obtain ⟨N, hN⟩ := eventually_atTop.mp
          ((Metric.tendstoUniformly_iff.mp hhi_unif) (ε / 3) (by positivity))
        obtain ⟨δ, hδ, hcont⟩ := Metric.continuousWithinAt_iff.mp
          ((u N).leftContinuous_upper μ hμ) (ε / 3) (by positivity)
        refine ⟨δ, hδ, fun ν hν hdist ↦ ?_⟩
        have h1 : dist (hi ν) ((u N).upper ν) < ε / 3 := hN N le_rfl ν
        have h2 : dist ((u N).upper ν) ((u N).upper μ) < ε / 3 := hcont hν hdist
        have h3 : dist ((u N).upper μ) (hi μ) < ε / 3 := by
          rw [dist_comm]; exact hN N le_rfl μ
        linarith [dist_triangle4 (hi ν) ((u N).upper ν) ((u N).upper μ) (hi μ)]
      lower_le_upper := fun μ ↦
        le_of_tendsto_of_tendsto (hlo μ) (hhi μ)
          (Eventually.of_forall fun n ↦ (u n).lower_le_upper μ) }
  refine ⟨pLim, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  rw [Metric.tendstoUniformly_iff] at hlo_unif hhi_unif
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hlo_unif (ε / 2) (half_pos hε))
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (hhi_unif (ε / 2) (half_pos hε))
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  have hle : dist (u n) pLim ≤ ε / 2 := by
    rw [dist_le_iff]
    intro μ
    refine ⟨?_, ?_⟩
    · have h1 := hN₁ n (le_of_max_le_left hn) μ
      rw [Real.dist_eq, abs_sub_comm] at h1
      exact h1.le
    · have h2 := hN₂ n (le_of_max_le_right hn) μ
      rw [Real.dist_eq, abs_sub_comm] at h2
      exact h2.le
  exact hle.trans_lt (half_lt_self hε)

end Metric

end ParametricFuzzyNumber

section AdmissibleBridge

/-- For an admissible fuzzy set `(μ, Z)` on `ℝ`, the lower $\alpha$-cut endpoint function
`a ↦ lowerBound id (alphaCut μ Z a)` is nondecreasing on `[0, 1]`. -/
lemma IsAdmissibleFuzzySet.monotone_lowerBound_alphaCut {μ : ℝ → ℝ} {Z : Set ℝ}
    (hadm : IsAdmissibleFuzzySet μ Z) :
    Monotone (fun a : I ↦ lowerBound id (alphaCut μ Z (a : ℝ))) := by
  intro a b hab
  simp only [lowerBound_apply, Set.image_id]
  exact csInf_le_csInf (hadm.isCompact_alphaCut (a : ℝ)).bddBelow
    (hadm.nonempty_alphaCut b.2.2) (alphaCut_antitone μ Z hab)

/-- For an admissible fuzzy set `(μ, Z)` on `ℝ`, the upper $\alpha$-cut endpoint function
`a ↦ upperBound id (alphaCut μ Z a)` is nonincreasing on `[0, 1]`. -/
lemma IsAdmissibleFuzzySet.antitone_upperBound_alphaCut {μ : ℝ → ℝ} {Z : Set ℝ}
    (hadm : IsAdmissibleFuzzySet μ Z) :
    Antitone (fun a : I ↦ upperBound id (alphaCut μ Z (a : ℝ))) := by
  intro a b hab
  simp only [upperBound_apply, Set.image_id]
  exact csSup_le_csSup (hadm.isCompact_alphaCut (a : ℝ)).bddAbove
    (hadm.nonempty_alphaCut b.2.2) (alphaCut_antitone μ Z hab)

private lemma IsAdmissibleFuzzySet.alphaCut_subset_Ioo_of_lt {μ : ℝ → ℝ} {Z : Set ℝ}
    (hadm : IsAdmissibleFuzzySet μ Z) {a : I} (ha : a ∈ Ioc (0 : I) 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ b ∈ Ioo (0 : I) a, alphaCut μ Z (b : ℝ) ⊆
      Ioo (lowerBound id (alphaCut μ Z (a : ℝ)) - ε)
          (upperBound id (alphaCut μ Z (a : ℝ)) + ε) := by
  have ha0 : 0 < (a : ℝ) := Subtype.coe_lt_coe.mpr ha.1
  let U : Set ℝ := Ioo (lowerBound id (alphaCut μ Z (a : ℝ)) - ε)
    (upperBound id (alphaCut μ Z (a : ℝ)) + ε)
  have hsubU : alphaCut μ Z (a : ℝ) ⊆ U := by
    intro x hx
    have hlo : lowerBound id (alphaCut μ Z (a : ℝ)) ≤ x := by
      simpa [lowerBound_apply] using
        csInf_le (hadm.isCompact_alphaCut (a : ℝ)).bddBelow hx
    have hhi : x ≤ upperBound id (alphaCut μ Z (a : ℝ)) := by
      simpa [upperBound_apply] using
        le_csSup (hadm.isCompact_alphaCut (a : ℝ)).bddAbove hx
    exact ⟨by linarith, by linarith⟩
  let bMid : I := ⟨(a : ℝ) / 2, ⟨by linarith, by linarith [a.2.2]⟩⟩
  have hbMid_pos : 0 < (bMid : ℝ) := half_pos ha0
  have hbMid_lt : bMid < a := Subtype.coe_lt_coe.mp (half_lt_self ha0)
  let J := {b : I // b ∈ Ioo bMid a}
  have hinter : (⋂ b : J, alphaCut μ Z (b.1 : ℝ)) ⊆ U := by
    intro x hx
    simp only [mem_iInter] at hx
    let q : J := ⟨⟨((bMid : ℝ) + a) / 2, ⟨by dsimp [bMid]; linarith,
      by dsimp [bMid]; linarith [a.2.2]⟩⟩,
      ⟨Subtype.coe_lt_coe.mp (by dsimp [bMid]; linarith),
       Subtype.coe_lt_coe.mp (by dsimp [bMid]; linarith)⟩⟩
    have hq_pos : 0 < (q.1 : ℝ) := by dsimp [q, bMid]; linarith
    have hxZ : x ∈ Z := ((mem_alphaCut_of_pos hq_pos).mp (hx q)).1
    have hle_a : (a : ℝ) ≤ μ x := by
      refine le_of_forall_lt_imp_le_of_dense fun r hr ↦ ?_
      let rVal : ℝ := max r ((q.1 : ℝ))
      have hrVal_gt : (bMid : ℝ) < rVal :=
        lt_of_lt_of_le (Subtype.coe_lt_coe.mpr q.2.1) (le_max_right _ _)
      have hrVal_lt : rVal < (a : ℝ) := max_lt hr (Subtype.coe_lt_coe.mpr q.2.2)
      let r' : J := ⟨⟨rVal, ⟨by linarith [bMid.2.1], hrVal_lt.le.trans a.2.2⟩⟩,
        ⟨Subtype.coe_lt_coe.mp hrVal_gt, Subtype.coe_lt_coe.mp hrVal_lt⟩⟩
      have hr'_pos : 0 < (r'.1 : ℝ) := hbMid_pos.trans hrVal_gt
      have hxr' := ((mem_alphaCut_of_pos hr'_pos).mp (hx r')).2
      exact (le_max_left r (q.1 : ℝ)).trans hxr'
    exact hsubU ((mem_alphaCut_of_pos ha0).mpr ⟨hxZ, hle_a⟩)
  have hdisj : Disjoint (alphaCut μ Z (bMid : ℝ)) (⋂ b : J, (alphaCut μ Z (b.1 : ℝ) \ U)) := by
    refine Set.disjoint_left.mpr fun x _ hxAll ↦ ?_
    simp only [mem_iInter, Set.mem_sdiff] at hxAll
    have hq_mem : ((⟨((bMid : ℝ) + a) / 2, ⟨by dsimp [bMid]; linarith,
        by dsimp [bMid]; linarith [a.2.2]⟩⟩ : I)) ∈ Ioo bMid a :=
      ⟨Subtype.coe_lt_coe.mp (by dsimp [bMid]; linarith),
       Subtype.coe_lt_coe.mp (by dsimp [bMid]; linarith)⟩
    have hxU : x ∈ U := hinter (mem_iInter.mpr fun b ↦ (hxAll b).1)
    exact (hxAll ⟨_, hq_mem⟩).2 hxU
  obtain ⟨s, hs⟩ := (hadm.isCompact_alphaCut (bMid : ℝ)).elim_finite_subfamily_closed
    (fun b : J ↦ alphaCut μ Z (b.1 : ℝ) \ U)
    (fun b ↦ (isClosed_alphaCut_of_isClosed_superlevel hadm.isClosed_superlevel _).sdiff
      isOpen_Ioo)
    hdisj
  by_cases hs_ne : s.Nonempty
  · let b₀ : J := s.sup' hs_ne id
    have hb₀_mem : b₀.1 ∈ Ioo (0 : I) a :=
      ⟨lt_trans (Subtype.coe_lt_coe.mpr hbMid_pos) b₀.2.1, b₀.2.2⟩
    refine ⟨b₀.1, hb₀_mem, fun x hx ↦ ?_⟩
    by_contra hxU
    have hx_bMid : x ∈ alphaCut μ Z (bMid : ℝ) :=
      alphaCut_antitone μ Z b₀.2.1.le hx
    have hx_inter : x ∈ ⋂ b ∈ s, (alphaCut μ Z (b.1 : ℝ) \ U) := by
      refine mem_iInter₂.mpr fun b hb ↦ ⟨?_, hxU⟩
      exact alphaCut_antitone μ Z (Finset.le_sup' id hb) hx
    exact Set.disjoint_left.mp hs hx_bMid hx_inter
  · rw [Finset.not_nonempty_iff_eq_empty] at hs_ne
    refine ⟨bMid, ⟨Subtype.coe_lt_coe.mpr hbMid_pos, hbMid_lt⟩, fun x hx ↦ ?_⟩
    by_contra hxU
    have hx_inter : x ∈ ⋂ b ∈ s, (alphaCut μ Z (b.1 : ℝ) \ U) := by simp [hs_ne]
    exact Set.disjoint_left.mp hs hx hx_inter

/-- Construct the Goetschel–Voxman `ParametricFuzzyNumber` from an admissible fuzzy set `(μ, Z)`
on `ℝ` by taking the lower and upper bounds of its topological $\alpha$-cuts. -/
noncomputable def IsAdmissibleFuzzySet.toParametricFuzzyNumber {μ : ℝ → ℝ} {Z : Set ℝ}
    (hadm : IsAdmissibleFuzzySet μ Z) : ParametricFuzzyNumber where
  lower a := lowerBound id (alphaCut μ Z (a : ℝ))
  upper a := upperBound id (alphaCut μ Z (a : ℝ))
  monotone_lower := hadm.monotone_lowerBound_alphaCut
  antitone_upper := hadm.antitone_upperBound_alphaCut
  leftContinuous_lower := by
    intro a ha
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    obtain ⟨b₀, hb₀, hsub⟩ := hadm.alphaCut_subset_Ioo_of_lt ha (half_pos hε)
    refine ⟨(a : ℝ) - (b₀ : ℝ), sub_pos.mpr (Subtype.coe_lt_coe.mpr hb₀.2), fun b hba hdist ↦ ?_⟩
    have hb_ge : b₀ ≤ b := by
      rw [Subtype.dist_eq, Real.dist_eq, abs_sub_comm,
        abs_of_nonneg (sub_nonneg.mpr (Subtype.coe_le_coe.mpr hba))] at hdist
      exact Subtype.coe_le_coe.mp (by linarith)
    have hle : lowerBound id (alphaCut μ Z (b : ℝ)) ≤ lowerBound id (alphaCut μ Z (a : ℝ)) :=
      hadm.monotone_lowerBound_alphaCut hba
    have hge : lowerBound id (alphaCut μ Z (a : ℝ)) - ε / 2 ≤
        lowerBound id (alphaCut μ Z (b : ℝ)) := by
      obtain ⟨x, hx, hxeq⟩ := exists_mem_alphaCut_eq_lowerBound hadm continuousOn_id b.2.2
      have hxU := hsub (alphaCut_antitone μ Z hb_ge hx)
      rw [← hxeq, id_eq]
      exact hxU.1.le
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hle)]
    linarith [half_lt_self hε]
  leftContinuous_upper := by
    intro a ha
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    obtain ⟨b₀, hb₀, hsub⟩ := hadm.alphaCut_subset_Ioo_of_lt ha (half_pos hε)
    refine ⟨(a : ℝ) - (b₀ : ℝ), sub_pos.mpr (Subtype.coe_lt_coe.mpr hb₀.2), fun b hba hdist ↦ ?_⟩
    have hb_ge : b₀ ≤ b := by
      rw [Subtype.dist_eq, Real.dist_eq, abs_sub_comm,
        abs_of_nonneg (sub_nonneg.mpr (Subtype.coe_le_coe.mpr hba))] at hdist
      exact Subtype.coe_le_coe.mp (by linarith)
    have hge : upperBound id (alphaCut μ Z (a : ℝ)) ≤ upperBound id (alphaCut μ Z (b : ℝ)) :=
      hadm.antitone_upperBound_alphaCut hba
    have hle : upperBound id (alphaCut μ Z (b : ℝ)) ≤
        upperBound id (alphaCut μ Z (a : ℝ)) + ε / 2 := by
      obtain ⟨x, hx, hxeq⟩ := exists_mem_alphaCut_eq_upperBound hadm continuousOn_id b.2.2
      have hxU := hsub (alphaCut_antitone μ Z hb_ge hx)
      rw [← hxeq, id_eq]
      exact hxU.2.le
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hge)]
    linarith [half_lt_self hε]
  lower_le_upper := by
    intro a
    obtain ⟨x, hx, hxeq⟩ := exists_mem_alphaCut_eq_lowerBound hadm continuousOn_id a.2.2
    rw [← hxeq]
    simpa [upperBound_apply] using le_csSup (hadm.isCompact_alphaCut (a : ℝ)).bddAbove hx

end AdmissibleBridge

end FuzzySet
