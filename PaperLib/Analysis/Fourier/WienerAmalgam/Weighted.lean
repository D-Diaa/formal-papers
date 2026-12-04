module

public import PaperLib.Analysis.Fourier.WienerAmalgam.Basic

import Mathlib.Analysis.PSeries

/-!
# Admissible Submultiplicative Decay Weights and Weighted Wiener Amalgam Embeddings

This module develops the weighted continuous Wiener amalgam theory on $\mathbb{R}$ corresponding to
`WienerAmalgam.MemWeightedWienerAmalgam₂` and `WienerAmalgam.wienerAmalgamTwoNorm`.

We introduce admissible submultiplicative decay weights `WienerAmalgam.IsAdmissibleDecayWeight`
(strictly positive, even, radially nondecreasing, submultiplicative, and inverse square-summable on
$\mathbb{Z}$) together with the standard polynomial family `WienerAmalgam.polyWeight`
($v_\alpha(x) = (1 + |x|)^\alpha$) and sub-exponential family `WienerAmalgam.subexpWeight`
($v_{r, \alpha}(x) = \exp(r |x|^\alpha)$). For arbitrary admissible weights we prove the uniform
lower bound $v(x) \ge v(0) \ge 1$, Borel measurability, the Cauchy–Schwarz embedding
$W(\mathcal{C}, \ell^2_v) \hookrightarrow W(\mathcal{C}, \ell^1)$, the weighted $L^2_v(\mathbb{R})$
embedding with sharp constant $v(1)$, and the regular $\ell^2_v(h\mathbb{Z})$ grid-sampling bound.
Finally, we establish sharp parameter characterizations for `polyWeight` ($\alpha > 1/2$) and
`subexpWeight` ($r > 0$, $0 < \alpha \le 1$) and prove quantitative embeddings of continuous
functions with algebraic or sub-exponential pointwise decay into $W(\mathcal{C}, \ell^2_v)$,
$W(\mathcal{C}, \ell^1)$, and $L^1(\mathbb{R})$.

## Main declarations

* `WienerAmalgam.IsAdmissibleDecayWeight`, `WienerAmalgam.polyWeight`,
  `WienerAmalgam.subexpWeight`: admissible submultiplicative decay weight predicate and standard
  polynomial and sub-exponential weight families, with `_def`, `_iff`, `_apply`, projection,
  positivity, symmetry, and measurability lemmas.
* `WienerAmalgam.IsAdmissibleDecayWeight.one_le_zero`,
  `WienerAmalgam.IsAdmissibleDecayWeight.one_le`,
  `WienerAmalgam.IsAdmissibleDecayWeight.apply_add_le_one_mul`,
  `WienerAmalgam.MemWeightedWienerAmalgam₂.memWienerAmalgam₁`,
  `WienerAmalgam.wienerAmalgamOneNorm_le_of_memWeightedWienerAmalgam₂`: lower bounds and
  Cauchy–Schwarz embedding $W(\mathcal{C}, \ell^2_v) \hookrightarrow W(\mathcal{C}, \ell^1)$.
* `WienerAmalgam.MemWeightedWienerAmalgam₂.memLp_weighted_two`,
  `WienerAmalgam.MemWeightedWienerAmalgam₂.integrable_norm_sq_mul_weight_sq`,
  `WienerAmalgam.integral_norm_sq_mul_weight_sq_le`,
  `WienerAmalgam.sqrt_integral_norm_sq_mul_weight_sq_le`,
  `WienerAmalgam.summable_norm_sq_sample_mul_weight_sq`,
  `WienerAmalgam.tsum_norm_sq_sample_mul_weight_sq_le`,
  `WienerAmalgam.mul_tsum_norm_sq_sample_mul_weight_sq_le`: weighted $L^2_v(\mathbb{R})$ and
  discrete $\ell^2_v(h\mathbb{Z})$ grid-sampling inequalities.
* `WienerAmalgam.isAdmissibleDecayWeight_polyWeight`,
  `WienerAmalgam.not_isAdmissibleDecayWeight_polyWeight_of_le_half`,
  `WienerAmalgam.isAdmissibleDecayWeight_polyWeight_iff`,
  `WienerAmalgam.isAdmissibleDecayWeight_subexpWeight`,
  `WienerAmalgam.not_isAdmissibleDecayWeight_subexpWeight_of_nonpos`,
  `WienerAmalgam.not_isAdmissibleDecayWeight_subexpWeight_of_one_lt`: admissibility and sharpness
  for polynomial and sub-exponential weights.
* `WienerAmalgam.bddAbove_range_norm_mul_polyWeight`,
  `WienerAmalgam.memWeightedWienerAmalgam₂_polyWeight_of_decay`,
  `WienerAmalgam.exists_wienerAmalgamTwoNorm_polyWeight_le_of_decay`,
  `WienerAmalgam.memWienerAmalgam₁_of_poly_decay`,
  `WienerAmalgam.integrable_of_poly_decay`,
  `WienerAmalgam.bddAbove_range_norm_mul_subexpWeight`,
  `WienerAmalgam.memWeightedWienerAmalgam₂_subexpWeight_of_decay`,
  `WienerAmalgam.exists_wienerAmalgamTwoNorm_subexpWeight_le_of_decay`,
  `WienerAmalgam.memWienerAmalgam₁_of_subexp_decay`,
  `WienerAmalgam.integrable_of_subexp_decay`: quantitative pointwise-decay embeddings.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace WienerAmalgam

/-! ### 1. Admissible Submultiplicative Decay Weights and Standard Families
(`def:wa-weighted-admissible`) -/

section WeightDefs

/-- A weight `v : ℝ → ℝ` is an *admissible submultiplicative decay weight* if it is strictly
positive, even, radially nondecreasing in `|x|`, submultiplicative under addition, and inverse
square-summable over `ℤ`. -/
@[expose] def IsAdmissibleDecayWeight (v : ℝ → ℝ) : Prop :=
  (∀ x : ℝ, 0 < v x) ∧
    (∀ x : ℝ, v (-x) = v x) ∧
    (∀ ⦃x y : ℝ⦄, |x| ≤ |y| → v x ≤ v y) ∧
    (∀ x y : ℝ, v (x + y) ≤ v x * v y) ∧
    Summable (fun l : ℤ ↦ (v (l : ℝ))⁻¹ ^ 2)

/-- Definitional unfolding of `IsAdmissibleDecayWeight`. -/
theorem isAdmissibleDecayWeight_def (v : ℝ → ℝ) :
    IsAdmissibleDecayWeight v =
      ((∀ x : ℝ, 0 < v x) ∧ (∀ x : ℝ, v (-x) = v x) ∧ (∀ ⦃x y : ℝ⦄, |x| ≤ |y| → v x ≤ v y) ∧
        (∀ x y : ℝ, v (x + y) ≤ v x * v y) ∧ Summable (fun l : ℤ ↦ (v (l : ℝ))⁻¹ ^ 2)) := by rfl

theorem isAdmissibleDecayWeight_iff {v : ℝ → ℝ} :
    IsAdmissibleDecayWeight v ↔
      (∀ x : ℝ, 0 < v x) ∧ (∀ x : ℝ, v (-x) = v x) ∧ (∀ ⦃x y : ℝ⦄, |x| ≤ |y| → v x ≤ v y) ∧
        (∀ x y : ℝ, v (x + y) ≤ v x * v y) ∧ Summable (fun l : ℤ ↦ (v (l : ℝ))⁻¹ ^ 2) := Iff.rfl

/-- Strict positivity of an admissible decay weight. -/
theorem IsAdmissibleDecayWeight.pos {v : ℝ → ℝ} (hv : IsAdmissibleDecayWeight v) (x : ℝ) :
    0 < v x := hv.1 x

/-- Nonnegativity of an admissible decay weight. -/
theorem IsAdmissibleDecayWeight.nonneg {v : ℝ → ℝ} (hv : IsAdmissibleDecayWeight v) (x : ℝ) :
    0 ≤ v x := (hv.pos x).le

/-- Nonvanishing of an admissible decay weight. -/
theorem IsAdmissibleDecayWeight.ne_zero {v : ℝ → ℝ} (hv : IsAdmissibleDecayWeight v) (x : ℝ) :
    v x ≠ 0 := (hv.pos x).ne'

/-- Because `v x > 0`, `|v x| = v x`. -/
theorem IsAdmissibleDecayWeight.abs_eq {v : ℝ → ℝ} (hv : IsAdmissibleDecayWeight v) (x : ℝ) :
    |v x| = v x := abs_of_pos (hv.pos x)

/-- Evenness `v (-x) = v x` of an admissible decay weight. -/
theorem IsAdmissibleDecayWeight.even {v : ℝ → ℝ} (hv : IsAdmissibleDecayWeight v) (x : ℝ) :
    v (-x) = v x := hv.2.1 x

/-- Radial invariance `v |x| = v x` of an admissible decay weight. -/
theorem IsAdmissibleDecayWeight.apply_abs {v : ℝ → ℝ} (hv : IsAdmissibleDecayWeight v) (x : ℝ) :
    v |x| = v x := by
  rcases le_or_gt 0 x with hx | hx
  · rw [abs_of_nonneg hx]
  · rw [abs_of_neg hx, hv.even]

/-- Radial monotonicity `|x| ≤ |y| → v x ≤ v y` of an admissible decay weight. -/
theorem IsAdmissibleDecayWeight.mono_abs {v : ℝ → ℝ} (hv : IsAdmissibleDecayWeight v) {x y : ℝ}
    (hxy : |x| ≤ |y|) : v x ≤ v y := hv.2.2.1 hxy

/-- Submultiplicativity `v (x + y) ≤ v x * v y` of an admissible decay weight. -/
theorem IsAdmissibleDecayWeight.submult {v : ℝ → ℝ} (hv : IsAdmissibleDecayWeight v) (x y : ℝ) :
    v (x + y) ≤ v x * v y := hv.2.2.2.1 x y

/-- Inverse square-summability `∑' l : ℤ, (v l)⁻¹ ^ 2 < ∞` of an admissible decay weight. -/
theorem IsAdmissibleDecayWeight.summable_inv_sq {v : ℝ → ℝ} (hv : IsAdmissibleDecayWeight v) :
    Summable (fun l : ℤ ↦ (v (l : ℝ))⁻¹ ^ 2) := hv.2.2.2.2

/-- Real-power form `Summable (fun l : ℤ ↦ |v l| ^ (-2 : ℝ))` of inverse square-summability. -/
theorem IsAdmissibleDecayWeight.summable_abs_rpow_neg_two {v : ℝ → ℝ}
    (hv : IsAdmissibleDecayWeight v) :
    Summable (fun l : ℤ ↦ |v (l : ℝ)| ^ (-2 : ℝ)) := by
  refine hv.summable_inv_sq.congr fun l ↦ ?_
  have hpos : 0 < v (l : ℝ) := hv.pos (l : ℝ)
  rw [hv.abs_eq, show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hpos.le,
    Real.rpow_natCast, inv_pow]

/-- Every admissible decay weight is Borel measurable on `ℝ` (as an even radially monotone map). -/
theorem IsAdmissibleDecayWeight.measurable {v : ℝ → ℝ} (hv : IsAdmissibleDecayWeight v) :
    Measurable v := by
  let g : ℝ → ℝ := fun t ↦ v (max t 0)
  have hg_mono : Monotone g := fun s t hst ↦ by
    have h0 : 0 ≤ max s 0 := le_max_right s 0
    have hle : max s 0 ≤ max t 0 := max_le_max_right 0 hst
    exact hv.mono_abs (by rw [abs_of_nonneg h0, abs_of_nonneg (h0.trans hle)]; exact hle)
  have hv_eq : v = fun x : ℝ ↦ g |x| := funext fun x ↦ by
    dsimp [g]; rw [max_eq_left (abs_nonneg x), hv.apply_abs]
  rw [hv_eq]
  exact hg_mono.measurable.comp continuous_abs.measurable

/-- The *polynomial weight* $v_\alpha(x) = (1 + |x|)^\alpha$ on `ℝ`. -/
def polyWeight (α : ℝ) (x : ℝ) : ℝ := (1 + |x|) ^ α

/-- Definitional unfolding of `polyWeight`. -/
theorem polyWeight_def (α : ℝ) : polyWeight α = fun x : ℝ ↦ (1 + |x|) ^ α := by rfl

@[simp, grind =] theorem polyWeight_apply (α x : ℝ) : polyWeight α x = (1 + |x|) ^ α := by rfl

/-- `polyWeight α x` is strictly positive for all `α, x : ℝ`. -/
theorem polyWeight_pos (α x : ℝ) : 0 < polyWeight α x :=
  Real.rpow_pos_of_pos (by positivity) α

/-- `polyWeight α x` is nonnegative for all `α, x : ℝ`. -/
theorem polyWeight_nonneg (α x : ℝ) : 0 ≤ polyWeight α x := (polyWeight_pos α x).le

/-- Evaluation of `polyWeight α` at `0`. -/
theorem polyWeight_zero (α : ℝ) : polyWeight α 0 = 1 := by simp [polyWeight_apply]

/-- Evaluation of `polyWeight α` at `1`. -/
theorem polyWeight_one (α : ℝ) : polyWeight α 1 = (2 : ℝ) ^ α := by
  rw [polyWeight_apply, abs_one]; norm_num

/-- `polyWeight α` is even. -/
theorem polyWeight_neg (α x : ℝ) : polyWeight α (-x) = polyWeight α x := by
  simp [polyWeight_apply]

/-- The *sub-exponential weight* $v_{r, \alpha}(x) = \exp(r |x|^\alpha)$ on `ℝ`. -/
def subexpWeight (r α : ℝ) (x : ℝ) : ℝ := Real.exp (r * |x| ^ α)

/-- Definitional unfolding of `subexpWeight`. -/
theorem subexpWeight_def (r α : ℝ) :
    subexpWeight r α = fun x : ℝ ↦ Real.exp (r * |x| ^ α) := by rfl

@[simp, grind =] theorem subexpWeight_apply (r α x : ℝ) :
    subexpWeight r α x = Real.exp (r * |x| ^ α) := by rfl

/-- `subexpWeight r α x` is strictly positive for all `r, α, x : ℝ`. -/
theorem subexpWeight_pos (r α x : ℝ) : 0 < subexpWeight r α x := Real.exp_pos _

/-- `subexpWeight r α x` is nonnegative for all `r, α, x : ℝ`. -/
theorem subexpWeight_nonneg (r α x : ℝ) : 0 ≤ subexpWeight r α x := (subexpWeight_pos r α x).le

/-- Evaluation of `subexpWeight r α` at `0` when `α ≠ 0`. -/
theorem subexpWeight_zero {r α : ℝ} (hα : α ≠ 0) : subexpWeight r α 0 = 1 := by
  rw [subexpWeight_apply, abs_zero, Real.zero_rpow hα, mul_zero, Real.exp_zero]

/-- Evaluation of `subexpWeight r α` at `1`. -/
theorem subexpWeight_one (r α : ℝ) : subexpWeight r α 1 = Real.exp r := by
  simp [subexpWeight_apply]

/-- `subexpWeight r α` is even. -/
theorem subexpWeight_neg (r α x : ℝ) : subexpWeight r α (-x) = subexpWeight r α x := by
  simp [subexpWeight_apply]

end WeightDefs

/-! ### 2. Embeddings and Sampling for General Admissible Weights
(`thm:wa-weighted-embeddings`) -/

section WeightedEmbeddings

/-- Every admissible decay weight satisfies `1 ≤ v 0`. -/
theorem IsAdmissibleDecayWeight.one_le_zero {v : ℝ → ℝ} (hv : IsAdmissibleDecayWeight v) :
    1 ≤ v 0 := by
  have h0 := hv.submult 0 0
  rw [add_zero] at h0
  nlinarith [hv.pos 0]

/-- Every admissible decay weight satisfies `1 ≤ v x` everywhere on `ℝ`. -/
theorem IsAdmissibleDecayWeight.one_le {v : ℝ → ℝ} (hv : IsAdmissibleDecayWeight v) (x : ℝ) :
    1 ≤ v x :=
  hv.one_le_zero.trans (hv.mono_abs (by simp [abs_nonneg]))

/-- Unit-interval shift control `v (x + l) ≤ v 1 * v l` for `x ∈ [0, 1]` and `l : ℤ`. -/
theorem IsAdmissibleDecayWeight.apply_add_le_one_mul {v : ℝ → ℝ} (hv : IsAdmissibleDecayWeight v)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (l : ℤ) :
    v (x + (l : ℝ)) ≤ v 1 * v (l : ℝ) := by
  have hx1 : v x ≤ v 1 := hv.mono_abs (by rw [abs_of_nonneg hx.1, abs_one]; exact hx.2)
  exact (hv.submult x (l : ℝ)).trans (mul_le_mul_of_nonneg_right hx1 (hv.nonneg (l : ℝ)))

/-- Floor control `v y ≤ v 1 * v ⌊y⌋` for all `y : ℝ`. -/
theorem IsAdmissibleDecayWeight.apply_le_one_mul_floor {v : ℝ → ℝ}
    (hv : IsAdmissibleDecayWeight v) (y : ℝ) :
    v y ≤ v 1 * v (⌊y⌋ : ℝ) := by
  have h := hv.apply_add_le_one_mul ⟨Int.fract_nonneg y, (Int.fract_lt_one y).le⟩ ⌊y⌋
  rwa [Int.fract_add_floor] at h

variable {E : Type*} [SeminormedAddCommGroup E]

private lemma sum_localSup_le_of_memWeightedWienerAmalgam₂ {v : ℝ → ℝ} {f : ℝ → E}
    (hv : IsAdmissibleDecayWeight v) (hf : MemWeightedWienerAmalgam₂ v f) (s : Finset ℤ) :
    (∑ l ∈ s, localSup f l) ≤
      Real.sqrt (∑' l : ℤ, (v (l : ℝ))⁻¹ ^ 2) * wienerAmalgamTwoNorm v f := by
  have hrew : ∑ l ∈ s, localSup f l =
      ∑ l ∈ s, (v (l : ℝ))⁻¹ * (localSup f l * |v (l : ℝ)|) := by
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [hv.abs_eq, mul_comm (localSup f l) (v (l : ℝ)), inv_mul_cancel_left₀ (hv.ne_zero _)]
  rw [hrew]
  calc
    (∑ l ∈ s, (v (l : ℝ))⁻¹ * (localSup f l * |v (l : ℝ)|))
        ≤ Real.sqrt (∑ l ∈ s, (v (l : ℝ))⁻¹ ^ 2) *
            Real.sqrt (∑ l ∈ s, (localSup f l * |v (l : ℝ)|) ^ 2) :=
          Real.sum_mul_le_sqrt_mul_sqrt s _ _
    _ ≤ Real.sqrt (∑' l : ℤ, (v (l : ℝ))⁻¹ ^ 2) * wienerAmalgamTwoNorm v f := by
          refine mul_le_mul ?_ ?_ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
          · exact Real.sqrt_le_sqrt
              (hv.summable_inv_sq.sum_le_tsum s fun _ _ ↦ sq_nonneg _)
          · rw [wienerAmalgamTwoNorm_def]
            refine Real.sqrt_le_sqrt ?_
            have hmul : ∀ l : ℤ, (localSup f l * |v (l : ℝ)|) ^ 2 =
                localSup f l ^ 2 * |v (l : ℝ)| ^ 2 := fun _ ↦ by ring
            simp_rw [hmul]
            exact hf.summable.sum_le_tsum s fun _ _ ↦ by positivity

/-- Cauchy–Schwarz embedding $W(\mathcal{C}, \ell^2_v)(\mathbb{R}; E) \hookrightarrow
W(\mathcal{C}, \ell^1)(\mathbb{R}; E)$ for admissible decay weights. -/
theorem MemWeightedWienerAmalgam₂.memWienerAmalgam₁ {v : ℝ → ℝ} {f : ℝ → E}
    (hv : IsAdmissibleDecayWeight v) (hf : MemWeightedWienerAmalgam₂ v f) :
    MemWienerAmalgam₁ f :=
  ⟨hf.continuous, summable_of_sum_le (localSup_nonneg f)
    (sum_localSup_le_of_memWeightedWienerAmalgam₂ hv hf)⟩

/-- Quantitative Cauchy–Schwarz norm estimate for the embedding
$W(\mathcal{C}, \ell^2_v)(\mathbb{R}; E) \hookrightarrow W(\mathcal{C}, \ell^1)(\mathbb{R}; E)$. -/
theorem wienerAmalgamOneNorm_le_of_memWeightedWienerAmalgam₂ {v : ℝ → ℝ} {f : ℝ → E}
    (hv : IsAdmissibleDecayWeight v) (hf : MemWeightedWienerAmalgam₂ v f) :
    wienerAmalgamOneNorm f ≤
      Real.sqrt (∑' l : ℤ, (v (l : ℝ))⁻¹ ^ 2) * wienerAmalgamTwoNorm v f := by
  rw [wienerAmalgamOneNorm_def]
  exact (hf.memWienerAmalgam₁ hv).summable_localSup.tsum_le_of_sum_le
    (sum_localSup_le_of_memWeightedWienerAmalgam₂ hv hf)

private lemma pairwise_disjoint_unit_Ico :
    Pairwise fun l₁ l₂ : ℤ ↦ Disjoint (Set.Ico (l₁ : ℝ) ((l₁ : ℝ) + 1))
      (Set.Ico (l₂ : ℝ) ((l₂ : ℝ) + 1)) := fun _ _ hne ↦
  Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ hne <|
    (Int.floor_eq_iff.mpr hx₁).symm.trans (Int.floor_eq_iff.mpr hx₂)

private lemma iUnion_unit_Ico : (⋃ l : ℤ, Set.Ico (l : ℝ) ((l : ℝ) + 1)) = Set.univ := by
  ext x; simp only [mem_iUnion, mem_Ico, mem_univ, iff_true]
  exact ⟨⌊x⌋, Int.floor_le x, Int.lt_floor_add_one x⟩

private lemma lintegral_ofReal_norm_sq_mul_weight_sq_le {v : ℝ → ℝ} {f : ℝ → E}
    (hv : IsAdmissibleDecayWeight v) (hf : MemWeightedWienerAmalgam₂ v f) :
    (∫⁻ x : ℝ, ENNReal.ofReal (‖f x‖ ^ 2 * v x ^ 2) ∂MeasureTheory.volume) ≤
      ENNReal.ofReal ((v 1 * wienerAmalgamTwoNorm v f) ^ 2) := by
  have hsq_two : wienerAmalgamTwoNorm v f ^ 2 =
      ∑' l : ℤ, localSup f l ^ 2 * |v (l : ℝ)| ^ 2 := by
    rw [wienerAmalgamTwoNorm_def, Real.sq_sqrt (tsum_nonneg fun _ ↦ by positivity)]
  have hrhs_eq : (v 1 * wienerAmalgamTwoNorm v f) ^ 2 =
      ∑' l : ℤ, v 1 ^ 2 * (localSup f l ^ 2 * |v (l : ℝ)| ^ 2) := by
    rw [mul_pow, hsq_two, tsum_mul_left]
  have hsum_scaled : Summable (fun l : ℤ ↦ v 1 ^ 2 * (localSup f l ^ 2 * |v (l : ℝ)| ^ 2)) :=
    hf.summable.mul_left (v 1 ^ 2)
  rw [← setLIntegral_univ, ← iUnion_unit_Ico,
    lintegral_iUnion (fun _ ↦ measurableSet_Ico) pairwise_disjoint_unit_Ico, hrhs_eq,
    ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum_scaled]
  refine tsum_le_tsum fun l ↦ ?_
  calc
    (∫⁻ x in Set.Ico (l : ℝ) ((l : ℝ) + 1), ENNReal.ofReal (‖f x‖ ^ 2 * v x ^ 2)
        ∂MeasureTheory.volume)
        ≤ ∫⁻ _ in Set.Ico (l : ℝ) ((l : ℝ) + 1),
            ENNReal.ofReal (v 1 ^ 2 * (localSup f l ^ 2 * |v (l : ℝ)| ^ 2))
            ∂MeasureTheory.volume := by
          refine setLIntegral_mono' measurableSet_Ico fun x hx ↦ ENNReal.ofReal_le_ofReal ?_
          have hfl : ⌊x⌋ = l := Int.floor_eq_iff.mpr hx
          have hfn : ‖f x‖ ≤ localSup f l := hfl ▸ norm_le_localSup_floor hf.continuous x
          have hvn : v x ≤ v 1 * |v (l : ℝ)| := by
            rw [hv.abs_eq]; exact hfl ▸ hv.apply_le_one_mul_floor x
          have hprod : ‖f x‖ * v x ≤ localSup f l * (v 1 * |v (l : ℝ)|) :=
            mul_le_mul hfn hvn (hv.nonneg x) (localSup_nonneg f l)
          have h0 : 0 ≤ ‖f x‖ * v x := mul_nonneg (norm_nonneg _) (hv.nonneg x)
          calc
            ‖f x‖ ^ 2 * v x ^ 2 = (‖f x‖ * v x) ^ 2 := (mul_pow _ _ 2).symm
            _ ≤ (localSup f l * (v 1 * |v (l : ℝ)|)) ^ 2 := pow_le_pow_left₀ h0 hprod 2
            _ = v 1 ^ 2 * (localSup f l ^ 2 * |v (l : ℝ)| ^ 2) := by ring
    _ = ENNReal.ofReal (v 1 ^ 2 * (localSup f l ^ 2 * |v (l : ℝ)| ^ 2)) := by
          rw [setLIntegral_const, Real.volume_Ico, add_sub_cancel_left, ENNReal.ofReal_one, mul_one]

/-- Weighted $L^2_v(\mathbb{R}; E)$ embedding: for an admissible decay weight `v` and a normed
`ℝ`-module action on `E`, every $f \in W(\mathcal{C}, \ell^2_v)(\mathbb{R}; E)$ satisfies
`MemLp (fun x ↦ v x • f x) 2 volume`. -/
theorem MemWeightedWienerAmalgam₂.memLp_weighted_two {M : Type*} [SeminormedAddCommGroup M]
    [Module ℝ M] [NormSMulClass ℝ M] {v : ℝ → ℝ} {f : ℝ → M}
    (hv : IsAdmissibleDecayWeight v) (hf : MemWeightedWienerAmalgam₂ v f) :
    MeasureTheory.MemLp (fun x : ℝ ↦ v x • f x) 2 MeasureTheory.volume := by
  have haesm : AEStronglyMeasurable (fun x : ℝ ↦ v x • f x) MeasureTheory.volume :=
    hv.measurable.aestronglyMeasurable.fun_smul hf.continuous.aestronglyMeasurable
  rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top two_ne_zero ENNReal.ofNat_ne_top
    haesm]
  simp only [ENNReal.toReal_ofNat]
  have heq : (fun x : ℝ ↦ ‖v x • f x‖ₑ ^ (2 : ℝ)) =
      fun x : ℝ ↦ ENNReal.ofReal (‖f x‖ ^ 2 * v x ^ 2) := by
    ext x
    rw [ENNReal.rpow_two, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), norm_smul,
      Real.norm_eq_abs, hv.abs_eq, mul_pow, mul_comm]
  rw [heq]
  exact (lintegral_ofReal_norm_sq_mul_weight_sq_le hv hf).trans_lt ENNReal.ofReal_lt_top

/-- For $f \in W(\mathcal{C}, \ell^2_v)(\mathbb{R}; E)$ with admissible weight `v`, the weighted
square profile `x ↦ ‖f x‖ ^ 2 * v x ^ 2` is Lebesgue integrable on `ℝ`. -/
theorem MemWeightedWienerAmalgam₂.integrable_norm_sq_mul_weight_sq {v : ℝ → ℝ} {f : ℝ → E}
    (hv : IsAdmissibleDecayWeight v) (hf : MemWeightedWienerAmalgam₂ v f) :
    MeasureTheory.Integrable (fun x : ℝ ↦ ‖f x‖ ^ 2 * v x ^ 2) MeasureTheory.volume := by
  have haesm : AEStronglyMeasurable (fun x : ℝ ↦ ‖f x‖ ^ 2 * v x ^ 2) MeasureTheory.volume :=
    ((hf.continuous.norm.pow 2).aestronglyMeasurable).mul
      ((hv.measurable.pow_const 2).aestronglyMeasurable)
  refine ⟨haesm, ?_⟩
  rw [HasFiniteIntegral]
  have heq : (fun x : ℝ ↦ ‖‖f x‖ ^ 2 * v x ^ 2‖ₑ) =
      fun x : ℝ ↦ ENNReal.ofReal (‖f x‖ ^ 2 * v x ^ 2) := by
    ext x
    rw [← ofReal_norm, Real.norm_of_nonneg (by positivity)]
  rw [heq]
  exact (lintegral_ofReal_norm_sq_mul_weight_sq_le hv hf).trans_lt ENNReal.ofReal_lt_top

/-- Quantitative squared weighted $L^2$ bound
$\int_{\mathbb{R}} \lVert f(x) \rVert^2 v(x)^2\,dx \le
(v(1) \lVert f \rVert_{W(\mathcal{C}, \ell^2_v)})^2$. -/
theorem integral_norm_sq_mul_weight_sq_le {v : ℝ → ℝ} {f : ℝ → E}
    (hv : IsAdmissibleDecayWeight v) (hf : MemWeightedWienerAmalgam₂ v f) :
    (∫ x : ℝ, ‖f x‖ ^ 2 * v x ^ 2) ≤ (v 1 * wienerAmalgamTwoNorm v f) ^ 2 := by
  have hint := hf.integrable_norm_sq_mul_weight_sq hv
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ by positivity)
    hint.aestronglyMeasurable]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (lintegral_ofReal_norm_sq_mul_weight_sq_le hv hf)).trans_eq
    (ENNReal.toReal_ofReal (sq_nonneg _))

/-- Quantitative square-root weighted $L^2$ bound
$\bigl(\int_{\mathbb{R}} \lVert f(x) \rVert^2 v(x)^2\,dx\bigr)^{1/2} \le
v(1) \lVert f \rVert_{W(\mathcal{C}, \ell^2_v)}$. -/
theorem sqrt_integral_norm_sq_mul_weight_sq_le {v : ℝ → ℝ} {f : ℝ → E}
    (hv : IsAdmissibleDecayWeight v) (hf : MemWeightedWienerAmalgam₂ v f) :
    Real.sqrt (∫ x : ℝ, ‖f x‖ ^ 2 * v x ^ 2) ≤ v 1 * wienerAmalgamTwoNorm v f :=
  Real.sqrt_le_iff.mpr ⟨mul_nonneg (hv.nonneg 1) (wienerAmalgamTwoNorm_nonneg v f),
    integral_norm_sq_mul_weight_sq_le hv hf⟩

private lemma sum_weighted_sample_finset_le {v : ℝ → ℝ} {f : ℝ → E}
    (hv : IsAdmissibleDecayWeight v) (hf : MemWeightedWienerAmalgam₂ v f) {h : ℝ} (hh : 0 < h)
    (u : Finset ℤ) :
    (∑ j ∈ u, ‖f (h * (j : ℝ))‖ ^ 2 * v (h * (j : ℝ)) ^ 2) ≤
      (⌈h⁻¹⌉₊ : ℝ) * v 1 ^ 2 * wienerAmalgamTwoNorm v f ^ 2 := by
  classical
  let φ : ℤ → ℤ := fun j ↦ ⌊h * (j : ℝ)⌋
  have hsq_two : wienerAmalgamTwoNorm v f ^ 2 =
      ∑' l : ℤ, localSup f l ^ 2 * |v (l : ℝ)| ^ 2 := by
    rw [wienerAmalgamTwoNorm_def, Real.sq_sqrt (tsum_nonneg fun _ ↦ by positivity)]
  rw [← Finset.sum_fiberwise_of_maps_to (g := φ) (t := u.image φ)
    (fun j hj ↦ Finset.mem_image_of_mem φ hj)]
  calc
    (∑ l ∈ u.image φ, ∑ j ∈ u with φ j = l, ‖f (h * (j : ℝ))‖ ^ 2 * v (h * (j : ℝ)) ^ 2)
        ≤ ∑ l ∈ u.image φ,
            (⌈h⁻¹⌉₊ : ℝ) * (v 1 ^ 2 * (localSup f l ^ 2 * |v (l : ℝ)| ^ 2)) := by
          refine Finset.sum_le_sum fun l _ ↦ ?_
          let fiber := {j ∈ u | φ j = l}
          have hcard : fiber.card ≤ ⌈h⁻¹⌉₊ := card_grid_mem_unit_interval hh l fiber
            fun j hj ↦ Int.floor_eq_iff.mp (Finset.mem_filter.mp hj).2
          calc
            (∑ j ∈ fiber, ‖f (h * (j : ℝ))‖ ^ 2 * v (h * (j : ℝ)) ^ 2)
                ≤ ∑ _ ∈ fiber, v 1 ^ 2 * (localSup f l ^ 2 * |v (l : ℝ)| ^ 2) := by
                  refine Finset.sum_le_sum fun j hj ↦ ?_
                  have hφ : ⌊h * (j : ℝ)⌋ = l := (Finset.mem_filter.mp hj).2
                  have hfn : ‖f (h * (j : ℝ))‖ ≤ localSup f l :=
                    hφ ▸ norm_le_localSup_floor hf.continuous (h * (j : ℝ))
                  have hvn : v (h * (j : ℝ)) ≤ v 1 * |v (l : ℝ)| := by
                    rw [hv.abs_eq]; exact hφ ▸ hv.apply_le_one_mul_floor (h * (j : ℝ))
                  have hprod : ‖f (h * (j : ℝ))‖ * v (h * (j : ℝ)) ≤
                      localSup f l * (v 1 * |v (l : ℝ)|) :=
                    mul_le_mul hfn hvn (hv.nonneg _) (localSup_nonneg f l)
                  have h0 : 0 ≤ ‖f (h * (j : ℝ))‖ * v (h * (j : ℝ)) :=
                    mul_nonneg (norm_nonneg _) (hv.nonneg _)
                  calc
                    ‖f (h * (j : ℝ))‖ ^ 2 * v (h * (j : ℝ)) ^ 2
                        = (‖f (h * (j : ℝ))‖ * v (h * (j : ℝ))) ^ 2 := (mul_pow _ _ 2).symm
                    _ ≤ (localSup f l * (v 1 * |v (l : ℝ)|)) ^ 2 := pow_le_pow_left₀ h0 hprod 2
                    _ = v 1 ^ 2 * (localSup f l ^ 2 * |v (l : ℝ)| ^ 2) := by ring
            _ = (fiber.card : ℝ) * (v 1 ^ 2 * (localSup f l ^ 2 * |v (l : ℝ)| ^ 2)) := by simp
            _ ≤ (⌈h⁻¹⌉₊ : ℝ) * (v 1 ^ 2 * (localSup f l ^ 2 * |v (l : ℝ)| ^ 2)) :=
                  mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (by positivity)
    _ = (⌈h⁻¹⌉₊ : ℝ) * v 1 ^ 2 * ∑ l ∈ u.image φ, localSup f l ^ 2 * |v (l : ℝ)| ^ 2 := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ (⌈h⁻¹⌉₊ : ℝ) * v 1 ^ 2 * wienerAmalgamTwoNorm v f ^ 2 := by
          rw [hsq_two]
          exact mul_le_mul_of_nonneg_left
            (hf.summable.sum_le_tsum (u.image φ) fun _ _ ↦ by positivity) (by positivity)

/-- Weighted grid summability: for $f \in W(\mathcal{C}, \ell^2_v)(\mathbb{R}; E)$ with admissible
weight `v` and `h > 0`, `j ↦ ‖f (h * j)‖ ^ 2 * v (h * j) ^ 2` is summable on `ℤ`. -/
theorem summable_norm_sq_sample_mul_weight_sq {v : ℝ → ℝ} {f : ℝ → E}
    (hv : IsAdmissibleDecayWeight v) (hf : MemWeightedWienerAmalgam₂ v f) {h : ℝ} (hh : 0 < h) :
    Summable (fun j : ℤ ↦ ‖f (h * (j : ℝ))‖ ^ 2 * v (h * (j : ℝ)) ^ 2) :=
  summable_of_sum_le (fun _ ↦ by positivity) (sum_weighted_sample_finset_le hv hf hh)

/-- Weighted regular grid-sampling bound
$\sum_{j \in \mathbb{Z}} \lVert f(h j) \rVert^2 v(h j)^2 \le
\lceil h^{-1} \rceil v(1)^2 \lVert f \rVert_{W(\mathcal{C}, \ell^2_v)}^2$. -/
theorem tsum_norm_sq_sample_mul_weight_sq_le {v : ℝ → ℝ} {f : ℝ → E}
    (hv : IsAdmissibleDecayWeight v) (hf : MemWeightedWienerAmalgam₂ v f) {h : ℝ} (hh : 0 < h) :
    (∑' j : ℤ, ‖f (h * (j : ℝ))‖ ^ 2 * v (h * (j : ℝ)) ^ 2) ≤
      (⌈h⁻¹⌉₊ : ℝ) * v 1 ^ 2 * wienerAmalgamTwoNorm v f ^ 2 :=
  (summable_norm_sq_sample_mul_weight_sq hv hf hh).tsum_le_of_sum_le
    (sum_weighted_sample_finset_le hv hf hh)

/-- Scaled weighted regular grid-sampling bound
$h \sum_{j \in \mathbb{Z}} \lVert f(h j) \rVert^2 v(h j)^2 \le
(1 + h) v(1)^2 \lVert f \rVert_{W(\mathcal{C}, \ell^2_v)}^2$. -/
theorem mul_tsum_norm_sq_sample_mul_weight_sq_le {v : ℝ → ℝ} {f : ℝ → E}
    (hv : IsAdmissibleDecayWeight v) (hf : MemWeightedWienerAmalgam₂ v f) {h : ℝ} (hh : 0 < h) :
    h * (∑' j : ℤ, ‖f (h * (j : ℝ))‖ ^ 2 * v (h * (j : ℝ)) ^ 2) ≤
      (1 + h) * v 1 ^ 2 * wienerAmalgamTwoNorm v f ^ 2 := by
  calc
    h * (∑' j : ℤ, ‖f (h * (j : ℝ))‖ ^ 2 * v (h * (j : ℝ)) ^ 2)
        ≤ (h * (⌈h⁻¹⌉₊ : ℝ)) * (v 1 ^ 2 * wienerAmalgamTwoNorm v f ^ 2) := by
          have hle := mul_le_mul_of_nonneg_left
            (tsum_norm_sq_sample_mul_weight_sq_le hv hf hh) hh.le
          linarith
    _ ≤ (1 + h) * (v 1 ^ 2 * wienerAmalgamTwoNorm v f ^ 2) :=
          mul_le_mul_of_nonneg_right (mul_natCeil_inv_le_one_add hh) (by positivity)
    _ = (1 + h) * v 1 ^ 2 * wienerAmalgamTwoNorm v f ^ 2 := by ring

end WeightedEmbeddings

/-! ### 3. Admissibility, Sharpness, and Pointwise Decay Embeddings
(`prop:wa-weighted-standard`) -/

section StandardWeightsAndDecay

private lemma summable_int_one_add_abs_rpow {p : ℝ} :
    Summable (fun l : ℤ ↦ (1 + |(l : ℝ)|) ^ p) ↔ p < -1 := by
  rw [summable_int_iff_summable_nat_and_neg]
  have hnat : (fun n : ℕ ↦ (1 + |((n : ℤ) : ℝ)|) ^ p) =
      fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ p := by
    ext n
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    rw [Int.cast_natCast, abs_of_nonneg hn0, Nat.cast_add, Nat.cast_one, add_comm]
  have hneg : (fun n : ℕ ↦ (1 + |((-(n : ℤ) : ℤ) : ℝ)|) ^ p) =
      fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ p := by
    ext n
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    rw [Int.cast_neg, Int.cast_natCast, abs_neg, abs_of_nonneg hn0, Nat.cast_add, Nat.cast_one,
      add_comm]
  rw [hnat, hneg, and_self]
  exact (summable_nat_add_iff (f := fun n : ℕ ↦ (n : ℝ) ^ p) 1).trans Real.summable_nat_rpow

private lemma polyWeight_inv_sq_eq (α : ℝ) (l : ℤ) :
    (polyWeight α (l : ℝ))⁻¹ ^ 2 = (1 + |(l : ℝ)|) ^ (-2 * α) := by
  have hpos : 0 < 1 + |(l : ℝ)| := by positivity
  rw [polyWeight_apply, inv_pow, ← Real.rpow_natCast ((1 + |(l : ℝ)|) ^ α) 2,
    ← Real.rpow_mul hpos.le, ← Real.rpow_neg hpos.le]
  congr 1; ring

/-- Polynomial weights $v_\alpha(x) = (1 + |x|)^\alpha$ are admissible whenever $\alpha > 1/2$. -/
theorem isAdmissibleDecayWeight_polyWeight {α : ℝ} (hα : 1 / 2 < α) :
    IsAdmissibleDecayWeight (polyWeight α) := by
  have hα0 : 0 ≤ α := by linarith
  refine ⟨polyWeight_pos α, polyWeight_neg α, fun x y hxy ↦ ?_, fun x y ↦ ?_, ?_⟩
  · exact Real.rpow_le_rpow (by positivity) (by linarith) hα0
  · rw [polyWeight_apply, polyWeight_apply, polyWeight_apply,
      ← Real.mul_rpow (by positivity) (by positivity)]
    refine Real.rpow_le_rpow (by positivity) ?_ hα0
    have habs : |x + y| ≤ |x| + |y| := abs_add_le x y
    have hprod : 0 ≤ |x| * |y| := mul_nonneg (abs_nonneg x) (abs_nonneg y)
    nlinarith
  · simp_rw [polyWeight_inv_sq_eq α]
    exact summable_int_one_add_abs_rpow.mpr (by linarith)

/-- Polynomial weights $v_\alpha(x) = (1 + |x|)^\alpha$ fail admissibility whenever
$\alpha \le 1/2$. -/
theorem not_isAdmissibleDecayWeight_polyWeight_of_le_half {α : ℝ} (hα : α ≤ 1 / 2) :
    ¬ IsAdmissibleDecayWeight (polyWeight α) := by
  intro hv
  have hsum := hv.summable_inv_sq
  simp_rw [polyWeight_inv_sq_eq α] at hsum
  have hlt : -2 * α < -1 := summable_int_one_add_abs_rpow.mp hsum
  linarith

/-- Sharp characterization: `polyWeight α` is an admissible decay weight iff `1 / 2 < α`. -/
theorem isAdmissibleDecayWeight_polyWeight_iff {α : ℝ} :
    IsAdmissibleDecayWeight (polyWeight α) ↔ 1 / 2 < α :=
  ⟨fun hv ↦ by
      by_contra hle
      exact not_isAdmissibleDecayWeight_polyWeight_of_le_half (le_of_not_gt hle) hv,
    isAdmissibleDecayWeight_polyWeight⟩

private lemma summable_int_exp_neg_mul_abs_rpow {c α : ℝ} (hc : 0 < c) (hα : 0 < α) :
    Summable (fun l : ℤ ↦ Real.exp (-c * |(l : ℝ)| ^ α)) := by
  let m : ℕ := ⌈2 / α⌉₊
  have hm_ge : 2 ≤ (m : ℝ) * α := by
    have hdiv : 2 / α ≤ (m : ℝ) := Nat.le_ceil (2 / α)
    exact (div_le_iff₀ hα).mp hdiv
  have hnat_shift : Summable (fun n : ℕ ↦ Real.exp (-c * ((n + 1 : ℕ) : ℝ) ^ α)) := by
    have hp2 : Summable (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) ^ (2 : ℝ))⁻¹) := by
      exact (summable_nat_add_iff (f := fun k : ℕ ↦ ((k : ℝ) ^ (2 : ℝ))⁻¹) 1).mpr
        (Real.summable_nat_rpow_inv.mpr one_lt_two)
    refine Summable.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) (fun n ↦ ?_)
      (hp2.mul_left ((m.factorial : ℝ) / c ^ m))
    let t : ℝ := ((n + 1 : ℕ) : ℝ)
    have ht1 : 1 ≤ t := by
      change (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ)
      exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
    have ht_pow : t ^ (2 : ℝ) ≤ (t ^ α) ^ m := by
      calc
        t ^ (2 : ℝ) ≤ t ^ ((m : ℝ) * α) := Real.rpow_le_rpow_of_exponent_le ht1 hm_ge
        _ = t ^ (α * (m : ℝ)) := by rw [mul_comm]
        _ = (t ^ α) ^ (m : ℝ) := Real.rpow_mul (by positivity) α (m : ℝ)
        _ = (t ^ α) ^ m := Real.rpow_natCast (t ^ α) m
    have htaylor : (c * t ^ α) ^ m / (m.factorial : ℝ) ≤ Real.exp (c * t ^ α) := by
      have hct : 0 ≤ c * t ^ α := by
        have ht0 : 0 ≤ t := zero_le_one.trans ht1
        positivity
      exact Real.pow_div_factorial_le_exp (x := c * t ^ α) hct m
    have hlow : c ^ m / (m.factorial : ℝ) * t ^ (2 : ℝ) ≤ Real.exp (c * t ^ α) := by
      calc
        c ^ m / (m.factorial : ℝ) * t ^ (2 : ℝ)
            ≤ c ^ m / (m.factorial : ℝ) * (t ^ α) ^ m :=
              mul_le_mul_of_nonneg_left ht_pow (by positivity)
        _ = (c * t ^ α) ^ m / (m.factorial : ℝ) := by rw [mul_pow]; ring
        _ ≤ Real.exp (c * t ^ α) := htaylor
    have hpos_low : 0 < c ^ m / (m.factorial : ℝ) * t ^ (2 : ℝ) := by
      have hm_fact : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
      have ht_pos : 0 < t ^ (2 : ℝ) := Real.rpow_pos_of_pos (by linarith) 2
      positivity
    have hinv := inv_anti₀ hpos_low hlow
    have hrew_exp : Real.exp (-c * t ^ α) = (Real.exp (c * t ^ α))⁻¹ := by
      rw [neg_mul, Real.exp_neg]
    have hrew_rhs : (c ^ m / (m.factorial : ℝ) * t ^ (2 : ℝ))⁻¹ =
        (m.factorial : ℝ) / c ^ m * (t ^ (2 : ℝ))⁻¹ := by field_simp
    rw [hrew_exp]
    exact hinv.trans_eq hrew_rhs
  have hnat : Summable (fun n : ℕ ↦ Real.exp (-c * (n : ℝ) ^ α)) :=
    (summable_nat_add_iff 1).mp hnat_shift
  rw [summable_int_iff_summable_nat_and_neg]
  refine ⟨?_, ?_⟩
  · refine hnat.congr fun n ↦ ?_
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg n)]
  · refine hnat.congr fun n ↦ ?_
    rw [Int.cast_neg, Int.cast_natCast, abs_neg, abs_of_nonneg (Nat.cast_nonneg n)]

/-- Sub-exponential weights $v_{r, \alpha}(x) = \exp(r |x|^\alpha)$ are admissible whenever
$r > 0$ and $0 < \alpha \le 1$. -/
theorem isAdmissibleDecayWeight_subexpWeight {r α : ℝ} (hr : 0 < r) (hα0 : 0 < α)
    (hα1 : α ≤ 1) : IsAdmissibleDecayWeight (subexpWeight r α) := by
  refine ⟨subexpWeight_pos r α, subexpWeight_neg r α, fun x y hxy ↦ ?_, fun x y ↦ ?_, ?_⟩
  · rw [subexpWeight_apply, subexpWeight_apply]
    exact Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg x) hxy hα0.le) hr.le)
  · rw [subexpWeight_apply, subexpWeight_apply, subexpWeight_apply, ← Real.exp_add, ← mul_add]
    refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ hr.le)
    exact (Real.rpow_le_rpow (abs_nonneg _) (abs_add_le x y) hα0.le).trans
      (Real.rpow_add_le_add_rpow (abs_nonneg x) (abs_nonneg y) hα0.le hα1)
  · have hrew : (fun l : ℤ ↦ (subexpWeight r α (l : ℝ))⁻¹ ^ 2) =
        fun l : ℤ ↦ Real.exp (-(2 * r) * |(l : ℝ)| ^ α) := by
      ext l
      rw [subexpWeight_apply, ← Real.exp_neg, sq, ← Real.exp_add]
      congr 1; ring
    rw [hrew]
    exact summable_int_exp_neg_mul_abs_rpow (by positivity) hα0

/-- Sharpness at $r \le 0$: for $\alpha > 0$ and $r \le 0$, `subexpWeight r α` is not an
admissible decay weight. -/
theorem not_isAdmissibleDecayWeight_subexpWeight_of_nonpos {r α : ℝ} (hr : r ≤ 0) (hα : 0 < α) :
    ¬ IsAdmissibleDecayWeight (subexpWeight r α) := by
  intro hv
  rcases lt_or_eq_of_le hr with hlt | rfl
  · have hmono := hv.mono_abs (x := (0 : ℝ)) (y := (1 : ℝ)) (by norm_num)
    rw [subexpWeight_zero hα.ne', subexpWeight_one] at hmono
    exact (Real.exp_lt_one_iff.mpr hlt).not_ge hmono
  · have h1 : ∀ l : ℤ, (1 : ℝ) ≤ (subexpWeight 0 α (l : ℝ))⁻¹ ^ 2 := fun l ↦ by
      simp [subexpWeight_apply]
    have hfin : {l : ℤ | (1 : ℝ) ≤ (subexpWeight 0 α (l : ℝ))⁻¹ ^ 2}.Finite := by
      simpa only [Filter.eventually_cofinite, not_lt] using
        hv.summable_inv_sq.tendsto_cofinite_zero.eventually (gt_mem_nhds zero_lt_one)
    have huniv : {l : ℤ | (1 : ℝ) ≤ (subexpWeight 0 α (l : ℝ))⁻¹ ^ 2} = Set.univ :=
      Set.eq_univ_of_forall h1
    exact Set.infinite_univ (huniv ▸ hfin)

/-- Sharpness at $\alpha > 1$: for $r > 0$ and $\alpha > 1$, `subexpWeight r α` violates
submultiplicativity and is not an admissible decay weight. -/
theorem not_isAdmissibleDecayWeight_subexpWeight_of_one_lt {r α : ℝ} (hr : 0 < r) (hα : 1 < α) :
    ¬ IsAdmissibleDecayWeight (subexpWeight r α) := by
  intro hv
  have hsub := hv.submult 1 1
  rw [subexpWeight_one, ← Real.exp_add, subexpWeight_apply,
    show |(1 + 1 : ℝ)| = (2 : ℝ) by norm_num] at hsub
  have hexp : r * (2 : ℝ) ^ α ≤ r + r := Real.exp_le_exp.mp hsub
  have h2le : (2 : ℝ) ^ α ≤ (2 : ℝ) ^ (1 : ℝ) := by
    rw [Real.rpow_one]; nlinarith
  exact (Real.rpow_lt_rpow_of_exponent_lt one_lt_two hα).not_ge h2le

variable {E : Type*} [SeminormedAddCommGroup E]

/-- Pointwise polynomial decay `‖f x‖ ≤ M * (1 + |x|) ^ (-a)` implies boundedness of the weighted
range `x ↦ ‖f x‖ * (1 + |x|) ^ a`. -/
theorem bddAbove_range_norm_mul_polyWeight {a : ℝ} {f : ℝ → E}
    (hdecay : ∃ M : ℝ, ∀ x : ℝ, ‖f x‖ ≤ M * (1 + |x|) ^ (-a)) :
    BddAbove (Set.range fun x : ℝ ↦ ‖f x‖ * (1 + |x|) ^ a) := by
  obtain ⟨M, hM⟩ := hdecay
  refine ⟨M, ?_⟩
  rintro _ ⟨x, rfl⟩
  have hpos : 0 < 1 + |x| := by positivity
  calc
    ‖f x‖ * (1 + |x|) ^ a ≤ M * (1 + |x|) ^ (-a) * (1 + |x|) ^ a :=
        mul_le_mul_of_nonneg_right (hM x) (Real.rpow_nonneg hpos.le a)
    _ = M * ((1 + |x|) ^ (-a) * (1 + |x|) ^ a) := mul_assoc _ _ _
    _ = M * (1 + |x|) ^ (-a + a) := by rw [← Real.rpow_add hpos]
    _ = M := by simp

private lemma localSup_mul_polyWeight_le_of_decay {a α : ℝ} (ha : 0 ≤ a) {f : ℝ → E}
    (hf : Continuous f) (hdecay : ∃ M : ℝ, ∀ x : ℝ, ‖f x‖ ≤ M * (1 + |x|) ^ (-a)) (l : ℤ) :
    localSup f l * |polyWeight α (l : ℝ)| ≤
      (2 : ℝ) ^ a * (⨆ x : ℝ, ‖f x‖ * (1 + |x|) ^ a) * (1 + |(l : ℝ)|) ^ (α - a) := by
  let K : ℝ := ⨆ x : ℝ, ‖f x‖ * (1 + |x|) ^ a
  have hbdd := bddAbove_range_norm_mul_polyWeight hdecay
  have hK0 : 0 ≤ K :=
    (mul_nonneg (norm_nonneg (f 0)) (Real.rpow_nonneg (by positivity) a)).trans (le_ciSup hbdd 0)
  have hpoint : ∀ y : ℝ, ‖f y‖ ≤ K * (1 + |y|) ^ (-a) := fun y ↦ by
    have hy : ‖f y‖ * (1 + |y|) ^ a ≤ K := le_ciSup hbdd y
    have hpos : 0 < 1 + |y| := by positivity
    calc
      ‖f y‖ = ‖f y‖ * (1 + |y|) ^ a * (1 + |y|) ^ (-a) := by
          rw [mul_assoc, ← Real.rpow_add hpos, add_neg_cancel, Real.rpow_zero, mul_one]
      _ ≤ K * (1 + |y|) ^ (-a) :=
          mul_le_mul_of_nonneg_right hy (Real.rpow_nonneg hpos.le (-a))
  have hslice : localSup f l ≤ (2 : ℝ) ^ a * K * (1 + |(l : ℝ)|) ^ (-a) := by
    refine (localSup_le_iff hf).mpr fun x hx ↦ ?_
    have hl_le : 1 + |(l : ℝ)| ≤ 2 * (1 + |x + (l : ℝ)|) := by
      have htri : |(l : ℝ)| ≤ |x + (l : ℝ)| + |x| := by
        calc
          |(l : ℝ)| = |(x + (l : ℝ)) + (-x)| := by ring_nf
          _ ≤ |x + (l : ℝ)| + |-x| := abs_add_le _ _
          _ = |x + (l : ℝ)| + |x| := by rw [abs_neg]
      have hx_abs : |x| ≤ 1 := by rw [abs_of_nonneg hx.1]; exact hx.2
      have hpos_xl : 0 ≤ |x + (l : ℝ)| := abs_nonneg _
      linarith
    have hpow_le : (1 + |(l : ℝ)|) ^ a ≤ (2 : ℝ) ^ a * (1 + |x + (l : ℝ)|) ^ a := by
      calc
        (1 + |(l : ℝ)|) ^ a ≤ (2 * (1 + |x + (l : ℝ)|)) ^ a :=
            Real.rpow_le_rpow (by positivity) hl_le ha
        _ = (2 : ℝ) ^ a * (1 + |x + (l : ℝ)|) ^ a :=
            Real.mul_rpow (by positivity) (by positivity)
    have hinv_le : (1 + |x + (l : ℝ)|) ^ (-a) ≤ (2 : ℝ) ^ a * (1 + |(l : ℝ)|) ^ (-a) := by
      rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
      have hpos1 : 0 < (1 + |(l : ℝ)|) ^ a := Real.rpow_pos_of_pos (by positivity) a
      have hpos2 : 0 < (1 + |x + (l : ℝ)|) ^ a := Real.rpow_pos_of_pos (by positivity) a
      rw [inv_le_iff_one_le_mul₀' hpos2]
      calc
        (1 : ℝ) = ((1 + |(l : ℝ)|) ^ a)⁻¹ * (1 + |(l : ℝ)|) ^ a :=
            (inv_mul_cancel₀ hpos1.ne').symm
        _ ≤ ((1 + |(l : ℝ)|) ^ a)⁻¹ * ((2 : ℝ) ^ a * (1 + |x + (l : ℝ)|) ^ a) :=
            mul_le_mul_of_nonneg_left hpow_le (inv_nonneg.mpr hpos1.le)
        _ = (1 + |x + (l : ℝ)|) ^ a * ((2 : ℝ) ^ a * ((1 + |(l : ℝ)|) ^ a)⁻¹) := by ring
    exact (hpoint (x + (l : ℝ))).trans (by
      calc
        K * (1 + |x + (l : ℝ)|) ^ (-a)
            ≤ K * ((2 : ℝ) ^ a * (1 + |(l : ℝ)|) ^ (-a)) :=
              mul_le_mul_of_nonneg_left hinv_le hK0
        _ = (2 : ℝ) ^ a * K * (1 + |(l : ℝ)|) ^ (-a) := by ring)
  rw [abs_of_pos (polyWeight_pos α (l : ℝ)), polyWeight_apply]
  calc
    localSup f l * (1 + |(l : ℝ)|) ^ α
        ≤ ((2 : ℝ) ^ a * K * (1 + |(l : ℝ)|) ^ (-a)) * (1 + |(l : ℝ)|) ^ α :=
          mul_le_mul_of_nonneg_right hslice (Real.rpow_nonneg (by positivity) α)
    _ = (2 : ℝ) ^ a * K * ((1 + |(l : ℝ)|) ^ (-a) * (1 + |(l : ℝ)|) ^ α) := by ring
    _ = (2 : ℝ) ^ a * K * (1 + |(l : ℝ)|) ^ (α - a) := by
          rw [← Real.rpow_add (by positivity), sub_eq_neg_add]

/-- Uniform quantitative embedding of functions with pointwise $(1 + |x|)^{-a}$ decay ($a > 1$)
into $W(\mathcal{C}, \ell^2_{v_\alpha})(\mathbb{R}; E)$ for every $\alpha < a - 1/2$. -/
theorem exists_wienerAmalgamTwoNorm_polyWeight_le_of_decay {a α : ℝ} (ha : 1 < a)
    (hα : α < a - 1 / 2) :
    ∃ C > 0, ∀ (f : ℝ → E), Continuous f →
      (∃ M : ℝ, ∀ x : ℝ, ‖f x‖ ≤ M * (1 + |x|) ^ (-a)) →
      MemWeightedWienerAmalgam₂ (polyWeight α) f ∧
        wienerAmalgamTwoNorm (polyWeight α) f ≤
          C * (⨆ x : ℝ, ‖f x‖ * (1 + |x|) ^ a) := by
  have hsum_base : Summable (fun l : ℤ ↦ (1 + |(l : ℝ)|) ^ (2 * (α - a))) :=
    summable_int_one_add_abs_rpow.mpr (by linarith)
  let S : ℝ := ∑' l : ℤ, (1 + |(l : ℝ)|) ^ (2 * (α - a))
  have hS_pos : 0 < S := by
    have h0 : (1 : ℝ) ≤ (1 + |((0 : ℤ) : ℝ)|) ^ (2 * (α - a)) := by simp
    exact zero_lt_one.trans_le (h0.trans
      (hsum_base.le_tsum 0 fun l _ ↦ Real.rpow_nonneg (by positivity) _))
  refine ⟨(2 : ℝ) ^ a * Real.sqrt S, by positivity, fun f hf hdecay ↦ ?_⟩
  let K : ℝ := ⨆ x : ℝ, ‖f x‖ * (1 + |x|) ^ a
  have hK0 : 0 ≤ K :=
    (mul_nonneg (norm_nonneg (f 0)) (Real.rpow_nonneg (by positivity) a)).trans
      (le_ciSup (bddAbove_range_norm_mul_polyWeight hdecay) 0)
  have hterm_le : ∀ l : ℤ, localSup f l ^ 2 * |polyWeight α (l : ℝ)| ^ 2 ≤
      ((2 : ℝ) ^ a * K) ^ 2 * (1 + |(l : ℝ)|) ^ (2 * (α - a)) := fun l ↦ by
    have h1 := localSup_mul_polyWeight_le_of_decay (α := α) (by linarith) hf hdecay l
    have h0 : 0 ≤ localSup f l * |polyWeight α (l : ℝ)| :=
      mul_nonneg (localSup_nonneg f l) (abs_nonneg _)
    calc
      localSup f l ^ 2 * |polyWeight α (l : ℝ)| ^ 2
          = (localSup f l * |polyWeight α (l : ℝ)|) ^ 2 := (mul_pow _ _ 2).symm
      _ ≤ ((2 : ℝ) ^ a * K * (1 + |(l : ℝ)|) ^ (α - a)) ^ 2 := pow_le_pow_left₀ h0 h1 2
      _ = ((2 : ℝ) ^ a * K) ^ 2 * ((1 + |(l : ℝ)|) ^ (α - a)) ^ (2 : ℝ) := by
            rw [mul_pow, ← Real.rpow_natCast _ 2]; norm_num
      _ = ((2 : ℝ) ^ a * K) ^ 2 * (1 + |(l : ℝ)|) ^ (2 * (α - a)) := by
            rw [← Real.rpow_mul (by positivity), mul_comm (α - a) 2]
  have hmem : MemWeightedWienerAmalgam₂ (polyWeight α) f :=
    ⟨hf, Summable.of_nonneg_of_le (fun _ ↦ by positivity) hterm_le
      (hsum_base.mul_left (((2 : ℝ) ^ a * K) ^ 2))⟩
  refine ⟨hmem, ?_⟩
  rw [wienerAmalgamTwoNorm_def]
  have htsum_le : (∑' l : ℤ, localSup f l ^ 2 * |polyWeight α (l : ℝ)| ^ 2) ≤
      ((2 : ℝ) ^ a * Real.sqrt S * K) ^ 2 := by
    calc
      (∑' l : ℤ, localSup f l ^ 2 * |polyWeight α (l : ℝ)| ^ 2)
          ≤ ∑' l : ℤ, ((2 : ℝ) ^ a * K) ^ 2 * (1 + |(l : ℝ)|) ^ (2 * (α - a)) :=
            hmem.summable.tsum_le_tsum hterm_le (hsum_base.mul_left _)
      _ = ((2 : ℝ) ^ a * K) ^ 2 * S := tsum_mul_left
      _ = ((2 : ℝ) ^ a * Real.sqrt S * K) ^ 2 := by
            have hsqS : Real.sqrt S ^ 2 = S := Real.sq_sqrt hS_pos.le
            calc
              ((2 : ℝ) ^ a * K) ^ 2 * S = ((2 : ℝ) ^ a * K) ^ 2 * Real.sqrt S ^ 2 := by rw [hsqS]
              _ = ((2 : ℝ) ^ a * Real.sqrt S * K) ^ 2 := by ring
  exact Real.sqrt_le_iff.mpr ⟨by positivity, htsum_le⟩

/-- Membership form of polynomial-decay embedding into $W(\mathcal{C}, \ell^2_{v_\alpha})$. -/
theorem memWeightedWienerAmalgam₂_polyWeight_of_decay {a α : ℝ} (ha : 1 < a)
    (hα : α < a - 1 / 2) {f : ℝ → E} (hf : Continuous f)
    (hdecay : ∃ M : ℝ, ∀ x : ℝ, ‖f x‖ ≤ M * (1 + |x|) ^ (-a)) :
    MemWeightedWienerAmalgam₂ (polyWeight α) f := by
  obtain ⟨_, _, h⟩ := exists_wienerAmalgamTwoNorm_polyWeight_le_of_decay (E := E) ha hα
  exact (h f hf hdecay).1

/-- Any continuous map `f : ℝ → E` with pointwise $(1 + |x|)^{-a}$ decay ($a > 1$) belongs to
$W(\mathcal{C}, \ell^1)(\mathbb{R}; E)$. -/
theorem memWienerAmalgam₁_of_poly_decay {a : ℝ} (ha : 1 < a) {f : ℝ → E} (hf : Continuous f)
    (hdecay : ∃ M : ℝ, ∀ x : ℝ, ‖f x‖ ≤ M * (1 + |x|) ^ (-a)) :
    MemWienerAmalgam₁ f :=
  (memWeightedWienerAmalgam₂_polyWeight_of_decay (α := a / 2) ha (by linarith) hf
    hdecay).memWienerAmalgam₁ (isAdmissibleDecayWeight_polyWeight (by linarith))

/-- Any continuous map `f : ℝ → E` with pointwise $(1 + |x|)^{-a}$ decay ($a > 1$) is Bochner
integrable on `ℝ`. -/
theorem integrable_of_poly_decay {a : ℝ} (ha : 1 < a) {f : ℝ → E} (hf : Continuous f)
    (hdecay : ∃ M : ℝ, ∀ x : ℝ, ‖f x‖ ≤ M * (1 + |x|) ^ (-a)) :
    MeasureTheory.Integrable f MeasureTheory.volume :=
  WienerAmalgam.integrable (memWienerAmalgam₁_of_poly_decay ha hf hdecay)

/-- Pointwise sub-exponential decay `‖f x‖ ≤ M * exp (-r * |x| ^ α)` implies boundedness of the
weighted range `x ↦ ‖f x‖ * exp (r * |x| ^ α)`. -/
theorem bddAbove_range_norm_mul_subexpWeight {r α : ℝ} {f : ℝ → E}
    (hdecay : ∃ M : ℝ, ∀ x : ℝ, ‖f x‖ ≤ M * Real.exp (-r * |x| ^ α)) :
    BddAbove (Set.range fun x : ℝ ↦ ‖f x‖ * Real.exp (r * |x| ^ α)) := by
  obtain ⟨M, hM⟩ := hdecay
  refine ⟨M, ?_⟩
  rintro _ ⟨x, rfl⟩
  calc
    ‖f x‖ * Real.exp (r * |x| ^ α)
        ≤ M * Real.exp (-r * |x| ^ α) * Real.exp (r * |x| ^ α) :=
          mul_le_mul_of_nonneg_right (hM x) (Real.exp_pos _).le
    _ = M * (Real.exp (-r * |x| ^ α + r * |x| ^ α)) := by rw [mul_assoc, ← Real.exp_add]
    _ = M := by rw [neg_mul, neg_add_cancel, Real.exp_zero, mul_one]

/-- Uniform quantitative embedding of continuous functions with pointwise $\exp(-r |x|^\alpha)$
decay ($r > 0$, $0 < \alpha \le 1$) into $W(\mathcal{C}, \ell^2_{v_{r', \alpha}})(\mathbb{R}; E)$
for every $r' < r$. -/
theorem exists_wienerAmalgamTwoNorm_subexpWeight_le_of_decay {r r' α : ℝ} (hr : 0 < r)
    (hr' : r' < r) (hα0 : 0 < α) (hα1 : α ≤ 1) :
    ∃ C > 0, ∀ (f : ℝ → E), Continuous f →
      (∃ M : ℝ, ∀ x : ℝ, ‖f x‖ ≤ M * Real.exp (-r * |x| ^ α)) →
      MemWeightedWienerAmalgam₂ (subexpWeight r' α) f ∧
        wienerAmalgamTwoNorm (subexpWeight r' α) f ≤
          C * (⨆ x : ℝ, ‖f x‖ * Real.exp (r * |x| ^ α)) := by
  have hsum_base : Summable (fun l : ℤ ↦ Real.exp (-(2 * (r - r')) * |(l : ℝ)| ^ α)) :=
    summable_int_exp_neg_mul_abs_rpow (by linarith) hα0
  let S : ℝ := ∑' l : ℤ, Real.exp (-(2 * (r - r')) * |(l : ℝ)| ^ α)
  have hS_pos : 0 < S := by
    have h0 : (1 : ℝ) ≤ Real.exp (-(2 * (r - r')) * |((0 : ℤ) : ℝ)| ^ α) := by
      rw [Int.cast_zero, abs_zero, Real.zero_rpow hα0.ne', mul_zero, Real.exp_zero]
    exact zero_lt_one.trans_le (h0.trans (hsum_base.le_tsum 0 fun _ _ ↦ (Real.exp_pos _).le))
  refine ⟨Real.exp r * Real.sqrt S, by positivity, fun f hf hdecay ↦ ?_⟩
  let K : ℝ := ⨆ x : ℝ, ‖f x‖ * Real.exp (r * |x| ^ α)
  have hbdd := bddAbove_range_norm_mul_subexpWeight hdecay
  have hK0 : 0 ≤ K :=
    (mul_nonneg (norm_nonneg (f 0)) (Real.exp_pos _).le).trans (le_ciSup hbdd 0)
  have hpoint : ∀ y : ℝ, ‖f y‖ ≤ K * Real.exp (-r * |y| ^ α) := fun y ↦ by
    have hy : ‖f y‖ * Real.exp (r * |y| ^ α) ≤ K := le_ciSup hbdd y
    calc
      ‖f y‖ = ‖f y‖ * Real.exp (r * |y| ^ α) * Real.exp (-r * |y| ^ α) := by
          rw [mul_assoc, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, mul_one]
      _ ≤ K * Real.exp (-r * |y| ^ α) :=
          mul_le_mul_of_nonneg_right hy (Real.exp_pos _).le
  have hterm_le : ∀ l : ℤ, localSup f l ^ 2 * |subexpWeight r' α (l : ℝ)| ^ 2 ≤
      (Real.exp r * K) ^ 2 * Real.exp (-(2 * (r - r')) * |(l : ℝ)| ^ α) := fun l ↦ by
    have hslice : localSup f l ≤ Real.exp r * K * Real.exp (-r * |(l : ℝ)| ^ α) := by
      refine (localSup_le_iff hf).mpr fun x hx ↦ ?_
      have hl_abs : |(l : ℝ)| ≤ |x + (l : ℝ)| + 1 := by
        have htri : |(l : ℝ)| ≤ |x + (l : ℝ)| + |x| := by
          calc
            |(l : ℝ)| = |(x + (l : ℝ)) + (-x)| := by ring_nf
            _ ≤ |x + (l : ℝ)| + |-x| := abs_add_le _ _
            _ = |x + (l : ℝ)| + |x| := by rw [abs_neg]
        have hx1 : |x| ≤ 1 := by rw [abs_of_nonneg hx.1]; exact hx.2
        linarith
      have hrpow_le : |(l : ℝ)| ^ α ≤ |x + (l : ℝ)| ^ α + 1 := by
        calc
          |(l : ℝ)| ^ α ≤ (|x + (l : ℝ)| + 1) ^ α :=
              Real.rpow_le_rpow (abs_nonneg _) hl_abs hα0.le
          _ ≤ |x + (l : ℝ)| ^ α + (1 : ℝ) ^ α :=
              Real.rpow_add_le_add_rpow (abs_nonneg _) zero_le_one hα0.le hα1
          _ = |x + (l : ℝ)| ^ α + 1 := by rw [Real.one_rpow]
      have hexp_le : Real.exp (-r * |x + (l : ℝ)| ^ α) ≤
          Real.exp r * Real.exp (-r * |(l : ℝ)| ^ α) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr (by nlinarith)
      exact (hpoint (x + (l : ℝ))).trans (by
        calc
          K * Real.exp (-r * |x + (l : ℝ)| ^ α)
              ≤ K * (Real.exp r * Real.exp (-r * |(l : ℝ)| ^ α)) :=
                mul_le_mul_of_nonneg_left hexp_le hK0
          _ = Real.exp r * K * Real.exp (-r * |(l : ℝ)| ^ α) := by ring)
    have hprod : localSup f l * |subexpWeight r' α (l : ℝ)| ≤
        Real.exp r * K * Real.exp (-(r - r') * |(l : ℝ)| ^ α) := by
      rw [abs_of_pos (subexpWeight_pos r' α (l : ℝ)), subexpWeight_apply]
      calc
        localSup f l * Real.exp (r' * |(l : ℝ)| ^ α)
            ≤ (Real.exp r * K * Real.exp (-r * |(l : ℝ)| ^ α)) *
                Real.exp (r' * |(l : ℝ)| ^ α) :=
              mul_le_mul_of_nonneg_right hslice (Real.exp_pos _).le
        _ = Real.exp r * K *
              (Real.exp (-r * |(l : ℝ)| ^ α) * Real.exp (r' * |(l : ℝ)| ^ α)) := by ring
        _ = Real.exp r * K * Real.exp (-(r - r') * |(l : ℝ)| ^ α) := by
              rw [← Real.exp_add]; congr 2; ring
    have h0 : 0 ≤ localSup f l * |subexpWeight r' α (l : ℝ)| :=
      mul_nonneg (localSup_nonneg f l) (abs_nonneg _)
    calc
      localSup f l ^ 2 * |subexpWeight r' α (l : ℝ)| ^ 2
          = (localSup f l * |subexpWeight r' α (l : ℝ)|) ^ 2 := (mul_pow _ _ 2).symm
      _ ≤ (Real.exp r * K * Real.exp (-(r - r') * |(l : ℝ)| ^ α)) ^ 2 :=
            pow_le_pow_left₀ h0 hprod 2
      _ = (Real.exp r * K) ^ 2 * Real.exp (-(2 * (r - r')) * |(l : ℝ)| ^ α) := by
            rw [mul_pow, sq (Real.exp (-(r - r') * _)), ← Real.exp_add]
            congr 2; ring
  have hmem : MemWeightedWienerAmalgam₂ (subexpWeight r' α) f :=
    ⟨hf, Summable.of_nonneg_of_le (fun _ ↦ by positivity) hterm_le
      (hsum_base.mul_left ((Real.exp r * K) ^ 2))⟩
  refine ⟨hmem, ?_⟩
  rw [wienerAmalgamTwoNorm_def]
  have htsum_le : (∑' l : ℤ, localSup f l ^ 2 * |subexpWeight r' α (l : ℝ)| ^ 2) ≤
      (Real.exp r * Real.sqrt S * K) ^ 2 := by
    calc
      (∑' l : ℤ, localSup f l ^ 2 * |subexpWeight r' α (l : ℝ)| ^ 2)
          ≤ ∑' l : ℤ, (Real.exp r * K) ^ 2 * Real.exp (-(2 * (r - r')) * |(l : ℝ)| ^ α) :=
            hmem.summable.tsum_le_tsum hterm_le (hsum_base.mul_left _)
      _ = (Real.exp r * K) ^ 2 * S := tsum_mul_left
      _ = (Real.exp r * Real.sqrt S * K) ^ 2 := by
            have hsqS : Real.sqrt S ^ 2 = S := Real.sq_sqrt hS_pos.le
            calc
              (Real.exp r * K) ^ 2 * S = (Real.exp r * K) ^ 2 * Real.sqrt S ^ 2 := by rw [hsqS]
              _ = (Real.exp r * Real.sqrt S * K) ^ 2 := by ring
  exact Real.sqrt_le_iff.mpr ⟨by positivity, htsum_le⟩

/-- Membership form of sub-exponential-decay embedding into
$W(\mathcal{C}, \ell^2_{v_{r', \alpha}})$. -/
theorem memWeightedWienerAmalgam₂_subexpWeight_of_decay {r r' α : ℝ} (hr : 0 < r) (hr' : r' < r)
    (hα0 : 0 < α) (hα1 : α ≤ 1) {f : ℝ → E} (hf : Continuous f)
    (hdecay : ∃ M : ℝ, ∀ x : ℝ, ‖f x‖ ≤ M * Real.exp (-r * |x| ^ α)) :
    MemWeightedWienerAmalgam₂ (subexpWeight r' α) f := by
  obtain ⟨_, _, h⟩ :=
    exists_wienerAmalgamTwoNorm_subexpWeight_le_of_decay (E := E) hr hr' hα0 hα1
  exact (h f hf hdecay).1

/-- Any continuous map `f : ℝ → E` with pointwise $\exp(-r |x|^\alpha)$ decay ($r > 0$,
$0 < \alpha \le 1$) belongs to $W(\mathcal{C}, \ell^1)(\mathbb{R}; E)$. -/
theorem memWienerAmalgam₁_of_subexp_decay {r α : ℝ} (hr : 0 < r) (hα0 : 0 < α) (hα1 : α ≤ 1)
    {f : ℝ → E} (hf : Continuous f)
    (hdecay : ∃ M : ℝ, ∀ x : ℝ, ‖f x‖ ≤ M * Real.exp (-r * |x| ^ α)) :
    MemWienerAmalgam₁ f :=
  (memWeightedWienerAmalgam₂_subexpWeight_of_decay (r' := r / 2) hr (by linarith) hα0 hα1 hf
    hdecay).memWienerAmalgam₁ (isAdmissibleDecayWeight_subexpWeight (by linarith) hα0 hα1)

/-- Any continuous map `f : ℝ → E` with pointwise $\exp(-r |x|^\alpha)$ decay ($r > 0$,
$0 < \alpha \le 1$) is Bochner integrable on `ℝ`. -/
theorem integrable_of_subexp_decay {r α : ℝ} (hr : 0 < r) (hα0 : 0 < α) (hα1 : α ≤ 1)
    {f : ℝ → E} (hf : Continuous f)
    (hdecay : ∃ M : ℝ, ∀ x : ℝ, ‖f x‖ ≤ M * Real.exp (-r * |x| ^ α)) :
    MeasureTheory.Integrable f MeasureTheory.volume :=
  WienerAmalgam.integrable (memWienerAmalgam₁_of_subexp_decay hr hα0 hα1 hf hdecay)

end StandardWeightsAndDecay

end WienerAmalgam

end

