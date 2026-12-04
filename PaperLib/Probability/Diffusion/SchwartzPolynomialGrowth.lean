module

public import PaperLib.Probability.HypoellipticDiffusion.ObservableGrowth
public import PaperLib.Probability.MarkovProcess.WeightedErgodicity
public import PaperLib.Probability.ReversibleDiffusion.Basic
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs

import PaperLib.Probability.Coupling.MaximalCoupling
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Polynomial Lyapunov Weights, Weighted Supremum Spaces, and Smooth Polynomial-Growth Observables

This module develops polynomial Lyapunov weights, weighted supremum spaces $B_V^\infty$ with
normalized weighted total-variation distances and mean-zero projections, and smooth
polynomial-growth observable spaces $\mathscr{S}(\mathbb{R}^d)$ and $C_\ell^m(\mathbb{R}^d)$ on
`EuclideanSpace ℝ (Fin d)`:

1. **Polynomial Lyapunov weights** (`ProbabilityTheory.polyLyapunovWeight`): $W_n(x) =
   1 + \|x\|^n$ on any seminormed additive commutative group, with measurability, exponent
   monotonicity, translation subadditivity, and Gaussian exponential domination.
2. **Weighted supremum spaces, normalized weighted TV, and mean-zero projection**
   (`ProbabilityTheory.weightedSupNorm`, `ProbabilityTheory.InWeightedSupSpace`,
   `ProbabilityTheory.measureWeightedTVDist`, `ProbabilityTheory.meanZeroProj`): supremum norm
   characterizations, closure properties, equivalence with
   `ProbabilityTheory.HasPolynomialGrowth` across polynomial weights, the overlap identity
   $1 - d_{\mathrm{TV}}(\mu, \nu) = (\mu \wedge \nu)(\Omega)$ for probability measures, and
   boundedness of mean-zero projection on $B_V^\infty$.
3. **Euclidean calculus, multi-index partial derivatives, $C_\ell^m$, and $\mathscr{S}$**
   (`ProbabilityTheory.eucGrad_add`, `ProbabilityTheory.eucPartial_const_mul`,
   `ProbabilityTheory.eucLaplacian_add`, `ProbabilityTheory.eucMultiPartial`,
   `ProbabilityTheory.InPolyDerivSpace`, `ProbabilityTheory.polyDerivNorm`,
   `ProbabilityTheory.IsPolyGrowthSmooth`): linearity and constant-shift calculus for gradients,
   partials, and Laplacians, Schwarz symmetry, multi-index commutation and regularity, algebra
   closure of $\mathscr{S}$, mean-value pseudo-Lipschitz estimate, and exponential separation.

## Main declarations

* `ProbabilityTheory.polyLyapunovWeight`, `ProbabilityTheory.measurable_polyLyapunovWeight`,
  `ProbabilityTheory.polyLyapunovWeight_mono`, `ProbabilityTheory.polyLyapunovWeight_add_le`,
  `ProbabilityTheory.polyLyapunovWeight_le_exp_sq`: polynomial Lyapunov weight API.
* `ProbabilityTheory.weightedSupNorm`, `ProbabilityTheory.InWeightedSupSpace`,
  `ProbabilityTheory.exists_inWeightedSupSpace_polyLyapunovWeight_iff`: weighted supremum norm and
  polynomial-growth equivalence.
* `ProbabilityTheory.measureWeightedTVDist`,
  `ProbabilityTheory.one_sub_measureWeightedTVDist_one_eq_inf_real_univ`,
  `ProbabilityTheory.meanZeroProj`,
  `ProbabilityTheory.inWeightedSupSpace_and_weightedSupNorm_meanZeroProj_le`: normalized weighted
  total variation and mean-zero projection bounds.
* `ProbabilityTheory.eucGrad_add`, `ProbabilityTheory.eucPartial_const_mul`,
  `ProbabilityTheory.eucLaplacian_add`, `ProbabilityTheory.eucMultiPartial`,
  `ProbabilityTheory.eucPartial_comm`, `ProbabilityTheory.InPolyDerivSpace`,
  `ProbabilityTheory.polyDerivNorm`, `ProbabilityTheory.IsPolyGrowthSmooth`,
  `ProbabilityTheory.IsPolyGrowthSmooth.mul`, `ProbabilityTheory.IsPolyGrowthSmooth.eucLaplacian`,
  `ProbabilityTheory.exists_abs_sub_le_of_isPolyGrowthSmooth`,
  `ProbabilityTheory.isPolyGrowthSmooth_norm_sq`,
  `ProbabilityTheory.not_isPolyGrowthSmooth_exp_coord`: Euclidean calculus, multi-index partial
  calculus, and smooth polynomial-growth observable spaces.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

namespace ProbabilityTheory

/-! ### 1. Polynomial Lyapunov Weights -/

section PolyLyapunovWeight

variable {E : Type*} [SeminormedAddCommGroup E]

/-- Polynomial Lyapunov weight $W_n(x) = 1 + \|x\|^n$ on a seminormed additive commutative
group $E$. -/
def polyLyapunovWeight (n : ℕ) (x : E) : ℝ := 1 + ‖x‖ ^ n

/-- Definitional unfolding of `ProbabilityTheory.polyLyapunovWeight`. -/
theorem polyLyapunovWeight_def (n : ℕ) :
    polyLyapunovWeight n = fun x : E ↦ 1 + ‖x‖ ^ n := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.polyLyapunovWeight`. -/
@[simp, grind =]
theorem polyLyapunovWeight_apply (n : ℕ) (x : E) : polyLyapunovWeight n x = 1 + ‖x‖ ^ n := by rfl

/-- Every polynomial Lyapunov weight is bounded below by `1`. -/
theorem polyLyapunovWeight_ge_one (n : ℕ) (x : E) : 1 ≤ polyLyapunovWeight n x := by
  rw [polyLyapunovWeight_apply]; linarith [pow_nonneg (norm_nonneg x) n]

/-- Every polynomial Lyapunov weight is strictly positive. -/
theorem polyLyapunovWeight_pos (n : ℕ) (x : E) : 0 < polyLyapunovWeight n x :=
  lt_of_lt_of_le zero_lt_one (polyLyapunovWeight_ge_one n x)

/-- Nonnegativity of `ProbabilityTheory.polyLyapunovWeight`. -/
theorem polyLyapunovWeight_nonneg (n : ℕ) (x : E) : 0 ≤ polyLyapunovWeight n x :=
  (polyLyapunovWeight_pos n x).le

/-- Degree-zero polynomial Lyapunov weight evaluates identically to `2`. -/
theorem polyLyapunovWeight_zero (x : E) : polyLyapunovWeight 0 x = 2 := by
  rw [polyLyapunovWeight_apply, pow_zero]; norm_num

/-- Measurability of `polyLyapunovWeight n` with respect to any $\sigma$-algebra containing open
sets. -/
theorem measurable_polyLyapunovWeight (n : ℕ) [MeasurableSpace E] [OpensMeasurableSpace E] :
    Measurable (polyLyapunovWeight n : E → ℝ) := by
  rw [polyLyapunovWeight_def]; exact measurable_const.add (continuous_norm.measurable.pow_const n)

/-- Additive exponent monotonicity: for `m ≤ n`,
`polyLyapunovWeight m x ≤ 1 + polyLyapunovWeight n x`. -/
theorem polyLyapunovWeight_le_one_add_of_le {m n : ℕ} (hmn : m ≤ n) (x : E) :
    polyLyapunovWeight m x ≤ 1 + polyLyapunovWeight n x := by
  simp only [polyLyapunovWeight_apply]
  by_cases hx : ‖x‖ ≤ 1
  · linarith [pow_le_one₀ (n := m) (norm_nonneg x) hx, pow_nonneg (norm_nonneg x) n]
  · linarith [pow_le_pow_right₀ (le_of_not_ge hx) hmn]

/-- Multiplicative exponent monotonicity: for `m ≤ n`,
`polyLyapunovWeight m x ≤ 2 * polyLyapunovWeight n x`. -/
theorem polyLyapunovWeight_mono {m n : ℕ} (hmn : m ≤ n) (x : E) :
    polyLyapunovWeight m x ≤ 2 * polyLyapunovWeight n x :=
  (polyLyapunovWeight_le_one_add_of_le hmn x).trans (by linarith [polyLyapunovWeight_ge_one n x])

/-- Product bound `polyLyapunovWeight m x * polyLyapunovWeight n x ≤
4 * polyLyapunovWeight (m + n) x`. -/
theorem polyLyapunovWeight_mul_le (m n : ℕ) (x : E) :
    polyLyapunovWeight m x * polyLyapunovWeight n x ≤ 4 * polyLyapunovWeight (m + n) x := by
  simp only [polyLyapunovWeight_apply]
  by_cases hx : ‖x‖ ≤ 1
  · nlinarith [pow_le_one₀ (n := m) (norm_nonneg x) hx, pow_le_one₀ (n := n) (norm_nonneg x) hx,
      pow_nonneg (norm_nonneg x) m, pow_nonneg (norm_nonneg x) n,
      pow_nonneg (norm_nonneg x) (m + n)]
  · have hx1 := le_of_not_ge hx
    nlinarith [pow_le_pow_right₀ hx1 (Nat.le_add_right m n),
      pow_le_pow_right₀ hx1 (Nat.le_add_left n m), (pow_add ‖x‖ m n).symm,
      pow_nonneg (norm_nonneg x) (m + n), one_le_pow₀ (n := m + n) hx1]

private lemma pow_add_le_two_pow_mul {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (n : ℕ) :
    (a + b) ^ n ≤ (2 : ℝ) ^ n * (a ^ n + b ^ n) := by
  calc (a + b) ^ n ≤ (2 * max a b) ^ n :=
        pow_le_pow_left₀ (add_nonneg ha hb) (by linarith [le_max_left a b, le_max_right a b]) n
    _ = (2 : ℝ) ^ n * (max a b) ^ n := mul_pow 2 _ n
    _ ≤ (2 : ℝ) ^ n * (a ^ n + b ^ n) := mul_le_mul_of_nonneg_left
        (by rcases max_cases a b with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
            · linarith [pow_nonneg hb n]
            · linarith [pow_nonneg ha n]) (by positivity)

/-- Translation subadditivity bound for `polyLyapunovWeight`. -/
theorem polyLyapunovWeight_add_le (n : ℕ) (x y : E) :
    polyLyapunovWeight n (x + y) ≤
      (2 : ℝ) ^ n * (polyLyapunovWeight n x + polyLyapunovWeight n y) := by
  simp only [polyLyapunovWeight_apply]
  linarith [(pow_le_pow_left₀ (norm_nonneg _) (norm_add_le x y) n).trans
    (pow_add_le_two_pow_mul (norm_nonneg x) (norm_nonneg y) n),
    one_le_pow₀ (n := n) (by norm_num : (1 : ℝ) ≤ 2)]

/-- Gaussian exponential domination: for every degree `n` and rate `c > 0`, there exists `C > 0`
such that `polyLyapunovWeight n x ≤ C * Real.exp (c * ‖x‖ ^ 2)` for all `x : E`. -/
theorem polyLyapunovWeight_le_exp_sq (n : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : E, polyLyapunovWeight n x ≤ C * Real.exp (c * ‖x‖ ^ 2) := by
  refine ⟨2 + 2 * (Nat.factorial n : ℝ) / c ^ n, by positivity, fun x ↦ ?_⟩
  rw [polyLyapunovWeight_apply]
  have hexp1 : 1 ≤ Real.exp (c * ‖x‖ ^ 2) := Real.one_le_exp (by positivity)
  by_cases hx : ‖x‖ ≤ 1
  · have := pow_le_one₀ (n := n) (norm_nonneg x) hx
    have hfac_nn : 0 ≤ 2 * (Nat.factorial n : ℝ) / c ^ n := by positivity
    exact (by linarith : 1 + ‖x‖ ^ n ≤ (2 + 2 * (Nat.factorial n : ℝ) / c ^ n) * 1).trans
      (mul_le_mul_of_nonneg_left hexp1 (by positivity))
  · have hx1 := le_of_not_ge hx
    have hpow_le : ‖x‖ ^ n ≤ (‖x‖ ^ 2) ^ n := by
      rw [← pow_mul]; exact pow_le_pow_right₀ hx1 (by omega)
    have hfac := Real.pow_div_factorial_le_exp (c * ‖x‖ ^ 2) (by positivity) n
    rw [mul_pow] at hfac
    have hsq : (‖x‖ ^ 2) ^ n ≤ ((Nat.factorial n : ℝ) / c ^ n) * Real.exp (c * ‖x‖ ^ 2) := by
      rw [div_mul_eq_mul_div, le_div_iff₀' (pow_pos hc n)]
      exact ((div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos n))).mp hfac).trans_eq (mul_comm _ _)
    have h2 : 2 * (‖x‖ ^ 2) ^ n ≤ (2 * (Nat.factorial n : ℝ) / c ^ n) * Real.exp (c * ‖x‖ ^ 2) :=
      (mul_le_mul_of_nonneg_left hsq (by norm_num)).trans_eq (by ring)
    linarith [one_le_pow₀ (n := n) hx1, mul_le_mul_of_nonneg_left hexp1 (by norm_num : (0 : ℝ) ≤ 2)]

end PolyLyapunovWeight

/-! ### 2. Weighted Supremum Space, Normalized Weighted TV, and Mean-Zero Projection -/

section WeightedSupNorm

variable {E : Type*}

/-- Weighted supremum norm $\|f\|_V = \sup_{x \in E} \frac{|f(x)|}{V(x)}$. -/
def weightedSupNorm (V f : E → ℝ) : ℝ := sSup (Set.range fun x ↦ |f x| / V x)

/-- Definitional unfolding of `ProbabilityTheory.weightedSupNorm`. -/
theorem weightedSupNorm_def (V f : E → ℝ) :
    weightedSupNorm V f = sSup (Set.range fun x ↦ |f x| / V x) := by rfl

/-- Membership predicate for the measurable weighted supremum space $B_V^\infty(E)$: `f` is
measurable and satisfies $|f(x)| \le C\,V(x)$ for some $C \ge 0$. -/
def InWeightedSupSpace [MeasurableSpace E] (V f : E → ℝ) : Prop :=
  Measurable f ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ x : E, |f x| ≤ C * V x

/-- Definitional unfolding of `ProbabilityTheory.InWeightedSupSpace`. -/
theorem inWeightedSupSpace_def [MeasurableSpace E] (V f : E → ℝ) :
    InWeightedSupSpace V f = (Measurable f ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ x : E, |f x| ≤ C * V x) := by rfl

/-- Characterization of `ProbabilityTheory.InWeightedSupSpace`. -/
@[simp, grind =]
theorem inWeightedSupSpace_iff [MeasurableSpace E] (V f : E → ℝ) :
    InWeightedSupSpace V f ↔ Measurable f ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ x : E, |f x| ≤ C * V x := by
  rw [inWeightedSupSpace_def]

/-- Nonnegativity of `weightedSupNorm V f` whenever `0 ≤ V x` for all `x`. -/
theorem weightedSupNorm_nonneg (V f : E → ℝ) (hV : ∀ x, 0 ≤ V x) : 0 ≤ weightedSupNorm V f :=
  Real.sSup_nonneg fun _ ⟨x, hx⟩ ↦ hx ▸ div_nonneg (abs_nonneg _) (hV x)

/-- Boundedness above of `{|f x| / V x : x ∈ E}` is equivalent to existence of a nonnegative
domination constant `C` with `|f x| ≤ C * V x`. -/
theorem bddAbove_range_abs_div_iff {V f : E → ℝ} (hV : ∀ x, 0 < V x) :
    BddAbove (Set.range fun x ↦ |f x| / V x) ↔ ∃ C : ℝ, 0 ≤ C ∧ ∀ x : E, |f x| ≤ C * V x :=
  ⟨fun ⟨M, hM⟩ ↦ ⟨max M 0, le_max_right M 0, fun x ↦
      (div_le_iff₀ (hV x)).mp ((hM ⟨x, rfl⟩).trans (le_max_left M 0))⟩,
   fun ⟨C, _, hC⟩ ↦ ⟨C, fun _ ⟨x, hx⟩ ↦ hx ▸ (div_le_iff₀ (hV x)).mpr (hC x)⟩⟩

/-- Pointwise bound `|f x| ≤ weightedSupNorm V f * V x` for weighted-bounded functions. -/
theorem abs_le_weightedSupNorm_mul {V f : E → ℝ} (hV : ∀ x, 0 < V x)
    (hbdd : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : E, |f x| ≤ C * V x) (x : E) :
    |f x| ≤ weightedSupNorm V f * V x :=
  (div_le_iff₀ (hV x)).mp (le_csSup ((bddAbove_range_abs_div_iff hV).mpr hbdd) ⟨x, rfl⟩)

/-- Universal upper-bound characterization of `weightedSupNorm V f ≤ C` for `C ≥ 0`. -/
theorem weightedSupNorm_le_iff {V f : E → ℝ} (hV : ∀ x, 0 < V x) {C : ℝ} (hC : 0 ≤ C)
    (hbdd : ∃ C' : ℝ, 0 ≤ C' ∧ ∀ x : E, |f x| ≤ C' * V x) :
    weightedSupNorm V f ≤ C ↔ ∀ x : E, |f x| ≤ C * V x :=
  ⟨fun hle x ↦ (abs_le_weightedSupNorm_mul hV hbdd x).trans
      (mul_le_mul_of_nonneg_right hle (hV x).le),
   fun hall ↦ Real.sSup_le (fun _ ⟨x, hx⟩ ↦ hx ▸ (div_le_iff₀ (hV x)).mpr (hall x)) hC⟩

/-- Two-point difference bound `|f x - f y| ≤ weightedSupNorm V f * (V x + V y)`. -/
theorem abs_sub_le_weightedSupNorm_mul_add {V f : E → ℝ} (hV : ∀ x, 0 < V x)
    (hbdd : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : E, |f x| ≤ C * V x) (x y : E) :
    |f x - f y| ≤ weightedSupNorm V f * (V x + V y) :=
  (abs_sub _ _).trans <| (add_le_add (abs_le_weightedSupNorm_mul hV hbdd x)
    (abs_le_weightedSupNorm_mul hV hbdd y)).trans_eq (by ring)

/-- Indicator-sharpened two-point difference bound
`|f x - f y| ≤ if x = y then 0 else weightedSupNorm V f * (V x + V y)`. -/
theorem abs_sub_le_ite_weightedSupNorm_mul_add [DecidableEq E] {V f : E → ℝ}
    (hV : ∀ x, 0 < V x) (hbdd : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : E, |f x| ≤ C * V x) (x y : E) :
    |f x - f y| ≤ if x = y then 0 else weightedSupNorm V f * (V x + V y) := by
  split_ifs with h <;> [simp [h]; exact abs_sub_le_weightedSupNorm_mul_add hV hbdd x y]

/-- Triangle inequality for `weightedSupNorm` on weighted-bounded functions. -/
theorem weightedSupNorm_add_le {V f g : E → ℝ} (hV : ∀ x, 0 < V x)
    (hf : ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ x : E, |f x| ≤ C₁ * V x)
    (hg : ∃ C₂ : ℝ, 0 ≤ C₂ ∧ ∀ x : E, |g x| ≤ C₂ * V x) :
    weightedSupNorm V (fun x ↦ f x + g x) ≤ weightedSupNorm V f + weightedSupNorm V g := by
  obtain ⟨C₁, hC₁, hf₁⟩ := hf; obtain ⟨C₂, hC₂, hg₂⟩ := hg
  have hnn := add_nonneg (weightedSupNorm_nonneg V f fun x ↦ (hV x).le)
    (weightedSupNorm_nonneg V g fun x ↦ (hV x).le)
  exact (weightedSupNorm_le_iff hV hnn ⟨C₁ + C₂, add_nonneg hC₁ hC₂, fun x ↦
    (abs_add_le _ _).trans (by linarith [hf₁ x, hg₂ x])⟩).mpr fun x ↦ ((abs_add_le _ _).trans
    (add_le_add (abs_le_weightedSupNorm_mul hV ⟨C₁, hC₁, hf₁⟩ x)
      (abs_le_weightedSupNorm_mul hV ⟨C₂, hC₂, hg₂⟩ x))).trans_eq (by ring)

/-- Homogeneity `weightedSupNorm V (fun x ↦ c * f x) = |c| * weightedSupNorm V f`. -/
theorem weightedSupNorm_const_mul {V : E → ℝ} (hV : ∀ x, 0 < V x) (c : ℝ) {f : E → ℝ}
    (hbdd : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : E, |f x| ≤ C * V x) :
    weightedSupNorm V (fun x ↦ c * f x) = |c| * weightedSupNorm V f := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp only [weightedSupNorm_def, zero_mul, abs_zero, zero_div]
    exact le_antisymm (Real.sSup_le (fun _ ⟨_, h⟩ ↦ h ▸ le_rfl) le_rfl)
      (Real.sSup_nonneg fun _ ⟨_, h⟩ ↦ h ▸ le_rfl)
  obtain ⟨C, hC, h⟩ := hbdd
  have hcf : ∃ C' : ℝ, 0 ≤ C' ∧ ∀ x : E, |c * f x| ≤ C' * V x := ⟨|c| * C, by positivity,
    fun x ↦ by rw [abs_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left (h x) (abs_nonneg c)⟩
  have hc_pos : 0 < |c| := abs_pos.mpr hc
  have hnn_f := weightedSupNorm_nonneg V f fun x ↦ (hV x).le
  have hnn_cf := weightedSupNorm_nonneg V (fun x ↦ c * f x) fun x ↦ (hV x).le
  refine le_antisymm
    ((weightedSupNorm_le_iff hV (mul_nonneg hc_pos.le hnn_f) hcf).mpr fun x ↦ by
      rw [abs_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (abs_le_weightedSupNorm_mul hV ⟨C, hC, h⟩ x) hc_pos.le)
    ((le_inv_mul_iff₀ hc_pos).mp <|
      (weightedSupNorm_le_iff hV (mul_nonneg (inv_nonneg.mpr hc_pos.le) hnn_cf) ⟨C, hC, h⟩).mpr
      fun x ↦ calc |f x| = |c|⁻¹ * |c * f x| := by rw [abs_mul, inv_mul_cancel_left₀ hc_pos.ne']
        _ ≤ (|c|⁻¹ * weightedSupNorm V (fun x ↦ c * f x)) * V x :=
            (mul_le_mul_of_nonneg_left (abs_le_weightedSupNorm_mul hV hcf x)
              (inv_nonneg.mpr hc_pos.le)).trans_eq (by ring))

/-- Antitonicity of `weightedSupNorm` in the weight function: `V₁ ≤ V₂` implies
`weightedSupNorm V₂ f ≤ weightedSupNorm V₁ f`. -/
theorem weightedSupNorm_mono_weight {V₁ V₂ f : E → ℝ} (hV₁ : ∀ x, 0 < V₁ x)
    (hle : ∀ x, V₁ x ≤ V₂ x) (hbdd : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : E, |f x| ≤ C * V₁ x) :
    weightedSupNorm V₂ f ≤ weightedSupNorm V₁ f := by
  obtain ⟨C, hC, h⟩ := hbdd
  have hnn := weightedSupNorm_nonneg V₁ f fun x ↦ (hV₁ x).le
  exact (weightedSupNorm_le_iff (fun x ↦ lt_of_lt_of_le (hV₁ x) (hle x)) hnn
    ⟨C, hC, fun x ↦ (h x).trans (mul_le_mul_of_nonneg_left (hle x) hC)⟩).mpr fun x ↦
    (abs_le_weightedSupNorm_mul hV₁ ⟨C, hC, h⟩ x).trans (mul_le_mul_of_nonneg_left (hle x) hnn)

/-- Weight-scaling bound for `weightedSupNorm`: if `0 < c` and `c * V₁ x ≤ V₂ x`, then
`weightedSupNorm V₂ f ≤ c⁻¹ * weightedSupNorm V₁ f`. -/
theorem weightedSupNorm_le_inv_mul_of_mul_le {V₁ V₂ f : E → ℝ} {c : ℝ} (hc : 0 < c)
    (hV₁ : ∀ x, 0 < V₁ x) (hle : ∀ x, c * V₁ x ≤ V₂ x)
    (hbdd : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : E, |f x| ≤ C * V₁ x) :
    weightedSupNorm V₂ f ≤ c⁻¹ * weightedSupNorm V₁ f := by
  obtain ⟨C, hC, h⟩ := hbdd
  have hnn := mul_nonneg (inv_nonneg.mpr hc.le) (weightedSupNorm_nonneg V₁ f fun x ↦ (hV₁ x).le)
  have hbdd₂ : ∃ C' : ℝ, 0 ≤ C' ∧ ∀ x : E, |f x| ≤ C' * V₂ x := ⟨C * c⁻¹, by positivity, fun x ↦
    ((h x).trans_eq (by field_simp [hc.ne'])).trans
      (mul_le_mul_of_nonneg_left (hle x) (by positivity))⟩
  exact (weightedSupNorm_le_iff (fun x ↦ lt_of_lt_of_le (mul_pos hc (hV₁ x)) (hle x))
    hnn hbdd₂).mpr fun x ↦ ((abs_le_weightedSupNorm_mul hV₁ ⟨C, hC, h⟩ x).trans_eq
      (by field_simp [hc.ne'])).trans (mul_le_mul_of_nonneg_left (hle x) hnn)

section InWeightedSupSpaceAPI

variable [MeasurableSpace E]

/-- Measurability projection for `InWeightedSupSpace`. -/
theorem InWeightedSupSpace.measurable {V f : E → ℝ} (hf : InWeightedSupSpace V f) :
    Measurable f := hf.1

/-- Weighted boundedness projection for `InWeightedSupSpace`. -/
theorem InWeightedSupSpace.bdd {V f : E → ℝ} (hf : InWeightedSupSpace V f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : E, |f x| ≤ C * V x := hf.2

/-- The zero function belongs to `InWeightedSupSpace V` for every weight `V`. -/
theorem inWeightedSupSpace_zero (V : E → ℝ) : InWeightedSupSpace V (fun _ : E ↦ 0) :=
  ⟨measurable_const, 0, le_rfl, fun _ ↦ by simp⟩

/-- Constant functions belong to `InWeightedSupSpace V` whenever `1 ≤ C * V` for some `C ≥ 0`. -/
theorem inWeightedSupSpace_const {V : E → ℝ} (hV : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, 1 ≤ C * V x)
    (c : ℝ) : InWeightedSupSpace V (fun _ : E ↦ c) :=
  let ⟨C, hC, h1⟩ := hV
  ⟨measurable_const, |c| * C, mul_nonneg (abs_nonneg c) hC, fun x ↦
    ((mul_one |c|).symm.trans_le (mul_le_mul_of_nonneg_left (h1 x) (abs_nonneg c))).trans_eq
      (mul_assoc _ _ _).symm⟩

/-- Closure of `InWeightedSupSpace V` under negation. -/
theorem InWeightedSupSpace.neg {V f : E → ℝ} (hf : InWeightedSupSpace V f) :
    InWeightedSupSpace V (fun x ↦ -f x) :=
  let ⟨hm, C, hC, hb⟩ := hf; ⟨hm.neg, C, hC, fun x ↦ by simpa only [abs_neg] using hb x⟩

/-- Closure of `InWeightedSupSpace V` under addition. -/
theorem InWeightedSupSpace.add {V f g : E → ℝ} (hf : InWeightedSupSpace V f)
    (hg : InWeightedSupSpace V g) : InWeightedSupSpace V (fun x ↦ f x + g x) :=
  let ⟨hmf, C₁, hC₁, hb₁⟩ := hf; let ⟨hmg, C₂, hC₂, hb₂⟩ := hg
  ⟨hmf.add hmg, C₁ + C₂, add_nonneg hC₁ hC₂, fun x ↦
    (abs_add_le _ _).trans (by linarith [hb₁ x, hb₂ x])⟩

/-- Closure of `InWeightedSupSpace V` under subtraction. -/
theorem InWeightedSupSpace.sub {V f g : E → ℝ} (hf : InWeightedSupSpace V f)
    (hg : InWeightedSupSpace V g) : InWeightedSupSpace V (fun x ↦ f x - g x) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

/-- Closure of `InWeightedSupSpace V` under scalar multiplication. -/
theorem InWeightedSupSpace.const_mul {V f : E → ℝ} (c : ℝ) (hf : InWeightedSupSpace V f) :
    InWeightedSupSpace V (fun x ↦ c * f x) :=
  let ⟨hm, C, hC, hb⟩ := hf
  ⟨hm.const_mul c, |c| * C, mul_nonneg (abs_nonneg c) hC, fun x ↦ by
    rw [abs_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left (hb x) (abs_nonneg c)⟩

/-- Weight-comparison closure for `InWeightedSupSpace`: `V₁ ≤ C * V₂` with `0 ≤ C` implies
`InWeightedSupSpace V₁ f → InWeightedSupSpace V₂ f`. -/
theorem InWeightedSupSpace.mono_weight_mul {V₁ V₂ f : E → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hle : ∀ x, V₁ x ≤ C * V₂ x) (hf : InWeightedSupSpace V₁ f) : InWeightedSupSpace V₂ f :=
  let ⟨hm, K, hK, hb⟩ := hf
  ⟨hm, K * C, mul_nonneg hK hC, fun x ↦
    (hb x).trans ((mul_le_mul_of_nonneg_left (hle x) hK).trans_eq (mul_assoc _ _ _).symm)⟩

/-- Weight-monotone closure for `InWeightedSupSpace`: `V₁ ≤ V₂` implies
`InWeightedSupSpace V₁ f → InWeightedSupSpace V₂ f`. -/
theorem InWeightedSupSpace.mono_weight {V₁ V₂ f : E → ℝ} (hle : ∀ x, V₁ x ≤ V₂ x)
    (hf : InWeightedSupSpace V₁ f) : InWeightedSupSpace V₂ f :=
  hf.mono_weight_mul zero_le_one fun x ↦ by simpa only [one_mul] using hle x

end InWeightedSupSpaceAPI

/-- Equivalence between membership in $\bigcup_{n \in \mathbb{N}} B_{W_n}^\infty(E)$ and
measurability together with `ProbabilityTheory.HasPolynomialGrowth`. -/
theorem exists_inWeightedSupSpace_polyLyapunovWeight_iff {F : Type*} [SeminormedAddCommGroup F]
    [MeasurableSpace F] (f : F → ℝ) :
    (∃ n : ℕ, InWeightedSupSpace (polyLyapunovWeight n) f) ↔
      Measurable f ∧ HasPolynomialGrowth f := by
  simp only [inWeightedSupSpace_iff, hasPolynomialGrowth_real_iff, polyLyapunovWeight_apply]
  exact ⟨fun ⟨n, hm, C, hC, hb⟩ ↦ ⟨hm, C, n, hC, hb⟩,
    fun ⟨hm, C, n, hC, hb⟩ ↦ ⟨n, hm, C, hC, hb⟩⟩

end WeightedSupNorm

section NormalizedWeightedTV

variable {E : Type*} [MeasurableSpace E]

/-- Normalized weighted total-variation distance
$\frac{1}{2} \sup_{|h| \le V} |\int h\,\mathrm{d}\mu - \int h\,\mathrm{d}\nu|$, agreeing with
$\frac{1}{2} \|\mu - \nu\|_{\mathrm{TV}} = 1 - (\mu \wedge \nu)(\Omega)$ on probability
measures when $V \equiv 1$. -/
def measureWeightedTVDist (V : E → ℝ) (μ ν : Measure E) : ℝ :=
  (1 / 2 : ℝ) * weightedTVDist V μ ν

/-- Definitional unfolding of `ProbabilityTheory.measureWeightedTVDist`. -/
theorem measureWeightedTVDist_def (V : E → ℝ) (μ ν : Measure E) :
    measureWeightedTVDist V μ ν = (1 / 2 : ℝ) * weightedTVDist V μ ν := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.measureWeightedTVDist`. -/
@[simp, grind =]
theorem measureWeightedTVDist_apply (V : E → ℝ) (μ ν : Measure E) :
    measureWeightedTVDist V μ ν = (1 / 2 : ℝ) * weightedTVDist V μ ν := by rfl

/-- Nonnegativity of `measureWeightedTVDist`. -/
theorem measureWeightedTVDist_nonneg (V : E → ℝ) (μ ν : Measure E) :
    0 ≤ measureWeightedTVDist V μ ν := mul_nonneg (by norm_num) (weightedTVDist_nonneg V μ ν)

/-- `measureWeightedTVDist` from a measure to itself vanishes. -/
theorem measureWeightedTVDist_self (V : E → ℝ) (μ : Measure E) :
    measureWeightedTVDist V μ μ = 0 := by simp [measureWeightedTVDist_apply]

/-- Symmetry of `measureWeightedTVDist`. -/
theorem measureWeightedTVDist_symm (V : E → ℝ) (μ ν : Measure E) :
    measureWeightedTVDist V μ ν = measureWeightedTVDist V ν μ := by
  simp [measureWeightedTVDist_apply, weightedTVDist_symm]

/-- Triangle inequality for `measureWeightedTVDist`. -/
theorem measureWeightedTVDist_triangle {V : E → ℝ} {μ₁ μ₂ μ₃ : Measure E}
    (hV1 : Integrable V μ₁) (hV2 : Integrable V μ₂) (hV3 : Integrable V μ₃) :
    measureWeightedTVDist V μ₁ μ₃ ≤
      measureWeightedTVDist V μ₁ μ₂ + measureWeightedTVDist V μ₂ μ₃ := by
  simp only [measureWeightedTVDist_apply]; linarith [weightedTVDist_triangle hV1 hV2 hV3]

/-- Monotonicity of `measureWeightedTVDist` in the weight function. -/
theorem measureWeightedTVDist_mono_weight {V₁ V₂ : E → ℝ} {μ ν : Measure E}
    (hV₁ : Integrable V₁ μ) (hV₁' : Integrable V₁ ν)
    (hV₂ : Integrable V₂ μ) (hV₂' : Integrable V₂ ν) (hle : ∀ x, V₁ x ≤ V₂ x) :
    measureWeightedTVDist V₁ μ ν ≤ measureWeightedTVDist V₂ μ ν :=
  mul_le_mul_of_nonneg_left (weightedTVDist_mono_weight hV₁ hV₁' hV₂ hV₂' hle) (by norm_num)

/-- Positive homogeneity of `measureWeightedTVDist` in the weight function for `0 ≤ c`. -/
theorem measureWeightedTVDist_const_mul {V : E → ℝ} {μ ν : Measure E} {c : ℝ} (hc : 0 ≤ c)
    (hVμ : Integrable V μ) (hVν : Integrable V ν) :
    measureWeightedTVDist (fun x ↦ c * V x) μ ν = c * measureWeightedTVDist V μ ν := by
  simp only [measureWeightedTVDist_apply, weightedTVDist_const_mul hc hVμ hVν]; ring

/-- Dual pairing estimate: for any measurable observable `h` with `|h| ≤ V`,
`|\int h dμ - \int h dν| ≤ 2 * measureWeightedTVDist V μ ν`. -/
theorem abs_integral_sub_le_two_mul_measureWeightedTVDist {V : E → ℝ} {μ ν : Measure E}
    (hVμ : Integrable V μ) (hVν : Integrable V ν) {h : E → ℝ} (hm : Measurable h)
    (hle : ∀ x, |h x| ≤ V x) :
    |∫ x, h x ∂μ - ∫ x, h x ∂ν| ≤ 2 * measureWeightedTVDist V μ ν := by
  rw [measureWeightedTVDist_apply, ← mul_assoc]; norm_num
  exact abs_integral_sub_le_weightedTVDist hVμ hVν hm hle

/-- With constant unit weight `V ≡ 1`, `measureWeightedTVDist` equals `(1 / 2) * tvDist`. -/
theorem measureWeightedTVDist_one_eq_half_tvDist (μ ν : Measure E) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] :
    measureWeightedTVDist (fun _ : E ↦ (1 : ℝ)) μ ν = (1 / 2 : ℝ) * tvDist μ ν := by
  rw [measureWeightedTVDist_apply, weightedTVDist_one]

/-- Overlap–total-variation identity for probability measures:
`1 - measureWeightedTVDist (fun _ ↦ 1) μ ν = (μ ⊓ ν).real Set.univ`. -/
theorem one_sub_measureWeightedTVDist_one_eq_inf_real_univ (μ ν : Measure E)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    1 - measureWeightedTVDist (fun _ : E ↦ (1 : ℝ)) μ ν = (μ ⊓ ν).real Set.univ := by
  have h := two_mul_inf_real_univ_add_tvDist (μ := μ) (ν := ν)
  have hμ : μ.real Set.univ = 1 := probReal_univ
  have hν : ν.real Set.univ = 1 := probReal_univ
  rw [measureWeightedTVDist_one_eq_half_tvDist]; linarith

/-- Comparison against unweighted total variation whenever `1 ≤ V` pointwise. -/
theorem measureWeightedTVDist_one_le_measureWeightedTVDist {V : E → ℝ} {μ ν : Measure E}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hV1 : ∀ x, 1 ≤ V x)
    (hVμ : Integrable V μ) (hVν : Integrable V ν) :
    measureWeightedTVDist (fun _ : E ↦ (1 : ℝ)) μ ν ≤ measureWeightedTVDist V μ ν :=
  measureWeightedTVDist_mono_weight (integrable_const 1) (integrable_const 1) hVμ hVν hV1

end NormalizedWeightedTV

section MeanZeroProjection

variable {E : Type*} [MeasurableSpace E]

/-- Mean-zero projection operator $(\Pi_\mu f)(x) = f(x) - \int_E f\,\mathrm{d}\mu$. -/
def meanZeroProj (μ : Measure E) (f : E → ℝ) (x : E) : ℝ := f x - ∫ y, f y ∂μ

/-- Definitional unfolding of `ProbabilityTheory.meanZeroProj`. -/
theorem meanZeroProj_def (μ : Measure E) (f : E → ℝ) :
    meanZeroProj μ f = fun x ↦ f x - ∫ y, f y ∂μ := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.meanZeroProj`. -/
@[simp, grind =]
theorem meanZeroProj_apply (μ : Measure E) (f : E → ℝ) (x : E) :
    meanZeroProj μ f x = f x - ∫ y, f y ∂μ := by rfl

/-- Integrability of `meanZeroProj μ f` for finite measures and integrable `f`. -/
theorem Integrable.meanZeroProj {μ : Measure E} [IsFiniteMeasure μ] {f : E → ℝ}
    (hf : Integrable f μ) : Integrable (meanZeroProj μ f) μ := hf.sub (integrable_const _)

/-- Mean-zero property: $\int (\Pi_\mu f)\,\mathrm{d}\mu = 0$ for probability measures `μ` and
`μ`-integrable `f`. -/
theorem integral_meanZeroProj_eq_zero {μ : Measure E} [IsProbabilityMeasure μ] {f : E → ℝ}
    (hf : Integrable f μ) : ∫ x, meanZeroProj μ f x ∂μ = 0 := by
  simp only [meanZeroProj_apply]
  rw [integral_sub hf (integrable_const _), integral_const, smul_eq_mul,
    probReal_univ, one_mul, sub_self]

/-- Idempotence of the mean-zero projection on any probability measure `μ`. -/
theorem meanZeroProj_comp_meanZeroProj (μ : Measure E) [IsProbabilityMeasure μ] (f : E → ℝ) :
    meanZeroProj μ (meanZeroProj μ f) = meanZeroProj μ f := by
  ext x; simp only [meanZeroProj_apply]
  by_cases hf : Integrable f μ
  · rw [show (∫ y, (f y - ∫ z, f z ∂μ) ∂μ) = ∫ y, meanZeroProj μ f y ∂μ from rfl,
      integral_meanZeroProj_eq_zero hf, sub_zero]
  · have hnot : ¬ Integrable (fun y ↦ f y - ∫ z, f z ∂μ) μ := fun hsub ↦
      hf ((hsub.add (integrable_const (∫ z, f z ∂μ))).congr
        (ae_of_all _ fun y ↦ sub_add_cancel (f y) _))
    rw [integral_undef hnot, sub_zero]

/-- Mean-zero projection annihilates constant functions on probability measures. -/
theorem meanZeroProj_const (μ : Measure E) [IsProbabilityMeasure μ] (c : ℝ) :
    meanZeroProj μ (fun _ : E ↦ c) = 0 := by ext x; simp [meanZeroProj_apply]

/-- Additivity of `meanZeroProj` on `μ`-integrable functions. -/
theorem meanZeroProj_add {μ : Measure E} {f g : E → ℝ} (hf : Integrable f μ)
    (hg : Integrable g μ) (x : E) :
    meanZeroProj μ (fun y ↦ f y + g y) x = meanZeroProj μ f x + meanZeroProj μ g x := by
  simp only [meanZeroProj_apply, integral_add hf hg]; ring

/-- Scalar homogeneity of `meanZeroProj`. -/
theorem meanZeroProj_const_mul (μ : Measure E) (c : ℝ) (f : E → ℝ) (x : E) :
    meanZeroProj μ (fun y ↦ c * f y) x = c * meanZeroProj μ f x := by
  simp only [meanZeroProj_apply, integral_const_mul]; ring

/-- Boundedness of the mean-zero projection on $B_V^\infty$: whenever `1 ≤ V`, `μ` is a
measure with `Integrable V μ`, and `f ∈ B_V^\infty`, we have `meanZeroProj μ f ∈ B_V^\infty` and
`‖meanZeroProj μ f‖_V ≤ (1 + ∫ V dμ) * ‖f‖_V`. -/
theorem inWeightedSupSpace_and_weightedSupNorm_meanZeroProj_le {V f : E → ℝ} {μ : Measure E}
    (hf : InWeightedSupSpace V f) (hV1 : ∀ x, 1 ≤ V x) (hVμ : Integrable V μ) :
    InWeightedSupSpace V (meanZeroProj μ f) ∧
      weightedSupNorm V (meanZeroProj μ f) ≤ (1 + ∫ y, V y ∂μ) * weightedSupNorm V f := by
  have hVpos : ∀ x, 0 < V x := fun x ↦ lt_of_lt_of_le zero_lt_one (hV1 x)
  have hint_nn : 0 ≤ ∫ y, V y ∂μ := integral_nonneg fun x ↦ (hVpos x).le
  have hM0 : 0 ≤ weightedSupNorm V f := weightedSupNorm_nonneg V f fun x ↦ (hVpos x).le
  obtain ⟨C, _, hb⟩ := hf.bdd
  have hf_int : Integrable f μ :=
    (hVμ.const_mul C).mono' hf.measurable.aestronglyMeasurable (ae_of_all _ hb)
  have hint_abs : |∫ y, f y ∂μ| ≤ weightedSupNorm V f * ∫ y, V y ∂μ :=
    abs_integral_le_integral_abs.trans <|
      (integral_mono hf_int.norm (hVμ.const_mul _)
        (abs_le_weightedSupNorm_mul hVpos hf.bdd)).trans_eq (integral_const_mul _ _)
  have hpt : ∀ x : E, |meanZeroProj μ f x| ≤ ((1 + ∫ y, V y ∂μ) * weightedSupNorm V f) * V x :=
    fun x ↦ (abs_sub _ _).trans <| by
      linarith [abs_le_weightedSupNorm_mul hVpos hf.bdd x,
        mul_le_mul_of_nonneg_left (hV1 x) (mul_nonneg hM0 hint_nn)]
  have hin : InWeightedSupSpace V (meanZeroProj μ f) :=
    ⟨hf.measurable.sub measurable_const, _, by positivity, hpt⟩
  exact ⟨hin, (weightedSupNorm_le_iff hVpos (by positivity) hin.bdd).mpr hpt⟩

end MeanZeroProjection

/-! ### 3. Euclidean Calculus, Multi-Index Partials, $C_\ell^m$, and $\mathscr{S}$ -/

section EuclideanCalculus

variable {d : ℕ}

/-- Scalar homogeneity of `eucPartial`. -/
theorem eucPartial_const_mul (i : Fin d) (c : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : eucPartial i (fun y ↦ c * f y) x = c * eucPartial i f x := by
  rw [eucPartial_apply, eucPartial_apply, show (fun y ↦ c * f y) = c • f from rfl,
    fderiv_const_smul_field c]; simp

/-- Negation rule for `eucPartial`. -/
theorem eucPartial_neg (i : Fin d) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : eucPartial i (fun y ↦ -f y) x = -eucPartial i f x := by
  simpa only [neg_one_mul] using eucPartial_const_mul i (-1) f x

/-- Subtraction rule for `eucPartial` at points of differentiability. -/
theorem eucPartial_sub (i : Fin d) {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    eucPartial i (fun y ↦ f y - g y) x = eucPartial i f x - eucPartial i g x := by
  rw [show (fun y ↦ f y - g y) = fun y ↦ f y + -g y from rfl,
    eucPartial_add i hf (v := fun y ↦ -g y) hg.neg, eucPartial_neg, sub_eq_add_neg]

/-- Right constant-shift invariance of `eucPartial`. -/
theorem eucPartial_add_const (i : Fin d) (f : EuclideanSpace ℝ (Fin d) → ℝ) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : eucPartial i (fun y ↦ f y + c) x = eucPartial i f x := by
  rw [eucPartial_apply, eucPartial_apply, fderiv_add_const]

/-- Left constant-shift invariance of `eucPartial`. -/
theorem eucPartial_const_add (i : Fin d) (c : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : eucPartial i (fun y ↦ c + f y) x = eucPartial i f x := by
  rw [eucPartial_apply, eucPartial_apply, fderiv_const_add]

/-- Right constant-subtraction invariance of `eucPartial`. -/
theorem eucPartial_sub_const (i : Fin d) (f : EuclideanSpace ℝ (Fin d) → ℝ) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : eucPartial i (fun y ↦ f y - c) x = eucPartial i f x := by
  rw [eucPartial_apply, eucPartial_apply, fderiv_sub_const]

/-- Left constant-subtraction rule for `eucPartial`. -/
theorem eucPartial_const_sub (i : Fin d) (c : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : eucPartial i (fun y ↦ c - f y) x = -eucPartial i f x := by
  simpa only [sub_eq_add_neg, eucPartial_neg] using eucPartial_const_add i c (fun y ↦ -f y) x

/-- Additivity of `eucGrad` at points of differentiability. -/
theorem eucGrad_add {f g : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    eucGrad (fun y ↦ f y + g y) x = eucGrad f x + eucGrad g x := by
  ext i; rw [eucGrad_coord, PiLp.add_apply, eucGrad_coord, eucGrad_coord, eucPartial_add i hf hg]

/-- Scalar homogeneity of `eucGrad`. -/
theorem eucGrad_const_mul (c : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : eucGrad (fun y ↦ c * f y) x = c • eucGrad f x := by
  ext i; rw [eucGrad_coord, PiLp.smul_apply, smul_eq_mul, eucGrad_coord, eucPartial_const_mul]

/-- Negation rule for `eucGrad`. -/
theorem eucGrad_neg (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    eucGrad (fun y ↦ -f y) x = -eucGrad f x := by
  simpa only [neg_one_mul, neg_one_smul] using eucGrad_const_mul (-1) f x

/-- Subtraction rule for `eucGrad` at points of differentiability. -/
theorem eucGrad_sub {f g : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    eucGrad (fun y ↦ f y - g y) x = eucGrad f x - eucGrad g x := by
  ext i; rw [eucGrad_coord, PiLp.sub_apply, eucGrad_coord, eucGrad_coord, eucPartial_sub i hf hg]

/-- Right constant-shift invariance of `eucGrad`. -/
theorem eucGrad_add_const (f : EuclideanSpace ℝ (Fin d) → ℝ) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : eucGrad (fun y ↦ f y + c) x = eucGrad f x := by
  ext i; rw [eucGrad_coord, eucGrad_coord, eucPartial_add_const]

/-- Left constant-shift invariance of `eucGrad`. -/
theorem eucGrad_const_add (c : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : eucGrad (fun y ↦ c + f y) x = eucGrad f x := by
  ext i; rw [eucGrad_coord, eucGrad_coord, eucPartial_const_add]

/-- Right constant-subtraction invariance of `eucGrad`. -/
theorem eucGrad_sub_const (f : EuclideanSpace ℝ (Fin d) → ℝ) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : eucGrad (fun y ↦ f y - c) x = eucGrad f x := by
  ext i; rw [eucGrad_coord, eucGrad_coord, eucPartial_sub_const]

/-- Left constant-subtraction rule for `eucGrad`. -/
theorem eucGrad_const_sub (c : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : eucGrad (fun y ↦ c - f y) x = -eucGrad f x := by
  simpa only [sub_eq_add_neg, eucGrad_neg] using eucGrad_const_add c (fun y ↦ -f y) x

private lemma eucLaplacian_congr_eucPartial {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (h : ∀ i, eucPartial i f = eucPartial i g) (x : EuclideanSpace ℝ (Fin d)) :
    eucLaplacian f x = eucLaplacian g x := by
  simp only [eucLaplacian_apply, eucHessian_apply, h]

/-- Additivity of `eucLaplacian` for $C^2$ functions. -/
theorem eucLaplacian_add {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (x : EuclideanSpace ℝ (Fin d)) :
    eucLaplacian (fun y ↦ f y + g y) x = eucLaplacian f x + eucLaplacian g x := by
  rw [eucLaplacian_apply, eucLaplacian_apply, eucLaplacian_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hpi : eucPartial i (fun y ↦ f y + g y) = fun y ↦ eucPartial i f y + eucPartial i g y :=
    funext fun y ↦ eucPartial_add i (hf.differentiable (by norm_num)).differentiableAt
      (hg.differentiable (by norm_num)).differentiableAt
  rw [eucHessian_apply, eucHessian_apply, eucHessian_apply, hpi]
  exact eucPartial_add i
    ((contDiff_one_eucPartial hf i).differentiable one_ne_zero).differentiableAt
    ((contDiff_one_eucPartial hg i).differentiable one_ne_zero).differentiableAt

/-- Scalar homogeneity of `eucLaplacian`. -/
theorem eucLaplacian_const_mul (c : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : eucLaplacian (fun y ↦ c * f y) x = c * eucLaplacian f x := by
  rw [eucLaplacian_apply, eucLaplacian_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [eucHessian_apply, eucHessian_apply, funext (eucPartial_const_mul i c f),
      eucPartial_const_mul]

/-- Negation rule for `eucLaplacian`. -/
theorem eucLaplacian_neg (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    eucLaplacian (fun y ↦ -f y) x = -eucLaplacian f x := by
  simpa only [neg_one_mul] using eucLaplacian_const_mul (-1) f x

/-- Subtraction rule for `eucLaplacian` for $C^2$ functions. -/
theorem eucLaplacian_sub {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (x : EuclideanSpace ℝ (Fin d)) :
    eucLaplacian (fun y ↦ f y - g y) x = eucLaplacian f x - eucLaplacian g x := by
  simpa only [sub_eq_add_neg, eucLaplacian_neg] using eucLaplacian_add hf hg.neg x

/-- Right constant-shift invariance of `eucLaplacian`. -/
theorem eucLaplacian_add_const (f : EuclideanSpace ℝ (Fin d) → ℝ) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : eucLaplacian (fun y ↦ f y + c) x = eucLaplacian f x :=
  eucLaplacian_congr_eucPartial (fun i ↦ funext (eucPartial_add_const i f c)) x

/-- Left constant-shift invariance of `eucLaplacian`. -/
theorem eucLaplacian_const_add (c : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : eucLaplacian (fun y ↦ c + f y) x = eucLaplacian f x :=
  eucLaplacian_congr_eucPartial (fun i ↦ funext (eucPartial_const_add i c f)) x

/-- Right constant-subtraction invariance of `eucLaplacian`. -/
theorem eucLaplacian_sub_const (f : EuclideanSpace ℝ (Fin d) → ℝ) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : eucLaplacian (fun y ↦ f y - c) x = eucLaplacian f x :=
  eucLaplacian_congr_eucPartial (fun i ↦ funext (eucPartial_sub_const i f c)) x

/-- Left constant-subtraction rule for `eucLaplacian`. -/
theorem eucLaplacian_const_sub (c : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : eucLaplacian (fun y ↦ c - f y) x = -eucLaplacian f x := by
  simpa only [sub_eq_add_neg, eucLaplacian_neg] using eucLaplacian_const_add c (fun y ↦ -f y) x

end EuclideanCalculus

section MultiIndexPartials

variable {d : ℕ}

private def foldMulti (l : List (Fin d)) (k : Fin d → ℕ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) : EuclideanSpace ℝ (Fin d) → ℝ :=
  List.foldr (fun i g ↦ (eucPartial i)^[k i] g) f l

private lemma foldMulti_cons (a : Fin d) (t : List (Fin d)) (k : Fin d → ℕ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    foldMulti (a :: t) k f = (eucPartial a)^[k a] (foldMulti t k f) := rfl

private lemma finRange_toFinset : (List.finRange d).toFinset = Finset.univ := by ext i; simp

private lemma foldMulti_congr (l : List (Fin d)) {k₁ k₂ : Fin d → ℕ}
    (hk : ∀ i ∈ l, k₁ i = k₂ i) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    foldMulti l k₁ f = foldMulti l k₂ f := by
  induction l with
  | nil => rfl
  | cons a t ih => rw [foldMulti_cons, foldMulti_cons, hk a List.mem_cons_self,
      ih fun i hi ↦ hk i (List.mem_cons_of_mem a hi)]

private lemma foldMulti_eq_self_of_zero (l : List (Fin d)) {k : Fin d → ℕ}
    (hk : ∀ i ∈ l, k i = 0) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    foldMulti l k f = f := by
  induction l with
  | nil => rfl
  | cons a t ih => rw [foldMulti_cons, hk a List.mem_cons_self, Function.iterate_zero_apply,
      ih fun i hi ↦ hk i (List.mem_cons_of_mem a hi)]

private lemma foldMulti_single (l : List (Fin d)) (hl : l.Nodup) (i : Fin d) (hi : i ∈ l)
    (m : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    foldMulti l (Pi.single i m : Fin d → ℕ) f = (eucPartial i)^[m] f := by
  induction l with
  | nil => cases hi
  | cons a t ih =>
    rw [List.nodup_cons] at hl; rw [foldMulti_cons]
    by_cases hai : a = i
    · subst hai; rw [Pi.single_eq_same, foldMulti_eq_self_of_zero t
        (fun j hj ↦ by rw [Pi.single_eq_of_ne (by rintro rfl; exact hl.1 hj)]) f]
    · rw [Pi.single_eq_of_ne hai, Function.iterate_zero_apply,
        ih hl.2 ((List.mem_cons.mp hi).resolve_left (Ne.symm hai))]

/-- Multi-index coordinate partial derivative $\partial^k f$ on `EuclideanSpace ℝ (Fin d)`,
defined by composing the coordinate partial operators `eucPartial i` iterated `k i` times. -/
def eucMultiPartial (k : Fin d → ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    EuclideanSpace ℝ (Fin d) → ℝ :=
  List.foldr (fun i g ↦ (eucPartial i)^[k i] g) f (List.finRange d)

/-- Definitional unfolding of `ProbabilityTheory.eucMultiPartial`. -/
theorem eucMultiPartial_def (k : Fin d → ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    eucMultiPartial k f =
      List.foldr (fun i g ↦ (eucPartial i)^[k i] g) f (List.finRange d) := by rfl

/-- Zero multi-index leaves a function unchanged under `eucMultiPartial`. -/
@[simp, grind =]
theorem eucMultiPartial_zero (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    eucMultiPartial (0 : Fin d → ℕ) f x = f x := by
  rw [eucMultiPartial_def]
  exact congrFun (foldMulti_eq_self_of_zero (List.finRange d) (fun _ _ ↦ rfl) f) x

/-- Function-level zero multi-index identity for `eucMultiPartial`. -/
theorem eucMultiPartial_zero_eq (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    eucMultiPartial (0 : Fin d → ℕ) f = f := funext fun x ↦ eucMultiPartial_zero f x

/-- Unit multi-index `Pi.single i 1` recovers `eucPartial i`. -/
theorem eucMultiPartial_single (i : Fin d) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    eucMultiPartial (Pi.single i 1) f = eucPartial i f := by
  rw [eucMultiPartial_def]
  exact (foldMulti_single (List.finRange d) (List.nodup_finRange d) i
    (List.mem_finRange i) 1 f).trans (congrFun (Function.iterate_one (eucPartial i)) f)

private lemma eucPartial_eucPartial_eq_sndFDeriv {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ 2 f) (x : EuclideanSpace ℝ (Fin d)) (r s : Fin d) :
    eucPartial r (eucPartial s f) x =
      fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single r 1) (EuclideanSpace.single s 1) := by
  have hfd := (((hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero) x).hasFDerivAt
    |>.clm_apply (hasFDerivAt_const (EuclideanSpace.single s (1 : ℝ)) x)
  rw [eucPartial_apply, show eucPartial s f = fun y ↦ fderiv ℝ f y (EuclideanSpace.single s 1)
    from funext (eucPartial_apply s f), hfd.fderiv]; simp

/-- **Schwarz symmetry** of second coordinate partial derivatives for $C^2$ functions on
`EuclideanSpace ℝ (Fin d)`. -/
theorem eucPartial_comm (i j : Fin d) {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ 2 f)
    (x : EuclideanSpace ℝ (Fin d)) :
    eucPartial i (eucPartial j f) x = eucPartial j (eucPartial i f) x := by
  have hsymm : IsSymmSndFDerivAt ℝ f x := (hf.contDiffAt (x := x)).isSymmSndFDerivAt (by simp)
  rw [eucPartial_eucPartial_eq_sndFDeriv hf x i j,
    eucPartial_eucPartial_eq_sndFDeriv hf x j i, hsymm.eq]

/-- Function-level Schwarz symmetry for $C^2$ functions. -/
theorem eucPartial_comm_fun (i j : Fin d) {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ 2 f) :
    eucPartial i (eucPartial j f) = eucPartial j (eucPartial i f) :=
  funext fun x ↦ eucPartial_comm i j hf x

/-- Differentiation regularity step: `ContDiff ℝ (n + 1 : ℕ) f` implies
`ContDiff ℝ n (eucPartial i f)`. -/
theorem contDiff_eucPartial {n : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ (n + 1 : ℕ) f) (i : Fin d) : ContDiff ℝ n (eucPartial i f) := by
  rw [show eucPartial i f = fun x ↦ fderiv ℝ f x (EuclideanSpace.single i 1) from
    funext (eucPartial_apply i f)]
  exact (hf.fderiv_right (by exact_mod_cast le_rfl)).clm_apply contDiff_const

/-- Smoothness preservation of `eucPartial`: `ContDiff ℝ ∞ f` implies
`ContDiff ℝ ∞ (eucPartial i f)`. -/
theorem contDiff_eucPartial_infty {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ ∞ f)
    (i : Fin d) : ContDiff ℝ ∞ (eucPartial i f) := by
  rw [show eucPartial i f = fun x ↦ fderiv ℝ f x (EuclideanSpace.single i 1) from
    funext (eucPartial_apply i f)]
  exact (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

private lemma contDiff_iterate_eucPartial (i : Fin d) (r m : ℕ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ (r + m : ℕ) f) :
    ContDiff ℝ m ((eucPartial i)^[r] f) := by
  induction r generalizing f with
  | zero => simpa using hf
  | succ r ih => rw [Function.iterate_succ_apply]; exact ih (contDiff_eucPartial
      (by simpa only [Nat.cast_add, add_assoc, Nat.add_comm 1 m] using hf) i)

private lemma contDiff_iterate_eucPartial_infty (i : Fin d) (r : ℕ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ ((eucPartial i)^[r] f) := by
  induction r generalizing f with
  | zero => simpa using hf
  | succ r ih => rw [Function.iterate_succ_apply]; exact ih (contDiff_eucPartial_infty hf i)

private lemma contDiff_foldMulti (l : List (Fin d)) (hl : l.Nodup) (k : Fin d → ℕ) (m : ℕ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ ((∑ j ∈ l.toFinset, k j) + m : ℕ) f) :
    ContDiff ℝ m (foldMulti l k f) := by
  induction l generalizing m with
  | nil => simpa [foldMulti] using hf
  | cons a t ih =>
    rw [List.nodup_cons] at hl
    rw [List.toFinset_cons, Finset.sum_insert (by simpa [List.mem_toFinset] using hl.1)] at hf
    rw [foldMulti_cons]
    exact contDiff_iterate_eucPartial a (k a) m
      (ih hl.2 (k a + m) (by simpa only [add_assoc, add_left_comm] using hf))

/-- Multi-index regularity: `ContDiff ℝ (∑ i, k i + m : ℕ) f` implies
`ContDiff ℝ m (eucMultiPartial k f)`. -/
theorem contDiff_eucMultiPartial (k : Fin d → ℕ) (m : ℕ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ (∑ i, k i + m : ℕ) f) :
    ContDiff ℝ m (eucMultiPartial k f) := by
  rw [eucMultiPartial_def]
  exact contDiff_foldMulti (List.finRange d) (List.nodup_finRange d) k m
    (by rwa [finRange_toFinset])

/-- Smoothness preservation of `eucMultiPartial`: `ContDiff ℝ ∞ f` implies
`ContDiff ℝ ∞ (eucMultiPartial k f)`. -/
theorem contDiff_eucMultiPartial_infty (k : Fin d → ℕ) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (eucMultiPartial k f) := by
  have hfin : ∀ (l : List (Fin d)) (g : EuclideanSpace ℝ (Fin d) → ℝ),
      ContDiff ℝ ∞ g → ContDiff ℝ ∞ (foldMulti l k g) := fun l g hg ↦ by
    induction l with
    | nil => exact hg
    | cons a t ih => rw [foldMulti_cons]; exact contDiff_iterate_eucPartial_infty a (k a) ih
  rw [eucMultiPartial_def]; exact hfin (List.finRange d) f hf

private lemma eucPartial_iterate_comm (a i : Fin d) (r : ℕ)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : ContDiff ℝ (r + 1 : ℕ) g) :
    (eucPartial a)^[r] (eucPartial i g) = eucPartial i ((eucPartial a)^[r] g) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      ih (hg.of_le (by exact_mod_cast Nat.le_succ (r + 1)))]
    exact eucPartial_comm_fun a i
      (contDiff_iterate_eucPartial a r 2 (by simpa only [add_assoc] using hg))

private lemma foldMulti_add_single (l : List (Fin d)) (hl : l.Nodup)
    (k : Fin d → ℕ) (i : Fin d) (hi : i ∈ l) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ ((∑ j ∈ l.toFinset, k j) + 1 : ℕ) f) :
    foldMulti l (k + Pi.single i 1) f = eucPartial i (foldMulti l k f) := by
  induction l with
  | nil => cases hi
  | cons a t ih =>
    rw [List.nodup_cons] at hl
    rw [List.toFinset_cons, Finset.sum_insert (by simpa [List.mem_toFinset] using hl.1)] at hf
    rw [foldMulti_cons, foldMulti_cons]
    by_cases hai : a = i
    · subst hai
      rw [Pi.add_apply, Pi.single_eq_same, Function.iterate_succ_apply',
        foldMulti_congr t (fun j hj ↦ by
          rw [Pi.add_apply, Pi.single_eq_of_ne (by rintro rfl; exact hl.1 hj), add_zero]) f]
    · have hf_tail := hf.of_le (Nat.cast_le.mpr (Nat.add_le_add_right (Nat.le_add_left _ (k a)) 1))
      have hcd_tail := contDiff_foldMulti t hl.2 k (k a + 1)
        (by simpa only [add_assoc, add_left_comm] using hf)
      rw [Pi.add_apply, Pi.single_eq_of_ne hai, add_zero,
        ih hl.2 ((List.mem_cons.mp hi).resolve_left (Ne.symm hai)) hf_tail]
      exact eucPartial_iterate_comm a i (k a) hcd_tail

private lemma foldMulti_eucPartial (l : List (Fin d)) (hl : l.Nodup)
    (k : Fin d → ℕ) (i : Fin d) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ ((∑ j ∈ l.toFinset, k j) + 1 : ℕ) f) :
    foldMulti l k (eucPartial i f) = eucPartial i (foldMulti l k f) := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    rw [List.nodup_cons] at hl
    rw [List.toFinset_cons, Finset.sum_insert (by simpa [List.mem_toFinset] using hl.1)] at hf
    rw [foldMulti_cons, foldMulti_cons,
      ih hl.2 (hf.of_le (Nat.cast_le.mpr (Nat.add_le_add_right (Nat.le_add_left _ (k a)) 1)))]
    exact eucPartial_iterate_comm a i (k a)
      (contDiff_foldMulti t hl.2 k (k a + 1) (by simpa only [add_assoc, add_left_comm] using hf))

/-- Stepping a multi-index by one in coordinate `i` composes `eucPartial i` on the outside. -/
theorem eucMultiPartial_add_single {k : Fin d → ℕ} (i : Fin d)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ (∑ j, k j + 1 : ℕ) f) :
    eucMultiPartial (k + Pi.single i 1) f = eucPartial i (eucMultiPartial k f) := by
  rw [eucMultiPartial_def, eucMultiPartial_def]
  exact foldMulti_add_single (List.finRange d) (List.nodup_finRange d) k i
    (List.mem_finRange i) (by rwa [finRange_toFinset])

/-- Commutation of `eucMultiPartial k` and `eucPartial i` under
`ContDiff ℝ (∑ j, k j + 1 : ℕ) f`. -/
theorem eucMultiPartial_eucPartial {k : Fin d → ℕ} (i : Fin d)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ (∑ j, k j + 1 : ℕ) f) :
    eucMultiPartial k (eucPartial i f) = eucPartial i (eucMultiPartial k f) := by
  rw [eucMultiPartial_def, eucMultiPartial_def]
  exact foldMulti_eucPartial (List.finRange d) (List.nodup_finRange d) k i
    (by rwa [finRange_toFinset])

private lemma eucPartial_iterate_const_mul (i : Fin d) (r : ℕ) (c : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    (eucPartial i)^[r] (fun x ↦ c * f x) = fun x ↦ c * (eucPartial i)^[r] f x := by
  induction r generalizing f with
  | zero => rfl
  | succ r ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      funext (eucPartial_const_mul i c f), ih]

/-- Scalar homogeneity of `eucMultiPartial`. -/
theorem eucMultiPartial_const_mul (k : Fin d → ℕ) (c : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    eucMultiPartial k (fun x ↦ c * f x) = fun x ↦ c * eucMultiPartial k f x := by
  have hfold : ∀ l : List (Fin d),
      foldMulti l k (fun x ↦ c * f x) = fun x ↦ c * foldMulti l k f x := fun l ↦ by
    induction l with
    | nil => rfl
    | cons a t ih => simp_rw [foldMulti_cons, ih, eucPartial_iterate_const_mul]
  rw [eucMultiPartial_def, eucMultiPartial_def]; exact hfold (List.finRange d)

/-- Negation rule for `eucMultiPartial`. -/
theorem eucMultiPartial_neg (k : Fin d → ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    eucMultiPartial k (fun x ↦ -f x) = fun x ↦ -eucMultiPartial k f x := by
  simpa only [neg_one_mul] using eucMultiPartial_const_mul k (-1) f

private lemma eucPartial_fun_add (i : Fin d) {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) :
    eucPartial i (fun x ↦ f x + g x) = fun x ↦ eucPartial i f x + eucPartial i g x :=
  funext fun x ↦ eucPartial_add i ((hf.contDiffAt (x := x)).differentiableAt one_ne_zero)
    ((hg.contDiffAt (x := x)).differentiableAt one_ne_zero)

private lemma eucPartial_iterate_add (i : Fin d) (r : ℕ) {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ r f) (hg : ContDiff ℝ r g) :
    (eucPartial i)^[r] (fun x ↦ f x + g x) =
      fun x ↦ (eucPartial i)^[r] f x + (eucPartial i)^[r] g x := by
  induction r generalizing f g with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply,
      eucPartial_fun_add i (hf.of_le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le r)))
        (hg.of_le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le r)))]
    exact ih (contDiff_eucPartial (by simpa only [Nat.add_comm 1 r] using hf) i)
      (contDiff_eucPartial (by simpa only [Nat.add_comm 1 r] using hg) i)

/-- Additivity of `eucMultiPartial` on $C^{|k|}$ functions. -/
theorem eucMultiPartial_add (k : Fin d → ℕ) {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ (∑ i, k i : ℕ) f) (hg : ContDiff ℝ (∑ i, k i : ℕ) g) :
    eucMultiPartial k (fun x ↦ f x + g x) =
      fun x ↦ eucMultiPartial k f x + eucMultiPartial k g x := by
  have hfold : ∀ (l : List (Fin d)), l.Nodup → ContDiff ℝ (∑ i ∈ l.toFinset, k i : ℕ) f →
      ContDiff ℝ (∑ i ∈ l.toFinset, k i : ℕ) g →
      foldMulti l k (fun x ↦ f x + g x) = fun x ↦ foldMulti l k f x + foldMulti l k g x := by
    intro l hl hfl hgl; induction l with
    | nil => rfl
    | cons a t ih =>
      rw [List.nodup_cons] at hl
      rw [List.toFinset_cons,
        Finset.sum_insert (by simpa [List.mem_toFinset] using hl.1)] at hfl hgl
      have hle : ∑ j ∈ t.toFinset, k j ≤ k a + ∑ j ∈ t.toFinset, k j := Nat.le_add_left _ _
      simp_rw [foldMulti_cons]
      rw [ih hl.2 (hfl.of_le (Nat.cast_le.mpr hle)) (hgl.of_le (Nat.cast_le.mpr hle)),
        eucPartial_iterate_add a (k a)
          (contDiff_foldMulti t hl.2 k (k a) (by simpa only [add_comm] using hfl))
          (contDiff_foldMulti t hl.2 k (k a) (by simpa only [add_comm] using hgl))]
  rw [eucMultiPartial_def, eucMultiPartial_def, eucMultiPartial_def]
  exact hfold (List.finRange d) (List.nodup_finRange d)
    (by rwa [finRange_toFinset]) (by rwa [finRange_toFinset])

/-- Subtraction rule for `eucMultiPartial` on $C^{|k|}$ functions. -/
theorem eucMultiPartial_sub (k : Fin d → ℕ) {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ (∑ i, k i : ℕ) f) (hg : ContDiff ℝ (∑ i, k i : ℕ) g) :
    eucMultiPartial k (fun x ↦ f x - g x) =
      fun x ↦ eucMultiPartial k f x - eucMultiPartial k g x := by
  simpa only [sub_eq_add_neg, eucMultiPartial_neg] using eucMultiPartial_add k hf hg.neg

private lemma eucPartial_iterate_zero (a : Fin d) (r : ℕ) :
    (eucPartial a)^[r] (fun _ : EuclideanSpace ℝ (Fin d) ↦ (0 : ℝ)) = fun _ ↦ 0 := by
  induction r with
  | zero => rfl
  | succ r ih => rw [Function.iterate_succ_apply', ih]; ext x; simp [eucPartial_apply]

/-- Any nonzero multi-index annihilates constant functions under `eucMultiPartial`. -/
theorem eucMultiPartial_const {k : Fin d → ℕ} (hk : k ≠ 0) (c : ℝ) :
    eucMultiPartial k (fun _ : EuclideanSpace ℝ (Fin d) ↦ c) = fun _ ↦ 0 := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hk
  have hfold : ∀ l : List (Fin d), (∃ i ∈ l, k i ≠ 0) →
      foldMulti l k (fun _ ↦ c) = fun _ ↦ 0 := fun l hl ↦ by
    induction l with
    | nil => rcases hl with ⟨_, hmem, _⟩; cases hmem
    | cons a t ih =>
      rw [foldMulti_cons]
      by_cases ht : ∃ i ∈ t, k i ≠ 0
      · rw [ih ht]; exact eucPartial_iterate_zero a (k a)
      · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by
          rcases hl with ⟨i, hi, hki⟩
          exact (List.mem_cons.mp hi).elim (· ▸ hki) fun hit ↦ False.elim (ht ⟨i, hit, hki⟩))
        rw [foldMulti_eq_self_of_zero t (fun i hit ↦ by_contra fun hne ↦ ht ⟨i, hit, hne⟩),
          hm, Function.iterate_succ_apply, show eucPartial a (fun _ ↦ c) = fun _ ↦ 0 from by
            ext x; simp [eucPartial_apply]]
        exact eucPartial_iterate_zero a m
  rw [eucMultiPartial_def]; exact hfold (List.finRange d) ⟨i₀, List.mem_finRange i₀, hi₀⟩

end MultiIndexPartials

section PolyDerivSpace

variable {d : ℕ}

private lemma finite_multiIndex_sum_le (d m : ℕ) :
    Set.Finite {k : Fin d → ℕ | ∑ i, k i ≤ m} :=
  (Set.Finite.pi' fun _ ↦ Set.finite_Iic m).subset fun k hk i ↦
    (Finset.single_le_sum (fun j _ ↦ Nat.zero_le (k j)) (Finset.mem_univ i)).trans hk

/-- Weighted $C_\ell^m(\mathbb{R}^d)$ space: `f` is $C^m$ and every multi-index derivative of
total order $\sum_i k_i \le m$ belongs to $B_{W_\ell}^\infty$. -/
def InPolyDerivSpace (m ℓ : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ContDiff ℝ m f ∧ ∀ k : Fin d → ℕ, ∑ i, k i ≤ m →
    InWeightedSupSpace (polyLyapunovWeight ℓ) (eucMultiPartial k f)

/-- Definitional unfolding of `ProbabilityTheory.InPolyDerivSpace`. -/
theorem inPolyDerivSpace_def (m ℓ : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    InPolyDerivSpace m ℓ f = (ContDiff ℝ m f ∧ ∀ k : Fin d → ℕ, ∑ i, k i ≤ m →
      InWeightedSupSpace (polyLyapunovWeight ℓ) (eucMultiPartial k f)) := by rfl

/-- Characterization of `ProbabilityTheory.InPolyDerivSpace`. -/
@[simp, grind =]
theorem inPolyDerivSpace_iff (m ℓ : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    InPolyDerivSpace m ℓ f ↔ ContDiff ℝ m f ∧ ∀ k : Fin d → ℕ, ∑ i, k i ≤ m →
      InWeightedSupSpace (polyLyapunovWeight ℓ) (eucMultiPartial k f) := by
  rw [inPolyDerivSpace_def]

/-- Weighted Sobolev/Fréchet seminorm $\|f\|_{m, \ell} = \sup_{\sum_i k_i \le m}
\|\partial^k f\|_{W_\ell}$ on $C_\ell^m(\mathbb{R}^d)$. -/
def polyDerivNorm (m ℓ : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  sSup {r : ℝ | ∃ k : Fin d → ℕ, ∑ i, k i ≤ m ∧
    r = weightedSupNorm (polyLyapunovWeight ℓ) (eucMultiPartial k f)}

/-- Definitional unfolding of `ProbabilityTheory.polyDerivNorm`. -/
theorem polyDerivNorm_def (m ℓ : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    polyDerivNorm m ℓ f = sSup {r : ℝ | ∃ k : Fin d → ℕ, ∑ i, k i ≤ m ∧
      r = weightedSupNorm (polyLyapunovWeight ℓ) (eucMultiPartial k f)} := by rfl

private lemma bddAbove_polyDerivNorm_set (m ℓ : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    BddAbove {r : ℝ | ∃ k : Fin d → ℕ, ∑ i, k i ≤ m ∧
      r = weightedSupNorm (polyLyapunovWeight ℓ) (eucMultiPartial k f)} := by
  have heq : {r : ℝ | ∃ k : Fin d → ℕ, ∑ i, k i ≤ m ∧
      r = weightedSupNorm (polyLyapunovWeight ℓ) (eucMultiPartial k f)} =
      (fun k : Fin d → ℕ ↦ weightedSupNorm (polyLyapunovWeight ℓ) (eucMultiPartial k f)) ''
        {k : Fin d → ℕ | ∑ i, k i ≤ m} := by ext r; simp [eq_comm]
  rw [heq]; exact ((finite_multiIndex_sum_le d m).image _).bddAbove

/-- Nonnegativity of `ProbabilityTheory.polyDerivNorm`. -/
theorem polyDerivNorm_nonneg (m ℓ : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    0 ≤ polyDerivNorm m ℓ f :=
  Real.sSup_nonneg fun _ ⟨_, _, hr⟩ ↦
    hr ▸ weightedSupNorm_nonneg (polyLyapunovWeight ℓ) _ (polyLyapunovWeight_nonneg ℓ)

/-- Domination of each multi-index weighted supremum norm by `polyDerivNorm m ℓ f`. -/
theorem weightedSupNorm_eucMultiPartial_le_polyDerivNorm {m ℓ : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → ℝ) {k : Fin d → ℕ} (hk : ∑ i, k i ≤ m) :
    weightedSupNorm (polyLyapunovWeight ℓ) (eucMultiPartial k f) ≤ polyDerivNorm m ℓ f :=
  le_csSup (bddAbove_polyDerivNorm_set m ℓ f) ⟨k, hk, rfl⟩

/-- Universal upper-bound characterization of `polyDerivNorm m ℓ f ≤ C` for `C ≥ 0`. -/
theorem polyDerivNorm_le_iff {m ℓ : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} {C : ℝ} (hC : 0 ≤ C) :
    polyDerivNorm m ℓ f ≤ C ↔ ∀ k : Fin d → ℕ, ∑ i, k i ≤ m →
      weightedSupNorm (polyLyapunovWeight ℓ) (eucMultiPartial k f) ≤ C :=
  ⟨fun h _ hk ↦ (weightedSupNorm_eucMultiPartial_le_polyDerivNorm f hk).trans h,
   fun hall ↦ Real.sSup_le (fun _ ⟨k, hk, hr⟩ ↦ hr ▸ hall k hk) hC⟩

/-- Closure of `InPolyDerivSpace m ℓ` under addition. -/
theorem inPolyDerivSpace_add {m ℓ : ℕ} {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : InPolyDerivSpace m ℓ f) (hg : InPolyDerivSpace m ℓ g) :
    InPolyDerivSpace m ℓ (fun x ↦ f x + g x) := by
  refine ⟨hf.1.add hg.1, fun k hk ↦ ?_⟩
  rw [eucMultiPartial_add k (hf.1.of_le (by exact_mod_cast hk)) (hg.1.of_le (by exact_mod_cast hk))]
  exact (hf.2 k hk).add (hg.2 k hk)

/-- Closure of `InPolyDerivSpace m ℓ` under scalar multiplication. -/
theorem inPolyDerivSpace_const_mul {m ℓ : ℕ} (c : ℝ) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : InPolyDerivSpace m ℓ f) : InPolyDerivSpace m ℓ (fun x ↦ c * f x) :=
  ⟨contDiff_const.mul hf.1, fun k hk ↦ by
    rw [eucMultiPartial_const_mul]; exact (hf.2 k hk).const_mul c⟩

/-- Closure of `InPolyDerivSpace m ℓ` under negation. -/
theorem inPolyDerivSpace_neg {m ℓ : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : InPolyDerivSpace m ℓ f) : InPolyDerivSpace m ℓ (fun x ↦ -f x) := by
  simpa only [neg_one_mul] using inPolyDerivSpace_const_mul (-1) hf

/-- Closure of `InPolyDerivSpace m ℓ` under subtraction. -/
theorem inPolyDerivSpace_sub {m ℓ : ℕ} {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : InPolyDerivSpace m ℓ f) (hg : InPolyDerivSpace m ℓ g) :
    InPolyDerivSpace m ℓ (fun x ↦ f x - g x) := by
  simpa only [sub_eq_add_neg] using inPolyDerivSpace_add hf (inPolyDerivSpace_neg hg)

/-- Constant functions belong to `InPolyDerivSpace m ℓ`. -/
theorem inPolyDerivSpace_const (m ℓ : ℕ) (c : ℝ) :
    InPolyDerivSpace m ℓ (fun _ : EuclideanSpace ℝ (Fin d) ↦ c) := by
  refine ⟨contDiff_const, fun k _ ↦ ?_⟩
  by_cases hk0 : k = 0
  · subst hk0; rw [eucMultiPartial_zero_eq]
    exact inWeightedSupSpace_const ⟨1, zero_le_one, fun x ↦ by
      simpa only [one_mul] using polyLyapunovWeight_ge_one ℓ x⟩ c
  · rw [eucMultiPartial_const hk0 c]; exact inWeightedSupSpace_zero (polyLyapunovWeight ℓ)

/-- Coordinate differentiation maps $C_\ell^{m+1}$ into $C_\ell^m$. -/
theorem inPolyDerivSpace_eucPartial {m ℓ : ℕ} (i : Fin d)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : InPolyDerivSpace (m + 1) ℓ f) :
    InPolyDerivSpace m ℓ (eucPartial i f) := by
  refine ⟨contDiff_eucPartial hf.1 i, fun k hk ↦ ?_⟩
  have hfk : ContDiff ℝ (∑ j, k j + 1 : ℕ) f :=
    hf.1.of_le (Nat.cast_le.mpr (Nat.add_le_add_right hk 1))
  rw [eucMultiPartial_eucPartial i hfk, ← eucMultiPartial_add_single i hfk]
  exact hf.2 (k + Pi.single i 1)
    (by simpa [Finset.sum_add_distrib] using Nat.add_le_add_right hk 1)

end PolyDerivSpace

section SchwartzPolyGrowth

variable {d : ℕ}

/-- Smooth polynomial-growth observable class $\mathscr{S}(\mathbb{R}^d)$: $f \in C^\infty$ and
every multi-index derivative $\partial^k f$ grows at most polynomially. -/
def IsPolyGrowthSmooth (f : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ContDiff ℝ ∞ f ∧
    ∀ k : Fin d → ℕ, ∃ n : ℕ, InWeightedSupSpace (polyLyapunovWeight n) (eucMultiPartial k f)

/-- Definitional unfolding of `ProbabilityTheory.IsPolyGrowthSmooth`. -/
theorem isPolyGrowthSmooth_def (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsPolyGrowthSmooth f = (ContDiff ℝ ∞ f ∧ ∀ k : Fin d → ℕ, ∃ n : ℕ,
      InWeightedSupSpace (polyLyapunovWeight n) (eucMultiPartial k f)) := by rfl

/-- Characterization of `ProbabilityTheory.IsPolyGrowthSmooth`. -/
@[simp, grind =]
theorem isPolyGrowthSmooth_iff (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsPolyGrowthSmooth f ↔ ContDiff ℝ ∞ f ∧ ∀ k : Fin d → ℕ, ∃ n : ℕ,
      InWeightedSupSpace (polyLyapunovWeight n) (eucMultiPartial k f) := by
  rw [isPolyGrowthSmooth_def]

/-- Smoothness projection $f \in C^\infty(\mathbb{R}^d)$ for `IsPolyGrowthSmooth`. -/
theorem IsPolyGrowthSmooth.contDiff {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsPolyGrowthSmooth f) : ContDiff ℝ ∞ f := hf.1

/-- Zero-order polynomial growth projection for `IsPolyGrowthSmooth`. -/
theorem IsPolyGrowthSmooth.hasPolynomialGrowth {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsPolyGrowthSmooth f) : HasPolynomialGrowth f := by
  obtain ⟨n, hn⟩ := hf.2 0; rw [eucMultiPartial_zero_eq] at hn
  exact ((exists_inWeightedSupSpace_polyLyapunovWeight_iff f).mp ⟨n, hn⟩).2

/-- Every function in $\mathscr{S}(\mathbb{R}^d)$ belongs to $C_\ell^m(\mathbb{R}^d)$ for any
order $m \in \mathbb{N}$ and sufficiently large polynomial degree $\ell$. -/
theorem IsPolyGrowthSmooth.toInPolyDerivSpace {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsPolyGrowthSmooth f) (m : ℕ) : ∃ ℓ : ℕ, InPolyDerivSpace m ℓ f := by
  classical
  let hfin := finite_multiIndex_sum_le d m; choose n hn using hf.2
  refine ⟨hfin.toFinset.sup n, hf.contDiff.of_le (by simp), fun k hk ↦ ?_⟩
  exact (hn k).mono_weight_mul zero_le_two fun x ↦
    polyLyapunovWeight_mono (Finset.le_sup (hfin.mem_toFinset.mpr hk)) x

private lemma euclideanSpace_eq_sum_single (v : EuclideanSpace ℝ (Fin d)) :
    v = ∑ i : Fin d, v i • EuclideanSpace.single i (1 : ℝ) := by
  ext j; simp [EuclideanSpace.single, Pi.single_apply]

private lemma opNorm_fderiv_le_sum_abs_eucPartial (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ‖fderiv ℝ f x‖ ≤ ∑ i : Fin d, |eucPartial i f x| := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    fun v ↦ ?_
  have hmap : fderiv ℝ f x v = ∑ i : Fin d, v i * eucPartial i f x := by
    conv_lhs => rw [euclideanSpace_eq_sum_single v]
    simp [map_sum, map_smul, smul_eq_mul, eucPartial_apply]
  rw [Real.norm_eq_abs, hmap, Finset.sum_mul]
  exact (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun i _ ↦ by
    rw [abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left
      (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v i) (abs_nonneg _)

private lemma opNorm_sndFDeriv_le_sum_abs_eucPartial {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ 2 f) (x : EuclideanSpace ℝ (Fin d)) :
    ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ ∑ i : Fin d, ∑ j : Fin d, |eucPartial i (eucPartial j f) x| := by
  have hcomp := eucPartial_eucPartial_eq_sndFDeriv hf x
  have hS : 0 ≤ ∑ i : Fin d, ∑ j : Fin d, |eucPartial i (eucPartial j f) x| := by positivity
  refine ContinuousLinearMap.opNorm_le_bound _ hS fun v ↦
    ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hS (norm_nonneg v)) fun w ↦ ?_
  have hmap : fderiv ℝ (fderiv ℝ f) x v w =
      ∑ i : Fin d, ∑ j : Fin d, v i * w j * eucPartial i (eucPartial j f) x := by
    conv_lhs =>
      rw [euclideanSpace_eq_sum_single v, euclideanSpace_eq_sum_single w]
      simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hcomp i j]; ring
  rw [Real.norm_eq_abs, hmap, mul_assoc, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun i _ ↦ ?_
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun j _ ↦ ?_
  rw [abs_mul, abs_mul, mul_comm _ |eucPartial i (eucPartial j f) x|]
  exact mul_le_mul_of_nonneg_left (mul_le_mul
    (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v i)
    (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le w j) (abs_nonneg _) (norm_nonneg v))
    (abs_nonneg _)

/-- Every function in $\mathscr{S}(\mathbb{R}^d)$ is an admissible observable in the sense of
`ProbabilityTheory.IsAdmissibleObservable`. -/
theorem IsPolyGrowthSmooth.toIsAdmissibleObservable {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsPolyGrowthSmooth f) : IsAdmissibleObservable f := by
  rw [isAdmissibleObservable_iff]
  have h1 : ∀ i : Fin d, HasPolynomialGrowth (eucPartial i f) := fun i ↦ by
    obtain ⟨n, hn⟩ := hf.2 (Pi.single i 1); rw [eucMultiPartial_single] at hn
    exact ((exists_inWeightedSupSpace_polyLyapunovWeight_iff _).mp ⟨n, hn⟩).2
  have h2 : ∀ i j : Fin d, HasPolynomialGrowth (eucPartial i (eucPartial j f)) := fun i j ↦ by
    obtain ⟨n, hn⟩ := hf.2 ((Pi.single j 1 : Fin d → ℕ) + Pi.single i 1)
    rw [eucMultiPartial_add_single i (hf.contDiff.of_le (by simp)), eucMultiPartial_single] at hn
    exact ((exists_inWeightedSupSpace_polyLyapunovWeight_iff _).mp ⟨n, hn⟩).2
  refine ⟨hf.contDiff, hf.hasPolynomialGrowth,
    (HasPolynomialGrowth.finsetSum Finset.univ fun i _ ↦
      (hasPolynomialGrowth_norm_iff _).mpr (h1 i)).of_le fun x ↦ by
        rw [abs_of_nonneg (norm_nonneg _)]; exact opNorm_fderiv_le_sum_abs_eucPartial f x,
    (HasPolynomialGrowth.finsetSum Finset.univ fun i _ ↦ HasPolynomialGrowth.finsetSum
      Finset.univ fun j _ ↦ (hasPolynomialGrowth_norm_iff _).mpr (h2 i j)).of_le fun x ↦ by
        rw [abs_of_nonneg (norm_nonneg _)]
        exact opNorm_sndFDeriv_le_sum_abs_eucPartial (hf.contDiff.of_le (by simp)) x⟩

/-- Constant functions belong to $\mathscr{S}(\mathbb{R}^d)$. -/
theorem isPolyGrowthSmooth_const (c : ℝ) :
    IsPolyGrowthSmooth (fun _ : EuclideanSpace ℝ (Fin d) ↦ c) := by
  refine ⟨contDiff_const, fun k ↦ ⟨0, ?_⟩⟩
  by_cases hk0 : k = 0
  · subst hk0; rw [eucMultiPartial_zero_eq]
    exact inWeightedSupSpace_const ⟨1, zero_le_one, fun x ↦ by
      simpa only [one_mul] using polyLyapunovWeight_ge_one 0 x⟩ c
  · rw [eucMultiPartial_const hk0 c]; exact inWeightedSupSpace_zero (polyLyapunovWeight 0)

/-- Closure of $\mathscr{S}(\mathbb{R}^d)$ under pointwise addition. -/
theorem IsPolyGrowthSmooth.add {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsPolyGrowthSmooth f) (hg : IsPolyGrowthSmooth g) :
    IsPolyGrowthSmooth (fun x ↦ f x + g x) := by
  refine ⟨hf.contDiff.add hg.contDiff, fun k ↦ ?_⟩
  obtain ⟨n₁, hn₁⟩ := hf.2 k; obtain ⟨n₂, hn₂⟩ := hg.2 k
  rw [eucMultiPartial_add k (hf.contDiff.of_le (by simp)) (hg.contDiff.of_le (by simp))]
  exact ⟨max n₁ n₂,
    (hn₁.mono_weight_mul zero_le_two fun x ↦ polyLyapunovWeight_mono (le_max_left n₁ n₂) x).add
      (hn₂.mono_weight_mul zero_le_two fun x ↦ polyLyapunovWeight_mono (le_max_right n₁ n₂) x)⟩

/-- Closure of $\mathscr{S}(\mathbb{R}^d)$ under scalar multiplication. -/
theorem IsPolyGrowthSmooth.const_mul (c : ℝ) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsPolyGrowthSmooth f) : IsPolyGrowthSmooth (fun x ↦ c * f x) :=
  ⟨contDiff_const.mul hf.contDiff, fun k ↦ let ⟨n, hn⟩ := hf.2 k
    ⟨n, by rw [eucMultiPartial_const_mul]; exact hn.const_mul c⟩⟩

/-- Closure of $\mathscr{S}(\mathbb{R}^d)$ under negation. -/
theorem IsPolyGrowthSmooth.neg {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsPolyGrowthSmooth f) : IsPolyGrowthSmooth (fun x ↦ -f x) := by
  simpa only [neg_one_mul] using hf.const_mul (-1)

/-- Closure of $\mathscr{S}(\mathbb{R}^d)$ under pointwise subtraction. -/
theorem IsPolyGrowthSmooth.sub {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsPolyGrowthSmooth f) (hg : IsPolyGrowthSmooth g) :
    IsPolyGrowthSmooth (fun x ↦ f x - g x) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

/-- Closure of $\mathscr{S}(\mathbb{R}^d)$ under finite sums. -/
theorem IsPolyGrowthSmooth.finsetSum {ι' : Type*} (s : Finset ι')
    {F : ι' → EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : ∀ i ∈ s, IsPolyGrowthSmooth (F i)) : IsPolyGrowthSmooth (fun x ↦ ∑ i ∈ s, F i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isPolyGrowthSmooth_const (d := d) 0
  | @insert a s ha ih =>
    simpa only [Finset.sum_insert ha] using (hF a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))

/-- Closure of $\mathscr{S}(\mathbb{R}^d)$ under coordinate partial differentiation. -/
theorem IsPolyGrowthSmooth.eucPartial {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsPolyGrowthSmooth f) (i : Fin d) :
    IsPolyGrowthSmooth (ProbabilityTheory.eucPartial i f) := by
  refine ⟨contDiff_eucPartial_infty hf.contDiff i, fun k ↦ ?_⟩
  have hfk : ContDiff ℝ (∑ j, k j + 1 : ℕ) f := hf.contDiff.of_le (by simp)
  rw [eucMultiPartial_eucPartial i hfk, ← eucMultiPartial_add_single i hfk]
  exact hf.2 (k + Pi.single i 1)

/-- Closure of $\mathscr{S}(\mathbb{R}^d)$ under arbitrary multi-index differentiation. -/
theorem IsPolyGrowthSmooth.eucMultiPartial {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsPolyGrowthSmooth f) (k : Fin d → ℕ) :
    IsPolyGrowthSmooth (ProbabilityTheory.eucMultiPartial k f) := by
  have hiter : ∀ (a : Fin d) (r : ℕ) (h : EuclideanSpace ℝ (Fin d) → ℝ), IsPolyGrowthSmooth h →
      IsPolyGrowthSmooth ((ProbabilityTheory.eucPartial a)^[r] h) := fun a r h hh ↦ by
    induction r with
    | zero => exact hh
    | succ r ihr => rw [Function.iterate_succ_apply']; exact ihr.eucPartial a
  have hfold : ∀ l : List (Fin d), IsPolyGrowthSmooth (foldMulti l k f) := fun l ↦ by
    induction l with
    | nil => exact hf
    | cons a t ih => rw [foldMulti_cons]; exact hiter a (k a) _ ih
  rw [eucMultiPartial_def]; exact hfold (List.finRange d)

private lemma inWeightedSupSpace_mul_polyLyapunovWeight {n₁ n₂ : ℕ}
    {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : InWeightedSupSpace (polyLyapunovWeight n₁) f)
    (hg : InWeightedSupSpace (polyLyapunovWeight n₂) g) :
    InWeightedSupSpace (polyLyapunovWeight (n₁ + n₂)) (fun x ↦ f x * g x) := by
  obtain ⟨hmf, C₁, hC₁, hb₁⟩ := hf; obtain ⟨hmg, C₂, hC₂, hb₂⟩ := hg
  refine ⟨hmf.mul hmg, 4 * (C₁ * C₂), by positivity, fun x ↦ ?_⟩
  rw [abs_mul]
  exact ((mul_le_mul (hb₁ x) (hb₂ x) (abs_nonneg _)
    (mul_nonneg hC₁ (polyLyapunovWeight_nonneg n₁ x))).trans_eq (by ring)).trans
    ((mul_le_mul_of_nonneg_left (polyLyapunovWeight_mul_le n₁ n₂ x)
      (mul_nonneg hC₁ hC₂)).trans_eq (by ring))

/-- Algebra closure of $\mathscr{S}(\mathbb{R}^d)$ under pointwise multiplication. -/
theorem IsPolyGrowthSmooth.mul {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsPolyGrowthSmooth f) (hg : IsPolyGrowthSmooth g) :
    IsPolyGrowthSmooth (fun x ↦ f x * g x) := by
  refine ⟨hf.contDiff.mul hg.contDiff, fun k ↦ ?_⟩
  suffices h : ∀ (N : ℕ) (u v : EuclideanSpace ℝ (Fin d) → ℝ), IsPolyGrowthSmooth u →
      IsPolyGrowthSmooth v → ∀ m : Fin d → ℕ, ∑ i, m i = N →
      ∃ n : ℕ, InWeightedSupSpace (polyLyapunovWeight n)
        (ProbabilityTheory.eucMultiPartial m (fun x ↦ u x * v x))
    from h (∑ i, k i) f g hf hg k rfl
  intro N; induction N with
  | zero =>
    intro u v hu hv m hm
    have hm0 : m = 0 := funext fun i ↦ Nat.eq_zero_of_le_zero
      ((Finset.single_le_sum (fun j _ ↦ Nat.zero_le (m j)) (Finset.mem_univ i)).trans hm.le)
    obtain ⟨n₁, hn₁⟩ := hu.2 0; obtain ⟨n₂, hn₂⟩ := hv.2 0
    rw [hm0, eucMultiPartial_zero_eq]; rw [eucMultiPartial_zero_eq] at hn₁ hn₂
    exact ⟨n₁ + n₂, inWeightedSupSpace_mul_polyLyapunovWeight hn₁ hn₂⟩
  | succ N ih =>
    intro u v hu hv m hm
    obtain ⟨i, hi⟩ := Function.ne_iff.mp (by intro h0; simp [h0] at hm : m ≠ 0)
    have hmi : 0 < m i := Nat.pos_of_ne_zero hi
    let m' : Fin d → ℕ := Function.update m i (m i - 1)
    have hm_eq : m = m' + (Pi.single i 1 : Fin d → ℕ) := funext fun j ↦ by
      by_cases hj : j = i <;> simp [m', hj]; omega
    have hm'_sum : ∑ j, m' j = N := by
      have hsum : ∑ j, (m' + (Pi.single i 1 : Fin d → ℕ)) j = ∑ j, m' j + 1 := by
        simp [Finset.sum_add_distrib]
      rw [← hm_eq, hm] at hsum; omega
    have huv_k : ContDiff ℝ (∑ j, m' j + 1 : ℕ) (fun x ↦ u x * v x) :=
      (hu.contDiff.mul hv.contDiff).of_le (by simp)
    rw [hm_eq, eucMultiPartial_add_single i huv_k, ← eucMultiPartial_eucPartial i huv_k,
      show ProbabilityTheory.eucPartial i (fun x ↦ u x * v x) = fun x ↦
          ProbabilityTheory.eucPartial i u x * v x + u x * ProbabilityTheory.eucPartial i v x from
        funext fun x ↦ eucPartial_mul i ((hu.contDiff.differentiable (by simp)).differentiableAt)
          ((hv.contDiff.differentiable (by simp)).differentiableAt),
      eucMultiPartial_add m' (((hu.eucPartial i).contDiff.mul hv.contDiff).of_le (by simp))
        ((hu.contDiff.mul (hv.eucPartial i).contDiff).of_le (by simp))]
    obtain ⟨n₁, hn₁⟩ := ih _ v (hu.eucPartial i) hv m' hm'_sum
    obtain ⟨n₂, hn₂⟩ := ih u _ hu (hv.eucPartial i) m' hm'_sum
    exact ⟨max n₁ n₂,
      (hn₁.mono_weight_mul zero_le_two fun x ↦ polyLyapunovWeight_mono (le_max_left n₁ n₂) x).add
        (hn₂.mono_weight_mul zero_le_two fun x ↦ polyLyapunovWeight_mono (le_max_right n₁ n₂) x)⟩

/-- Closure of $\mathscr{S}(\mathbb{R}^d)$ under coordinate gradient components. -/
theorem IsPolyGrowthSmooth.eucGrad_coord {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsPolyGrowthSmooth f) (i : Fin d) : IsPolyGrowthSmooth (fun x ↦ eucGrad f x i) := by
  rw [show (fun x ↦ eucGrad f x i) = ProbabilityTheory.eucPartial i f from
    funext fun x ↦ ProbabilityTheory.eucGrad_coord f x i]
  exact hf.eucPartial i

/-- Closure of $\mathscr{S}(\mathbb{R}^d)$ under Euclidean divergence for vector fields whose
coordinate components belong to $\mathscr{S}(\mathbb{R}^d)$. -/
theorem IsPolyGrowthSmooth.eucDiv {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hF : ∀ i : Fin d, IsPolyGrowthSmooth (fun x ↦ F x i)) : IsPolyGrowthSmooth (eucDiv F) := by
  rw [eucDiv_def]; exact IsPolyGrowthSmooth.finsetSum Finset.univ fun i _ ↦ (hF i).eucPartial i

/-- Closure of $\mathscr{S}(\mathbb{R}^d)$ under the Euclidean Laplacian. -/
theorem IsPolyGrowthSmooth.eucLaplacian {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsPolyGrowthSmooth f) : IsPolyGrowthSmooth (eucLaplacian f) := by
  rw [eucLaplacian_def]
  exact IsPolyGrowthSmooth.finsetSum Finset.univ fun i _ ↦ (hf.eucPartial i).eucPartial i

/-- **Mean-value pseudo-Lipschitz estimate** on $\mathscr{S}(\mathbb{R}^d)$: for every
`φ ∈ IsPolyGrowthSmooth`, there exist `C > 0` and `n : ℕ` such that
`|φ x - φ y| ≤ C * (1 + ‖x‖ ^ n + ‖y‖ ^ n) * ‖x - y‖` for all `x, y`. -/
theorem exists_abs_sub_le_of_isPolyGrowthSmooth {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : IsPolyGrowthSmooth φ) :
    ∃ (C : ℝ) (n : ℕ), 0 < C ∧
      ∀ x y : EuclideanSpace ℝ (Fin d), |φ x - φ y| ≤ C * (1 + ‖x‖ ^ n + ‖y‖ ^ n) * ‖x - y‖ := by
  obtain ⟨C₀, n, _, hbound⟩ := (hasPolynomialGrowth_iff _).mp hφ.toIsAdmissibleObservable.2.2.1
  simp_rw [norm_norm] at hbound
  let C₁ : ℝ := max C₀ 1
  have hC₁ : 0 < C₁ := lt_of_lt_of_le zero_lt_one (le_max_right C₀ 1)
  refine ⟨C₁ * (2 : ℝ) ^ n, n, mul_pos hC₁ (by positivity), fun x y ↦ ?_⟩
  have hseg : ∀ z ∈ segment ℝ x y,
      ‖fderiv ℝ φ z‖ ≤ C₁ * (2 : ℝ) ^ n * (1 + ‖x‖ ^ n + ‖y‖ ^ n) := by
    rintro z hz; rcases (segment_eq_image ℝ x y).subset hz with ⟨t, ht, rfl⟩
    have hnorm_z : ‖(1 - t) • x + t • y‖ ≤ ‖x‖ + ‖y‖ := by
      have : ‖(1 - t) • x + t • y‖ ≤ (1 - t) * ‖x‖ + t * ‖y‖ := by
        simpa [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht.2), Real.norm_of_nonneg ht.1]
          using norm_add_le ((1 - t) • x) (t • y)
      nlinarith [norm_nonneg x, norm_nonneg y, ht.1, ht.2]
    have hpow : 1 + ‖(1 - t) • x + t • y‖ ^ n ≤ (2 : ℝ) ^ n * (1 + ‖x‖ ^ n + ‖y‖ ^ n) := by
      have := (pow_le_pow_left₀ (norm_nonneg _) hnorm_z n).trans
        (pow_add_le_two_pow_mul (norm_nonneg x) (norm_nonneg y) n)
      linarith [one_le_pow₀ (n := n) (by norm_num : (1 : ℝ) ≤ 2)]
    exact ((hbound _).trans (mul_le_mul_of_nonneg_right (le_max_left C₀ 1) (by positivity))).trans
      ((mul_le_mul_of_nonneg_left hpow hC₁.le).trans_eq (by ring))
  simpa only [Real.norm_eq_abs, abs_sub_comm, norm_sub_rev] using
    Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ (hφ.contDiff.differentiable (by simp)).differentiableAt)
      hseg (convex_segment x y) (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)

/-- Coordinate projections `x ↦ x i` belong to $\mathscr{S}(\mathbb{R}^d)$. -/
theorem isPolyGrowthSmooth_coord (i : Fin d) :
    IsPolyGrowthSmooth (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) := by
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := EuclideanSpace.proj i
  refine ⟨L.contDiff, fun k ↦ ?_⟩
  by_cases hk0 : k = 0
  · subst hk0; rw [eucMultiPartial_zero_eq]
    refine ⟨1, L.continuous.measurable, 1, zero_le_one, fun x ↦ ?_⟩
    rw [one_mul, polyLyapunovWeight_apply, pow_one]
    linarith [show |x i| ≤ ‖x‖ by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x i]
  · obtain ⟨j, hj⟩ := Function.ne_iff.mp hk0; have hkj : 0 < k j := Nat.pos_of_ne_zero hj
    let k' : Fin d → ℕ := Function.update k j (k j - 1)
    have hk_eq : k = k' + (Pi.single j 1 : Fin d → ℕ) := funext fun r ↦ by
      by_cases hr : r = j <;> simp [k', hr]; omega
    have hcd : ContDiff ℝ (∑ r, k' r + 1 : ℕ) L := L.contDiff
    rw [hk_eq, show (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) = L from rfl,
      eucMultiPartial_add_single j hcd, ← eucMultiPartial_eucPartial j hcd,
      show eucPartial j L = fun _ ↦ L (EuclideanSpace.single j 1) from by
        ext x; rw [eucPartial_apply, L.fderiv]]
    by_cases hk'0 : k' = 0
    · rw [hk'0, eucMultiPartial_zero_eq]
      exact ⟨0, inWeightedSupSpace_const ⟨1, zero_le_one, fun x ↦ by
        simpa only [one_mul] using polyLyapunovWeight_ge_one 0 x⟩ _⟩
    · rw [eucMultiPartial_const hk'0 _]; exact ⟨0, inWeightedSupSpace_zero (polyLyapunovWeight 0)⟩

/-- Squared Euclidean norm `x ↦ ‖x‖ ^ 2` belongs to $\mathscr{S}(\mathbb{R}^d)$. -/
theorem isPolyGrowthSmooth_norm_sq :
    IsPolyGrowthSmooth (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2) := by
  have heq : (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2) = fun x ↦ ∑ i : Fin d, x i * x i := by
    ext x; rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs, sq]
  rw [heq]
  exact IsPolyGrowthSmooth.finsetSum Finset.univ fun i _ ↦
    (isPolyGrowthSmooth_coord i).mul (isPolyGrowthSmooth_coord i)

/-- Exponential separation: for any coordinate `i₀ : Fin d`, `x ↦ Real.exp (x i₀)` fails
`IsPolyGrowthSmooth`. -/
theorem not_isPolyGrowthSmooth_exp_eval (i₀ : Fin d) :
    ¬ IsPolyGrowthSmooth (fun x : EuclideanSpace ℝ (Fin d) ↦ Real.exp (x i₀)) := by
  intro h; obtain ⟨n, _, C, hC, hb⟩ := h.2 0; rw [eucMultiPartial_zero_eq] at hb
  let M : ℝ := max 1 ((Nat.factorial (n + 1) : ℝ) * (2 * (C + 1)) + 1)
  have hM1 : 1 ≤ M := le_max_left _ _; have hM0 : 0 ≤ M := by linarith
  let x : EuclideanSpace ℝ (Fin d) := M • EuclideanSpace.single i₀ (1 : ℝ)
  have hx_i0 : x i₀ = M := by simp [x, PiLp.smul_apply, EuclideanSpace.single]
  have hx_norm : ‖x‖ = M := by simp [x, norm_smul, Real.norm_of_nonneg hM0]
  have hbx := hb x
  rw [hx_i0, abs_of_pos (Real.exp_pos M), polyLyapunovWeight_apply, hx_norm] at hbx
  have hexp := Real.pow_div_factorial_le_exp M hM0 (n + 1)
  have h1n : 1 + M ^ n ≤ 2 * M ^ n := by linarith [one_le_pow₀ (n := n) hM1]
  have hMn : C * (1 + M ^ n) ≤ (C + 1) * (2 * M ^ n) := by nlinarith [pow_nonneg hM0 n]
  have hMbig : (Nat.factorial (n + 1) : ℝ) * (2 * (C + 1)) + 1 ≤ M := le_max_right _ _
  have hfac_pos : (0 : ℝ) < Nat.factorial (n + 1) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hgt : (C + 1) * (2 * M ^ n) < M ^ (n + 1) / (Nat.factorial (n + 1) : ℝ) := by
    rw [lt_div_iff₀ hfac_pos, pow_succ']
    nlinarith [pow_pos (lt_of_lt_of_le zero_lt_one hM1) n]
  linarith

/-- Non-membership witness: for `0 < d`, `x ↦ Real.exp (x ⟨0, hd⟩)` fails `IsPolyGrowthSmooth`. -/
theorem not_isPolyGrowthSmooth_exp_coord (hd : 0 < d) :
    ¬ IsPolyGrowthSmooth (fun x : EuclideanSpace ℝ (Fin d) ↦ Real.exp (x ⟨0, hd⟩)) :=
  not_isPolyGrowthSmooth_exp_eval ⟨0, hd⟩

end SchwartzPolyGrowth

end ProbabilityTheory
