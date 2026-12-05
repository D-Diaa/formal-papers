module

public import PaperLib.Statistics.Nonparametric.HolderSmoothness
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Local Polynomial Regression, Smoothing Kernels, and Population Gram Lower Bounds

Kernel regularity, standard Gaussian witness, monomial basis, minimum Rayleigh quotients,
local polynomial Gram matrices, estimator weights, WLS optimality, polynomial reproduction,
weight bounds, measurability, and uniform population Gram lower bounds.
-/

public section
noncomputable section
open MeasureTheory Metric Set Filter Topology Matrix
open scoped BigOperators ENNReal Pointwise

namespace ProbabilityTheory
section KernelRegularity
variable {d : ℕ} {β β' : ℝ} {K : EuclideanSpace ℝ (Fin d) → ℝ}
/-- A kernel `K` is `β`-regular if `0 < β`, `K` is measurable, nonnegative, bounded below
near `0`, integrates to `1`, has integrable `(1 + ‖u‖ ^ (4 * β)) * K u ^ 2`, and
`(1 + ‖u‖ ^ (2 * β)) * K u` is bounded above. -/
def IsRegularKernel (β : ℝ) (K : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  0 < β ∧ Measurable K ∧ (∀ u, 0 ≤ K u) ∧ (∃ c > 0, ∀ u, ‖u‖ ≤ c → c ≤ K u) ∧
    (∫ u, K u = 1) ∧ Integrable (fun u ↦ (1 + ‖u‖ ^ (4 * β)) * K u ^ 2) volume ∧
    BddAbove (Set.range fun u ↦ (1 + ‖u‖ ^ (2 * β)) * K u)

theorem isRegularKernel_def (β : ℝ) (K : EuclideanSpace ℝ (Fin d) → ℝ) : IsRegularKernel β K =
    (0 < β ∧ Measurable K ∧ (∀ u, 0 ≤ K u) ∧ (∃ c > 0, ∀ u, ‖u‖ ≤ c → c ≤ K u) ∧
      (∫ u, K u = 1) ∧ Integrable (fun u ↦ (1 + ‖u‖ ^ (4 * β)) * K u ^ 2) volume ∧
      BddAbove (Set.range fun u ↦ (1 + ‖u‖ ^ (2 * β)) * K u)) := by rfl

@[simp, grind =] theorem isRegularKernel_iff : IsRegularKernel β K ↔
    0 < β ∧ Measurable K ∧ (∀ u, 0 ≤ K u) ∧ (∃ c > 0, ∀ u, ‖u‖ ≤ c → c ≤ K u) ∧
      (∫ u, K u = 1) ∧ Integrable (fun u ↦ (1 + ‖u‖ ^ (4 * β)) * K u ^ 2) volume ∧
      BddAbove (Set.range fun u ↦ (1 + ‖u‖ ^ (2 * β)) * K u) := Iff.rfl

theorem IsRegularKernel.beta_pos (hK : IsRegularKernel β K) : 0 < β := hK.1

theorem IsRegularKernel.measurable (hK : IsRegularKernel β K) : Measurable K := hK.2.1

theorem IsRegularKernel.nonneg (hK : IsRegularKernel β K) (u) : 0 ≤ K u := hK.2.2.1 u

theorem IsRegularKernel.exists_pos_lower (hK : IsRegularKernel β K) :
    ∃ c > 0, ∀ u, ‖u‖ ≤ c → c ≤ K u := hK.2.2.2.1

theorem IsRegularKernel.integral_eq_one (hK : IsRegularKernel β K) : ∫ u, K u = 1 := hK.2.2.2.2.1

/-- Every `β`-regular kernel is Lebesgue integrable. -/
theorem IsRegularKernel.integrable (hK : IsRegularKernel β K) : Integrable K volume := by
  by_contra hnot; linarith [integral_undef hnot, hK.integral_eq_one]

theorem IsRegularKernel.sq_integrable (hK : IsRegularKernel β K) :
    Integrable (fun u ↦ (1 + ‖u‖ ^ (4 * β)) * K u ^ 2) volume := hK.2.2.2.2.2.1

theorem IsRegularKernel.bddAbove (hK : IsRegularKernel β K) :
    BddAbove (Set.range fun u ↦ (1 + ‖u‖ ^ (2 * β)) * K u) := hK.2.2.2.2.2.2

theorem IsRegularKernel.le_sup (hK : IsRegularKernel β K) (u : EuclideanSpace ℝ (Fin d)) :
    (1 + ‖u‖ ^ (2 * β)) * K u ≤ sSup (Set.range fun v ↦ (1 + ‖v‖ ^ (2 * β)) * K v) :=
  le_csSup hK.bddAbove ⟨u, rfl⟩

/-- The weighted supremum of a `β`-regular kernel is strictly positive. -/
theorem IsRegularKernel.sup_pos (hK : IsRegularKernel β K) :
    0 < sSup (Set.range fun v ↦ (1 + ‖v‖ ^ (2 * β)) * K v) :=
  let ⟨c, hc0, hc⟩ := hK.exists_pos_lower
  hc0.trans_le <| (hc 0 (by simpa using hc0.le)).trans ((le_mul_of_one_le_left (hK.nonneg 0)
    (le_add_of_nonneg_right (by positivity))).trans (hK.le_sup 0))

theorem IsRegularKernel.apply_le_sup (hK : IsRegularKernel β K) (u) :
    K u ≤ sSup (Set.range fun v ↦ (1 + ‖v‖ ^ (2 * β)) * K v) :=
  (le_mul_of_one_le_left (hK.nonneg u)
    (by linarith [Real.rpow_nonneg (norm_nonneg u) (2 * β)])).trans (hK.le_sup u)

/-- Existence of a positive upper bound `M > 0` for `(1 + ‖u‖ ^ (2 * β)) * K u` and `K u`. -/
theorem IsRegularKernel.exists_sup_bound (hK : IsRegularKernel β K) :
    ∃ M > 0, ∀ u, (1 + ‖u‖ ^ (2 * β)) * K u ≤ M ∧ K u ≤ M :=
  ⟨_, hK.sup_pos, fun u ↦ ⟨hK.le_sup u, hK.apply_le_sup u⟩⟩

private lemma one_add_rpow_mul_le (a b : ℝ) {y : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (u : EuclideanSpace ℝ (Fin d)) (hy : 0 ≤ y) :
    (1 + ‖u‖ ^ a) * y ≤ 2 * ((1 + ‖u‖ ^ b) * y) := by
  have := Real.rpow_nonneg (norm_nonneg u) b
  exact (mul_le_mul_of_nonneg_right (c := 2 * (1 + ‖u‖ ^ b)) ((le_or_gt ‖u‖ 1).elim
    (fun h ↦ by linarith [Real.rpow_le_one (norm_nonneg u) h ha])
    (fun h ↦ by linarith [Real.rpow_le_rpow_of_exponent_le h.le hab])) hy).trans_eq (by ring)

/-- Exponent monotonicity: if `0 < β' ≤ β`, any `β`-regular kernel is `β'`-regular. -/
theorem IsRegularKernel.mono (hβ' : 0 < β') (hβle : β' ≤ β) (hK : IsRegularKernel β K) :
    IsRegularKernel β' K :=
  let ⟨M, _, hM⟩ := hK.exists_sup_bound
  ⟨hβ', hK.measurable, hK.nonneg, hK.exists_pos_lower, hK.integral_eq_one,
    (hK.sq_integrable.const_mul 2).mono' ((measurable_const.add
      (continuous_norm.measurable.pow_const (4 * β'))).mul (hK.measurable.pow_const 2)
      ).aestronglyMeasurable (ae_of_all _ fun u ↦ by
        rw [Real.norm_of_nonneg (by positivity)]
        exact one_add_rpow_mul_le _ _ (by positivity) (by linarith) u (sq_nonneg _)),
    ⟨2 * M, fun _ ⟨u, hu⟩ ↦ hu ▸ (one_add_rpow_mul_le (2 * β') (2 * β) (by positivity)
      (by linarith) u (hK.nonneg u)).trans (mul_le_mul_of_nonneg_left (hM u).1 zero_le_two)⟩⟩
end KernelRegularity

/-- Standard `d`-dimensional Gaussian density kernel `(2 * π) ^ (-d / 2) * exp (-‖u‖ ^ 2 / 2)`. -/
def gaussianDensityKernel (d : ℕ) (u : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-‖u‖ ^ 2 / 2)

theorem gaussianDensityKernel_def (d : ℕ) : gaussianDensityKernel d =
    fun u ↦ (2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-‖u‖ ^ 2 / 2) := by rfl

@[simp, grind =] theorem gaussianDensityKernel_apply (d : ℕ) (u : EuclideanSpace ℝ (Fin d)) :
    gaussianDensityKernel d u = (2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-‖u‖ ^ 2 / 2) := by rfl

theorem gaussianDensityKernel_pos (d : ℕ) (u) : 0 < gaussianDensityKernel d u := by
  rw [gaussianDensityKernel_apply]; positivity

theorem gaussianDensityKernel_nonneg (d : ℕ) (u) : 0 ≤ gaussianDensityKernel d u :=
  (gaussianDensityKernel_pos d u).le

theorem continuous_gaussianDensityKernel (d : ℕ) : Continuous (gaussianDensityKernel d) :=
  continuous_const.mul (Real.continuous_exp.comp (((continuous_norm.pow 2).neg).div_const 2))

theorem measurable_gaussianDensityKernel (d : ℕ) : Measurable (gaussianDensityKernel d) :=
  (continuous_gaussianDensityKernel d).measurable

/-- Product factorization of `ProbabilityTheory.gaussianDensityKernel` across coordinates. -/
theorem gaussianDensityKernel_eq_prod (d : ℕ) (u : EuclideanSpace ℝ (Fin d)) :
    gaussianDensityKernel d u =
    ∏ j : Fin d, ((2 * Real.pi) ^ (-(1 : ℝ) / 2) * Real.exp (-(u j) ^ 2 / 2)) := by
  rw [gaussianDensityKernel_apply, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ← Real.rpow_natCast _ d, ← Real.rpow_mul (by positivity),
    show (-(1 : ℝ) / 2) * d = -(d : ℝ) / 2 by ring, EuclideanSpace.norm_sq_eq, ← Real.exp_sum]
  simp only [Real.norm_eq_abs, sq_abs, ← Finset.sum_neg_distrib, ← Finset.sum_div]

/-- The standard Gaussian density kernel has unit integral over `EuclideanSpace ℝ (Fin d)`. -/
theorem integral_gaussianDensityKernel (d : ℕ) :
    ∫ u : EuclideanSpace ℝ (Fin d), gaussianDensityKernel d u = 1 := by
  let g : ℝ → ℝ := fun t ↦ (2 * Real.pi) ^ (-(1 : ℝ) / 2) * Real.exp (-t ^ 2 / 2)
  have h1d : ∫ t : ℝ, g t = 1 := by
    simp only [g, integral_const_mul, show ∀ t : ℝ, -t ^ 2 / 2 = -(1 / 2 : ℝ) * t ^ 2 from
      fun _ ↦ by ring, integral_gaussian, show Real.pi / (1 / 2 : ℝ) = 2 * Real.pi by ring,
      Real.sqrt_eq_rpow]
    rw [← Real.rpow_add (by positivity)]; norm_num
  rw [show gaussianDensityKernel d = fun u ↦ ∏ j, g ((MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm u j)
    from funext (gaussianDensityKernel_eq_prod d),
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).integral_comp'
      (fun x : Fin d → ℝ ↦ ∏ j, g (x j)), integral_fintype_prod_volume_eq_pow g, h1d, one_pow]

private lemma one_add_rpow_mul_gaussianDensityKernel_le (d : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    ∃ C > 0, ∀ u : EuclideanSpace ℝ (Fin d), (1 + ‖u‖ ^ s) * gaussianDensityKernel d u ≤ C := by
  set k := Nat.ceil (s / 2)
  refine ⟨(2 * Real.pi) ^ (-(d : ℝ) / 2) * (2 + 2 ^ k * k.factorial), by positivity, fun u ↦ ?_⟩
  have hpow : ‖u‖ ^ s ≤ 1 + (‖u‖ ^ 2) ^ k := (le_or_gt ‖u‖ 1).elim
    (fun h ↦ by linarith [Real.rpow_le_one (norm_nonneg u) h hs, pow_nonneg (sq_nonneg ‖u‖) k])
    fun h ↦ by
      rw [← Real.rpow_natCast, ← Real.rpow_two, ← Real.rpow_mul (norm_nonneg u)]
      have h2k : s ≤ 2 * (k : ℝ) := by linarith [Nat.le_ceil (s / 2)]
      linarith [Real.rpow_le_rpow_of_exponent_le h.le h2k]
  have hd := Real.pow_div_factorial_le_exp (x := ‖u‖ ^ 2 / 2) (by positivity) k
  rw [div_pow, div_div, div_le_iff₀ (by positivity)] at hd
  have hexp : (‖u‖ ^ 2) ^ k * Real.exp (-‖u‖ ^ 2 / 2) ≤ (2 : ℝ) ^ k * k.factorial :=
    (mul_le_mul_of_nonneg_right hd (by positivity)).trans_eq <| by
      rw [mul_right_comm, ← Real.exp_add, show ‖u‖ ^ 2 / 2 + -‖u‖ ^ 2 / 2 = 0 by ring]; simp
  have := Real.exp_le_one_iff.mpr (by linarith [sq_nonneg ‖u‖] : -‖u‖ ^ 2 / 2 ≤ 0)
  rw [gaussianDensityKernel_apply, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (by nlinarith [Real.exp_pos (-‖u‖ ^ 2 / 2)]) (by positivity)

/-- For every `d : ℕ` and `β > 0`, the standard Gaussian density kernel is `β`-regular. -/
theorem isRegularKernel_gaussianDensityKernel {d : ℕ} {β : ℝ} (hβ : 0 < β) :
    IsRegularKernel β (gaussianDensityKernel d) := by
  have hint : Integrable (gaussianDensityKernel d) volume :=
    by_contra fun hnot ↦ by linarith [integral_undef hnot, integral_gaussianDensityKernel d]
  obtain ⟨C₄, _, hC₄⟩ := one_add_rpow_mul_gaussianDensityKernel_le d (s := 4 * β) (by positivity)
  obtain ⟨C₂, _, hC₂⟩ := one_add_rpow_mul_gaussianDensityKernel_le d (s := 2 * β) (by positivity)
  refine ⟨hβ, measurable_gaussianDensityKernel d, gaussianDensityKernel_nonneg d, ⟨min 1 ((2 *
    Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-1 / 2)), lt_min zero_lt_one (by positivity), fun u hu ↦
      (min_le_right _ _).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
        nlinarith [hu.trans (min_le_left _ _), norm_nonneg u])) (by positivity))⟩,
    integral_gaussianDensityKernel d, (hint.const_mul C₄).mono' ((measurable_const.add
      (continuous_norm.measurable.pow_const (4 * β))).mul ((measurable_gaussianDensityKernel
      d).pow_const 2)).aestronglyMeasurable (ae_of_all _ fun u ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), sq, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hC₄ u) (gaussianDensityKernel_nonneg d u)),
    ⟨C₂, fun _ ⟨u, hu⟩ ↦ hu ▸ hC₂ u⟩⟩
end ProbabilityTheory

namespace EuclideanSpace
/-- The zero multi-index in `multiIndexFinset d p`. -/
def zeroMultiIndex (d p : ℕ) : ↥(multiIndexFinset d p) := ⟨0, mem_multiIndexFinset.mpr (by simp)⟩

@[simp, grind =] theorem zeroMultiIndex_coe (d p : ℕ) :
    ((zeroMultiIndex d p : ↥(multiIndexFinset d p)) : Fin d → ℕ) = 0 := by rfl

/-- Vector of multivariate monomials `u ↦ ∏ j, (u j) ^ (s j)` on `↥(multiIndexFinset d p)`. -/
def monomialVec (d p : ℕ) (u : EuclideanSpace ℝ (Fin d)) : ↥(multiIndexFinset d p) → ℝ :=
  fun s ↦ ∏ j : Fin d, (u j) ^ (s.1 j)

theorem monomialVec_def (d p : ℕ) (u : EuclideanSpace ℝ (Fin d)) :
    monomialVec d p u = fun s ↦ ∏ j : Fin d, (u j) ^ (s.1 j) := by rfl

@[simp, grind =] theorem monomialVec_apply (d p : ℕ) (u : EuclideanSpace ℝ (Fin d))
    (s : ↥(multiIndexFinset d p)) : monomialVec d p u s = ∏ j : Fin d, (u j) ^ (s.1 j) := by rfl

/-- The constant-1 monomial at `zeroMultiIndex d p`. -/
@[grind =] theorem monomialVec_zeroMultiIndex (d p : ℕ) (u : EuclideanSpace ℝ (Fin d)) :
    monomialVec d p u (zeroMultiIndex d p) = 1 := by simp

/-- Evaluation of `monomialVec` at `0`: `1` at `zeroMultiIndex d p` and `0` elsewhere. -/
theorem monomialVec_zero_eval (d p : ℕ) (s : ↥(multiIndexFinset d p)) :
    monomialVec d p 0 s = if s = zeroMultiIndex d p then 1 else 0 := by
  by_cases hs : s = zeroMultiIndex d p; · subst hs; simp
  obtain ⟨j, hj⟩ := Function.ne_iff.mp fun h ↦ hs (Subtype.ext h)
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hs, monomialVec_apply]
  exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [show s.1 j ≠ 0 by simpa using hj])

theorem continuous_monomialVec (d p : ℕ) : Continuous (monomialVec d p) := continuous_pi fun s ↦
  continuous_finsetProd _ fun j _ ↦ ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous).pow (s.1 j)

theorem measurable_monomialVec (d p : ℕ) : Measurable (monomialVec d p) :=
  (continuous_monomialVec d p).measurable

/-- Scaled monomial-basis representation of `taylorPolyOrder k f x₀ x` when `k ≤ p`, `h ≠ 0`,
and `ContDiffAt ℝ k f x₀`. -/
theorem taylorPolyOrder_eq_sum_monomialVec {d k p : ℕ} (hk : k ≤ p)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {x₀ : EuclideanSpace ℝ (Fin d)}
    (hf : ContDiffAt ℝ k f x₀) {h : ℝ} (hh : h ≠ 0) :
    ∃ c : ↥(multiIndexFinset d p) → ℝ, c (zeroMultiIndex d p) = f x₀ ∧
      ∀ x, taylorPolyOrder k f x₀ x =
        ∑ s : ↥(multiIndexFinset d p), c s * monomialVec d p (h⁻¹ • (x - x₀)) s := by
  let c : ↥(multiIndexFinset d p) → ℝ := fun s ↦ if ∑ j : Fin d, s.1 j ≤ k then
    ((∏ j : Fin d, ((s.1 j).factorial : ℝ))⁻¹) * multiPartialDeriv s.1 f x₀ *
      h ^ (∑ j : Fin d, s.1 j) else 0
  refine ⟨c, by simp [c], fun x ↦ ?_⟩
  rw [taylorPolyOrder_eq_sum_multiIndex hf x, Finset.sum_coe_sort_eq_attach]
  simp only [c, ite_mul, zero_mul, monomialVec_apply,
    ← Finset.sum_filter (p := fun s : ↥(multiIndexFinset d p) ↦ ∑ j : Fin d, s.1 j ≤ k)]
  refine (Finset.sum_bij (fun s _ ↦ s.1) (fun _ hs ↦ mem_multiIndexFinset.mpr
    (Finset.mem_filter.mp hs).2) (fun _ _ _ _ h12 ↦ Subtype.ext h12) (fun s hs ↦ ⟨⟨s,
      mem_multiIndexFinset.mpr ((mem_multiIndexFinset.mp hs).trans hk)⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, mem_multiIndexFinset.mp hs⟩, rfl⟩)
    fun s _ ↦ by
      rw [mul_assoc, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]; congr 1
      exact Finset.prod_congr rfl fun j _ ↦ by
        rw [← mul_pow, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply]
        congr 1; field_simp [hh]).symm
end EuclideanSpace

namespace Matrix
private lemma unitSphere_nonempty (ι : Type*) [Fintype ι] [Nonempty ι] :
    ({c : ι → ℝ | ∑ s, c s ^ 2 = 1}).Nonempty := by
  classical exact ⟨Pi.single (Classical.arbitrary ι) (1 : ℝ), by simp [Pi.single_apply]⟩
section MinRayleigh
variable {ι : Type*} [Fintype ι]
/-- Minimum Rayleigh quotient of a real matrix `B : Matrix ι ι ℝ`. -/
def minRayleigh (B : Matrix ι ι ℝ) : ℝ :=
  sInf ((fun c : ι → ℝ ↦ c ⬝ᵥ (B *ᵥ c)) '' {c : ι → ℝ | ∑ s, c s ^ 2 = 1})

theorem minRayleigh_def (B : Matrix ι ι ℝ) : minRayleigh B =
    sInf ((fun c : ι → ℝ ↦ c ⬝ᵥ (B *ᵥ c)) '' {c : ι → ℝ | ∑ s, c s ^ 2 = 1}) := by rfl

private lemma abs_le_one_of_sum_sq_eq_one {c : ι → ℝ} (hc : ∑ s, c s ^ 2 = 1) (i : ι) :
    |c i| ≤ 1 := abs_le.mpr <| let h := (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _)
  (Finset.mem_univ i)).trans_eq hc; ⟨by nlinarith, by nlinarith⟩

private lemma abs_dotProduct_mulVec_le (M : Matrix ι ι ℝ) {c : ι → ℝ} (hc : ∑ s, c s ^ 2 = 1) :
    |c ⬝ᵥ (M *ᵥ c)| ≤ ∑ i : ι, ∑ j : ι, |M i j| := by
  simp only [dotProduct, mulVec, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun i _ ↦
    (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun j _ ↦ by
      simpa only [abs_mul] using (mul_le_mul (abs_le_one_of_sum_sq_eq_one hc i)
        (mul_le_mul_of_nonneg_left (abs_le_one_of_sum_sq_eq_one hc j) (abs_nonneg _))
        (by positivity) zero_le_one).trans_eq (by ring)

private lemma bddBelow_rayleighImage (B : Matrix ι ι ℝ) :
    BddBelow ((fun c : ι → ℝ ↦ c ⬝ᵥ (B *ᵥ c)) '' {c : ι → ℝ | ∑ s, c s ^ 2 = 1}) :=
  ⟨-(∑ i, ∑ j, |B i j|), fun _ ⟨_, hc, hx⟩ ↦ hx ▸ (abs_le.mp (abs_dotProduct_mulVec_le B hc)).1⟩

/-- For every vector `c : ι → ℝ`, `B.minRayleigh * ∑ s, c s ^ 2 ≤ c ⬝ᵥ (B *ᵥ c)`. -/
theorem minRayleigh_mulVec_le (B : Matrix ι ι ℝ) (c : ι → ℝ) :
    B.minRayleigh * ∑ s, c s ^ 2 ≤ c ⬝ᵥ (B *ᵥ c) := by
  rcases eq_or_lt_of_le (Finset.sum_nonneg fun s _ ↦ sq_nonneg (c s)) with h0 | hpos
  · simp [funext fun s ↦ sq_eq_zero_iff.mp <| (Finset.sum_eq_zero_iff_of_nonneg
      fun _ _ ↦ sq_nonneg _).mp h0.symm s (Finset.mem_univ s)]
  · let r := Real.sqrt (∑ s, c s ^ 2); have hr2 : r ^ 2 = ∑ s, c s ^ 2 := Real.sq_sqrt hpos.le
    have hinf := csInf_le (bddBelow_rayleighImage B) ⟨r⁻¹ • c, by
      simp [Pi.smul_apply, mul_pow, inv_pow, ← Finset.mul_sum, hr2, hpos.ne'], rfl⟩
    dsimp only at hinf; simp only [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul,
      ← mul_assoc, ← sq, inv_pow, ← minRayleigh_def] at hinf
    rw [hr2] at hinf; exact ((le_inv_mul_iff₀ hpos).mp hinf).trans_eq' (by ring)

/-- A Hermitian real matrix with strictly positive `minRayleigh` is positive definite. -/
theorem posDef_of_isHermitian_minRayleigh_pos {B : Matrix ι ι ℝ} (hB : B.IsHermitian)
    (hpos : 0 < B.minRayleigh) : B.PosDef :=
  PosDef.of_dotProduct_mulVec_pos hB fun x hx ↦ let ⟨s, hs⟩ := Function.ne_iff.mp hx; by
    simpa using (mul_pos hpos (Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
      ⟨s, Finset.mem_univ s, sq_pos_of_ne_zero hs⟩)).trans_le (minRayleigh_mulVec_le B x)

private lemma posDef_mulVec_inv [DecidableEq ι] {B : Matrix ι ι ℝ} (hB : B.PosDef)
    (v : ι → ℝ) : B *ᵥ (B⁻¹ *ᵥ v) = v := by
  rw [mulVec_mulVec, mul_nonsing_inv B ((isUnit_iff_isUnit_det B).mp hB.isUnit), one_mulVec]

/-- Inverse quadratic norm bound: if `0 < lam0 ≤ B.minRayleigh` and `Bᵀ = B`, then
`∑ s, (B⁻¹ *ᵥ v) s ^ 2 ≤ lam0⁻¹ ^ 2 * ∑ s, v s ^ 2`. -/
theorem sum_sq_inv_mulVec_le [DecidableEq ι] {B : Matrix ι ι ℝ} {lam0 : ℝ}
    (hlam : lam0 ≤ B.minRayleigh) (hpos : 0 < lam0) (hsym : Bᵀ = B) (v : ι → ℝ) :
    ∑ s, (B⁻¹ *ᵥ v) s ^ 2 ≤ lam0⁻¹ ^ 2 * ∑ s, v s ^ 2 := by
  let u := B⁻¹ *ᵥ v
  rcases eq_or_lt_of_le (Finset.sum_nonneg fun s _ ↦ sq_nonneg (u s)) with h0 | hupos
  · rw [← h0]; positivity
  · have hsq := (pow_le_pow_left₀ (by positivity) ((posDef_mulVec_inv
      (posDef_of_isHermitian_minRayleigh_pos (isHermitian_iff_isSymm.mpr hsym)
        (hpos.trans_le hlam)) v) ▸ (mul_le_mul_of_nonneg_right hlam (Finset.sum_nonneg fun _ _ ↦
        sq_nonneg _)).trans (minRayleigh_mulVec_le B u)) 2).trans
      (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v)
    rw [inv_pow, ← div_eq_inv_mul]
    exact (le_div_iff₀ (sq_pos_of_pos hpos)).mpr (le_of_mul_le_mul_right (by linarith) hupos)
section NonemptyMinRayleigh
variable [Nonempty ι]
/-- Characterization of lower bounds on `B.minRayleigh` over the unit sphere. -/
theorem le_minRayleigh_iff {lam : ℝ} {B : Matrix ι ι ℝ} :
    lam ≤ B.minRayleigh ↔ ∀ c : ι → ℝ, ∑ s, c s ^ 2 = 1 → lam ≤ c ⬝ᵥ (B *ᵥ c) := by
  rw [minRayleigh_def, le_csInf_iff (bddBelow_rayleighImage B) ((unitSphere_nonempty ι).image _)]
  exact ⟨fun h c hc ↦ h _ ⟨c, hc, rfl⟩, fun h _ ⟨c, hc, hx⟩ ↦ hx ▸ h c hc⟩

/-- Characterization of lower bounds on `B.minRayleigh` over all vectors. -/
theorem le_minRayleigh_iff_mulVec {lam : ℝ} {B : Matrix ι ι ℝ} :
    lam ≤ B.minRayleigh ↔ ∀ c : ι → ℝ, lam * ∑ s, c s ^ 2 ≤ c ⬝ᵥ (B *ᵥ c) :=
  ⟨fun h c ↦ (mul_le_mul_of_nonneg_right h (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).trans
    (minRayleigh_mulVec_le B c),
    fun h ↦ le_minRayleigh_iff.mpr fun c hc ↦ by simpa [hc] using h c⟩

/-- Continuity of `Matrix.minRayleigh` on `Matrix ι ι ℝ`. -/
theorem continuous_minRayleigh : Continuous (minRayleigh (ι := ι)) := by
  have hstep (X Y : Matrix ι ι ℝ) {δ : ℝ} (hXY : ∀ i j, |X i j - Y i j| ≤ δ) :
      X.minRayleigh - (Fintype.card ι : ℝ) ^ 2 * δ ≤ Y.minRayleigh := le_minRayleigh_iff.mpr
    fun c hc ↦ by
      have hbd := (abs_le.mp ((sub_mulVec X Y c ▸ dotProduct_sub c (X *ᵥ c) (Y *ᵥ c)).symm ▸
        (abs_dotProduct_mulVec_le (X - Y) hc).trans ((Finset.sum_le_sum fun _ _ ↦
          Finset.sum_le_sum fun _ _ ↦ hXY _ _).trans_eq (show ∑ _i : ι, ∑ _j : ι, δ =
            (Fintype.card ι : ℝ) ^ 2 * δ by simp [Finset.sum_const, Finset.card_univ]; ring)))).2
      linarith [show X.minRayleigh ≤ c ⬝ᵥ (X *ᵥ c) by simpa [hc] using minRayleigh_mulVec_le X c]
  refine continuous_iff_continuousAt.mpr fun B ↦ Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  let K := (Fintype.card ι : ℝ) ^ 2 + 1; have hK : 0 < K := by positivity
  filter_upwards [Filter.eventually_all.mpr fun i ↦ Filter.eventually_all.mpr fun j ↦
    ((continuous_apply_apply i j).tendsto B) (Metric.ball_mem_nhds _ (div_pos hε hK))] with A hA
  have hAB i j : |A i j - B i j| ≤ ε / K := (Real.dist_eq _ _ ▸ Metric.mem_ball.mp (hA i j)).le
  rw [Real.dist_eq]; refine ((abs_le (b := (Fintype.card ι : ℝ) ^ 2 * (ε / K))).mpr
    ⟨by linarith [hstep B A fun i j ↦ abs_sub_comm (A i j) (B i j) ▸ hAB i j],
     by linarith [hstep A B hAB]⟩).trans_lt ?_
  nlinarith [show (Fintype.card ι : ℝ) ^ 2 * (ε / K) = (K - 1) * (ε / K) by simp [K],
    mul_div_cancel₀ ε hK.ne', div_pos hε hK]

theorem measurable_minRayleigh : Measurable (minRayleigh (ι := ι)) :=
  continuous_minRayleigh.measurable
end NonemptyMinRayleigh
end MinRayleigh
end Matrix

namespace ProbabilityTheory
open EuclideanSpace (multiIndexFinset mem_multiIndexFinset monomialVec zeroMultiIndex
  continuous_monomialVec measurable_monomialVec)

section LPR
variable {d : ℕ}
local instance instLprNonemptyMultiIndexFinset (d p : ℕ) :
    Nonempty ↥(multiIndexFinset d p) := ⟨zeroMultiIndex d p⟩

private lemma mul_sum_sq_eq {ι : Type*} [Fintype ι] (w : ℝ) (c a : ι → ℝ) :
    w * (∑ s, c s * a s) ^ 2 = ∑ s, ∑ t, c s * c t * (w * a s * a t) := by
  simp only [sq, Finset.sum_mul, Finset.mul_sum]; congr 1; ext _; congr 1; ext _; ring

/-- Sample local polynomial Gram matrix at `x₀`. -/
def lprGramMatrix (K : EuclideanSpace ℝ (Fin d) → ℝ) (p n : ℕ) (h : ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (x₀ : EuclideanSpace ℝ (Fin d)) :
    Matrix (↥(multiIndexFinset d p)) (↥(multiIndexFinset d p)) ℝ :=
  ((n : ℝ) * h ^ d)⁻¹ • ∑ i : Fin n, K (h⁻¹ • (X i - x₀)) • Matrix.vecMulVec
    (monomialVec d p (h⁻¹ • (X i - x₀))) (monomialVec d p (h⁻¹ • (X i - x₀)))
section LPRGramExplicit
variable (K : EuclideanSpace ℝ (Fin d) → ℝ) (p n : ℕ) (h : ℝ)
  (X : Fin n → EuclideanSpace ℝ (Fin d)) (x₀ : EuclideanSpace ℝ (Fin d))
theorem lprGramMatrix_def : lprGramMatrix K p n h X x₀ = ((n : ℝ) * h ^ d)⁻¹ • ∑ i : Fin n,
    K (h⁻¹ • (X i - x₀)) • Matrix.vecMulVec (monomialVec d p (h⁻¹ • (X i - x₀)))
      (monomialVec d p (h⁻¹ • (X i - x₀))) := by rfl

@[simp, grind =] theorem lprGramMatrix_apply (s t : ↥(multiIndexFinset d p)) :
    lprGramMatrix K p n h X x₀ s t = ((n : ℝ) * h ^ d)⁻¹ * ∑ i : Fin n,
      K (h⁻¹ • (X i - x₀)) * monomialVec d p (h⁻¹ • (X i - x₀)) s *
        monomialVec d p (h⁻¹ • (X i - x₀)) t := by
  simp [lprGramMatrix_def, Matrix.smul_apply, Matrix.sum_apply, Matrix.vecMulVec_apply, mul_assoc]

private lemma lprGramMatrix_mulVec_apply (c : ↥(multiIndexFinset d p) → ℝ)
    (s : ↥(multiIndexFinset d p)) :
    (lprGramMatrix K p n h X x₀ *ᵥ c) s = ((n : ℝ) * h ^ d)⁻¹ * ∑ i : Fin n,
      K (h⁻¹ • (X i - x₀)) * (∑ t, c t * monomialVec d p (h⁻¹ • (X i - x₀)) t) *
        monomialVec d p (h⁻¹ • (X i - x₀)) s := by
  simp only [mulVec, dotProduct, lprGramMatrix_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]; congr 1; ext _; congr 1; ext _; ring

theorem lprGramMatrix_transpose :
    (lprGramMatrix K p n h X x₀)ᵀ = lprGramMatrix K p n h X x₀ := by
  ext s t; simp only [Matrix.transpose_apply, lprGramMatrix_apply]; congr 2; ext _; ring

theorem lprGramMatrix_isHermitian : (lprGramMatrix K p n h X x₀).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (lprGramMatrix_transpose K p n h X x₀)

/-- Quadratic form evaluation for `lprGramMatrix`. -/
theorem lprGramMatrix_dotProduct_mulVec (c : ↥(multiIndexFinset d p) → ℝ) :
    c ⬝ᵥ ((lprGramMatrix K p n h X x₀) *ᵥ c) = ((n : ℝ) * h ^ d)⁻¹ * ∑ i : Fin n,
      K (h⁻¹ • (X i - x₀)) * (∑ s, c s * monomialVec d p (h⁻¹ • (X i - x₀)) s) ^ 2 := by
  simp only [dotProduct, lprGramMatrix_mulVec_apply]
  simp_rw [mul_left_comm _ ((n : ℝ) * h ^ d)⁻¹, ← Finset.mul_sum]; congr 1
  simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
  simp only [Finset.sum_mul, Finset.mul_sum, mul_sum_sq_eq]; congr 1; ext _; congr 1; ext _; ring
end LPRGramExplicit
private lemma lprGramMatrix_posDef {K : EuclideanSpace ℝ (Fin d) → ℝ} {p n : ℕ} {h lam0 : ℝ}
    {X : Fin n → EuclideanSpace ℝ (Fin d)} {x₀ : EuclideanSpace ℝ (Fin d)} (hlam : 0 < lam0)
    (hmin : lam0 ≤ (lprGramMatrix K p n h X x₀).minRayleigh) :
    (lprGramMatrix K p n h X x₀).PosDef := Matrix.posDef_of_isHermitian_minRayleigh_pos
  (lprGramMatrix_isHermitian K p n h X x₀) (hlam.trans_le hmin)

theorem lprGramMatrix_posSemidef {K : EuclideanSpace ℝ (Fin d) → ℝ} (hK : ∀ u, 0 ≤ K u)
    (p n : ℕ) {h : ℝ} (hh : 0 ≤ h) (X : Fin n → EuclideanSpace ℝ (Fin d))
    (x₀ : EuclideanSpace ℝ (Fin d)) : (lprGramMatrix K p n h X x₀).PosSemidef :=
  .of_dotProduct_mulVec_nonneg (lprGramMatrix_isHermitian K p n h X x₀) fun c ↦ by
    rw [star_trivial, lprGramMatrix_dotProduct_mulVec]; exact mul_nonneg (by positivity)
      (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (hK _) (sq_nonneg _))

private lemma measurable_lprGramMatrix_of {α : Type*} [MeasurableSpace α]
    {K : EuclideanSpace ℝ (Fin d) → ℝ} (hK : Measurable K) (p n : ℕ) (h : ℝ)
    {X : α → Fin n → EuclideanSpace ℝ (Fin d)} {x₀ : α → EuclideanSpace ℝ (Fin d)}
    (hX : Measurable X) (hx₀ : Measurable x₀) :
    Measurable (fun a ↦ lprGramMatrix K p n h (X a) (x₀ a)) :=
  Matrix.measurable_iff.mpr fun s t ↦ by
    simp only [lprGramMatrix_apply]
    refine measurable_const.mul (Finset.measurable_sum _ fun i _ ↦
      let harg := (((measurable_pi_apply i).comp hX).sub hx₀).const_smul h⁻¹
      ((hK.comp harg).mul ((measurable_pi_apply s).comp ((measurable_monomialVec d p).comp
        harg))).mul ((measurable_pi_apply t).comp ((measurable_monomialVec d p).comp harg)))

/-- Joint Borel measurability of `lprGramMatrix K p n h` in `(X, x₀)`. -/
theorem measurable_lprGramMatrix {K : EuclideanSpace ℝ (Fin d) → ℝ} (hK : Measurable K)
    (p n : ℕ) (h : ℝ) :
    Measurable (fun q : (Fin n → EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) ↦
      lprGramMatrix K p n h q.1 q.2) :=
  measurable_lprGramMatrix_of hK p n h measurable_fst measurable_snd

/-- Population local polynomial Gram matrix at `x₀` for design distribution `P_X`. -/
def lprPopulationGram (K : EuclideanSpace ℝ (Fin d) → ℝ) (p : ℕ) (h : ℝ)
    (P_X : Measure (EuclideanSpace ℝ (Fin d))) (x₀ : EuclideanSpace ℝ (Fin d)) :
    Matrix (↥(multiIndexFinset d p)) (↥(multiIndexFinset d p)) ℝ :=
  Matrix.of fun s t ↦ (h ^ d)⁻¹ * ∫ x, K (h⁻¹ • (x - x₀)) *
    monomialVec d p (h⁻¹ • (x - x₀)) s * monomialVec d p (h⁻¹ • (x - x₀)) t ∂P_X
section LPRPopExplicit
variable (K : EuclideanSpace ℝ (Fin d) → ℝ) (p : ℕ) (h : ℝ)
  (P_X : Measure (EuclideanSpace ℝ (Fin d))) (x₀ : EuclideanSpace ℝ (Fin d))
theorem lprPopulationGram_def : lprPopulationGram K p h P_X x₀ = Matrix.of fun s t ↦ (h ^ d)⁻¹ *
    ∫ x, K (h⁻¹ • (x - x₀)) * monomialVec d p (h⁻¹ • (x - x₀)) s *
      monomialVec d p (h⁻¹ • (x - x₀)) t ∂P_X := by rfl

@[simp, grind =] theorem lprPopulationGram_apply (s t : ↥(multiIndexFinset d p)) :
    lprPopulationGram K p h P_X x₀ s t = (h ^ d)⁻¹ * ∫ x, K (h⁻¹ • (x - x₀)) *
      monomialVec d p (h⁻¹ • (x - x₀)) s * monomialVec d p (h⁻¹ • (x - x₀)) t ∂P_X := by rfl

theorem lprPopulationGram_transpose :
    (lprPopulationGram K p h P_X x₀)ᵀ = lprPopulationGram K p h P_X x₀ := by
  ext s t; simp only [Matrix.transpose_apply, lprPopulationGram_apply]; congr 2; ext _; ring

theorem lprPopulationGram_isHermitian : (lprPopulationGram K p h P_X x₀).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (lprPopulationGram_transpose K p h P_X x₀)
end LPRPopExplicit
/-- Quadratic form identity for `lprPopulationGram` under integrability of weighted monomials. -/
theorem lprPopulationGram_dotProduct_mulVec {K : EuclideanSpace ℝ (Fin d) → ℝ} {p : ℕ} {h : ℝ}
    {P_X : Measure (EuclideanSpace ℝ (Fin d))} {x₀ : EuclideanSpace ℝ (Fin d)}
    (hint : ∀ s t, Integrable (fun x ↦ K (h⁻¹ • (x - x₀)) *
      monomialVec d p (h⁻¹ • (x - x₀)) s * monomialVec d p (h⁻¹ • (x - x₀)) t) P_X)
    (c : ↥(multiIndexFinset d p) → ℝ) :
    c ⬝ᵥ (lprPopulationGram K p h P_X x₀ *ᵥ c) = (h ^ d)⁻¹ * ∫ x, K (h⁻¹ • (x - x₀)) *
      (∑ s, c s * monomialVec d p (h⁻¹ • (x - x₀)) s) ^ 2 ∂P_X := by
  have hint' s t := (hint s t).const_mul (c s * c t)
  simp only [dotProduct, mulVec, lprPopulationGram_apply, Finset.mul_sum]
  trans (h ^ d)⁻¹ * ∑ s, ∑ t, ∫ x, c s * c t * (K (h⁻¹ • (x - x₀)) *
      monomialVec d p (h⁻¹ • (x - x₀)) s * monomialVec d p (h⁻¹ • (x - x₀)) t) ∂P_X
  · rw [Finset.mul_sum]; simp_rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ by rw [integral_const_mul]; ring
  · simp_rw [← integral_finsetSum _ fun t _ ↦ hint' _ t]
    rw [← integral_finsetSum _ fun s _ ↦ integrable_finsetSum _ fun t _ ↦ hint' s t]
    exact congrArg _ (integral_congr_ae (ae_of_all _ fun _ ↦ (mul_sum_sq_eq _ _ _).symm))

private lemma continuous_monomialPoly (d p : ℕ) (c : ↥(multiIndexFinset d p) → ℝ) :
    Continuous (fun u ↦ ∑ s, c s * monomialVec d p u s) := continuous_finsetSum _ fun s _ ↦
  continuous_const.mul ((continuous_apply s).comp (continuous_monomialVec d p))

/-- Local polynomial regression weight `w_i(x₀)` with eigenvalue threshold `lam0`. -/
def lprWeight (K : EuclideanSpace ℝ (Fin d) → ℝ) (p n : ℕ) (h lam0 : ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (x₀ : EuclideanSpace ℝ (Fin d)) (i : Fin n) : ℝ :=
  if 0 < lam0 ∧ 0 < h ∧ 0 < n ∧ lam0 ≤ (lprGramMatrix K p n h X x₀).minRayleigh then
    ((n : ℝ) * h ^ d)⁻¹ * K (h⁻¹ • (X i - x₀)) * (((lprGramMatrix K p n h X x₀)⁻¹ *ᵥ
      monomialVec d p (h⁻¹ • (X i - x₀))) (zeroMultiIndex d p)) else 0
section LprWeightExplicit
variable (K : EuclideanSpace ℝ (Fin d) → ℝ) (p n : ℕ) (h lam0 : ℝ)
  (X : Fin n → EuclideanSpace ℝ (Fin d)) (x₀ : EuclideanSpace ℝ (Fin d))
theorem lprWeight_def : lprWeight K p n h lam0 X x₀ = fun i ↦
    if 0 < lam0 ∧ 0 < h ∧ 0 < n ∧ lam0 ≤ (lprGramMatrix K p n h X x₀).minRayleigh then
      ((n : ℝ) * h ^ d)⁻¹ * K (h⁻¹ • (X i - x₀)) * (((lprGramMatrix K p n h X x₀)⁻¹ *ᵥ
        monomialVec d p (h⁻¹ • (X i - x₀))) (zeroMultiIndex d p)) else 0 := by rfl

@[simp, grind =] theorem lprWeight_apply (i : Fin n) :
    lprWeight K p n h lam0 X x₀ i =
      if 0 < lam0 ∧ 0 < h ∧ 0 < n ∧ lam0 ≤ (lprGramMatrix K p n h X x₀).minRayleigh then
        ((n : ℝ) * h ^ d)⁻¹ * K (h⁻¹ • (X i - x₀)) * (((lprGramMatrix K p n h X x₀)⁻¹ *ᵥ
          monomialVec d p (h⁻¹ • (X i - x₀))) (zeroMultiIndex d p)) else 0 := by rfl
end LprWeightExplicit
/-- Local polynomial regression estimator `m̂_{K, p, h}(x₀)` with eigenvalue threshold `lam0`. -/
def lprEstimator (K : EuclideanSpace ℝ (Fin d) → ℝ) (p n : ℕ) (h lam0 : ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (Y : Fin n → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if 0 < lam0 ∧ 0 < h ∧ 0 < n ∧ lam0 ≤ (lprGramMatrix K p n h X x₀).minRayleigh then
    (((lprGramMatrix K p n h X x₀)⁻¹ *ᵥ (fun s ↦ ((n : ℝ) * h ^ d)⁻¹ * ∑ i : Fin n,
      Y i * K (h⁻¹ • (X i - x₀)) * monomialVec d p (h⁻¹ • (X i - x₀)) s))
      (zeroMultiIndex d p)) else 0
section LprEstimatorExplicit
variable (K : EuclideanSpace ℝ (Fin d) → ℝ) (p n : ℕ) (h lam0 : ℝ)
  (X : Fin n → EuclideanSpace ℝ (Fin d)) (Y : Fin n → ℝ)
theorem lprEstimator_def : lprEstimator K p n h lam0 X Y = fun x₀ ↦
    if 0 < lam0 ∧ 0 < h ∧ 0 < n ∧ lam0 ≤ (lprGramMatrix K p n h X x₀).minRayleigh then
      (((lprGramMatrix K p n h X x₀)⁻¹ *ᵥ (fun s ↦ ((n : ℝ) * h ^ d)⁻¹ * ∑ i : Fin n,
        Y i * K (h⁻¹ • (X i - x₀)) * monomialVec d p (h⁻¹ • (X i - x₀)) s))
        (zeroMultiIndex d p)) else 0 := by rfl

@[simp, grind =] theorem lprEstimator_apply (x₀ : EuclideanSpace ℝ (Fin d)) :
    lprEstimator K p n h lam0 X Y x₀ =
      if 0 < lam0 ∧ 0 < h ∧ 0 < n ∧ lam0 ≤ (lprGramMatrix K p n h X x₀).minRayleigh then
        (((lprGramMatrix K p n h X x₀)⁻¹ *ᵥ (fun s ↦ ((n : ℝ) * h ^ d)⁻¹ * ∑ i : Fin n,
          Y i * K (h⁻¹ • (X i - x₀)) * monomialVec d p (h⁻¹ • (X i - x₀)) s))
          (zeroMultiIndex d p)) else 0 := by rfl

/-- Linear smoother representation:
`lprEstimator ... = ∑ i, lprWeight ... i * Y i`. -/
theorem lprEstimator_eq_sum_weights (x₀ : EuclideanSpace ℝ (Fin d)) :
    lprEstimator K p n h lam0 X Y x₀ =
      ∑ i : Fin n, lprWeight K p n h lam0 X x₀ i * Y i := by
  rw [lprEstimator_apply]; split_ifs with hcond
  · simp only [lprWeight_apply, ite_eq_left_iff.mpr fun hn ↦ absurd hcond hn, mulVec,
      dotProduct, Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  · simp [lprWeight_apply, hcond]
end LprEstimatorExplicit
section LPRTheorems
variable {K : EuclideanSpace ℝ (Fin d) → ℝ} {p n : ℕ} {h lam0 : ℝ}
  {X : Fin n → EuclideanSpace ℝ (Fin d)}
/-- Weighted least-squares optimality: whenever the eigenvalue threshold holds, `c = B⁻¹ *ᵥ b`
uniquely minimizes the kernel-weighted squared residuals and its intercept equals
`lprEstimator`. -/
theorem lprEstimator_minimizes_wls (Y : Fin n → ℝ) {x₀ : EuclideanSpace ℝ (Fin d)}
    (hlam : 0 < lam0) (hh : 0 < h) (hn : 0 < n)
    (hmin : lam0 ≤ (lprGramMatrix K p n h X x₀).minRayleigh) :
    let B := lprGramMatrix K p n h X x₀
    let b : ↥(multiIndexFinset d p) → ℝ := fun s ↦ ((n : ℝ) * h ^ d)⁻¹ *
      ∑ i : Fin n, Y i * K (h⁻¹ • (X i - x₀)) * monomialVec d p (h⁻¹ • (X i - x₀)) s
    let c := B⁻¹ *ᵥ b
    lprEstimator K p n h lam0 X Y x₀ = c (zeroMultiIndex d p) ∧
      (∀ c' : ↥(multiIndexFinset d p) → ℝ, ∑ i : Fin n, K (h⁻¹ • (X i - x₀)) *
          (Y i - ∑ s, c s * monomialVec d p (h⁻¹ • (X i - x₀)) s) ^ 2 ≤ ∑ i : Fin n,
          K (h⁻¹ • (X i - x₀)) * (Y i - ∑ s, c' s * monomialVec d p (h⁻¹ • (X i - x₀)) s) ^ 2) ∧
      (∀ c' : ↥(multiIndexFinset d p) → ℝ, ∑ i : Fin n, K (h⁻¹ • (X i - x₀)) *
          (Y i - ∑ s, c' s * monomialVec d p (h⁻¹ • (X i - x₀)) s) ^ 2 ≤ ∑ i : Fin n,
          K (h⁻¹ • (X i - x₀)) * (Y i - ∑ s, c s * monomialVec d p (h⁻¹ • (X i - x₀)) s) ^ 2 →
        c' = c) := by classical
  dsimp only; let u i := h⁻¹ • (X i - x₀); let φ := monomialVec d p
  set B := lprGramMatrix K p n h X x₀; have hnh : 0 < (n : ℝ) * h ^ d := by positivity
  set b := fun s ↦ ((n : ℝ) * h ^ d)⁻¹ * ∑ i, Y i * K (u i) * φ (u i) s; set c := B⁻¹ *ᵥ b
  have horth s : ∑ i, K (u i) * (Y i - ∑ t, c t * φ (u i) t) * φ (u i) s = 0 := by
    have hs := (lprGramMatrix_mulVec_apply K p n h X x₀ c s).symm.trans
      (congrFun (posDef_mulVec_inv (lprGramMatrix_posDef hlam hmin) b) s)
    rw [← sub_eq_zero.mpr (mul_left_cancel₀ (inv_ne_zero hnh.ne') hs).symm,
      ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by dsimp [b]; ring
  have hquad c' : ∑ i, K (u i) * (Y i - ∑ s, c' s * φ (u i) s) ^ 2 = ∑ i, K (u i) *
      (Y i - ∑ s, c s * φ (u i) s) ^ 2 + (n : ℝ) * h ^ d * ((c' - c) ⬝ᵥ (B *ᵥ (c' - c))) := by
    let res i := Y i - ∑ s, c s * φ (u i) s; let df i := ∑ s, (c' - c) s * φ (u i) s
    have hcross : ∑ i, K (u i) * res i * df i = 0 := by
      simp_rw [df, Finset.mul_sum, mul_left_comm (K (u _) * res _)]; rw [Finset.sum_comm]
      exact Finset.sum_eq_zero fun s _ ↦ by rw [← Finset.mul_sum, horth s, mul_zero]
    rw [lprGramMatrix_dotProduct_mulVec, ← mul_assoc, mul_inv_cancel₀ hnh.ne', one_mul]
    simp_rw [show ∀ i, K (u i) * (Y i - ∑ s, c' s * φ (u i) s) ^ 2 = K (u i) * res i ^ 2 +
      K (u i) * df i ^ 2 - 2 * (K (u i) * res i * df i) from fun i ↦ by
      simp [res, df, sub_mul, Finset.sum_sub_distrib]; ring, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, ← Finset.mul_sum, hcross]; dsimp [u, φ, res, df]; ring
  refine ⟨by simp [lprEstimator_apply, hlam, hh, hn, hmin, c, B, b, u, φ],
    fun c' ↦ by linarith [hquad c', mul_nonneg hnh.le ((mul_nonneg hlam.le (Finset.sum_nonneg
      fun _ _ ↦ sq_nonneg _)).trans (Matrix.le_minRayleigh_iff_mulVec.mp hmin (c' - c)))],
    fun c' hle ↦ by_contra fun hne ↦ by
      obtain ⟨s, hs⟩ := Function.ne_iff.mp (sub_ne_zero.mpr hne)
      linarith [hquad c', mul_pos hnh (lt_of_lt_of_le (mul_pos hlam (Finset.sum_pos' (fun _ _ ↦
        sq_nonneg _) ⟨s, Finset.mem_univ s, sq_pos_of_ne_zero hs⟩))
        (Matrix.le_minRayleigh_iff_mulVec.mp hmin (c' - c)))]⟩

/-- Exact polynomial reproduction for `Q x = ∑ s, c s * monomialVec d p (h⁻¹ • (x - x₀)) s`. -/
theorem lprEstimator_reproduces_poly {x₀ : EuclideanSpace ℝ (Fin d)} (hlam : 0 < lam0)
    (hh : 0 < h) (hn : 0 < n) (hmin : lam0 ≤ (lprGramMatrix K p n h X x₀).minRayleigh)
    (c : ↥(multiIndexFinset d p) → ℝ) :
    let Q : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ∑ s, c s * monomialVec d p (h⁻¹ • (x - x₀)) s
    lprEstimator K p n h lam0 X (fun i ↦ Q (X i)) x₀ = Q x₀ ∧
      Q x₀ = c (zeroMultiIndex d p) := by classical
  have hQ0 : (∑ s, c s * monomialVec d p (h⁻¹ • (x₀ - x₀)) s) = c (zeroMultiIndex d p) := by
    simp [-EuclideanSpace.monomialVec_apply, EuclideanSpace.monomialVec_zero_eval]
  refine ⟨?_, hQ0⟩; dsimp only; set B := lprGramMatrix K p n h X x₀
  rw [hQ0, lprEstimator_apply, ite_eq_left_iff.mpr fun h' ↦ absurd ⟨hlam, hh, hn, hmin⟩ h',
    show (fun s ↦ ((n : ℝ) * h ^ d)⁻¹ * ∑ i : Fin n, (∑ t, c t * monomialVec d p (h⁻¹ •
      (X i - x₀)) t) * K (h⁻¹ • (X i - x₀)) * monomialVec d p (h⁻¹ • (X i - x₀)) s) = B *ᵥ c from
    funext fun s ↦ (lprGramMatrix_mulVec_apply K p n h X x₀ c s).symm ▸ congrArg _
      (Finset.sum_congr rfl fun _ _ ↦ by ring), mulVec_mulVec, Matrix.nonsing_inv_mul B
    ((Matrix.isUnit_iff_isUnit_det B).mp (lprGramMatrix_posDef hlam hmin).isUnit), one_mulVec]

/-- Under the eigenvalue threshold, the local polynomial weights sum to `1`. -/
theorem sum_lprWeight_eq_one {x₀ : EuclideanSpace ℝ (Fin d)} (hlam : 0 < lam0) (hh : 0 < h)
    (hn : 0 < n) (hmin : lam0 ≤ (lprGramMatrix K p n h X x₀).minRayleigh) :
    ∑ i : Fin n, lprWeight K p n h lam0 X x₀ i = 1 := by classical
  have h := lprEstimator_reproduces_poly hlam hh hn hmin (Pi.single (zeroMultiIndex d p) 1)
  simpa [Pi.single_apply] using (lprEstimator_eq_sum_weights ..).symm.trans (h.1.trans h.2)
end LPRTheorems
/-- Kernel-weighted Cauchy–Schwarz bound on `∑ i, |lprWeight ... i| * v i` for
nonnegative `v`. -/
theorem sum_abs_lprWeight_mul_nonneg {K : EuclideanSpace ℝ (Fin d) → ℝ} {p n : ℕ}
    {h lam0 : ℝ} (hlam : 0 < lam0) (hh : 0 < h) (hK : ∀ u, 0 ≤ K u)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (x₀ : EuclideanSpace ℝ (Fin d))
    {v : Fin n → ℝ} (hv : ∀ i, 0 ≤ v i) :
    ∑ i : Fin n, |lprWeight K p n h lam0 X x₀ i| * v i ≤
      Real.sqrt (lam0⁻¹ * (((n : ℝ) * h ^ d)⁻¹ *
        ∑ i : Fin n, K (h⁻¹ • (X i - x₀)) * v i ^ 2)) := by classical
  by_cases hcond : 0 < lam0 ∧ 0 < h ∧ 0 < n ∧ lam0 ≤ (lprGramMatrix K p n h X x₀).minRayleigh
  · set B := lprGramMatrix K p n h X x₀; let u i := h⁻¹ • (X i - x₀); let φ := monomialVec d p
    let z := zeroMultiIndex d p; let e₀ : _ → ℝ := Pi.single z 1; let c₀ := B⁻¹ *ᵥ e₀
    have hnh : 0 < (n : ℝ) * h ^ d := by have := hcond.2.2.1; positivity
    have hdot : c₀ ⬝ᵥ (B *ᵥ c₀) = c₀ z := by
      rw [posDef_mulVec_inv (lprGramMatrix_posDef hlam hcond.2.2.2) e₀]; simp [e₀]
    have hc0 : c₀ z ≤ lam0⁻¹ := by
      have := hdot ▸ (mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _)
        (Finset.mem_univ z)) hlam.le).trans (Matrix.le_minRayleigh_iff_mulVec.mp hcond.2.2.2 c₀)
      nlinarith [inv_pos.mpr hlam, mul_inv_cancel₀ hlam.ne']
    have hw i : lprWeight K p n h lam0 X x₀ i =
        ((n : ℝ) * h ^ d)⁻¹ * K (u i) * (c₀ ⬝ᵥ φ (u i)) := by
      rw [lprWeight_apply, ite_eq_left_iff.mpr fun hn' ↦ absurd hcond hn', show (B⁻¹ *ᵥ
        φ (u i)) z = e₀ ⬝ᵥ (B⁻¹ *ᵥ φ (u i)) by simp [e₀], Matrix.dotProduct_mulVec,
        ← Matrix.mulVec_transpose, Matrix.transpose_nonsing_inv, lprGramMatrix_transpose]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun i ↦ Real.sqrt (K (u i)) * |c₀ ⬝ᵥ φ (u i)|) (fun i ↦ Real.sqrt (K (u i)) * v i)
    simp only [mul_pow, Real.sq_sqrt (hK _), sq_abs, show ∑ i, K (u i) * (c₀ ⬝ᵥ φ (u i)) ^ 2 =
      (n : ℝ) * h ^ d * c₀ z by rw [← hdot, lprGramMatrix_dotProduct_mulVec, ← mul_assoc,
      mul_inv_cancel₀ hnh.ne', one_mul]; rfl] at hcs
    refine (Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (abs_nonneg _)
      (hv _))).symm.trans_le (Real.sqrt_le_sqrt (by
      rw [show ∑ i, |lprWeight K p n h lam0 X x₀ i| * v i = ((n : ℝ) * h ^ d)⁻¹ *
          ∑ i, (Real.sqrt (K (u i)) * |c₀ ⬝ᵥ φ (u i)|) * (Real.sqrt (K (u i)) * v i) from by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hw i, abs_mul, abs_mul, abs_of_nonneg (inv_nonneg.mpr hnh.le),
          abs_of_nonneg (hK _), mul_mul_mul_comm, Real.mul_self_sqrt (hK _)]; ring, mul_pow]
      exact (mul_le_mul_of_nonneg_left hcs (sq_nonneg _)).trans ((mul_le_mul_of_nonneg_right hc0
        (mul_nonneg (inv_nonneg.mpr hnh.le) (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (hK _)
          (sq_nonneg _)))).trans_eq' (by dsimp [u]; field_simp [hnh.ne']))))
  · simp [lprWeight_apply, hcond, Real.sqrt_nonneg]

/-- Sum of squared local polynomial weights bound:
`∑ i, lprWeight K p n h lam0 X x₀ i ^ 2 ≤ supK / (lam0 * n * h ^ d)`. -/
theorem sum_sq_lprWeight_le {K : EuclideanSpace ℝ (Fin d) → ℝ} {p n : ℕ}
    {h lam0 supK : ℝ} (hlam : 0 < lam0) (hh : 0 < h) (hK : ∀ u, 0 ≤ K u)
    (hsup : ∀ u, K u ≤ supK) (X : Fin n → EuclideanSpace ℝ (Fin d))
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    ∑ i : Fin n, lprWeight K p n h lam0 X x₀ i ^ 2 ≤ supK / (lam0 * (n : ℝ) * h ^ d) := by
  let w := lprWeight K p n h lam0 X x₀
  rcases eq_or_lt_of_le (Finset.sum_nonneg fun i _ ↦ sq_nonneg (w i)) with h0 | hpos
  · exact h0 ▸ div_nonneg ((hK 0).trans (hsup 0)) (by positivity)
  · have hbd : lam0⁻¹ * (((n : ℝ) * h ^ d)⁻¹ * ∑ i, K (h⁻¹ • (X i - x₀)) * |w i| ^ 2) ≤
        (supK / (lam0 * (n : ℝ) * h ^ d)) * ∑ i, w i ^ 2 := (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (g := fun i ↦ supK * w i ^ 2) fun i _ ↦
        (mul_le_mul_of_nonneg_right (hsup _) (sq_nonneg |w i|)).trans_eq (congrArg _ (sq_abs _)))
        (by positivity)) (by positivity)).trans_eq (by simp_rw [← Finset.mul_sum]; ring)
    exact le_of_mul_le_mul_right (by linarith [(pow_le_pow_left₀ hpos.le (((show ∑ i, w i ^ 2 =
      ∑ i, |w i| * |w i| by simp [sq]).trans_le (sum_abs_lprWeight_mul_nonneg hlam hh hK
      X x₀ fun _ ↦ abs_nonneg _)).trans (Real.sqrt_le_sqrt hbd)) 2).trans_eq (Real.sq_sqrt
      (mul_nonneg (div_nonneg ((hK 0).trans (hsup 0)) (by positivity)) hpos.le))]) hpos

/-- Standard Cauchy–Schwarz bound on `∑ i, |lprWeight ... i| * |u i|` against `supK`. -/
theorem sum_abs_lprWeight_mul_le {K : EuclideanSpace ℝ (Fin d) → ℝ} {p n : ℕ}
    {h lam0 supK : ℝ} (hlam : 0 < lam0) (hh : 0 < h) (hK : ∀ u, 0 ≤ K u)
    (hsup : ∀ u, K u ≤ supK) (X : Fin n → EuclideanSpace ℝ (Fin d))
    (x₀ : EuclideanSpace ℝ (Fin d)) (u : Fin n → ℝ) :
    ∑ i : Fin n, |lprWeight K p n h lam0 X x₀ i| * |u i| ≤
      Real.sqrt (supK / (lam0 * (n : ℝ) * h ^ d)) * Real.sqrt (∑ i : Fin n, u i ^ 2) := by
  have hsup0 : 0 ≤ supK := (hK 0).trans (hsup 0); rw [← Real.sqrt_mul (by positivity)]
  refine Real.le_sqrt_of_sq_le ((Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i ↦ |lprWeight K p n h lam0 X x₀ i|) (fun i ↦ |u i|)).trans ?_)
  simpa only [sq_abs] using mul_le_mul_of_nonneg_right
    (sum_sq_lprWeight_le hlam hh hK hsup X x₀) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

private lemma measurable_matrix_inv_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : Type*} [MeasurableSpace α] {M : α → Matrix ι ι ℝ} {v : α → ι → ℝ}
    (hM : Measurable M) (hv : Measurable v) (i : ι) : Measurable (fun a ↦ ((M a)⁻¹ *ᵥ v a) i) :=
  Finset.measurable_sum _ fun j _ ↦ (((Matrix.measurable_iff.mpr fun s t ↦ by
    simp_rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
    exact (measurable_inv.comp (continuous_id.matrix_det (n := ι)).measurable).mul
      (continuous_id.matrix_adjugate.matrix_elem s t).measurable).comp hM).eval_matrix
    (i := i) (j := j)).mul ((measurable_pi_apply j).comp hv)

/-- Joint Borel measurability of `lprEstimator K p n h lam0` in `(X, Y, x₀)`. -/
theorem measurable_lprEstimator {K : EuclideanSpace ℝ (Fin d) → ℝ} (hK : Measurable K)
    (p n : ℕ) (h lam0 : ℝ) :
    Measurable (fun q : (Fin n → EuclideanSpace ℝ (Fin d)) × (Fin n → ℝ) ×
        EuclideanSpace ℝ (Fin d) ↦ lprEstimator K p n h lam0 q.1 q.2.1 q.2.2) := by
  let Q := (Fin n → EuclideanSpace ℝ (Fin d)) × (Fin n → ℝ) × EuclideanSpace ℝ (Fin d)
  have hG := measurable_lprGramMatrix_of hK p n h (measurable_fst : Measurable (Prod.fst : Q → _))
    measurable_snd.snd
  simp only [lprEstimator_apply]
  refine Measurable.ite ?_ (measurable_matrix_inv_mulVec hG (measurable_pi_iff.mpr fun s ↦
    measurable_const.mul (Finset.measurable_sum _ fun i _ ↦
      let harg := (((measurable_pi_apply i).comp measurable_fst).sub
        measurable_snd.snd).const_smul h⁻¹
      (((measurable_pi_apply i).comp measurable_snd.fst).mul (hK.comp harg)).mul
        ((measurable_pi_apply s).comp ((measurable_monomialVec d p).comp harg)))) _)
    measurable_const
  simpa only [Set.ofPred_and, Function.comp_apply] using (MeasurableSet.const (0 < lam0)).inter <|
    (MeasurableSet.const (0 < h)).inter <| (MeasurableSet.const (0 < n)).inter
      (measurableSet_le measurable_const (Matrix.measurable_minRayleigh.comp hG))

private lemma mvp_continuous_eval {n : ℕ} (P : MvPolynomial (Fin n) ℝ) :
    Continuous (fun u : Fin n → ℝ ↦ MvPolynomial.eval u P) := by
  induction P using MvPolynomial.induction_on with
  | C _ => simpa using continuous_const
  | add _ _ hp hq => simp only [map_add]; exact hp.add hq
  | mul_X _ j hp => simp only [map_mul, MvPolynomial.eval_X]; exact hp.mul (continuous_apply j)

private lemma volume_pi_mvPolynomial_eval_eq_zero : ∀ (n : ℕ) (P : MvPolynomial (Fin n) ℝ),
    P ≠ 0 → (volume : Measure (Fin n → ℝ)) {u : Fin n → ℝ | MvPolynomial.eval u P = 0} = 0
  | 0, P, hP => by
    rw [MvPolynomial.eq_C_of_isEmpty P] at hP ⊢
    simp [show P.coeff 0 ≠ 0 from fun h ↦ hP (by simp [h])]
  | n + 1, P, hP => by
    let Q := MvPolynomial.finSuccEquiv ℝ n P
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0
    have hZm : MeasurableSet {u : Fin (n + 1) → ℝ | P.eval u = 0} :=
      (isClosed_eq (mvp_continuous_eval P) continuous_const).measurableSet
    rw [← (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0).symm.measure_preimage
      hZm.nullMeasurableSet, Measure.volume_eq_prod,
      Measure.prod_apply_symm (e.symm.measurable hZm)]
    refine lintegral_eq_zero_of_ae_eq_zero ?_
    filter_upwards [ae_iff.mpr (show volume {s | ¬(MvPolynomial.eval s Q.leadingCoeff ≠ 0)} = 0 by
      simpa only [not_not] using volume_pi_mvPolynomial_eval_eq_zero n _
        (Polynomial.leadingCoeff_ne_zero.mpr fun h ↦
          hP ((MvPolynomial.finSuccEquiv ℝ n).injective (by simp [Q, h]))))] with s hs
    rw [show (fun y ↦ (y, s)) ⁻¹' (e.symm ⁻¹' {u | P.eval u = 0}) = {y : ℝ | (Polynomial.map
      (MvPolynomial.eval s) Q).IsRoot y} from Set.ext fun y ↦ by simp [Polynomial.IsRoot, e,
        MeasurableEquiv.piFinSuccAbove_symm_apply, MvPolynomial.eval_eq_eval_mv_eval', Q]]
    exact (Polynomial.finite_setOfPred_isRoot fun h ↦ hs <| by
      simpa only [Polynomial.coeff_map, Polynomial.leadingCoeff, Polynomial.coeff_zero] using
        congrArg (fun f : Polynomial ℝ ↦ f.coeff Q.natDegree) h).measure_zero volume

private lemma volume_euclideanSpace_mvPolynomial_eval_eq_zero (d p : ℕ)
    {c : ↥(multiIndexFinset d p) → ℝ} (hc : ∑ s, c s ^ 2 = 1) : (volume :
      Measure (EuclideanSpace ℝ (Fin d))) {u | ∑ s, c s * monomialVec d p u s = 0} = 0 := by
  let e (s : ↥(multiIndexFinset d p)) : Fin d →₀ ℕ := Finsupp.equivFunOnFinite.symm s.1
  let P : MvPolynomial (Fin d) ℝ := ∑ s, MvPolynomial.monomial (e s) (c s)
  obtain ⟨s₀, hs₀⟩ : ∃ s₀, c s₀ ≠ 0 := by_contra fun h ↦ by
    push Not at h; exact one_ne_zero (hc.symm.trans (Finset.sum_eq_zero fun s _ ↦ by simp [h s]))
  have hP : P ≠ 0 := fun h0 ↦ hs₀ <| by
    simpa [P, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, show ∀ s, e s = e s₀ ↔ s = s₀
      from fun _ ↦ Finsupp.equivFunOnFinite.symm.injective.eq_iff.trans Subtype.ext_iff.symm]
      using congrArg (fun f : MvPolynomial (Fin d) ℝ ↦ f.coeff (e s₀)) h0
  rw [show {u : EuclideanSpace ℝ (Fin d) | ∑ s, c s * monomialVec d p u s = 0} =
      (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm ⁻¹' {x | MvPolynomial.eval x P = 0} from
      Set.ext fun u ↦ by
        simp only [Set.mem_ofPred_eq, Set.mem_preimage, P, map_sum, MvPolynomial.eval_monomial,
          EuclideanSpace.monomialVec_apply]
        simp_rw [Finsupp.prod_fintype _ _ fun _ ↦ pow_zero _]; rfl,
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).measure_preimage
      (isClosed_eq (mvp_continuous_eval P) continuous_const).measurableSet.nullMeasurableSet]
  exact volume_pi_mvPolynomial_eval_eq_zero d P hP

private lemma volume_closedBall_pos_and_lt_top (x : EuclideanSpace ℝ (Fin d)) {r : ℝ}
    (hr : 0 < r) : 0 < volume (Metric.closedBall x r) ∧ volume (Metric.closedBall x r) < ⊤ :=
  ⟨lt_of_lt_of_le (Metric.isOpen_ball.measure_pos volume ⟨x, Metric.mem_ball_self hr⟩)
    (measure_mono Metric.ball_subset_closedBall), (isCompact_closedBall x r).measure_lt_top⟩

private lemma exists_sphere_lower_bound (d p : ℕ) {c₀ rstar : ℝ} (hc₀ : 0 < c₀)
    (hr : 0 < rstar) : ∃ δ > 0, ∀ c : ↥(multiIndexFinset d p) → ℝ, ∑ s, c s ^ 2 = 1 →
      volume {u ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) rstar |
        |∑ s, c s * monomialVec d p u s| ≤ δ} ≤ ENNReal.ofReal (c₀ / 2) *
        volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) rstar) := by
  let ι := ↥(multiIndexFinset d p); let φ := monomialVec d p
  let B₀ := Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) rstar
  obtain ⟨hVpos, hVtop⟩ := volume_closedBall_pos_and_lt_top 0 hr
  let Cmon := (Fintype.card ι : ℝ) * (max 1 rstar) ^ p
  have hmon_bd u (hu : u ∈ B₀) (s : ι) : |φ u s| ≤ (max 1 rstar) ^ p :=
    (Finset.abs_prod _ _).trans_le <| ((Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _)
      fun j _ ↦ (abs_pow _ _).trans_le <| pow_le_pow_left₀ (abs_nonneg _) ((Real.norm_eq_abs _ ▸
      PiLp.norm_apply_le u j).trans ((dist_zero_right u ▸ Metric.mem_closedBall.mp hu).trans
      (le_max_right 1 rstar))) _).trans_eq (Finset.prod_pow_eq_pow_sum _ _ _)).trans
      (pow_le_pow_right₀ (le_max_left 1 rstar) (mem_multiIndexFinset.mp s.2))
  have hpt c (hc : ∑ s, c s ^ 2 = 1) : ∃ δc > 0, ∃ rc > 0, ∀ c' : ι → ℝ, c' ∈ Metric.ball c rc →
      volume {u ∈ B₀ | |∑ s, c' s * φ u s| ≤ δc} ≤ ENNReal.ofReal (c₀ / 2) * volume B₀ := by
    let P_c u := ∑ s, c s * φ u s; let A_c (k : ℕ) : Set _ := {u ∈ B₀ | |P_c u| ≤ 1 / (k + 1)}
    have hiInter : volume (⋂ k, A_c k) = 0 := measure_mono_null (fun u hu ↦ by_contra fun h ↦
      let ⟨k, hk⟩ := exists_nat_one_div_lt (abs_pos.mpr h)
      by linarith [(Set.mem_iInter.mp hu k).2])
      (volume_euclideanSpace_mvPolynomial_eval_eq_zero d p hc)
    obtain ⟨k, hk⟩ := ((hiInter ▸ tendsto_measure_iInter_atTop (s := A_c) (fun k ↦
      (isClosed_closedBall.inter (isClosed_le (continuous_monomialPoly d p c).abs
        continuous_const)).measurableSet.nullMeasurableSet) (fun _ _ _ _ hu ↦
        ⟨hu.1, hu.2.trans (one_div_le_one_div_of_le (by positivity) (by gcongr))⟩)
      ⟨0, ne_top_of_le_ne_top hVtop.ne (measure_mono fun _ h ↦ h.1)⟩).eventually (Iio_mem_nhds
        (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (half_pos hc₀)).ne' hVpos.ne'))).exists
    let δc := (1 : ℝ) / (2 * ((k : ℝ) + 1)); let rc := δc / (Cmon + 1)
    refine ⟨δc, by positivity, rc, by positivity, fun c' hc' ↦ (measure_mono fun u (hu : u ∈
      {u ∈ B₀ | |∑ s, c' s * φ u s| ≤ δc}) ↦ show u ∈ A_c k from ⟨hu.1, ?_⟩).trans hk.le⟩
    have hdiff : ∑ s : ι, |(c' s - c s) * φ u s| ≤ rc * Cmon := (Finset.sum_le_sum fun s _ ↦
      (abs_mul _ _).trans_le <| mul_le_mul ((norm_le_pi_norm (c' - c) s).trans
        (dist_eq_norm c' c ▸ (Metric.mem_ball.mp hc').le)) (hmon_bd u hu.1 s) (abs_nonneg _)
        (by positivity)).trans_eq (by simp [Cmon, Finset.sum_const, Finset.card_univ]; ring)
    have hPc : P_c u = (∑ s, c' s * φ u s) - ∑ s, (c' s - c s) * φ u s := by simp [P_c, sub_mul]
    exact (hPc ▸ (abs_sub _ _).trans (add_le_add hu.2 ((Finset.abs_sum_le_sum_abs _ _).trans
      (hdiff.trans ((mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
        (by positivity)).trans_eq (div_mul_cancel₀ _ (by positivity))))))).trans_eq
      (by dsimp [δc]; field_simp; ring)
  have hSph : IsCompact {c : ι → ℝ | ∑ s, c s ^ 2 = 1} :=
    (isCompact_closedBall 0 1).of_isClosed_subset
      (isClosed_eq (continuous_finsetSum _ fun s _ ↦ (continuous_apply s).pow 2) continuous_const)
      fun c hc ↦ Metric.mem_closedBall.mpr <| dist_zero_right c ▸ (pi_norm_le_iff_of_nonneg
        zero_le_one).mpr fun s ↦ Real.norm_eq_abs _ ▸ Matrix.abs_le_one_of_sum_sq_eq_one hc s
  choose δf hδf rcf hrcf hball using fun c : {c : ι → ℝ | ∑ s, c s ^ 2 = 1} ↦ hpt c.1 c.2
  obtain ⟨t, ht⟩ := hSph.elim_finite_subcover (fun c ↦ Metric.ball c.1 (rcf c))
    (fun _ ↦ Metric.isOpen_ball) fun c hc ↦ Set.mem_iUnion.mpr ⟨⟨c, hc⟩,
      Metric.mem_ball_self (hrcf _)⟩
  have hne : t.Nonempty := let ⟨_, hc0⟩ := Matrix.unitSphere_nonempty ι
    let ⟨c, hct, _⟩ := Set.mem_iUnion₂.mp (ht hc0); ⟨c, hct⟩
  exact ⟨t.inf' hne δf, (Finset.lt_inf'_iff hne).mpr fun c _ ↦ hδf c, fun c' hc' ↦
    let ⟨c, hct, hmem⟩ := Set.mem_iUnion₂.mp (ht hc')
    (by refine (measure_mono ?_).trans (hball c c' hmem)
        exact fun _ hu ↦ ⟨hu.1, hu.2.trans (Finset.inf'_le δf hct)⟩)⟩

/-- Boundedness and compact-support integrability of the population Gram integrand. -/
theorem integrable_lprPopulationGram_integrand_of_compact {K : EuclideanSpace ℝ (Fin d) → ℝ}
    {A : Set (EuclideanSpace ℝ (Fin d))} {P_X : Measure (EuclideanSpace ℝ (Fin d))}
    (hKm : Measurable K) (hKbd : ∃ supK : ℝ, ∀ u, |K u| ≤ supK) (hAcomp : IsCompact A)
    (hPAc : P_X Aᶜ = 0) (hPAfin : P_X A ≠ ⊤) (p : ℕ) (h : ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (s t : ↥(multiIndexFinset d p)) :
    Integrable (fun x ↦ K (h⁻¹ • (x - x₀)) *
      monomialVec d p (h⁻¹ • (x - x₀)) s * monomialVec d p (h⁻¹ • (x - x₀)) t) P_X := by
  obtain ⟨supK, hsup⟩ := hKbd; let arg x := h⁻¹ • (x - x₀)
  have harg : Continuous arg := (continuous_id.sub continuous_const).const_smul h⁻¹
  obtain ⟨M, hM⟩ := hAcomp.exists_bound_of_continuousOn (((continuous_apply s).comp
    ((continuous_monomialVec d p).comp harg)).mul ((continuous_apply t).comp
      ((continuous_monomialVec d p).comp harg))).continuousOn
  have hm := (measurable_monomialVec d p).comp harg.measurable
  refine Integrable.mono' ((integrable_indicator_iff hAcomp.measurableSet).mpr
    (integrableOn_const (C := supK * M) hPAfin)) (((hKm.comp harg.measurable).mul
      ((measurable_pi_apply s).comp hm)).mul ((measurable_pi_apply t).comp
      hm)).aestronglyMeasurable (Filter.Eventually.mono (compl_mem_ae_iff.mpr hPAc) fun x hx ↦ by
    rw [Set.indicator_of_mem (compl_compl A ▸ hx), Real.norm_eq_abs, mul_assoc, abs_mul]
    exact mul_le_mul (hsup _) (Real.norm_eq_abs _ ▸ hM x (compl_compl A ▸ hx))
      (abs_nonneg _) ((abs_nonneg _).trans (hsup 0)))

private lemma setLIntegral_ofReal_ge {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {S : Set α} (hS : MeasurableSet S) {g : α → ℝ} {c : ℝ} (hgc : ∀ x ∈ S, c ≤ g x) :
    ENNReal.ofReal c * μ S ≤ ∫⁻ x in S, ENNReal.ofReal (g x) ∂μ := (setLIntegral_const S
  _).symm.trans_le (setLIntegral_mono_ae' hS (ae_of_all _ fun _ hx ↦
    ENNReal.ofReal_le_ofReal (hgc _ hx)))

/-- Uniform positive lower bound on `(lprPopulationGram K p h P_X x₀).minRayleigh` for any
`(c₀, r₀)`-regular Borel set `A`, density `pX ≥ μmin` on `A`, `x₀ ∈ A`, and `h ∈ (0, 1]`. -/
theorem lprPopulationGram_minRayleigh_pos (d p : ℕ) {c₀ r₀ μmin : ℝ}
    (hc₀ : 0 < c₀) (hr₀ : 0 < r₀) (hμmin : 0 < μmin)
    {K : EuclideanSpace ℝ (Fin d) → ℝ} (hKnn : ∀ u, 0 ≤ K u)
    (hKlow : ∃ cK > 0, ∀ u, ‖u‖ ≤ cK → cK ≤ K u) :
    ∃ lam0 > 0, ∀ (A : Set (EuclideanSpace ℝ (Fin d))) (pX : EuclideanSpace ℝ (Fin d) → ℝ),
      MeasureTheory.IsRegularSet c₀ r₀ A → Measurable pX → (∀ x ∈ A, μmin ≤ pX x) →
      ∀ x₀ ∈ A, ∀ h ∈ Set.Ioc (0 : ℝ) 1,
      (∀ s t, Integrable (fun x ↦ K (h⁻¹ • (x - x₀)) *
        monomialVec d p (h⁻¹ • (x - x₀)) s * monomialVec d p (h⁻¹ • (x - x₀)) t)
        (volume.withDensity fun x ↦ ENNReal.ofReal (pX x))) →
      2 * lam0 ≤ (lprPopulationGram K p h
        (volume.withDensity fun x ↦ ENNReal.ofReal (pX x)) x₀).minRayleigh := by classical
  obtain ⟨cK, hcK, hKc⟩ := hKlow; let rstar := min r₀ cK; have hrstar := lt_min hr₀ hcK
  obtain ⟨δ, hδ, hsph⟩ := exists_sphere_lower_bound d p hc₀ hrstar
  obtain ⟨hVpos, hVtop⟩ := volume_closedBall_pos_and_lt_top (0 : EuclideanSpace ℝ (Fin d)) hrstar
  let V₀ := volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) rstar)
  let lam0 := (1 / 2 : ℝ) * (cK * δ ^ 2 * μmin * (c₀ / 2)) * V₀.toReal
  refine ⟨lam0, mul_pos (by positivity) (ENNReal.toReal_pos hVpos.ne' hVtop.ne),
    fun A pX hAreg _ hpX x₀ hx₀ h hh hint ↦ Matrix.le_minRayleigh_iff.mpr fun c hc ↦ ?_⟩
  have hh0 := hh.1; have hreg := isRegularSet_iff.mp hAreg
  rw [lprPopulationGram_dotProduct_mulVec hint c]; let Vh := ENNReal.ofReal (h ^ d) * V₀
  let B_x := Metric.closedBall x₀ (h * rstar); let P_c u := ∑ s, c s * monomialVec d p u s
  let E_x := {x ∈ B_x | |P_c (h⁻¹ • (x - x₀))| ≤ δ}; let S_x := (A ∩ B_x) \ E_x
  have hSxm : MeasurableSet S_x := (hreg.2.2.1.inter isClosed_closedBall.measurableSet).diff
    (isClosed_closedBall.inter (isClosed_le ((continuous_monomialPoly d p c).comp
      ((continuous_id.sub continuous_const).const_smul h⁻¹)).abs continuous_const)).measurableSet
  have hmem_Bx x : x ∈ B_x ↔ ‖h⁻¹ • (x - x₀)‖ ≤ rstar := by
    simp [B_x, dist_eq_norm, norm_smul, abs_of_pos hh0, inv_mul_le_iff₀ hh0]
  have hEx_le : volume E_x ≤ ENNReal.ofReal (c₀ / 2) * Vh := by
    rw [show E_x = (fun x ↦ (-x₀) + x) ⁻¹' (h • {u ∈ Metric.closedBall 0 rstar | |P_c u| ≤ δ})
      from by ext x; simp [E_x, hmem_Bx, Set.mem_smul_set_iff_inv_smul_mem₀ hh0.ne',
        neg_add_eq_sub, dist_zero_right], measure_preimage_add, Measure.addHaar_smul,
      finrank_euclideanSpace_fin, abs_of_nonneg (pow_nonneg hh0.le d)]
    exact (mul_le_mul_of_nonneg_left (hsph c hc) bot_le).trans_eq <| by dsimp only [Vh]; ring
  have hSx_vol : ENNReal.ofReal (c₀ / 2) * Vh ≤ volume S_x := (ENNReal.add_le_add_iff_right
    (by finiteness)).mp <| (show ENNReal.ofReal c₀ * Vh = ENNReal.ofReal (c₀ / 2) * Vh +
      ENNReal.ofReal (c₀ / 2) * Vh by rw [← add_mul, ← ENNReal.ofReal_add (by positivity)
        (by positivity), add_halves]) ▸ ((show volume B_x = Vh by simpa [B_x, V₀, Vh,
      finrank_euclideanSpace_fin] using Measure.addHaar_closedBall_mul_of_pos volume x₀ hh0 rstar
    ) ▸ hreg.2.2.2 x₀ hx₀ _ ⟨mul_pos hh0 hrstar, (mul_le_of_le_one_left hrstar.le hh.2).trans
      (min_le_left _ _)⟩).trans ((measure_mono (Set.subset_union_left.trans_eq
      Set.sdiff_union_self.symm)).trans ((measure_union_le _ _).trans (by gcongr)))
  refine (le_inv_mul_iff₀ (pow_pos hh0 d)).mpr ((ENNReal.ofReal_le_ofReal_iff (integral_nonneg
    fun _ ↦ mul_nonneg (hKnn _) (sq_nonneg _))).mp ((ofReal_integral_eq_lintegral_ofReal
      ((integrable_finsetSum _ fun s _ ↦ integrable_finsetSum _ fun t _ ↦
        (hint s t).const_mul (c s * c t)).congr (ae_of_all _ fun _ ↦ (mul_sum_sq_eq _ _ _).symm))
      (ae_of_all _ fun _ ↦ mul_nonneg (hKnn _) (sq_nonneg _))).symm ▸ ?_))
  have hvolEq : ENNReal.ofReal (h ^ d * (2 * lam0)) = ENNReal.ofReal (cK * δ ^ 2) *
      (ENNReal.ofReal μmin * (ENNReal.ofReal (c₀ / 2) * Vh)) := by
    dsimp only [Vh, V₀]; rw [← ENNReal.ofReal_toReal hVtop.ne]
    (repeat rw [← ENNReal.ofReal_mul (by positivity)]); congr 1; dsimp [lam0]; ring
  exact hvolEq ▸ (mul_le_mul_of_nonneg_left ((withDensity_apply _ hSxm).symm ▸
    (mul_le_mul_of_nonneg_left hSx_vol bot_le).trans (setLIntegral_ofReal_ge hSxm fun _ hx ↦
      hpX _ hx.1.1)) bot_le).trans ((setLIntegral_ofReal_ge hSxm fun x hx ↦ mul_le_mul
    (hKc _ (((hmem_Bx x).mp hx.1.2).trans (min_le_right _ _))) ((pow_le_pow_left₀ hδ.le
      (not_le.mp fun hle ↦ hx.2 ⟨hx.1.2, hle⟩).le 2).trans_eq (sq_abs _)) (sq_nonneg _)
    (hKnn _)).trans (setLIntegral_le_lintegral _ _))

/-- Uniform positive lower bound on `(lprPopulationGram K p h P_X x₀).minRayleigh` for any
`β`-regular kernel `K` and any strong-density measure `P_X`. -/
theorem lprPopulationGram_minRayleigh_pos_of_hasStrongDensity (d p : ℕ) {β c₀ r₀ μmin μmax : ℝ}
    (hc₀ : 0 < c₀) (hr₀ : 0 < r₀) (hμmin : 0 < μmin) {K : EuclideanSpace ℝ (Fin d) → ℝ}
    (hK : IsRegularKernel β K) :
    ∃ lam0 > 0, ∀ (P_X : Measure (EuclideanSpace ℝ (Fin d))),
      HasStrongDensity c₀ r₀ μmin μmax P_X →
      ∃ A : Set (EuclideanSpace ℝ (Fin d)), P_X A = 1 ∧ IsCompact A ∧
        MeasureTheory.IsRegularSet c₀ r₀ A ∧
        ∀ x₀ ∈ A, ∀ h ∈ Set.Ioc (0 : ℝ) 1,
          2 * lam0 ≤ (lprPopulationGram K p h P_X x₀).minRayleigh := by
  obtain ⟨lam0, hlam0, hmain⟩ :=
    lprPopulationGram_minRayleigh_pos d p hc₀ hr₀ hμmin hK.nonneg hK.exists_pos_lower
  obtain ⟨supK, _, hsupK⟩ := hK.exists_sup_bound; refine ⟨lam0, hlam0, fun P_X hP ↦ ?_⟩
  obtain ⟨A, pX, hAcomp, hAreg, hPeq, _, hpbounds, hpmeas, hPAc, hPA, _, _, _, _, _⟩ :=
    hP.exists_support_witness
  exact ⟨A, hPA, hAcomp, hAreg, fun x₀ hx₀ h hh ↦ hPeq ▸ hmain A pX hAreg hpmeas
    (fun x hx ↦ (hpbounds x hx).1) x₀ hx₀ h hh fun s t ↦ hPeq ▸
      integrable_lprPopulationGram_integrand_of_compact hK.measurable ⟨supK, fun u ↦
        (abs_of_nonneg (hK.nonneg u)).symm ▸ (hsupK u).2⟩ hAcomp hPAc
        (hPA.symm ▸ ENNReal.one_ne_top) p h x₀ s t⟩
end LPR
end ProbabilityTheory
