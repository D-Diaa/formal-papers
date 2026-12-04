module

public import PaperLib.Combinatorics.Enumerative.WeightedDelannoy.Basic
public import PaperLib.RingTheory.PowerSeries.Sqrt
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Nat.Factorial.DoubleFactorial
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.RingTheory.PowerSeries.Basic

import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Nat.Choose.Central
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Generating Series and Integral Representation of Weighted Delannoy Numbers

Formal and analytic bivariate generating series for `PaperLib.Combinatorics.weightedDelannoy`,
formal square root and analytic generating series for
`PaperLib.Combinatorics.centralWeightedDelannoy`, the Qi et al. double-factorial closed form for
`PaperLib.Nat.centralDelannoyNumber`, and the Stieltjes-type and trigonometric integral
representations of `PaperLib.Nat.centralDelannoyNumber`.

## Main definitions

- `PaperLib.Combinatorics.weightedDelannoyBivarSeries`,
  `PaperLib.Combinatorics.weightedDelannoyBivarDenom`: bivariate formal generating series and
  rational denominator in `(R⟦X⟧)⟦X⟧`.
- `PaperLib.Combinatorics.centralWeightedDelannoySeries`,
  `PaperLib.Combinatorics.centralWeightedDelannoyDiscSeries`: central diagonal formal generating
  series and quadratic discriminant in `R⟦X⟧`.
- `PaperLib.Combinatorics.oddDoubleFactRatio`: double-factorial ratio `(2 * i - 1)‼ / (2 * i)‼`.

## Main results

- `PaperLib.Combinatorics.weightedDelannoyBivarDenom_mul_weightedDelannoyBivarSeries`,
  `PaperLib.Combinatorics.summable_norm_weightedDelannoy_mul_pow`,
  `PaperLib.Combinatorics.summable_weightedDelannoy_mul_pow`,
  `PaperLib.Combinatorics.hasSum_weightedDelannoy_mul_pow`,
  `PaperLib.Combinatorics.tsum_weightedDelannoy_mul_pow`: formal and analytic bivariate generating
  series.
- `PaperLib.Combinatorics.centralWeightedDelannoyDiscSeries_mul_sq`,
  `PaperLib.Combinatorics.posSqrt_centralWeightedDelannoyDiscSeries_mul`,
  `PaperLib.Combinatorics.centralDelannoyNumber_discSeries_mul_sq`,
  `PaperLib.Combinatorics.summable_centralWeightedDelannoy_mul_pow`,
  `PaperLib.Combinatorics.hasSum_centralWeightedDelannoy_mul_pow`,
  `PaperLib.Combinatorics.tsum_centralWeightedDelannoy_mul_pow`,
  `PaperLib.Combinatorics.hasSum_centralWeightedDelannoy_mul_pow_of_nonneg`,
  `PaperLib.Combinatorics.tsum_centralWeightedDelannoy_mul_pow_of_nonneg`,
  `PaperLib.Combinatorics.hasSum_centralDelannoyNumber_mul_pow`,
  `PaperLib.Combinatorics.tsum_centralDelannoyNumber_mul_pow`: formal and analytic central
  generating series.
- `PaperLib.Combinatorics.oddDoubleFactRatio_eq_doubleFactorial`,
  `PaperLib.Combinatorics.oddDoubleFactRatio_eq_choose_div_four_pow`,
  `PaperLib.Combinatorics.centralDelannoyNumber_eq_sum_doubleFactorial`: double-factorial closed
  form.
- `PaperLib.Combinatorics.centralDelannoyNumber_eq_integral_cos`,
  `PaperLib.Combinatorics.centralDelannoyNumber_eq_integral`: trigonometric and Stieltjes-type
  integral representations of `PaperLib.Nat.centralDelannoyNumber`.

## References

- P. Flajolet and R. Sedgewick, *Analytic Combinatorics*, Cambridge University Press (2009),
  DOI `10.1017/cbo9780511801655`.
- R. Fray and D. Roselle, *Weighted lattice paths*, Pacific Journal of Mathematics (1971),
  DOI `10.2140/pjm.1971.37.85`.
- S. Melczer and M. Mishna, *Asymptotic Lattice Path Enumeration Using Diagonals*, Algorithmica
  (2016), DOI `10.1007/s00453-015-0063-1`.
- S. G. Mohanty, *Lattice Path Counting and Applications*, Academic Press (1979),
  DOI `10.1016/c2013-0-07442-7`.
- R. Pemantle and M. C. Wilson, *Twenty Combinatorial Examples of Asymptotics Derived from
  Multivariate Generating Functions*, SIAM Review (2008), DOI `10.1137/050643866`.
- Z.-W. Sun, *On Delannoy numbers and Schröder numbers*, Journal of Number Theory (2011),
  DOI `10.1016/j.jnt.2011.06.005`.
- Y. Wang, S.-N. Zheng, and X. Chen, *Analytic aspects of Delannoy numbers*, Discrete Mathematics
  (2019), DOI `10.1016/j.disc.2019.04.003`.
- S.-L. Yang, S.-N. Zheng, S.-P. Yuan, and T.-X. He, *Schröder matrix as inverse of Delannoy
  matrix*, Linear Algebra and its Applications (2013), DOI `10.1016/j.laa.2013.09.044`.
-/

public section

open scoped Nat PowerSeries

namespace PaperLib.Combinatorics

section FormalBivariate

variable {R : Type*} [CommRing R]

/-- The bivariate formal generating series `∑ m, (∑ n, W_{m,n}(α, β, γ) y^n) x^m` in `(R⟦X⟧)⟦X⟧`. -/
noncomputable def weightedDelannoyBivarSeries (α β γ : R) : (R⟦X⟧)⟦X⟧ :=
  PowerSeries.mk fun m ↦ PowerSeries.mk fun n ↦ weightedDelannoy α β γ m n

/-- Definitional unfolding lemma for `PaperLib.Combinatorics.weightedDelannoyBivarSeries`. -/
theorem weightedDelannoyBivarSeries_def (α β γ : R) : weightedDelannoyBivarSeries α β γ =
    PowerSeries.mk fun m ↦ PowerSeries.mk fun n ↦ weightedDelannoy α β γ m n := by
  unfold weightedDelannoyBivarSeries; rfl

@[simp, grind =]
theorem coeff_weightedDelannoyBivarSeries (α β γ : R) (m : ℕ) :
    PowerSeries.coeff m (weightedDelannoyBivarSeries α β γ) =
      PowerSeries.mk fun n ↦ weightedDelannoy α β γ m n := by
  rw [weightedDelannoyBivarSeries_def, PowerSeries.coeff_mk]

/-- Iterated coefficient evaluation of `PaperLib.Combinatorics.weightedDelannoyBivarSeries`. -/
@[grind =]
theorem coeff_coeff_weightedDelannoyBivarSeries (α β γ : R) (m n : ℕ) :
    PowerSeries.coeff n (PowerSeries.coeff m (weightedDelannoyBivarSeries α β γ)) =
      weightedDelannoy α β γ m n := by rw [coeff_weightedDelannoyBivarSeries, PowerSeries.coeff_mk]

/-- The bivariate denominator `1 - α x - β y - γ x y` in `(R⟦X⟧)⟦X⟧`. -/
noncomputable def weightedDelannoyBivarDenom (α β γ : R) : (R⟦X⟧)⟦X⟧ :=
  PowerSeries.C (1 - PowerSeries.C β * PowerSeries.X) -
    PowerSeries.C (PowerSeries.C α + PowerSeries.C γ * PowerSeries.X) * PowerSeries.X

/-- Definitional unfolding lemma for `PaperLib.Combinatorics.weightedDelannoyBivarDenom`. -/
theorem weightedDelannoyBivarDenom_def (α β γ : R) : weightedDelannoyBivarDenom α β γ =
    PowerSeries.C (1 - PowerSeries.C β * PowerSeries.X) -
      PowerSeries.C (PowerSeries.C α + PowerSeries.C γ * PowerSeries.X) * PowerSeries.X := by
  unfold weightedDelannoyBivarDenom; rfl

/-- Formal bivariate generating function identity in `(R⟦X⟧)⟦X⟧`:
`(C (1 - C β * X) - C (C α + C γ * X) * X) * F(x, y) = 1`. -/
theorem weightedDelannoyBivarDenom_mul_weightedDelannoyBivarSeries (α β γ : R) :
    weightedDelannoyBivarDenom α β γ * weightedDelannoyBivarSeries α β γ = 1 := by
  rw [weightedDelannoyBivarDenom_def]; apply PowerSeries.ext; intro m
  cases m with
  | zero =>
    rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, map_sub, PowerSeries.constantCoeff_C,
      map_mul, PowerSeries.constantCoeff_X, mul_zero, sub_zero, map_one,
      ← PowerSeries.coeff_zero_eq_constantCoeff, coeff_weightedDelannoyBivarSeries]
    apply PowerSeries.ext; intro n
    cases n with
    | zero => simp [PowerSeries.coeff_zero_eq_constantCoeff]
    | succ n =>
      rw [sub_mul, one_mul, map_sub, mul_assoc, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
        weightedDelannoy_zero_left, weightedDelannoy_zero_left, pow_succ', sub_self,
        PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero n)]
  | succ m =>
    rw [sub_mul, map_sub, PowerSeries.coeff_C_mul, mul_assoc, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_succ_X_mul, coeff_weightedDelannoyBivarSeries,
      coeff_weightedDelannoyBivarSeries, PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero m)]
    apply PowerSeries.ext; intro n
    cases n with
    | zero =>
      simp only [map_sub, PowerSeries.coeff_zero_eq_constantCoeff, map_mul, map_add,
        PowerSeries.constantCoeff_one, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X,
        mul_zero, sub_zero, add_zero, one_mul, PowerSeries.constantCoeff_mk,
        weightedDelannoy_zero_right, pow_succ', sub_self, map_zero]
    | succ n =>
      simp only [map_sub, sub_mul, add_mul, one_mul, map_add, mul_assoc, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk, map_zero, weightedDelannoy_succ_succ]
      ring

end FormalBivariate

section AnalyticBivariate

private lemma norm_weightedDelannoy_mul_pow_le {𝕜 : Type*} [NormedField 𝕜]
    (α β γ x y : 𝕜) (m n : ℕ) :
    ‖weightedDelannoy α β γ m n * x ^ m * y ^ n‖ ≤
      weightedDelannoy ‖α * x‖ ‖β * y‖ ‖γ * x * y‖ m n := by
  induction m generalizing n with
  | zero => simp [mul_pow]
  | succ m ihm =>
    induction n with
    | zero => simp [mul_pow]
    | succ n ihn =>
      rw [weightedDelannoy_succ_succ, weightedDelannoy_succ_succ,
        show (α * weightedDelannoy α β γ m (n + 1) + β * weightedDelannoy α β γ (m + 1) n +
            γ * weightedDelannoy α β γ m n) * x ^ (m + 1) * y ^ (n + 1) =
          (α * x) * (weightedDelannoy α β γ m (n + 1) * x ^ m * y ^ (n + 1)) +
          (β * y) * (weightedDelannoy α β γ (m + 1) n * x ^ (m + 1) * y ^ n) +
          (γ * x * y) * (weightedDelannoy α β γ m n * x ^ m * y ^ n) by
            rw [pow_succ', pow_succ']; ring]
      have htri : ‖(α * x) * (weightedDelannoy α β γ m (n + 1) * x ^ m * y ^ (n + 1)) +
          (β * y) * (weightedDelannoy α β γ (m + 1) n * x ^ (m + 1) * y ^ n) +
          (γ * x * y) * (weightedDelannoy α β γ m n * x ^ m * y ^ n)‖ ≤
          ‖(α * x) * (weightedDelannoy α β γ m (n + 1) * x ^ m * y ^ (n + 1))‖ +
          ‖(β * y) * (weightedDelannoy α β γ (m + 1) n * x ^ (m + 1) * y ^ n)‖ +
          ‖(γ * x * y) * (weightedDelannoy α β γ m n * x ^ m * y ^ n)‖ := norm_add₃_le
      rw [norm_mul (α * x), norm_mul (β * y), norm_mul (γ * x * y)] at htri
      have := ihm (n + 1); have := ihm n; exact htri.trans (by gcongr)

private lemma sum_weightedDelannoy_real_le {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (M : ℕ) :
    ∑ m ∈ Finset.range (M + 1), ∑ n ∈ Finset.range (M + 1), weightedDelannoy a b c m n ≤
      ∑ k ∈ Finset.range (2 * M + 1), (a + b + c) ^ k := by
  have hlen : ∀ l : List DelannoyStep,
      l.length = l.count .east + l.count .north + l.count .northEast := fun l ↦ by
    induction l with | nil => simp | cons s _ ih =>
      cases s <;> simp only [List.length_cons, List.count_cons, beq_iff_eq, ↓reduceIte,
        reduceCtorEq] <;> omega
  let R := Finset.range (M + 1)
  let S : Finset (List DelannoyStep) := (R ×ˢ R).biUnion fun q ↦ delannoyPaths q.2 q.1
  let W : ℕ → Finset (List DelannoyStep) := fun k ↦
    (Finset.univ : Finset (Fin k → DelannoyStep)).image List.ofFn
  have hdisj : Set.PairwiseDisjoint ((R ×ˢ R : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))
      (fun q ↦ delannoyPaths q.2 q.1) := fun q₁ _ q₂ _ hne ↦
    Finset.disjoint_left.mpr fun p h1 h2 ↦ hne <| by
      rcases mem_delannoyPaths.mp h1 with ⟨_, _⟩; rcases mem_delannoyPaths.mp h2 with ⟨_, _⟩
      exact Prod.ext (by omega) (by omega)
  have hW_disj : Set.PairwiseDisjoint ((Finset.range (2 * M + 1) : Finset ℕ) : Set ℕ) W :=
    fun k₁ _ k₂ _ hne ↦ Finset.disjoint_left.mpr fun p h1 h2 ↦ by
      rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨_, _, heq⟩
      exact hne (by simpa using (congrArg List.length heq).symm)
  have hsub : S ⊆ (Finset.range (2 * M + 1)).biUnion W := fun p hp ↦ by
    rcases Finset.mem_biUnion.mp hp with ⟨q, hq, hpm⟩
    simp only [R, Finset.mem_product, Finset.mem_range] at hq
    rcases mem_delannoyPaths.mp hpm with ⟨_, _⟩
    exact Finset.mem_biUnion.mpr ⟨p.length, Finset.mem_range.mpr (by linarith [hlen p]),
      Finset.mem_image.mpr ⟨(p[·]), Finset.mem_univ _, List.ofFn_getElem⟩⟩
  have hW_sum : ∀ k, ∑ p ∈ W k, delannoyPathWeight a b c p = (a + b + c) ^ k := fun k ↦ by
    rw [Finset.sum_image fun _ _ _ _ h ↦ List.ofFn_injective h]
    simp_rw [show ∀ f : Fin k → DelannoyStep,
        delannoyPathWeight a b c (List.ofFn f) =
          ∏ i : Fin k, DelannoyStep.weight a b c (f i) from fun f ↦ by
      rw [delannoyPathWeight_def, List.map_ofFn, List.prod_ofFn]; rfl, ← Fintype.prod_sum,
      show ∑ s : DelannoyStep, DelannoyStep.weight a b c s = a + b + c by
        rw [show (Finset.univ : Finset DelannoyStep) = {.east, .north, .northEast} by
          ext s; cases s <;> simp]; simp [add_assoc]]
    simp
  have hnn : ∀ p : List DelannoyStep, 0 ≤ delannoyPathWeight a b c p := fun p ↦ by
    induction p with | nil => simp | cons s _ ih =>
      rw [delannoyPathWeight_cons]
      cases s with
      | east => simpa using mul_nonneg ha ih
      | north => simpa using mul_nonneg hb ih
      | northEast => simpa using mul_nonneg hc ih
  calc ∑ m ∈ R, ∑ n ∈ R, weightedDelannoy a b c m n
      = ∑ p ∈ S, delannoyPathWeight a b c p := by
        rw [← Finset.sum_product', Finset.sum_biUnion hdisj]
        simp_rw [sum_delannoyPathWeight_eq_weightedDelannoy]
    _ ≤ ∑ p ∈ (Finset.range (2 * M + 1)).biUnion W, delannoyPathWeight a b c p :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ ↦ hnn p
    _ = ∑ k ∈ Finset.range (2 * M + 1), (a + b + c) ^ k := by
        rw [Finset.sum_biUnion hW_disj]; simp_rw [hW_sum]

/-- Absolute summability of the bivariate weighted Delannoy series on the domain
`‖α * x‖ + ‖β * y‖ + ‖γ * x * y‖ < 1` over any normed field `𝕜`. -/
theorem summable_norm_weightedDelannoy_mul_pow {𝕜 : Type*} [NormedField 𝕜] {α β γ x y : 𝕜}
    (h : ‖α * x‖ + ‖β * y‖ + ‖γ * x * y‖ < 1) :
    Summable fun p : ℕ × ℕ ↦ ‖weightedDelannoy α β γ p.1 p.2 * x ^ p.1 * y ^ p.2‖ := by
  set θ : ℝ := ‖α * x‖ + ‖β * y‖ + ‖γ * x * y‖; have hθ0 : 0 ≤ θ := by positivity
  refine summable_of_sum_le (fun _ ↦ norm_nonneg _) (c := (1 - θ)⁻¹) fun u ↦ ?_
  let M : ℕ := u.sup fun p ↦ max p.1 p.2
  have hsub : u ⊆ (Finset.range (M + 1)) ×ˢ (Finset.range (M + 1)) := fun p hp ↦ by
    have hle := Finset.le_sup (f := fun q : ℕ × ℕ ↦ max q.1 q.2) hp
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le ((le_max_left _ _).trans
      hle)), Finset.mem_range.mpr (Nat.lt_succ_of_le ((le_max_right _ _).trans hle))⟩
  calc ∑ p ∈ u, ‖weightedDelannoy α β γ p.1 p.2 * x ^ p.1 * y ^ p.2‖
      ≤ ∑ m ∈ Finset.range (M + 1), ∑ n ∈ Finset.range (M + 1),
          weightedDelannoy ‖α * x‖ ‖β * y‖ ‖γ * x * y‖ m n :=
        (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ norm_nonneg _).trans <| by
          rw [Finset.sum_product]
          exact Finset.sum_le_sum fun m _ ↦ Finset.sum_le_sum fun n _ ↦
            norm_weightedDelannoy_mul_pow_le α β γ x y m n
    _ ≤ (1 - θ)⁻¹ := (sum_weightedDelannoy_real_le (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
        M).trans (sum_le_hasSum _ (fun _ _ ↦ pow_nonneg hθ0 _) (hasSum_geometric_of_lt_one hθ0 h))

variable {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]

/-- Summability of the bivariate weighted Delannoy series when
`‖α * x‖ + ‖β * y‖ + ‖γ * x * y‖ < 1` over any complete normed field `𝕜`. -/
theorem summable_weightedDelannoy_mul_pow {α β γ x y : 𝕜}
    (h : ‖α * x‖ + ‖β * y‖ + ‖γ * x * y‖ < 1) :
    Summable fun p : ℕ × ℕ ↦ weightedDelannoy α β γ p.1 p.2 * x ^ p.1 * y ^ p.2 :=
  (summable_norm_weightedDelannoy_mul_pow h).of_norm

/-- Analytic bivariate generating function identity (`HasSum` form): for
`‖α * x‖ + ‖β * y‖ + ‖γ * x * y‖ < 1` over a complete normed field `𝕜`, the bivariate series has
sum `(1 - α * x - β * y - γ * x * y)⁻¹`. -/
theorem hasSum_weightedDelannoy_mul_pow {α β γ x y : 𝕜}
    (h : ‖α * x‖ + ‖β * y‖ + ‖γ * x * y‖ < 1) :
    HasSum (fun p : ℕ × ℕ ↦ weightedDelannoy α β γ p.1 p.2 * x ^ p.1 * y ^ p.2)
      (1 - α * x - β * y - γ * x * y)⁻¹ := by
  let f : ℕ × ℕ → 𝕜 := fun p ↦ weightedDelannoy α β γ p.1 p.2 * x ^ p.1 * y ^ p.2
  have hf : Summable f := summable_weightedDelannoy_mul_pow h
  set S : 𝕜 := ∑' p : ℕ × ℕ, f p
  have hS_prod : S = ∑' m, ∑' n, f (m, n) := hf.tsum_prod
  have hrow : ∀ m, Summable fun n ↦ f (m, n) := fun m ↦ hf.prod_factor m
  have hcol : ∀ n, Summable fun m ↦ f (m, n) := fun n ↦ hf.prod_symm.prod_factor n
  have hβ_lt : ‖β * y‖ < 1 := by linarith [norm_nonneg (α * x), norm_nonneg (γ * x * y)]
  have hα_lt : ‖α * x‖ < 1 := by linarith [norm_nonneg (β * y), norm_nonneg (γ * x * y)]
  have hshift : ∀ m, ∑' n, f (m + 1, n + 1) =
      α * x * (∑' n, f (m, n + 1)) + β * y * (∑' n, f (m + 1, n)) +
        γ * x * y * (∑' n, f (m, n)) := fun m ↦ by
    have h1 : Summable fun n ↦ α * x * f (m, n + 1) :=
      ((hrow m).comp_injective Nat.succ_injective).mul_left (α * x)
    have h2 : Summable fun n ↦ β * y * f (m + 1, n) := (hrow (m + 1)).mul_left (β * y)
    have h3 : Summable fun n ↦ γ * x * y * f (m, n) := (hrow m).mul_left (γ * x * y)
    simp_rw [show ∀ n, f (m + 1, n + 1) =
        α * x * f (m, n + 1) + β * y * f (m + 1, n) + γ * x * y * f (m, n) from fun n ↦ by
      simp only [f, weightedDelannoy_succ_succ, pow_succ']; ring]
    rw [Summable.tsum_add (h1.add h2) h3, Summable.tsum_add h1 h2,
      tsum_mul_left, tsum_mul_left, tsum_mul_left]
  have hsplit_row : ∀ m, ∑' n, f (m, n) = f (m, 0) + ∑' n, f (m, n + 1) := fun m ↦
    (hrow m).tsum_eq_zero_add
  have hS_split : S = (∑' n, f (0, n)) + ∑' m, ∑' n, f (m + 1, n) := by
    rw [hS_prod, hf.prod.tsum_eq_zero_add]
  have hs_ss : Summable fun m ↦ ∑' n, f (m + 1, n + 1) :=
    (hf.comp_injective fun _ _ hab ↦ Prod.ext (Nat.succ.inj (Prod.mk.inj hab).1)
      (Nat.succ.inj (Prod.mk.inj hab).2)).prod
  have hS_succ : ∑' m, ∑' n, f (m + 1, n) =
      (∑' m, f (m + 1, 0)) + ∑' m, ∑' n, f (m + 1, n + 1) := by
    simp_rw [hsplit_row]; exact Summable.tsum_add ((hcol 0).comp_injective Nat.succ_injective) hs_ss
  have hs1 : Summable fun m ↦ ∑' n, f (m, n + 1) :=
    (hf.comp_injective fun _ _ hab ↦ Prod.ext (Prod.mk.inj hab).1
      (Nat.succ.inj (Prod.mk.inj hab).2)).prod
  have hs2 : Summable fun m ↦ ∑' n, f (m + 1, n) := hf.prod.comp_injective Nat.succ_injective
  have hS_ss : ∑' m, ∑' n, f (m + 1, n + 1) =
      α * x * (S - ∑' m, f (m, 0)) + β * y * (S - ∑' n, f (0, n)) + γ * x * y * S := by
    have hsub1 : ∑' m, ∑' n, f (m, n + 1) = S - ∑' m, f (m, 0) := by
      have h' : S = (∑' m, f (m, 0)) + ∑' m, ∑' n, f (m, n + 1) := by
        rw [hS_prod]; simp_rw [hsplit_row]; exact Summable.tsum_add (hcol 0) hs1
      linear_combination -h'
    simp_rw [hshift]
    rw [Summable.tsum_add ((hs1.mul_left _).add (hs2.mul_left _)) (hf.prod.mul_left _),
      Summable.tsum_add (hs1.mul_left _) (hs2.mul_left _), tsum_mul_left, tsum_mul_left,
      tsum_mul_left, hsub1, show ∑' m, ∑' n, f (m + 1, n) = S - ∑' n, f (0, n) by
        linear_combination -hS_split, ← hS_prod]
  have hgeom_β : (1 - β * y) * (∑' n, f (0, n)) = 1 := by
    rw [tsum_congr (fun n ↦ by simp [f, mul_pow] : ∀ n, f (0, n) = (β * y) ^ n),
      (hasSum_geometric_of_norm_lt_one hβ_lt).tsum_eq,
      mul_inv_cancel₀ (sub_ne_zero.mpr fun heq ↦ by rw [← heq, norm_one] at hβ_lt; linarith)]
  have hgeom_α : (1 - α * x) * (∑' m, f (m, 0)) = 1 := by
    rw [tsum_congr (fun m ↦ by simp [f, mul_pow] : ∀ m, f (m, 0) = (α * x) ^ m),
      (hasSum_geometric_of_norm_lt_one hα_lt).tsum_eq,
      mul_inv_cancel₀ (sub_ne_zero.mpr fun heq ↦ by rw [← heq, norm_one] at hα_lt; linarith)]
  have hcol_split : ∑' m, f (m, 0) = 1 + ∑' m, f (m + 1, 0) := by
    rw [(hcol 0).tsum_eq_zero_add]; simp [f]
  rw [← eq_inv_of_mul_eq_one_right (by
    linear_combination hS_split + hS_succ + hS_ss + hgeom_α + hgeom_β - hcol_split :
      (1 - α * x - β * y - γ * x * y) * S = 1)]
  exact hf.hasSum

/-- Analytic bivariate generating function identity (`tsum` form): for
`‖α * x‖ + ‖β * y‖ + ‖γ * x * y‖ < 1` over a complete normed field `𝕜`,
`∑' m, ∑' n, weightedDelannoy α β γ m n * x ^ m * y ^ n = (1 - α * x - β * y - γ * x * y)⁻¹`. -/
theorem tsum_weightedDelannoy_mul_pow {α β γ x y : 𝕜}
    (h : ‖α * x‖ + ‖β * y‖ + ‖γ * x * y‖ < 1) :
    ∑' m, ∑' n, weightedDelannoy α β γ m n * x ^ m * y ^ n =
      (1 - α * x - β * y - γ * x * y)⁻¹ := by
  rw [← (summable_weightedDelannoy_mul_pow h).tsum_prod,
    (hasSum_weightedDelannoy_mul_pow h).tsum_eq]

end AnalyticBivariate

section FormalCentral

variable {R : Type*} [CommRing R]

/-- Formal generating series `∑ n, centralWeightedDelannoy α β γ n * X ^ n` in `R⟦X⟧`. -/
noncomputable def centralWeightedDelannoySeries (α β γ : R) : R⟦X⟧ :=
  PowerSeries.mk (centralWeightedDelannoy α β γ)

/-- Definitional unfolding lemma for `PaperLib.Combinatorics.centralWeightedDelannoySeries`. -/
theorem centralWeightedDelannoySeries_def (α β γ : R) :
    centralWeightedDelannoySeries α β γ = PowerSeries.mk (centralWeightedDelannoy α β γ) := by
  unfold centralWeightedDelannoySeries; rfl

@[simp, grind =]
theorem coeff_centralWeightedDelannoySeries (α β γ : R) (n : ℕ) :
    PowerSeries.coeff n (centralWeightedDelannoySeries α β γ) =
      centralWeightedDelannoy α β γ n := by
  rw [centralWeightedDelannoySeries_def, PowerSeries.coeff_mk]

@[simp, grind =]
theorem constantCoeff_centralWeightedDelannoySeries (α β γ : R) :
    PowerSeries.constantCoeff (centralWeightedDelannoySeries α β γ) = 1 := by
  rw [centralWeightedDelannoySeries_def, PowerSeries.constantCoeff_mk,
    centralWeightedDelannoy_zero]

/-- The quadratic discriminant series `1 - 2 * (2 * α * β + γ) * X + γ ^ 2 * X ^ 2` in `R⟦X⟧`. -/
noncomputable def centralWeightedDelannoyDiscSeries (α β γ : R) : R⟦X⟧ :=
  1 - PowerSeries.C (2 * (2 * α * β + γ)) * PowerSeries.X +
    PowerSeries.C (γ ^ 2) * PowerSeries.X ^ 2

/-- Definitional unfolding lemma for `PaperLib.Combinatorics.centralWeightedDelannoyDiscSeries`. -/
theorem centralWeightedDelannoyDiscSeries_def (α β γ : R) :
    centralWeightedDelannoyDiscSeries α β γ =
      1 - PowerSeries.C (2 * (2 * α * β + γ)) * PowerSeries.X +
        PowerSeries.C (γ ^ 2) * PowerSeries.X ^ 2 := by
  unfold centralWeightedDelannoyDiscSeries; rfl

@[simp, grind =]
theorem constantCoeff_centralWeightedDelannoyDiscSeries (α β γ : R) :
    PowerSeries.constantCoeff (centralWeightedDelannoyDiscSeries α β γ) = 1 := by
  simp [centralWeightedDelannoyDiscSeries_def]

@[simp, grind =]
theorem map_centralWeightedDelannoySeries {S : Type*} [CommRing S] (f : R →+* S) (α β γ : R) :
    PowerSeries.map f (centralWeightedDelannoySeries α β γ) =
      centralWeightedDelannoySeries (f α) (f β) (f γ) := by ext n; simp

@[simp, grind =]
theorem map_centralWeightedDelannoyDiscSeries {S : Type*} [CommRing S] (f : R →+* S) (α β γ : R) :
    PowerSeries.map f (centralWeightedDelannoyDiscSeries α β γ) =
      centralWeightedDelannoyDiscSeries (f α) (f β) (f γ) := by
  simp [centralWeightedDelannoyDiscSeries_def, map_ofNat]

private lemma centralWeightedDelannoyDiscSeries_mul_sq_of_isDomain
    {K : Type*} [CommRing K] [IsDomain K] [CharZero K] (α β γ : K) :
    centralWeightedDelannoyDiscSeries α β γ * centralWeightedDelannoySeries α β γ ^ 2 = 1 := by
  set Q : K⟦X⟧ := centralWeightedDelannoyDiscSeries α β γ
  set G : K⟦X⟧ := centralWeightedDelannoySeries α β γ
  set B : K := 2 * α * β + γ; set C : K := γ ^ 2
  have hQ : Q = 1 - PowerSeries.C (2 * B) * PowerSeries.X + PowerSeries.C C * PowerSeries.X ^ 2 :=
    rfl
  have hdQ : d⁄dX Q = -PowerSeries.C (2 * B) + PowerSeries.C (2 * C) * PowerSeries.X := by
    rw [hQ]
    simp only [map_add, map_sub, PowerSeries.derivative_one, Derivation.leibniz,
      PowerSeries.derivative_C, PowerSeries.derivative_X, PowerSeries.derivative_pow,
      smul_eq_mul, mul_zero, add_zero, zero_add, mul_one, zero_sub, Nat.cast_ofNat,
      Nat.add_one_sub_one, pow_one, map_mul, map_ofNat]
    rw [show d⁄dX (2 : K⟦X⟧) = 0 by rw [← map_ofNat PowerSeries.C 2, PowerSeries.derivative_C]]
    ring
  have hode : 2 * Q * d⁄dX G + d⁄dX Q * G = 0 := by
    ext m; rw [map_zero, map_add]
    have hLHS : PowerSeries.coeff m (2 * Q * d⁄dX G) = 2 * PowerSeries.coeff m (d⁄dX G) -
        4 * B * (if m = 0 then 0 else PowerSeries.coeff (m - 1) (d⁄dX G)) +
        2 * C * (if m < 2 then 0 else PowerSeries.coeff (m - 2) (d⁄dX G)) := by
      rw [show 2 * Q * d⁄dX G = PowerSeries.C (2 : K) * d⁄dX G -
          PowerSeries.C (4 * B) * (PowerSeries.X * d⁄dX G) +
          PowerSeries.C (2 * C) * (PowerSeries.X ^ 2 * d⁄dX G) by
            rw [hQ]; simp only [map_mul, map_ofNat]; ring,
        map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul]
      rcases m with _ | (_ | m) <;> simp [PowerSeries.coeff_zero_X_mul,
        PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_X_pow_mul']
    have hRHS : PowerSeries.coeff m (d⁄dX Q * G) = -(2 * B) * PowerSeries.coeff m G +
        2 * C * (if m = 0 then 0 else PowerSeries.coeff (m - 1) G) := by
      rw [show d⁄dX Q * G = PowerSeries.C (-(2 * B)) * G +
          PowerSeries.C (2 * C) * (PowerSeries.X * G) by rw [hdQ, map_neg]; ring,
        map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul]
      cases m <;> simp [PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_succ_X_mul]
    rw [hLHS, hRHS]
    rcases m with _ | (_ | n)
    · simp only [↓reduceIte, show (0 : ℕ) < 2 by omega, mul_zero, sub_zero, add_zero,
        PowerSeries.coeff_derivative, zero_add, G, coeff_centralWeightedDelannoySeries,
        centralWeightedDelannoy_one, centralWeightedDelannoy_zero, B]; ring
    · simp only [Nat.succ_ne_zero, ↓reduceIte, show (1 : ℕ) < 2 by omega, Nat.sub_self, mul_zero,
        add_zero, PowerSeries.coeff_derivative, zero_add, Nat.cast_one, G,
        coeff_centralWeightedDelannoySeries, centralWeightedDelannoy_one,
        centralWeightedDelannoy_zero, B, C]
      rw [show (1 + 1 : ℕ) = 2 by rfl, centralWeightedDelannoy_two]; ring
    · simp only [Nat.succ_ne_zero, ↓reduceIte, show ¬ n + 2 < 2 by omega,
        show n + 2 - 1 = n + 1 by omega, show n + 2 - 2 = n by omega,
        PowerSeries.coeff_derivative, G, coeff_centralWeightedDelannoySeries]
      have hrec := centralWeightedDelannoy_recurrence α β γ (n + 1)
      push_cast at hrec ⊢; linear_combination 2 * hrec
  have hd_prod : d⁄dX (Q * G ^ 2) = 0 := by
    rw [Derivation.leibniz, PowerSeries.derivative_pow, smul_eq_mul, smul_eq_mul, Nat.cast_ofNat,
      Nat.add_one_sub_one, pow_one]; linear_combination G * hode
  ext n; cases n with
  | zero => simp [PowerSeries.coeff_zero_eq_constantCoeff, Q, G]
  | succ n =>
    have hcoeff := congrArg (PowerSeries.coeff n) hd_prod
    rw [PowerSeries.coeff_derivative, map_zero] at hcoeff
    rw [PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero n)]
    have hmul : PowerSeries.coeff (n + 1) (Q * G ^ 2) * ((n + 1 : ℕ) : K) = 0 := by
      simpa only [Nat.cast_add, Nat.cast_one] using hcoeff
    exact (mul_eq_zero.mp hmul).resolve_right (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))

/-- Formal algebraic identity for the central weighted Delannoy generating series over any
commutative ring `R`:
`(1 - 2 * (2 * α * β + γ) * X + γ ^ 2 * X ^ 2) * (∑ n, W_{n,n}(α, β, γ) X^n) ^ 2 = 1`. -/
theorem centralWeightedDelannoyDiscSeries_mul_sq (α β γ : R) :
    centralWeightedDelannoyDiscSeries α β γ * centralWeightedDelannoySeries α β γ ^ 2 = 1 := by
  let evalHom : MvPolynomial (Fin 3) ℤ →+* R := MvPolynomial.eval₂Hom (Int.castRingHom R) ![α, β, γ]
  simpa only [map_mul, map_pow, map_one, map_centralWeightedDelannoyDiscSeries,
    map_centralWeightedDelannoySeries, evalHom, MvPolynomial.eval₂Hom_X', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val] using congrArg (PowerSeries.map evalHom)
      (centralWeightedDelannoyDiscSeries_mul_sq_of_isDomain (K := MvPolynomial (Fin 3) ℤ)
        (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 2))

/-- Formal square-root generating function identity over any commutative ring `R` in which `2` is
invertible: `posSqrt Q * centralWeightedDelannoySeries α β γ = 1`. -/
theorem posSqrt_centralWeightedDelannoyDiscSeries_mul [Invertible (2 : R)] (α β γ : R) :
    PowerSeries.posSqrt (centralWeightedDelannoyDiscSeries α β γ) *
      centralWeightedDelannoySeries α β γ = 1 := by
  set S : R⟦X⟧ := PowerSeries.posSqrt (centralWeightedDelannoyDiscSeries α β γ)
  set G : R⟦X⟧ := centralWeightedDelannoySeries α β γ
  have hsq : (S * G) ^ 2 = 1 := by
    rw [mul_pow, PowerSeries.posSqrt_sq (constantCoeff_centralWeightedDelannoyDiscSeries α β γ)]
    exact centralWeightedDelannoyDiscSeries_mul_sq α β γ
  have hunit : IsUnit (S * G + 1) := PowerSeries.isUnit_iff_constantCoeff.mpr <| by
    simp only [map_add, map_mul, map_one, PowerSeries.constantCoeff_posSqrt,
      constantCoeff_centralWeightedDelannoySeries, mul_one, S, G]
    simpa only [one_add_one_eq_two] using isUnit_of_invertible (2 : R)
  exact sub_eq_zero.mp (hunit.mul_right_eq_zero.mp (by linear_combination hsq))

/-- Specialization of the formal central generating series identity to classical central Delannoy
numbers over any commutative ring `R`:
`(1 - 6 * X + X ^ 2) * (∑ n, D(n, n) X^n) ^ 2 = 1`. -/
theorem centralDelannoyNumber_discSeries_mul_sq :
    (1 - 6 * PowerSeries.X + PowerSeries.X ^ 2 : R⟦X⟧) *
      (PowerSeries.mk fun n ↦ (PaperLib.Nat.centralDelannoyNumber n : R)) ^ 2 = 1 := by
  have h := centralWeightedDelannoyDiscSeries_mul_sq (1 : R) 1 1
  have hdisc : centralWeightedDelannoyDiscSeries (1 : R) 1 1 =
      1 - 6 * PowerSeries.X + PowerSeries.X ^ 2 := by
    rw [centralWeightedDelannoyDiscSeries_def]; simp only [mul_one, one_pow, map_one, one_mul]
    rw [show (2 * (2 + 1) : R) = (6 : R) by norm_num, map_ofNat]
  rwa [hdisc, show centralWeightedDelannoySeries (1 : R) 1 1 =
      PowerSeries.mk fun n ↦ (PaperLib.Nat.centralDelannoyNumber n : R) by ext n; simp] at h

end FormalCentral

section DoubleFactorial

/-- The double-factorial ratio `(2 * i - 1)!! / (2 * i)!!` in `ℚ`, using the standard convention
`(-1)!! = 0!! = 1` at `i = 0`. -/
def oddDoubleFactRatio : ℕ → ℚ
  | 0 => 1
  | i + 1 => ((2 * i + 1)‼ : ℚ) / ((2 * (i + 1))‼ : ℚ)

/-- Definitional unfolding lemma for `PaperLib.Combinatorics.oddDoubleFactRatio`. -/
theorem oddDoubleFactRatio_def (i : ℕ) : oddDoubleFactRatio i =
    match i with | 0 => 1 | k + 1 => ((2 * k + 1)‼ : ℚ) / ((2 * (k + 1))‼ : ℚ) := by
  unfold oddDoubleFactRatio; rfl

@[simp, grind =]
theorem oddDoubleFactRatio_zero : oddDoubleFactRatio 0 = 1 := by
  unfold oddDoubleFactRatio; rfl

/-- For every `i ≥ 1`, `oddDoubleFactRatio i = (2 * i - 1)‼ / (2 * i)‼`. -/
theorem oddDoubleFactRatio_eq_doubleFactorial {i : ℕ} (hi : 1 ≤ i) :
    oddDoubleFactRatio i = (((2 * i - 1)‼ : ℕ) : ℚ) / ((2 * i)‼ : ℚ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
  simp [oddDoubleFactRatio, show 2 * (k + 1) - 1 = 2 * k + 1 by omega]

/-- Identity `oddDoubleFactRatio i = (2 * i).choose i / 4 ^ i` for all `i : ℕ`. -/
theorem oddDoubleFactRatio_eq_choose_div_four_pow (i : ℕ) :
    oddDoubleFactRatio i = ((2 * i).choose i : ℚ) / 4 ^ i := by
  induction i with
  | zero => simp [oddDoubleFactRatio]
  | succ i ih =>
    have hstep : oddDoubleFactRatio (i + 1) =
        ((2 * i + 1 : ℚ) / (2 * (i + 1))) * oddDoubleFactRatio i := by
      cases i with
      | zero => simp [oddDoubleFactRatio]
      | succ k =>
        simp only [oddDoubleFactRatio, show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega,
          show 2 * (k + 1 + 1) = 2 * (k + 1) + 2 by omega, Nat.doubleFactorial_add_two]
        have hpos1 : ((2 * (k + 1))‼ : ℚ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.doubleFactorial_pos _).ne'
        push_cast; field_simp; ring
    have hcb := congrArg (fun k : ℕ ↦ (k : ℚ)) (Nat.succ_mul_centralBinom_succ i)
    push_cast at hcb
    rw [hstep, ih, ← Nat.centralBinom_eq_two_mul_choose, ← Nat.centralBinom_eq_two_mul_choose,
      pow_succ]; field_simp; linarith

private lemma oddDoubleFactRatio_nonneg (i : ℕ) : (0 : ℚ) ≤ oddDoubleFactRatio i := by
  rw [oddDoubleFactRatio_eq_choose_div_four_pow]; positivity

private lemma oddDoubleFactRatio_le_one (i : ℕ) : oddDoubleFactRatio i ≤ 1 := by
  rw [oddDoubleFactRatio_eq_choose_div_four_pow, div_le_one (by positivity),
    ← Nat.centralBinom_eq_two_mul_choose]
  exact_mod_cast Nat.centralBinom_le_four_pow i

private lemma one_sub_X_mul_oddDoubleFactRatio_sq :
    (1 - PowerSeries.X : ℚ⟦X⟧) * (PowerSeries.mk oddDoubleFactRatio) ^ 2 = 1 := by
  have h0 : (1 - 4 * PowerSeries.X : ℚ⟦X⟧) *
      (PowerSeries.mk fun n ↦ (n.centralBinom : ℚ)) ^ 2 = 1 := by
    have h := centralWeightedDelannoyDiscSeries_mul_sq (1 : ℚ) 1 0
    have hdisc : centralWeightedDelannoyDiscSeries (1 : ℚ) 1 0 = 1 - 4 * PowerSeries.X := by
      rw [centralWeightedDelannoyDiscSeries_def]
      simp only [mul_one, add_zero, zero_pow two_ne_zero, map_zero, zero_mul]
      rw [show (2 * (2 : ℚ)) = (4 : ℚ) by norm_num, map_ofNat]
    rwa [hdisc, show centralWeightedDelannoySeries (1 : ℚ) 1 0 =
        PowerSeries.mk fun n ↦ (n.centralBinom : ℚ) by
      ext n; rw [coeff_centralWeightedDelannoySeries, centralWeightedDelannoy_def,
        weightedDelannoy_zero_gamma, one_pow, mul_one, one_mul, PowerSeries.coeff_mk,
        ← two_mul, Nat.centralBinom_eq_two_mul_choose]] at h
  have h1 : PowerSeries.rescale (4⁻¹ : ℚ) (1 - 4 * PowerSeries.X : ℚ⟦X⟧) = 1 - PowerSeries.X := by
    ext n; rw [PowerSeries.coeff_rescale]
    rcases n with _ | (_ | n) <;>
      simp [PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_one, PowerSeries.coeff_X]
  have h2 : PowerSeries.rescale (4⁻¹ : ℚ) (PowerSeries.mk fun n ↦ (n.centralBinom : ℚ)) =
      PowerSeries.mk oddDoubleFactRatio := by
    ext n; rw [PowerSeries.coeff_rescale, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
      oddDoubleFactRatio_eq_choose_div_four_pow, Nat.centralBinom_eq_two_mul_choose,
      inv_pow, div_eq_inv_mul]
  simpa only [map_mul, map_pow, map_one, h1, h2] using congrArg (PowerSeries.rescale (4⁻¹ : ℚ)) h0

private lemma coeff_binomial_linear_X {R : Type*} [CommRing R] (B C : R) (i k : ℕ) :
    PowerSeries.coeff k ((PowerSeries.C B + PowerSeries.C C * PowerSeries.X) ^ i) =
      (i.choose k : R) * B ^ (i - k) * C ^ k := by
  rw [add_comm, add_pow, map_sum]
  simp_rw [show ∀ j, PowerSeries.coeff k ((PowerSeries.C C * PowerSeries.X) ^ j *
      (PowerSeries.C B) ^ (i - j) * (i.choose j : R⟦X⟧)) =
      if k = j then (i.choose j : R) * B ^ (i - j) * C ^ j else 0 from fun j ↦ by
    rw [mul_pow, ← map_pow, ← map_pow, ← map_natCast PowerSeries.C,
      show PowerSeries.C (C ^ j) * PowerSeries.X ^ j * PowerSeries.C (B ^ (i - j)) *
          PowerSeries.C (i.choose j : R) =
        PowerSeries.C ((i.choose j : R) * B ^ (i - j) * C ^ j) * PowerSeries.X ^ j by
          simp only [map_mul]; ring,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
    split_ifs <;> simp]
  by_cases hki : k ≤ i
  · rw [Finset.sum_eq_single k (fun _ _ hne ↦ ite_eq_right hne.symm)
      (fun hnot ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hki)) hnot), ite_eq_left rfl]
  · rw [Nat.choose_eq_zero_of_lt (not_le.mp hki), Nat.cast_zero, zero_mul, zero_mul]
    exact Finset.sum_eq_zero fun j hj ↦ ite_eq_right (by have := Finset.mem_range.mp hj; omega)

private lemma centralWeightedDelannoy_eq_sum_oddDoubleFactRatio {R : Type*} [CommRing R]
    [Algebra ℚ R] (α β γ : R) (n : ℕ) :
    centralWeightedDelannoy α β γ n =
      ∑ i ∈ Finset.range (n + 1),
        algebraMap ℚ R (oddDoubleFactRatio i) * (i.choose (n - i) : R) *
          (2 * (2 * α * β + γ)) ^ (2 * i - n) * (-(γ ^ 2)) ^ (n - i) := by
  set B : R := 2 * (2 * α * β + γ); set C : R := -(γ ^ 2)
  let w : R⟦X⟧ := PowerSeries.C B * PowerSeries.X + PowerSeries.C C * PowerSeries.X ^ 2
  have hw0 : PowerSeries.constantCoeff w = 0 := by simp [w]
  have hw_subst : PowerSeries.HasSubst w := PowerSeries.HasSubst.of_constantCoeff_zero' hw0
  let F : R⟦X⟧ := PowerSeries.map (algebraMap ℚ R) (PowerSeries.mk oddDoubleFactRatio)
  have hF_sq : (1 - PowerSeries.X : R⟦X⟧) * F ^ 2 = 1 := by
    simpa [F] using congrArg (PowerSeries.map (algebraMap ℚ R)) one_sub_X_mul_oddDoubleFactRatio_sq
  have hsubst_eq : PowerSeries.substAlgHom hw_subst ((1 - PowerSeries.X : R⟦X⟧) * F ^ 2) = 1 := by
    rw [hF_sq, map_one]
  rw [map_mul, map_pow, map_sub, map_one, PowerSeries.substAlgHom_X hw_subst,
    PowerSeries.coe_substAlgHom hw_subst, show (1 : R⟦X⟧) - w =
      centralWeightedDelannoyDiscSeries α β γ by
        rw [centralWeightedDelannoyDiscSeries_def]; simp only [w, B, C, map_neg]; ring] at hsubst_eq
  have hG_eq : PowerSeries.subst w F = centralWeightedDelannoySeries α β γ := by
    have hsq : (PowerSeries.subst w F) ^ 2 = centralWeightedDelannoySeries α β γ ^ 2 :=
      (PowerSeries.isUnit_iff_constantCoeff.mpr (by simp)).mul_left_cancel
        (hsubst_eq.trans (centralWeightedDelannoyDiscSeries_mul_sq α β γ).symm)
    have h0_subst : PowerSeries.constantCoeff (PowerSeries.subst w F) = 1 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_subst' hw_subst,
        finsum_eq_single _ 0 (fun d hd ↦ by
          rw [PowerSeries.coeff_zero_eq_constantCoeff, map_pow, hw0, zero_pow hd, smul_zero])]
      simp [F]
    have h2unit : IsUnit (2 : R) := by
      simpa [map_ofNat] using (isUnit_of_invertible (2 : ℚ)).map (algebraMap ℚ R)
    exact PowerSeries.eq_of_sq_eq_of_constantCoeff (by simp [h0_subst])
      (by rw [h0_subst, mul_one]; exact h2unit) hsq rfl
  have hcoeff := congrArg (PowerSeries.coeff n) hG_eq
  rw [coeff_centralWeightedDelannoySeries, PowerSeries.coeff_subst' hw_subst] at hcoeff
  rw [← hcoeff]
  have hw_fac : ∀ i, w ^ i =
      PowerSeries.X ^ i * (PowerSeries.C B + PowerSeries.C C * PowerSeries.X) ^ i :=
    fun i ↦ by rw [← mul_pow]; congr 1; simp only [w]; ring
  rw [finsum_eq_sum_of_support_subset _ (s := Finset.range (n + 1)) (fun i hi ↦ by
    by_contra hnot; rw [Finset.mem_coe, Finset.mem_range, not_lt] at hnot
    exact hi (by dsimp; rw [hw_fac, PowerSeries.coeff_X_pow_mul', ite_eq_right (not_le.mpr hnot),
      mul_zero]))]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [hw_fac, PowerSeries.coeff_X_pow_mul', ite_eq_left hin, coeff_binomial_linear_X, smul_eq_mul]
  simp only [F, PowerSeries.coeff_map, PowerSeries.coeff_mk, show i - (n - i) = 2 * i - n by omega]
  ring

/-- Qi et al. double-factorial closed form for central Delannoy numbers:
`D(n, n) = ((-1)^n / 6^n) * ∑ i ∈ range (n + 1),`
`(-1)^i * 6^(2i) * oddDoubleFactRatio i * C(i, n - i)`. -/
theorem centralDelannoyNumber_eq_sum_doubleFactorial (n : ℕ) :
    (PaperLib.Nat.centralDelannoyNumber n : ℚ) =
      ((-1 : ℚ) ^ n / 6 ^ n) * ∑ i ∈ Finset.range (n + 1),
        (-1 : ℚ) ^ i * 6 ^ (2 * i) * oddDoubleFactRatio i * (i.choose (n - i) : ℚ) := by
  have h := centralWeightedDelannoy_eq_sum_oddDoubleFactRatio (R := ℚ) 1 1 1 n
  rw [centralWeightedDelannoy_one_one_one] at h; rw [h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  by_cases h2i : n ≤ 2 * i
  · have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hsign : (-1 : ℚ) ^ n * (-1 : ℚ) ^ i = (-1 : ℚ) ^ (n - i) := by
      rw [← pow_add, show n + i = (n - i) + 2 * i by omega, pow_add, pow_mul]; norm_num
    have h6 : (6 : ℚ) ^ (2 * i) / (6 : ℚ) ^ n = (6 : ℚ) ^ (2 * i - n) := by
      rw [div_eq_iff (pow_ne_zero n (by norm_num)), ← pow_add, Nat.sub_add_cancel h2i]
    rw [show (2 * (2 * (1 : ℚ) * 1 + 1)) = 6 by norm_num, show -((1 : ℚ) ^ 2) = -1 by norm_num,
      Algebra.algebraMap_self, RingHom.id_apply, ← hsign, ← h6]; ring
  · simp [Nat.choose_eq_zero_of_lt (by omega : i < n - i)]

end DoubleFactorial

section AnalyticCentral

private lemma hasSum_oddDoubleFactRatio_mul_pow {x : ℝ} (hx : |x| < 1) :
    HasSum (fun n ↦ (oddDoubleFactRatio n : ℝ) * x ^ n) (1 / √(1 - x)) := by
  have hmem : x ∈ Metric.eball (0 : ℝ) 1 := by
    simpa [Metric.mem_eball, edist_dist, dist_zero_right, eNorm_eq_nnNorm,
      ENNReal.coe_lt_one_iff] using hx
  have hsum := (Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero (2⁻¹ : ℝ)).hasSum hmem
  rw [zero_add, show 1 / (1 - x) ^ (2⁻¹ : ℝ) = 1 / √(1 - x) by
    rw [Real.sqrt_eq_rpow, show (1 : ℝ) / 2 = 2⁻¹ by norm_num]] at hsum
  refine hsum.congr_fun fun n ↦ ?_
  have hcoeff : Ring.choose ((2⁻¹ : ℝ) + n - 1) n = (oddDoubleFactRatio n : ℝ) := by
    induction n with
    | zero => simp [oddDoubleFactRatio]
    | succ n ih =>
      have hsmul := Ring.choose_add_smul_choose ((2⁻¹ : ℝ) + n - 1) n 1
      rw [show (2⁻¹ : ℝ) + n - 1 + (1 : ℕ) = (2⁻¹ : ℝ) + (n + 1 : ℕ) - 1 by push_cast; ring,
        Nat.choose_one_right, Ring.choose_one_right, nsmul_eq_mul] at hsmul
      have hsmul' : ((n : ℝ) + 1) * Ring.choose ((2⁻¹ : ℝ) + ((n + 1 : ℕ) : ℝ) - 1) (n + 1) =
          ((2 * n + 1 : ℝ) / 2) * Ring.choose ((2⁻¹ : ℝ) + n - 1) n := by
        have h1 : (2⁻¹ : ℝ) + ((n + 1 : ℕ) : ℝ) - 1 = (2 * n + 1 : ℝ) / 2 := by push_cast; ring
        have h2 : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; rfl
        rw [← h2, ← h1]; exact hsmul
      have hrec : Ring.choose ((2⁻¹ : ℝ) + (n + 1 : ℕ) - 1) (n + 1) =
          ((2 * n + 1 : ℝ) / (2 * (n + 1))) * Ring.choose ((2⁻¹ : ℝ) + n - 1) n := by
        rw [eq_comm, div_mul_eq_mul_div, div_eq_iff (by positivity : (2 * ((n : ℝ) + 1)) ≠ 0)]
        linarith
      have hcb := congrArg (fun k : ℕ ↦ (k : ℝ)) (Nat.succ_mul_centralBinom_succ n)
      push_cast at hcb
      rw [hrec, ih, oddDoubleFactRatio_eq_choose_div_four_pow,
        oddDoubleFactRatio_eq_choose_div_four_pow, ← Nat.centralBinom_eq_two_mul_choose,
        ← Nat.centralBinom_eq_two_mul_choose]
      push_cast; rw [pow_succ]; field_simp; linarith
  simp only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, hcoeff]

/-- Real analytic central weighted Delannoy generating series (`HasSum` form) on the disc
`|2 * (2 * α * β + γ) * z| + |γ ^ 2 * z ^ 2| < 1`. -/
theorem hasSum_centralWeightedDelannoy_mul_pow {α β γ z : ℝ}
    (hz : |2 * (2 * α * β + γ) * z| + |γ ^ 2 * z ^ 2| < 1) :
    HasSum (fun n ↦ centralWeightedDelannoy α β γ n * z ^ n)
      (1 / √(1 - 2 * (2 * α * β + γ) * z + γ ^ 2 * z ^ 2)) := by
  set B : ℝ := 2 * (2 * α * β + γ); set C : ℝ := -(γ ^ 2)
  let g : ℕ × ℕ → ℝ := fun p ↦ if p.2 ≤ p.1 then
    (oddDoubleFactRatio p.1 : ℝ) * (p.1.choose p.2 : ℝ) * (B * z) ^ (p.1 - p.2) * (C * z ^ 2) ^ p.2
    else 0
  have hθ : |B * z| + |C * z ^ 2| < 1 := by simpa only [B, C, neg_mul, abs_neg] using hz
  have hsum_norm : Summable fun p : ℕ × ℕ ↦ |g p| := by
    rw [summable_prod_of_nonneg (fun _ ↦ abs_nonneg _)]
    refine ⟨fun i ↦ summable_of_ne_finset_zero (s := Finset.range (i + 1)) fun j hj ↦ by
      simp [g, show ¬ j ≤ i by simpa [Finset.mem_range] using hj], ?_⟩
    simp_rw [show ∀ i, ∑' j, |g (i, j)| =
        (oddDoubleFactRatio i : ℝ) * (|B * z| + |C * z ^ 2|) ^ i from fun i ↦ by
      rw [tsum_eq_sum (s := Finset.range (i + 1)) (fun j hj ↦ by
        simp [g, show ¬ j ≤ i by simpa [Finset.mem_range] using hj]),
        add_comm |B * z| |C * z ^ 2|, add_pow, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hnn : (0 : ℝ) ≤ (oddDoubleFactRatio i : ℝ) := by
        exact_mod_cast oddDoubleFactRatio_nonneg i
      simp only [g, ite_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)), abs_mul, abs_pow,
        Nat.abs_cast, abs_of_nonneg hnn]; ring]
    refine (summable_geometric_of_lt_one (by positivity) hθ).of_nonneg_of_le
      (fun i ↦ mul_nonneg (by exact_mod_cast oddDoubleFactRatio_nonneg i) (by positivity))
      fun i ↦ ?_
    have hle : (oddDoubleFactRatio i : ℝ) ≤ 1 := by exact_mod_cast oddDoubleFactRatio_le_one i
    nlinarith [pow_nonneg (by positivity : 0 ≤ |B * z| + |C * z ^ 2|) i]
  have hg : Summable g := hsum_norm.of_norm
  have hsum_val : ∑' p : ℕ × ℕ, g p = 1 / √(1 - 2 * (2 * α * β + γ) * z + γ ^ 2 * z ^ 2) := by
    rw [hg.tsum_prod]
    simp_rw [show ∀ i, ∑' j, g (i, j) = (oddDoubleFactRatio i : ℝ) * (B * z + C * z ^ 2) ^ i from
      fun i ↦ by
        rw [tsum_eq_sum (s := Finset.range (i + 1)) (fun j hj ↦ by
          simp [g, show ¬ j ≤ i by simpa [Finset.mem_range] using hj]),
          add_comm (B * z) (C * z ^ 2), add_pow, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j hj ↦ by
          simp only [g, ite_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]; ring]
    rw [(hasSum_oddDoubleFactRatio_mul_pow ((abs_add_le _ _).trans_lt hθ)).tsum_eq]
    congr 2; simp only [B, C]; ring
  have hfiber := hg.hasSum.tsum_fiberwise (fun q : ℕ × ℕ ↦ q.1 + q.2)
  rw [hsum_val] at hfiber; refine hfiber.congr_fun fun n ↦ ?_
  have hfib_eq : ∑' p : (fun q : ℕ × ℕ ↦ q.1 + q.2) ⁻¹' {n}, g p =
      ∑ i ∈ Finset.range (n + 1), g (i, n - i) := by
    let e : (Finset.range (n + 1)) ≃ ((fun q : ℕ × ℕ ↦ q.1 + q.2) ⁻¹' {n}) :=
      { toFun := fun i ↦ ⟨(i.1, n - i.1), by
          simp [Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp i.2))]⟩
        invFun := fun p ↦ ⟨p.1.1, by
          have hp : p.1.1 + p.1.2 = n := p.2; rw [Finset.mem_range]; omega⟩
        left_inv := fun _ ↦ Subtype.ext rfl
        right_inv := fun p ↦ Subtype.ext (Prod.ext rfl
          (by have hp : p.1.1 + p.1.2 = n := p.2; dsimp; omega)) }
    rw [← e.tsum_eq, tsum_fintype, Finset.univ_eq_attach]
    exact Finset.sum_attach (Finset.range (n + 1)) fun i ↦ g (i, n - i)
  rw [hfib_eq, centralWeightedDelannoy_eq_sum_oddDoubleFactRatio (R := ℝ) α β γ n, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  by_cases h2i : n - i ≤ i
  · have halg : ∀ q : ℚ, algebraMap ℚ ℝ q = (q : ℝ) := fun _ ↦ rfl
    simp only [g, ite_eq_left h2i, show i - (n - i) = 2 * i - n by omega, halg]
    rw [show z ^ n = z ^ (2 * i - n) * (z ^ 2) ^ (n - i) by
        rw [← pow_mul, ← pow_add, show 2 * i - n + 2 * (n - i) = n by omega],
      mul_pow B z, mul_pow C (z ^ 2)]; ring
  · simp [g, h2i, Nat.choose_eq_zero_of_lt (by omega : i < n - i)]

/-- Real analytic central weighted Delannoy generating series (`tsum` form) on the disc
`|2 * (2 * α * β + γ) * z| + |γ ^ 2 * z ^ 2| < 1`. -/
theorem tsum_centralWeightedDelannoy_mul_pow {α β γ z : ℝ}
    (hz : |2 * (2 * α * β + γ) * z| + |γ ^ 2 * z ^ 2| < 1) :
    ∑' n, centralWeightedDelannoy α β γ n * z ^ n =
      1 / √(1 - 2 * (2 * α * β + γ) * z + γ ^ 2 * z ^ 2) :=
  (hasSum_centralWeightedDelannoy_mul_pow hz).tsum_eq

/-- Summability of the real central weighted Delannoy generating series when
`|2 * (2 * α * β + γ) * z| + |γ ^ 2 * z ^ 2| < 1`. -/
theorem summable_centralWeightedDelannoy_mul_pow {α β γ z : ℝ}
    (hz : |2 * (2 * α * β + γ) * z| + |γ ^ 2 * z ^ 2| < 1) :
    Summable fun n ↦ centralWeightedDelannoy α β γ n * z ^ n :=
  (hasSum_centralWeightedDelannoy_mul_pow hz).summable

/-- Real analytic central weighted Delannoy generating series (`HasSum` form) in the full
convergence disc `(√(α * β) + √(α * β + γ)) ^ 2 * |z| < 1` when `0 ≤ α * β` and `0 ≤ α * β + γ`. -/
theorem hasSum_centralWeightedDelannoy_mul_pow_of_nonneg {α β γ z : ℝ}
    (hu : 0 ≤ α * β) (hv : 0 ≤ α * β + γ)
    (hz : (√(α * β) + √(α * β + γ)) ^ 2 * |z| < 1) :
    HasSum (fun n ↦ centralWeightedDelannoy α β γ n * z ^ n)
      (1 / √(1 - 2 * (2 * α * β + γ) * z + γ ^ 2 * z ^ 2)) := by
  set u : ℝ := α * β; set v : ℝ := α * β + γ
  set r₁ : ℝ := (√u + √v) ^ 2; set r₂ : ℝ := (√v - √u) ^ 2
  have hr1_sum : r₁ + r₂ = 2 * (2 * α * β + γ) := by
    simp only [r₁, r₂, u, v]; nlinarith [Real.sq_sqrt hu, Real.sq_sqrt hv]
  have hr1_prod : r₁ * r₂ = γ ^ 2 := by
    have hdiff : (√v + √u) * (√v - √u) = γ := by
      simp only [u, v]; nlinarith [Real.sq_sqrt hu, Real.sq_sqrt hv]
    calc r₁ * r₂ = ((√v + √u) * (√v - √u)) ^ 2 := by simp only [r₁, r₂]; ring
      _ = γ ^ 2 := by rw [hdiff]
  have hr2_le : r₂ ≤ r₁ := by simp only [r₁, r₂]; nlinarith [Real.sqrt_nonneg u, Real.sqrt_nonneg v]
  have hr1_lt : |r₁ * z| < 1 := by rw [abs_mul, abs_of_nonneg (sq_nonneg _)]; exact hz
  have hr2_lt : |r₂ * z| < 1 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
    exact (mul_le_mul_of_nonneg_right hr2_le (abs_nonneg z)).trans_lt hz
  have hnorm : ∀ r : ℝ, |r * z| < 1 →
      Summable fun n ↦ ‖(oddDoubleFactRatio n : ℝ) * (r * z) ^ n‖ := fun r hr ↦
    (summable_geometric_of_lt_one (abs_nonneg _) hr).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      fun n ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_pow,
        abs_of_nonneg (by exact_mod_cast oddDoubleFactRatio_nonneg n)]
      have hle : (oddDoubleFactRatio n : ℝ) ≤ 1 := by exact_mod_cast oddDoubleFactRatio_le_one n
      nlinarith [pow_nonneg (abs_nonneg (r * z)) n]
  have hcauchy := hasSum_sum_range_mul_of_summable_norm (hnorm r₁ hr1_lt) (hnorm r₂ hr2_lt)
  rw [(hasSum_oddDoubleFactRatio_mul_pow hr1_lt).tsum_eq,
    (hasSum_oddDoubleFactRatio_mul_pow hr2_lt).tsum_eq, one_div_mul_one_div,
    ← Real.sqrt_mul (by linarith [(abs_lt.mp hr1_lt).2] : 0 ≤ 1 - r₁ * z),
    show (1 - r₁ * z) * (1 - r₂ * z) = 1 - 2 * (2 * α * β + γ) * z + γ ^ 2 * z ^ 2 by
      linear_combination -z * hr1_sum + z ^ 2 * hr1_prod] at hcauchy
  let F : ℝ → ℝ⟦X⟧ := fun r ↦
    PowerSeries.rescale r (PowerSeries.map (algebraMap ℚ ℝ) (PowerSeries.mk oddDoubleFactRatio))
  have hF : ∀ r, (1 - PowerSeries.C r * PowerSeries.X) * F r ^ 2 = 1 := fun r ↦ by
    simpa [F, PowerSeries.rescale_X] using
      congrArg (PowerSeries.rescale r ∘ PowerSeries.map (algebraMap ℚ ℝ))
        one_sub_X_mul_oddDoubleFactRatio_sq
  have h0F : ∀ r, PowerSeries.constantCoeff (F r) = 1 := fun r ↦ by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_rescale]
    simp [PowerSeries.coeff_map, PowerSeries.coeff_mk]
  have hQ_fac : (1 - PowerSeries.C r₁ * PowerSeries.X) * (1 - PowerSeries.C r₂ * PowerSeries.X) =
      centralWeightedDelannoyDiscSeries α β γ := by
    rw [centralWeightedDelannoyDiscSeries_def, ← hr1_sum, ← hr1_prod, map_add, map_mul]; ring
  have hQunit : IsUnit (centralWeightedDelannoyDiscSeries α β γ) :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (by simp)
  have hF12_sq : (F r₁ * F r₂) ^ 2 = centralWeightedDelannoySeries α β γ ^ 2 :=
    hQunit.mul_left_cancel <| by
      calc centralWeightedDelannoyDiscSeries α β γ * (F r₁ * F r₂) ^ 2
          = ((1 - PowerSeries.C r₁ * PowerSeries.X) * F r₁ ^ 2) *
              ((1 - PowerSeries.C r₂ * PowerSeries.X) * F r₂ ^ 2) := by rw [← hQ_fac]; ring
        _ = 1 := by rw [hF r₁, hF r₂, mul_one]
        _ = centralWeightedDelannoyDiscSeries α β γ * centralWeightedDelannoySeries α β γ ^ 2 :=
              (centralWeightedDelannoyDiscSeries_mul_sq α β γ).symm
  have hF12_eq : F r₁ * F r₂ = centralWeightedDelannoySeries α β γ :=
    PowerSeries.eq_of_sq_eq_of_constantCoeff (by simp [h0F]) (by simp [h0F]) hF12_sq rfl
  refine hcauchy.congr_fun fun n ↦ ?_
  have hcoeff := congrArg (PowerSeries.coeff n) hF12_eq
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    coeff_centralWeightedDelannoySeries] at hcoeff
  rw [← hcoeff, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have halg : ∀ q : ℚ, algebraMap ℚ ℝ q = (q : ℝ) := fun _ ↦ rfl
  simp only [F, PowerSeries.coeff_rescale, PowerSeries.coeff_map, PowerSeries.coeff_mk, mul_pow,
    halg]
  rw [show z ^ n = z ^ k * z ^ (n - k) by
    rw [← pow_add, Nat.add_sub_cancel' (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]]; ring

/-- Real analytic central weighted Delannoy generating series (`tsum` form) in the full
convergence disc `(√(α * β) + √(α * β + γ)) ^ 2 * |z| < 1` when `0 ≤ α * β` and `0 ≤ α * β + γ`. -/
theorem tsum_centralWeightedDelannoy_mul_pow_of_nonneg {α β γ z : ℝ}
    (hu : 0 ≤ α * β) (hv : 0 ≤ α * β + γ)
    (hz : (√(α * β) + √(α * β + γ)) ^ 2 * |z| < 1) :
    ∑' n, centralWeightedDelannoy α β γ n * z ^ n =
      1 / √(1 - 2 * (2 * α * β + γ) * z + γ ^ 2 * z ^ 2) :=
  (hasSum_centralWeightedDelannoy_mul_pow_of_nonneg hu hv hz).tsum_eq

/-- Real analytic generating function for classical central Delannoy numbers (`HasSum` form) on
the exact convergence disc `|z| < 3 - 2 * √2`. -/
theorem hasSum_centralDelannoyNumber_mul_pow {z : ℝ} (hz : |z| < 3 - 2 * √2) :
    HasSum (fun n ↦ (PaperLib.Nat.centralDelannoyNumber n : ℝ) * z ^ n)
      (1 / √(1 - 6 * z + z ^ 2)) := by
  have hrad : (√((1 : ℝ) * 1) + √((1 : ℝ) * 1 + 1)) ^ 2 * |z| < 1 := by
    have hsq : (√((1 : ℝ) * 1) + √((1 : ℝ) * 1 + 1)) ^ 2 = 3 + 2 * √2 := by
      simp only [mul_one, Real.sqrt_one, one_add_one_eq_two]
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have hprod : (3 + 2 * √2) * (3 - 2 * √2) = 1 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have hpos : (0 : ℝ) < 3 + 2 * √2 := by positivity
    rw [hsq]; nlinarith
  simpa only [centralWeightedDelannoy_one_one_one, mul_one, one_pow, one_mul,
    show (2 * (2 + 1) : ℝ) = 6 by norm_num] using
    hasSum_centralWeightedDelannoy_mul_pow_of_nonneg (α := (1 : ℝ)) (β := 1) (γ := 1)
      (by norm_num) (by norm_num) hrad

/-- Real analytic generating function for classical central Delannoy numbers (`tsum` form) on
the exact convergence disc `|z| < 3 - 2 * √2`:
`∑' n, (PaperLib.Nat.centralDelannoyNumber n : ℝ) * z ^ n = 1 / √(1 - 6 * z + z ^ 2)`. -/
theorem tsum_centralDelannoyNumber_mul_pow {z : ℝ} (hz : |z| < 3 - 2 * √2) :
    ∑' n, (PaperLib.Nat.centralDelannoyNumber n : ℝ) * z ^ n = 1 / √(1 - 6 * z + z ^ 2) :=
  (hasSum_centralDelannoyNumber_mul_pow hz).tsum_eq

end AnalyticCentral

section IntegralRepresentation

/-- Trigonometric integral representation of the classical central Delannoy numbers:
`(PaperLib.Nat.centralDelannoyNumber n : ℝ) =`
`(1 / Real.pi) * ∫ θ in 0..Real.pi, (3 + 2 * √2 * cos θ) ^ n`. -/
theorem centralDelannoyNumber_eq_integral_cos (n : ℕ) :
    (PaperLib.Nat.centralDelannoyNumber n : ℝ) =
      (1 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, (3 + 2 * √2 * Real.cos θ) ^ n := by
  let g : ℝ → ℝ := fun θ ↦ 3 + 2 * √2 * Real.cos θ
  let I : ℕ → ℝ := fun k ↦ (1 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, g θ ^ k
  have hI0 : I 0 = 1 := by simp [I, Real.pi_ne_zero]
  have hI1 : I 1 = 3 := by
    have hcos : ∫ θ in (0 : ℝ)..Real.pi, Real.cos θ = 0 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ ↦ Real.hasDerivAt_sin θ)
        (Real.continuous_cos.intervalIntegrable _ _), Real.sin_pi, Real.sin_zero, sub_self]
    simp only [I, pow_one, g]
    rw [intervalIntegral.integral_add intervalIntegrable_const
        (Real.continuous_cos.intervalIntegrable _ _ |>.const_mul _),
      intervalIntegral.integral_const_mul, hcos, mul_zero, add_zero,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    field_simp [Real.pi_ne_zero]
  have hIrec : ∀ k : ℕ, (k + 2 : ℝ) * I (k + 2) + (k + 1 : ℝ) * I k =
      3 * (2 * k + 3 : ℝ) * I (k + 1) := fun k ↦ by
    let F : ℝ → ℝ := fun θ ↦ 2 * √2 * Real.sin θ * g θ ^ (k + 1)
    let f : ℝ → ℝ := fun θ ↦
      (k + 2 : ℝ) * g θ ^ (k + 2) - 3 * (2 * k + 3 : ℝ) * g θ ^ (k + 1) + (k + 1 : ℝ) * g θ ^ k
    have hderiv : ∀ θ, HasDerivAt F (f θ) θ := fun θ ↦ by
      have hg : HasDerivAt g (-(2 * √2 * Real.sin θ)) θ := by
        simpa only [g, zero_add, mul_neg] using
          ((Real.hasDerivAt_cos θ).const_mul (2 * √2)).const_add 3
      have hpow : HasDerivAt (fun x ↦ g x ^ (k + 1))
          (((k + 1 : ℕ) : ℝ) * g θ ^ k * (-(2 * √2 * Real.sin θ))) θ := by
        simpa only [Function.comp_def, Nat.add_sub_cancel] using
          (hasDerivAt_pow (k + 1) (g θ)).comp θ hg
      refine (((Real.hasDerivAt_sin θ).const_mul (2 * √2)).mul hpow).congr_deriv ?_
      have hsq : (2 * √2 * Real.sin θ) ^ 2 = -(g θ) ^ 2 + 6 * g θ - 1 := by
        have hcs : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
        have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        simp only [g]; nlinarith [hcs, h2]
      push_cast
      calc 2 * √2 * Real.cos θ * g θ ^ (k + 1) +
            2 * √2 * Real.sin θ * (((k : ℝ) + 1) * g θ ^ k * -(2 * √2 * Real.sin θ))
          = (g θ - 3) * g θ ^ (k + 1) - ((k : ℝ) + 1) * (2 * √2 * Real.sin θ) ^ 2 * g θ ^ k := by
            rw [show 2 * √2 * Real.cos θ = g θ - 3 by simp only [g]; ring]; ring
        _ = f θ := by rw [hsq]; simp only [f, pow_succ]; ring
    have hg_cont : Continuous g := continuous_const.add (continuous_const.mul Real.continuous_cos)
    have hcont : Continuous f := ((continuous_const.mul (hg_cont.pow (k + 2))).sub
      (continuous_const.mul (hg_cont.pow (k + 1)))).add (continuous_const.mul (hg_cont.pow k))
    have hint0 : ∫ θ in (0 : ℝ)..Real.pi, f θ = 0 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ ↦ hderiv θ)
        (hcont.intervalIntegrable _ _)]; simp [F]
    have hg_int : ∀ m, IntervalIntegrable (fun θ ↦ g θ ^ m) MeasureTheory.volume 0 Real.pi :=
      fun m ↦ (hg_cont.pow m).intervalIntegrable _ _
    simp only [f] at hint0
    rw [intervalIntegral.integral_add
          (((hg_int (k + 2)).const_mul _).sub ((hg_int (k + 1)).const_mul _))
          ((hg_int k).const_mul _),
        intervalIntegral.integral_sub ((hg_int (k + 2)).const_mul _) ((hg_int (k + 1)).const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul] at hint0
    have hscaled : (1 / Real.pi) * ((k + 2 : ℝ) * (∫ θ in (0 : ℝ)..Real.pi, g θ ^ (k + 2)) -
        3 * (2 * k + 3 : ℝ) * (∫ θ in (0 : ℝ)..Real.pi, g θ ^ (k + 1)) +
        (k + 1 : ℝ) * (∫ θ in (0 : ℝ)..Real.pi, g θ ^ k)) = 0 := by rw [hint0, mul_zero]
    simp only [I]; linear_combination hscaled
  suffices h : ∀ m : ℕ, (PaperLib.Nat.centralDelannoyNumber m : ℝ) = I m ∧
      (PaperLib.Nat.centralDelannoyNumber (m + 1) : ℝ) = I (m + 1) from (h n).1
  intro m; induction m with
  | zero => exact ⟨by simp [hI0], by simp [hI1]⟩
  | succ m ih =>
    refine ⟨ih.2, ?_⟩
    have hD := congrArg (fun k : ℕ ↦ (k : ℝ))
      (PaperLib.Nat.centralDelannoyNumber_comtet_recurrence m)
    push_cast at hD; have hI := hIrec m; rw [← ih.1, ← ih.2] at hI
    apply mul_left_cancel₀ (by positivity : (m + 2 : ℝ) ≠ 0); linear_combination hD - hI

/-- Stieltjes-type integral representation of the classical central Delannoy numbers:
`(PaperLib.Nat.centralDelannoyNumber n : ℝ) = (1 / Real.pi) * ∫ t in (3 - 2 * √2)..(3 + 2 * √2),`
`t ^ (-(n : ℤ) - 1) / √((t - (3 - 2 * √2)) * ((3 + 2 * √2) - t))`. -/
theorem centralDelannoyNumber_eq_integral (n : ℕ) :
    (PaperLib.Nat.centralDelannoyNumber n : ℝ) = (1 / Real.pi) *
      ∫ t in (3 - 2 * √2)..(3 + 2 * √2),
        t ^ (-(n : ℤ) - 1) / √((t - (3 - 2 * √2)) * ((3 + 2 * √2) - t)) := by
  rw [centralDelannoyNumber_eq_integral_cos n]; congr 1
  set a : ℝ := 3 - 2 * √2; set b : ℝ := 3 + 2 * √2
  have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hab_prod : a * b = 1 := by simp only [a, b]; nlinarith [h2]
  have ha_pos : 0 < a := by
    have : 2 * √2 < 3 := by nlinarith [h2, Real.sqrt_nonneg 2]
    linarith [show a = 3 - 2 * √2 from rfl]
  have hab : a < b := by
    have := Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2); simp only [a, b]; linarith
  rw [intervalIntegral.integral_of_le Real.pi_pos.le, MeasureTheory.integral_Ioc_eq_integral_Ioo,
    intervalIntegral.integral_of_le hab.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  have hinv_img : (fun s : ℝ ↦ s⁻¹) '' Set.Ioo a b = Set.Ioo a b := by
    have ha_inv : a = b⁻¹ := eq_inv_of_mul_eq_one_left (by linarith [hab_prod])
    have hb_inv : b = a⁻¹ := eq_inv_of_mul_eq_one_right hab_prod
    ext t; simp only [Set.mem_image, Set.mem_Ioo]
    refine ⟨fun ⟨s, ⟨has, hsb⟩, hst⟩ ↦ ?_, fun ⟨hat, htb⟩ ↦ ⟨t⁻¹, ⟨?_, ?_⟩, inv_inv t⟩⟩
    · subst hst; exact ⟨ha_inv ▸ inv_strictAnti₀ (ha_pos.trans has) hsb,
        hb_inv ▸ inv_strictAnti₀ ha_pos has⟩
    · exact ha_inv ▸ inv_strictAnti₀ (ha_pos.trans hat) htb
    · exact hb_inv ▸ inv_strictAnti₀ ha_pos hat
  have hstep1 : ∫ t in Set.Ioo a b, t ^ (-(n : ℤ) - 1) / √((t - a) * (b - t)) =
      ∫ s in Set.Ioo a b, s ^ n / √((s - a) * (b - s)) := by
    conv_lhs => rw [← hinv_img]
    rw [MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
      (fun s hs ↦ (hasDerivAt_inv (ha_pos.trans hs.1).ne').hasDerivWithinAt)
      (fun _ _ _ _ h ↦ inv_injective h)]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    have hs_pos : 0 < s := ha_pos.trans hs.1
    have hrad : (s⁻¹ - a) * (b - s⁻¹) = (s - a) * (b - s) / s ^ 2 := by
      have hs0 : s ≠ 0 := hs_pos.ne'; field_simp; linear_combination (1 - s ^ 2) * hab_prod
    have hsqrt : √((s⁻¹ - a) * (b - s⁻¹)) = √((s - a) * (b - s)) / s := by
      rw [hrad, Real.sqrt_div (mul_nonneg (sub_nonneg.mpr hs.1.le) (sub_nonneg.mpr hs.2.le)),
        Real.sqrt_sq hs_pos.le]
    have hpow : (s⁻¹) ^ (-(n : ℤ) - 1) = s ^ (n + 1) := by
      rw [show -(n : ℤ) - 1 = -((n + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast,
        inv_pow, inv_inv]
    simp only [smul_eq_mul, abs_neg, abs_of_pos (inv_pos.mpr (sq_pos_of_pos hs_pos)), hsqrt, hpow]
    have hsq_pos : 0 < √((s - a) * (b - s)) :=
      Real.sqrt_pos.mpr (mul_pos (sub_pos.mpr hs.1) (sub_pos.mpr hs.2))
    field_simp [hs_pos.ne', hsq_pos.ne']; rw [pow_succ']
  let trigMap : ℝ → ℝ := fun θ ↦ 3 + 2 * √2 * Real.cos θ
  have htrig_img : trigMap '' Set.Ioo 0 Real.pi = Set.Ioo a b := by
    ext s; simp only [Set.mem_image, Set.mem_Ioo, trigMap]; constructor
    · rintro ⟨θ, ⟨hθ0, hθπ⟩, rfl⟩
      have hc1 : -1 < Real.cos θ := by
        simpa only [Real.cos_pi] using Real.strictAntiOn_cos ⟨hθ0.le, hθπ.le⟩
          ⟨Real.pi_pos.le, le_rfl⟩ hθπ
      have hc2 : Real.cos θ < 1 := by
        simpa only [Real.cos_zero] using Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
          ⟨hθ0.le, hθπ.le⟩ hθ0
      have hpos2 : 0 < 2 * √2 := by positivity
      exact ⟨by simp only [a]; nlinarith [hpos2], by simp only [b]; nlinarith [hpos2]⟩
    · intro ⟨has, hsb⟩
      set u : ℝ := (s - 3) / (2 * √2); have hpos2 : 0 < 2 * √2 := by positivity
      have hu1 : -1 < u := by rw [lt_div_iff₀ hpos2]; simp only [a] at has; linarith
      have hu2 : u < 1 := by rw [div_lt_iff₀ hpos2]; simp only [b] at hsb; linarith
      refine ⟨Real.arccos u, ⟨Real.arccos_pos.mpr hu2, Real.arccos_lt_pi.mpr hu1⟩, ?_⟩
      rw [Real.cos_arccos hu1.le hu2.le]; simp only [u]; field_simp [hpos2.ne']; ring
  have htrig_deriv : ∀ θ ∈ Set.Ioo 0 Real.pi,
      HasDerivWithinAt trigMap (-(2 * √2 * Real.sin θ)) (Set.Ioo 0 Real.pi) θ := fun θ _ ↦ by
    simpa only [trigMap, zero_add, mul_neg] using
      (((Real.hasDerivAt_cos θ).const_mul (2 * √2)).const_add 3).hasDerivWithinAt
  have htrig_inj : Set.InjOn trigMap (Set.Ioo 0 Real.pi) := fun θ₁ h₁ θ₂ h₂ heq ↦
    Real.injOn_cos ⟨h₁.1.le, h₁.2.le⟩ ⟨h₂.1.le, h₂.2.le⟩ <|
      mul_left_cancel₀ (by positivity : (2 * √2 : ℝ) ≠ 0) (by simp only [trigMap] at heq; linarith)
  rw [hstep1, ← htrig_img,
    MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo htrig_deriv htrig_inj]
  refine (MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun θ hθ ↦ ?_).symm
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  have hjac_pos : 0 < 2 * √2 * Real.sin θ := by positivity
  have hrad : (trigMap θ - a) * (b - trigMap θ) = (2 * √2 * Real.sin θ) ^ 2 := by
    have hcs : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
    simp only [trigMap, a, b]; nlinarith [hcs, h2]
  simp only [smul_eq_mul, abs_neg, abs_of_pos hjac_pos, hrad, Real.sqrt_sq hjac_pos.le, trigMap]
  field_simp [hjac_pos.ne']

end IntegralRepresentation

end PaperLib.Combinatorics

end
