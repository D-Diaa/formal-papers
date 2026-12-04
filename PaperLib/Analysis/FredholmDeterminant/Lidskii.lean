module

public import PaperLib.Analysis.FredholmDeterminant.AlgMult
public import PaperLib.Analysis.FredholmDeterminant.PlemeljSmithies
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn

import PaperLib.Analysis.FredholmDeterminant.Carleman
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.LogDerivUniformlyOn
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.NormDet
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Topology.Algebra.InfiniteSum.Field
import TauCeti.Analysis.Complex.BorelCaratheodory
import TauCeti.Analysis.Complex.DivisorFactorization
import TauCeti.Analysis.Convex.SimplyConnected
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Basic
import TauCeti.Analysis.Normed.Operator.Compact.Spectrum
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.EckartYoung

/-!
# Hadamard Factorization, Lidskii's Trace Theorem, and Hilbert–Schmidt Weierstrass Products

This module establishes the infinite-product factorizations and trace formulas for trace-class and
Hilbert–Schmidt operators on complete complex Hilbert spaces:

1. **Trace-class Hadamard infinite-product factorization and Lidskii's trace theorem**:
   singular-value product bound, minimal exponential type, genus-0 canonical spectral product,
   Borel–Carathéodory elimination of the exponential factor, `fredholmDet_smul_eq_tprod`,
   `operatorTrace_eq_tsum_algMult`, `operatorTrace_pow_eq_tsum_algMult`, and a concrete non-normal
   witness on `EuclideanSpace ℂ (Fin 2)`.
2. **Hilbert–Schmidt Weierstrass infinite-product factorization, zero order, and block
   multiplicativity for `fredholmDet₂`**:
   locally uniform convergence of `∏' μ, ((1 - z * μ) * exp(z * μ)) ^ A.algMult μ` on `ℂ`,
   global Weierstrass product formulas `fredholmDet₂_neg_smul_eq_tprod` and
   `fredholmDet₂_smul_eq_tprod`, analytic zero-order identification
   `analyticOrderNatAt_fredholmDet₂_neg_smul` and `analyticOrderNatAt_fredholmDet₂_smul`, and
   orthogonal block-triangular multiplicativity `fredholmDet₂_eq_mul_of_invariant`.

## Main declarations

- `ContinuousLinearMap.norm_fredholmDet_smul_le_tprod`,
  `ContinuousLinearMap.exists_norm_fredholmDet_smul_le_exp`,
  `ContinuousLinearMap.fredholmDet_smul_eq_tprod`,
  `ContinuousLinearMap.operatorTrace_eq_tsum_algMult`,
  `ContinuousLinearMap.operatorTrace_pow_eq_tsum_algMult`,
  `ContinuousLinearMap.exists_nonnormal_lidskii_witness`.
- `ContinuousLinearMap.multipliableLocallyUniformlyOn_weierstrassFactor_algMult`,
  `ContinuousLinearMap.fredholmDet₂_neg_smul_eq_tprod`,
  `ContinuousLinearMap.fredholmDet₂_smul_eq_tprod`,
  `ContinuousLinearMap.analyticOrderNatAt_fredholmDet₂_neg_smul`,
  `ContinuousLinearMap.analyticOrderNatAt_fredholmDet₂_smul`,
  `ContinuousLinearMap.fredholmDet₂_eq_mul_of_invariant`.
-/

public section

open Filter Finset Topology InnerProductSpace Metric Set Complex TauCeti.Contour
open scoped ENNReal NNReal InnerProductSpace Matrix BigOperators

namespace ContinuousLinearMap

/-! ## Section 4: Hadamard infinite-product factorization and Lidskii's trace theorem -/

section HadamardAndLidskii

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Singular-value Hadamard product bound for `det(I + z A)`.** -/
theorem norm_fredholmDet_smul_le_tprod {A : H →L[ℂ] H} (hA : A.nuclearENorm < ∞) (z : ℂ) :
    ‖(z • A).fredholmDet‖ ≤ ∏' n : ℕ, (1 + ‖z‖ * (A.singularValue n : ℝ)) := by
  classical
  obtain ⟨ι, b, -⟩ := exists_hilbertBasis ℂ H
  have hsing_sum : Summable (fun n : ℕ ↦ (A.singularValue n : ℝ)) :=
    NNReal.summable_coe.mpr (A.nuclearENorm_ne_top_iff_summable.mp hA.ne)
  have hlog_pos (n : ℕ) : 0 < 1 + ‖z‖ * (A.singularValue n : ℝ) := by positivity
  have hlog_nn (n : ℕ) : 0 ≤ Real.log (1 + ‖z‖ * (A.singularValue n : ℝ)) :=
    Real.log_nonneg (by
      linarith [mul_nonneg (norm_nonneg z) (NNReal.coe_nonneg (A.singularValue n))])
  have hlog_sum := Real.summable_log_one_add_of_summable (hsing_sum.mul_left ‖z‖)
  have hzA : (z • A).nuclearENorm < ∞ := by
    rw [nuclearENorm_smul]; exact ENNReal.mul_lt_top eNorm_lt_top hA
  have hlim_det : Tendsto (fun S : Finset ι ↦
      ‖((Submodule.span ℂ (b '' (S : Set ι))).starProjection ∘L (z • A) ∘L
        (Submodule.span ℂ (b '' (S : Set ι))).starProjection).fredholmDet‖)
      atTop (𝓝 ‖(z • A).fredholmDet‖) := by
    refine (tendsto_fredholmDet_of_tendsto_nuclearENorm hzA
      (Eventually.of_forall fun S ↦ (nuclearENorm_comp_comp_le _ (z • A) _).trans_lt
        (ENNReal.mul_lt_top (ENNReal.mul_lt_top eNorm_lt_top hzA) eNorm_lt_top)) ?_).norm
    have ht := tendsto_nuclearENorm_starProjection_comp_starProjection_sub b hzA
    change Tendsto (ENNReal.toReal ∘ fun S : Finset ι ↦ _) atTop (𝓝 0)
    simpa only [ENNReal.toReal_zero] using
      (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp ht
  refine le_of_tendsto hlim_det (Eventually.of_forall fun S ↦ ?_)
  let W : Submodule ℂ H := Submodule.span ℂ (b '' (S : Set ι))
  have : FiniteDimensional ℂ W := FiniteDimensional.span_of_finite ℂ (S.finite_toSet.image b)
  have : CompleteSpace W := FiniteDimensional.completeSpace ℂ W
  let T : W →L[ℂ] W := W.orthogonalProjectionOnto ∘L (z • A) ∘L W.subtypeL
  have hrange : LinearMap.range (W.starProjection ∘L (z • A) ∘L W.starProjection).toLinearMap ≤ W :=
    by rintro _ ⟨x, rfl⟩; exact Submodule.starProjection_apply_mem W _
  rw [fredholmDet_eq_det_restrict hrange,
    show (1 + W.starProjection ∘L (z • A) ∘L W.starProjection).toLinearMap.restrict
        (p := W) (fun x hx ↦ by simpa using W.add_mem hx (hrange ⟨x, rfl⟩)) =
        (1 + T : W →L[ℂ] W).toLinearMap by
      ext x; change (x : H) + W.starProjection ((z • A) (W.starProjection (x : H))) =
        (x : H) + (W.orthogonalProjectionOnto ((z • A) (x : H)) : H)
      rw [(Submodule.starProjection_eq_self_iff (K := W)).mpr x.2,
        Submodule.coe_orthogonalProjectionOnto_apply],
    ← LinearMap.normDet_eq_norm_det, LinearMap.normDet_eq_prod_singularValues]
  have hsv_le (i : ℕ) : (1 + T : W →L[ℂ] W).toLinearMap.singularValues i ≤
      1 + ‖z‖ * (A.singularValue i : ℝ) := by
    rw [← ContinuousLinearMap.singularValue_eq_linearMap_singularValues]
    have h1 : (1 + T : W →L[ℂ] W).singularValue i ≤
        (1 : W →L[ℂ] W).singularValue 0 + T.singularValue i := by
      simpa using (1 : W →L[ℂ] W).singularValue_add_index_le T 0 i
    have h2 : ((1 : W →L[ℂ] W).singularValue 0 : ℝ) ≤ 1 := by
      rw [ContinuousLinearMap.singularValue_zero]
      exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by simp
    have h3 : T.singularValue i ≤ ‖z‖₊ * A.singularValue i :=
      (ContinuousLinearMap.singularValue_orthogonalProjectionOnto_comp_comp_subtypeL_le W W
        (z • A) i).trans_eq (ContinuousLinearMap.singularValue_smul z A i)
    exact (NNReal.coe_le_coe.mpr h1).trans (add_le_add h2 (by exact_mod_cast h3))
  refine (Finset.prod_le_prod₀ (fun i _ ↦ LinearMap.singularValues_nonneg _ i) fun i _ ↦
    hsv_le i).trans ?_
  rw [← Real.rexp_tsum_eq_tprod hlog_pos hlog_sum,
    ← Real.exp_log (Finset.prod_pos fun i _ ↦ hlog_pos i),
    Real.log_prod fun i _ ↦ (hlog_pos i).ne']
  exact Real.exp_le_exp.mpr (hlog_sum.sum_le_tsum _ fun i _ ↦ hlog_nn i)

private lemma tail_sum_lt {ι : Type*} [DecidableEq ι] {f : ι → ℝ} (hf0 : ∀ i, 0 ≤ f i)
    (hf : Summable f) {δ : ℝ} (hδ : 0 < δ) :
    ∃ s : Finset ι, Summable (fun i ↦ if i ∈ s then 0 else f i) ∧
      (∑' i, if i ∈ s then 0 else f i) < δ := by
  obtain ⟨s, hs⟩ := (Metric.tendsto_atTop.mp hf.hasSum) δ hδ
  have h1 := hs s le_rfl; rw [Real.dist_eq, abs_lt] at h1
  have hts : Summable (fun i ↦ if i ∈ s then 0 else f i) :=
    hf.of_nonneg_of_le (fun i ↦ by split_ifs <;> [exact le_rfl; exact hf0 i])
      (fun i ↦ by split_ifs <;> [exact hf0 i; exact le_rfl])
  have hfin : HasSum (fun i ↦ if i ∈ s then f i else 0) (∑ i ∈ s, f i) := by
    have := hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional ι)
      (f := fun i ↦ if i ∈ s then f i else 0) (s := s) fun i hi ↦ ite_eq_right hi
    rwa [Finset.sum_congr rfl fun i hi ↦ ite_eq_left hi] at this
  have hsplit := ((hfin.add hts.hasSum).congr_fun fun i ↦ by
    by_cases h : i ∈ s <;> simp [h]).unique hf.hasSum
  exact ⟨s, hts, by linarith⟩

/-- Minimal exponential type of `z ↦ (z • A).fredholmDet` for trace-class `A`. -/
theorem exists_norm_fredholmDet_smul_le_exp {A : H →L[ℂ] H} (hA : A.nuclearENorm < ∞)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ z : ℂ, ‖(z • A).fredholmDet‖ ≤ C * Real.exp (ε * ‖z‖) := by
  have hsing_sum : Summable (fun n : ℕ ↦ (A.singularValue n : ℝ)) :=
    NNReal.summable_coe.mpr (A.nuclearENorm_ne_top_iff_summable.mp hA.ne)
  obtain ⟨s, hts₀, htail_lt⟩ := tail_sum_lt (fun n ↦ NNReal.coe_nonneg _) hsing_sum (half_pos hε)
  let δ : ℝ := ε / (2 * ((s.card : ℝ) + 1)); have hδ : 0 < δ := by positivity
  let C₀ : ℝ := ∏ n ∈ s, (1 + (A.singularValue n : ℝ) / δ)
  have hC₀_pos : 0 < C₀ := Finset.prod_pos fun n _ ↦ by positivity
  refine ⟨C₀, hC₀_pos, fun z ↦ (norm_fredholmDet_smul_le_tprod hA z).trans ?_⟩
  have hlog_pos (n : ℕ) : 0 < 1 + ‖z‖ * (A.singularValue n : ℝ) := by positivity
  have hlog_sum := Real.summable_log_one_add_of_summable (hsing_sum.mul_left ‖z‖)
  rw [← Real.rexp_tsum_eq_tprod hlog_pos hlog_sum]
  let f₁ : ℕ → ℝ := fun n ↦
    if n ∈ s then Real.log (1 + (A.singularValue n : ℝ) / δ) + δ * ‖z‖ else 0
  let f₂ : ℕ → ℝ := fun n ↦ if n ∈ s then 0 else ‖z‖ * (A.singularValue n : ℝ)
  have hf₁ : Summable f₁ := summable_of_ne_finset_zero (s := s) fun n hn ↦ ite_eq_right hn
  have hf₂ : Summable f₂ := (hts₀.mul_left ‖z‖).congr fun n ↦ by by_cases h : n ∈ s <;> simp [f₂, h]
  have hub_le (n : ℕ) : Real.log (1 + ‖z‖ * (A.singularValue n : ℝ)) ≤ f₁ n + f₂ n := by
    by_cases hn : n ∈ s
    · simp only [f₁, f₂, ite_eq_left hn, add_zero]
      have h1 : 1 + δ * ‖z‖ ≤ Real.exp (δ * ‖z‖) := by linarith [Real.add_one_le_exp (δ * ‖z‖)]
      have hmul : (A.singularValue n : ℝ) / δ * (δ * ‖z‖) = ‖z‖ * (A.singularValue n : ℝ) := by
        field_simp [hδ.ne']
      have h2 : 1 + ‖z‖ * (A.singularValue n : ℝ) ≤
          (1 + (A.singularValue n : ℝ) / δ) * Real.exp (δ * ‖z‖) :=
        (show 1 + ‖z‖ * (A.singularValue n : ℝ) ≤
          (1 + (A.singularValue n : ℝ) / δ) * (1 + δ * ‖z‖) by
          nlinarith [div_nonneg (NNReal.coe_nonneg (A.singularValue n)) hδ.le,
            mul_nonneg hδ.le (norm_nonneg z)]).trans (mul_le_mul_of_nonneg_left h1 (by positivity))
      exact (Real.log_le_log (by positivity) h2).trans_eq (by
        rw [Real.log_mul (by positivity) (Real.exp_ne_zero _), Real.log_exp])
    · simp only [f₁, f₂, ite_eq_right hn, zero_add]
      linarith [Real.log_le_sub_one_of_pos (hlog_pos n)]
  have htsum_ub : ∑' n, (f₁ n + f₂ n) ≤ Real.log C₀ + ε * ‖z‖ := by
    rw [hf₁.tsum_add hf₂, tsum_eq_sum (s := s) fun n hn ↦ ite_eq_right hn,
      Finset.sum_congr rfl fun n hn ↦ ite_eq_left hn, Finset.sum_add_distrib, Finset.sum_const,
      nsmul_eq_mul, ← Real.log_prod fun n _ ↦ by positivity,
      show ∑' n, f₂ n = ‖z‖ * ∑' n, if n ∈ s then 0 else (A.singularValue n : ℝ) by
        rw [← tsum_mul_left]; exact tsum_congr fun n ↦ by dsimp only [f₂]; split_ifs <;> simp]
    have h1 : (s.card : ℝ) * δ ≤ ε / 2 := by
      dsimp only [δ]
      rw [mul_div_assoc', div_le_iff₀ (by positivity : (0 : ℝ) < 2 * ((s.card : ℝ) + 1))]; nlinarith
    nlinarith [norm_nonneg z]
  calc Real.exp (∑' n, Real.log (1 + ‖z‖ * (A.singularValue n : ℝ)))
      ≤ Real.exp (Real.log C₀ + ε * ‖z‖) :=
        Real.exp_le_exp.mpr ((hlog_sum.tsum_le_tsum hub_le (hf₁.add hf₂)).trans htsum_ub)
    _ = C₀ * Real.exp (ε * ‖z‖) := by rw [Real.exp_add, Real.exp_log hC₀_pos]

/-! ### Genus-0 canonical spectral product and Borel–Carathéodory elimination -/

private lemma norm_one_add_pow_sub_one_le {m : ℕ} {w : ℂ} (hw : (m : ℝ) * ‖w‖ ≤ 1 / 2) :
    ‖(1 + w) ^ m - 1‖ ≤ 2 * ((m : ℝ) * ‖w‖) := by
  have h1 : ‖(1 + w) ^ m - 1‖ ≤ (1 + ‖w‖) ^ m - 1 := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, pow_succ,
        show (1 + w) ^ m * (1 + w) - 1 = ((1 + w) ^ m - 1) + (1 + w) ^ m * w by ring]
      have hwm : (m : ℝ) * ‖w‖ ≤ 1 / 2 := by
        have : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ m
        nlinarith [norm_nonneg w]
      have hp : ‖(1 + w) ^ m‖ ≤ (1 + ‖w‖) ^ m := by
        rw [norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (by simpa using norm_add_le (1 : ℂ) w) m
      calc ‖((1 + w) ^ m - 1) + (1 + w) ^ m * w‖
          ≤ ‖(1 + w) ^ m - 1‖ + ‖(1 + w) ^ m * w‖ := norm_add_le _ _
        _ ≤ ((1 + ‖w‖) ^ m - 1) + (1 + ‖w‖) ^ m * ‖w‖ := by
            rw [norm_mul]; exact add_le_add (ih hwm) (mul_le_mul_of_nonneg_right hp (norm_nonneg w))
        _ = (1 + ‖w‖) ^ m * (1 + ‖w‖) - 1 := by ring
  have h2 : (1 + ‖w‖) ^ m ≤ Real.exp ((m : ℝ) * ‖w‖) :=
    (pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp ‖w‖]) m).trans_eq
      (Real.exp_nat_mul ‖w‖ m).symm
  have hnn : 0 ≤ (m : ℝ) * ‖w‖ := by positivity
  have hx := Real.exp_bound (x := (m : ℝ) * ‖w‖) (n := 1)
    (by rw [abs_of_nonneg hnn]; linarith) (by norm_num)
  simp only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
    pow_one, Nat.factorial_one, Nat.succ_eq_add_one, Nat.reduceAdd, abs_of_nonneg hnn] at hx
  have hle := (abs_le.mp hx).2
  have hdiv : ((m : ℝ) * ‖w‖) * ((2 : ℝ) / (1 * 1)) = 2 * ((m : ℝ) * ‖w‖) := by ring
  linarith

private lemma summable_norm_canonicalProd_sub_one {A : H →L[ℂ] H} (hA : A.nuclearENorm < ∞)
    (p : ℂ → Prop) [DecidablePred p] (R₀ : ℝ) (hR₀ : 0 < R₀) :
    ∀ᶠ μ in cofinite, ∀ z : ℂ, ‖z‖ ≤ R₀ →
      ‖(if p μ then (1 : ℂ) else (1 + z * μ) ^ A.algMult μ) - 1‖ ≤
        2 * R₀ * ((A.algMult μ : ℝ) * ‖μ‖) := by
  have hsum := summable_algMult_mul_norm hA
  filter_upwards [hsum.tendsto_cofinite_zero.eventually_le_const
    (show (0 : ℝ) < (2 * R₀)⁻¹ by positivity)] with μ hμ z hzn
  by_cases hp : p μ
  · rw [ite_eq_left hp, sub_self, norm_zero]; positivity
  · rw [ite_eq_right hp]
    have h1 : (A.algMult μ : ℝ) * ‖μ‖ ≤ (2 * R₀)⁻¹ := by
      simpa [Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (A.algMult μ : ℝ) * ‖μ‖)] using hμ
    have hmul_le : R₀ * ((A.algMult μ : ℝ) * ‖μ‖) ≤ 1 / 2 :=
      (mul_le_mul_of_nonneg_left h1 hR₀.le).trans_eq (by field_simp [hR₀.ne'])
    have hzm : (A.algMult μ : ℝ) * ‖z * μ‖ ≤ R₀ * ((A.algMult μ : ℝ) * ‖μ‖) := by
      rw [norm_mul]
      calc (A.algMult μ : ℝ) * (‖z‖ * ‖μ‖) = ‖z‖ * ((A.algMult μ : ℝ) * ‖μ‖) := by ring
        _ ≤ R₀ * ((A.algMult μ : ℝ) * ‖μ‖) := mul_le_mul_of_nonneg_right hzn (by positivity)
    exact (norm_one_add_pow_sub_one_le (hzm.trans hmul_le)).trans (by linarith)

private lemma multipliableLocallyUniformlyOn_canonicalProd_ite {A : H →L[ℂ] H}
    (hA : A.nuclearENorm < ∞) (p : ℂ → Prop) [DecidablePred p] :
    MultipliableLocallyUniformlyOn
      (fun (μ : ℂ) (z : ℂ) ↦ if p μ then (1 : ℂ) else (1 + z * μ) ^ A.algMult μ) univ := by
  refine ⟨fun z ↦ ∏' μ : ℂ, (if p μ then (1 : ℂ) else (1 + z * μ) ^ A.algMult μ),
    hasProdLocallyUniformlyOn_of_forall_compact isOpen_univ fun K _ hK ↦ ?_⟩
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
  let R₀ : ℝ := max R 1; have hR₀ : 0 < R₀ := zero_lt_one.trans_le (le_max_right R 1)
  have hres := Summable.hasProdUniformlyOn_one_add
    (f := fun (μ : ℂ) (z : ℂ) ↦ (if p μ then (1 : ℂ) else (1 + z * μ) ^ A.algMult μ) - 1)
    hK ((summable_algMult_mul_norm hA).mul_left (2 * R₀))
    ((summable_norm_canonicalProd_sub_one hA p R₀ hR₀).mono fun μ hμ z hz ↦
      hμ z ((mem_closedBall_zero_iff.mp (hR hz)).trans (le_max_left R 1)))
    fun μ ↦ by
      by_cases hp : p μ
      · simp only [ite_eq_left hp]; exact continuousOn_const
      · simp only [ite_eq_right hp]; fun_prop
  simpa only [add_sub_cancel] using hres

private lemma differentiable_canonicalProd_ite {A : H →L[ℂ] H} (hA : A.nuclearENorm < ∞)
    (p : ℂ → Prop) [DecidablePred p] :
    Differentiable ℂ
      (fun z : ℂ ↦ ∏' μ : ℂ, if p μ then (1 : ℂ) else (1 + z * μ) ^ A.algMult μ) := by
  have hlu := (multipliableLocallyUniformlyOn_canonicalProd_ite hA p).hasProdLocallyUniformlyOn
  exact differentiableOn_univ.mp (hlu.differentiableOn
    (Eventually.of_forall fun S ↦ Differentiable.differentiableOn (by
      classical
      induction S using Finset.induction_on with
      | empty => simp [differentiable_const]
      | @insert a s ha ih =>
        simp_rw [Finset.prod_insert ha]; refine Differentiable.mul ?_ ih
        by_cases hp : p a
        · simp only [ite_eq_left hp]; exact differentiable_const _
        · simp only [ite_eq_right hp]; fun_prop)) isOpen_univ)

private lemma analyticOrderNatAt_canonicalProd {A : H →L[ℂ] H} (hA : A.nuclearENorm < ∞) (z₀ : ℂ) :
    analyticOrderNatAt (fun z : ℂ ↦ ∏' μ : ℂ, (1 + z * μ) ^ A.algMult μ) z₀ =
      if z₀ = 0 then 0 else A.algMult (-z₀⁻¹) := by
  classical
  have hdiff_h : Differentiable ℂ (fun z : ℂ ↦ ∏' μ : ℂ, (1 + z * μ) ^ A.algMult μ) := by
    simpa using differentiable_canonicalProd_ite hA (fun _ ↦ False)
  by_cases hz₀ : z₀ = 0
  · subst hz₀; rw [ite_eq_left rfl]
    simp [analyticOrderNatAt, (hdiff_h.analyticAt 0).analyticOrderAt_eq_zero.mpr (by simp)]
  · rw [ite_eq_right hz₀]; set μ₀ : ℂ := -z₀⁻¹
    have hμ₀ : μ₀ ≠ 0 := neg_ne_zero.mpr (inv_ne_zero hz₀)
    let q : ℂ → ℂ := fun z ↦ ∏' μ : ℂ, if μ = μ₀ then 1 else (1 + z * μ) ^ A.algMult μ
    have hq_diff : Differentiable ℂ q := differentiable_canonicalProd_ite hA (· = μ₀)
    have hfactor (z : ℂ) : (∏' μ : ℂ, (1 + z * μ) ^ A.algMult μ) =
        (1 + z * μ₀) ^ A.algMult μ₀ * q z := by
      have hm_upd : Multipliable (Function.update (fun μ : ℂ ↦ (1 + z * μ) ^ A.algMult μ) μ₀ 1) :=
        (((multipliableLocallyUniformlyOn_canonicalProd_ite hA
            (· = μ₀)).hasProdLocallyUniformlyOn.hasProd (mem_univ z)).multipliable).congr fun μ ↦ by
          by_cases h : μ = μ₀ <;> simp [Function.update, h]
      exact hm_upd.tprod_eq_mul_tprod_ite' μ₀
    have hq_ne : q z₀ ≠ 0 := by
      let R₀ : ℝ := max ‖z₀‖ 1; have hR₀ : 0 < R₀ := zero_lt_one.trans_le (le_max_right _ _)
      have hsum_q : Summable (fun μ : ℂ ↦
          ‖(if μ = μ₀ then (1 : ℂ) else (1 + z₀ * μ) ^ A.algMult μ) - 1‖) :=
        ((summable_algMult_mul_norm hA).mul_left (2 * R₀)).of_norm_bounded_eventually
          ((summable_norm_canonicalProd_sub_one hA (· = μ₀) R₀ hR₀).mono fun μ hμ ↦ by
            rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hμ z₀ (le_max_left _ _))
      rw [show q z₀ = ∏' μ : ℂ,
          (1 + ((if μ = μ₀ then (1 : ℂ) else (1 + z₀ * μ) ^ A.algMult μ) - 1)) from
        tprod_congr fun μ ↦ by ring]
      refine tprod_one_add_ne_zero_of_summable (fun μ ↦ ?_) hsum_q
      rw [add_sub_cancel]; by_cases hμeq : μ = μ₀
      · simp [hμeq]
      · rw [ite_eq_right hμeq]; refine pow_ne_zero _ fun h0 ↦ hμeq ?_
        rw [show μ = z₀⁻¹ * (z₀ * μ) by field_simp [hz₀], eq_neg_of_add_eq_zero_right h0]; simp [μ₀]
    let g₁ : ℂ → ℂ := fun z ↦ 1 + z * μ₀
    rw [show (fun z : ℂ ↦ ∏' μ : ℂ, (1 + z * μ) ^ A.algMult μ) = g₁ ^ A.algMult μ₀ * q from
      funext hfactor]
    have hg₁ : AnalyticAt ℂ g₁ z₀ := analyticAt_const.add (analyticAt_id.mul analyticAt_const)
    have hg₁_ord : analyticOrderAt g₁ z₀ = 1 := by
      refine hg₁.analyticOrderAt_eq_one_of_zero_deriv_ne_zero
        (by simp [g₁, μ₀, mul_inv_cancel₀ hz₀]) ?_
      have hd : HasDerivAt g₁ (0 + 1 * μ₀) z₀ :=
        (hasDerivAt_const z₀ (1 : ℂ)).add ((hasDerivAt_id z₀).mul_const μ₀)
      rw [hd.deriv, zero_add, one_mul]; exact hμ₀
    have hf₁_ne : analyticOrderAt (g₁ ^ A.algMult μ₀) z₀ ≠ ⊤ := by
      rw [analyticOrderAt_pow hg₁, hg₁_ord, nsmul_eq_mul, mul_one]; exact ENat.natCast_ne_top _
    have hq_an : AnalyticAt ℂ q z₀ := hq_diff.analyticAt z₀
    have hq_zero : analyticOrderAt q z₀ = 0 := hq_an.analyticOrderAt_eq_zero.mpr hq_ne
    rw [analyticOrderNatAt_mul (hg₁.pow _) hq_an hf₁_ne (by rw [hq_zero]; exact ENat.zero_ne_top),
      show analyticOrderNatAt q z₀ = 0 by simp [analyticOrderNatAt, hq_zero], add_zero,
      analyticOrderNatAt_pow hg₁,
      show analyticOrderNatAt g₁ z₀ = 1 by simp [analyticOrderNatAt, hg₁_ord],
      smul_eq_mul, mul_one]

/-- Integral lower bound `∫_1^2 log |1 - u * t| du ≥ -4` for `t ≥ 1/4` via `integral_log`. -/
private lemma neg_four_le_integral_log_abs_one_sub_mul {t : ℝ} (ht : 1 / 4 ≤ t) :
    IntervalIntegrable (fun u : ℝ ↦ Real.log |1 - u * t|) MeasureTheory.volume 1 2 ∧
      -4 ≤ ∫ u in (1 : ℝ)..2, Real.log |1 - u * t| := by
  have ht_pos : 0 < t := by linarith
  have hfun_ae : ∀ᵐ u ∂MeasureTheory.volume,
      Real.log |1 - u * t| = Real.log t + Real.log |u - t⁻¹| := by
    filter_upwards
      [MeasureTheory.ae_iff.mpr (by simp : MeasureTheory.volume {u : ℝ | ¬u ≠ t⁻¹} = 0)] with u hu
    rw [show |1 - u * t| = t * |u - t⁻¹| by
        rw [show 1 - u * t = -t * (u - t⁻¹) by field_simp [ht_pos.ne']; ring, abs_mul, abs_neg,
          abs_of_pos ht_pos],
      Real.log_mul ht_pos.ne' (abs_ne_zero.mpr (sub_ne_zero.mpr hu))]
  have hint_log : IntervalIntegrable (fun u : ℝ ↦ Real.log |u - t⁻¹|) MeasureTheory.volume 1 2 := by
    simpa only [Real.log_abs, sub_add_cancel] using
      (intervalIntegral.intervalIntegrable_log' (a := 1 - t⁻¹) (b := 2 - t⁻¹)).comp_sub_right (t⁻¹)
  refine ⟨(intervalIntegrable_const.add hint_log).congr_ae
    (MeasureTheory.ae_restrict_of_ae (hfun_ae.mono fun _ h ↦ h.symm)), ?_⟩
  rw [intervalIntegral.integral_congr_ae (hfun_ae.mono fun _ h _ ↦ h),
    intervalIntegral.integral_add intervalIntegrable_const hint_log,
    intervalIntegral.integral_const, smul_eq_mul]
  have hlog_t : -2 ≤ Real.log t := by
    have h4 : (4 : ℝ) ≤ Real.exp 2 := by
      have := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num) 3
      simp [Finset.sum_range_succ, Nat.factorial] at this; linarith
    have h1 : Real.exp (-2 : ℝ) ≤ 1 / 4 := by
      rw [Real.exp_neg]; exact (inv_le_comm₀ (Real.exp_pos 2) (by norm_num)).mpr (by linarith)
    exact ((Real.log_exp (-2)).symm.trans_le (Real.log_le_log (Real.exp_pos _) h1)).trans
      (Real.log_le_log (by norm_num) ht)
  have hsub : -2 ≤ ∫ u in (1 : ℝ)..2, Real.log |u - t⁻¹| := by
    have heq : (∫ u in (1 : ℝ)..2, Real.log |u - t⁻¹|) = ∫ x in (1 - t⁻¹)..(2 - t⁻¹), Real.log x :=
      by simpa only [Real.log_abs] using
        intervalIntegral.integral_comp_sub_right (fun x ↦ Real.log |x|) (t⁻¹) (a := 1) (b := 2)
    rw [heq, integral_log]; set a : ℝ := 1 - t⁻¹; set b : ℝ := 2 - t⁻¹
    have hba : b - a = 1 := by dsimp only [a, b]; ring
    have hphi (x : ℝ) (hx : 0 < x) : -1 ≤ x * Real.log x - x := by
      have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hx); rw [Real.log_inv] at h1
      have h3 := mul_le_mul_of_nonneg_left (show -x⁻¹ ≤ Real.log x - 1 by linarith) hx.le
      rw [mul_neg, mul_inv_cancel₀ hx.ne', mul_sub, mul_one] at h3; linarith
    by_cases ha_nn : 0 ≤ a
    · have hle : ∫ x in a..b, Real.log (x - a) ≤ ∫ x in a..b, Real.log x :=
        intervalIntegral.integral_mono_on_of_le_Ioo (by linarith)
          (by simpa only [sub_add_cancel] using
            (intervalIntegral.intervalIntegrable_log' (a := a - a) (b := b - a)).comp_sub_right a)
          intervalIntegral.intervalIntegrable_log' fun x hx ↦
            Real.log_le_log (sub_pos.mpr hx.1) (by linarith)
      rw [intervalIntegral.integral_comp_sub_right (fun x ↦ Real.log x) a, sub_self, hba,
        integral_log, integral_log] at hle; simp at hle; linarith
    · push Not at ha_nn; by_cases hb_le : b ≤ 0
      · have hle : ∫ x in a..b, Real.log (b - x) ≤ ∫ x in a..b, Real.log x :=
          intervalIntegral.integral_mono_on_of_le_Ioo (by linarith)
            (by simpa only [sub_sub_cancel] using
              ((intervalIntegral.intervalIntegrable_log' (a := b - b) (b := b - a)).comp_sub_left
                b).symm)
            intervalIntegral.intervalIntegrable_log' fun x hx ↦ by
              rw [← Real.log_neg_eq_log x]; exact Real.log_le_log (sub_pos.mpr hx.2) (by linarith)
        rw [intervalIntegral.integral_comp_sub_left (fun x ↦ Real.log x) b, sub_self, hba,
          integral_log, integral_log] at hle; simp at hle; linarith
      · push Not at hb_le
        have hb_bd := hphi b hb_le; have ha_bd := hphi (-a) (neg_pos.mpr ha_nn)
        rw [Real.log_neg_eq_log] at ha_bd; linarith
  linarith

private lemma exists_radius_lower_bound_canonicalProd {A : H →L[ℂ] H} (hA : A.nuclearENorm < ∞)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ M₀ > 0, ∀ R₀ ≥ M₀, ∃ R ∈ Set.Icc R₀ (2 * R₀),
      ∀ z : ℂ, ‖z‖ = R →
        Real.exp (-ε * R) ≤ ‖∏' μ : ℂ, (1 + z * μ) ^ A.algMult μ‖ := by
  classical
  have hA_comp : IsCompactOperator A := A.isCompactOperator_of_nuclearENorm_ne_top hA.ne
  have hsum := summable_algMult_mul_norm hA
  obtain ⟨s₀, hts₀, htail₀⟩ := tail_sum_lt (fun μ ↦ by positivity) hsum (by positivity : 0 < ε / 48)
  let s : Finset ℂ := s₀.filter (fun μ ↦ A.algMult μ ≠ 0)
  have hs_ne0 : ∀ μ ∈ s, μ ≠ 0 := fun μ hμ h0 ↦ by
    have := (Finset.mem_filter.mp hμ).2; simp [h0] at this
  have htail_eq : (fun μ ↦ if μ ∈ s then (0 : ℝ) else (A.algMult μ : ℝ) * ‖μ‖) =
      fun μ ↦ if μ ∈ s₀ then 0 else (A.algMult μ : ℝ) * ‖μ‖ := funext fun μ ↦ by
    by_cases h0 : μ ∈ s₀
    · by_cases hm : A.algMult μ = 0 <;> simp [s, h0, hm]
    · simp [s, h0]
  have hts_s : Summable (fun μ ↦ if μ ∈ s then (0 : ℝ) else (A.algMult μ : ℝ) * ‖μ‖) :=
    htail_eq ▸ hts₀
  have htail_sum_lt : (∑' μ : ℂ, if μ ∈ s then (0 : ℝ) else (A.algMult μ : ℝ) * ‖μ‖) < ε / 48 :=
    htail_eq ▸ htail₀
  refine ⟨2 * (∑ μ ∈ s, ‖μ‖⁻¹) + 1, by positivity, fun R₀ hR₀ ↦ ?_⟩
  have hR₀_pos : 0 < R₀ := lt_of_lt_of_le (by positivity) hR₀
  have hB_fin : {μ : ℂ | μ ∉ s ∧ (4 * R₀)⁻¹ ≤ ‖μ‖ ∧ ‖μ‖ ≤ 2 / R₀ ∧ A.algMult μ ≠ 0}.Finite :=
    (hA_comp.finite_spectrum_norm_ge (by positivity : (0 : ℝ) < (4 * R₀)⁻¹)).subset
      fun μ ⟨_, hlo, _, hne⟩ ↦
        ⟨by_contra fun hnot ↦ hne (algMult_eq_zero_of_notMem_spectrum hnot), hlo⟩
  let B : Finset ℂ := hB_fin.toFinset
  have hmemB (μ : ℂ) : μ ∈ B ↔ μ ∉ s ∧ (4 * R₀)⁻¹ ≤ ‖μ‖ ∧ ‖μ‖ ≤ 2 / R₀ ∧ A.algMult μ ≠ 0 := by
    simp [B]
  have hNB : (∑ μ ∈ B, (A.algMult μ : ℝ)) ≤ (ε / 12) * R₀ := by
    have h1 : (4 * R₀)⁻¹ * (∑ μ ∈ B, (A.algMult μ : ℝ)) ≤
        ∑ μ ∈ B, if μ ∈ s then (0 : ℝ) else (A.algMult μ : ℝ) * ‖μ‖ := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun μ hμ ↦ ?_
      obtain ⟨hns, hlo, _, _⟩ := (hmemB μ).mp hμ
      rw [ite_eq_right hns, mul_comm]; exact mul_le_mul_of_nonneg_left hlo (Nat.cast_nonneg _)
    have h2 := hts_s.sum_le_tsum B fun μ _ ↦ by
      by_cases h : μ ∈ s; · rw [ite_eq_left h]
      · rw [ite_eq_right h]; positivity
    have h4 := mul_le_mul_of_nonneg_left (h1.trans (h2.trans htail_sum_lt.le))
      (by positivity : (0 : ℝ) ≤ 4 * R₀)
    rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul] at h4; linarith
  let ψ : ℝ → ℝ := fun u ↦ ∑ μ ∈ B, (A.algMult μ : ℝ) * Real.log |1 - u * (R₀ * ‖μ‖)|
  have hint_each : ∀ μ ∈ B, IntervalIntegrable
      (fun u : ℝ ↦ (A.algMult μ : ℝ) * Real.log |1 - u * (R₀ * ‖μ‖)|) MeasureTheory.volume 1 2 ∧
      -4 * (A.algMult μ : ℝ) ≤
        ∫ u in (1 : ℝ)..2, (A.algMult μ : ℝ) * Real.log |1 - u * (R₀ * ‖μ‖)| := by
    intro μ hμ; obtain ⟨_, hlo, _, _⟩ := (hmemB μ).mp hμ
    have ht : 1 / 4 ≤ R₀ * ‖μ‖ := by
      have := mul_le_mul_of_nonneg_left hlo hR₀_pos.le
      rwa [show R₀ * (4 * R₀)⁻¹ = 1 / 4 by field_simp [hR₀_pos.ne']] at this
    obtain ⟨hi, hbd⟩ := neg_four_le_integral_log_abs_one_sub_mul ht
    refine ⟨hi.const_mul _, ?_⟩
    rw [intervalIntegral.integral_const_mul]; nlinarith [Nat.cast_nonneg (α := ℝ) (A.algMult μ)]
  have hint_sum : ∀ S : Finset ℂ, S ⊆ B →
      IntervalIntegrable (fun u ↦ ∑ μ ∈ S, (A.algMult μ : ℝ) * Real.log |1 - u * (R₀ * ‖μ‖)|)
        MeasureTheory.volume 1 2 ∧
      (∫ u in (1 : ℝ)..2, ∑ μ ∈ S, (A.algMult μ : ℝ) * Real.log |1 - u * (R₀ * ‖μ‖)|) =
        ∑ μ ∈ S, ∫ u in (1 : ℝ)..2,
          (A.algMult μ : ℝ) * Real.log |1 - u * (R₀ * ‖μ‖)| := fun S hSB ↦ by
    induction S using Finset.induction_on with
    | empty => simp [intervalIntegrable_const]
    | @insert a S ha ih =>
      obtain ⟨hS_int, hS_eq⟩ := ih (Finset.Subset.trans (Finset.subset_insert a S) hSB)
      have ha_int := (hint_each a (hSB (Finset.mem_insert_self a S))).1
      simp_rw [Finset.sum_insert ha]
      exact ⟨ha_int.add hS_int, by rw [intervalIntegral.integral_add ha_int hS_int, hS_eq]⟩
  obtain ⟨hint_ψ, hψ_int_eq⟩ := hint_sum B Finset.Subset.rfl
  have hψ_avg : -(ε / 3) * R₀ ≤ ∫ u in (1 : ℝ)..2, ψ u := by
    rw [hψ_int_eq]
    calc -(ε / 3) * R₀ = -4 * ((ε / 12) * R₀) := by ring
      _ ≤ -4 * ∑ μ ∈ B, (A.algMult μ : ℝ) := by linarith
      _ = ∑ μ ∈ B, (-4 * (A.algMult μ : ℝ)) := Finset.mul_sum _ _ _
      _ ≤ ∑ μ ∈ B, ∫ u in (1 : ℝ)..2, (A.algMult μ : ℝ) * Real.log |1 - u * (R₀ * ‖μ‖)| :=
          Finset.sum_le_sum fun μ hμ ↦ (hint_each μ hμ).2
  have hex_u : ∃ u ∈ Set.Icc (1 : ℝ) 2,
      -(ε / 2) * R₀ ≤ ψ u ∧ ∀ μ ∈ B, 1 - u * (R₀ * ‖μ‖) ≠ 0 := by
    by_contra hnot; push Not at hnot
    have hfin_bad : ({u : ℝ | ∃ μ ∈ B, 1 - u * (R₀ * ‖μ‖) = 0}).Finite :=
      (B.finite_toSet.image fun μ : ℂ ↦ (R₀ * ‖μ‖)⁻¹).subset fun u ⟨μ, hμ, hu0⟩ ↦
        ⟨μ, hμ, (eq_inv_of_mul_eq_one_left (sub_eq_zero.mp hu0).symm).symm⟩
    have hae : ψ ≤ᵐ[MeasureTheory.volume.restrict (Set.Icc (1 : ℝ) 2)] fun _ ↦ -(ε / 2) * R₀ := by
      have hmem_ae : ∀ᵐ u ∂MeasureTheory.volume, u ∉ {u : ℝ | ∃ μ ∈ B, 1 - u * (R₀ * ‖μ‖) = 0} :=
        MeasureTheory.ae_iff.mpr (by simpa using hfin_bad.measure_zero MeasureTheory.volume)
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Icc,
        MeasureTheory.ae_restrict_of_ae hmem_ae] with u hu hnotbad
      by_contra hlt; push Not at hlt
      obtain ⟨μ, hμ, h0⟩ := hnot u hu hlt.le; exact hnotbad ⟨μ, hμ, h0⟩
    have hint_le := intervalIntegral.integral_mono_ae_restrict (by norm_num) hint_ψ
      intervalIntegrable_const hae
    rw [intervalIntegral.integral_const, smul_eq_mul] at hint_le; nlinarith
  obtain ⟨u, ⟨hu1, hu2⟩, hψu, hu_ne⟩ := hex_u
  refine ⟨u * R₀, ⟨by nlinarith, by nlinarith⟩, fun z hz ↦ ?_⟩
  have hmult_z : Multipliable (fun μ : ℂ ↦ (1 + z * μ) ^ A.algMult μ) := by
    simpa using ((multipliableLocallyUniformlyOn_canonicalProd_ite hA
      (fun _ ↦ False)).hasProdLocallyUniformlyOn.hasProd (mem_univ z)).multipliable
  rw [hmult_z.norm_tprod]
  let lb₁ : ℂ → ℝ := fun μ ↦ if μ ∈ B then (A.algMult μ : ℝ) * Real.log |1 - u * (R₀ * ‖μ‖)| else 0
  let lb₂ : ℂ → ℝ := fun μ ↦
    if μ ∈ B then 0 else if μ ∈ s ∨ 2 / R₀ < ‖μ‖ then 0
    else -2 * (u * R₀) * ((A.algMult μ : ℝ) * ‖μ‖)
  have hfac_ge (μ : ℂ) : 0 < ‖(1 + z * μ) ^ A.algMult μ‖ ∧
      lb₁ μ + lb₂ μ ≤ Real.log ‖(1 + z * μ) ^ A.algMult μ‖ := by
    have htri : |1 - u * (R₀ * ‖μ‖)| ≤ ‖1 + z * μ‖ := by
      have h1 := abs_norm_sub_norm_le (1 : ℂ) (-(z * μ))
      rw [sub_neg_eq_add, norm_one, norm_neg, norm_mul, hz, mul_assoc] at h1; exact h1
    by_cases hμB : μ ∈ B
    · simp only [lb₁, lb₂, ite_eq_left hμB, add_zero]
      have hpos1 : 0 < |1 - u * (R₀ * ‖μ‖)| := abs_pos.mpr (hu_ne μ hμB)
      rw [norm_pow, Real.log_pow]
      exact ⟨pow_pos (hpos1.trans_le htri) _,
        mul_le_mul_of_nonneg_left (Real.log_le_log hpos1 htri) (Nat.cast_nonneg _)⟩
    · simp only [lb₁, lb₂, ite_eq_right hμB, zero_add]
      by_cases hbig : μ ∈ s ∨ 2 / R₀ < ‖μ‖
      · rw [ite_eq_left hbig]
        have hge2 : 2 ≤ u * (R₀ * ‖μ‖) := by
          rcases hbig with hμs | hgt
          · have hinv_le : ‖μ‖⁻¹ ≤ ∑ ν ∈ s, ‖ν‖⁻¹ :=
              Finset.single_le_sum (fun ν _ ↦ inv_nonneg.mpr (norm_nonneg ν)) hμs
            have h2 : 2 ≤ R₀ * ‖μ‖ := by
              have := mul_le_mul_of_nonneg_right (show 2 * ‖μ‖⁻¹ ≤ R₀ by linarith) (norm_nonneg μ)
              rwa [mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hs_ne0 μ hμs)),
                mul_one] at this
            nlinarith
          · have h2 : 2 < R₀ * ‖μ‖ := by
              have := mul_lt_mul_of_pos_left hgt hR₀_pos
              rwa [mul_div_cancel₀ _ hR₀_pos.ne'] at this
            nlinarith
        have hge1 : 1 ≤ ‖1 + z * μ‖ :=
          ((show (1 : ℝ) ≤ u * (R₀ * ‖μ‖) - 1 by linarith).trans
            (by rw [abs_sub_comm]; exact le_abs_self _)).trans htri
        rw [norm_pow, Real.log_pow]
        exact ⟨pow_pos (zero_lt_one.trans_le hge1) _,
          mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hge1)⟩
      · rw [ite_eq_right hbig]; push Not at hbig
        by_cases hm0 : A.algMult μ = 0
        · simp [hm0]
        · have hlt_lo : ‖μ‖ < (4 * R₀)⁻¹ := by
            by_contra hge; push Not at hge
            exact hμB ((hmemB μ).mpr ⟨hbig.1, hge, hbig.2, hm0⟩)
          have hzm : ‖z * μ‖ ≤ 1 / 2 := by
            rw [norm_mul, hz]
            have h1 : R₀ * ‖μ‖ ≤ 1 / 4 := by
              have := mul_le_mul_of_nonneg_left hlt_lo.le hR₀_pos.le
              rwa [show R₀ * (4 * R₀)⁻¹ = 1 / 4 by field_simp [hR₀_pos.ne']] at this
            nlinarith
          have hge_tri : 1 - ‖z * μ‖ ≤ ‖1 + z * μ‖ := by
            simpa [norm_neg] using norm_sub_norm_le (1 : ℂ) (-(z * μ))
          have hlog_ge : -2 * ‖z * μ‖ ≤ Real.log ‖1 + z * μ‖ := by
            have hinv : (1 - ‖z * μ‖)⁻¹ ≤ 1 + 2 * ‖z * μ‖ := by
              rw [inv_le_iff_one_le_mul₀ (by linarith)]; nlinarith [norm_nonneg (z * μ)]
            have hl1 : Real.log ((1 - ‖z * μ‖)⁻¹) ≤ 2 * ‖z * μ‖ :=
              (Real.log_le_log (inv_pos.mpr (by linarith)) hinv).trans (by
                linarith [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + 2 * ‖z * μ‖)])
            rw [Real.log_inv] at hl1
            exact (by linarith : -2 * ‖z * μ‖ ≤ Real.log (1 - ‖z * μ‖)).trans
              (Real.log_le_log (by linarith) hge_tri)
          rw [norm_pow, Real.log_pow]
          refine ⟨pow_pos (lt_of_lt_of_le (by linarith) hge_tri) _, ?_⟩
          rw [show -2 * (u * R₀) * ((A.algMult μ : ℝ) * ‖μ‖) =
              (A.algMult μ : ℝ) * (-2 * ‖z * μ‖) by rw [norm_mul, hz]; ring]
          exact mul_le_mul_of_nonneg_left hlog_ge (Nat.cast_nonneg _)
  have hlog_sum : Summable (fun μ : ℂ ↦ Real.log ‖(1 + z * μ) ^ A.algMult μ‖) := by
    let hR := max ‖z‖ 1
    have hsum_bd : Summable (fun μ : ℂ ↦ ‖(1 + z * μ) ^ A.algMult μ - 1‖) :=
      (hsum.mul_left (2 * hR)).of_norm_bounded_eventually
        ((summable_norm_canonicalProd_sub_one hA (fun _ ↦ False) hR
          (zero_lt_one.trans_le (le_max_right _ _))).mono fun μ hμ ↦ by
            rw [Real.norm_of_nonneg (norm_nonneg _)]; simpa using hμ z (le_max_left _ _))
    simpa only [add_sub_cancel] using hsum_bd.summable_log_norm_one_add
  rw [← Real.rexp_tsum_eq_tprod (fun μ ↦ (hfac_ge μ).1) hlog_sum]
  refine Real.exp_le_exp.mpr ?_
  have h1 : Summable lb₁ := summable_of_ne_finset_zero (s := B) fun μ hμ ↦ ite_eq_right hμ
  have h2 : Summable lb₂ :=
    (hsum.mul_left (2 * (u * R₀))).of_norm_bounded fun μ ↦ by
      dsimp only [lb₂]; split_ifs
      · rw [norm_zero]; positivity
      · rw [norm_zero]; positivity
      · rw [Real.norm_eq_abs, show -2 * (u * R₀) * ((A.algMult μ : ℝ) * ‖μ‖) =
          -(2 * (u * R₀) * ((A.algMult μ : ℝ) * ‖μ‖)) by ring, abs_neg,
          abs_of_nonneg (by positivity)]
  have hlb₁_eq : ∑' μ : ℂ, lb₁ μ = ψ u := by
    rw [tsum_eq_sum (s := B) fun μ hμ ↦ ite_eq_right hμ]
    exact Finset.sum_congr rfl fun μ hμ ↦ ite_eq_left hμ
  have hlb₂_ge : -2 * (u * R₀) * (∑' μ : ℂ, if μ ∈ s then (0 : ℝ) else (A.algMult μ : ℝ) * ‖μ‖) ≤
      ∑' μ : ℂ, lb₂ μ := by
    rw [← tsum_mul_left]
    refine (hts_s.mul_left (-2 * (u * R₀))).tsum_le_tsum (fun μ ↦ ?_) h2
    dsimp only [lb₂]; by_cases hμs : μ ∈ s
    · simp [hμs]
    · rw [ite_eq_right hμs]
      have hnn : 0 ≤ 2 * (u * R₀) * ((A.algMult μ : ℝ) * ‖μ‖) := by positivity
      split_ifs <;> linarith
  have huR_pos : 0 < u * R₀ := by positivity
  have hlb₂_num : -(ε / 24) * (u * R₀) ≤ ∑' μ : ℂ, lb₂ μ :=
    ((show -(ε / 24) * (u * R₀) = -2 * (u * R₀) * (ε / 48) by ring).trans_le
      (by nlinarith [htail_sum_lt, huR_pos])).trans hlb₂_ge
  have hψu' : -(ε / 2) * (u * R₀) ≤ ψ u :=
    (show -(ε / 2) * (u * R₀) ≤ -(ε / 2) * R₀ by
      have : R₀ ≤ u * R₀ := by nlinarith [hu1, hR₀_pos]
      nlinarith [hε]).trans hψu
  calc -ε * (u * R₀) ≤ (∑' μ : ℂ, lb₁ μ) + ∑' μ : ℂ, lb₂ μ := by
        rw [hlb₁_eq]; nlinarith [hψu', hlb₂_num, hε, huR_pos]
    _ = ∑' μ : ℂ, (lb₁ μ + lb₂ μ) := (h1.tsum_add h2).symm
    _ ≤ ∑' μ : ℂ, Real.log ‖(1 + z * μ) ^ A.algMult μ‖ :=
        (h1.add h2).tsum_le_tsum (fun μ ↦ (hfac_ge μ).2) hlog_sum

/-- **Hadamard infinite-product factorization of the trace-class Fredholm determinant.** -/
theorem fredholmDet_smul_eq_tprod {A : H →L[ℂ] H} (hA : A.nuclearENorm < ∞) (z : ℂ) :
    (z • A).fredholmDet = ∏' μ : ℂ, (1 + z * μ) ^ (A.algMult μ) := by
  classical
  let g : ℂ → ℂ := fun w ↦ (w • A).fredholmDet
  let h : ℂ → ℂ := fun w ↦ ∏' μ : ℂ, (1 + w * μ) ^ A.algMult μ
  have hg_diff : Differentiable ℂ g := differentiable_fredholmDet_smul hA
  have hh_diff : Differentiable ℂ h := by
    simpa using differentiable_canonicalProd_ite hA (fun _ ↦ False)
  have hg0 : g 0 = 1 := by simp [g]
  have hh0 : h 0 = 1 := by simp [h]
  have hg_an : AnalyticOnNhd ℂ g univ := fun w _ ↦ hg_diff.analyticAt w
  have hh_an : AnalyticOnNhd ℂ h univ := fun w _ ↦ hh_diff.analyticAt w
  have hdiv : MeromorphicOn.divisor g univ = MeromorphicOn.divisor h univ := by
    ext w
    rw [MeromorphicOn.divisor_eq_analyticOrderNatAt hg_an.meromorphicOn (hg_diff.analyticAt w)
        (mem_univ w),
      MeromorphicOn.divisor_eq_analyticOrderNatAt hh_an.meromorphicOn (hh_diff.analyticAt w)
        (mem_univ w),
      analyticOrderNatAt_canonicalProd hA w]
    by_cases hw : w = 0
    · subst hw; rw [ite_eq_left rfl]
      simp [analyticOrderNatAt,
        (hg_diff.analyticAt 0).analyticOrderAt_eq_zero.mpr (by rw [hg0]; exact one_ne_zero)]
    · rw [ite_eq_right hw]
      have heq := analyticOrderNatAt_fredholmDet_smul hA (neg_ne_zero.mpr (inv_ne_zero hw))
      rw [show -(-w⁻¹)⁻¹ = w by simp] at heq; exact congrArg Nat.cast heq
  obtain ⟨L₀, hL₀_on, hfac₀⟩ := TauCeti.exists_differentiableOn_eqOn_mul_exp_of_divisor_eq
    (convex_univ.isSimplyConnected Set.univ_nonempty) isOpen_univ hg_an hh_an
    ⟨0, mem_univ 0, by rw [hg0]; exact one_ne_zero⟩
    ⟨0, mem_univ 0, by rw [hh0]; exact one_ne_zero⟩ hdiv
  let L : ℂ → ℂ := fun w ↦ L₀ w - L₀ 0
  have hL_diff : Differentiable ℂ L :=
    (differentiableOn_univ.mp hL₀_on).sub (differentiable_const _)
  have hexp_L₀0 : Complex.exp (L₀ 0) = 1 := by
    have h0 : g 0 = h 0 * Complex.exp (L₀ 0) := hfac₀ (mem_univ 0)
    rw [hg0, hh0, one_mul] at h0; exact h0.symm
  have hfac (w : ℂ) : g w = h w * Complex.exp (L w) := by
    have hw : g w = h w * Complex.exp (L₀ w) := hfac₀ (mem_univ w)
    rw [hw, show L w = L₀ w - L₀ 0 from rfl, Complex.exp_sub, hexp_L₀0, div_one]
  have hL_zero : ∀ w : ℂ, L w = 0 := fun w ↦ by
    by_cases hw0 : w = 0
    · rw [hw0]; exact sub_self _
    refine norm_eq_zero.mp (le_antisymm ?_ (norm_nonneg _))
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_; rw [zero_add]
    let ε : ℝ := δ / (8 * ‖w‖); have hε : 0 < ε := by positivity
    obtain ⟨Cg, hCg, hg_bd⟩ := exists_norm_fredholmDet_smul_le_exp hA (half_pos hε)
    obtain ⟨M₀, _, hlow⟩ := exists_radius_lower_bound_canonicalProd hA (half_pos hε)
    let R₀ : ℝ := max (max M₀ (2 * ‖w‖)) (max (|Real.log Cg| / (ε / 2) + 1) 1)
    have hR₀_2w : 2 * ‖w‖ ≤ R₀ := (le_max_right _ _).trans (le_max_left _ _)
    have hR₀_log : |Real.log Cg| / (ε / 2) + 1 ≤ R₀ := (le_max_left _ _).trans (le_max_right _ _)
    have hR₀_pos : 0 < R₀ := zero_lt_one.trans_le ((le_max_right _ _).trans (le_max_right _ _))
    obtain ⟨R, ⟨hR_lo, _⟩, hR_bd⟩ := hlow R₀ ((le_max_left _ _).trans (le_max_left _ _))
    have hR_pos : 0 < R := hR₀_pos.trans_le hR_lo
    have hsph : ∀ ζ ∈ Metric.sphere (0 : ℂ) R,
        ‖Complex.exp (L ζ)‖ ≤ Cg * Real.exp (ε * R) := fun ζ hζ ↦ by
      have hζR : ‖ζ‖ = R := by simpa [Metric.mem_sphere, dist_zero_right] using hζ
      have hh_ge := hR_bd ζ hζR; have hh_pos : 0 < ‖h ζ‖ := (Real.exp_pos _).trans_le hh_ge
      have hdiv : ‖Complex.exp (L ζ)‖ = ‖g ζ‖ / ‖h ζ‖ :=
        (eq_div_iff hh_pos.ne').mpr (by rw [mul_comm, ← norm_mul, ← hfac ζ])
      rw [hdiv, div_le_iff₀ hh_pos]
      calc ‖g ζ‖ ≤ Cg * Real.exp (ε / 2 * ‖ζ‖) := hg_bd ζ
        _ = Cg * Real.exp (ε * R) * Real.exp (-(ε / 2) * R) := by
            rw [hζR, mul_assoc, ← Real.exp_add]; congr 2; ring
        _ ≤ Cg * Real.exp (ε * R) * ‖h ζ‖ := mul_le_mul_of_nonneg_left hh_ge (by positivity)
    have hM_val : Real.log Cg ≤ ε / 2 * R := by
      have h1 : |Real.log Cg| ≤ ε / 2 * R₀ := by
        have hlt : |Real.log Cg| / (ε / 2) ≤ R₀ := by linarith
        rwa [div_le_iff₀ (half_pos hε), mul_comm] at hlt
      exact (le_abs_self _).trans (h1.trans (mul_le_mul_of_nonneg_left hR_lo (half_pos hε).le))
    have hmaps : Set.MapsTo L (Metric.ball (0 : ℂ) R) {u : ℂ | u.re ≤ 2 * ε * R} := fun ζ hζ ↦ by
      have hre := hL_diff.re_le_log_of_forall_mem_sphere_norm_cexp_le (by positivity) hsph hζ
      rw [Real.log_mul hCg.ne' (Real.exp_ne_zero _), Real.log_exp] at hre
      change (L ζ).re ≤ 2 * ε * R; nlinarith [hε, hR_pos]
    have hbc := Complex.borelCaratheodory_zero (by positivity : 0 < 2 * ε * R)
      hL_diff.differentiableOn hmaps hR_pos
      (by simpa [Metric.mem_ball] using show ‖w‖ < R by linarith [norm_pos_iff.mpr hw0])
      (sub_self _)
    calc ‖L w‖ ≤ 2 * (2 * ε * R) * ‖w‖ / (R - ‖w‖) := hbc
      _ ≤ 2 * (2 * ε * R) * ‖w‖ / (R / 2) :=
          div_le_div_of_nonneg_left (by positivity) (half_pos hR_pos) (by linarith)
      _ = 8 * ε * ‖w‖ := by field_simp [hR_pos.ne']; ring
      _ = δ := by dsimp only [ε]; field_simp [norm_ne_zero_iff.mpr hw0]
  rw [show (z • A).fredholmDet = g z from rfl, hfac z, hL_zero z, Complex.exp_zero, mul_one]

/-- **Lidskii's trace theorem.** -/
theorem operatorTrace_eq_tsum_algMult {A : H →L[ℂ] H} (hA : A.nuclearENorm < ∞) :
    A.operatorTrace = ∑' μ : ℂ, (A.algMult μ : ℂ) * μ := by
  have hfun : (fun z : ℂ ↦ (z • A).fredholmDet) =
      fun z : ℂ ↦ ∏' μ : ℂ, (1 + z * μ) ^ A.algMult μ := funext (fredholmDet_smul_eq_tprod hA)
  have hmlu :
      MultipliableLocallyUniformlyOn (fun (μ : ℂ) (z : ℂ) ↦ (1 + z * μ) ^ A.algMult μ) univ := by
    simpa using multipliableLocallyUniformlyOn_canonicalProd_ite hA (fun _ ↦ False)
  have hsum_norm : Summable (fun μ : ℂ ↦ ‖(A.algMult μ : ℂ) * μ‖) := by
    simpa only [norm_mul, Complex.norm_natCast] using summable_algMult_mul_norm hA
  have hlogd_term (μ : ℂ) :
      logDeriv (fun z : ℂ ↦ (1 + z * μ) ^ A.algMult μ) 0 = (A.algMult μ : ℂ) * μ := by
    rw [logDeriv_apply]
    have hd : HasDerivAt (fun z : ℂ ↦ (1 + z * μ) ^ A.algMult μ)
        ((A.algMult μ : ℂ) * (1 + (0 : ℂ) * μ) ^ (A.algMult μ - 1) * (0 + 1 * μ)) 0 :=
      ((hasDerivAt_const (0 : ℂ) (1 : ℂ)).add ((hasDerivAt_id (0 : ℂ)).mul_const μ)).pow _
    rw [hd.deriv]; simp
  have hlogd := logDeriv_tprod_eq_tsum (s := univ) isOpen_univ (mem_univ (0 : ℂ))
    (f := fun μ z ↦ (1 + z * μ) ^ A.algMult μ)
    (fun μ ↦ by simp) (fun μ ↦ Differentiable.differentiableOn (by fun_prop))
    (by simp_rw [hlogd_term]; exact hsum_norm.of_norm) hmlu (by simp)
  rw [logDeriv_apply, show (∏' μ : ℂ, (1 + (0 : ℂ) * μ) ^ A.algMult μ) = 1 by simp, div_one]
    at hlogd
  simp_rw [hlogd_term] at hlogd
  rw [← (hasDerivAt_fredholmDet_smul_zero hA).deriv, hfun, hlogd]

/-- **Trace of powers for Hilbert–Schmidt operators** (`ℓ ≥ 2`). -/
theorem operatorTrace_pow_eq_tsum_algMult {A : H →L[ℂ] H} (hA : A.IsHilbertSchmidt)
    {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    (A ^ ℓ).operatorTrace = ∑' μ : ℂ, (A.algMult μ : ℂ) * μ ^ ℓ := by
  classical
  obtain ⟨_, b₀, -⟩ := exists_hilbertBasis ℂ H
  have hA_comp : IsCompactOperator A :=
    A.isCompactOperator_of_hilbertSchmidtEnergy_ne_top (hA.hilbertSchmidtEnergy_ne_top b₀)
  have hAℓ_tc : (A ^ ℓ).nuclearENorm < ∞ := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hℓ
    rw [show m + 2 = (m + 1) + 1 by omega, pow_succ]
    exact (show (A ^ (m + 1)).IsHilbertSchmidt by
      rw [pow_succ]; exact hA.comp_left (A ^ m)).nuclearENorm_comp_lt_top hA
  rw [operatorTrace_eq_tsum_algMult hAℓ_tc]
  have hℓ1 : 1 ≤ ℓ := by omega
  have hℓ0 : ℓ ≠ 0 := by omega
  have hsum_norm : Summable (fun μ : ℂ ↦ ‖(A.algMult μ : ℂ) * μ ^ ℓ‖) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hℓ
    refine ((summable_algMult_mul_norm_sq hA).mul_left (‖A‖ ^ m)).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun μ ↦ ?_
    by_cases hμs : μ ∈ spectrum ℂ A
    · have hμle : ‖μ‖ ≤ ‖A‖ :=
        (spectrum.norm_le_norm_mul_of_mem hμs).trans
          (mul_le_of_le_one_right (norm_nonneg A) norm_id_le)
      rw [norm_mul, Complex.norm_natCast, norm_pow, pow_add]
      calc (A.algMult μ : ℝ) * (‖μ‖ ^ m * ‖μ‖ ^ 2)
          ≤ (A.algMult μ : ℝ) * (‖A‖ ^ m * ‖μ‖ ^ 2) := by gcongr
        _ = ‖A‖ ^ m * ((A.algMult μ : ℝ) * ‖μ‖ ^ 2) := by ring
    · simp [algMult_eq_zero_of_notMem_spectrum hμs]
  rw [← (hsum_norm.of_norm.hasSum.tsum_fiberwise (fun μ : ℂ ↦ μ ^ ℓ)).tsum_eq]
  refine tsum_congr fun ν ↦ ?_
  by_cases hν0 : ν = 0
  · subst hν0; simp only [algMult_zero, Nat.cast_zero, zero_mul]; symm
    have hzero : ∀ x : (fun μ : ℂ ↦ μ ^ ℓ) ⁻¹' {0}, (A.algMult x.1 : ℂ) * x.1 ^ ℓ = 0 := fun x ↦ by
      have hx0 : x.1 ^ ℓ = 0 := x.2; simp [hx0]
    simp only [hzero, tsum_zero]
  · rw [algMult_pow hA_comp hℓ1 hν0]
    have hfin : {μ : ℂ | μ ^ ℓ = ν}.Finite := by
      let P : Polynomial ℂ := Polynomial.X ^ ℓ - Polynomial.C ν
      have hP_ne : P ≠ 0 := fun h0 ↦ by
        have hc := congrArg (fun q : Polynomial ℂ ↦ q.coeff ℓ) h0
        simp [P, Polynomial.coeff_X_pow, Polynomial.coeff_C, hℓ0] at hc
      refine P.roots.toFinset.finite_toSet.subset fun μ hμ ↦ ?_
      have hμ' : μ ^ ℓ = ν := hμ
      simp [P, Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def, hμ']
    let S := hfin.toFinset; have hmemS (μ : ℂ) : μ ∈ S ↔ μ ^ ℓ = ν := by simp [S]
    rw [show (∑' μ : ℂ, if μ ^ ℓ = ν then A.algMult μ else 0) = ∑ μ ∈ S, A.algMult μ by
      rw [tsum_eq_sum (s := S) fun μ hμ ↦ ite_eq_right (by rwa [← hmemS])]
      exact Finset.sum_congr rfl fun μ hμ ↦ ite_eq_left ((hmemS μ).mp hμ),
      Nat.cast_sum, Finset.sum_mul,
      tsum_subtype ((fun μ : ℂ ↦ μ ^ ℓ) ⁻¹' {ν}) (fun μ ↦ (A.algMult μ : ℂ) * μ ^ ℓ),
      tsum_eq_sum (s := S) (fun μ hμ ↦ Set.indicator_of_notMem (by simpa [hmemS] using hμ) _)]
    exact (Finset.sum_congr rfl fun μ hμ ↦ by
      rw [Set.indicator_of_mem (by simpa [hmemS] using hμ), (hmemS μ).mp hμ]).symm

/-- **Concrete non-normal Lidskii witness on `EuclideanSpace ℂ (Fin 2)`.** -/
theorem exists_nonnormal_lidskii_witness :
    ∃ A : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2),
      A.nuclearENorm < ∞ ∧
      adjoint A ∘L A ≠ A ∘L adjoint A ∧
      A.algMult 1 = 2 ∧
      A.operatorTrace = 2 ∧
      A.operatorTrace = ∑' μ : ℂ, (A.algMult μ : ℂ) * μ := by
  let A : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) := 1 + LinearPMap.jordanTwoOp
  have hA_tc : A.nuclearENorm < ∞ := by
    have hle : A.nuclearENorm ≤
        (Module.finrank ℂ (LinearMap.range A.toLinearMap) : ℝ≥0∞) * ‖A‖ₑ := by
      have h0 : ∀ n ≥ Module.finrank ℂ (LinearMap.range A.toLinearMap), A.singularValue n = 0 :=
        fun n hn ↦ A.singularValue_eq_zero_of_rank_le
          (by rw [LinearMap.rank, ← Module.finrank_eq_rank]; exact_mod_cast hn)
      rw [nuclearENorm_def, tsum_eq_sum
        (s := Finset.range (Module.finrank ℂ (LinearMap.range A.toLinearMap)))
        (fun n hn ↦ by rw [Finset.mem_range, not_lt] at hn; simp [h0 n hn])]
      calc ∑ n ∈ Finset.range (Module.finrank ℂ (LinearMap.range A.toLinearMap)),
              (A.singularValue n : ℝ≥0∞)
          ≤ ∑ _n ∈ Finset.range (Module.finrank ℂ (LinearMap.range A.toLinearMap)), ‖A‖ₑ :=
            Finset.sum_le_sum fun n _ ↦ by
              have := A.antitone_singularValue (Nat.zero_le n); rw [A.singularValue_zero] at this
              exact_mod_cast this
        _ = (Module.finrank ℂ (LinearMap.range A.toLinearMap) : ℝ≥0∞) * ‖A‖ₑ := by simp
    exact hle.trans_lt (ENNReal.mul_lt_top (ENNReal.natCast_ne_top _).lt_top eNorm_lt_top)
  have hA0 (x : EuclideanSpace ℂ (Fin 2)) : A x 0 = x 0 + x 1 := by
    simp [A, LinearPMap.jordanTwoOp_apply_zero]
  have hA1 (x : EuclideanSpace ℂ (Fin 2)) : A x 1 = x 1 := by
    simp [A, LinearPMap.jordanTwoOp_apply_one]
  let b := EuclideanSpace.basisFun (Fin 2) ℂ
  have hAb0 : A (b 0) = b 0 := by ext i; fin_cases i <;> simp [hA0, hA1, b]
  have hAb1 : A (b 1) = b 0 + b 1 := by ext i; fin_cases i <;> simp [hA0, hA1, b]
  have hnot_normal : adjoint A ∘L A ≠ A ∘L adjoint A := fun hcomm ↦ by
    have hnorm_eq : ‖A (b 0)‖ ^ 2 = ‖adjoint A (b 0)‖ ^ 2 := by
      have h1 : ⟪b 0, (adjoint A ∘L A) (b 0)⟫_ℂ = ⟪b 0, (A ∘L adjoint A) (b 0)⟫_ℂ := by rw [hcomm]
      have hL : ⟪b 0, (adjoint A ∘L A) (b 0)⟫_ℂ = ⟪A (b 0), A (b 0)⟫_ℂ := by
        rw [comp_apply, adjoint_inner_right]
      have hR : ⟪b 0, (A ∘L adjoint A) (b 0)⟫_ℂ = ⟪adjoint A (b 0), adjoint A (b 0)⟫_ℂ := by
        rw [comp_apply, ← adjoint_inner_left]
      rw [hL, hR, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K,
        ← RCLike.ofReal_pow, ← RCLike.ofReal_pow] at h1
      exact RCLike.ofReal_injective h1
    have hAb0_sq : ‖A (b 0)‖ ^ 2 = 1 := by rw [hAb0, b.orthonormal.1 0]; norm_num
    have hin0 : ⟪b 0, adjoint A (b 0)⟫_ℂ = 1 := by
      rw [adjoint_inner_right, hAb0, inner_self_eq_norm_sq_to_K, b.orthonormal.1 0]; norm_num
    have hin1 : ⟪b 1, adjoint A (b 0)⟫_ℂ = 1 := by
      rw [adjoint_inner_right, hAb1, inner_add_left, inner_self_eq_norm_sq_to_K, b.orthonormal.1 0,
        b.orthonormal.2 (by decide : (1 : Fin 2) ≠ 0)]; norm_num
    have hparseval := b.sum_sq_norm_inner_right (adjoint A (b 0))
    rw [Fin.sum_univ_two, hin0, hin1] at hparseval; norm_num at hparseval; linarith
  have htr : A.operatorTrace = 2 := by
    have hA_mem :
        A ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge _ _).finiteSubmodule := by
      simpa [TauCeti.OperatorGauge.mem_finiteSubmodule] using hA_tc
    rw [← tsum_inner_apply_eq_operatorTrace_of_mem_traceClass hA_mem b.toHilbertBasis,
      tsum_fintype, Fin.sum_univ_two]
    simp only [OrthonormalBasis.coe_toHilbertBasis]
    rw [hAb0, hAb1, inner_add_right, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K,
      b.orthonormal.1 0, b.orthonormal.1 1, b.orthonormal.2 (by decide : (1 : Fin 2) ≠ 0)]
    norm_num
  have halg1 : A.algMult 1 = 2 := by
    rw [algMult_eq_finrank_maxGenEigenspace
      (A.isCompactOperator_of_nuclearENorm_ne_top hA_tc.ne) one_ne_zero]
    have htop : Module.End.maxGenEigenspace A.toLinearMap 1 = ⊤ := by
      rw [eq_top_iff]; intro x _; refine (Module.End.mem_maxGenEigenspace _ _ _).mpr ⟨2, ?_⟩; ext i
      have hstep (y : EuclideanSpace ℂ (Fin 2)) : (A.toLinearMap - (1 : ℂ) • 1) y =
          LinearPMap.jordanTwoOp y := by
        ext j; fin_cases j <;> simp [hA0, hA1, LinearPMap.jordanTwoOp_apply_zero,
          LinearPMap.jordanTwoOp_apply_one]
      rw [pow_two, mul_apply_eq_comp, hstep, hstep]
      fin_cases i <;> simp [LinearPMap.jordanTwoOp_apply_zero, LinearPMap.jordanTwoOp_apply_one]
    rw [htop, finrank_top, finrank_euclideanSpace_fin]
  exact ⟨A, hA_tc, hnot_normal, halg1, htr, operatorTrace_eq_tsum_algMult hA_tc⟩

end HadamardAndLidskii

/-! ## Section 5: Hilbert–Schmidt Weierstrass product, zero order, and block multiplicativity -/

section RegularizedWeierstrassAndBlock

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma norm_weierstrassFactorOne_sub_one_le (w : ℂ) :
    ‖(1 - w) * Complex.exp w - 1‖ ≤ ‖w‖ ^ 2 * Real.exp ‖w‖ := by
  let g : ℝ → ℂ := fun t ↦ (1 - (t : ℂ) * w) * Complex.exp ((t : ℂ) * w)
  have hg_d (t : ℝ) : HasDerivAt g (-(t : ℂ) * w ^ 2 * Complex.exp ((t : ℂ) * w)) t := by
    have ht : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * w) ((1 : ℂ) * w) t :=
      Complex.ofRealCLM.hasDerivAt.mul_const w
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 - (s : ℂ) * w) (0 - (1 : ℂ) * w) t :=
      (hasDerivAt_const t (1 : ℂ)).sub ht
    exact (h1.mul ht.cexp).congr_deriv (by ring)
  have hbd : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖-(t : ℂ) * w ^ 2 * Complex.exp ((t : ℂ) * w)‖ ≤ ‖w‖ ^ 2 * Real.exp ‖w‖ :=
    fun t ⟨ht0, ht1⟩ ↦ by
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg ht0, norm_pow,
      Complex.norm_exp]
    have hre : ((t : ℂ) * w).re ≤ ‖w‖ :=
      (Complex.re_le_norm _).trans (by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0]
        exact mul_le_of_le_one_left (norm_nonneg w) ht1)
    calc t * ‖w‖ ^ 2 * Real.exp ((t : ℂ) * w).re
        ≤ 1 * ‖w‖ ^ 2 * Real.exp ‖w‖ :=
          mul_le_mul (mul_le_mul_of_nonneg_right ht1 (sq_nonneg ‖w‖))
            (Real.exp_le_exp.mpr hre) (Real.exp_nonneg _) (by positivity)
      _ = ‖w‖ ^ 2 * Real.exp ‖w‖ := by ring
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ ↦ (hg_d t).hasDerivWithinAt) hbd (convex_Icc (0 : ℝ) 1)
    (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
  simpa [g] using hmvt

private lemma summable_norm_weierstrassProd_sub_one {A : H →L[ℂ] H} (hA : A.IsHilbertSchmidt)
    (p : ℂ → Prop) [DecidablePred p] (R₀ : ℝ) (hR₀ : 0 < R₀) :
    ∀ᶠ μ in cofinite, ∀ z : ℂ, ‖z‖ ≤ R₀ →
      ‖(if p μ then (1 : ℂ) else ((1 - z * μ) * Complex.exp (z * μ)) ^ A.algMult μ) - 1‖ ≤
        2 * Real.exp 1 * R₀ ^ 2 * ((A.algMult μ : ℝ) * ‖μ‖ ^ 2) := by
  let δ : ℝ := min ((R₀ ^ 2)⁻¹) ((2 * Real.exp 1 * R₀ ^ 2)⁻¹)
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  filter_upwards [(summable_algMult_mul_norm_sq hA).tendsto_cofinite_zero.eventually_le_const hδ]
    with μ hμ z hzn
  by_cases hp : p μ
  · simp only [hp, ↓reduceIte, sub_self, norm_zero]; positivity
  · simp only [hp, ↓reduceIte]
    by_cases hm0 : A.algMult μ = 0
    · simp [hm0]
    · have h1 : (A.algMult μ : ℝ) * ‖μ‖ ^ 2 ≤ δ := by
        simpa [Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (A.algMult μ : ℝ) * ‖μ‖ ^ 2)] using hμ
      have hm_ge1 : (1 : ℝ) ≤ (A.algMult μ : ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hm0)
      have hμ_sq : ‖μ‖ ^ 2 ≤ (R₀ ^ 2)⁻¹ :=
        (by nlinarith [sq_nonneg ‖μ‖] : ‖μ‖ ^ 2 ≤ (A.algMult μ : ℝ) * ‖μ‖ ^ 2).trans
          (h1.trans (min_le_left _ _))
      have hRμ_sq : (R₀ * ‖μ‖) ^ 2 ≤ 1 := by
        rw [mul_pow]
        exact (mul_le_mul_of_nonneg_left hμ_sq (sq_nonneg R₀)).trans_eq (by field_simp [hR₀.ne'])
      have hzm_le1 : ‖z‖ * ‖μ‖ ≤ 1 :=
        (mul_le_mul_of_nonneg_right hzn (norm_nonneg μ)).trans
          (by nlinarith [mul_nonneg hR₀.le (norm_nonneg μ)])
      let u : ℂ := (1 - z * μ) * Complex.exp (z * μ) - 1
      have hu_le : ‖u‖ ≤ R₀ ^ 2 * ‖μ‖ ^ 2 * Real.exp 1 := by
        refine (norm_weierstrassFactorOne_sub_one_le (z * μ)).trans ?_
        rw [norm_mul, mul_pow]
        exact mul_le_mul (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg z) hzn 2)
          (sq_nonneg ‖μ‖)) (Real.exp_le_exp.mpr hzm_le1) (Real.exp_nonneg _) (by positivity)
      have hmu_le : (A.algMult μ : ℝ) * ‖u‖ ≤
          Real.exp 1 * R₀ ^ 2 * ((A.algMult μ : ℝ) * ‖μ‖ ^ 2) :=
        (mul_le_mul_of_nonneg_left hu_le (Nat.cast_nonneg _)).trans_eq (by ring)
      have hmu_half : (A.algMult μ : ℝ) * ‖u‖ ≤ 1 / 2 :=
        hmu_le.trans ((mul_le_mul_of_nonneg_left (h1.trans (min_le_right _ _))
          (by positivity : (0 : ℝ) ≤ Real.exp 1 * R₀ ^ 2)).trans_eq
          (by field_simp [hR₀.ne', (Real.exp_pos 1).ne']))
      have hpow := norm_one_add_pow_sub_one_le hmu_half
      rw [show 1 + u = (1 - z * μ) * Complex.exp (z * μ) from add_sub_cancel 1 _] at hpow
      exact hpow.trans (by linarith)

private lemma multipliableLocallyUniformlyOn_weierstrassProd_ite {A : H →L[ℂ] H}
    (hA : A.IsHilbertSchmidt) (p : ℂ → Prop) [DecidablePred p] :
    MultipliableLocallyUniformlyOn
      (fun (μ : ℂ) (z : ℂ) ↦
        if p μ then (1 : ℂ) else ((1 - z * μ) * Complex.exp (z * μ)) ^ A.algMult μ) univ := by
  refine ⟨fun z ↦ ∏' μ : ℂ,
      if p μ then (1 : ℂ) else ((1 - z * μ) * Complex.exp (z * μ)) ^ A.algMult μ,
    hasProdLocallyUniformlyOn_of_forall_compact isOpen_univ fun K _ hK ↦ ?_⟩
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
  let R₀ : ℝ := max R 1; have hR₀ : 0 < R₀ := zero_lt_one.trans_le (le_max_right R 1)
  have hres := Summable.hasProdUniformlyOn_one_add
    (f := fun (μ : ℂ) (z : ℂ) ↦
      (if p μ then (1 : ℂ) else ((1 - z * μ) * Complex.exp (z * μ)) ^ A.algMult μ) - 1)
    hK ((summable_algMult_mul_norm_sq hA).mul_left (2 * Real.exp 1 * R₀ ^ 2))
    ((summable_norm_weierstrassProd_sub_one hA p R₀ hR₀).mono fun μ hμ z hz ↦
      hμ z ((mem_closedBall_zero_iff.mp (hR hz)).trans (le_max_left R 1)))
    fun μ ↦ by by_cases hp : p μ <;> [simp only [hp, ↓reduceIte]; simp only [hp, ↓reduceIte]] <;>
      [exact continuousOn_const; fun_prop]
  simpa only [add_sub_cancel] using hres

private lemma differentiable_weierstrassProd_ite {A : H →L[ℂ] H} (hA : A.IsHilbertSchmidt)
    (p : ℂ → Prop) [DecidablePred p] :
    Differentiable ℂ (fun z : ℂ ↦ ∏' μ : ℂ,
      if p μ then (1 : ℂ) else ((1 - z * μ) * Complex.exp (z * μ)) ^ A.algMult μ) := by
  have hlu := (multipliableLocallyUniformlyOn_weierstrassProd_ite hA p).hasProdLocallyUniformlyOn
  exact differentiableOn_univ.mp (hlu.differentiableOn
    (Eventually.of_forall fun S ↦ Differentiable.differentiableOn (by
      classical
      induction S using Finset.induction_on with
      | empty => simp [differentiable_const]
      | @insert a s ha ih =>
        simp_rw [Finset.prod_insert ha]; refine Differentiable.mul ?_ ih
        by_cases hp : p a <;> simp only [hp, ↓reduceIte]
        · exact differentiable_const _
        · fun_prop)) isOpen_univ)

/-- **Locally uniform multipliability of the Hilbert–Schmidt Weierstrass canonical product.**
For every Hilbert–Schmidt operator `A : H →L[ℂ] H`, the genus-1 eigenvalue product
`∏' μ : ℂ, ((1 - z * μ) * Complex.exp (z * μ)) ^ A.algMult μ` converges locally uniformly
on `ℂ`. -/
theorem multipliableLocallyUniformlyOn_weierstrassFactor_algMult {A : H →L[ℂ] H}
    (hA : A.IsHilbertSchmidt) :
    MultipliableLocallyUniformlyOn
      (fun (μ : ℂ) (z : ℂ) ↦ ((1 - z * μ) * Complex.exp (z * μ)) ^ A.algMult μ) Set.univ := by
  simpa using multipliableLocallyUniformlyOn_weierstrassProd_ite hA (fun _ ↦ False)

/-- **Hilbert–Schmidt Weierstrass infinite-product factorization of `((-z) • A).fredholmDet₂`.**
For every Hilbert–Schmidt operator `A : H →L[ℂ] H` and `z : ℂ`,
`((-z) • A).fredholmDet₂ = ∏' μ : ℂ, ((1 - z * μ) * Complex.exp (z * μ)) ^ A.algMult μ`. -/
theorem fredholmDet₂_neg_smul_eq_tprod {A : H →L[ℂ] H} (hA : A.IsHilbertSchmidt) (z : ℂ) :
    ((-z) • A).fredholmDet₂ =
      ∏' μ : ℂ, ((1 - z * μ) * Complex.exp (z * μ)) ^ A.algMult μ := by
  let f : ℂ → ℂ → ℂ := fun μ w ↦ ((1 - w * μ) * Complex.exp (w * μ)) ^ A.algMult μ
  let g : ℂ → ℂ := fun w ↦ ((-w) • A).fredholmDet₂
  let h : ℂ → ℂ := fun w ↦ ∏' μ : ℂ, f μ w
  have hg_diff : Differentiable ℂ g := differentiable_fredholmDet₂_neg_smul hA
  have hh_diff : Differentiable ℂ h := by
    simpa [h, f] using differentiable_weierstrassProd_ite hA (fun _ ↦ False)
  have hg_an : AnalyticOnNhd ℂ g univ := fun w _ ↦ hg_diff.analyticAt w
  have hh_an : AnalyticOnNhd ℂ h univ := fun w _ ↦ hh_diff.analyticAt w
  let r₀ : ℝ := (2 * ‖A‖ + 1)⁻¹; have hr₀ : 0 < r₀ := by positivity
  let B : Set ℂ := Metric.ball 0 r₀
  have hB_props : ∀ w ∈ B, g w ≠ 0 ∧ h w ≠ 0 ∧ deriv g w / g w = deriv h w / h w := by
    intro w hw
    have hwr₀ : ‖w‖ < r₀ := by simpa [B, Metric.mem_ball] using hw
    have hw_mul : ‖w‖ * (2 * ‖A‖ + 1) < 1 := by
      have h1 := mul_lt_mul_of_pos_right hwr₀ (by positivity : (0 : ℝ) < 2 * ‖A‖ + 1)
      rwa [inv_mul_cancel₀ (by positivity)] at h1
    have hwA : ‖w‖ * ‖A‖ < 1 / 2 := by nlinarith [norm_nonneg w, norm_nonneg A]
    have hg_ne : g w ≠ 0 := by
      refine (isUnit_one_add_iff_fredholmDet₂_ne_zero (hA.smul (-w))).mp ?_
      rw [neg_smul, ← sub_eq_add_neg]
      exact isUnit_one_sub_of_norm_lt_one (by rw [norm_smul]; linarith)
    have hμ_le_A {μ : ℂ} (hm : A.algMult μ ≠ 0) : ‖μ‖ ≤ ‖A‖ :=
      (spectrum.norm_le_norm_mul_of_mem
        (by_contra fun hns ↦ hm (algMult_eq_zero_of_notMem_spectrum hns))).trans
        (mul_le_of_le_one_right (norm_nonneg A) norm_id_le)
    have hwμ_lt {μ : ℂ} (hm : A.algMult μ ≠ 0) : ‖w * μ‖ < 1 / 2 ∧ 1 - w * μ ≠ 0 := by
      have hlt : ‖w * μ‖ < 1 / 2 := by
        rw [norm_mul]; exact (mul_le_mul_of_nonneg_left (hμ_le_A hm) (norm_nonneg w)).trans_lt hwA
      refine ⟨hlt, fun h0 ↦ ?_⟩
      have h1 : (1 : ℝ) = ‖w * μ‖ := by simpa using congrArg norm (sub_eq_zero.mp h0)
      linarith
    have hf_ne (μ : ℂ) : f μ w ≠ 0 := by
      by_cases hm : A.algMult μ = 0
      · simp [f, hm]
      · exact pow_ne_zero _ (mul_ne_zero (hwμ_lt hm).2 (Complex.exp_ne_zero _))
    have hh_ne : h w ≠ 0 := by
      let Rw : ℝ := max ‖w‖ 1; have hRw : 0 < Rw := zero_lt_one.trans_le (le_max_right _ _)
      have hsum_f : Summable (fun μ : ℂ ↦ ‖f μ w - 1‖) :=
        ((summable_algMult_mul_norm_sq hA).mul_left
          (2 * Real.exp 1 * Rw ^ 2)).of_norm_bounded_eventually
          ((summable_norm_weierstrassProd_sub_one hA (fun _ ↦ False) Rw hRw).mono fun μ hμ ↦ by
            rw [Real.norm_of_nonneg (norm_nonneg _)]; simpa [f] using hμ w (le_max_left _ _))
      rw [show h w = ∏' μ : ℂ, (1 + (f μ w - 1)) from tprod_congr fun μ ↦ by ring]
      exact tprod_one_add_ne_zero_of_summable (fun μ ↦ by rw [add_sub_cancel]; exact hf_ne μ) hsum_f
    have hlogd_f (μ : ℂ) :
        logDeriv (f μ) w = (A.algMult μ : ℂ) * (-w * μ ^ 2 / (1 - w * μ)) := by
      by_cases hm : A.algMult μ = 0
      · simp [show f μ = fun _ ↦ (1 : ℂ) from funext fun _ ↦ by simp [f, hm], hm]
      · have h1_ne := (hwμ_lt hm).2
        let φ : ℂ → ℂ := fun ζ ↦ (1 - ζ * μ) * Complex.exp (ζ * μ)
        have hφ_ne : φ w ≠ 0 := mul_ne_zero h1_ne (Complex.exp_ne_zero _)
        have hφ_d : HasDerivAt φ (-w * μ ^ 2 * Complex.exp (w * μ)) w := by
          have hd1 : HasDerivAt (fun ζ ↦ 1 - ζ * μ) (0 - 1 * μ) w :=
            (hasDerivAt_const w (1 : ℂ)).sub ((hasDerivAt_id w).mul_const μ)
          have hd2 : HasDerivAt (fun ζ ↦ Complex.exp (ζ * μ)) (Complex.exp (w * μ) * (1 * μ)) w :=
            ((hasDerivAt_id w).mul_const μ).cexp
          exact (hd1.mul hd2).congr_deriv (by ring)
        rw [logDeriv_apply, show f μ = φ ^ A.algMult μ from rfl, (hφ_d.pow (A.algMult μ)).deriv,
          show (φ ^ A.algMult μ) w = φ w ^ (A.algMult μ - 1) * φ w by
            change φ w ^ A.algMult μ = _
            rw [← pow_succ, Nat.sub_add_cancel (Nat.pos_of_ne_zero hm)]]
        have hp_ne : φ w ^ (A.algMult μ - 1) ≠ 0 := pow_ne_zero _ hφ_ne
        have hexp_ne : Complex.exp (w * μ) ≠ 0 := Complex.exp_ne_zero _
        dsimp only [φ]; field_simp [h1_ne, hp_ne, hexp_ne]
    have hsum_logd : Summable (fun μ : ℂ ↦ logDeriv (f μ) w) := by
      simp_rw [hlogd_f]
      refine Summable.of_norm <|
        ((summable_algMult_mul_norm_sq hA).mul_left (2 * ‖w‖)).of_nonneg_of_le
          (fun _ ↦ norm_nonneg _) fun μ ↦ ?_
      by_cases hm : A.algMult μ = 0
      · simp [hm]
      · have hwμ := (hwμ_lt hm).1
        have h1_ge : 1 / 2 ≤ ‖1 - w * μ‖ := by
          have := norm_sub_norm_le (1 : ℂ) (w * μ); rw [norm_one] at this; linarith
        rw [norm_mul, Complex.norm_natCast, norm_div, norm_mul, norm_neg, norm_pow]
        have hdiv : ‖w‖ * ‖μ‖ ^ 2 / ‖1 - w * μ‖ ≤ 2 * ‖w‖ * ‖μ‖ ^ 2 := by
          rw [div_le_iff₀ (by linarith)]; nlinarith [mul_nonneg (norm_nonneg w) (sq_nonneg ‖μ‖)]
        exact (mul_le_mul_of_nonneg_left hdiv (Nat.cast_nonneg _)).trans_eq (by ring)
    have hlogd_h := logDeriv_tprod_eq_tsum (s := univ) isOpen_univ (mem_univ w) hf_ne
      (fun μ ↦ Differentiable.differentiableOn (by fun_prop)) hsum_logd
      (multipliableLocallyUniformlyOn_weierstrassFactor_algMult hA) hh_ne
    rw [logDeriv_apply] at hlogd_h; simp_rw [hlogd_f] at hlogd_h
    let F : ℂ → ℕ → ℂ := fun μ p ↦ -(A.algMult μ : ℂ) * μ ^ (p + 2) * w ^ (p + 1)
    let q : ℝ := ‖w‖ * ‖A‖; have hq_lt1 : q < 1 := by dsimp [q]; linarith
    have hF_sum : Summable (Function.uncurry F) := by
      have hprod_sum : Summable (fun x : ℂ × ℕ ↦
          ((A.algMult x.1 : ℝ) * ‖x.1‖ ^ 2) * (‖w‖ * q ^ x.2)) :=
        (summable_algMult_mul_norm_sq hA).mul_of_nonneg
          ((summable_geometric_of_lt_one (by positivity) hq_lt1).mul_left ‖w‖)
          (fun _ ↦ by positivity) (fun _ ↦ by positivity)
      refine Summable.of_norm <| hprod_sum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun ⟨μ, p⟩ ↦ ?_
      dsimp only [Function.uncurry, F]
      by_cases hm : A.algMult μ = 0
      · simp [hm]
      · rw [norm_mul, norm_mul, norm_neg, Complex.norm_natCast, norm_pow, norm_pow,
          pow_add ‖μ‖ p 2, pow_succ' ‖w‖ p]
        have hwp : ‖μ‖ ^ p * ‖w‖ ^ p ≤ q ^ p := by
          rw [← mul_pow, mul_comm]
          exact pow_le_pow_left₀ (by positivity)
            (mul_le_mul_of_nonneg_left (hμ_le_A hm) (norm_nonneg w)) p
        calc (A.algMult μ : ℝ) * (‖μ‖ ^ p * ‖μ‖ ^ 2) * (‖w‖ * ‖w‖ ^ p)
            = ((A.algMult μ : ℝ) * ‖μ‖ ^ 2) * (‖w‖ * (‖μ‖ ^ p * ‖w‖ ^ p)) := by ring
          _ ≤ ((A.algMult μ : ℝ) * ‖μ‖ ^ 2) * (‖w‖ * q ^ p) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hwp (norm_nonneg w)) (by positivity)
    have hrow (μ : ℂ) : ∑' p : ℕ, F μ p = (A.algMult μ : ℂ) * (-w * μ ^ 2 / (1 - w * μ)) := by
      by_cases hm : A.algMult μ = 0
      · simp [F, hm]
      · have hgeom := (hasSum_geometric_of_norm_lt_one ((hwμ_lt hm).1.trans (by norm_num))).mul_left
          ((A.algMult μ : ℂ) * (-w * μ ^ 2))
        rw [show (fun p : ℕ ↦ F μ p) =
            fun p : ℕ ↦ ((A.algMult μ : ℂ) * (-w * μ ^ 2)) * (w * μ) ^ p from
          funext fun p ↦ by dsimp only [F]; rw [mul_pow, pow_add, pow_succ']; ring,
          hgeom.tsum_eq, div_eq_mul_inv, mul_assoc]
    have hcol (p : ℕ) : ∑' μ : ℂ, F μ p = -((A ^ (p + 2)).operatorTrace * w ^ (p + 1)) := by
      rw [show (fun μ : ℂ ↦ F μ p) =
          fun μ : ℂ ↦ -(((A.algMult μ : ℂ) * μ ^ (p + 2)) * w ^ (p + 1)) from
        funext fun μ ↦ by dsimp only [F]; ring,
        tsum_neg, tsum_mul_right, operatorTrace_pow_eq_tsum_algMult hA (by omega)]
    have hcomm := hF_sum.tsum_comm; simp_rw [hrow, hcol] at hcomm; rw [tsum_neg] at hcomm
    have hlogd_g : deriv g w / g w = -∑' p : ℕ, (A ^ (p + 2)).operatorTrace * w ^ (p + 1) := by
      change deriv (fun ζ : ℂ ↦ ((-ζ) • A).fredholmDet₂) w / g w = _
      rw [deriv_fredholmDet₂_neg_smul hA hq_lt1]; exact mul_div_cancel_left₀ _ hg_ne
    exact ⟨hg_ne, hh_ne, hlogd_g.trans (hcomm.trans hlogd_h.symm)⟩
  let ψ : ℂ → ℂ := fun w ↦ g w / h w
  have hψ_diffOn : DifferentiableOn ℂ ψ B :=
    hg_diff.differentiableOn.div hh_diff.differentiableOn fun w hw ↦ (hB_props w hw).2.1
  have hψ_fderiv : ∀ w ∈ B, fderivWithin ℂ ψ B w = 0 := fun w hw ↦ by
    obtain ⟨hg_ne, hh_ne, hlog_eq⟩ := hB_props w hw
    have hmul_eq : deriv g w * h w - g w * deriv h w = 0 := by
      linear_combination (div_eq_div_iff hg_ne hh_ne).mp hlog_eq
    have hψ_hd : HasDerivAt ψ 0 w := by
      have hd := (hg_diff w).hasDerivAt.div (hh_diff w).hasDerivAt hh_ne
      rwa [hmul_eq, zero_div] at hd
    rw [fderivWithin_of_isOpen Metric.isOpen_ball hw, hψ_hd.hasFDerivAt.fderiv]
    ext; simp
  have hev : g =ᶠ[𝓝 (0 : ℂ)] h := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr₀] with w hw
    have hconst := Convex.is_const_of_fderivWithin_eq_zero (convex_ball (0 : ℂ) r₀) hψ_diffOn
      hψ_fderiv hw (Metric.mem_ball_self hr₀)
    have hψ0 : ψ 0 = 1 := by simp [ψ, g, h, f]
    rw [hψ0] at hconst
    exact (div_eq_one_iff_eq (hB_props w hw).2.1).mp hconst
  exact (hg_an.eqOn_of_preconnected_of_eventuallyEq hh_an isPreconnected_univ (mem_univ 0) hev)
    (mem_univ z)

/-- **Hilbert–Schmidt Weierstrass infinite-product factorization of `(z • A).fredholmDet₂`.**
For every Hilbert–Schmidt operator `A : H →L[ℂ] H` and `z : ℂ`,
`(z • A).fredholmDet₂ = ∏' μ : ℂ, ((1 + z * μ) * Complex.exp (-(z * μ))) ^ A.algMult μ`. -/
theorem fredholmDet₂_smul_eq_tprod {A : H →L[ℂ] H} (hA : A.IsHilbertSchmidt) (z : ℂ) :
    (z • A).fredholmDet₂ =
      ∏' μ : ℂ, ((1 + z * μ) * Complex.exp (-(z * μ))) ^ A.algMult μ := by
  simpa [neg_mul, sub_neg_eq_add] using fredholmDet₂_neg_smul_eq_tprod hA (-z)

/-- **Analytic zero order of `z ↦ ((-z) • A).fredholmDet₂` equals algebraic multiplicity.**
For every Hilbert–Schmidt operator `A : H →L[ℂ] H` and `z₀ ≠ 0`,
`analyticOrderNatAt (fun z ↦ ((-z) • A).fredholmDet₂) z₀ = A.algMult z₀⁻¹`. -/
theorem analyticOrderNatAt_fredholmDet₂_neg_smul {A : H →L[ℂ] H} (hA : A.IsHilbertSchmidt)
    {z₀ : ℂ} (hz₀ : z₀ ≠ 0) :
    analyticOrderNatAt (fun z : ℂ ↦ ((-z) • A).fredholmDet₂) z₀ = A.algMult z₀⁻¹ := by
  classical
  set μ₀ : ℂ := z₀⁻¹
  have hμ₀ : μ₀ ≠ 0 := inv_ne_zero hz₀
  let q : ℂ → ℂ := fun z ↦ ∏' μ : ℂ,
    if μ = μ₀ then (1 : ℂ) else ((1 - z * μ) * Complex.exp (z * μ)) ^ A.algMult μ
  have hq_diff : Differentiable ℂ q := differentiable_weierstrassProd_ite hA (· = μ₀)
  have hfactor (z : ℂ) : ((-z) • A).fredholmDet₂ =
      (1 - z * μ₀) ^ A.algMult μ₀ * (Complex.exp (z * μ₀) ^ A.algMult μ₀ * q z) := by
    rw [fredholmDet₂_neg_smul_eq_tprod hA z]
    have hm_upd : Multipliable
        (Function.update (fun μ : ℂ ↦ ((1 - z * μ) * Complex.exp (z * μ)) ^ A.algMult μ) μ₀ 1) :=
      (((multipliableLocallyUniformlyOn_weierstrassProd_ite hA
          (· = μ₀)).hasProdLocallyUniformlyOn.hasProd (mem_univ z)).multipliable).congr fun μ ↦ by
        by_cases h : μ = μ₀ <;> simp [Function.update, h]
    rw [hm_upd.tprod_eq_mul_tprod_ite' μ₀, mul_pow, mul_assoc]
  have hq_ne : q z₀ ≠ 0 := by
    let R₀ : ℝ := max ‖z₀‖ 1; have hR₀ : 0 < R₀ := zero_lt_one.trans_le (le_max_right _ _)
    have hsum_q : Summable (fun μ : ℂ ↦
        ‖(if μ = μ₀ then (1 : ℂ) else ((1 - z₀ * μ) * Complex.exp (z₀ * μ)) ^ A.algMult μ) - 1‖) :=
      ((summable_algMult_mul_norm_sq hA).mul_left
        (2 * Real.exp 1 * R₀ ^ 2)).of_norm_bounded_eventually
        ((summable_norm_weierstrassProd_sub_one hA (· = μ₀) R₀ hR₀).mono fun μ hμ ↦ by
          rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hμ z₀ (le_max_left _ _))
    rw [show q z₀ = ∏' μ : ℂ, (1 + ((if μ = μ₀ then (1 : ℂ)
        else ((1 - z₀ * μ) * Complex.exp (z₀ * μ)) ^ A.algMult μ) - 1)) from
      tprod_congr fun μ ↦ by ring]
    refine tprod_one_add_ne_zero_of_summable (fun μ ↦ ?_) hsum_q
    rw [add_sub_cancel]; by_cases hμeq : μ = μ₀
    · simp [hμeq]
    · simp only [hμeq, ↓reduceIte]
      refine pow_ne_zero _ (mul_ne_zero (fun h0 ↦ hμeq ?_) (Complex.exp_ne_zero _))
      have hzμ : z₀ * μ = 1 := (sub_eq_zero.mp h0).symm
      calc μ = z₀⁻¹ * (z₀ * μ) := by field_simp [hz₀]
        _ = μ₀ := by rw [hzμ, mul_one]
  let g₁ : ℂ → ℂ := fun z ↦ 1 - z * μ₀
  let g₂ : ℂ → ℂ := fun z ↦ Complex.exp (z * μ₀) ^ A.algMult μ₀ * q z
  rw [show (fun z : ℂ ↦ ((-z) • A).fredholmDet₂) = g₁ ^ A.algMult μ₀ * g₂ from funext hfactor]
  have hg₁ : AnalyticAt ℂ g₁ z₀ := analyticAt_const.sub (analyticAt_id.mul analyticAt_const)
  have hg₁_ord : analyticOrderAt g₁ z₀ = 1 := by
    refine hg₁.analyticOrderAt_eq_one_of_zero_deriv_ne_zero
      (by simp [g₁, μ₀, mul_inv_cancel₀ hz₀]) ?_
    have hd : HasDerivAt g₁ (0 - 1 * μ₀) z₀ :=
      (hasDerivAt_const z₀ (1 : ℂ)).sub ((hasDerivAt_id z₀).mul_const μ₀)
    rw [hd.deriv, zero_sub, one_mul]; exact neg_ne_zero.mpr hμ₀
  have hf₁_ne : analyticOrderAt (g₁ ^ A.algMult μ₀) z₀ ≠ ⊤ := by
    rw [analyticOrderAt_pow hg₁, hg₁_ord, nsmul_eq_mul, mul_one]; exact ENat.natCast_ne_top _
  have hg₂_diff : Differentiable ℂ g₂ :=
    (((differentiable_id.mul_const μ₀).cexp).pow _).mul hq_diff
  have hg₂_an : AnalyticAt ℂ g₂ z₀ := hg₂_diff.analyticAt z₀
  have hg₂_ne : g₂ z₀ ≠ 0 := mul_ne_zero (pow_ne_zero _ (Complex.exp_ne_zero _)) hq_ne
  have hg₂_zero : analyticOrderAt g₂ z₀ = 0 := hg₂_an.analyticOrderAt_eq_zero.mpr hg₂_ne
  rw [analyticOrderNatAt_mul (hg₁.pow _) hg₂_an hf₁_ne (by rw [hg₂_zero]; exact ENat.zero_ne_top),
    show analyticOrderNatAt g₂ z₀ = 0 by simp [analyticOrderNatAt, hg₂_zero], add_zero,
    analyticOrderNatAt_pow hg₁,
    show analyticOrderNatAt g₁ z₀ = 1 by simp [analyticOrderNatAt, hg₁_ord],
    smul_eq_mul, mul_one]

/-- **Analytic zero order of `z ↦ (z • A).fredholmDet₂` at `-μ⁻¹` equals algebraic multiplicity.**
For every Hilbert–Schmidt operator `A : H →L[ℂ] H` and `μ ≠ 0`,
`analyticOrderNatAt (fun z ↦ (z • A).fredholmDet₂) (-μ⁻¹) = A.algMult μ`. -/
theorem analyticOrderNatAt_fredholmDet₂_smul {A : H →L[ℂ] H} (hA : A.IsHilbertSchmidt)
    {μ : ℂ} (hμ0 : μ ≠ 0) :
    analyticOrderNatAt (fun z : ℂ ↦ (z • A).fredholmDet₂) (-μ⁻¹) = A.algMult μ := by
  let f : ℂ → ℂ := fun w ↦ ((-w) • A).fredholmDet₂
  have hf_an : AnalyticAt ℂ f μ⁻¹ := (differentiable_fredholmDet₂_neg_smul hA).analyticAt μ⁻¹
  have hneg_an : AnalyticAt ℂ (Neg.neg : ℂ → ℂ) (-μ⁻¹) := differentiable_neg.analyticAt (-μ⁻¹)
  have hcomp : (fun z : ℂ ↦ (z • A).fredholmDet₂) = f ∘ Neg.neg :=
    funext fun z ↦ by simp [f]
  have hlin_ord : analyticOrderAt (fun x : ℂ ↦ -x - -(-μ⁻¹)) (-μ⁻¹) = 1 := by
    have hlin_an : AnalyticAt ℂ (fun x : ℂ ↦ -x - -(-μ⁻¹)) (-μ⁻¹) :=
      analyticAt_id.neg.sub analyticAt_const
    refine hlin_an.analyticOrderAt_eq_one_of_zero_deriv_ne_zero (by ring) ?_
    have hd : HasDerivAt (fun x : ℂ ↦ -x - -(-μ⁻¹)) (-1 - 0) (-μ⁻¹) :=
      (hasDerivAt_id (-μ⁻¹)).neg.sub (hasDerivAt_const (-μ⁻¹) _)
    rw [hd.deriv]; norm_num
  have hord_eq : analyticOrderAt (fun z : ℂ ↦ (z • A).fredholmDet₂) (-μ⁻¹) =
      analyticOrderAt f μ⁻¹ := by
    rw [hcomp]
    have hc := (by simpa using hf_an : AnalyticAt ℂ f (-(-μ⁻¹))).analyticOrderAt_comp hneg_an
    exact hc.trans (by rw [hlin_ord, mul_one, neg_neg])
  simpa [analyticOrderNatAt, hord_eq, f] using
    analyticOrderNatAt_fredholmDet₂_neg_smul hA (inv_ne_zero hμ0)

/-- **Orthogonal block-triangular multiplicativity of the regularized Fredholm determinant.**
If `A : H →L[ℂ] H` is Hilbert–Schmidt and leaves a closed subspace `M : Submodule ℂ H` invariant,
with restriction `A_M : M →L[ℂ] M` and orthogonal compression `A_perp : Mᗮ →L[ℂ] Mᗮ`, then
`A.fredholmDet₂ = A_M.fredholmDet₂ * A_perp.fredholmDet₂`. -/
theorem fredholmDet₂_eq_mul_of_invariant {A : H →L[ℂ] H} (hA : A.IsHilbertSchmidt)
    (M : Submodule ℂ H) [M.HasOrthogonalProjection] [CompleteSpace M] [CompleteSpace Mᗮ]
    (hinv : ∀ x ∈ M, A x ∈ M)
    (A_M : M →L[ℂ] M) (hAM : ∀ x : M, (A_M x : H) = A (x : H))
    (A_perp : Mᗮ →L[ℂ] Mᗮ)
    (hAp : ∀ y : Mᗮ, A_perp y = Mᗮ.orthogonalProjectionOnto (A (y : H))) :
    A.fredholmDet₂ = A_M.fredholmDet₂ * A_perp.fredholmDet₂ := by
  have hAM_eq : A_M = M.orthogonalProjectionOnto ∘L A ∘L M.subtypeL := by
    ext x; rw [hAM x, comp_apply, comp_apply, Submodule.coe_subtypeL, Submodule.subtype_apply,
      Submodule.coe_orthogonalProjectionOnto_apply,
      (Submodule.starProjection_eq_self_iff (K := M)).mpr (hinv x.1 x.2)]
  have hAp_eq : A_perp = Mᗮ.orthogonalProjectionOnto ∘L A ∘L Mᗮ.subtypeL := by
    ext y; exact congrArg Subtype.val (hAp y)
  have hAM_hs : A_M.IsHilbertSchmidt :=
    hAM_eq ▸ (hA.comp_right M.subtypeL).comp_left M.orthogonalProjectionOnto
  have hAp_hs : A_perp.IsHilbertSchmidt :=
    hAp_eq ▸ (hA.comp_right Mᗮ.subtypeL).comp_left Mᗮ.orthogonalProjectionOnto
  have hAM_pow (n : ℕ) (x : M) : (((-A_M) ^ n) x : H) = ((-A) ^ n) (x : H) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', pow_succ']
      change -(A_M (((-A_M) ^ n) x) : H) = -A (((-A) ^ n) (x : H))
      rw [hAM, ih]
  have hAM_exp (x : M) : ((NormedSpace.exp (-A_M) x) : H) = NormedSpace.exp (-A) (x : H) :=
    ((((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (-A_M)).mapL
      (ContinuousLinearMap.apply ℂ M x)).mapL M.subtypeL).congr_fun fun n ↦ by
        simp [hAM_pow n x]).unique
      ((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (-A)).mapL
        (ContinuousLinearMap.apply ℂ H (x : H)))
  have hrem_inv : ∀ x ∈ M, A.regRemainderTwo x ∈ M := fun x hx ↦ by
    rw [regRemainderTwo_def]
    change (1 + A) (NormedSpace.exp (-A) x) - x ∈ M
    have hexp_mem : NormedSpace.exp (-A) x ∈ M := by
      rw [← hAM_exp ⟨x, hx⟩]; exact (NormedSpace.exp (-A_M) ⟨x, hx⟩).2
    exact M.sub_mem (M.add_mem hexp_mem (hinv _ hexp_mem)) hx
  have hrem_M (x : M) : (A_M.regRemainderTwo x : H) = A.regRemainderTwo (x : H) := by
    rw [regRemainderTwo_def, regRemainderTwo_def]
    change ((NormedSpace.exp (-A_M) x : M) : H) + (A_M (NormedSpace.exp (-A_M) x) : H) - (x : H) =
      NormedSpace.exp (-A) (x : H) + A (NormedSpace.exp (-A) (x : H)) - (x : H)
    rw [hAM, hAM_exp]
  have hproj_intertwine (v : H) :
      Mᗮ.orthogonalProjectionOnto (A v) = A_perp (Mᗮ.orthogonalProjectionOnto v) := by
    have hdiff_M : v - (Mᗮ.orthogonalProjectionOnto v : H) ∈ M := by
      have h1 := Submodule.sub_starProjection_mem_orthogonal (K := Mᗮ) v
      rwa [Submodule.orthogonal_orthogonal, ← Submodule.coe_orthogonalProjectionOnto_apply] at h1
    have hproj0 :
        Mᗮ.orthogonalProjectionOnto (A (v - (Mᗮ.orthogonalProjectionOnto v : H))) = 0 := by
      rw [Submodule.orthogonalProjectionOnto_eq_zero_iff, Submodule.orthogonal_orthogonal]
      exact hinv _ hdiff_M
    rw [map_sub, map_sub, sub_eq_zero] at hproj0
    rw [hproj0, ← hAp]
  have hAp_pow (n : ℕ) (v : H) :
      Mᗮ.orthogonalProjectionOnto (((-A) ^ n) v) =
        ((-A_perp) ^ n) (Mᗮ.orthogonalProjectionOnto v) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', pow_succ']
      change Mᗮ.orthogonalProjectionOnto (-A (((-A) ^ n) v)) =
        -A_perp (((-A_perp) ^ n) (Mᗮ.orthogonalProjectionOnto v))
      rw [map_neg, hproj_intertwine, ih]
  have hAp_exp (v : H) :
      Mᗮ.orthogonalProjectionOnto (NormedSpace.exp (-A) v) =
        NormedSpace.exp (-A_perp) (Mᗮ.orthogonalProjectionOnto v) :=
    (((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (-A)).mapL
      (ContinuousLinearMap.apply ℂ H v)).mapL Mᗮ.orthogonalProjectionOnto).unique
      ((((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (-A_perp)).mapL
        (ContinuousLinearMap.apply ℂ Mᗮ (Mᗮ.orthogonalProjectionOnto v)))).congr_fun fun n ↦ by
          simp [hAp_pow n v])
  have hrem_perp (y : Mᗮ) :
      A_perp.regRemainderTwo y = Mᗮ.orthogonalProjectionOnto (A.regRemainderTwo (y : H)) := by
    rw [regRemainderTwo_def, regRemainderTwo_def]
    have hy_self : Mᗮ.orthogonalProjectionOnto (y : H) = y :=
      Submodule.orthogonalProjectionOnto_mem_subspace_eq_self y
    change NormedSpace.exp (-A_perp) y + A_perp (NormedSpace.exp (-A_perp) y) - y =
      Mᗮ.orthogonalProjectionOnto (NormedSpace.exp (-A) (y : H) +
        A (NormedSpace.exp (-A) (y : H)) - (y : H))
    rw [map_sub, map_add, hproj_intertwine, hAp_exp, hy_self]
  rw [fredholmDet₂_of_isHilbertSchmidt hA, fredholmDet₂_of_isHilbertSchmidt hAM_hs,
    fredholmDet₂_of_isHilbertSchmidt hAp_hs]
  exact fredholmDet_eq_mul_of_invariant hA.nuclearENorm_regRemainderTwo_lt_top M hrem_inv
    A_M.regRemainderTwo hrem_M A_perp.regRemainderTwo hrem_perp

end RegularizedWeierstrassAndBlock

end ContinuousLinearMap
