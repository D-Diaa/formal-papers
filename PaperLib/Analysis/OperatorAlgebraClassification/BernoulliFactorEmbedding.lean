module

public import PaperLib.Analysis.OperatorAlgebraClassification.GroupVonNeumann
public import PaperLib.Analysis.OperatorAlgebraClassification.QuantumCorrelations
public import PaperLib.Analysis.VonNeumannAlgebra.FactorType
public import TauCeti.Analysis.CStarAlgebra.GNS.Basic

import PaperLib.Analysis.OperatorAlgebraClassification.InjectiveFactors
import TauCeti.GroupTheory.FreeGroup.Centralizer
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Data.Finsupp.Defs
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Finsupp.Pointwise
import Mathlib.Algebra.GroupWithZero.WithZero

/-!
# Bernoulli Crossed-Product Construction and Embedding Infrastructure

This module constructs the Bernoulli shift crossed product `bernoulliFactor A` on
`CrossH I = ℓ²(𝔽₂ × (𝔽₂ →₀ WithZero I))`, together with its site representations `piLeftCLM`,
shift unitaries `lambdaCLM`, separating vacuum vector `crossVacuum`, factoriality theorem
`isFactor_bernoulliFactor`, and vacuum expectation formulas used by `BernoulliFactorType` and
`ConnesFactorReduction` to build the trace-preserving normal embedding into a Type $\mathrm{II}_1$
factor.

## Main declarations

* `VonNeumannAlgebra.exists_dyadic_series_eq`: dyadic binary expansion for `t ∈ [0, 1]`.
* `VonNeumannAlgebra.BernoulliIdx`, `VonNeumannAlgebra.CrossIdx`, `VonNeumannAlgebra.CrossH`,
  `VonNeumannAlgebra.crossVacuum`, `VonNeumannAlgebra.norm_crossVacuum`: Hilbert space and vacuum
  vector for the Bernoulli crossed product.
* `VonNeumannAlgebra.piLeftCLM`, `VonNeumannAlgebra.lambdaCLM`, `VonNeumannAlgebra.bernoulliGen`,
  `VonNeumannAlgebra.bernoulliFactor`, `VonNeumannAlgebra.bernoulliFactor_eq_adjoin`: generators
  and crossed-product von Neumann algebra.
* `VonNeumannAlgebra.isSeparatingVector_crossVacuum`,
  `VonNeumannAlgebra.isFactor_bernoulliFactor`,
  `VonNeumannAlgebra.inner_crossVacuum_noncommProd_piLeftCLM`,
  `VonNeumannAlgebra.inner_crossVacuum_noncommProd_piLeftCLM_lambdaCLM_of_ne_one`,
  `VonNeumannAlgebra.inner_crossVacuum_piLeftCLM`: separating vacuum vector, factoriality, and
  vacuum expectation formulas.
-/

public section
noncomputable section

open scoped ComplexOrder ENNReal InnerProductSpace BigOperators
open TopologicalSpace

namespace VonNeumannAlgebra

section BinaryExpansion

private def greedyRem (t : ℝ) : ℕ → ℝ
  | 0 => t
  | n + 1 =>
      let r := greedyRem t n
      if (2 : ℝ)⁻¹ ^ (n + 1) ≤ r then r - (2 : ℝ)⁻¹ ^ (n + 1) else r

private def greedyBit (t : ℝ) (n : ℕ) : Bool :=
  decide ((2 : ℝ)⁻¹ ^ (n + 1) ≤ greedyRem t n)

private lemma greedyRem_bounds {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∀ n : ℕ, 0 ≤ greedyRem t n ∧ greedyRem t n ≤ (2 : ℝ)⁻¹ ^ n := by
  intro n
  induction n with
  | zero => simpa [greedyRem] using ⟨ht0, ht1⟩
  | succ n ih =>
    obtain ⟨h0, h1⟩ := ih
    dsimp only [greedyRem]
    have hpow : (2 : ℝ)⁻¹ ^ n = (2 : ℝ)⁻¹ ^ (n + 1) + (2 : ℝ)⁻¹ ^ (n + 1) := by
      rw [pow_succ]; ring
    split_ifs with h
    · exact ⟨by linarith, by linarith⟩
    · exact ⟨h0, le_of_not_ge h⟩

private lemma greedyRem_add_sum (t : ℝ) :
    ∀ N : ℕ, (∑ n ∈ Finset.range N, if greedyBit t n then (2 : ℝ)⁻¹ ^ (n + 1) else 0) +
      greedyRem t N = t := by
  intro N
  induction N with
  | zero => simp [greedyRem]
  | succ N ih =>
    rw [Finset.sum_range_succ, add_assoc]
    have hstep : (if greedyBit t N then (2 : ℝ)⁻¹ ^ (N + 1) else 0) + greedyRem t (N + 1) =
        greedyRem t N := by
      by_cases h : (2 : ℝ)⁻¹ ^ (N + 1) ≤ greedyRem t N
      · have hb : greedyBit t N = true := decide_eq_true h
        rw [hb, greedyRem]; simp only [↓reduceIte, h]; ring
      · have hb : greedyBit t N = false := decide_eq_false h
        rw [hb, greedyRem]; simp only [Bool.false_eq_true, ↓reduceIte, h, zero_add]
    rw [hstep, ih]

/-- Every `t ∈ [0, 1]` equals the sum of a dyadic series with coefficients in `{0, 1}`. -/
lemma exists_dyadic_series_eq {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∃ b : ℕ → Bool,
      HasSum (fun n ↦ if b n then ((2 : ℝ)⁻¹ ^ (n + 1)) else 0) t := by
  refine ⟨greedyBit t, ?_⟩
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun n ↦ by split_ifs <;> positivity)]
  have hsub : (fun N ↦ ∑ n ∈ Finset.range N, if greedyBit t n then (2 : ℝ)⁻¹ ^ (n + 1) else 0) =
      fun N ↦ t - greedyRem t N := by
    ext N; linarith [greedyRem_add_sum t N]
  rw [hsub]
  have hrem : Filter.Tendsto (greedyRem t) Filter.atTop (nhds 0) := by
    refine squeeze_zero (fun n ↦ (greedyRem_bounds ht0 ht1 n).1)
      (fun n ↦ (greedyRem_bounds ht0 ht1 n).2) ?_
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  simpa using Filter.Tendsto.const_sub t hrem

end BinaryExpansion

section FiberAction

private lemma lp_norm_sq_eq_tsum {α : Type*} (ξ : lp (fun _ : α ↦ ℂ) 2) :
    ‖ξ‖ ^ 2 = ∑' x : α, ‖ξ x‖ ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) ξ
  rw [show (2 : ℝ≥0∞).toReal = 2 by norm_num] at h
  simpa [Real.rpow_two] using h

private lemma lp_summable_norm_sq {α : Type*} (ξ : lp (fun _ : α ↦ ℂ) 2) :
    Summable fun x : α ↦ ‖ξ x‖ ^ 2 := by
  have h := (lp.memℓp ξ).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
  rw [show (2 : ℝ≥0∞).toReal = 2 by norm_num] at h
  simpa using h

private lemma lp_inner_eq_tsum {α : Type*} (ξ η : lp (fun _ : α ↦ ℂ) 2) :
    ⟪ξ, η⟫_ℂ = ∑' x : α, starRingEnd ℂ (ξ x) * η x := by
  rw [lp.inner_eq_tsum]
  exact tsum_congr fun x ↦ by simp [RCLike.inner_apply, mul_comm]

private lemma lp_dense_span_single (α : Type*) [DecidableEq α] :
    Dense (Submodule.span ℂ
      (Set.range fun x : α ↦ lp.single (E := fun _ : α ↦ ℂ) 2 x (1 : ℂ)) :
      Set (lp (fun _ : α ↦ ℂ) 2)) := by
  let S : Submodule ℂ (lp (fun _ : α ↦ ℂ) 2) :=
    Submodule.span ℂ (Set.range fun x : α ↦ lp.single (E := fun _ : α ↦ ℂ) 2 x (1 : ℂ))
  have hbot : Sᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro v hv
    ext x
    have h0 : ⟪lp.single (E := fun _ : α ↦ ℂ) 2 x (1 : ℂ), v⟫_ℂ = 0 :=
      hv _ (Submodule.subset_span ⟨x, rfl⟩)
    simpa [lp.inner_single_left] using h0
  rw [Submodule.dense_iff_topologicalClosure_eq_top]
  rw [← Submodule.orthogonal_orthogonal S.topologicalClosure]
  have hcl : S.topologicalClosureᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro v hv
    have : v ∈ Sᗮ := fun u hu ↦ hv u (S.le_topologicalClosure hu)
    rwa [hbot] at this
  rw [hcl, Submodule.bot_orthogonal_eq_top]

/-- Slice of `ξ ∈ ℓ²(α)` at `b : β` along a bijection `e : α ≃ β × γ`. -/
private def lpFiberSlice {α β γ : Type*} (e : α ≃ β × γ)
    (ξ : lp (fun _ : α ↦ ℂ) 2) (b : β) : lp (fun _ : γ ↦ ℂ) 2 :=
  ⟨fun c ↦ ξ (e.symm (b, c)), by
    have h1 : Summable fun c : γ ↦ ‖ξ (e.symm (b, c))‖ ^ (2 : ℝ≥0∞).toReal := by
      rw [show (2 : ℝ≥0∞).toReal = 2 by norm_num]
      have hinj : Function.Injective (fun c : γ ↦ e.symm (b, c)) :=
        e.symm.injective.comp (fun _ _ h ↦ (Prod.mk.inj h).2)
      have hs := (lp_summable_norm_sq ξ).comp_injective hinj
      simpa [Function.comp_def, Real.rpow_two] using hs
    exact (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mpr h1⟩

private lemma lpFiberSlice_apply {α β γ : Type*} (e : α ≃ β × γ)
    (ξ : lp (fun _ : α ↦ ℂ) 2) (b : β) (c : γ) :
    lpFiberSlice e ξ b c = ξ (e.symm (b, c)) := rfl

private lemma lpFiberSlice_add {α β γ : Type*} (e : α ≃ β × γ)
    (ξ η : lp (fun _ : α ↦ ℂ) 2) (b : β) :
    lpFiberSlice e (ξ + η) b = lpFiberSlice e ξ b + lpFiberSlice e η b := by
  ext c; rfl

private lemma lpFiberSlice_smul {α β γ : Type*} (e : α ≃ β × γ)
    (k : ℂ) (ξ : lp (fun _ : α ↦ ℂ) 2) (b : β) :
    lpFiberSlice e (k • ξ) b = k • lpFiberSlice e ξ b := by
  ext c; rfl

private lemma lpFiberSlice_norm_sq_tsum {α β γ : Type*} (e : α ≃ β × γ)
    (ξ : lp (fun _ : α ↦ ℂ) 2) :
    Summable (fun b : β ↦ ‖lpFiberSlice e ξ b‖ ^ 2) ∧
      (∑' b : β, ‖lpFiberSlice e ξ b‖ ^ 2) = ‖ξ‖ ^ 2 := by
  have hprod : Summable (fun p : β × γ ↦ ‖ξ (e.symm p)‖ ^ 2) :=
    (lp_summable_norm_sq ξ).comp_injective e.symm.injective
  obtain ⟨hfiber, houter⟩ := (summable_prod_of_nonneg (fun _ ↦ sq_nonneg _)).mp hprod
  have hslice (b : β) : ‖lpFiberSlice e ξ b‖ ^ 2 = ∑' c : γ, ‖ξ (e.symm (b, c))‖ ^ 2 :=
    lp_norm_sq_eq_tsum (lpFiberSlice e ξ b)
  refine ⟨by simpa only [hslice] using houter, ?_⟩
  simp_rw [hslice]
  rw [← hprod.tsum_prod' hfiber, lp_norm_sq_eq_tsum]
  exact e.symm.tsum_eq (fun x ↦ ‖ξ x‖ ^ 2)

/-- Fiberwise operator action on `ℓ²(α)` along a bijection `e : α ≃ β × γ` for a uniformly bounded
family `T : β → (ℓ²(γ) →L[ℂ] ℓ²(γ))`. -/
private def lpFiberActionCLM {α β γ : Type*} (e : α ≃ β × γ)
    (T : β → (lp (fun _ : γ ↦ ℂ) 2 →L[ℂ] lp (fun _ : γ ↦ ℂ) 2))
    {C : ℝ} (hC : 0 ≤ C) (hT : ∀ b, ‖T b‖ ≤ C) :
    lp (fun _ : α ↦ ℂ) 2 →L[ℂ] lp (fun _ : α ↦ ℂ) 2 := by
  have hbound : ∀ ξ : lp (fun _ : α ↦ ℂ) 2,
      Memℓp (fun x : α ↦ T (e x).1 (lpFiberSlice e ξ (e x).1) (e x).2) 2 ∧
      (∑' x : α, ‖T (e x).1 (lpFiberSlice e ξ (e x).1) (e x).2‖ ^ 2) ≤ (C * ‖ξ‖) ^ 2 := by
    intro ξ
    have hTle (b : β) : ‖T b (lpFiberSlice e ξ b)‖ ^ 2 ≤ C ^ 2 * ‖lpFiberSlice e ξ b‖ ^ 2 := by
      have h1 : ‖T b (lpFiberSlice e ξ b)‖ ≤ C * ‖lpFiberSlice e ξ b‖ :=
        (T b).le_of_opNorm_le (hT b) _
      nlinarith [norm_nonneg (T b (lpFiberSlice e ξ b)),
        mul_nonneg hC (norm_nonneg (lpFiberSlice e ξ b))]
    have hfiber : ∀ b : β, Summable fun c : γ ↦ ‖T b (lpFiberSlice e ξ b) c‖ ^ 2 :=
      fun b ↦ lp_summable_norm_sq (T b (lpFiberSlice e ξ b))
    have hprod : Summable (fun p : β × γ ↦ ‖T p.1 (lpFiberSlice e ξ p.1) p.2‖ ^ 2) := by
      rw [summable_prod_of_nonneg (fun _ ↦ sq_nonneg _)]
      refine ⟨hfiber, ?_⟩
      simp_rw [← lp_norm_sq_eq_tsum]
      exact ((lpFiberSlice_norm_sq_tsum e ξ).1.mul_left (C ^ 2)).of_nonneg_of_le
        (fun _ ↦ sq_nonneg _) hTle
    have hmem : Memℓp (fun x : α ↦ T (e x).1 (lpFiberSlice e ξ (e x).1) (e x).2) 2 := by
      have h1 : Summable fun x : α ↦
          ‖T (e x).1 (lpFiberSlice e ξ (e x).1) (e x).2‖ ^ (2 : ℝ≥0∞).toReal := by
        rw [show (2 : ℝ≥0∞).toReal = 2 by norm_num]
        have hs := hprod.comp_injective e.injective
        simpa [Function.comp_def, Real.rpow_two] using hs
      exact (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mpr h1
    refine ⟨hmem, ?_⟩
    have heq : (∑' x : α, ‖T (e x).1 (lpFiberSlice e ξ (e x).1) (e x).2‖ ^ 2) =
        ∑' b : β, ‖T b (lpFiberSlice e ξ b)‖ ^ 2 := by
      rw [e.tsum_eq (fun p : β × γ ↦ ‖T p.1 (lpFiberSlice e ξ p.1) p.2‖ ^ 2),
        hprod.tsum_prod' hfiber]
      exact tsum_congr fun b ↦ (lp_norm_sq_eq_tsum (T b (lpFiberSlice e ξ b))).symm
    rw [heq]
    have hsum_le : (∑' b : β, ‖T b (lpFiberSlice e ξ b)‖ ^ 2) ≤
        ∑' b : β, C ^ 2 * ‖lpFiberSlice e ξ b‖ ^ 2 :=
      Summable.tsum_le_tsum hTle
        (((lpFiberSlice_norm_sq_tsum e ξ).1.mul_left (C ^ 2)).of_nonneg_of_le
          (fun _ ↦ sq_nonneg _) hTle)
        ((lpFiberSlice_norm_sq_tsum e ξ).1.mul_left (C ^ 2))
    rw [tsum_mul_left, (lpFiberSlice_norm_sq_tsum e ξ).2] at hsum_le
    simpa [mul_pow] using hsum_le
  refine LinearMap.mkContinuous
    { toFun := fun ξ ↦ ⟨fun x ↦ T (e x).1 (lpFiberSlice e ξ (e x).1) (e x).2, (hbound ξ).1⟩
      map_add' := fun ξ η ↦ by
        ext x
        change T (e x).1 (lpFiberSlice e (ξ + η) (e x).1) (e x).2 =
          T (e x).1 (lpFiberSlice e ξ (e x).1) (e x).2 +
          T (e x).1 (lpFiberSlice e η (e x).1) (e x).2
        rw [lpFiberSlice_add, map_add]; rfl
      map_smul' := fun k ξ ↦ by
        ext x
        change T (e x).1 (lpFiberSlice e (k • ξ) (e x).1) (e x).2 =
          k * T (e x).1 (lpFiberSlice e ξ (e x).1) (e x).2
        rw [lpFiberSlice_smul, map_smul]; rfl }
    C fun ξ ↦ ?_
  set v : lp (fun _ : α ↦ ℂ) 2 :=
    ⟨fun x ↦ T (e x).1 (lpFiberSlice e ξ (e x).1) (e x).2, (hbound ξ).1⟩
  change ‖v‖ ≤ C * ‖ξ‖
  have hv_sq : ‖v‖ ^ 2 ≤ (C * ‖ξ‖) ^ 2 := by
    rw [lp_norm_sq_eq_tsum]; exact (hbound ξ).2
  nlinarith [norm_nonneg v, mul_nonneg hC (norm_nonneg ξ)]

private lemma lpFiberActionCLM_apply {α β γ : Type*} (e : α ≃ β × γ)
    (T : β → (lp (fun _ : γ ↦ ℂ) 2 →L[ℂ] lp (fun _ : γ ↦ ℂ) 2))
    {C : ℝ} (hC : 0 ≤ C) (hT : ∀ b, ‖T b‖ ≤ C)
    (ξ : lp (fun _ : α ↦ ℂ) 2) (x : α) :
    lpFiberActionCLM e T hC hT ξ x = T (e x).1 (lpFiberSlice e ξ (e x).1) (e x).2 := rfl

private lemma lpFiberActionCLM_norm_le {α β γ : Type*} (e : α ≃ β × γ)
    (T : β → (lp (fun _ : γ ↦ ℂ) 2 →L[ℂ] lp (fun _ : γ ↦ ℂ) 2))
    {C : ℝ} (hC : 0 ≤ C) (hT : ∀ b, ‖T b‖ ≤ C) :
    ‖lpFiberActionCLM e T hC hT‖ ≤ C :=
  ContinuousLinearMap.opNorm_le_bound _ hC fun ξ ↦ by
    have hv_sq : ‖lpFiberActionCLM e T hC hT ξ‖ ^ 2 ≤ (C * ‖ξ‖) ^ 2 := by
      have hTle (b : β) : ‖T b (lpFiberSlice e ξ b)‖ ^ 2 ≤ C ^ 2 * ‖lpFiberSlice e ξ b‖ ^ 2 := by
        have h1 := (T b).le_of_opNorm_le (hT b) (lpFiberSlice e ξ b)
        nlinarith [norm_nonneg (T b (lpFiberSlice e ξ b)),
          mul_nonneg hC (norm_nonneg (lpFiberSlice e ξ b))]
      have hfiber : ∀ b : β, Summable fun c : γ ↦ ‖T b (lpFiberSlice e ξ b) c‖ ^ 2 :=
        fun b ↦ lp_summable_norm_sq (T b (lpFiberSlice e ξ b))
      have hprod : Summable (fun p : β × γ ↦ ‖T p.1 (lpFiberSlice e ξ p.1) p.2‖ ^ 2) := by
        rw [summable_prod_of_nonneg (fun _ ↦ sq_nonneg _)]
        refine ⟨hfiber, ?_⟩
        simp_rw [← lp_norm_sq_eq_tsum]
        exact ((lpFiberSlice_norm_sq_tsum e ξ).1.mul_left (C ^ 2)).of_nonneg_of_le
          (fun _ ↦ sq_nonneg _) hTle
      rw [lp_norm_sq_eq_tsum]
      have heq : (∑' x : α, ‖lpFiberActionCLM e T hC hT ξ x‖ ^ 2) =
          ∑' b : β, ‖T b (lpFiberSlice e ξ b)‖ ^ 2 := by
        simp_rw [lpFiberActionCLM_apply]
        rw [e.tsum_eq (fun p : β × γ ↦ ‖T p.1 (lpFiberSlice e ξ p.1) p.2‖ ^ 2),
          hprod.tsum_prod' hfiber]
        exact tsum_congr fun b ↦ (lp_norm_sq_eq_tsum (T b (lpFiberSlice e ξ b))).symm
      rw [heq]
      have hsum_le : (∑' b : β, ‖T b (lpFiberSlice e ξ b)‖ ^ 2) ≤
          ∑' b : β, C ^ 2 * ‖lpFiberSlice e ξ b‖ ^ 2 :=
        Summable.tsum_le_tsum hTle
          (((lpFiberSlice_norm_sq_tsum e ξ).1.mul_left (C ^ 2)).of_nonneg_of_le
            (fun _ ↦ sq_nonneg _) hTle)
          ((lpFiberSlice_norm_sq_tsum e ξ).1.mul_left (C ^ 2))
      rw [tsum_mul_left, (lpFiberSlice_norm_sq_tsum e ξ).2] at hsum_le
      simpa [mul_pow] using hsum_le
    nlinarith [norm_nonneg (lpFiberActionCLM e T hC hT ξ), mul_nonneg hC (norm_nonneg ξ)]

private lemma lpFiberSlice_lpFiberActionCLM {α β γ : Type*} (e : α ≃ β × γ)
    (T : β → (lp (fun _ : γ ↦ ℂ) 2 →L[ℂ] lp (fun _ : γ ↦ ℂ) 2))
    {C : ℝ} (hC : 0 ≤ C) (hT : ∀ b, ‖T b‖ ≤ C)
    (ξ : lp (fun _ : α ↦ ℂ) 2) (b : β) :
    lpFiberSlice e (lpFiberActionCLM e T hC hT ξ) b = T b (lpFiberSlice e ξ b) := by
  ext c; simp [lpFiberSlice_apply, lpFiberActionCLM_apply]

private lemma lpFiberActionCLM_mul {α β γ : Type*} (e : α ≃ β × γ)
    (T S : β → (lp (fun _ : γ ↦ ℂ) 2 →L[ℂ] lp (fun _ : γ ↦ ℂ) 2))
    {CT CS : ℝ} (hCT : 0 ≤ CT) (hT : ∀ b, ‖T b‖ ≤ CT)
    (hCS : 0 ≤ CS) (hS : ∀ b, ‖S b‖ ≤ CS) :
    lpFiberActionCLM e T hCT hT * lpFiberActionCLM e S hCS hS =
      lpFiberActionCLM e (fun b ↦ T b * S b) (mul_nonneg hCT hCS)
        (fun b ↦ (ContinuousLinearMap.opNorm_comp_le (T b) (S b)).trans
          (mul_le_mul (hT b) (hS b) (norm_nonneg _) hCT)) := by
  ext ξ x
  change lpFiberActionCLM e T hCT hT (lpFiberActionCLM e S hCS hS ξ) x = _
  rw [lpFiberActionCLM_apply, lpFiberSlice_lpFiberActionCLM, lpFiberActionCLM_apply]; rfl

private lemma lpFiberActionCLM_star {α β γ : Type*} (e : α ≃ β × γ)
    (T : β → (lp (fun _ : γ ↦ ℂ) 2 →L[ℂ] lp (fun _ : γ ↦ ℂ) 2))
    {C : ℝ} (hC : 0 ≤ C) (hT : ∀ b, ‖T b‖ ≤ C) :
    star (lpFiberActionCLM e T hC hT) =
      lpFiberActionCLM e (fun b ↦ star (T b)) hC (fun b ↦ by simpa using hT b) := by
  ext1 η; apply ext_inner_left ℂ; intro ξ
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
  have hinner_split (u v : lp (fun _ : α ↦ ℂ) 2) :
      ⟪u, v⟫_ℂ = ∑' b : β, ⟪lpFiberSlice e u b, lpFiberSlice e v b⟫_ℂ := by
    rw [lp_inner_eq_tsum, ← e.symm.tsum_eq (fun x : α ↦ starRingEnd ℂ (u x) * v x)]
    have hsumm : Summable (fun p : β × γ ↦ starRingEnd ℂ (u (e.symm p)) * v (e.symm p)) := by
      have h1 : Summable (fun x : α ↦ ‖starRingEnd ℂ (u x) * v x‖) := by
        have hu := lp_summable_norm_sq u
        have hv := lp_summable_norm_sq v
        refine ((hu.add hv).mul_left ((2 : ℝ)⁻¹)).of_nonneg_of_le
          (fun _ ↦ norm_nonneg _) fun x ↦ ?_
        rw [norm_mul, RCLike.norm_conj]
        nlinarith [sq_nonneg (‖u x‖ - ‖v x‖)]
      exact h1.of_norm.comp_injective e.symm.injective
    have hfib : ∀ b : β,
        Summable (fun c : γ ↦ starRingEnd ℂ (u (e.symm (b, c))) * v (e.symm (b, c))) :=
      fun b ↦ hsumm.comp_injective (fun _ _ h ↦ (Prod.mk.inj h).2)
    rw [hsumm.tsum_prod' hfib]
    exact tsum_congr fun b ↦ (lp_inner_eq_tsum (lpFiberSlice e u b) (lpFiberSlice e v b)).symm
  rw [hinner_split, hinner_split]
  refine tsum_congr fun b ↦ ?_
  rw [lpFiberSlice_lpFiberActionCLM, lpFiberSlice_lpFiberActionCLM,
    ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]

private lemma lpFiberActionCLM_single {α β γ : Type*} [DecidableEq α] [DecidableEq β]
    [DecidableEq γ] (e : α ≃ β × γ)
    (T : β → (lp (fun _ : γ ↦ ℂ) 2 →L[ℂ] lp (fun _ : γ ↦ ℂ) 2))
    {C : ℝ} (hC : 0 ≤ C) (hT : ∀ b, ‖T b‖ ≤ C)
    (b : β) (c : γ) (x : α) :
    lpFiberActionCLM e T hC hT (lp.single (E := fun _ : α ↦ ℂ) 2 (e.symm (b, c)) 1) x =
      if (e x).1 = b then T b (lp.single (E := fun _ : γ ↦ ℂ) 2 c 1) (e x).2 else 0 := by
  rw [lpFiberActionCLM_apply]
  split_ifs with hb
  · rw [hb]
    have hs : lpFiberSlice e (lp.single (E := fun _ : α ↦ ℂ) 2 (e.symm (b, c)) 1) b =
        lp.single (E := fun _ : γ ↦ ℂ) 2 c 1 := by
      ext c'
      rw [lpFiberSlice_apply, lp.single_apply, lp.single_apply]
      by_cases hc : c' = c
      · subst hc; simp
      · have hne : e.symm (b, c') ≠ e.symm (b, c) := fun h ↦ hc (Prod.mk.inj (e.symm.injective h)).2
        simp [Pi.single_eq_of_ne hc, Pi.single_eq_of_ne hne]
    rw [hs]
  · have hs : lpFiberSlice e (lp.single (E := fun _ : α ↦ ℂ) 2 (e.symm (b, c)) 1) (e x).1 = 0 := by
      ext c'
      rw [lpFiberSlice_apply, lp.single_apply]
      have hne : e.symm ((e x).1, c') ≠ e.symm (b, c) :=
        fun h ↦ hb (Prod.mk.inj (e.symm.injective h)).1
      simp [Pi.single_eq_of_ne hne]
    rw [hs, map_zero]; rfl

end FiberAction

section BernoulliCrossedProduct

variable {I : Type*}

/-- Index type for the infinite tensor product $\bigotimes_{g \in \mathbb{F}_2} \ell^2(I_0)$. -/
abbrev BernoulliIdx (I : Type*) : Type _ := FreeGroup (Fin 2) →₀ WithZero I

/-- Bijection splitting `f : BernoulliIdx I` at a single coordinate `g`. -/
private def bernoulliSplitEquiv (g : FreeGroup (Fin 2)) :
    BernoulliIdx I ≃ {f : BernoulliIdx I // f g = 0} × WithZero I where
  toFun f := ⟨⟨Finsupp.erase g f, Finsupp.erase_same⟩, f g⟩
  invFun p := Finsupp.update p.1.1 g p.2
  left_inv f := by
    classical
    ext x
    by_cases hx : x = g
    · subst hx; simp
    · simp
  right_inv p := by
    classical
    rcases p with ⟨⟨f, hf⟩, a⟩
    apply Prod.ext
    · apply Subtype.ext; ext x
      by_cases hx : x = g
      · subst hx; simp [hf]
      · simp [Finsupp.erase_ne hx]
    · simp

/-- Bernoulli shift permutation on `BernoulliIdx I`. -/
private def bernoulliShiftEquiv (h : FreeGroup (Fin 2)) : BernoulliIdx I ≃ BernoulliIdx I where
  toFun := Finsupp.equivMapDomain (Equiv.mulLeft h)
  invFun := Finsupp.equivMapDomain (Equiv.mulLeft h⁻¹)
  left_inv f := by ext x; simp [Finsupp.equivMapDomain_apply]
  right_inv f := by ext x; simp [Finsupp.equivMapDomain_apply]

private lemma bernoulliShiftEquiv_apply (h : FreeGroup (Fin 2)) (f : BernoulliIdx I)
    (x : FreeGroup (Fin 2)) : bernoulliShiftEquiv h f x = f (h⁻¹ * x) := by
  change Finsupp.equivMapDomain (Equiv.mulLeft h) f x = f (h⁻¹ * x)
  rw [Finsupp.equivMapDomain_apply]; rfl

private lemma bernoulliShiftEquiv_zero (h : FreeGroup (Fin 2)) :
    bernoulliShiftEquiv h (0 : BernoulliIdx I) = 0 := by ext x; simp [bernoulliShiftEquiv_apply]

private lemma bernoulliShiftEquiv_mul (h₁ h₂ : FreeGroup (Fin 2)) (f : BernoulliIdx I) :
    bernoulliShiftEquiv (h₁ * h₂) f = bernoulliShiftEquiv h₁ (bernoulliShiftEquiv h₂ f) := by
  ext x; simp [bernoulliShiftEquiv_apply, mul_assoc]

private lemma bernoulliShiftEquiv_one (f : BernoulliIdx I) :
    bernoulliShiftEquiv (1 : FreeGroup (Fin 2)) f = f := by ext x; simp [bernoulliShiftEquiv_apply]

/-- Coordinate action of `T ∈ B(ℓ²(WithZero I))` at site `g ∈ 𝔽₂` on `ℓ²(BernoulliIdx I)`. -/
private def coordActionCLM (g : FreeGroup (Fin 2))
    (T : lp (fun _ : WithZero I ↦ ℂ) 2 →L[ℂ] lp (fun _ : WithZero I ↦ ℂ) 2) :
    lp (fun _ : BernoulliIdx I ↦ ℂ) 2 →L[ℂ] lp (fun _ : BernoulliIdx I ↦ ℂ) 2 :=
  lpFiberActionCLM (bernoulliSplitEquiv g) (fun _ ↦ T) (norm_nonneg T) (fun _ ↦ le_rfl)

private lemma coordActionCLM_one (g : FreeGroup (Fin 2)) :
    coordActionCLM (I := I) g 1 = 1 := by
  ext ξ x
  rw [coordActionCLM, lpFiberActionCLM_apply]
  change lpFiberSlice (bernoulliSplitEquiv g) ξ (bernoulliSplitEquiv g x).1
      (bernoulliSplitEquiv g x).2 = ξ x
  rw [lpFiberSlice_apply]; simp

private lemma coordActionCLM_mul (g : FreeGroup (Fin 2))
    (T S : lp (fun _ : WithZero I ↦ ℂ) 2 →L[ℂ] lp (fun _ : WithZero I ↦ ℂ) 2) :
    coordActionCLM g (T * S) = coordActionCLM g T * coordActionCLM g S := by
  ext ξ x
  rw [coordActionCLM, coordActionCLM, coordActionCLM, lpFiberActionCLM_mul]; rfl

private lemma coordActionCLM_star (g : FreeGroup (Fin 2))
    (T : lp (fun _ : WithZero I ↦ ℂ) 2 →L[ℂ] lp (fun _ : WithZero I ↦ ℂ) 2) :
    coordActionCLM g (star T) = star (coordActionCLM g T) := by
  ext ξ x
  rw [coordActionCLM, coordActionCLM, lpFiberActionCLM_star]; rfl

private lemma coordActionCLM_add (g : FreeGroup (Fin 2))
    (T S : lp (fun _ : WithZero I ↦ ℂ) 2 →L[ℂ] lp (fun _ : WithZero I ↦ ℂ) 2) :
    coordActionCLM g (T + S) = coordActionCLM g T + coordActionCLM g S := by
  ext ξ x; simp [coordActionCLM, lpFiberActionCLM_apply]

private lemma coordActionCLM_smul (g : FreeGroup (Fin 2)) (c : ℂ)
    (T : lp (fun _ : WithZero I ↦ ℂ) 2 →L[ℂ] lp (fun _ : WithZero I ↦ ℂ) 2) :
    coordActionCLM g (c • T) = c • coordActionCLM g T := by
  ext ξ x; simp [coordActionCLM, lpFiberActionCLM_apply]

/-- Distinct sites `g₁ ≠ g₂` act on independent coordinates and hence commute. -/
private lemma commute_coordActionCLM_of_ne {g₁ g₂ : FreeGroup (Fin 2)} (hne : g₁ ≠ g₂)
    (T₁ T₂ : lp (fun _ : WithZero I ↦ ℂ) 2 →L[ℂ] lp (fun _ : WithZero I ↦ ℂ) 2) :
    coordActionCLM g₁ T₁ * coordActionCLM g₂ T₂ = coordActionCLM g₂ T₂ * coordActionCLM g₁ T₁ := by
  classical
  have hsingle (f : BernoulliIdx I) :
      (coordActionCLM g₁ T₁ * coordActionCLM g₂ T₂) (lp.single (E := fun _ ↦ ℂ) 2 f 1) =
      (coordActionCLM g₂ T₂ * coordActionCLM g₁ T₁) (lp.single (E := fun _ ↦ ℂ) 2 f 1) := by
    have hact (g : FreeGroup (Fin 2))
        (T : lp (fun _ : WithZero I ↦ ℂ) 2 →L[ℂ] lp (fun _ : WithZero I ↦ ℂ) 2)
        (f' : BernoulliIdx I) (y : BernoulliIdx I) :
        coordActionCLM g T (lp.single (E := fun _ ↦ ℂ) 2 f' 1) y =
          if Finsupp.erase g y = Finsupp.erase g f' then
            T (lp.single (E := fun _ ↦ ℂ) 2 (f' g) 1) (y g)
          else 0 := by
      have hf' : f' =
          (bernoulliSplitEquiv g).symm ⟨⟨Finsupp.erase g f', Finsupp.erase_same⟩, f' g⟩ :=
        ((bernoulliSplitEquiv g).symm_apply_apply f').symm
      conv_lhs => rw [hf']
      simpa [coordActionCLM, bernoulliSplitEquiv, Subtype.ext_iff] using
        lpFiberActionCLM_single (bernoulliSplitEquiv g) (fun _ ↦ T) (norm_nonneg T)
          (fun _ ↦ le_rfl) ⟨Finsupp.erase g f', Finsupp.erase_same⟩ (f' g) y
    have hcoeff (g : FreeGroup (Fin 2)) (g' : FreeGroup (Fin 2)) (hg : g ≠ g')
        (T : lp (fun _ : WithZero I ↦ ℂ) 2 →L[ℂ] lp (fun _ : WithZero I ↦ ℂ) 2)
        (S : lp (fun _ : WithZero I ↦ ℂ) 2 →L[ℂ] lp (fun _ : WithZero I ↦ ℂ) 2)
        (y : BernoulliIdx I) :
        coordActionCLM g T (coordActionCLM g' S (lp.single (E := fun _ ↦ ℂ) 2 f 1)) y =
          if Finsupp.erase g (Finsupp.erase g' y) = Finsupp.erase g (Finsupp.erase g' f) then
            S (lp.single (E := fun _ ↦ ℂ) 2 (f g') 1) (y g') *
            T (lp.single (E := fun _ ↦ ℂ) 2 (f g) 1) (y g)
          else 0 := by
      rw [coordActionCLM, lpFiberActionCLM_apply]
      set f₀ : {u : BernoulliIdx I // u g = 0} := ⟨Finsupp.erase g y, Finsupp.erase_same⟩
      have hslice : lpFiberSlice (bernoulliSplitEquiv g)
          (coordActionCLM g' S (lp.single (E := fun _ ↦ ℂ) 2 f 1)) f₀ =
          (if Finsupp.erase g (Finsupp.erase g' y) = Finsupp.erase g (Finsupp.erase g' f) then
            S (lp.single (E := fun _ ↦ ℂ) 2 (f g') 1) (y g') else 0) •
            lp.single (E := fun _ : WithZero I ↦ ℂ) 2 (f g) 1 := by
        ext a
        rw [lpFiberSlice_apply]
        change coordActionCLM g' S (lp.single (E := fun _ ↦ ℂ) 2 f 1)
          (Finsupp.update (Finsupp.erase g y) g a) = _
        rw [hact g' S f (Finsupp.update (Finsupp.erase g y) g a)]
        have hupd_eq : Finsupp.update (Finsupp.erase g y) g a = Finsupp.update y g a := by
          ext z; by_cases hz : z = g <;> simp [hz]
        rw [hupd_eq]
        have hupd_g' : Finsupp.update y g a g' = y g' := by simp [Ne.symm hg]
        have hcond :
            (Finsupp.erase g' (Finsupp.update y g a) = Finsupp.erase g' f) ↔
            (Finsupp.erase g (Finsupp.erase g' y) = Finsupp.erase g (Finsupp.erase g' f) ∧
              a = f g) := by
          constructor
          · intro h
            refine ⟨?_, ?_⟩
            · ext z
              by_cases hzg : z = g
              · subst hzg; simp
              · by_cases hzg' : z = g'
                · subst hzg'; simp [Finsupp.erase_ne hzg]
                · have hz := DFunLike.congr_fun h z
                  simpa [Finsupp.erase_ne hzg, Finsupp.erase_ne hzg', hzg] using hz
            · have hz := DFunLike.congr_fun h g
              rw [Finsupp.erase_ne hg, Finsupp.erase_ne hg] at hz
              simpa using hz
          · rintro ⟨h1, rfl⟩
            ext z
            by_cases hzg' : z = g'
            · subst hzg'; simp
            · by_cases hzg : z = g
              · subst hzg; simp [Finsupp.erase_ne hg]
              · have hz := DFunLike.congr_fun h1 z
                simpa [Finsupp.erase_ne hzg, Finsupp.erase_ne hzg', hzg] using hz
        rw [hupd_g']
        simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp.single_apply]
        by_cases h1 :
            Finsupp.erase g (Finsupp.erase g' y) = Finsupp.erase g (Finsupp.erase g' f)
        · by_cases ha : a = f g
          · subst ha
            have htot : Finsupp.erase g' (Finsupp.update y g (f g)) = Finsupp.erase g' f :=
              hcond.mpr ⟨h1, rfl⟩
            simp [htot, h1]
          · have htot : Finsupp.erase g' (Finsupp.update y g a) ≠ Finsupp.erase g' f :=
              fun h ↦ ha (hcond.mp h).2
            simp [htot, h1, ha]
        · have htot : Finsupp.erase g' (Finsupp.update y g a) ≠ Finsupp.erase g' f :=
            fun h ↦ h1 (hcond.mp h).1
          simp [htot, h1]
      change T (lpFiberSlice (bernoulliSplitEquiv g)
        (coordActionCLM g' S (lp.single (E := fun _ ↦ ℂ) 2 f 1)) f₀) (y g) = _
      rw [hslice, map_smul]
      simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
      split_ifs <;> ring
    ext y
    change coordActionCLM g₁ T₁ (coordActionCLM g₂ T₂ (lp.single (E := fun _ ↦ ℂ) 2 f 1)) y =
      coordActionCLM g₂ T₂ (coordActionCLM g₁ T₁ (lp.single (E := fun _ ↦ ℂ) 2 f 1)) y
    rw [hcoeff g₁ g₂ hne T₁ T₂ y, hcoeff g₂ g₁ hne.symm T₂ T₁ y]
    have herase_comm (u : BernoulliIdx I) :
        Finsupp.erase g₁ (Finsupp.erase g₂ u) = Finsupp.erase g₂ (Finsupp.erase g₁ u) := by
      ext z
      by_cases h1 : z = g₁
      · subst h1
        rw [Finsupp.erase_same, Finsupp.erase_ne hne, Finsupp.erase_same]
      · by_cases h2 : z = g₂
        · subst h2
          rw [Finsupp.erase_ne h1, Finsupp.erase_same, Finsupp.erase_same]
        · rw [Finsupp.erase_ne h1, Finsupp.erase_ne h2, Finsupp.erase_ne h2, Finsupp.erase_ne h1]
    rw [herase_comm y, herase_comm f]
    split_ifs <;> ring
  have heq : Set.EqOn (coordActionCLM g₁ T₁ * coordActionCLM g₂ T₂)
      (coordActionCLM g₂ T₂ * coordActionCLM g₁ T₁)
      (Submodule.span ℂ
        (Set.range fun f : BernoulliIdx I ↦ lp.single (E := fun _ ↦ ℂ) 2 f (1 : ℂ))) := by
    intro v hv
    refine Submodule.span_induction ?_ (by simp) (fun x y _ _ hx hy ↦ by
      rw [map_add, map_add, hx, hy]) (fun c x _ hx ↦ by rw [map_smul, map_smul, hx]) hv
    rintro _ ⟨f, rfl⟩; exact hsingle f
  exact DFunLike.coe_injective
    ((ContinuousLinearMap.continuous _).ext_on (lp_dense_span_single (BernoulliIdx I))
      (ContinuousLinearMap.continuous _) heq)

/-- Permutation unitary on `ℓ²(α)` induced by a bijection `e : α ≃ α`: `(U_e ξ) x = ξ (e⁻¹ x)`. -/
private def lpPermCLM {α : Type*} (e : α ≃ α) :
    lp (fun _ : α ↦ ℂ) 2 →L[ℂ] lp (fun _ : α ↦ ℂ) 2 := by
  have hmem : ∀ ξ : lp (fun _ : α ↦ ℂ) 2, Memℓp (fun x : α ↦ ξ (e.symm x)) 2 := by
    intro ξ
    have h1 : Summable fun x : α ↦ ‖ξ (e.symm x)‖ ^ (2 : ℝ≥0∞).toReal := by
      rw [show (2 : ℝ≥0∞).toReal = 2 by norm_num]
      simpa [Function.comp_def, Real.rpow_two] using
        (lp_summable_norm_sq ξ).comp_injective e.symm.injective
    exact (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mpr h1
  refine LinearMap.mkContinuous
    { toFun := fun ξ ↦ ⟨fun x ↦ ξ (e.symm x), hmem ξ⟩
      map_add' := fun _ _ ↦ by ext x; rfl
      map_smul' := fun _ _ ↦ by ext x; rfl }
    1 fun ξ ↦ ?_
  set v : lp (fun _ : α ↦ ℂ) 2 := ⟨fun x ↦ ξ (e.symm x), hmem ξ⟩
  change ‖v‖ ≤ 1 * ‖ξ‖
  have hsq : ‖v‖ ^ 2 = ‖ξ‖ ^ 2 := by
    rw [lp_norm_sq_eq_tsum, lp_norm_sq_eq_tsum]
    exact e.symm.tsum_eq (fun x ↦ ‖ξ x‖ ^ 2)
  have hnorm : ‖v‖ = ‖ξ‖ := by nlinarith [norm_nonneg v, norm_nonneg ξ]
  rw [one_mul, hnorm]

private lemma lpPermCLM_apply {α : Type*} (e : α ≃ α)
    (ξ : lp (fun _ : α ↦ ℂ) 2) (x : α) : lpPermCLM e ξ x = ξ (e.symm x) := rfl

private lemma lpPermCLM_star {α : Type*} (e : α ≃ α) :
    star (lpPermCLM e) = lpPermCLM e.symm := by
  ext1 η; apply ext_inner_left ℂ; intro ξ
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
    lp_inner_eq_tsum, lp_inner_eq_tsum]
  simpa [lpPermCLM_apply] using
    (e.symm.tsum_eq (fun x ↦ starRingEnd ℂ (ξ x) * η (e x)))

private lemma lpPermCLM_single {α : Type*} [DecidableEq α] (e : α ≃ α) (x : α) :
    lpPermCLM e (lp.single (E := fun _ : α ↦ ℂ) 2 x 1) =
      lp.single (E := fun _ : α ↦ ℂ) 2 (e x) 1 := by
  ext y
  rw [lpPermCLM_apply, lp.single_apply, lp.single_apply]
  by_cases h : y = e x
  · subst h; simp
  · have h' : e.symm y ≠ x := fun hx ↦ h (by rw [← hx, Equiv.apply_symm_apply])
    simp [h, h']

/-- Bernoulli shift unitary on `ℓ²(BernoulliIdx I)`. -/
private def bernoulliShiftCLM (h : FreeGroup (Fin 2)) :
    lp (fun _ : BernoulliIdx I ↦ ℂ) 2 →L[ℂ] lp (fun _ : BernoulliIdx I ↦ ℂ) 2 :=
  lpPermCLM (bernoulliShiftEquiv h)

private lemma bernoulliShiftCLM_conj_coordActionCLM (h g : FreeGroup (Fin 2))
    (T : lp (fun _ : WithZero I ↦ ℂ) 2 →L[ℂ] lp (fun _ : WithZero I ↦ ℂ) 2) :
    bernoulliShiftCLM h * coordActionCLM g T = coordActionCLM (h * g) T * bernoulliShiftCLM h := by
  ext ξ f
  change coordActionCLM g T ξ (bernoulliShiftEquiv h⁻¹ f) =
    coordActionCLM (h * g) T (bernoulliShiftCLM h ξ) f
  rw [coordActionCLM, coordActionCLM, lpFiberActionCLM_apply, lpFiberActionCLM_apply]
  have hval : bernoulliShiftEquiv h⁻¹ f g = f (h * g) := by
    simp [bernoulliShiftEquiv_apply]
  have hslice : lpFiberSlice (bernoulliSplitEquiv g) ξ
        ⟨Finsupp.erase g (bernoulliShiftEquiv h⁻¹ f), Finsupp.erase_same⟩ =
      lpFiberSlice (bernoulliSplitEquiv (h * g)) (bernoulliShiftCLM h ξ)
        ⟨Finsupp.erase (h * g) f, Finsupp.erase_same⟩ := by
    classical
    ext a
    rw [lpFiberSlice_apply, lpFiberSlice_apply]
    change ξ (Finsupp.update (Finsupp.erase g (bernoulliShiftEquiv h⁻¹ f)) g a) =
      ξ (bernoulliShiftEquiv h⁻¹ (Finsupp.update (Finsupp.erase (h * g) f) (h * g) a))
    refine congrArg (fun u ↦ ξ u) ?_
    ext z
    by_cases hz : z = g
    · subst hz
      simp [bernoulliShiftEquiv_apply]
    · have hhz : h * z ≠ h * g := fun heq ↦ hz (mul_left_cancel heq)
      simp [bernoulliShiftEquiv_apply, hz, hhz]
  change T (lpFiberSlice (bernoulliSplitEquiv g) ξ
      ⟨Finsupp.erase g (bernoulliShiftEquiv h⁻¹ f), Finsupp.erase_same⟩)
      (bernoulliShiftEquiv h⁻¹ f g) =
    T (lpFiberSlice (bernoulliSplitEquiv (h * g)) (bernoulliShiftCLM h ξ)
      ⟨Finsupp.erase (h * g) f, Finsupp.erase_same⟩) (f (h * g))
  rw [hval, hslice]

/-- Index type `𝔽₂ × (𝔽₂ →₀ WithZero I)` for the Bernoulli crossed product Hilbert space. -/
abbrev CrossIdx (I : Type*) : Type _ := FreeGroup (Fin 2) × BernoulliIdx I

/-- Hilbert space `ℓ²(𝔽₂ × (𝔽₂ →₀ WithZero I))` of the Bernoulli crossed product. -/
abbrev CrossH (I : Type*) : Type _ := lp (fun _ : CrossIdx I ↦ ℂ) 2

/-- Distinguished vacuum unit vector `δ_{(1, 0)}` in `CrossH I`. -/
def crossVacuum (I : Type*) : CrossH I := by
  classical
  exact lp.single (E := fun _ : CrossIdx I ↦ ℂ) 2 ((1 : FreeGroup (Fin 2)), (0 : BernoulliIdx I)) 1

/-- The vacuum vector `crossVacuum I` has unit norm. -/
@[simp] lemma norm_crossVacuum (I : Type*) : ‖crossVacuum I‖ = 1 := by
  classical
  simp [crossVacuum, lp.norm_single]

/-- Left representation of site `g` on `CrossH I`, independent of the group coordinate. -/
def piLeftCLM (g : FreeGroup (Fin 2))
    (T : lp (fun _ : WithZero I ↦ ℂ) 2 →L[ℂ] lp (fun _ : WithZero I ↦ ℂ) 2) :
    CrossH I →L[ℂ] CrossH I :=
  lpFiberActionCLM (Equiv.refl (CrossIdx I)) (fun _ ↦ coordActionCLM g T)
    (norm_nonneg _) (fun _ ↦ le_rfl)

/-- Left regular shift unitary `λ_h : (k, f) ↦ (h * k, shift_h f)` on `CrossH I`. -/
def lambdaCLM (h : FreeGroup (Fin 2)) : CrossH I →L[ℂ] CrossH I :=
  lpPermCLM (Equiv.prodCongr (Equiv.mulLeft h) (bernoulliShiftEquiv h))

/-- Right representation of site `g` on `CrossH I`: acts at `h * g` on fiber `h`. -/
private def piRightCLM (g : FreeGroup (Fin 2))
    (S : lp (fun _ : WithZero I ↦ ℂ) 2 →L[ℂ] lp (fun _ : WithZero I ↦ ℂ) 2) :
    CrossH I →L[ℂ] CrossH I :=
  lpFiberActionCLM (Equiv.refl (CrossIdx I)) (fun h ↦ coordActionCLM (h * g) S)
    (norm_nonneg S) fun _ ↦ lpFiberActionCLM_norm_le _ _ (norm_nonneg S) (fun _ ↦ le_rfl)

/-- Right regular translation unitary `ρ_h : (k, f) ↦ (k * h⁻¹, f)` on `CrossH I`. -/
private def rhoCLM (h : FreeGroup (Fin 2)) : CrossH I →L[ℂ] CrossH I :=
  lpPermCLM (Equiv.prodCongr (Equiv.mulRight h⁻¹) (Equiv.refl (BernoulliIdx I)))

private lemma piLeftCLM_apply (g : FreeGroup (Fin 2))
    (T : lp (fun _ : WithZero I ↦ ℂ) 2 →L[ℂ] lp (fun _ : WithZero I ↦ ℂ) 2)
    (ξ : CrossH I) (p : CrossIdx I) :
    piLeftCLM g T ξ p = coordActionCLM g T (lpFiberSlice (Equiv.refl (CrossIdx I)) ξ p.1) p.2 :=
  rfl

private lemma piRightCLM_apply (g : FreeGroup (Fin 2))
    (S : lp (fun _ : WithZero I ↦ ℂ) 2 →L[ℂ] lp (fun _ : WithZero I ↦ ℂ) 2)
    (ξ : CrossH I) (p : CrossIdx I) :
    piRightCLM g S ξ p =
      coordActionCLM (p.1 * g) S (lpFiberSlice (Equiv.refl (CrossIdx I)) ξ p.1) p.2 :=
  rfl

private lemma lambdaCLM_apply (h : FreeGroup (Fin 2)) (ξ : CrossH I) (p : CrossIdx I) :
    lambdaCLM h ξ p = ξ (h⁻¹ * p.1, bernoulliShiftEquiv h⁻¹ p.2) := rfl

private lemma rhoCLM_apply (h : FreeGroup (Fin 2)) (ξ : CrossH I) (p : CrossIdx I) :
    rhoCLM h ξ p = ξ (p.1 * h, p.2) := by
  change ξ ((Equiv.mulRight h⁻¹).symm p.1, p.2) = ξ (p.1 * h, p.2)
  simp

private lemma lpFiberSlice_piLeftCLM (g : FreeGroup (Fin 2))
    (T : lp (fun _ : WithZero I ↦ ℂ) 2 →L[ℂ] lp (fun _ : WithZero I ↦ ℂ) 2)
    (ξ : CrossH I) (h : FreeGroup (Fin 2)) :
    lpFiberSlice (Equiv.refl (CrossIdx I)) (piLeftCLM g T ξ) h =
      coordActionCLM g T (lpFiberSlice (Equiv.refl (CrossIdx I)) ξ h) := by
  ext f; rfl

private lemma lpFiberSlice_piRightCLM (g : FreeGroup (Fin 2))
    (S : lp (fun _ : WithZero I ↦ ℂ) 2 →L[ℂ] lp (fun _ : WithZero I ↦ ℂ) 2)
    (ξ : CrossH I) (h : FreeGroup (Fin 2)) :
    lpFiberSlice (Equiv.refl (CrossIdx I)) (piRightCLM g S ξ) h =
      coordActionCLM (h * g) S (lpFiberSlice (Equiv.refl (CrossIdx I)) ξ h) := by
  ext f; rfl

/-- The left site representation `piLeftCLM g` preserves the identity operator. -/
lemma piLeftCLM_one (g : FreeGroup (Fin 2)) : piLeftCLM (I := I) g 1 = 1 := by
  ext ξ p
  rw [piLeftCLM_apply, coordActionCLM_one]; rfl

/-- The left site representation `piLeftCLM g` is multiplicative. -/
lemma piLeftCLM_mul (g : FreeGroup (Fin 2))
    (T S : lp (fun _ : WithZero I ↦ ℂ) 2 →L[ℂ] lp (fun _ : WithZero I ↦ ℂ) 2) :
    piLeftCLM g (T * S) = piLeftCLM g T * piLeftCLM g S := by
  ext ξ p
  change piLeftCLM g (T * S) ξ p = piLeftCLM g T (piLeftCLM g S ξ) p
  rw [piLeftCLM_apply, piLeftCLM_apply, lpFiberSlice_piLeftCLM, coordActionCLM_mul]; rfl

/-- The left site representation `piLeftCLM g` preserves adjoints. -/
lemma piLeftCLM_star (g : FreeGroup (Fin 2))
    (T : lp (fun _ : WithZero I ↦ ℂ) 2 →L[ℂ] lp (fun _ : WithZero I ↦ ℂ) 2) :
    piLeftCLM g (star T) = star (piLeftCLM g T) := by
  ext ξ p
  rw [piLeftCLM, piLeftCLM, lpFiberActionCLM_star]
  change coordActionCLM g (star T) (lpFiberSlice (Equiv.refl _) ξ p.1) p.2 =
    star (coordActionCLM g T) (lpFiberSlice (Equiv.refl _) ξ p.1) p.2
  rw [coordActionCLM_star]

/-- The left site representation `piLeftCLM g` is additive. -/
lemma piLeftCLM_add (g : FreeGroup (Fin 2))
    (T S : lp (fun _ : WithZero I ↦ ℂ) 2 →L[ℂ] lp (fun _ : WithZero I ↦ ℂ) 2) :
    piLeftCLM g (T + S) = piLeftCLM g T + piLeftCLM g S := by
  ext ξ p
  change piLeftCLM g (T + S) ξ p = piLeftCLM g T ξ p + piLeftCLM g S ξ p
  rw [piLeftCLM_apply, piLeftCLM_apply, piLeftCLM_apply, coordActionCLM_add]; rfl

/-- The left site representation `piLeftCLM g` is `ℂ`-homogeneous. -/
lemma piLeftCLM_smul (g : FreeGroup (Fin 2)) (c : ℂ)
    (T : lp (fun _ : WithZero I ↦ ℂ) 2 →L[ℂ] lp (fun _ : WithZero I ↦ ℂ) 2) :
    piLeftCLM g (c • T) = c • piLeftCLM g T := by
  ext ξ p
  change piLeftCLM g (c • T) ξ p = c * piLeftCLM g T ξ p
  rw [piLeftCLM_apply, piLeftCLM_apply, coordActionCLM_smul]; rfl

/-- Left site operators at distinct sites `g₁ ≠ g₂` commute. -/
lemma commute_piLeftCLM_of_ne {g₁ g₂ : FreeGroup (Fin 2)} (hne : g₁ ≠ g₂)
    (T₁ T₂ : lp (fun _ : WithZero I ↦ ℂ) 2 →L[ℂ] lp (fun _ : WithZero I ↦ ℂ) 2) :
    piLeftCLM g₁ T₁ * piLeftCLM g₂ T₂ = piLeftCLM g₂ T₂ * piLeftCLM g₁ T₁ := by
  ext ξ p
  change piLeftCLM g₁ T₁ (piLeftCLM g₂ T₂ ξ) p = piLeftCLM g₂ T₂ (piLeftCLM g₁ T₁ ξ) p
  rw [piLeftCLM_apply, piLeftCLM_apply, lpFiberSlice_piLeftCLM, lpFiberSlice_piLeftCLM]
  exact congrArg (fun op ↦ op (lpFiberSlice (Equiv.refl (CrossIdx I)) ξ p.1) p.2)
    (commute_coordActionCLM_of_ne hne T₁ T₂)

/-- The left shift unitary `lambdaCLM` sends `1` to the identity operator. -/
@[simp] lemma lambdaCLM_one : lambdaCLM (I := I) 1 = 1 := by
  ext ξ p
  rw [lambdaCLM_apply]; simp [bernoulliShiftEquiv_one]

/-- The left shift unitaries `lambdaCLM` form a group homomorphism. -/
lemma lambdaCLM_mul (h₁ h₂ : FreeGroup (Fin 2)) :
    lambdaCLM (I := I) (h₁ * h₂) = lambdaCLM h₁ * lambdaCLM h₂ := by
  ext ξ p
  change lambdaCLM (h₁ * h₂) ξ p = lambdaCLM h₁ (lambdaCLM h₂ ξ) p
  rw [lambdaCLM_apply, lambdaCLM_apply, lambdaCLM_apply]
  simp [mul_assoc, bernoulliShiftEquiv_mul]

/-- The adjoint of `lambdaCLM h` is `lambdaCLM h⁻¹`. -/
@[simp] lemma lambdaCLM_star (h : FreeGroup (Fin 2)) :
    star (lambdaCLM (I := I) h) = lambdaCLM h⁻¹ := by
  rw [lambdaCLM, lpPermCLM_star]
  ext ξ p
  rw [lpPermCLM_apply, lambdaCLM_apply]
  simp [Prod.map]

/-- Covariance relation `λ_h π_g(T) = π_{h g}(T) λ_h` for the Bernoulli crossed product. -/
lemma lambdaCLM_mul_piLeftCLM (h g : FreeGroup (Fin 2))
    (T : lp (fun _ : WithZero I ↦ ℂ) 2 →L[ℂ] lp (fun _ : WithZero I ↦ ℂ) 2) :
    lambdaCLM h * piLeftCLM g T = piLeftCLM (h * g) T * lambdaCLM h := by
  ext ξ p
  have hslice : lpFiberSlice (Equiv.refl (CrossIdx I)) (lambdaCLM h ξ) p.1 =
      bernoulliShiftCLM h (lpFiberSlice (Equiv.refl (CrossIdx I)) ξ (h⁻¹ * p.1)) := by
    ext f; rfl
  change lambdaCLM h (piLeftCLM g T ξ) p = piLeftCLM (h * g) T (lambdaCLM h ξ) p
  rw [lambdaCLM_apply, piLeftCLM_apply, piLeftCLM_apply, hslice]
  exact congrArg (fun op ↦ op (lpFiberSlice (Equiv.refl (CrossIdx I)) ξ (h⁻¹ * p.1)) p.2)
    (bernoulliShiftCLM_conj_coordActionCLM h g T)

private lemma commute_piLeftCLM_rhoCLM (g h : FreeGroup (Fin 2))
    (T : lp (fun _ : WithZero I ↦ ℂ) 2 →L[ℂ] lp (fun _ : WithZero I ↦ ℂ) 2) :
    piLeftCLM g T * rhoCLM h = rhoCLM h * piLeftCLM g T := by
  ext ξ p
  have hslice : lpFiberSlice (Equiv.refl (CrossIdx I)) (rhoCLM h ξ) p.1 =
      lpFiberSlice (Equiv.refl (CrossIdx I)) ξ (p.1 * h) := by
    ext f; exact rhoCLM_apply h ξ (p.1, f)
  change piLeftCLM g T (rhoCLM h ξ) p = rhoCLM h (piLeftCLM g T ξ) p
  rw [piLeftCLM_apply, rhoCLM_apply, piLeftCLM_apply, hslice]

private lemma commute_lambdaCLM_rhoCLM (h k : FreeGroup (Fin 2)) :
    lambdaCLM (I := I) h * rhoCLM k = rhoCLM k * lambdaCLM h := by
  ext ξ p
  change lambdaCLM h (rhoCLM k ξ) p = rhoCLM k (lambdaCLM h ξ) p
  rw [lambdaCLM_apply, rhoCLM_apply, rhoCLM_apply, lambdaCLM_apply, mul_assoc]

private lemma commute_piLeftCLM_piRightCLM (g₁ g₂ : FreeGroup (Fin 2))
    {T S : lp (fun _ : WithZero I ↦ ℂ) 2 →L[ℂ] lp (fun _ : WithZero I ↦ ℂ) 2}
    (hTS : T * S = S * T) :
    piLeftCLM g₁ T * piRightCLM g₂ S = piRightCLM g₂ S * piLeftCLM g₁ T := by
  ext ξ p
  change piLeftCLM g₁ T (piRightCLM g₂ S ξ) p = piRightCLM g₂ S (piLeftCLM g₁ T ξ) p
  rw [piLeftCLM_apply, piRightCLM_apply, lpFiberSlice_piRightCLM, lpFiberSlice_piLeftCLM]
  have hcomm : coordActionCLM g₁ T * coordActionCLM (p.1 * g₂) S =
      coordActionCLM (p.1 * g₂) S * coordActionCLM g₁ T := by
    by_cases h : g₁ = p.1 * g₂
    · rw [← h, ← coordActionCLM_mul, ← coordActionCLM_mul, hTS]
    · exact commute_coordActionCLM_of_ne h T S
  exact congrArg (fun op ↦ op (lpFiberSlice (Equiv.refl (CrossIdx I)) ξ p.1) p.2) hcomm

private lemma commute_lambdaCLM_piRightCLM (h g : FreeGroup (Fin 2))
    (S : lp (fun _ : WithZero I ↦ ℂ) 2 →L[ℂ] lp (fun _ : WithZero I ↦ ℂ) 2) :
    lambdaCLM h * piRightCLM g S = piRightCLM g S * lambdaCLM h := by
  ext ξ p
  have hslice : lpFiberSlice (Equiv.refl (CrossIdx I)) (lambdaCLM h ξ) p.1 =
      bernoulliShiftCLM h (lpFiberSlice (Equiv.refl (CrossIdx I)) ξ (h⁻¹ * p.1)) := by
    ext f; rfl
  have hmul : h * (h⁻¹ * p.1 * g) = p.1 * g := by group
  change lambdaCLM h (piRightCLM g S ξ) p = piRightCLM g S (lambdaCLM h ξ) p
  rw [lambdaCLM_apply, piRightCLM_apply, piRightCLM_apply, hslice]
  have hconj := congrArg (fun op ↦ op (lpFiberSlice (Equiv.refl (CrossIdx I)) ξ (h⁻¹ * p.1)) p.2)
    (bernoulliShiftCLM_conj_coordActionCLM h (h⁻¹ * p.1 * g) S)
  rw [hmul] at hconj
  exact hconj

/-- Generating set of the Bernoulli shift crossed product `(⨂_{g ∈ 𝔽₂} A) ⋊ 𝔽₂`. -/
@[expose] def bernoulliGen
    (A : VonNeumannAlgebra (lp (fun _ : WithZero I ↦ ℂ) 2)) :
    Set (CrossH I →L[ℂ] CrossH I) :=
  {T | (∃ (g : FreeGroup (Fin 2)) (a : A), T = piLeftCLM g a.1) ∨
    (∃ h : FreeGroup (Fin 2), T = lambdaCLM h)}

open scoped Pointwise in
private lemma star_bernoulliGen_subset
    (A : VonNeumannAlgebra (lp (fun _ : WithZero I ↦ ℂ) 2)) :
    star (bernoulliGen A) ⊆ bernoulliGen A := by
  rintro T hT
  rcases Set.mem_star.mp hT with ⟨g, a, hEq⟩ | ⟨h, hEq⟩
  · refine Or.inl ⟨g, ⟨star a.1, star_mem a.2⟩, ?_⟩
    rw [piLeftCLM_star, ← hEq, star_star]
  · refine Or.inr ⟨h⁻¹, ?_⟩
    rw [← lambdaCLM_star, ← hEq, star_star]

/-- The Bernoulli shift crossed product von Neumann algebra `(⨂_{g ∈ 𝔽₂} A) ⋊ 𝔽₂`. -/
def bernoulliFactor
    (A : VonNeumannAlgebra (lp (fun _ : WithZero I ↦ ℂ) 2)) :
    VonNeumannAlgebra (CrossH I) :=
  VonNeumannAlgebra.adjoin (bernoulliGen A)

/-- `bernoulliFactor A` is the von Neumann algebra generated by `bernoulliGen A`. -/
lemma bernoulliFactor_eq_adjoin
    (A : VonNeumannAlgebra (lp (fun _ : WithZero I ↦ ℂ) 2)) :
    bernoulliFactor A = VonNeumannAlgebra.adjoin (bernoulliGen A) := by rfl

/-- Every site operator `piLeftCLM g a` with `a ∈ A` belongs to `bernoulliFactor A`. -/
lemma piLeftCLM_mem_bernoulliFactor
    (A : VonNeumannAlgebra (lp (fun _ : WithZero I ↦ ℂ) 2))
    (g : FreeGroup (Fin 2)) {a : lp (fun _ : WithZero I ↦ ℂ) 2 →L[ℂ] lp (fun _ : WithZero I ↦ ℂ) 2}
    (ha : a ∈ A) : piLeftCLM g a ∈ bernoulliFactor A :=
  VonNeumannAlgebra.subset_adjoin (bernoulliGen A) (Or.inl ⟨g, ⟨a, ha⟩, rfl⟩)

/-- Every left shift unitary `lambdaCLM h` belongs to `bernoulliFactor A`. -/
lemma lambdaCLM_mem_bernoulliFactor
    (A : VonNeumannAlgebra (lp (fun _ : WithZero I ↦ ℂ) 2)) (h : FreeGroup (Fin 2)) :
    lambdaCLM h ∈ bernoulliFactor A :=
  VonNeumannAlgebra.subset_adjoin (bernoulliGen A) (Or.inr ⟨h, rfl⟩)

private lemma mem_bernoulliFactor_commutant_of_commute
    (A : VonNeumannAlgebra (lp (fun _ : WithZero I ↦ ℂ) 2)) {R : CrossH I →L[ℂ] CrossH I}
    (hR : ∀ T ∈ bernoulliGen A, T * R = R * T) :
    R ∈ (bernoulliFactor A).commutant := by
  rw [← SetLike.mem_coe, bernoulliFactor, VonNeumannAlgebra.coe_commutant_adjoin,
    Set.union_eq_left.mpr (star_bernoulliGen_subset A)]
  exact hR

private lemma rhoCLM_mem_bernoulliFactor_commutant
    (A : VonNeumannAlgebra (lp (fun _ : WithZero I ↦ ℂ) 2)) (h : FreeGroup (Fin 2)) :
    rhoCLM h ∈ (bernoulliFactor A).commutant := by
  refine mem_bernoulliFactor_commutant_of_commute A ?_
  rintro T (⟨g, a, rfl⟩ | ⟨k, rfl⟩)
  · exact commute_piLeftCLM_rhoCLM g h a.1
  · exact commute_lambdaCLM_rhoCLM k h

private lemma piRightCLM_mem_bernoulliFactor_commutant
    (A : VonNeumannAlgebra (lp (fun _ : WithZero I ↦ ℂ) 2)) (g : FreeGroup (Fin 2))
    {S : lp (fun _ : WithZero I ↦ ℂ) 2 →L[ℂ] lp (fun _ : WithZero I ↦ ℂ) 2}
    (hS : S ∈ A.commutant) : piRightCLM g S ∈ (bernoulliFactor A).commutant := by
  refine mem_bernoulliFactor_commutant_of_commute A ?_
  rintro T (⟨g₁, a, rfl⟩ | ⟨k, rfl⟩)
  · exact commute_piLeftCLM_piRightCLM g₁ g (VonNeumannAlgebra.mem_commutant_iff.mp hS a.1 a.2)
  · exact commute_lambdaCLM_piRightCLM k g S

/-- Action of `piRightCLM g S` on `δ_{(1, f)}` when `f g = 0`: distance to `δ_{(1, update f g a)}`
equals `‖S δ₀ - δ_a‖`. -/
private lemma norm_piRightCLM_single_sub [DecidableEq I] (g : FreeGroup (Fin 2))
    (S : lp (fun _ : WithZero I ↦ ℂ) 2 →L[ℂ] lp (fun _ : WithZero I ↦ ℂ) 2)
    (f : BernoulliIdx I) (hfg : f g = 0) (a : WithZero I) :
    ‖piRightCLM g S (lp.single (E := fun _ : CrossIdx I ↦ ℂ) 2 (1, f) 1) -
      lp.single (E := fun _ : CrossIdx I ↦ ℂ) 2 (1, Finsupp.update f g a) 1‖ =
      ‖S (lp.single (E := fun _ : WithZero I ↦ ℂ) 2 (0 : WithZero I) 1) -
        lp.single (E := fun _ : WithZero I ↦ ℂ) 2 a 1‖ := by
  classical
  set lhs : CrossH I :=
    piRightCLM g S (lp.single (E := fun _ : CrossIdx I ↦ ℂ) 2 (1, f) 1) -
      lp.single (E := fun _ : CrossIdx I ↦ ℂ) 2 (1, Finsupp.update f g a) 1
  set rhs : lp (fun _ : WithZero I ↦ ℂ) 2 :=
    S (lp.single (E := fun _ : WithZero I ↦ ℂ) 2 (0 : WithZero I) 1) -
      lp.single (E := fun _ : WithZero I ↦ ℂ) 2 a 1
  have hcoord (p : CrossIdx I) :
      lhs p = if p.1 = 1 ∧ Finsupp.erase g p.2 = f then rhs (p.2 g) else 0 := by
    have hact : piRightCLM g S (lp.single (E := fun _ : CrossIdx I ↦ ℂ) 2 (1, f) 1) p =
        if p.1 = 1 ∧ Finsupp.erase g p.2 = f then
          S (lp.single (E := fun _ : WithZero I ↦ ℂ) 2 (0 : WithZero I) 1) (p.2 g)
        else 0 := by
      rw [piRightCLM_apply]
      by_cases hp1 : p.1 = 1
      · rw [hp1, one_mul]
        have hslice : lpFiberSlice (Equiv.refl (CrossIdx I))
            (lp.single (E := fun _ : CrossIdx I ↦ ℂ) 2 (1, f) 1) 1 =
            lp.single (E := fun _ : BernoulliIdx I ↦ ℂ) 2 f 1 := by
          ext u; simp [lpFiberSlice_apply, lp.single_apply, Pi.single_apply]
        rw [hslice]
        have hf' : f = (bernoulliSplitEquiv g).symm ⟨⟨f, hfg⟩, 0⟩ := by
          ext z; by_cases hz : z = g <;> simp [bernoulliSplitEquiv, hz, hfg]
        conv_lhs => rw [hf']
        have h1 := lpFiberActionCLM_single (bernoulliSplitEquiv g) (fun _ ↦ S) (norm_nonneg S)
          (fun _ ↦ le_rfl) ⟨f, hfg⟩ 0 p.2
        simpa [coordActionCLM, bernoulliSplitEquiv, Subtype.ext_iff, hp1] using h1
      · have hslice : lpFiberSlice (Equiv.refl (CrossIdx I))
            (lp.single (E := fun _ : CrossIdx I ↦ ℂ) 2 (1, f) 1) p.1 = 0 := by
          ext u; simp [lpFiberSlice_apply, lp.single_apply, hp1]
        rw [hslice, map_zero]; simp [hp1]
    have hsingle_eq :
        lp.single (E := fun _ : CrossIdx I ↦ ℂ) 2 (1, Finsupp.update f g a) (1 : ℂ) p =
          if p.1 = 1 ∧ Finsupp.erase g p.2 = f then
            lp.single (E := fun _ : WithZero I ↦ ℂ) 2 a (1 : ℂ) (p.2 g)
          else 0 := by
      rw [lp.single_apply, Pi.single_apply]
      have hiff : p = (1, Finsupp.update f g a) ↔
          (p.1 = 1 ∧ Finsupp.erase g p.2 = f) ∧ p.2 g = a := by
        constructor
        · rintro rfl
          refine ⟨⟨rfl, ?_⟩, by simp⟩
          ext z; by_cases hz : z = g <;> simp [hz, hfg]
        · rintro ⟨⟨h1, h2⟩, h3⟩
          ext
          · exact h1
          · rename_i z
            by_cases hz : z = g
            · subst hz; simp [h3]
            · have := DFunLike.congr_fun h2 z
              simpa [Finsupp.erase_ne hz, hz] using this
      by_cases hcond : p.1 = 1 ∧ Finsupp.erase g p.2 = f
      · simp only [hcond, lp.single_apply, Pi.single_apply]
        by_cases ha : p.2 g = a
        · have hp_eq : p = (1, Finsupp.update f g a) := hiff.mpr ⟨hcond, ha⟩
          simp [hp_eq]
        · have hp_ne : p ≠ (1, Finsupp.update f g a) := fun h ↦ ha (hiff.mp h).2
          simp [hp_ne, ha]
      · have hp_ne : p ≠ (1, Finsupp.update f g a) := fun h ↦ hcond (hiff.mp h).1
        simp [hcond, hp_ne]
    change piRightCLM g S (lp.single (E := fun _ : CrossIdx I ↦ ℂ) 2 (1, f) 1) p -
      lp.single (E := fun _ : CrossIdx I ↦ ℂ) 2 (1, Finsupp.update f g a) 1 p = _
    rw [hact, hsingle_eq]
    split_ifs <;> simp [rhs]
  have hsq : ‖lhs‖ ^ 2 = ‖rhs‖ ^ 2 := by
    rw [lp_norm_sq_eq_tsum, lp_norm_sq_eq_tsum]
    let ι : WithZero I → CrossIdx I := fun b ↦ (1, Finsupp.update f g b)
    have hι_inj : Function.Injective ι := fun b₁ b₂ h ↦ by
      have h2 := congrArg (fun p : CrossIdx I ↦ p.2 g) h
      simpa [ι] using h2
    have hzero : ∀ p : CrossIdx I, p ∉ Set.range ι → ‖lhs p‖ ^ 2 = 0 := by
      intro p hp
      rw [hcoord]
      split_ifs with hcond
      · exfalso; apply hp; refine ⟨p.2 g, ?_⟩
        ext
        · exact hcond.1.symm
        · rename_i z
          by_cases hz : z = g
          · subst hz; simp [ι]
          · have := DFunLike.congr_fun hcond.2 z
            simpa [ι, Finsupp.erase_ne hz, hz] using this.symm
      · simp
    refine tsum_eq_tsum_of_ne_zero_bij (i := fun b ↦ ι b.1)
      (fun _ _ h ↦ Subtype.ext (hι_inj h))
      (fun p hp ↦ ?_) (fun b ↦ ?_)
    · have hmem : p ∈ Set.range ι := by
        by_contra hnot
        exact hp (hzero p hnot)
      obtain ⟨b, rfl⟩ := hmem
      have hcond : (ι b).1 = 1 ∧ Finsupp.erase g (ι b).2 = f :=
        ⟨rfl, by ext z; by_cases hz : z = g <;> simp [ι, hz, hfg]⟩
      have hb : b ∈ Function.support (fun x : WithZero I ↦ ‖rhs x‖ ^ 2) := by
        rw [Function.mem_support] at hp ⊢
        simpa [hcoord, hcond, ι] using hp
      exact ⟨⟨b, hb⟩, rfl⟩
    · have hcond : (ι b.1).1 = 1 ∧ Finsupp.erase g (ι b.1).2 = f :=
        ⟨rfl, by ext z; by_cases hz : z = g <;> simp [ι, hz, hfg]⟩
      simp [hcoord, hcond, ι]
  nlinarith [norm_nonneg lhs, norm_nonneg rhs]

/-- If `δ₀` is cyclic for `A'`, then `crossVacuum I` is cyclic for `(bernoulliFactor A)'` and hence
separating for `bernoulliFactor A`. -/
lemma isSeparatingVector_crossVacuum [DecidableEq I]
    (A : VonNeumannAlgebra (lp (fun _ : WithZero I ↦ ℂ) 2))
    (hcyc : A.commutant.IsCyclicVector (lp.single (E := fun _ : WithZero I ↦ ℂ) 2 0 1)) :
    (bernoulliFactor A).IsSeparatingVector (crossVacuum I) := by
  classical
  rw [VonNeumannAlgebra.isSeparatingVector_iff_isCyclicVector_commutant]
  set M := (bernoulliFactor A).commutant
  set K := M.cyclicSubspace (crossVacuum I)
  have hinv : ∀ R ∈ M, ∀ v ∈ K, R v ∈ K := by
    intro R hR v hv
    change v ∈ (M.cyclicSubspace (crossVacuum I) : Set (CrossH I)) at hv
    change R v ∈ (M.cyclicSubspace (crossVacuum I) : Set (CrossH I))
    rw [VonNeumannAlgebra.coe_cyclicSubspace] at hv ⊢
    have hcont : Continuous (fun w : CrossH I ↦ R w) := R.continuous
    have hmap : R '' {w | ∃ T ∈ M, T (crossVacuum I) = w} ⊆
        {w | ∃ T ∈ M, T (crossVacuum I) = w} := by
      rintro _ ⟨_, ⟨T, hT, rfl⟩, rfl⟩
      exact ⟨R * T, mul_mem hR hT, rfl⟩
    exact (closure_minimal (hmap.trans subset_closure) isClosed_closure)
      (image_closure_subset_closure_image hcont ⟨v, hv, rfl⟩)
  have hsingle_one : ∀ (n : ℕ) (f : BernoulliIdx I), f.support.card = n →
      lp.single (E := fun _ : CrossIdx I ↦ ℂ) 2 (1, f) 1 ∈ K := by
    intro n
    induction n with
    | zero =>
      intro f hf
      have hf0 : f = 0 := Finsupp.support_eq_empty.mp (Finset.card_eq_zero.mp hf)
      subst hf0
      refine subset_closure ⟨1, one_mem M, ?_⟩
      ext p; simp [crossVacuum, lp.single_apply, Pi.single_apply]
    | succ n ih =>
      intro f hf
      have hne : f.support.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨g, hg⟩ := hne
      set f' := Finsupp.erase g f
      have hf'_card : f'.support.card = n := by
        have : f'.support = f.support.erase g := Finsupp.support_erase
        rw [this, Finset.card_erase_of_mem hg, hf]; simp
      have hf'_mem : lp.single (E := fun _ : CrossIdx I ↦ ℂ) 2 (1, f') 1 ∈ K := ih f' hf'_card
      have hf_eq : Finsupp.update f' g (f g) = f := by
        ext z; by_cases hz : z = g <;> simp [f', hz]
      rw [← hf_eq]
      change lp.single (E := fun _ : CrossIdx I ↦ ℂ) 2 (1, Finsupp.update f' g (f g)) 1 ∈
        (M.cyclicSubspace (crossVacuum I) : Set (CrossH I))
      rw [VonNeumannAlgebra.coe_cyclicSubspace, Metric.mem_closure_iff]
      intro ε hε
      have hmem_cyc : lp.single (E := fun _ : WithZero I ↦ ℂ) 2 (f g) 1 ∈
          (A.commutant.cyclicSubspace (lp.single (E := fun _ : WithZero I ↦ ℂ) 2 0 1) :
            Set (lp (fun _ : WithZero I ↦ ℂ) 2)) := by
        rw [hcyc]; trivial
      rw [VonNeumannAlgebra.coe_cyclicSubspace, Metric.mem_closure_iff] at hmem_cyc
      obtain ⟨_, ⟨S, hS, rfl⟩, hSdist⟩ := hmem_cyc ε hε
      have hR_mem : piRightCLM g S ∈ M := piRightCLM_mem_bernoulliFactor_commutant A g hS
      have hv_mem : piRightCLM g S (lp.single (E := fun _ : CrossIdx I ↦ ℂ) 2 (1, f') 1) ∈
          (M.cyclicSubspace (crossVacuum I) : Set (CrossH I)) :=
        hinv _ hR_mem _ hf'_mem
      rw [VonNeumannAlgebra.coe_cyclicSubspace, Metric.mem_closure_iff] at hv_mem
      have hdist_eq :
          dist (lp.single (E := fun _ : CrossIdx I ↦ ℂ) 2 (1, Finsupp.update f' g (f g)) 1)
            (piRightCLM g S (lp.single (E := fun _ : CrossIdx I ↦ ℂ) 2 (1, f') 1)) =
          dist (lp.single (E := fun _ : WithZero I ↦ ℂ) 2 (f g) 1)
            (S (lp.single (E := fun _ : WithZero I ↦ ℂ) 2 0 1)) := by
        rw [dist_comm, dist_eq_norm, dist_comm, dist_eq_norm]
        exact norm_piRightCLM_single_sub g S f' Finsupp.erase_same (f g)
      set δ := ε - dist (lp.single (E := fun _ : WithZero I ↦ ℂ) 2 (f g) 1)
        (S (lp.single (E := fun _ : WithZero I ↦ ℂ) 2 0 1))
      have hδ : 0 < δ := sub_pos.mpr hSdist
      obtain ⟨w, hw, hwdist⟩ := hv_mem δ hδ
      refine ⟨w, hw, ?_⟩
      calc dist (lp.single (E := fun _ : CrossIdx I ↦ ℂ) 2 (1, Finsupp.update f' g (f g)) 1) w
          ≤ dist (lp.single (E := fun _ : CrossIdx I ↦ ℂ) 2 (1, Finsupp.update f' g (f g)) 1)
              (piRightCLM g S (lp.single (E := fun _ : CrossIdx I ↦ ℂ) 2 (1, f') 1)) +
            dist (piRightCLM g S (lp.single (E := fun _ : CrossIdx I ↦ ℂ) 2 (1, f') 1)) w :=
            dist_triangle _ _ _
        _ < dist (lp.single (E := fun _ : WithZero I ↦ ℂ) 2 (f g) 1)
              (S (lp.single (E := fun _ : WithZero I ↦ ℂ) 2 0 1)) + δ := by
            rw [hdist_eq]; linarith
        _ = ε := by ring
  have hsingle_all (p : CrossIdx I) : lp.single (E := fun _ : CrossIdx I ↦ ℂ) 2 p 1 ∈ K := by
    have h1 : lp.single (E := fun _ : CrossIdx I ↦ ℂ) 2 (1, p.2) 1 ∈ K :=
      hsingle_one p.2.support.card p.2 rfl
    have h2 := hinv (rhoCLM p.1⁻¹) (rhoCLM_mem_bernoulliFactor_commutant A p.1⁻¹) _ h1
    have hrho : rhoCLM p.1⁻¹ (lp.single (E := fun _ : CrossIdx I ↦ ℂ) 2 (1, p.2) 1) =
        lp.single (E := fun _ : CrossIdx I ↦ ℂ) 2 p 1 := by
      have h := lpPermCLM_single
        (Equiv.prodCongr (Equiv.mulRight p.1⁻¹⁻¹) (Equiv.refl (BernoulliIdx I))) (1, p.2)
      simpa [rhoCLM] using h
    rwa [hrho] at h2
  rw [VonNeumannAlgebra.isCyclicVector_iff]
  let S := Submodule.span ℂ
      (Set.range fun p : CrossIdx I ↦ lp.single (E := fun _ : CrossIdx I ↦ ℂ) 2 p 1)
  have hspan : S ≤ K := by
    rw [Submodule.span_le]; rintro _ ⟨p, rfl⟩; exact hsingle_all p
  have hcl := Submodule.topologicalClosure_mono hspan
  have htop : S.topologicalClosure = ⊤ :=
    Submodule.dense_iff_topologicalClosure_eq_top.mp (lp_dense_span_single (CrossIdx I))
  have hKclosed : IsClosed (K : Set (CrossH I)) := by
    change IsClosed (M.cyclicSubspace (crossVacuum I) : Set (CrossH I))
    rw [VonNeumannAlgebra.coe_cyclicSubspace]
    exact isClosed_closure
  rw [htop, hKclosed.submodule_topologicalClosure_eq] at hcl
  exact top_unique hcl

/-- ICC property of the free group `𝔽₂` on two generators. -/
private lemma freeGroupTwo_infinite_conjugacy {g : FreeGroup (Fin 2)} (hg : g ≠ 1) :
    Set.Infinite {k * g * k⁻¹ | k : FreeGroup (Fin 2)} := by
  have hpow_ne (c : Fin 2) {k : ℤ} (hk : k ≠ 0) : FreeGroup.of c ^ k ≠ 1 := by
    intro h
    have hlift := congrArg (FreeGroup.lift fun _ : Fin 2 ↦ Multiplicative.ofAdd (1 : ℤ)) h
    simp only [map_zpow, FreeGroup.lift_apply_of, map_one] at hlift
    rw [show Multiplicative.ofAdd (1 : ℤ) ^ k = Multiplicative.ofAdd k by
      rw [← ofAdd_zsmul]; simp] at hlift
    exact hk (Multiplicative.ofAdd.injective hlift)
  have hnc : ∃ c : Fin 2, ¬ Commute g (FreeGroup.of c) := by
    by_contra hall; push Not at hall
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp (FreeGroup.mem_zpowers_of_of_commute (hall 0))
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp (FreeGroup.mem_zpowers_of_of_commute (hall 1))
    have hm0 : m = 0 := (FreeGroup.eq_of_of_zpow_eq_of_zpow (by decide : (0 : Fin 2) ≠ 1)
      (hm.trans hn.symm)).1
    exact hg (by simpa [hm0] using hm.symm)
  obtain ⟨c, hc⟩ := hnc
  let φ : ℤ → FreeGroup (Fin 2) := fun k ↦ FreeGroup.of c ^ k * g * (FreeGroup.of c ^ k)⁻¹
  have hφ_inj : Function.Injective φ := fun m n hmn ↦ by
    by_contra hne
    have hcomm_pow : Commute g (FreeGroup.of c ^ (m - n)) := by
      have h1 : FreeGroup.of c ^ m * g = FreeGroup.of c ^ n * g * (FreeGroup.of c ^ n)⁻¹ *
          FreeGroup.of c ^ m := by
        simpa [φ, mul_assoc] using congrArg (· * FreeGroup.of c ^ m) hmn
      have h2 : FreeGroup.of c ^ (m - n) * g = g * FreeGroup.of c ^ (m - n) := by
        calc FreeGroup.of c ^ (m - n) * g
            = (FreeGroup.of c ^ n)⁻¹ * (FreeGroup.of c ^ m * g) := by
                rw [sub_eq_neg_add, zpow_add, zpow_neg, mul_assoc]
          _ = (FreeGroup.of c ^ n)⁻¹ *
                (FreeGroup.of c ^ n * g * (FreeGroup.of c ^ n)⁻¹ * FreeGroup.of c ^ m) := by
                rw [h1]
          _ = g * ((FreeGroup.of c ^ n)⁻¹ * FreeGroup.of c ^ m) := by group
          _ = g * FreeGroup.of c ^ (m - n) := by rw [sub_eq_neg_add, zpow_add, zpow_neg]
      exact h2.symm
    exact hc (IsFreeGroup.commute_of_commute (hpow_ne c (sub_ne_zero.mpr hne)) hcomm_pow
      (Commute.zpow_left rfl _))
  exact (Set.infinite_range_of_injective hφ_inj).mono (by rintro _ ⟨k, rfl⟩; exact ⟨_, rfl⟩)

/-- Every non-vacuum basis index `(g, f) ≠ (1, 0)` has an infinite orbit under the diagonal
conjugation/shift action `k ↦ (k * g * k⁻¹, shift_k f)`. -/
private lemma infinite_diag_orbit {p : CrossIdx I} (hp : p ≠ (1, 0)) :
    Set.Infinite {(k * p.1 * k⁻¹, bernoulliShiftEquiv k p.2) | k : FreeGroup (Fin 2)} := by
  by_cases hg : p.1 ≠ 1
  · have hinf := freeGroupTwo_infinite_conjugacy hg
    refine Set.Infinite.of_image Prod.fst ?_
    refine hinf.mono ?_
    rintro _ ⟨k, rfl⟩
    exact ⟨(k * p.1 * k⁻¹, bernoulliShiftEquiv k p.2), ⟨k, rfl⟩, rfl⟩
  · push Not at hg
    have hf : p.2 ≠ 0 := fun h ↦ hp (Prod.ext hg h)
    obtain ⟨g₀, hg₀⟩ : ∃ g₀, p.2 g₀ ≠ 0 := by
      by_contra hall; push Not at hall; exact hf (Finsupp.ext hall)
    have hinf_grp : Infinite (FreeGroup (Fin 2)) :=
      Infinite.of_injective (fun k : ℤ ↦ FreeGroup.of (0 : Fin 2) ^ k) fun m n hmn ↦ by
        have hlift := congrArg (FreeGroup.lift fun _ : Fin 2 ↦ Multiplicative.ofAdd (1 : ℤ)) hmn
        simp only [map_zpow, FreeGroup.lift_apply_of] at hlift
        rw [show Multiplicative.ofAdd (1 : ℤ) ^ m = Multiplicative.ofAdd m by
            rw [← ofAdd_zsmul]; simp,
          show Multiplicative.ofAdd (1 : ℤ) ^ n = Multiplicative.ofAdd n by
            rw [← ofAdd_zsmul]; simp] at hlift
        exact Multiplicative.ofAdd.injective hlift
    by_contra hfin
    rw [Set.not_infinite] at hfin
    have hfin_supp : (⋃ q ∈ {(k * p.1 * k⁻¹, bernoulliShiftEquiv k p.2) | k : FreeGroup (Fin 2)},
        (q.2.support : Set (FreeGroup (Fin 2)))).Finite :=
      hfin.biUnion fun q _ ↦ q.2.support.finite_toSet
    have huniv : Set.univ ⊆ ⋃ q ∈ {(k * p.1 * k⁻¹, bernoulliShiftEquiv k p.2) |
        k : FreeGroup (Fin 2)}, (q.2.support : Set (FreeGroup (Fin 2))) := by
      intro x _
      refine Set.mem_biUnion (x := ((x * g₀⁻¹) * p.1 * (x * g₀⁻¹)⁻¹,
        bernoulliShiftEquiv (x * g₀⁻¹) p.2)) ⟨x * g₀⁻¹, rfl⟩ ?_
      rw [Finset.mem_coe, Finsupp.mem_support_iff, bernoulliShiftEquiv_apply]
      have hmul : (x * g₀⁻¹)⁻¹ * x = g₀ := by group
      rw [hmul]; exact hg₀
    exact Set.infinite_univ (hfin_supp.subset huniv)

/-- Whenever `δ₀` is cyclic for `A'`, the Bernoulli crossed product `bernoulliFactor A` is a
factor. -/
theorem isFactor_bernoulliFactor [DecidableEq I]
    (A : VonNeumannAlgebra (lp (fun _ : WithZero I ↦ ℂ) 2))
    (hcyc : A.commutant.IsCyclicVector (lp.single (E := fun _ : WithZero I ↦ ℂ) 2 0 1)) :
    (bernoulliFactor A).IsFactor := by
  classical
  have hsep := isSeparatingVector_crossVacuum A hcyc
  rw [VonNeumannAlgebra.isFactor_iff, eq_bot_iff]
  intro z hz
  rw [VonNeumannAlgebra.mem_center_iff] at hz
  have hW (k : FreeGroup (Fin 2)) :
      ((lambdaCLM (I := I) k) * (rhoCLM (I := I) k)) (z (crossVacuum I)) = z (crossVacuum I) := by
    have hcomm_l : lambdaCLM (I := I) k * z = z * lambdaCLM (I := I) k :=
      VonNeumannAlgebra.mem_commutant_iff.mp hz.2 (lambdaCLM k)
        (lambdaCLM_mem_bernoulliFactor A k)
    have hcomm_r : rhoCLM (I := I) k * z = z * rhoCLM (I := I) k :=
      (VonNeumannAlgebra.mem_commutant_iff.mp (rhoCLM_mem_bernoulliFactor_commutant A k)
        z hz.1).symm
    have hfix : ((lambdaCLM (I := I) k) * (rhoCLM (I := I) k)) (crossVacuum I) =
        crossVacuum I := by
      ext p
      change lambdaCLM k (rhoCLM k (crossVacuum I)) p = crossVacuum I p
      rw [lambdaCLM_apply, rhoCLM_apply]
      simp only [crossVacuum, lp.single_apply, Pi.single_apply]
      have hiff : (k⁻¹ * p.1 * k, bernoulliShiftEquiv k⁻¹ p.2) = (1, 0) ↔ p = (1, 0) := by
        constructor
        · intro h
          have h1 : k⁻¹ * p.1 * k = 1 := congrArg Prod.fst h
          have h2 : bernoulliShiftEquiv k⁻¹ p.2 = 0 := congrArg Prod.snd h
          refine Prod.ext ?_ ?_
          · calc p.1 = k * (k⁻¹ * p.1 * k) * k⁻¹ := by group
              _ = k * 1 * k⁻¹ := by rw [h1]
              _ = 1 := by group
          · calc p.2 = bernoulliShiftEquiv k (bernoulliShiftEquiv k⁻¹ p.2) := by
                  rw [← bernoulliShiftEquiv_mul, mul_inv_cancel, bernoulliShiftEquiv_one]
              _ = bernoulliShiftEquiv k 0 := by rw [h2]
              _ = 0 := bernoulliShiftEquiv_zero k
        · rintro rfl; simp [bernoulliShiftEquiv_zero]
      split_ifs <;> first | rfl | exact absurd (hiff.mp ‹_›) ‹_› | exact absurd (hiff.mpr ‹_›) ‹_›
    calc ((lambdaCLM (I := I) k) * (rhoCLM (I := I) k)) (z (crossVacuum I))
        = (lambdaCLM (I := I) k * (rhoCLM (I := I) k * z)) (crossVacuum I) := rfl
      _ = (lambdaCLM (I := I) k * (z * rhoCLM (I := I) k)) (crossVacuum I) := by rw [hcomm_r]
      _ = ((lambdaCLM (I := I) k * z) * rhoCLM (I := I) k) (crossVacuum I) := by rw [mul_assoc]
      _ = ((z * lambdaCLM (I := I) k) * rhoCLM (I := I) k) (crossVacuum I) := by rw [hcomm_l]
      _ = z (((lambdaCLM (I := I) k) * (rhoCLM (I := I) k)) (crossVacuum I)) := by
          rw [mul_assoc]; rfl
      _ = z (crossVacuum I) := by rw [hfix]
  have hzero : ∀ p : CrossIdx I, p ≠ (1, 0) → z (crossVacuum I) p = 0 := by
    intro p hp
    by_contra hne
    have hconst (k : FreeGroup (Fin 2)) :
        z (crossVacuum I) (k * p.1 * k⁻¹, bernoulliShiftEquiv k p.2) = z (crossVacuum I) p := by
      have hk := congrArg (fun ξ : CrossH I ↦ ξ (k * p.1 * k⁻¹, bernoulliShiftEquiv k p.2)) (hW k)
      change lambdaCLM k (rhoCLM k (z (crossVacuum I)))
        (k * p.1 * k⁻¹, bernoulliShiftEquiv k p.2) = _ at hk
      rw [lambdaCLM_apply, rhoCLM_apply] at hk
      have h1 : k⁻¹ * (k * p.1 * k⁻¹) * k = p.1 := by group
      have h2 : bernoulliShiftEquiv k⁻¹ (bernoulliShiftEquiv k p.2) = p.2 := by
        rw [← bernoulliShiftEquiv_mul, inv_mul_cancel, bernoulliShiftEquiv_one]
      rw [h1, h2] at hk
      exact hk.symm
    have hsumm := lp_summable_norm_sq (z (crossVacuum I))
    have hfin :
        {q : CrossIdx I | ‖z (crossVacuum I) p‖ ^ 2 / 2 < ‖z (crossVacuum I) q‖ ^ 2}.Finite := by
      have htend := hsumm.tendsto_cofinite_zero
      have hpos : 0 < ‖z (crossVacuum I) p‖ ^ 2 / 2 := by positivity
      have hev := htend.eventually (Metric.ball_mem_nhds 0 hpos)
      rw [Filter.eventually_cofinite] at hev
      refine hev.subset fun q hq ↦ ?_
      have hq' : ‖z (crossVacuum I) p‖ ^ 2 / 2 < ‖z (crossVacuum I) q‖ ^ 2 := hq
      change ¬ ‖z (crossVacuum I) q‖ ^ 2 ∈ Metric.ball (0 : ℝ) (‖z (crossVacuum I) p‖ ^ 2 / 2)
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), not_lt]
      exact hq'.le
    refine infinite_diag_orbit hp (hfin.subset ?_)
    rintro _ ⟨k, rfl⟩
    simp only [Set.mem_ofPred_eq, hconst k]
    have hpos : 0 < ‖z (crossVacuum I) p‖ ^ 2 := by positivity
    linarith
  set c : ℂ := z (crossVacuum I) (1, 0)
  have hvec : (z - algebraMap ℂ (CrossH I →L[ℂ] CrossH I) c) (crossVacuum I) = 0 := by
    ext p
    change z (crossVacuum I) p - c * crossVacuum I p = 0
    by_cases hp : p = (1, 0)
    · subst hp; simp [c, crossVacuum]
    · rw [hzero p hp]; simp [crossVacuum, lp.single_apply, hp]
  have hsub_mem : z - algebraMap ℂ (CrossH I →L[ℂ] CrossH I) c ∈ bernoulliFactor A :=
    sub_mem hz.1 (algebraMap_mem _ c)
  have hzero_op : z - algebraMap ℂ (CrossH I →L[ℂ] CrossH I) c = 0 :=
    hsep hsub_mem hvec
  rw [VonNeumannAlgebra.mem_bot]
  exact ⟨c, (sub_eq_zero.mp hzero_op).symm⟩

/-- Coordinate formula for a finite commuting product of site operators `piLeftCLM g (T g)`
applied to `lambdaCLM h (crossVacuum I)`. -/
private lemma noncommProd_piLeftCLM_lambdaCLM_apply [DecidableEq I]
    (s : Finset (FreeGroup (Fin 2)))
    (T : FreeGroup (Fin 2) → (lp (fun _ : WithZero I ↦ ℂ) 2 →L[ℂ] lp (fun _ : WithZero I ↦ ℂ) 2))
    (h : FreeGroup (Fin 2)) (p : CrossIdx I) :
    (s.noncommProd (fun g ↦ piLeftCLM (I := I) g (T g))
      (fun g₁ _ g₂ _ hne ↦ commute_piLeftCLM_of_ne hne (T g₁) (T g₂)))
      (lambdaCLM h (crossVacuum I)) p =
      if p.1 = h ∧ p.2.support ⊆ s then
        ∏ g ∈ s, T g (lp.single (E := fun _ : WithZero I ↦ ℂ) 2 0 1) (p.2 g)
      else 0 := by
  classical
  induction s using Finset.induction_on generalizing p with
  | empty =>
    have h0 : (∅ : Finset (FreeGroup (Fin 2))).noncommProd (fun g ↦ piLeftCLM (I := I) g (T g))
        (fun g₁ _ g₂ _ hne ↦ commute_piLeftCLM_of_ne hne (T g₁) (T g₂)) = 1 :=
      Finset.noncommProd_empty _ _
    rw [h0, one_apply_eq_self, lambdaCLM_apply]
    simp only [Finset.subset_empty, Finsupp.support_eq_empty, Finset.prod_empty,
      crossVacuum, lp.single_apply, Pi.single_apply]
    have hiff : (h⁻¹ * p.1, bernoulliShiftEquiv h⁻¹ p.2) = (1, 0) ↔ p.1 = h ∧ p.2 = 0 := by
      constructor
      · intro hEq
        have h1 : h⁻¹ * p.1 = 1 := congrArg Prod.fst hEq
        have h2 : bernoulliShiftEquiv h⁻¹ p.2 = 0 := congrArg Prod.snd hEq
        refine ⟨by calc p.1 = h * (h⁻¹ * p.1) := by group
            _ = h * 1 := by rw [h1]
            _ = h := mul_one h, ?_⟩
        calc p.2 = bernoulliShiftEquiv h (bernoulliShiftEquiv h⁻¹ p.2) := by
              rw [← bernoulliShiftEquiv_mul, mul_inv_cancel, bernoulliShiftEquiv_one]
          _ = bernoulliShiftEquiv h 0 := by rw [h2]
          _ = 0 := bernoulliShiftEquiv_zero h
      · rintro ⟨h1, h2⟩; simp [h1, h2, bernoulliShiftEquiv_zero]
    split_ifs <;> first | rfl | exact absurd (hiff.mp ‹_›) ‹_› | exact absurd (hiff.mpr ‹_›) ‹_›
  | @insert g₀ s hg₀ ih =>
    have hins : (insert g₀ s).noncommProd (fun g ↦ piLeftCLM (I := I) g (T g))
        (fun g₁ _ g₂ _ hne ↦ commute_piLeftCLM_of_ne hne (T g₁) (T g₂)) =
        piLeftCLM (I := I) g₀ (T g₀) *
          s.noncommProd (fun g ↦ piLeftCLM (I := I) g (T g))
            (fun g₁ _ g₂ _ hne ↦ commute_piLeftCLM_of_ne hne (T g₁) (T g₂)) :=
      Finset.noncommProd_insert_of_notMem s g₀ _ _ hg₀
    rw [hins]
    change piLeftCLM g₀ (T g₀) ((s.noncommProd (fun g ↦ piLeftCLM (I := I) g (T g)) _)
      (lambdaCLM h (crossVacuum I))) p = _
    rw [piLeftCLM_apply]
    set ξ : CrossH I := (s.noncommProd (fun g ↦ piLeftCLM (I := I) g (T g))
      (fun g₁ _ g₂ _ hne ↦ commute_piLeftCLM_of_ne hne (T g₁) (T g₂)))
      (lambdaCLM h (crossVacuum I))
    have hsupp_iff : (Finsupp.erase g₀ p.2).support ⊆ s ↔ p.2.support ⊆ insert g₀ s := by
      rw [Finsupp.support_erase]
      constructor
      · intro hsub x hx
        by_cases hx0 : x = g₀
        · exact Finset.mem_insert.mpr (Or.inl hx0)
        · exact Finset.mem_insert.mpr (Or.inr (hsub (Finset.mem_erase.mpr ⟨hx0, hx⟩)))
      · intro hsub x hx
        rcases Finset.mem_insert.mp (hsub (Finset.mem_erase.mp hx).2) with rfl | hmem
        · exact absurd rfl (Finset.mem_erase.mp hx).1
        · exact hmem
    change (T g₀ (lpFiberSlice (bernoulliSplitEquiv g₀)
      (lpFiberSlice (Equiv.refl (CrossIdx I)) ξ p.1) ⟨Finsupp.erase g₀ p.2, Finsupp.erase_same⟩))
      (p.2 g₀) = _
    by_cases hcond : p.1 = h ∧ (Finsupp.erase g₀ p.2).support ⊆ s
    · have hcond' : p.1 = h ∧ p.2.support ⊆ insert g₀ s := ⟨hcond.1, hsupp_iff.mp hcond.2⟩
      have hslice : lpFiberSlice (bernoulliSplitEquiv g₀)
          (lpFiberSlice (Equiv.refl (CrossIdx I)) ξ p.1)
          ⟨Finsupp.erase g₀ p.2, Finsupp.erase_same⟩ =
          (∏ g ∈ s, T g (lp.single (E := fun _ : WithZero I ↦ ℂ) 2 0 1) (p.2 g)) •
            lp.single (E := fun _ : WithZero I ↦ ℂ) 2 0 1 := by
        ext u
        rw [lpFiberSlice_apply, lpFiberSlice_apply]
        change ξ (p.1, Finsupp.update (Finsupp.erase g₀ p.2) g₀ u) = _
        rw [ih]
        by_cases hu : u = 0
        · subst hu
          have hf0 : Finsupp.update (Finsupp.erase g₀ p.2) g₀ 0 = Finsupp.erase g₀ p.2 := by
            ext z; by_cases hz : z = g₀ <;> simp [hz]
          rw [hf0]
          split_ifs with h1
          · simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp.single_apply, Pi.single_apply,
              ↓reduceIte, mul_one]
            refine Finset.prod_congr rfl fun g hg ↦ ?_
            have hne : g ≠ g₀ := fun heq ↦ hg₀ (heq ▸ hg)
            simp [Finsupp.erase_ne hne]
          · exact absurd hcond h1
        · have hnot : ¬ (Finsupp.update (Finsupp.erase g₀ p.2) g₀ u).support ⊆ s := by
            intro hsub
            have hg₀_mem : g₀ ∈ (Finsupp.update (Finsupp.erase g₀ p.2) g₀ u).support := by
              rw [Finsupp.mem_support_iff]; simp [hu]
            exact hg₀ (hsub hg₀_mem)
          split_ifs with h1
          · exact absurd h1.2 hnot
          · simp [hu]
      rw [hslice]
      simp only [hcond', and_self, ↓reduceIte, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
        Finset.prod_insert hg₀]
      ring
    · have hcond' : ¬ (p.1 = h ∧ p.2.support ⊆ insert g₀ s) :=
        fun h' ↦ hcond ⟨h'.1, hsupp_iff.mpr h'.2⟩
      have hslice : lpFiberSlice (bernoulliSplitEquiv g₀)
          (lpFiberSlice (Equiv.refl (CrossIdx I)) ξ p.1)
          ⟨Finsupp.erase g₀ p.2, Finsupp.erase_same⟩ = 0 := by
        ext u
        rw [lpFiberSlice_apply, lpFiberSlice_apply]
        change ξ (p.1, Finsupp.update (Finsupp.erase g₀ p.2) g₀ u) = 0
        rw [ih]
        split_ifs with h1
        · exfalso; apply hcond; refine ⟨h1.1, fun z hz ↦ h1.2 ?_⟩
          rw [Finsupp.mem_support_iff] at hz ⊢
          have hne : z ≠ g₀ := fun heq ↦ hz (by simp [heq])
          simpa [hne] using hz
        · rfl
      rw [hslice, map_zero]; simp [hcond']

private lemma inner_crossVacuum_eq (ξ : CrossH I) : ⟪crossVacuum I, ξ⟫_ℂ = ξ (1, 0) := by
  classical
  rw [lp_inner_eq_tsum, tsum_eq_single (1, 0)]
  · simp [crossVacuum]
  · intro p hp; simp [crossVacuum, lp.single_apply, hp]

/-- Vacuum expectation of a finite commuting product of site operators `piLeftCLM g (T g)`. -/
lemma inner_crossVacuum_noncommProd_piLeftCLM [DecidableEq I] (s : Finset (FreeGroup (Fin 2)))
    (T : FreeGroup (Fin 2) → (lp (fun _ : WithZero I ↦ ℂ) 2 →L[ℂ] lp (fun _ : WithZero I ↦ ℂ) 2)) :
    ⟪crossVacuum I,
      (s.noncommProd (fun g ↦ piLeftCLM (I := I) g (T g))
        (fun g₁ _ g₂ _ hne ↦ commute_piLeftCLM_of_ne hne (T g₁) (T g₂))) (crossVacuum I)⟫_ℂ =
      ∏ g ∈ s, ⟪lp.single (E := fun _ : WithZero I ↦ ℂ) 2 (0 : WithZero I) 1,
        T g (lp.single (E := fun _ : WithZero I ↦ ℂ) 2 (0 : WithZero I) 1)⟫_ℂ := by
  classical
  have h0 (η : lp (fun _ : WithZero I ↦ ℂ) 2) :
      ⟪lp.single (E := fun _ : WithZero I ↦ ℂ) 2 (0 : WithZero I) 1, η⟫_ℂ = η 0 := by
    rw [lp_inner_eq_tsum, tsum_eq_single (0 : WithZero I)]
    · simp
    · intro x hx; simp [lp.single_apply, hx]
  rw [inner_crossVacuum_eq]
  have h1 : crossVacuum I = lambdaCLM 1 (crossVacuum I) := by rw [lambdaCLM_one]; rfl
  conv_lhs => rw [h1]
  rw [noncommProd_piLeftCLM_lambdaCLM_apply]; simp [h0]

/-- Vacuum expectation of a finite product of site operators times `lambdaCLM h` vanishes for
`h ≠ 1`. -/
lemma inner_crossVacuum_noncommProd_piLeftCLM_lambdaCLM_of_ne_one (s : Finset (FreeGroup (Fin 2)))
    (T : FreeGroup (Fin 2) → (lp (fun _ : WithZero I ↦ ℂ) 2 →L[ℂ] lp (fun _ : WithZero I ↦ ℂ) 2))
    {h : FreeGroup (Fin 2)} (hh : h ≠ 1) :
    ⟪crossVacuum I,
      (s.noncommProd (fun g ↦ piLeftCLM (I := I) g (T g))
        (fun g₁ _ g₂ _ hne ↦ commute_piLeftCLM_of_ne hne (T g₁) (T g₂)))
        (lambdaCLM h (crossVacuum I))⟫_ℂ = 0 := by
  classical
  rw [inner_crossVacuum_eq, noncommProd_piLeftCLM_lambdaCLM_apply]; simp [Ne.symm hh]

/-- Vacuum expectation of a single site operator `piLeftCLM g T`. -/
lemma inner_crossVacuum_piLeftCLM [DecidableEq I] (g : FreeGroup (Fin 2))
    (T : lp (fun _ : WithZero I ↦ ℂ) 2 →L[ℂ] lp (fun _ : WithZero I ↦ ℂ) 2) :
    ⟪crossVacuum I, piLeftCLM g T (crossVacuum I)⟫_ℂ =
      ⟪lp.single (E := fun _ : WithZero I ↦ ℂ) 2 (0 : WithZero I) 1,
        T (lp.single (E := fun _ : WithZero I ↦ ℂ) 2 (0 : WithZero I) 1)⟫_ℂ := by
  simpa using inner_crossVacuum_noncommProd_piLeftCLM (I := I) {g} (fun _ ↦ T)

end BernoulliCrossedProduct

end VonNeumannAlgebra
