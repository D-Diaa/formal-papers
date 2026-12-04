module

public import PaperLib.Probability.EmpiricalProcess.Shattering
public import Mathlib.Probability.Distributions.Binomial

import PaperLib.Probability.Concentration.Hypergeometric.Median
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import TauCeti.Probability.Distributions.Binomial.Basic
import TauCeti.Probability.Distributions.Binomial.Complement

/-!
# Relative (Normalized) Vapnik–Chervonenkis Uniform Deviation Inequalities

Non-asymptotic normalized (relative) Vapnik–Chervonenkis uniform deviation bounds (Vapnik–
Chervonenkis 1971; Anthony–Shawe-Taylor 1993 Theorem 2.1; Lugosi 2002 Theorem 1.11) on finite
i.i.d. product spaces `Measure.pi (fun _ : Fin n ↦ P)`, together with binomial floor/ceiling
median lower bounds and countable pointwise set-family approximation lifts:

- `ProbabilityTheory.binomial_real_Ici_floor_ge_half` and
  `ProbabilityTheory.binomial_real_Iic_ceil_ge_half`: median bounds for `Bin(n, p)` at
  $\lfloor n p \rfloor$ and $\lceil n p \rceil$.
- `ProbabilityTheory.HasCountableSetApprox`: countable pointwise indicator approximation predicate
  allowing uncountable measurable VC classes (such as Euclidean boxes and closed balls) to inherit
  countable-class measurability and trace bounds via dominated convergence.
- `ProbabilityTheory.measureReal_exists_empirical_lt_relative_le_of_growth`,
  `ProbabilityTheory.measureReal_exists_real_gt_add_two_mul_empirical_le_of_growth`, and
  `ProbabilityTheory.measureReal_exists_real_lt_empirical_relative_le_of_growth`: the three
  classical normalized Vapnik inequalities with growth factor $\Pi_{\mathcal{C}}(2 n)$ and
  `HasVCDimLe` polynomial bound $(2 n + 1)^d$.

## Main declarations

- `ProbabilityTheory.binomial_real_Ici_floor_ge_half`,
  `ProbabilityTheory.binomial_real_Iic_ceil_ge_half`.
- `ProbabilityTheory.HasCountableSetApprox`,
  `ProbabilityTheory.HasCountableSetApprox.of_countable`,
  `ProbabilityTheory.HasCountableSetApprox.subset_tupleTrace`,
  `ProbabilityTheory.HasCountableSetApprox.growthFunction_le`.
- `ProbabilityTheory.measureReal_exists_empirical_lt_relative_le_of_growth`,
  `ProbabilityTheory.measureReal_exists_real_gt_add_two_mul_empirical_le_of_growth`,
  `ProbabilityTheory.measureReal_exists_real_lt_empirical_relative_le_of_growth`.
- `ProbabilityTheory.HasVCDimLe.measureReal_forall_empirical_ge_relative`,
  `ProbabilityTheory.HasVCDimLe.measureReal_forall_real_le_add_two_mul_empirical`,
  `ProbabilityTheory.HasVCDimLe.measureReal_forall_real_ge_empirical_relative`,
  `ProbabilityTheory.HasVCDimLe.measureReal_forall_empirical_ge_relative_of_approx`,
  `ProbabilityTheory.HasVCDimLe.measureReal_forall_real_le_add_two_mul_empirical_of_approx`,
  `ProbabilityTheory.HasVCDimLe.measureReal_forall_real_ge_empirical_relative_of_approx`.
- `ProbabilityTheory.exists_nontrivial_relative_vc_closedLeftHalfRays_witness`.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Real Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology unitInterval

namespace ProbabilityTheory

/-! ### 1. Binomial Floor and Ceiling Median Bounds -/

section BinomialMedians

/-- Lower floor median bound for the binomial law: `1 / 2 ≤ Bin(n, p).real (Set.Ici ⌊n * p⌋₊)`. -/
theorem binomial_real_Ici_floor_ge_half (n : ℕ) (p : unitInterval) :
    (1 / 2 : ℝ) ≤ Bin(n, p).real (Set.Ici ⌊(n : ℝ) * (p : ℝ)⌋₊) :=
  TauCeti.Probability.one_half_le_binomial_real_Ici
    (Nat.floor_le (mul_nonneg (Nat.cast_nonneg n) (unitInterval.nonneg p)))

/-- Upper ceiling median bound for the binomial law: `1 / 2 ≤ Bin(n, p).real (Set.Iic ⌈n * p⌉₊)`. -/
theorem binomial_real_Iic_ceil_ge_half (n : ℕ) (p : unitInterval) :
    (1 / 2 : ℝ) ≤ Bin(n, p).real (Set.Iic ⌈(n : ℝ) * (p : ℝ)⌉₊) := by
  have : IsProbabilityMeasure Bin(n, p) := inferInstance
  by_cases hceil : n ≤ ⌈(n : ℝ) * (p : ℝ)⌉₊
  · have hsub : (Set.Iic n : Set ℕ) ⊆ Set.Iic ⌈(n : ℝ) * (p : ℝ)⌉₊ :=
      fun _ hk ↦ le_trans hk hceil
    have hfull : Bin(n, p).real (Set.Iic n) = 1 := by
      have hae : ∀ᵐ k ∂Bin(n, p), k ∈ Set.Iic n := ae_le_of_hasLaw_binomial HasLaw.id
      rw [measureReal_def, (mem_ae_iff_prob_eq_one measurableSet_Iic).mp hae, ENNReal.toReal_one]
    exact (by norm_num : (1 / 2 : ℝ) ≤ 1).trans (hfull ▸ measureReal_mono hsub (measure_ne_top _ _))
  · have hlt : ⌈(n : ℝ) * (p : ℝ)⌉₊ < n := not_le.mp hceil
    have hm_le : ((n - ⌈(n : ℝ) * (p : ℝ)⌉₊ : ℕ) : ℝ) ≤
        (n : ℝ) * ((unitInterval.symm p : unitInterval) : ℝ) := by
      rw [Nat.cast_sub hlt.le, unitInterval.coe_symm_eq]
      have h1 : (n : ℝ) * (p : ℝ) ≤ (⌈(n : ℝ) * (p : ℝ)⌉₊ : ℝ) := Nat.le_ceil _
      linarith
    have hmed := TauCeti.Probability.one_half_le_binomial_real_Ici hm_le
    have hmap : (Bin(n, p).map (fun k ↦ n - k)).real (Set.Ici (n - ⌈(n : ℝ) * (p : ℝ)⌉₊)) =
        Bin(n, p).real (Set.Iic ⌈(n : ℝ) * (p : ℝ)⌉₊) := by
      rw [measureReal_def, Measure.map_apply Measurable.of_discrete measurableSet_Ici]
      have hpre : Set.Iic n ∩ (fun k ↦ n - k) ⁻¹' Set.Ici (n - ⌈(n : ℝ) * (p : ℝ)⌉₊) =
          Set.Iic n ∩ Set.Iic ⌈(n : ℝ) * (p : ℝ)⌉₊ := by
        ext k
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ici, Set.mem_Iic]
        omega
      have hae : ∀ᵐ k ∂Bin(n, p), k ∈ Set.Iic n := ae_le_of_hasLaw_binomial HasLaw.id
      have h1 : Bin(n, p) ((fun k ↦ n - k) ⁻¹' Set.Ici (n - ⌈(n : ℝ) * (p : ℝ)⌉₊)) =
          Bin(n, p) (Set.Iic n ∩ (fun k ↦ n - k) ⁻¹' Set.Ici (n - ⌈(n : ℝ) * (p : ℝ)⌉₊)) :=
        (Measure.measure_inter_eq_of_ae hae).symm
      have h2 : Bin(n, p) (Set.Iic ⌈(n : ℝ) * (p : ℝ)⌉₊) =
          Bin(n, p) (Set.Iic n ∩ Set.Iic ⌈(n : ℝ) * (p : ℝ)⌉₊) :=
        (Measure.measure_inter_eq_of_ae hae).symm
      rw [h1, hpre, ← h2, ← measureReal_def]
    rw [← TauCeti.Probability.map_sub_binomial, hmap] at hmed
    exact hmed

end BinomialMedians

/-! ### 2. Countable Pointwise Indicator Approximation for Set Families -/

section CountableSetApprox

/-- Countable pointwise indicator approximation: `𝒞₀` is a countable family of measurable subsets
such that every `C ∈ 𝒞` has a sequence `u : ℕ → Set α` in `𝒞₀` whose indicators converge pointwise
everywhere to `C.indicator 1`. -/
def HasCountableSetApprox {α : Type*} [MeasurableSpace α] (𝒞₀ 𝒞 : Set (Set α)) : Prop :=
  𝒞₀.Countable ∧ (∀ C ∈ 𝒞₀, MeasurableSet C) ∧
    ∀ C ∈ 𝒞, ∃ u : ℕ → Set α, (∀ k, u k ∈ 𝒞₀) ∧
      ∀ a, Tendsto (fun k ↦ (u k).indicator (1 : α → ℝ) a) atTop (𝓝 (C.indicator (1 : α → ℝ) a))

/-- Definitional expansion of `HasCountableSetApprox`. -/
lemma hasCountableSetApprox_def {α : Type*} [MeasurableSpace α] (𝒞₀ 𝒞 : Set (Set α)) :
    HasCountableSetApprox 𝒞₀ 𝒞 =
      (𝒞₀.Countable ∧ (∀ C ∈ 𝒞₀, MeasurableSet C) ∧
        ∀ C ∈ 𝒞, ∃ u : ℕ → Set α, (∀ k, u k ∈ 𝒞₀) ∧
          ∀ a, Tendsto (fun k ↦ (u k).indicator (1 : α → ℝ) a) atTop
            (𝓝 (C.indicator (1 : α → ℝ) a))) := rfl

/-- Explicit characterization of `HasCountableSetApprox`. -/
@[simp, grind =] theorem hasCountableSetApprox_iff {α : Type*} [MeasurableSpace α]
    {𝒞₀ 𝒞 : Set (Set α)} :
    HasCountableSetApprox 𝒞₀ 𝒞 ↔
      𝒞₀.Countable ∧ (∀ C ∈ 𝒞₀, MeasurableSet C) ∧
        ∀ C ∈ 𝒞, ∃ u : ℕ → Set α, (∀ k, u k ∈ 𝒞₀) ∧
          ∀ a, Tendsto (fun k ↦ (u k).indicator (1 : α → ℝ) a) atTop
            (𝓝 (C.indicator (1 : α → ℝ) a)) := Iff.rfl

/-- Every countable measurable set family approximates itself. -/
theorem HasCountableSetApprox.of_countable {α : Type*} [MeasurableSpace α] {𝒞 : Set (Set α)}
    (hcount : 𝒞.Countable) (hmeas : ∀ C ∈ 𝒞, MeasurableSet C) :
    HasCountableSetApprox 𝒞 𝒞 :=
  ⟨hcount, hmeas, fun C hC ↦ ⟨fun _ ↦ C, fun _ ↦ hC, fun _ ↦ tendsto_const_nhds⟩⟩

/-- Pointwise indicator approximation preserves finite-sample traces:
`tupleTrace 𝒞 z ⊆ tupleTrace 𝒞₀ z`. -/
theorem HasCountableSetApprox.subset_tupleTrace {α κ : Type*} [MeasurableSpace α] [Fintype κ]
    {𝒞₀ 𝒞 : Set (Set α)} (happrox : HasCountableSetApprox 𝒞₀ 𝒞) (z : κ → α) :
    tupleTrace 𝒞 z ⊆ tupleTrace 𝒞₀ z := by
  intro s hs
  obtain ⟨C, hC, hEq⟩ := mem_tupleTrace_iff.mp hs
  obtain ⟨u, hu₀, hlim⟩ := happrox.2.2 C hC
  have hev : ∀ i : κ, ∀ᶠ k in atTop, (u k).indicator (1 : α → ℝ) (z i) =
      C.indicator (1 : α → ℝ) (z i) := fun i ↦ by
    have hlt := (Metric.tendsto_atTop.mp (hlim (z i))) (1 / 2) (by norm_num)
    obtain ⟨K, hK⟩ := hlt
    refine eventually_atTop.mpr ⟨K, fun k hk ↦ ?_⟩
    have hd := hK k hk
    rw [Real.dist_eq] at hd
    by_cases h1 : z i ∈ u k <;> by_cases h2 : z i ∈ C <;> simp [h1, h2] at hd ⊢ <;> linarith
  have hall : ∀ᶠ k in atTop, ∀ i : κ,
      (u k).indicator (1 : α → ℝ) (z i) = C.indicator (1 : α → ℝ) (z i) :=
    Filter.eventually_all.mpr hev
  obtain ⟨k, hk⟩ := hall.exists
  refine mem_tupleTrace_iff.mpr ⟨u k, hu₀ k, fun i ↦ ?_⟩
  rw [hEq i]
  have hki := hk i
  by_cases h1 : z i ∈ u k <;> by_cases h2 : z i ∈ C <;> simp [h1, h2] at hki ⊢

/-- Under `HasCountableSetApprox 𝒞₀ 𝒞` with `𝒞₀ ⊆ 𝒟`, `growthFunction 𝒞 m ≤ growthFunction 𝒟 m`. -/
theorem HasCountableSetApprox.growthFunction_le {α : Type*} [MeasurableSpace α]
    {𝒞₀ 𝒞 𝒟 : Set (Set α)} (happrox : HasCountableSetApprox 𝒞₀ 𝒞) (hsub : 𝒞₀ ⊆ 𝒟) (m : ℕ) :
    growthFunction 𝒞 m ≤ growthFunction 𝒟 m :=
  growthFunction_le_iff.mpr fun z ↦
    (Finset.card_le_card ((happrox.subset_tupleTrace z).trans (tupleTrace_mono hsub z))).trans
      (card_tupleTrace_le_growthFunction 𝒟 z)

end CountableSetApprox

/-! ### 3. Symmetrization and Algebraic Helpers for Normalized VC Inequalities -/

section Helpers

private lemma measurableSet_exists_mem {α β : Type*} [MeasurableSpace β] {𝒞 : Set (Set α)}
    (hcount : 𝒞.Countable) (P : Set α → β → Prop)
    (hP : ∀ C ∈ 𝒞, MeasurableSet { x | P C x }) :
    MeasurableSet { x | ∃ C ∈ 𝒞, P C x } := by
  rcases 𝒞.eq_empty_or_nonempty with rfl | h𝒞_ne
  · simp
  · obtain ⟨g, rfl⟩ := hcount.exists_eq_range h𝒞_ne
    have heq : { x | ∃ C ∈ Set.range g, P C x } = ⋃ m : ℕ, { x | P (g m) x } := by
      ext x; simp
    rw [heq]
    exact MeasurableSet.iUnion fun m ↦ hP (g m) ⟨m, rfl⟩

private lemma mul_one_sub_sqrt_div_eq {p k : ℝ} (hp : 0 < p) :
    p * (1 - √(k / p)) = p - √(p * k) := by
  rw [mul_sub, mul_one]
  congr 1
  nth_rw 1 [← Real.sqrt_sq hp.le]
  rw [← Real.sqrt_mul (sq_nonneg _)]
  congr 1
  field_simp [hp.ne']

private lemma expect_exp_sum_unit_le {n : ℕ} (w : Fin n → ℝ) (lam : ℝ) :
    (𝔼 ε : Fin n → ℤˣ, Real.exp (lam * ∑ i : Fin n, ((ε i : ℤ) : ℝ) * w i)) ≤
      Real.exp (lam ^ 2 * (∑ i : Fin n, w i ^ 2) / 2) := by
  have hind : (𝔼 ε : Fin n → ℤˣ, Real.exp (lam * ∑ i : Fin n, ((ε i : ℤ) : ℝ) * w i)) =
      ∏ i : Fin n, Real.cosh (lam * w i) := by
    simp_rw [Finset.mul_sum, Real.exp_sum, Fintype.expect_eq_sum_div_card]
    have hprod : ∑ ε : Fin n → ℤˣ, ∏ i : Fin n, Real.exp (lam * (((ε i : ℤ) : ℝ) * w i)) =
        ∏ i : Fin n, ∑ u : ℤˣ, Real.exp (lam * (((u : ℤ) : ℝ) * w i)) := by
      simpa using (Fintype.prod_sum
        (fun i (u : ℤˣ) ↦ Real.exp (lam * (((u : ℤ) : ℝ) * w i)))).symm
    rw [hprod, Fintype.card_fun, Fintype.card_units_int, Nat.cast_pow, Nat.cast_ofNat,
      ← Finset.card_univ (α := Fin n), ← Finset.prod_const (2 : ℝ), ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have huniv : (Finset.univ : Finset ℤˣ) = {1, -1} := by decide
    rw [huniv, Finset.sum_pair (by decide), Real.cosh_eq]
    simp only [Units.val_one, Int.cast_one, one_mul, Units.val_neg, Int.cast_neg,
      neg_mul, mul_neg]
  rw [hind]
  refine (Finset.prod_le_prod₀ (fun _ _ ↦ (Real.cosh_pos _).le) fun i _ ↦
    Real.cosh_le_exp_half_sq (lam * w i)).trans_eq ?_
  rw [← Real.exp_sum]
  congr 1
  simp_rw [mul_pow, ← Finset.sum_div, ← Finset.mul_sum]

private lemma prob_sum_unit_ge_le {n : ℕ} (w : Fin n → ℝ)
    {k : ℝ} (hk_pos : 0 < k) (hw : ∑ i : Fin n, w i ^ 2 ≤ k) {t : ℝ} (ht : 0 ≤ t) :
    ((Finset.univ.filter fun ε : Fin n → ℤˣ ↦ t ≤ ∑ i : Fin n, ((ε i : ℤ) : ℝ) * w i).card : ℝ) /
        (Fintype.card (Fin n → ℤˣ) : ℝ) ≤
      Real.exp (-t ^ 2 / (2 * k)) := by
  let lam : ℝ := t / k
  have hlam : 0 ≤ lam := div_nonneg ht hk_pos.le
  have hcard_pos : (0 : ℝ) < (Fintype.card (Fin n → ℤˣ) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hmarkov : ((Finset.univ.filter fun ε : Fin n → ℤˣ ↦
      t ≤ ∑ i : Fin n, ((ε i : ℤ) : ℝ) * w i).card : ℝ) / (Fintype.card (Fin n → ℤˣ) : ℝ) ≤
      Real.exp (-lam * t) *
        𝔼 ε : Fin n → ℤˣ, Real.exp (lam * ∑ i : Fin n, ((ε i : ℤ) : ℝ) * w i) := by
    rw [Fintype.expect_eq_sum_div_card, mul_div_assoc', div_le_div_iff_of_pos_right hcard_pos,
      Finset.mul_sum]
    calc ((Finset.univ.filter fun ε : Fin n → ℤˣ ↦
          t ≤ ∑ i : Fin n, ((ε i : ℤ) : ℝ) * w i).card : ℝ)
        = ∑ ε ∈ Finset.univ.filter (fun ε : Fin n → ℤˣ ↦
            t ≤ ∑ i : Fin n, ((ε i : ℤ) : ℝ) * w i), (1 : ℝ) := by simp
      _ ≤ ∑ ε ∈ Finset.univ.filter (fun ε : Fin n → ℤˣ ↦
            t ≤ ∑ i : Fin n, ((ε i : ℤ) : ℝ) * w i),
            Real.exp (-lam * t) * Real.exp (lam * ∑ i : Fin n, ((ε i : ℤ) : ℝ) * w i) := by
          refine Finset.sum_le_sum fun ε hε ↦ ?_
          rw [← Real.exp_add]
          refine Real.one_le_exp ?_
          have hge : t ≤ ∑ i : Fin n, ((ε i : ℤ) : ℝ) * w i := (Finset.mem_filter.mp hε).2
          nlinarith
      _ ≤ ∑ ε : Fin n → ℤˣ,
            Real.exp (-lam * t) * Real.exp (lam * ∑ i : Fin n, ((ε i : ℤ) : ℝ) * w i) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun _ _ _ ↦ mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
  have hexp := expect_exp_sum_unit_le w lam
  have hexp_le : Real.exp (lam ^ 2 * (∑ i : Fin n, w i ^ 2) / 2) ≤ Real.exp (lam ^ 2 * k / 2) :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hw (sq_nonneg lam)) zero_le_two)
  refine hmarkov.trans
    ((mul_le_mul_of_nonneg_left (hexp.trans hexp_le) (Real.exp_pos _).le).trans_eq ?_)
  rw [← Real.exp_add]
  congr 1
  dsimp [lam]
  field_simp [hk_pos.ne']
  ring

private def coordSwapPair {α : Type*} {n : ℕ} (ε : Fin n → ℤˣ)
    (p : (Fin n → α) × (Fin n → α)) : (Fin n → α) × (Fin n → α) :=
  (fun i ↦ if ε i = 1 then p.1 i else p.2 i, fun i ↦ if ε i = 1 then p.2 i else p.1 i)

private lemma coordSwapPair_measurePreserving {α : Type*} [MeasurableSpace α] (P : Measure α)
    [IsProbabilityMeasure P] {n : ℕ} (ε : Fin n → ℤˣ) :
    MeasurePreserving (coordSwapPair (α := α) ε)
      ((Measure.pi fun _ : Fin n ↦ P).prod (Measure.pi fun _ : Fin n ↦ P))
      ((Measure.pi fun _ : Fin n ↦ P).prod (Measure.pi fun _ : Fin n ↦ P)) := by
  let e1 := MeasurableEquiv.arrowProdEquivProdArrow α α (Fin n)
  let f (i : Fin n) : α × α → α × α := if ε i = 1 then id else Prod.swap
  have mp_f (i : Fin n) : MeasurePreserving (f i) (P.prod P) (P.prod P) := by
    by_cases h : ε i = 1 <;> simp [f, h, MeasurePreserving.id, Measure.measurePreserving_swap]
  have mp2 := measurePreserving_arrowProdEquivProdArrow α α (Fin n)
    (fun _ : Fin n ↦ P) (fun _ : Fin n ↦ P)
  have heq : (e1 ∘ (fun (z : Fin n → α × α) i ↦ f i (z i)) ∘ e1.symm) =
      coordSwapPair (α := α) ε := by
    ext p i <;> by_cases h : ε i = 1 <;> simp [e1, f, coordSwapPair, h,
      MeasurableEquiv.arrowProdEquivProdArrow, Equiv.arrowProdEquivProdArrow]
  rw [← heq]
  exact mp2.comp ((measurePreserving_pi _ _ mp_f).comp mp2.symm)

private lemma hasLaw_count_pi {α : Type*} [MeasurableSpace α] (P : Measure α)
    [IsProbabilityMeasure P] (n : ℕ) {C : Set α} (hC : MeasurableSet C) :
    HasLaw (fun x : Fin n → α ↦ ∑ i : Fin n, C.indicator (1 : α → ℕ) (x i))
      Bin(n, ⟨P.real C, measureReal_nonneg, measureReal_le_one⟩)
      (Measure.pi fun _ : Fin n ↦ P) := by
  let Ppi := Measure.pi fun _ : Fin n ↦ P
  let Y : Fin n → (Fin n → α) → ℕ := fun i x ↦ C.indicator (1 : α → ℕ) (x i)
  have hindep : iIndepFun Y Ppi :=
    (iIndepFun_pi (μ := fun _ : Fin n ↦ P) (fun _ ↦ aemeasurable_id)).comp
      (fun _ ↦ C.indicator (1 : α → ℕ)) fun _ ↦ measurable_const.indicator hC
  have hlaw : ∀ i : Fin n, HasLaw (Y i)
      Ber((1 : ℕ), 0, ⟨P.real C, measureReal_nonneg, measureReal_le_one⟩) Ppi := fun i ↦
    (hasLaw_indicator_one_bernoulliMeasure (P := P) (M := ℕ) hC.nullMeasurableSet).comp
      (measurePreserving_eval (fun _ : Fin n ↦ P) i).hasLaw
  simpa using TauCeti.Probability.iIndepFun.hasLaw_sum_bernoulli hindep hlaw

private lemma empiricalExpectation_indicator_eq_div {α : Type*} {n : ℕ} (_hn : 1 ≤ n)
    (x : Fin n → α) (C : Set α) :
    empiricalExpectation x (C.indicator (1 : α → ℝ)) =
      ((∑ i : Fin n, C.indicator (1 : α → ℕ) (x i) : ℕ) : ℝ) / (n : ℝ) := by
  rw [empiricalExpectation_def, Fintype.card_fin, Nat.cast_sum, div_eq_inv_mul]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : x i ∈ C <;> simp [hi]

private lemma algebraic_lower_ratio {c x k₁ k₂ : ℝ} (hc0 : 0 ≤ c) (hc2 : 5 ≤ c ^ 2)
    (hx : c < x) (hk₁ : k₁ ≤ x ^ 2 - c * x) (hk₂ : x ^ 2 - 1 ≤ k₂) :
    c ^ 2 * (k₁ + k₂) ≤ 2 * (k₂ - k₁) ^ 2 := by
  let d : ℝ := k₂ - k₁
  let d₀ : ℝ := c * x - 1
  have hcx : c ^ 2 ≤ c * x := by nlinarith
  have hd₀_nn : 0 ≤ d₀ := by dsimp [d₀]; linarith
  have hd_ge : d₀ ≤ d := by dsimp [d, d₀]; linarith
  have hsum_le : k₁ + k₂ ≤ 2 * (x ^ 2 - c * x) + d := by dsimp [d]; linarith
  have hmul_le : c ^ 2 * (k₁ + k₂) ≤ c ^ 2 * (2 * (x ^ 2 - c * x) + d) :=
    mul_le_mul_of_nonneg_left hsum_le (sq_nonneg c)
  have hbase : 0 ≤ 2 * d₀ ^ 2 - c ^ 2 * (2 * x ^ 2 - c * x - 1) := by
    have hdiff : 2 * d₀ ^ 2 - c ^ 2 * (2 * x ^ 2 - c * x - 1) =
        c * (c ^ 2 - 4) * x + (c ^ 2 + 2) := by dsimp [d₀]; ring
    have h1 : 0 ≤ c * (c ^ 2 - 4) * x :=
      mul_nonneg (mul_nonneg hc0 (by linarith)) (hc0.trans hx.le)
    linarith [sq_nonneg c]
  have hslope : 0 ≤ (d - d₀) * (2 * d + 2 * d₀ - c ^ 2) := by
    have h2 : 0 ≤ 2 * d + 2 * d₀ - c ^ 2 := by dsimp [d₀] at *; linarith
    exact mul_nonneg (sub_nonneg.mpr hd_ge) h2
  have hid : 2 * d ^ 2 - c ^ 2 * (2 * (x ^ 2 - c * x) + d) =
      (2 * d₀ ^ 2 - c ^ 2 * (2 * x ^ 2 - c * x - 1)) +
        (d - d₀) * (2 * d + 2 * d₀ - c ^ 2) := by
    dsimp [d₀]; ring
  have hk2_eq : (k₂ - k₁) ^ 2 = d ^ 2 := rfl
  linarith

private lemma algebraic_upper_ratio {c y : ℝ} (hc0 : 0 < c) (hc_sq : 5 ≤ c ^ 2) (hy : c < y) :
    c ^ 2 * (2 * y ^ 2 - c * y + 1) ≤ 2 * (c * y - 1) ^ 2 := by
  have h1 : 0 ≤ c * (c ^ 2 - 4) * (y - c) :=
    mul_nonneg (mul_nonneg hc0.le (by linarith)) (sub_nonneg.mpr hy.le)
  have h2 : 0 ≤ (c ^ 2 - 5 / 2) ^ 2 - 17 / 4 := by
    have : (5 / 2 : ℝ) ≤ c ^ 2 - 5 / 2 := by linarith
    nlinarith
  have hdiff : 2 * (c * y - 1) ^ 2 - c ^ 2 * (2 * y ^ 2 - c * y + 1) =
      c * (c ^ 2 - 4) * (y - c) + ((c ^ 2 - 5 / 2) ^ 2 - 17 / 4) := by ring
  linarith

private lemma four_log_four_gt_five : (5 : ℝ) < 4 * Real.log 4 := by
  have hlog2 : (13 / 20 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
    norm_num
  linarith

private lemma measurableSet_symm_pair_trace {α : Type*} [MeasurableSpace α] {n : ℕ}
    {𝒞 : Set (Set α)} (hcount : 𝒞.Countable) (hmeas : ∀ C ∈ 𝒞, MeasurableSet C)
    (L : ℝ) (hswap : Bool) :
    MeasurableSet { p : (Fin n → α) × (Fin n → α) |
      ∃ C ∈ 𝒞, ∃ k₁ k₂ : ℕ,
        k₁ = (∑ i : Fin n, C.indicator (1 : α → ℕ) (p.1 i)) ∧
        k₂ = (∑ i : Fin n, C.indicator (1 : α → ℕ) (p.2 i)) ∧
        0 < k₁ + k₂ ∧ 2 * L * ((k₁ : ℝ) + k₂) ≤ ((k₂ : ℝ) - k₁) ^ 2 ∧
        (if hswap then (k₂ : ℝ) ≤ k₁ else (k₁ : ℝ) ≤ k₂) } := by
  refine measurableSet_exists_mem hcount _ fun C hC ↦ ?_
  have heq : { p : (Fin n → α) × (Fin n → α) |
      ∃ k₁ k₂ : ℕ,
        k₁ = (∑ i : Fin n, C.indicator (1 : α → ℕ) (p.1 i)) ∧
        k₂ = (∑ i : Fin n, C.indicator (1 : α → ℕ) (p.2 i)) ∧
        0 < k₁ + k₂ ∧ 2 * L * ((k₁ : ℝ) + k₂) ≤ ((k₂ : ℝ) - k₁) ^ 2 ∧
        (if hswap then (k₂ : ℝ) ≤ k₁ else (k₁ : ℝ) ≤ k₂) } =
      { p : (Fin n → α) × (Fin n → α) |
        0 < (∑ i : Fin n, C.indicator (1 : α → ℕ) (p.1 i)) +
              (∑ i : Fin n, C.indicator (1 : α → ℕ) (p.2 i)) ∧
        (2 * L : ℝ) * (((∑ i : Fin n, C.indicator (1 : α → ℕ) (p.1 i) : ℕ) : ℝ) +
          ((∑ i : Fin n, C.indicator (1 : α → ℕ) (p.2 i) : ℕ) : ℝ)) ≤
            (((∑ i : Fin n, C.indicator (1 : α → ℕ) (p.2 i) : ℕ) : ℝ) -
              ((∑ i : Fin n, C.indicator (1 : α → ℕ) (p.1 i) : ℕ) : ℝ)) ^ 2 ∧
        (if hswap then ((∑ i : Fin n, C.indicator (1 : α → ℕ) (p.2 i) : ℕ) : ℝ) ≤
            ((∑ i : Fin n, C.indicator (1 : α → ℕ) (p.1 i) : ℕ) : ℝ)
         else ((∑ i : Fin n, C.indicator (1 : α → ℕ) (p.1 i) : ℕ) : ℝ) ≤
            ((∑ i : Fin n, C.indicator (1 : α → ℕ) (p.2 i) : ℕ) : ℝ)) } := by
    ext p; simp
  rw [heq]
  have hm1 : Measurable fun p : (Fin n → α) × (Fin n → α) ↦
      ∑ i : Fin n, C.indicator (1 : α → ℕ) (p.1 i) :=
    Finset.measurable_sum Finset.univ fun i _ ↦
      (measurable_const.indicator (hmeas C hC)).comp
        ((measurable_pi_apply i).comp measurable_fst)
  have hm2 : Measurable fun p : (Fin n → α) × (Fin n → α) ↦
      ∑ i : Fin n, C.indicator (1 : α → ℕ) (p.2 i) :=
    Finset.measurable_sum Finset.univ fun i _ ↦
      (measurable_const.indicator (hmeas C hC)).comp
        ((measurable_pi_apply i).comp measurable_snd)
  have hm1r : Measurable fun p : (Fin n → α) × (Fin n → α) ↦
      ((∑ i : Fin n, C.indicator (1 : α → ℕ) (p.1 i) : ℕ) : ℝ) :=
    measurable_from_top.comp hm1
  have hm2r : Measurable fun p : (Fin n → α) × (Fin n → α) ↦
      ((∑ i : Fin n, C.indicator (1 : α → ℕ) (p.2 i) : ℕ) : ℝ) :=
    measurable_from_top.comp hm2
  have h1 : MeasurableSet { p : (Fin n → α) × (Fin n → α) |
      (0 : ℕ) < (∑ i : Fin n, C.indicator (1 : α → ℕ) (p.1 i)) +
            (∑ i : Fin n, C.indicator (1 : α → ℕ) (p.2 i)) } :=
    measurableSet_lt measurable_const (hm1.add hm2)
  have h2 : MeasurableSet { p : (Fin n → α) × (Fin n → α) |
      (2 * L : ℝ) * (((∑ i : Fin n, C.indicator (1 : α → ℕ) (p.1 i) : ℕ) : ℝ) +
        ((∑ i : Fin n, C.indicator (1 : α → ℕ) (p.2 i) : ℕ) : ℝ)) ≤
          (((∑ i : Fin n, C.indicator (1 : α → ℕ) (p.2 i) : ℕ) : ℝ) -
            ((∑ i : Fin n, C.indicator (1 : α → ℕ) (p.1 i) : ℕ) : ℝ)) ^ 2 } :=
    measurableSet_le (measurable_const.mul (hm1r.add hm2r)) ((hm2r.sub hm1r).pow_const 2)
  have h3 : MeasurableSet { p : (Fin n → α) × (Fin n → α) |
      if hswap then ((∑ i : Fin n, C.indicator (1 : α → ℕ) (p.2 i) : ℕ) : ℝ) ≤
          ((∑ i : Fin n, C.indicator (1 : α → ℕ) (p.1 i) : ℕ) : ℝ)
       else ((∑ i : Fin n, C.indicator (1 : α → ℕ) (p.1 i) : ℕ) : ℝ) ≤
          ((∑ i : Fin n, C.indicator (1 : α → ℕ) (p.2 i) : ℕ) : ℝ) } := by
    cases hswap <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact measurableSet_le hm1r hm2r
    · exact measurableSet_le hm2r hm1r
  exact h1.inter (h2.inter h3)

private lemma symmetrization_rademacher_bound {α : Type*} [MeasurableSpace α] (P : Measure α)
    [IsProbabilityMeasure P] {n : ℕ} (_hn : 1 ≤ n) {𝒞 : Set (Set α)} (hcount : 𝒞.Countable)
    (hmeas : ∀ C ∈ 𝒞, MeasurableSet C) {S : ℕ} (hS_pos : 1 ≤ S)
    (hS : growthFunction 𝒞 (2 * n) ≤ S) {δ : ℝ} (hδ0 : 0 < δ) (_hδ1 : δ ≤ 1) :
    let Ppi := Measure.pi fun _ : Fin n ↦ P
    let L : ℝ := Real.log (4 * (S : ℝ) / δ)
    (Ppi.prod Ppi).real { p : (Fin n → α) × (Fin n → α) |
      ∃ C ∈ 𝒞, ∃ k₁ k₂ : ℕ,
        k₁ = (∑ i : Fin n, C.indicator (1 : α → ℕ) (p.1 i)) ∧
        k₂ = (∑ i : Fin n, C.indicator (1 : α → ℕ) (p.2 i)) ∧
        0 < k₁ + k₂ ∧ 2 * L * ((k₁ : ℝ) + k₂) ≤ ((k₂ : ℝ) - k₁) ^ 2 ∧ (k₁ : ℝ) ≤ k₂ } ≤
      δ / 4 := by
  intro Ppi L
  classical
  let E2 : Set ((Fin n → α) × (Fin n → α)) := { p |
    ∃ C ∈ 𝒞, ∃ k₁ k₂ : ℕ,
      k₁ = (∑ i : Fin n, C.indicator (1 : α → ℕ) (p.1 i)) ∧
      k₂ = (∑ i : Fin n, C.indicator (1 : α → ℕ) (p.2 i)) ∧
      0 < k₁ + k₂ ∧ 2 * L * ((k₁ : ℝ) + k₂) ≤ ((k₂ : ℝ) - k₁) ^ 2 ∧ (k₁ : ℝ) ≤ k₂ }
  rcases 𝒞.eq_empty_or_nonempty with rfl | h𝒞_ne
  · simp only [Set.mem_empty_iff_false, false_and, exists_const, Set.ofPred_false,
      measureReal_empty]
    exact div_nonneg hδ0.le (by norm_num)
  · obtain ⟨g, rfl⟩ := hcount.exists_eq_range h𝒞_ne
    have hE2_meas : MeasurableSet E2 := by
      simpa [E2] using measurableSet_symm_pair_trace (n := n) hcount hmeas L false
    have hL_pos : 0 < L := by
      dsimp [L]
      refine Real.log_pos ?_
      have hS1 : (1 : ℝ) ≤ S := by exact_mod_cast hS_pos
      exact (lt_div_iff₀ hδ0).mpr (by nlinarith)
    have h_avg : (Ppi.prod Ppi).real E2 =
        𝔼 ε : Fin n → ℤˣ, (Ppi.prod Ppi).real ((coordSwapPair (α := α) ε) ⁻¹' E2) := by
      have hconst : ∀ ε : Fin n → ℤˣ,
          (Ppi.prod Ppi).real ((coordSwapPair (α := α) ε) ⁻¹' E2) = (Ppi.prod Ppi).real E2 :=
        fun ε ↦ by
          rw [measureReal_def, (coordSwapPair_measurePreserving P ε).measure_preimage
            hE2_meas.nullMeasurableSet, ← measureReal_def]
      simp_rw [hconst]
      simp
    rw [h_avg, Fintype.expect_eq_sum_div_card]
    have h_swap : ∑ ε : Fin n → ℤˣ, (Ppi.prod Ppi).real ((coordSwapPair (α := α) ε) ⁻¹' E2) =
        ∫ p, (∑ ε : Fin n → ℤˣ,
          (coordSwapPair (α := α) ε ⁻¹' E2).indicator
            (1 : ((Fin n → α) × (Fin n → α)) → ℝ) p) ∂(Ppi.prod Ppi) := by
      have hint := integral_finsetSum (μ := Ppi.prod Ppi) (s := Finset.univ)
        (f := fun (ε : Fin n → ℤˣ) (p : (Fin n → α) × (Fin n → α)) ↦
          (coordSwapPair (α := α) ε ⁻¹' E2).indicator
            (1 : ((Fin n → α) × (Fin n → α)) → ℝ) p)
        fun ε _ ↦ (integrable_const (1 : ℝ)).indicator
          (hE2_meas.preimage (coordSwapPair_measurePreserving P ε).measurable)
      rw [hint]
      refine Finset.sum_congr rfl fun ε _ ↦ ?_
      rw [integral_indicator_one
        (hE2_meas.preimage (coordSwapPair_measurePreserving P ε).measurable)]
    rw [h_swap, ← integral_div]
    have hpt : ∀ p : (Fin n → α) × (Fin n → α),
        (∑ ε : Fin n → ℤˣ, (coordSwapPair (α := α) ε ⁻¹' E2).indicator
          (1 : ((Fin n → α) × (Fin n → α)) → ℝ) p) /
          (Fintype.card (Fin n → ℤˣ) : ℝ) ≤ δ / 4 := fun p ↦ by
      let z : Fin (2 * n) → α := fun j ↦
        if hj : j.val < n then p.1 ⟨j.val, hj⟩ else p.2 ⟨j.val - n, by omega⟩
      have hcard_trace : (tupleTrace (Set.range g) z).card ≤ S :=
        (card_tupleTrace_le_growthFunction (Set.range g) z).trans hS
      have h_sub_eps : ∀ ε : Fin n → ℤˣ, coordSwapPair (α := α) ε p ∈ E2 →
          ∃ s ∈ tupleTrace (Set.range g) z,
            0 < s.card ∧
              √(2 * L * (s.card : ℝ)) ≤
                ∑ i : Fin n, ((ε i : ℤ) : ℝ) *
                  ((if (⟨n + i.val, by omega⟩ : Fin (2 * n)) ∈ s then (1 : ℝ) else 0) -
                   (if (⟨i.val, by omega⟩ : Fin (2 * n)) ∈ s then (1 : ℝ) else 0)) := by
        intro ε hε
        obtain ⟨C, hC, k₁, k₂, rfl, rfl, hk_pos, hsq, hle⟩ := hε
        let s : Finset (Fin (2 * n)) := Finset.univ.filter fun j : Fin (2 * n) ↦ z j ∈ C
        have hs_mem : s ∈ tupleTrace (Set.range g) z :=
          mem_tupleTrace_iff.mpr ⟨C, hC, fun j ↦ by simp [s]⟩
        have h_ind_eq : ∀ a : α, C.indicator (1 : α → ℕ) a = if a ∈ C then 1 else 0 := fun a ↦ by
          by_cases ha : a ∈ C <;> simp [ha]
        have hk₁_eq : (∑ i : Fin n, C.indicator (1 : α → ℕ) ((coordSwapPair ε p).1 i)) +
            (∑ i : Fin n, C.indicator (1 : α → ℕ) ((coordSwapPair ε p).2 i)) = s.card := by
          simp_rw [h_ind_eq]
          have h12 : ∀ i : Fin n,
              (if (coordSwapPair ε p).1 i ∈ C then (1 : ℕ) else 0) +
                (if (coordSwapPair ε p).2 i ∈ C then (1 : ℕ) else 0) =
              (if p.1 i ∈ C then 1 else 0) + (if p.2 i ∈ C then 1 else 0) := fun i ↦ by
            dsimp [coordSwapPair]
            split_ifs <;> omega
          have hsum_add : (∑ i : Fin n, if (coordSwapPair ε p).1 i ∈ C then (1 : ℕ) else 0) +
              (∑ i : Fin n, if (coordSwapPair ε p).2 i ∈ C then (1 : ℕ) else 0) =
              (∑ i : Fin n, if p.1 i ∈ C then (1 : ℕ) else 0) +
                (∑ i : Fin n, if p.2 i ∈ C then (1 : ℕ) else 0) := by
            rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun i _ ↦ h12 i,
              Finset.sum_add_distrib]
          rw [hsum_add]
          have hsplit : s.card = (∑ i : Fin n, if p.1 i ∈ C then (1 : ℕ) else 0) +
              (∑ i : Fin n, if p.2 i ∈ C then (1 : ℕ) else 0) := by
            have heq_card : s.card = ∑ j : Fin (2 * n), if z j ∈ C then (1 : ℕ) else 0 := by
              rw [Finset.card_filter]
            rw [heq_card]
            let e : Fin n ⊕ Fin n ≃ Fin (2 * n) :=
              (finSumFinEquiv.trans (finCongr (by omega : n + n = 2 * n)))
            rw [← e.sum_comp]
            simp only [Fintype.sum_sum_type, e]
            congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ ?_
            · have hlt : i.val < n := i.isLt
              simp [z, finSumFinEquiv, hlt]
            · simp [z, finSumFinEquiv]
          exact hsplit.symm
        have hdiff_eq : ∑ i : Fin n, ((ε i : ℤ) : ℝ) *
            ((if (⟨n + i.val, by omega⟩ : Fin (2 * n)) ∈ s then (1 : ℝ) else 0) -
             (if (⟨i.val, by omega⟩ : Fin (2 * n)) ∈ s then (1 : ℝ) else 0)) =
            ((∑ i : Fin n, C.indicator (1 : α → ℕ) ((coordSwapPair ε p).2 i) : ℕ) : ℝ) -
              ((∑ i : Fin n, C.indicator (1 : α → ℕ) ((coordSwapPair ε p).1 i) : ℕ) : ℝ) := by
          simp_rw [h_ind_eq]
          rw [Nat.cast_sum, Nat.cast_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hmem1 : (⟨i.val, by omega⟩ : Fin (2 * n)) ∈ s ↔ p.1 i ∈ C := by
            simp [s, z, i.isLt]
          have hmem2 : (⟨n + i.val, by omega⟩ : Fin (2 * n)) ∈ s ↔ p.2 i ∈ C := by
            simp [s, z]
          simp only [hmem1, hmem2]
          rcases Int.units_eq_one_or (ε i) with h | h <;>
            by_cases ha : p.1 i ∈ C <;> by_cases hb : p.2 i ∈ C <;>
            simp [coordSwapPair, h, ha, hb]
        refine ⟨s, hs_mem, hk₁_eq ▸ hk_pos, ?_⟩
        rw [hdiff_eq, ← hk₁_eq, Nat.cast_add]
        exact Real.sqrt_le_iff.mpr ⟨sub_nonneg.mpr hle, hsq⟩
      let wOf (s : Finset (Fin (2 * n))) (i : Fin n) : ℝ :=
        (if (⟨n + i.val, by omega⟩ : Fin (2 * n)) ∈ s then (1 : ℝ) else 0) -
          (if (⟨i.val, by omega⟩ : Fin (2 * n)) ∈ s then (1 : ℝ) else 0)
      have hw_sum : ∀ s : Finset (Fin (2 * n)), ∑ i : Fin n, wOf s i ^ 2 ≤ (s.card : ℝ) := by
        intro s
        have hterm : ∀ i : Fin n, wOf s i ^ 2 ≤
            (if (⟨i.val, by omega⟩ : Fin (2 * n)) ∈ s then (1 : ℝ) else 0) +
              (if (⟨n + i.val, by omega⟩ : Fin (2 * n)) ∈ s then (1 : ℝ) else 0) := fun i ↦ by
          dsimp [wOf]
          by_cases h1 : (⟨i.val, by omega⟩ : Fin (2 * n)) ∈ s <;>
            by_cases h2 : (⟨n + i.val, by omega⟩ : Fin (2 * n)) ∈ s <;> simp [h1, h2]
        refine (Finset.sum_le_sum fun i _ ↦ hterm i).trans_eq ?_
        rw [Finset.sum_add_distrib]
        let e : Fin n ⊕ Fin n ≃ Fin (2 * n) :=
          (finSumFinEquiv.trans (finCongr (by omega : n + n = 2 * n)))
        have hsc : (s.card : ℝ) = ∑ j : Fin (2 * n), if j ∈ s then (1 : ℝ) else 0 := by
          simp
        rw [hsc, ← e.sum_comp]
        simp only [Fintype.sum_sum_type, e]
        congr 1
      let posTraces := (tupleTrace (Set.range g) z).filter fun s ↦ 0 < s.card
      have hfilter_sub : (Finset.univ.filter fun ε : Fin n → ℤˣ ↦ coordSwapPair ε p ∈ E2) ⊆
          posTraces.biUnion fun s ↦ Finset.univ.filter fun ε : Fin n → ℤˣ ↦
            √(2 * L * (s.card : ℝ)) ≤ ∑ i : Fin n, ((ε i : ℤ) : ℝ) * wOf s i := by
        intro ε hε
        rw [Finset.mem_filter] at hε
        obtain ⟨s, hs_mem, hs_pos, hs_ineq⟩ := h_sub_eps ε hε.2
        rw [Finset.mem_biUnion]
        refine ⟨s, Finset.mem_filter.mpr ⟨hs_mem, hs_pos⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        simpa [wOf] using hs_ineq
      have hsum_ind : (∑ ε : Fin n → ℤˣ,
          (coordSwapPair (α := α) ε ⁻¹' E2).indicator
            (1 : ((Fin n → α) × (Fin n → α)) → ℝ) p) =
          ((Finset.univ.filter fun ε : Fin n → ℤˣ ↦ coordSwapPair ε p ∈ E2).card : ℝ) := by
        rw [Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun ε _ ↦ ?_
        by_cases h : coordSwapPair ε p ∈ E2 <;> simp [h]
      rw [hsum_ind]
      have hcard_pos : (0 : ℝ) < (Fintype.card (Fin n → ℤˣ) : ℝ) :=
        Nat.cast_pos.mpr Fintype.card_pos
      calc ((Finset.univ.filter fun ε : Fin n → ℤˣ ↦ coordSwapPair ε p ∈ E2).card : ℝ) /
            (Fintype.card (Fin n → ℤˣ) : ℝ)
          ≤ ((posTraces.biUnion fun s ↦ Finset.univ.filter fun ε : Fin n → ℤˣ ↦
                √(2 * L * (s.card : ℝ)) ≤ ∑ i : Fin n, ((ε i : ℤ) : ℝ) * wOf s i).card : ℝ) /
              (Fintype.card (Fin n → ℤˣ) : ℝ) :=
            div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hfilter_sub))
              hcard_pos.le
        _ ≤ ∑ s ∈ posTraces,
              ((Finset.univ.filter fun ε : Fin n → ℤˣ ↦
                √(2 * L * (s.card : ℝ)) ≤ ∑ i : Fin n, ((ε i : ℤ) : ℝ) * wOf s i).card : ℝ) /
                (Fintype.card (Fin n → ℤˣ) : ℝ) := by
            rw [← Finset.sum_div]
            exact div_le_div_of_nonneg_right
              ((Nat.cast_le (α := ℝ).mpr Finset.card_biUnion_le).trans_eq (Nat.cast_sum _ _))
              hcard_pos.le
        _ ≤ ∑ _s ∈ posTraces, δ / (4 * (S : ℝ)) := by
            refine Finset.sum_le_sum fun s hs ↦ ?_
            exact by
              have hs_pos : 0 < s.card := (Finset.mem_filter.mp hs).2
              have hs_real_pos : (0 : ℝ) < s.card := Nat.cast_pos.mpr hs_pos
              have hbound := prob_sum_unit_ge_le (wOf s) hs_real_pos (hw_sum s)
                (t := √(2 * L * (s.card : ℝ))) (Real.sqrt_nonneg _)
              have h_rhs : Real.exp (-√(2 * L * (s.card : ℝ)) ^ 2 / (2 * (s.card : ℝ))) =
                  δ / (4 * (S : ℝ)) := by
                rw [Real.sq_sqrt (by positivity),
                  show -(2 * L * (s.card : ℝ)) / (2 * (s.card : ℝ)) = -L by
                    field_simp [hs_real_pos.ne']]
                dsimp [L]
                rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
              exact hbound.trans_eq h_rhs
        _ ≤ (S : ℝ) * (δ / (4 * (S : ℝ))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact_mod_cast (Finset.card_filter_le _ _).trans hcard_trace
        _ = δ / 4 := by
            have hSne : (S : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hS_pos)
            field_simp [hSne]
    refine (integral_mono ?_ (integrable_const (δ / 4)) hpt).trans_eq ?_
    · exact ((integrable_finsetSum (μ := Ppi.prod Ppi) Finset.univ fun ε _ ↦
        (integrable_const (1 : ℝ)).indicator
          (hE2_meas.preimage (coordSwapPair_measurePreserving P ε).measurable)).div_const _)
    · rw [integral_const, probReal_univ, one_smul]

private lemma half_eq_ofReal_half : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
  simp [ENNReal.ofReal_inv_of_pos]

private lemma measureReal_iUnion_le_two_mul_prod_of_symm {Ω : Type*} [MeasurableSpace Ω]
    (Ppi : Measure Ω) [IsProbabilityMeasure Ppi] (piece : ℕ → Set Ω)
    (hpiece : ∀ m, MeasurableSet (piece m)) (E2 : Set (Ω × Ω)) (hE2 : MeasurableSet E2)
    (hstep : ∀ m : ℕ, (piece m \ ⋃ j < m, piece j).Nonempty →
      ∃ G_m : Set Ω, (1 / 2 : ℝ) ≤ Ppi.real G_m ∧
        (piece m \ ⋃ j < m, piece j) ×ˢ G_m ⊆
          E2 ∩ ((piece m \ ⋃ j < m, piece j) ×ˢ Set.univ)) :
    Ppi.real (⋃ m : ℕ, piece m) ≤ 2 * (Ppi.prod Ppi).real E2 := by
  classical
  let D : ℕ → Set Ω := fun m ↦ piece m \ ⋃ j < m, piece j
  have hD_meas : ∀ m, MeasurableSet (D m) := fun m ↦
    (hpiece m).diff (MeasurableSet.iUnion fun j ↦ MeasurableSet.iUnion fun _ ↦ hpiece j)
  have hD_disj : Pairwise fun i j ↦ Disjoint (D i) (D j) := fun i j hij ↦
    Set.disjoint_left.mpr fun x hxi hxj ↦ by
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact hxj.2 (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨hlt, hxi.1⟩⟩)
      · exact hxi.2 (Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨hgt, hxj.1⟩⟩)
  have hU_eq : (⋃ m : ℕ, piece m) = ⋃ m : ℕ, D m := by
    ext x
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨m, hm⟩
      have hex : ∃ i : ℕ, x ∈ piece i := ⟨m, hm⟩
      let k := Nat.find hex
      exact ⟨k, Nat.find_spec hex, fun hmem ↦ by
        obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hmem
        obtain ⟨hjk, hjx⟩ := Set.mem_iUnion.mp hj
        exact Nat.find_min hex hjk hjx⟩
    · rintro ⟨m, hm, _⟩
      exact ⟨m, hm⟩
  have hm_step : ∀ m : ℕ, Ppi (D m) * (1 / 2 : ℝ≥0∞) ≤
      (Ppi.prod Ppi) (E2 ∩ (D m ×ˢ Set.univ)) := fun m ↦ by
    by_cases hne : (D m).Nonempty
    · obtain ⟨G_m, hGm_prob, hrect_sub⟩ := hstep m hne
      have hGm_enn : (1 / 2 : ℝ≥0∞) ≤ Ppi G_m := by
        rw [← ENNReal.ofReal_toReal (measure_ne_top Ppi G_m), ← measureReal_def,
          half_eq_ofReal_half]
        exact ENNReal.ofReal_le_ofReal hGm_prob
      calc Ppi (D m) * (1 / 2 : ℝ≥0∞)
          ≤ Ppi (D m) * Ppi G_m := by gcongr
        _ = (Ppi.prod Ppi) (D m ×ˢ G_m) := (Measure.prod_prod (D m) G_m).symm
        _ ≤ (Ppi.prod Ppi) (E2 ∩ (D m ×ˢ Set.univ)) := measure_mono hrect_sub
    · rw [Set.not_nonempty_iff_eq_empty.mp hne]; simp
  have htsum_lhs : Ppi (⋃ m : ℕ, piece m) * (1 / 2 : ℝ≥0∞) =
      ∑' m : ℕ, Ppi (D m) * (1 / 2 : ℝ≥0∞) := by
    rw [hU_eq, measure_iUnion hD_disj hD_meas, ENNReal.tsum_mul_right]
  have htsum_rhs : (∑' m : ℕ, (Ppi.prod Ppi) (E2 ∩ (D m ×ˢ Set.univ))) ≤ (Ppi.prod Ppi) E2 := by
    have hdisj_rect : Pairwise fun i j ↦
        Disjoint (E2 ∩ (D i ×ˢ Set.univ)) (E2 ∩ (D j ×ˢ Set.univ)) :=
      fun i j hij ↦ Set.disjoint_left.mpr fun p hp1 hp2 ↦
        Set.disjoint_left.mp (hD_disj hij) hp1.2.1 hp2.2.1
    have h_eq_un : (⋃ m : ℕ, E2 ∩ (D m ×ˢ Set.univ)) =
        E2 ∩ ((⋃ m : ℕ, piece m) ×ˢ Set.univ) := by
      rw [← Set.inter_iUnion, ← Set.iUnion_prod_const, hU_eq]
    rw [← measure_iUnion hdisj_rect (fun m ↦ hE2.inter ((hD_meas m).prod MeasurableSet.univ)),
      h_eq_un]
    exact measure_mono Set.inter_subset_left
  have h_enn : Ppi (⋃ m : ℕ, piece m) * (1 / 2 : ℝ≥0∞) ≤ (Ppi.prod Ppi) E2 :=
    htsum_lhs.symm ▸ (tsum_le_tsum hm_step).trans htsum_rhs
  have h_real : Ppi.real (⋃ m : ℕ, piece m) * (1 / 2 : ℝ) ≤ (Ppi.prod Ppi).real E2 := by
    have h := ENNReal.toReal_mono (measure_ne_top _ _) h_enn
    rwa [ENNReal.toReal_mul, half_eq_ofReal_half,
      ENNReal.toReal_ofReal (by norm_num), ← measureReal_def, ← measureReal_def] at h
  linarith

end Helpers

/-! ### 4. Normalized Vapnik–Chervonenkis Inequalities -/

section RelativeVCBounds

/-- **Normalized Vapnik inequality (lower relative tail)** for a countable measurable set class:
with probability at least `1 - δ`, every `C ∈ 𝒞` satisfies
`P.real C - √(4 * P.real C * log(4 * S / δ) / n) ≤ empiricalExpectation x (C.indicator 1)`. -/
theorem measureReal_exists_empirical_lt_relative_le_of_growth {α : Type*} [MeasurableSpace α]
    (P : Measure α) [IsProbabilityMeasure P] {n : ℕ} (hn : 1 ≤ n) {𝒞 : Set (Set α)}
    (hcount : 𝒞.Countable) (hmeas : ∀ C ∈ 𝒞, MeasurableSet C) {S : ℕ} (hS_pos : 1 ≤ S)
    (hS : growthFunction 𝒞 (2 * n) ≤ S) {δ : ℝ} (hδ0 : 0 < δ) :
    (Measure.pi fun _ : Fin n ↦ P).real { x : Fin n → α |
      ∃ C ∈ 𝒞, empiricalExpectation x (C.indicator (1 : α → ℝ)) <
        P.real C - √(4 * P.real C * Real.log (4 * (S : ℝ) / δ) / n) } ≤ δ := by
  by_cases hδ1 : 1 < δ
  · exact measureReal_le_one.trans hδ1.le
  · push Not at hδ1
    classical
    let Ppi := Measure.pi fun _ : Fin n ↦ P
    let L : ℝ := Real.log (4 * (S : ℝ) / δ)
    let c : ℝ := √(4 * L)
    have h4L : (5 : ℝ) < 4 * L := by
      have hS1 : (1 : ℝ) ≤ S := by exact_mod_cast hS_pos
      have hge4 : (4 : ℝ) ≤ 4 * (S : ℝ) / δ := (le_div_iff₀ hδ0).mpr (by nlinarith)
      exact four_log_four_gt_five.trans_le
        (mul_le_mul_of_nonneg_left (Real.log_le_log (by norm_num) hge4) (by norm_num))
    have hL0 : 0 < L := by linarith
    have hc_sq : c ^ 2 = 4 * L := Real.sq_sqrt (by linarith)
    have hc0 : 0 ≤ c := Real.sqrt_nonneg _
    have hc2_ge5 : (5 : ℝ) ≤ c ^ 2 := by linarith
    let A : Set (Fin n → α) := { x |
      ∃ C ∈ 𝒞, empiricalExpectation x (C.indicator (1 : α → ℝ)) <
        P.real C - √(4 * P.real C * L / n) }
    rcases 𝒞.eq_empty_or_nonempty with rfl | h𝒞_ne
    · simp only [Set.mem_empty_iff_false, false_and, exists_const, Set.ofPred_false,
        measureReal_empty]
      exact hδ0.le
    · obtain ⟨g, rfl⟩ := hcount.exists_eq_range h𝒞_ne
      let piece : ℕ → Set (Fin n → α) := fun m ↦ { x |
        empiricalExpectation x ((g m).indicator (1 : α → ℝ)) <
          P.real (g m) - √(4 * P.real (g m) * L / n) }
      have hpiece_meas : ∀ m, MeasurableSet (piece m) := fun m ↦
        measurableSet_lt (measurable_empiricalExpectation
          (measurable_one.indicator (hmeas (g m) ⟨m, rfl⟩))) measurable_const
      have hA_eq : A = ⋃ m : ℕ, piece m := by
        ext x
        simp only [A, piece, Set.mem_ofPred_eq, Set.mem_range, Set.mem_iUnion]
        exact ⟨fun ⟨_, ⟨m, rfl⟩, hm⟩ ↦ ⟨m, hm⟩, fun ⟨m, hm⟩ ↦ ⟨g m, ⟨m, rfl⟩, hm⟩⟩
      let E2 : Set ((Fin n → α) × (Fin n → α)) := { p |
        ∃ C ∈ Set.range g, ∃ k₁ k₂ : ℕ,
          k₁ = (∑ i : Fin n, C.indicator (1 : α → ℕ) (p.1 i)) ∧
          k₂ = (∑ i : Fin n, C.indicator (1 : α → ℕ) (p.2 i)) ∧
          0 < k₁ + k₂ ∧ 2 * L * ((k₁ : ℝ) + k₂) ≤ ((k₂ : ℝ) - k₁) ^ 2 ∧ (k₁ : ℝ) ≤ k₂ }
      have hE2_meas : MeasurableSet E2 := by
        simpa [E2] using measurableSet_symm_pair_trace (n := n) hcount hmeas L false
      have hstep : ∀ m : ℕ, (piece m \ ⋃ j < m, piece j).Nonempty →
          ∃ G_m : Set (Fin n → α), (1 / 2 : ℝ) ≤ Ppi.real G_m ∧
            (piece m \ ⋃ j < m, piece j) ×ˢ G_m ⊆
              E2 ∩ ((piece m \ ⋃ j < m, piece j) ×ˢ Set.univ) := fun m ⟨x₀, hx₀⟩ ↦ by
        have hx₀_piece : empiricalExpectation x₀ ((g m).indicator (1 : α → ℝ)) <
            P.real (g m) - √(4 * P.real (g m) * L / n) := hx₀.1
        have hp_nn : 0 ≤ P.real (g m) := measureReal_nonneg
        have hsqrt_lt : √(4 * P.real (g m) * L / n) < P.real (g m) := by
          have hemp_nn : 0 ≤ empiricalExpectation x₀ ((g m).indicator (1 : α → ℝ)) := by
            rw [empiricalExpectation_indicator_eq_div hn]
            positivity
          linarith
        have hp_gt : c ^ 2 / n < P.real (g m) := by
          have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
          have hsq : 4 * P.real (g m) * L / n < P.real (g m) ^ 2 := by
            have := pow_lt_pow_left₀ hsqrt_lt (Real.sqrt_nonneg _) two_ne_zero
            rwa [Real.sq_sqrt (by positivity)] at this
          rw [hc_sq, div_lt_iff₀ hn_pos]
          have hmul := (div_lt_iff₀ hn_pos).mp hsq
          have hp_pos : 0 < P.real (g m) := lt_of_le_of_lt (Real.sqrt_nonneg _) hsqrt_lt
          exact lt_of_mul_lt_mul_left
            (by linarith : P.real (g m) * (4 * L) < P.real (g m) * (P.real (g m) * n))
            hp_pos.le
        let G_m : Set (Fin n → α) := { x' |
          P.real (g m) - 1 / (n : ℝ) ≤ empiricalExpectation x' ((g m).indicator (1 : α → ℝ)) }
        refine ⟨G_m, ?_, ?_⟩
        · let pI : unitInterval := ⟨P.real (g m), measureReal_nonneg, measureReal_le_one⟩
          have hlaw := hasLaw_count_pi P n (hmeas (g m) ⟨m, rfl⟩)
          have hmed := binomial_real_Ici_floor_ge_half n pI
          have hsub : { x' : Fin n → α | ⌊(n : ℝ) * P.real (g m)⌋₊ ≤
              ∑ i : Fin n, (g m).indicator (1 : α → ℕ) (x' i) } ⊆ G_m := fun x' hx' ↦ by
            change P.real (g m) - 1 / (n : ℝ) ≤
              empiricalExpectation x' ((g m).indicator (1 : α → ℝ))
            rw [empiricalExpectation_indicator_eq_div hn]
            have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
            have hfl : (n : ℝ) * P.real (g m) - 1 <
                ((∑ i : Fin n, (g m).indicator (1 : α → ℕ) (x' i) : ℕ) : ℝ) :=
              (Nat.sub_one_lt_floor _).trans_le (Nat.cast_le.mpr hx')
            rw [le_div_iff₀ hn_pos, sub_mul, div_mul_cancel₀ (1 : ℝ) hn_pos.ne']
            linarith
          have hmeas_ev : Ppi.real { x' : Fin n → α | ⌊(n : ℝ) * P.real (g m)⌋₊ ≤
              ∑ i : Fin n, (g m).indicator (1 : α → ℕ) (x' i) } =
              Bin(n, pI).real (Set.Ici ⌊(n : ℝ) * (pI : ℝ)⌋₊) := by
            rw [hlaw.measureReal_eq measurableSet_Ici]
            rfl
          exact (hmed.trans_eq hmeas_ev.symm).trans (measureReal_mono hsub (measure_ne_top _ _))
        · rintro ⟨x₁, x₂⟩ ⟨hx₁, hx₂⟩
          refine ⟨?_, hx₁, trivial⟩
          let k₁ := ∑ i : Fin n, (g m).indicator (1 : α → ℕ) (x₁ i)
          let k₂ := ∑ i : Fin n, (g m).indicator (1 : α → ℕ) (x₂ i)
          have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
          let rx : ℝ := √((n : ℝ) * P.real (g m))
          have hrx_gt : c < rx := by
            rw [← Real.sqrt_sq hc0]
            exact Real.sqrt_lt_sqrt (sq_nonneg c) ((div_lt_iff₀' hn_pos).mp hp_gt)
          have hrx_sq : rx ^ 2 = (n : ℝ) * P.real (g m) := Real.sq_sqrt (by positivity)
          have hk₁_lt : (k₁ : ℝ) < rx ^ 2 - c * rx := by
            have h1 := hx₁.1
            change empiricalExpectation x₁ ((g m).indicator 1) <
              P.real (g m) - √(4 * P.real (g m) * L / n) at h1
            rw [empiricalExpectation_indicator_eq_div hn] at h1
            have hmul := (div_lt_iff₀ hn_pos).mp h1
            have hc_rx : c * rx = (n : ℝ) * √(4 * P.real (g m) * L / n) := by
              have h_eq : (4 * L) * ((n : ℝ) * P.real (g m)) =
                  (n : ℝ) ^ 2 * (4 * P.real (g m) * L / n) := by
                field_simp [hn_pos.ne']
              dsimp [c, rx]
              rw [← Real.sqrt_mul (by positivity), h_eq,
                Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hn_pos.le]
            linarith
          have hk₂_ge : rx ^ 2 - 1 ≤ (k₂ : ℝ) := by
            change P.real (g m) - 1 / (n : ℝ) ≤
              empiricalExpectation x₂ ((g m).indicator 1) at hx₂
            rw [empiricalExpectation_indicator_eq_div hn] at hx₂
            have hmul := (le_div_iff₀ hn_pos).mp hx₂
            rw [sub_mul, div_mul_cancel₀ (1 : ℝ) hn_pos.ne'] at hmul
            linarith
          have h_pos_diff : 0 < (k₂ : ℝ) - k₁ := by
            have : 1 < c * rx := by nlinarith [hc2_ge5, hrx_gt]
            linarith
          have hk_le : (k₁ : ℝ) ≤ k₂ := by linarith
          have hk_pos : 0 < k₁ + k₂ := by
            have : (0 : ℝ) < (k₁ : ℝ) + k₂ := by linarith [Nat.cast_nonneg (α := ℝ) k₁]
            exact_mod_cast this
          have halg := algebraic_lower_ratio hc0 hc2_ge5 hrx_gt hk₁_lt.le hk₂_ge
          rw [hc_sq] at halg
          have h4L_le : 2 * L * ((k₁ : ℝ) + k₂) ≤ ((k₂ : ℝ) - k₁) ^ 2 := by linarith
          exact ⟨g m, ⟨m, rfl⟩, k₁, k₂, rfl, rfl, hk_pos, h4L_le, hk_le⟩
      have h_real := hA_eq ▸
        measureReal_iUnion_le_two_mul_prod_of_symm Ppi piece hpiece_meas E2 hE2_meas hstep
      have hE2_sym := symmetrization_rademacher_bound P hn hcount hmeas hS_pos hS hδ0 hδ1
      change (Ppi.prod Ppi).real E2 ≤ δ / 4 at hE2_sym
      linarith

/-- **Normalized Vapnik inequality (linear form)**: with probability at least `1 - δ`, every
`C ∈ 𝒞` satisfies
`P.real C ≤ (4 / n) * log(4 * S / δ) + 2 * empiricalExpectation x (C.indicator 1)`. -/
theorem measureReal_exists_real_gt_add_two_mul_empirical_le_of_growth {α : Type*}
    [MeasurableSpace α] (P : Measure α) [IsProbabilityMeasure P] {n : ℕ} (hn : 1 ≤ n)
    {𝒞 : Set (Set α)} (hcount : 𝒞.Countable) (hmeas : ∀ C ∈ 𝒞, MeasurableSet C) {S : ℕ}
    (hS_pos : 1 ≤ S) (hS : growthFunction 𝒞 (2 * n) ≤ S) {δ : ℝ} (hδ0 : 0 < δ) :
    (Measure.pi fun _ : Fin n ↦ P).real { x : Fin n → α |
      ∃ C ∈ 𝒞, (4 : ℝ) / n * Real.log (4 * (S : ℝ) / δ) +
        2 * empiricalExpectation x (C.indicator (1 : α → ℝ)) < P.real C } ≤ δ := by
  by_cases hδ1 : 1 < δ
  · exact measureReal_le_one.trans hδ1.le
  · push Not at hδ1
    let L : ℝ := Real.log (4 * (S : ℝ) / δ)
    have hL_nn : 0 ≤ L := by
      dsimp [L]
      refine Real.log_nonneg ?_
      have hS1 : (1 : ℝ) ≤ S := by exact_mod_cast hS_pos
      exact (le_div_iff₀ hδ0).mpr (by nlinarith)
    have hsub : { x : Fin n → α | ∃ C ∈ 𝒞, (4 : ℝ) / n * L +
        2 * empiricalExpectation x (C.indicator (1 : α → ℝ)) < P.real C } ⊆
        { x : Fin n → α | ∃ C ∈ 𝒞, empiricalExpectation x (C.indicator (1 : α → ℝ)) <
          P.real C - √(4 * P.real C * L / n) } := by
      rintro x ⟨C, hC, hlt⟩
      refine ⟨C, hC, ?_⟩
      let u : ℝ := √(P.real C)
      let a : ℝ := √(4 * L / n)
      let b : ℝ := empiricalExpectation x (C.indicator (1 : α → ℝ))
      have hu_nn : 0 ≤ u := Real.sqrt_nonneg _
      have ha_nn : 0 ≤ a := Real.sqrt_nonneg _
      have hu_sq : u ^ 2 = P.real C := Real.sq_sqrt measureReal_nonneg
      have ha_sq : a ^ 2 = 4 * L / n := Real.sq_sqrt (by positivity)
      have h_mul : √(4 * P.real C * L / n) = a * u := by
        dsimp [a, u]
        rw [← Real.sqrt_mul (by positivity)]
        congr 1; ring
      rw [h_mul, ← hu_sq]
      by_contra hge
      push Not at hge
      have hquad : u ^ 2 - a * u - b ≤ 0 := by linarith
      have h_sq_nn : 0 ≤ (u - a) ^ 2 := sq_nonneg _
      have h_fin : P.real C ≤ (4 : ℝ) / n * L + 2 * b := by
        rw [← hu_sq]
        have : a ^ 2 = (4 : ℝ) / n * L := by rw [ha_sq]; ring
        nlinarith [hquad, h_sq_nn]
      exact not_le.mpr hlt h_fin
    exact (measureReal_mono hsub).trans
      (measureReal_exists_empirical_lt_relative_le_of_growth P hn hcount hmeas hS_pos hS hδ0)

/-- **Normalized Vapnik inequality (upper relative tail)** for a countable measurable set class:
with probability at least `1 - δ`, every `C ∈ 𝒞` satisfies
`e - √(4 * e * log(4 * S / δ) / n) ≤ P.real C`, where
`e = empiricalExpectation x (C.indicator 1)`. -/
theorem measureReal_exists_real_lt_empirical_relative_le_of_growth {α : Type*} [MeasurableSpace α]
    (P : Measure α) [IsProbabilityMeasure P] {n : ℕ} (hn : 1 ≤ n) {𝒞 : Set (Set α)}
    (hcount : 𝒞.Countable) (hmeas : ∀ C ∈ 𝒞, MeasurableSet C) {S : ℕ} (hS_pos : 1 ≤ S)
    (hS : growthFunction 𝒞 (2 * n) ≤ S) {δ : ℝ} (hδ0 : 0 < δ) :
    (Measure.pi fun _ : Fin n ↦ P).real { x : Fin n → α |
      ∃ C ∈ 𝒞, P.real C < empiricalExpectation x (C.indicator (1 : α → ℝ)) -
        √(4 * empiricalExpectation x (C.indicator (1 : α → ℝ)) * Real.log (4 * (S : ℝ) / δ) / n) } ≤
      δ := by
  by_cases hδ1 : 1 < δ
  · exact measureReal_le_one.trans hδ1.le
  · push Not at hδ1
    classical
    let Ppi := Measure.pi fun _ : Fin n ↦ P
    let L : ℝ := Real.log (4 * (S : ℝ) / δ)
    let c : ℝ := √(4 * L)
    have h4L : (5 : ℝ) < 4 * L := by
      have hS1 : (1 : ℝ) ≤ S := by exact_mod_cast hS_pos
      have hge4 : (4 : ℝ) ≤ 4 * (S : ℝ) / δ := (le_div_iff₀ hδ0).mpr (by nlinarith)
      exact four_log_four_gt_five.trans_le
        (mul_le_mul_of_nonneg_left (Real.log_le_log (by norm_num) hge4) (by norm_num))
    have hL0 : 0 < L := by linarith
    have hc_sq : c ^ 2 = 4 * L := Real.sq_sqrt (by linarith)
    have hc0 : 0 < c := Real.sqrt_pos.mpr (by linarith)
    have hc2_ge5 : (5 : ℝ) ≤ c ^ 2 := by linarith
    let A : Set (Fin n → α) := { x |
      ∃ C ∈ 𝒞, P.real C < empiricalExpectation x (C.indicator (1 : α → ℝ)) -
        √(4 * empiricalExpectation x (C.indicator (1 : α → ℝ)) * L / n) }
    rcases 𝒞.eq_empty_or_nonempty with rfl | h𝒞_ne
    · simp only [Set.mem_empty_iff_false, false_and, exists_const, Set.ofPred_false,
        measureReal_empty]
      exact hδ0.le
    · obtain ⟨g, rfl⟩ := hcount.exists_eq_range h𝒞_ne
      let piece : ℕ → Set (Fin n → α) := fun m ↦ { x |
        P.real (g m) < empiricalExpectation x ((g m).indicator (1 : α → ℝ)) -
          √(4 * empiricalExpectation x ((g m).indicator (1 : α → ℝ)) * L / n) }
      have hpiece_meas : ∀ m, MeasurableSet (piece m) := fun m ↦ by
        dsimp [piece]
        have hm := measurable_empiricalExpectation (κ := Fin n)
          (measurable_one.indicator (hmeas (g m) ⟨m, rfl⟩))
        exact measurableSet_lt measurable_const
          (hm.sub (((measurable_const.mul hm).mul measurable_const).div_const _ |>.sqrt))
      have hA_eq : A = ⋃ m : ℕ, piece m := by
        ext x
        simp only [A, piece, Set.mem_ofPred_eq, Set.mem_range, Set.mem_iUnion]
        exact ⟨fun ⟨_, ⟨m, rfl⟩, hm⟩ ↦ ⟨m, hm⟩, fun ⟨m, hm⟩ ↦ ⟨g m, ⟨m, rfl⟩, hm⟩⟩
      let E2 : Set ((Fin n → α) × (Fin n → α)) := { p |
        ∃ C ∈ Set.range g, ∃ k₁ k₂ : ℕ,
          k₁ = (∑ i : Fin n, C.indicator (1 : α → ℕ) (p.1 i)) ∧
          k₂ = (∑ i : Fin n, C.indicator (1 : α → ℕ) (p.2 i)) ∧
          0 < k₁ + k₂ ∧ 2 * L * ((k₁ : ℝ) + k₂) ≤ ((k₂ : ℝ) - k₁) ^ 2 ∧ (k₂ : ℝ) ≤ k₁ }
      have hE2_meas : MeasurableSet E2 := by
        simpa [E2] using measurableSet_symm_pair_trace (n := n) hcount hmeas L true
      have hstep : ∀ m : ℕ, (piece m \ ⋃ j < m, piece j).Nonempty →
          ∃ G_m : Set (Fin n → α), (1 / 2 : ℝ) ≤ Ppi.real G_m ∧
            (piece m \ ⋃ j < m, piece j) ×ˢ G_m ⊆
              E2 ∩ ((piece m \ ⋃ j < m, piece j) ×ˢ Set.univ) := fun m _ ↦ by
        let G_m : Set (Fin n → α) := { x' |
          empiricalExpectation x' ((g m).indicator (1 : α → ℝ)) ≤ P.real (g m) + 1 / (n : ℝ) }
        refine ⟨G_m, ?_, ?_⟩
        · let pI : unitInterval := ⟨P.real (g m), measureReal_nonneg, measureReal_le_one⟩
          have hlaw := hasLaw_count_pi P n (hmeas (g m) ⟨m, rfl⟩)
          have hmed := binomial_real_Iic_ceil_ge_half n pI
          have hsub : { x' : Fin n → α |
              ∑ i : Fin n, (g m).indicator (1 : α → ℕ) (x' i) ≤ ⌈(n : ℝ) * P.real (g m)⌉₊ } ⊆
              G_m := fun x' hx' ↦ by
            change empiricalExpectation x' ((g m).indicator (1 : α → ℝ)) ≤
              P.real (g m) + 1 / (n : ℝ)
            rw [empiricalExpectation_indicator_eq_div hn]
            have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
            have hce : ((∑ i : Fin n, (g m).indicator (1 : α → ℕ) (x' i) : ℕ) : ℝ) <
                (n : ℝ) * P.real (g m) + 1 :=
              (Nat.cast_le (α := ℝ).mpr hx').trans_lt
                (Nat.ceil_lt_add_one (mul_nonneg (Nat.cast_nonneg n) measureReal_nonneg))
            rw [div_le_iff₀ hn_pos, add_mul, div_mul_cancel₀ (1 : ℝ) hn_pos.ne']
            linarith
          have hmeas_ev : Ppi.real { x' : Fin n → α |
              ∑ i : Fin n, (g m).indicator (1 : α → ℕ) (x' i) ≤ ⌈(n : ℝ) * P.real (g m)⌉₊ } =
              Bin(n, pI).real (Set.Iic ⌈(n : ℝ) * (pI : ℝ)⌉₊) := by
            rw [hlaw.measureReal_eq measurableSet_Iic]
            rfl
          exact (hmed.trans_eq hmeas_ev.symm).trans (measureReal_mono hsub (measure_ne_top _ _))
        · rintro ⟨x₁, x₂⟩ ⟨hx₁, hx₂⟩
          refine ⟨?_, hx₁, trivial⟩
          let k₁ := ∑ i : Fin n, (g m).indicator (1 : α → ℕ) (x₁ i)
          let k₂ := ∑ i : Fin n, (g m).indicator (1 : α → ℕ) (x₂ i)
          have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
          have hemp1 : empiricalExpectation x₁ ((g m).indicator (1 : α → ℝ)) = (k₁ : ℝ) / n :=
            empiricalExpectation_indicator_eq_div hn x₁ (g m)
          have h1 : P.real (g m) < (k₁ : ℝ) / n - √(4 * ((k₁ : ℝ) / n) * L / n) := by
            have hx1p := hx₁.1
            dsimp [piece] at hx1p
            rwa [hemp1] at hx1p
          have hsqrt_lt : √(4 * ((k₁ : ℝ) / n) * L / n) < (k₁ : ℝ) / n := by
            linarith [measureReal_nonneg (μ := P) (s := g m)]
          have hk1_gt : c ^ 2 < (k₁ : ℝ) := by
            have hsq := pow_lt_pow_left₀ hsqrt_lt (Real.sqrt_nonneg _) two_ne_zero
            rw [Real.sq_sqrt (by positivity)] at hsq
            have hk1_pos : (0 : ℝ) < k₁ := by
              by_contra hle
              have hk0 : (k₁ : ℝ) = 0 := le_antisymm (not_lt.mp hle) (Nat.cast_nonneg _)
              simp [hk0] at hsqrt_lt
            rw [hc_sq]
            have hmul := (div_lt_iff₀ hn_pos).mp hsq
            have h_pos : (0 : ℝ) < (k₁ : ℝ) / n := div_pos hk1_pos hn_pos
            have h_div : 4 * L < ((k₁ : ℝ) / n) * n :=
              lt_of_mul_lt_mul_left
                (by linarith : ((k₁ : ℝ) / n) * (4 * L) < ((k₁ : ℝ) / n) * (((k₁ : ℝ) / n) * n))
                h_pos.le
            rwa [div_mul_cancel₀ _ hn_pos.ne'] at h_div
          let y : ℝ := √(k₁ : ℝ)
          have hy_gt : c < y := by
            rw [← Real.sqrt_sq hc0.le]
            exact Real.sqrt_lt_sqrt (sq_nonneg c) hk1_gt
          have hy_sq : y ^ 2 = (k₁ : ℝ) := Real.sq_sqrt (Nat.cast_nonneg k₁)
          have hc_y : c * y = (n : ℝ) * √(4 * ((k₁ : ℝ) / n) * L / n) := by
            have h_eq : (4 * L) * (k₁ : ℝ) = (n : ℝ) ^ 2 * (4 * ((k₁ : ℝ) / n) * L / n) := by
              field_simp [hn_pos.ne']
            dsimp [c, y]
            rw [← Real.sqrt_mul (by positivity), h_eq,
              Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hn_pos.le]
          have hp_lt : (n : ℝ) * P.real (g m) < y ^ 2 - c * y := by
            have := mul_lt_mul_of_pos_left h1 hn_pos
            rw [mul_sub, mul_div_cancel₀ _ hn_pos.ne', ← hc_y, ← hy_sq] at this
            exact this
          have hk₂_le : (k₂ : ℝ) ≤ (n : ℝ) * P.real (g m) + 1 := by
            change empiricalExpectation x₂ ((g m).indicator 1) ≤ P.real (g m) + 1 / (n : ℝ) at hx₂
            rw [empiricalExpectation_indicator_eq_div hn] at hx₂
            have hmul := (div_le_iff₀ hn_pos).mp hx₂
            rw [add_mul, div_mul_cancel₀ (1 : ℝ) hn_pos.ne'] at hmul
            dsimp [k₂]; linarith
          have h1_diff : c * y - 1 ≤ (k₁ : ℝ) - k₂ := by linarith
          have h2_sum : (k₁ : ℝ) + k₂ ≤ 2 * y ^ 2 - c * y + 1 := by linarith
          have hk_sub_pos : 0 < (k₁ : ℝ) - k₂ := by
            have : 1 < c * y := by nlinarith
            linarith
          have hk_le : (k₂ : ℝ) ≤ k₁ := by linarith
          have hk_pos : 0 < k₁ + k₂ := by
            have : (0 : ℝ) < (k₁ : ℝ) + k₂ := by linarith [Nat.cast_nonneg (α := ℝ) k₂]
            exact_mod_cast this
          have halg := algebraic_upper_ratio hc0 hc2_ge5 hy_gt
          rw [hc_sq] at halg
          have hsq1 : (c * y - 1) ^ 2 ≤ ((k₁ : ℝ) - k₂) ^ 2 :=
            pow_le_pow_left₀ (by nlinarith) h1_diff 2
          have h4L_le : 2 * L * ((k₁ : ℝ) + k₂) ≤ ((k₂ : ℝ) - k₁) ^ 2 := by
            have h2L : 2 * L * ((k₁ : ℝ) + k₂) ≤ 2 * L * (2 * y ^ 2 - c * y + 1) :=
              mul_le_mul_of_nonneg_left h2_sum (by linarith)
            rw [show ((k₂ : ℝ) - k₁) ^ 2 = ((k₁ : ℝ) - k₂) ^ 2 by ring]
            linarith
          exact ⟨g m, ⟨m, rfl⟩, k₁, k₂, rfl, rfl, hk_pos, h4L_le, hk_le⟩
      have h_real := hA_eq ▸
        measureReal_iUnion_le_two_mul_prod_of_symm Ppi piece hpiece_meas E2 hE2_meas hstep
      have h_swap_E2 : (Ppi.prod Ppi).real E2 =
          (Ppi.prod Ppi).real { p : (Fin n → α) × (Fin n → α) |
            ∃ C ∈ Set.range g, ∃ k₁ k₂ : ℕ,
              k₁ = (∑ i : Fin n, C.indicator (1 : α → ℕ) (p.1 i)) ∧
              k₂ = (∑ i : Fin n, C.indicator (1 : α → ℕ) (p.2 i)) ∧
              0 < k₁ + k₂ ∧ 2 * L * ((k₁ : ℝ) + k₂) ≤ ((k₂ : ℝ) - k₁) ^ 2 ∧ (k₁ : ℝ) ≤ k₂ } := by
        have hpre : Prod.swap ⁻¹' E2 = { p : (Fin n → α) × (Fin n → α) |
            ∃ C ∈ Set.range g, ∃ k₁ k₂ : ℕ,
              k₁ = (∑ i : Fin n, C.indicator (1 : α → ℕ) (p.1 i)) ∧
              k₂ = (∑ i : Fin n, C.indicator (1 : α → ℕ) (p.2 i)) ∧
              0 < k₁ + k₂ ∧ 2 * L * ((k₁ : ℝ) + k₂) ≤ ((k₂ : ℝ) - k₁) ^ 2 ∧ (k₁ : ℝ) ≤ k₂ } := by
          ext ⟨p₁, p₂⟩
          simp only [Set.mem_preimage, Prod.swap_prod_mk, E2, Set.mem_ofPred_eq]
          constructor
          · rintro ⟨C, hC, _, _, rfl, rfl, h1, h2, h3⟩
            refine ⟨C, hC, _, _, rfl, rfl, by omega, ?_, h3⟩
            exact (le_of_eq (by ring)).trans (h2.trans_eq (by ring))
          · rintro ⟨C, hC, _, _, rfl, rfl, h1, h2, h3⟩
            refine ⟨C, hC, _, _, rfl, rfl, by omega, ?_, h3⟩
            exact (le_of_eq (by ring)).trans (h2.trans_eq (by ring))
        rw [measureReal_def, ← Measure.measurePreserving_swap.measure_preimage
          hE2_meas.nullMeasurableSet, hpre, ← measureReal_def]
      have hsym := symmetrization_rademacher_bound P hn hcount hmeas hS_pos hS hδ0 hδ1
      dsimp only at hsym
      rw [← h_swap_E2] at hsym
      linarith

private lemma one_le_two_mul_add_one_pow (n d : ℕ) : 1 ≤ (2 * n + 1) ^ d :=
  one_le_pow₀ (by omega)

/-- **Normalized Vapnik inequality (factored lower relative tail)** under `HasVCDimLe 𝒞 d` for
countable measurable families: with `P^n`-probability at least `1 - δ`, every `C ∈ 𝒞` satisfies
`P.real C * (1 - √(4 * log(4 * (2 * n + 1)^d / δ) / (n * P.real C)))` is at most
`empiricalExpectation x (C.indicator 1)`. -/
theorem HasVCDimLe.measureReal_forall_empirical_ge_relative {α : Type*} [MeasurableSpace α]
    (P : Measure α) [IsProbabilityMeasure P] {n d : ℕ} (hn : 1 ≤ n) {𝒞 : Set (Set α)}
    (hvc : HasVCDimLe 𝒞 d) (hcount : 𝒞.Countable) (hmeas : ∀ C ∈ 𝒞, MeasurableSet C)
    {δ : ℝ} (hδ0 : 0 < δ) :
    1 - δ ≤ (Measure.pi fun _ : Fin n ↦ P).real { x : Fin n → α |
      ∀ C ∈ 𝒞, P.real C * (1 - √(4 * Real.log (4 * ((2 * n + 1 : ℕ) : ℝ) ^ d / δ) /
        (n * P.real C))) ≤ empiricalExpectation x (C.indicator (1 : α → ℝ)) } := by
  let S := (2 * n + 1) ^ d
  have hS_pos : 1 ≤ S := one_le_two_mul_add_one_pow n d
  have hS : growthFunction 𝒞 (2 * n) ≤ S := hvc.growthFunction_le_add_one_pow (2 * n)
  have hbound :=
    measureReal_exists_empirical_lt_relative_le_of_growth P hn hcount hmeas hS_pos hS hδ0
  let B : Set (Fin n → α) := { x | ∃ C ∈ 𝒞, empiricalExpectation x (C.indicator (1 : α → ℝ)) <
    P.real C - √(4 * P.real C * Real.log (4 * (S : ℝ) / δ) / n) }
  have hB_meas : MeasurableSet B := measurableSet_exists_mem hcount _ fun C hC ↦ measurableSet_lt
    (measurable_empiricalExpectation (κ := Fin n) (measurable_one.indicator (hmeas C hC)))
    measurable_const
  have hcompl : Bᶜ ⊆ { x : Fin n → α | ∀ C ∈ 𝒞, P.real C * (1 -
      √(4 * Real.log (4 * ((2 * n + 1 : ℕ) : ℝ) ^ d / δ) / (n * P.real C))) ≤
        empiricalExpectation x (C.indicator (1 : α → ℝ)) } := fun x hx C hC ↦ by
    simp only [B, Set.mem_compl_iff, Set.mem_ofPred_eq, not_exists, not_and, not_lt] at hx
    have hle := hx C hC
    by_cases hp0 : P.real C = 0
    · simp only [hp0, zero_mul]
      rw [empiricalExpectation_indicator_eq_div hn]; positivity
    · have hp_pos : 0 < P.real C := lt_of_le_of_ne measureReal_nonneg (Ne.symm hp0)
      have heq := mul_one_sub_sqrt_div_eq hp_pos
        (k := 4 * Real.log (4 * ((2 * n + 1 : ℕ) : ℝ) ^ d / δ) / n)
      rw [div_div] at heq
      rw [heq, show P.real C * (4 * Real.log (4 * ((2 * n + 1 : ℕ) : ℝ) ^ d / δ) / n) =
        4 * P.real C * Real.log (4 * (S : ℝ) / δ) / n by dsimp [S]; push_cast; ring]
      exact hle
  have hP : 1 - δ ≤ (Measure.pi fun _ : Fin n ↦ P).real Bᶜ := by
    rw [probReal_compl_eq_one_sub hB_meas]; linarith
  exact hP.trans (measureReal_mono hcompl)

/-- **Normalized Vapnik inequality (linear form)** under `HasVCDimLe 𝒞 d` for countable measurable
families: with `P^n`-probability at least `1 - δ`, every `C ∈ 𝒞` satisfies
`P.real C ≤ (4 / n) * log(4 * (2 * n + 1)^d / δ) + 2 * empiricalExpectation x (C.indicator 1)`. -/
theorem HasVCDimLe.measureReal_forall_real_le_add_two_mul_empirical {α : Type*}
    [MeasurableSpace α] (P : Measure α) [IsProbabilityMeasure P] {n d : ℕ} (hn : 1 ≤ n)
    {𝒞 : Set (Set α)} (hvc : HasVCDimLe 𝒞 d) (hcount : 𝒞.Countable)
    (hmeas : ∀ C ∈ 𝒞, MeasurableSet C) {δ : ℝ} (hδ0 : 0 < δ) :
    1 - δ ≤ (Measure.pi fun _ : Fin n ↦ P).real { x : Fin n → α |
      ∀ C ∈ 𝒞, P.real C ≤ (4 : ℝ) / n * Real.log (4 * ((2 * n + 1 : ℕ) : ℝ) ^ d / δ) +
        2 * empiricalExpectation x (C.indicator (1 : α → ℝ)) } := by
  let S := (2 * n + 1) ^ d
  have hS_pos : 1 ≤ S := one_le_two_mul_add_one_pow n d
  have hS : growthFunction 𝒞 (2 * n) ≤ S := hvc.growthFunction_le_add_one_pow (2 * n)
  have hbound :=
    measureReal_exists_real_gt_add_two_mul_empirical_le_of_growth P hn hcount hmeas hS_pos hS hδ0
  let B : Set (Fin n → α) := { x | ∃ C ∈ 𝒞, (4 : ℝ) / n * Real.log (4 * (S : ℝ) / δ) +
    2 * empiricalExpectation x (C.indicator (1 : α → ℝ)) < P.real C }
  have hB_meas : MeasurableSet B := measurableSet_exists_mem hcount _ fun C hC ↦ measurableSet_lt
    (measurable_const.add (measurable_const.mul
      (measurable_empiricalExpectation (κ := Fin n) (measurable_one.indicator (hmeas C hC)))))
    measurable_const
  have hcompl : Bᶜ ⊆ { x : Fin n → α |
      ∀ C ∈ 𝒞, P.real C ≤ (4 : ℝ) / n * Real.log (4 * ((2 * n + 1 : ℕ) : ℝ) ^ d / δ) +
        2 * empiricalExpectation x (C.indicator (1 : α → ℝ)) } := fun x hx C hC ↦ by
    simp only [B, Set.mem_compl_iff, Set.mem_ofPred_eq, not_exists, not_and, not_lt] at hx
    simpa [S] using hx C hC
  have hP : 1 - δ ≤ (Measure.pi fun _ : Fin n ↦ P).real Bᶜ := by
    rw [probReal_compl_eq_one_sub hB_meas]; linarith
  exact hP.trans (measureReal_mono hcompl)

/-- **Normalized Vapnik inequality (factored upper relative tail)** under `HasVCDimLe 𝒞 d` for
countable measurable families: with `P^n`-probability at least `1 - δ`, every `C ∈ 𝒞` satisfies
`e * (1 - √(4 * log(4 * (2 * n + 1)^d / δ) / (n * e))) ≤ P.real C` where
`e = empiricalExpectation x (C.indicator 1)`. -/
theorem HasVCDimLe.measureReal_forall_real_ge_empirical_relative {α : Type*} [MeasurableSpace α]
    (P : Measure α) [IsProbabilityMeasure P] {n d : ℕ} (hn : 1 ≤ n) {𝒞 : Set (Set α)}
    (hvc : HasVCDimLe 𝒞 d) (hcount : 𝒞.Countable) (hmeas : ∀ C ∈ 𝒞, MeasurableSet C)
    {δ : ℝ} (hδ0 : 0 < δ) :
    1 - δ ≤ (Measure.pi fun _ : Fin n ↦ P).real { x : Fin n → α |
      ∀ C ∈ 𝒞, empiricalExpectation x (C.indicator (1 : α → ℝ)) * (1 -
        √(4 * Real.log (4 * ((2 * n + 1 : ℕ) : ℝ) ^ d / δ) /
          (n * empiricalExpectation x (C.indicator (1 : α → ℝ))))) ≤ P.real C } := by
  let S := (2 * n + 1) ^ d
  have hS_pos : 1 ≤ S := one_le_two_mul_add_one_pow n d
  have hS : growthFunction 𝒞 (2 * n) ≤ S := hvc.growthFunction_le_add_one_pow (2 * n)
  have hbound :=
    measureReal_exists_real_lt_empirical_relative_le_of_growth P hn hcount hmeas hS_pos hS hδ0
  let B : Set (Fin n → α) := { x | ∃ C ∈ 𝒞, P.real C <
    empiricalExpectation x (C.indicator (1 : α → ℝ)) -
      √(4 * empiricalExpectation x (C.indicator (1 : α → ℝ)) * Real.log (4 * (S : ℝ) / δ) / n) }
  have hB_meas : MeasurableSet B := measurableSet_exists_mem hcount _ fun C hC ↦ by
    have hm := measurable_empiricalExpectation (κ := Fin n) (measurable_one.indicator (hmeas C hC))
    exact measurableSet_lt measurable_const
      (hm.sub (((measurable_const.mul hm).mul measurable_const).div_const _ |>.sqrt))
  have hcompl : Bᶜ ⊆ { x : Fin n → α |
      ∀ C ∈ 𝒞, empiricalExpectation x (C.indicator (1 : α → ℝ)) * (1 -
        √(4 * Real.log (4 * ((2 * n + 1 : ℕ) : ℝ) ^ d / δ) /
          (n * empiricalExpectation x (C.indicator (1 : α → ℝ))))) ≤ P.real C } := by
    intro x hx C hC
    simp only [B, Set.mem_compl_iff, Set.mem_ofPred_eq, not_exists, not_and, not_lt] at hx
    have hle := hx C hC
    by_cases he0 : empiricalExpectation x (C.indicator (1 : α → ℝ)) = 0
    · simp [he0, measureReal_nonneg]
    · have hemp_nn : 0 ≤ empiricalExpectation x (C.indicator (1 : α → ℝ)) := by
        rw [empiricalExpectation_indicator_eq_div hn]; positivity
      have hemp_pos : 0 < empiricalExpectation x (C.indicator (1 : α → ℝ)) :=
        lt_of_le_of_ne hemp_nn (Ne.symm he0)
      have heq := mul_one_sub_sqrt_div_eq hemp_pos
        (k := 4 * Real.log (4 * ((2 * n + 1 : ℕ) : ℝ) ^ d / δ) / n)
      rw [div_div] at heq
      rw [heq, show empiricalExpectation x (C.indicator (1 : α → ℝ)) *
          (4 * Real.log (4 * ((2 * n + 1 : ℕ) : ℝ) ^ d / δ) / n) =
        4 * empiricalExpectation x (C.indicator (1 : α → ℝ)) *
          Real.log (4 * (S : ℝ) / δ) / n by dsimp [S]; push_cast; ring]
      exact hle
  have hP : 1 - δ ≤ (Measure.pi fun _ : Fin n ↦ P).real Bᶜ := by
    rw [probReal_compl_eq_one_sub hB_meas]; linarith
  exact hP.trans (measureReal_mono hcompl)

private lemma tendsto_measureReal_of_tendsto_indicator {α : Type*} [MeasurableSpace α]
    (P : Measure α) [IsProbabilityMeasure P] {u : ℕ → Set α} (hu : ∀ k, MeasurableSet (u k))
    {C : Set α} (hC : MeasurableSet C)
    (hlim : ∀ a, Tendsto (fun k ↦ (u k).indicator (1 : α → ℝ) a) atTop
      (𝓝 (C.indicator (1 : α → ℝ) a))) :
    Tendsto (fun k ↦ P.real (u k)) atTop (𝓝 (P.real C)) := by
  have h_eq : ∀ k, P.real (u k) = ∫ a, (u k).indicator (1 : α → ℝ) a ∂P := fun k ↦ by
    simpa [smul_eq_mul] using (integral_indicator_one (hu k)).symm
  have hC_eq : P.real C = ∫ a, C.indicator (1 : α → ℝ) a ∂P := by
    simpa [smul_eq_mul] using (integral_indicator_one hC).symm
  simp_rw [h_eq, hC_eq]
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
    (fun k ↦ (measurable_one.indicator (hu k)).aestronglyMeasurable) (integrable_const 1)
    (fun k ↦ ae_of_all P fun a ↦ ?_) (ae_of_all P hlim)
  by_cases ha : a ∈ u k <;> simp [ha]

private lemma eventuallyEq_empirical_of_tendsto_indicator {α : Type*} {n : ℕ}
    (x : Fin n → α) {u : ℕ → Set α} {C : Set α}
    (hlim : ∀ a, Tendsto (fun k ↦ (u k).indicator (1 : α → ℝ) a) atTop
      (𝓝 (C.indicator (1 : α → ℝ) a))) :
    ∀ᶠ k in atTop, empiricalExpectation x ((u k).indicator (1 : α → ℝ)) =
      empiricalExpectation x (C.indicator (1 : α → ℝ)) := by
  have hev : ∀ i : Fin n, ∀ᶠ k in atTop,
      (u k).indicator (1 : α → ℝ) (x i) = C.indicator (1 : α → ℝ) (x i) := fun i ↦ by
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp (hlim (x i)) (1 / 2) (by norm_num)
    refine eventually_atTop.mpr ⟨K, fun k hk ↦ ?_⟩
    have hd := hK k hk
    rw [Real.dist_eq] at hd
    by_cases h1 : x i ∈ u k <;> by_cases h2 : x i ∈ C <;> simp [h1, h2] at hd ⊢ <;> linarith
  filter_upwards [Filter.eventually_all.mpr hev] with k hk
  simp only [empiricalExpectation_def, hk]

/-- **Countable-approximable normalized Vapnik inequalities** (lower relative tail): returning an
explicit measurable event `E` of `P^n`-probability at least `1 - δ` on which the lower normalized
Vapnik bound holds across arbitrary, possibly uncountable `𝒞` with `HasCountableSetApprox 𝒞₀ 𝒞`,
`𝒞₀ ⊆ 𝒟`, and `HasVCDimLe 𝒟 d`. -/
theorem HasVCDimLe.measureReal_forall_empirical_ge_relative_of_approx {α : Type*}
    [MeasurableSpace α] (P : Measure α) [IsProbabilityMeasure P] {n d : ℕ} (hn : 1 ≤ n)
    {𝒞₀ 𝒞 𝒟 : Set (Set α)} (happrox : HasCountableSetApprox 𝒞₀ 𝒞) (hsub : 𝒞₀ ⊆ 𝒟)
    (hvc : HasVCDimLe 𝒟 d) (hmeas : ∀ C ∈ 𝒞, MeasurableSet C) {δ : ℝ} (hδ0 : 0 < δ) :
    ∃ E : Set (Fin n → α), MeasurableSet E ∧ 1 - δ ≤ (Measure.pi fun _ : Fin n ↦ P).real E ∧
      ∀ x ∈ E, ∀ C ∈ 𝒞, P.real C * (1 - √(4 * Real.log (4 * ((2 * n + 1 : ℕ) : ℝ) ^ d / δ) /
        (n * P.real C))) ≤ empiricalExpectation x (C.indicator (1 : α → ℝ)) := by
  let S := (2 * n + 1) ^ d
  have hS_pos : 1 ≤ S := one_le_two_mul_add_one_pow n d
  have hvc₀ : HasVCDimLe 𝒞₀ d := hvc.mono_left hsub
  have hS : growthFunction 𝒞₀ (2 * n) ≤ S := hvc₀.growthFunction_le_add_one_pow (2 * n)
  let B : Set (Fin n → α) := { x | ∃ C₀ ∈ 𝒞₀,
    empiricalExpectation x (C₀.indicator (1 : α → ℝ)) <
      P.real C₀ - √(4 * P.real C₀ * Real.log (4 * (S : ℝ) / δ) / n) }
  have hB_meas : MeasurableSet B := measurableSet_exists_mem happrox.1 _ fun C₀ hC₀ ↦
    measurableSet_lt
      (measurable_empiricalExpectation (κ := Fin n) (measurable_one.indicator (happrox.2.1 C₀ hC₀)))
      measurable_const
  have hbound := measureReal_exists_empirical_lt_relative_le_of_growth
    P hn happrox.1 happrox.2.1 hS_pos hS hδ0
  refine ⟨Bᶜ, hB_meas.compl, ?_, ?_⟩
  · rw [probReal_compl_eq_one_sub hB_meas]
    exact sub_le_sub_left hbound 1
  · intro x hx C hC
    obtain ⟨u, hu₀, hlim⟩ := happrox.2.2 C hC
    have hP_lim := tendsto_measureReal_of_tendsto_indicator P (fun k ↦ happrox.2.1 _ (hu₀ k))
      (hmeas C hC) hlim
    have he_lim := eventuallyEq_empirical_of_tendsto_indicator x hlim
    have hx_not : ∀ k, P.real (u k) - √(4 * P.real (u k) * Real.log (4 * (S : ℝ) / δ) / n) ≤
        empiricalExpectation x ((u k).indicator (1 : α → ℝ)) := fun k ↦ by
      simp only [B, Set.mem_compl_iff, Set.mem_ofPred_eq, not_exists, not_and, not_lt] at hx
      exact hx (u k) (hu₀ k)
    have h_ev : ∀ᶠ k in atTop, P.real (u k) -
        √(4 * P.real (u k) * Real.log (4 * (S : ℝ) / δ) / n) ≤
          empiricalExpectation x (C.indicator (1 : α → ℝ)) := by
      filter_upwards [he_lim] with k hk
      exact (hx_not k).trans_eq hk
    have h_tend : Tendsto (fun k ↦ P.real (u k) -
        √(4 * P.real (u k) * Real.log (4 * (S : ℝ) / δ) / n)) atTop
        (𝓝 (P.real C - √(4 * P.real C * Real.log (4 * (S : ℝ) / δ) / n))) :=
      hP_lim.sub (((hP_lim.const_mul 4).mul_const _).div_const _).sqrt
    have hle := le_of_tendsto h_tend h_ev
    by_cases hp0 : P.real C = 0
    · simp only [hp0, zero_mul]
      rw [empiricalExpectation_indicator_eq_div hn]; positivity
    · have hp_pos : 0 < P.real C := lt_of_le_of_ne measureReal_nonneg (Ne.symm hp0)
      have heq := mul_one_sub_sqrt_div_eq hp_pos
        (k := 4 * Real.log (4 * ((2 * n + 1 : ℕ) : ℝ) ^ d / δ) / n)
      rw [div_div] at heq
      rw [heq, show P.real C * (4 * Real.log (4 * ((2 * n + 1 : ℕ) : ℝ) ^ d / δ) / n) =
        4 * P.real C * Real.log (4 * (S : ℝ) / δ) / n by dsimp [S]; push_cast; ring]
      exact hle

/-- **Countable-approximable normalized Vapnik inequality (linear form)**. -/
theorem HasVCDimLe.measureReal_forall_real_le_add_two_mul_empirical_of_approx {α : Type*}
    [MeasurableSpace α] (P : Measure α) [IsProbabilityMeasure P] {n d : ℕ} (hn : 1 ≤ n)
    {𝒞₀ 𝒞 𝒟 : Set (Set α)} (happrox : HasCountableSetApprox 𝒞₀ 𝒞) (hsub : 𝒞₀ ⊆ 𝒟)
    (hvc : HasVCDimLe 𝒟 d) (hmeas : ∀ C ∈ 𝒞, MeasurableSet C) {δ : ℝ} (hδ0 : 0 < δ) :
    ∃ E : Set (Fin n → α), MeasurableSet E ∧ 1 - δ ≤ (Measure.pi fun _ : Fin n ↦ P).real E ∧
      ∀ x ∈ E, ∀ C ∈ 𝒞,
        P.real C ≤ (4 : ℝ) / n * Real.log (4 * ((2 * n + 1 : ℕ) : ℝ) ^ d / δ) +
          2 * empiricalExpectation x (C.indicator (1 : α → ℝ)) := by
  let S := (2 * n + 1) ^ d
  have hS_pos : 1 ≤ S := one_le_two_mul_add_one_pow n d
  have hvc₀ : HasVCDimLe 𝒞₀ d := hvc.mono_left hsub
  have hS : growthFunction 𝒞₀ (2 * n) ≤ S := hvc₀.growthFunction_le_add_one_pow (2 * n)
  let B : Set (Fin n → α) := { x | ∃ C₀ ∈ 𝒞₀, (4 : ℝ) / n * Real.log (4 * (S : ℝ) / δ) +
    2 * empiricalExpectation x (C₀.indicator (1 : α → ℝ)) < P.real C₀ }
  have hB_meas : MeasurableSet B := measurableSet_exists_mem happrox.1 _ fun C₀ hC₀ ↦
    measurableSet_lt (measurable_const.add (measurable_const.mul
      (measurable_empiricalExpectation (κ := Fin n)
        (measurable_one.indicator (happrox.2.1 C₀ hC₀)))))
      measurable_const
  have hbound := measureReal_exists_real_gt_add_two_mul_empirical_le_of_growth
    P hn happrox.1 happrox.2.1 hS_pos hS hδ0
  refine ⟨Bᶜ, hB_meas.compl, ?_, ?_⟩
  · rw [probReal_compl_eq_one_sub hB_meas]; exact sub_le_sub_left hbound 1
  · intro x hx C hC
    obtain ⟨u, hu₀, hlim⟩ := happrox.2.2 C hC
    have hP_lim := tendsto_measureReal_of_tendsto_indicator P (fun k ↦ happrox.2.1 _ (hu₀ k))
      (hmeas C hC) hlim
    have he_lim := eventuallyEq_empirical_of_tendsto_indicator x hlim
    have h_ev : ∀ᶠ k in atTop, P.real (u k) ≤
        (4 : ℝ) / n * Real.log (4 * ((2 * n + 1 : ℕ) : ℝ) ^ d / δ) +
          2 * empiricalExpectation x (C.indicator (1 : α → ℝ)) := by
      filter_upwards [he_lim] with k hk
      simp only [B, Set.mem_compl_iff, Set.mem_ofPred_eq, not_exists, not_and, not_lt] at hx
      simpa [S, hk] using hx (u k) (hu₀ k)
    exact le_of_tendsto_of_tendsto hP_lim tendsto_const_nhds h_ev

/-- **Countable-approximable normalized Vapnik inequality (factored upper relative tail)**. -/
theorem HasVCDimLe.measureReal_forall_real_ge_empirical_relative_of_approx {α : Type*}
    [MeasurableSpace α] (P : Measure α) [IsProbabilityMeasure P] {n d : ℕ} (hn : 1 ≤ n)
    {𝒞₀ 𝒞 𝒟 : Set (Set α)} (happrox : HasCountableSetApprox 𝒞₀ 𝒞) (hsub : 𝒞₀ ⊆ 𝒟)
    (hvc : HasVCDimLe 𝒟 d) (hmeas : ∀ C ∈ 𝒞, MeasurableSet C) {δ : ℝ} (hδ0 : 0 < δ) :
    ∃ E : Set (Fin n → α), MeasurableSet E ∧ 1 - δ ≤ (Measure.pi fun _ : Fin n ↦ P).real E ∧
      ∀ x ∈ E, ∀ C ∈ 𝒞, empiricalExpectation x (C.indicator (1 : α → ℝ)) * (1 -
        √(4 * Real.log (4 * ((2 * n + 1 : ℕ) : ℝ) ^ d / δ) /
          (n * empiricalExpectation x (C.indicator (1 : α → ℝ))))) ≤ P.real C := by
  let S := (2 * n + 1) ^ d
  have hS_pos : 1 ≤ S := one_le_two_mul_add_one_pow n d
  have hvc₀ : HasVCDimLe 𝒞₀ d := hvc.mono_left hsub
  have hS : growthFunction 𝒞₀ (2 * n) ≤ S := hvc₀.growthFunction_le_add_one_pow (2 * n)
  let B : Set (Fin n → α) := { x | ∃ C₀ ∈ 𝒞₀, P.real C₀ <
    empiricalExpectation x (C₀.indicator (1 : α → ℝ)) -
      √(4 * empiricalExpectation x (C₀.indicator (1 : α → ℝ)) * Real.log (4 * (S : ℝ) / δ) / n) }
  have hB_meas : MeasurableSet B := measurableSet_exists_mem happrox.1 _ fun C₀ hC₀ ↦ by
    have hm := measurable_empiricalExpectation (κ := Fin n)
      (measurable_one.indicator (happrox.2.1 C₀ hC₀))
    exact measurableSet_lt measurable_const
      (hm.sub (((measurable_const.mul hm).mul measurable_const).div_const _ |>.sqrt))
  have hbound := measureReal_exists_real_lt_empirical_relative_le_of_growth
    P hn happrox.1 happrox.2.1 hS_pos hS hδ0
  refine ⟨Bᶜ, hB_meas.compl, ?_, ?_⟩
  · rw [probReal_compl_eq_one_sub hB_meas]; exact sub_le_sub_left hbound 1
  · intro x hx C hC
    obtain ⟨u, hu₀, hlim⟩ := happrox.2.2 C hC
    have hP_lim := tendsto_measureReal_of_tendsto_indicator P (fun k ↦ happrox.2.1 _ (hu₀ k))
      (hmeas C hC) hlim
    have he_lim := eventuallyEq_empirical_of_tendsto_indicator x hlim
    have h_ev : ∀ᶠ k in atTop,
        empiricalExpectation x (C.indicator (1 : α → ℝ)) -
          √(4 * empiricalExpectation x (C.indicator (1 : α → ℝ)) *
            Real.log (4 * (S : ℝ) / δ) / n) ≤ P.real (u k) := by
      filter_upwards [he_lim] with k hk
      simp only [B, Set.mem_compl_iff, Set.mem_ofPred_eq, not_exists, not_and, not_lt] at hx
      have hkx := hx (u k) (hu₀ k)
      rwa [hk] at hkx
    have hle := le_of_tendsto_of_tendsto tendsto_const_nhds hP_lim h_ev
    by_cases he0 : empiricalExpectation x (C.indicator (1 : α → ℝ)) = 0
    · simp [he0, measureReal_nonneg]
    · have hemp_nn : 0 ≤ empiricalExpectation x (C.indicator (1 : α → ℝ)) := by
        rw [empiricalExpectation_indicator_eq_div hn]; positivity
      have hemp_pos : 0 < empiricalExpectation x (C.indicator (1 : α → ℝ)) :=
        lt_of_le_of_ne hemp_nn (Ne.symm he0)
      have heq := mul_one_sub_sqrt_div_eq hemp_pos
        (k := 4 * Real.log (4 * ((2 * n + 1 : ℕ) : ℝ) ^ d / δ) / n)
      rw [div_div] at heq
      rw [heq, show empiricalExpectation x (C.indicator (1 : α → ℝ)) *
          (4 * Real.log (4 * ((2 * n + 1 : ℕ) : ℝ) ^ d / δ) / n) =
        4 * empiricalExpectation x (C.indicator (1 : α → ℝ)) *
          Real.log (4 * (S : ℝ) / δ) / n by dsimp [S]; push_cast; ring]
      exact hle

end RelativeVCBounds

/-! ### 5. Non-Vacuity Witnesses -/

section Witnesses

/-- Non-vacuity witness on `ℝ`: rational closed left half-rays `Set.Iic '' Set.range (ℚ → ℝ)`
satisfy `HasCountableSetApprox` for `closedLeftHalfRays` with `HasVCDimLe _ 1`, yielding active
non-vacuous normalized Vapnik bounds under `TauCeti.Probability.rademacherMeasure`. -/
theorem exists_nontrivial_relative_vc_closedLeftHalfRays_witness :
    Nontrivial ℝ ∧
      ∃ (𝒞₀ : Set (Set ℝ)) (P : Measure ℝ),
        IsProbabilityMeasure P ∧
        HasCountableSetApprox 𝒞₀ closedLeftHalfRays ∧
        𝒞₀ ⊆ closedLeftHalfRays ∧
        HasVCDimLe closedLeftHalfRays 1 ∧
        (∃ E : Set (Fin 1 → ℝ), MeasurableSet E ∧
          1 - (1 / 2 : ℝ) ≤ (Measure.pi fun _ : Fin 1 ↦ P).real E ∧
          ∀ x ∈ E, ∀ C ∈ closedLeftHalfRays,
            P.real C ≤ 4 * Real.log (4 * ((2 * 1 + 1 : ℕ) : ℝ) ^ 1 / (1 / 2)) +
              2 * empiricalExpectation x (C.indicator (1 : ℝ → ℝ))) := by
  let 𝒞₀ : Set (Set ℝ) := Set.Iic '' Set.range (Rat.cast : ℚ → ℝ)
  have happrox : HasCountableSetApprox 𝒞₀ closedLeftHalfRays := by
    refine ⟨(Set.countable_range _).image _, ?_, ?_⟩
    · rintro _ ⟨q, ⟨q₀, rfl⟩, rfl⟩; exact measurableSet_Iic
    · rintro _ ⟨t, rfl⟩
      have hq : ∀ k : ℕ, ∃ q : ℚ, t < (q : ℝ) ∧ (q : ℝ) < t + 1 / ((k : ℝ) + 1) :=
        fun k ↦ exists_rat_btwn (by linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity])
      let qk : ℕ → ℚ := fun k ↦ (hq k).choose
      refine ⟨fun k ↦ Set.Iic (qk k : ℝ), fun k ↦ ⟨_, ⟨qk k, rfl⟩, rfl⟩, fun r ↦ ?_⟩
      by_cases hr : r ≤ t
      · refine tendsto_const_nhds.congr' (Eventually.of_forall fun k ↦ ?_)
        have hmem : r ∈ Set.Iic (qk k : ℝ) := hr.trans (hq k).choose_spec.1.le
        simp [Set.mem_Iic.mpr hr, Set.indicator_of_mem hmem]
      · have hlt : t < r := not_le.mp hr
        obtain ⟨N, hN⟩ := exists_nat_gt (1 / (r - t))
        refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun k hk ↦ ?_⟩)
        have hinv : 1 / ((k : ℝ) + 1) < r - t := by
          have hk1 : 1 / (r - t) < (k : ℝ) + 1 :=
            hN.trans_le (le_trans (Nat.cast_le.mpr hk) (by linarith))
          exact (div_lt_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1)).mpr
            (by have := (div_lt_iff₀ (sub_pos.mpr hlt)).mp hk1; linarith)
        have hnot : r ∉ Set.Iic (qk k : ℝ) := not_le.mpr (by linarith [(hq k).choose_spec.2])
        simp [Set.indicator_of_notMem (show r ∉ Set.Iic t from hr), Set.indicator_of_notMem hnot]
  have hsub : 𝒞₀ ⊆ closedLeftHalfRays := by
    rintro _ ⟨_, ⟨q, rfl⟩, rfl⟩; exact ⟨q, rfl⟩
  have hP := HasVCDimLe.measureReal_forall_real_le_add_two_mul_empirical_of_approx
    TauCeti.Probability.rademacherMeasure (n := 1) (d := 1) le_rfl happrox hsub
    hasVCDimLe_closedLeftHalfRays_one (by rintro _ ⟨t, rfl⟩; exact measurableSet_Iic)
    (δ := 1 / 2) (by norm_num)
  obtain ⟨E, hEm, hEP, hE_prop⟩ := hP
  refine ⟨inferInstance, 𝒞₀, TauCeti.Probability.rademacherMeasure, inferInstance,
    happrox, hsub, hasVCDimLe_closedLeftHalfRays_one, E, hEm, hEP, fun x hx C hC ↦ ?_⟩
  simpa using hE_prop x hx C hC

end Witnesses

end ProbabilityTheory
