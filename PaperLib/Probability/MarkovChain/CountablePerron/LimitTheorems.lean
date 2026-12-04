module

public import PaperLib.Probability.MarkovChain.CountablePerron.DoobTransform

import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import TauCeti.Probability.Kernel.ClosedClass.Invariance
import TauCeti.Probability.Kernel.Invariance
import TauCeti.Probability.MarkovChain.Equilibrium
import TauCeti.Probability.MarkovChain.Pointwise

/-!
# Cyclic-Class Reduction and Countable Perron–Frobenius Limit Theorems

Cyclic-class restriction of `P ^ p`, pointwise decay `F^n_{ij} / lam^n → 0` for null-recurrent
matrices of arbitrary period `p ≥ 1`, cyclic subsequence convergence to `p * r i * l j`, Cesàro
convergence to `r i * l j`, aperiodic pointwise convergence, and sufficiency of summable
positive `lam`-eigenvectors.

## Main declarations

- `ProbabilityTheory.Kernel.tendsto_nonnegMatPow_div_zero_of_isNullRecurrentMat`,
  `ProbabilityTheory.Kernel.tendsto_nonnegMatPow_cyclic_div_of_isPositiveRecurrentMat`,
  `ProbabilityTheory.Kernel.tendsto_cesaro_nonnegMatPow_div_of_isPositiveRecurrentMat`,
  `ProbabilityTheory.Kernel.tendsto_nonnegMatPow_div_of_isPositiveRecurrentMat`,
  `ProbabilityTheory.Kernel.hasPerronValue_and_isPositiveRecurrentMat_of_eigenvectors`.
-/

@[expose] public section

open Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal BigOperators Topology

namespace ProbabilityTheory.Kernel

/-! ### 4. Cyclic-class reduction and Perron–Frobenius limit theorems -/

section LimitTheorems

variable {V : Type*}

private def kernelCyclicClass [MeasurableSpace V] (κ : Kernel V V) (j₀ : V) (s : ℕ) : Set V :=
  {x : V | ∃ m : ℕ, 0 < (κ ^ m) j₀ {x} ∧ m % κ.period j₀ = s % κ.period j₀}

private lemma kernelCyclicClass_add_period [MeasurableSpace V] (κ : Kernel V V) (j₀ : V)
    (s : ℕ) :
    kernelCyclicClass κ j₀ (s + κ.period j₀) = kernelCyclicClass κ j₀ s := by
  ext x; simp [kernelCyclicClass, Nat.add_mod_right]

private lemma kernelCyclicClass_step [MeasurableSpace V]
    {κ : Kernel V V} {j₀ x y : V} {t : ℕ}
    (hx : x ∈ kernelCyclicClass κ j₀ t) (hxy : 0 < κ x {y}) :
    y ∈ kernelCyclicClass κ j₀ (t + 1) := by
  obtain ⟨m, hm, hmod⟩ := hx
  refine ⟨m + 1, ?_, ?_⟩
  · have hle := Kernel.pow_apply_singleton_mul_le_pow_add_apply κ m 1 j₀ x (s := {y})
    rw [pow_one] at hle
    exact lt_of_lt_of_le (ENNReal.mul_pos hm.ne' hxy.ne') hle
  · rw [Nat.add_mod, hmod, ← Nat.add_mod]

private lemma kernelCyclicClass_mod_eq_of_mem [MeasurableSpace V]
    {κ : Kernel V V} [IsIrreducible Measure.count κ] {j₀ x : V} {a b : ℕ}
    (_hp : 0 < κ.period j₀) (ha : x ∈ kernelCyclicClass κ j₀ a)
    (hb : x ∈ kernelCyclicClass κ j₀ b) :
    a % κ.period j₀ = b % κ.period j₀ := by
  obtain ⟨m₁, hm₁, hmod₁⟩ := ha; obtain ⟨m₂, hm₂, hmod₂⟩ := hb
  obtain ⟨r, hr⟩ := exists_pos_pow_apply_singleton (κ := κ) x j₀
  have hdvd : ∀ k : ℕ, 0 < (κ ^ k) j₀ {j₀} → κ.period j₀ ∣ k := fun k hk ↦ by
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · exact dvd_zero _
    · exact Kernel.period_dvd_of_mem_returnLengths (Kernel.mem_returnLengths.mpr ⟨hk0, hk⟩)
  have h1 : κ.period j₀ ∣ m₁ + r := hdvd (m₁ + r) (lt_of_lt_of_le (ENNReal.mul_pos hm₁.ne' hr.ne')
    (Kernel.pow_apply_singleton_mul_le_pow_add_apply κ m₁ r j₀ x))
  have h2 : κ.period j₀ ∣ m₂ + r := hdvd (m₂ + r) (lt_of_lt_of_le (ENNReal.mul_pos hm₂.ne' hr.ne')
    (Kernel.pow_apply_singleton_mul_le_pow_add_apply κ m₂ r j₀ x))
  rw [← hmod₁, ← hmod₂]
  have hm1 : (m₁ + r) % κ.period j₀ = 0 := Nat.mod_eq_zero_of_dvd h1
  have hm2 : (m₂ + r) % κ.period j₀ = 0 := Nat.mod_eq_zero_of_dvd h2
  exact Nat.ModEq.add_right_cancel' r (by change (m₁ + r) % _ = (m₂ + r) % _; rw [hm1, hm2])

private lemma mem_kernelCyclicClass_exists [MeasurableSpace V]
    {κ : Kernel V V} [IsIrreducible Measure.count κ] (j₀ x : V) :
    ∃ t : ℕ, x ∈ kernelCyclicClass κ j₀ t := by
  obtain ⟨m, hm⟩ := exists_pos_pow_apply_singleton (κ := κ) j₀ x
  exact ⟨m, m, hm, rfl⟩

private lemma measure_eq_zero_of_singleton_eq_zero [Countable V] [MeasurableSpace V]
    [MeasurableSingletonClass V] (μ : Measure V) {s : Set V} (h : ∀ x ∈ s, μ {x} = 0) :
    μ s = 0 := by
  rw [← lintegral_indicator_one (MeasurableSet.of_discrete (s := s)), lintegral_countable']
  refine tsum_eq_zero_iff.mpr fun x ↦ ?_
  by_cases hx : x ∈ s
  · simp [Set.indicator_of_mem hx, h x hx]
  · simp [Set.indicator_of_notMem hx]

private lemma isClosedSet_kernelCyclicClass [Countable V] [MeasurableSpace V]
    [MeasurableSingletonClass V] {κ : Kernel V V} (j₀ : V) (s : ℕ) :
    (κ ^ κ.period j₀).IsClosedSet (kernelCyclicClass κ j₀ s) := by
  rw [Kernel.isClosedSet_def]
  intro x hx; obtain ⟨m, hm, hmod⟩ := hx
  set p := κ.period j₀
  refine measure_eq_zero_of_singleton_eq_zero _ fun y hy ↦ ?_
  by_contra hne
  apply hy
  refine ⟨m + p, lt_of_lt_of_le (ENNReal.mul_pos hm.ne' (pos_iff_ne_zero.mpr hne).ne')
    (Kernel.pow_apply_singleton_mul_le_pow_add_apply κ m p j₀ x), ?_⟩
  rw [Nat.add_mod_right, hmod]

private lemma isIrreducible_and_isAperiodic_subtype_kernelCyclicClass [Countable V]
    [MeasurableSpace V] [MeasurableSingletonClass V] {κ : Kernel V V}
    [IsIrreducible Measure.count κ] (j₀ : V) (s : ℕ) (_hp : 0 < κ.period j₀) :
    let C := kernelCyclicClass κ j₀ s
    have hC : MeasurableSet C := MeasurableSet.of_discrete
    Kernel.IsIrreducible Measure.count ((κ ^ κ.period j₀).subtype hC) ∧
      ((κ ^ κ.period j₀).subtype hC).IsAperiodic := by
  set C := kernelCyclicClass κ j₀ s
  have hC : MeasurableSet C := MeasurableSet.of_discrete
  have hcl := isClosedSet_kernelCyclicClass (κ := κ) j₀ s
  set p := κ.period j₀
  set κ_C := (κ ^ p).subtype hC
  have hirr : Kernel.IsIrreducible Measure.count κ_C := by
    rw [isIrreducible_count_iff_forall_reaches]
    rintro ⟨x, hx⟩ ⟨y, hy⟩
    rw [Kernel.reaches_def]
    obtain ⟨a, ha, hamod⟩ := hx
    obtain ⟨b, hb, hbmod⟩ := hy
    obtain ⟨c, hc⟩ := exists_pos_pow_apply_singleton (κ := κ) x j₀
    have hdvd_ac : p ∣ a + c := by
      have hpos := lt_of_lt_of_le (ENNReal.mul_pos ha.ne' hc.ne')
        (Kernel.pow_apply_singleton_mul_le_pow_add_apply κ a c j₀ x)
      rcases Nat.eq_zero_or_pos (a + c) with h0 | hpos0
      · simp [h0]
      · exact Kernel.period_dvd_of_mem_returnLengths (Kernel.mem_returnLengths.mpr ⟨hpos0, hpos⟩)
    have hdvd_cb : p ∣ c + b := by
      have h1 : (a + c) % p = 0 := Nat.mod_eq_zero_of_dvd hdvd_ac
      have h2 : (a + c) % p = (b + c) % p := by
        rw [Nat.add_mod, hamod, ← hbmod, ← Nat.add_mod]
      exact Nat.dvd_of_mod_eq_zero (by rw [Nat.add_comm c b, ← h2, h1])
    obtain ⟨q₀, hq₀⟩ := hdvd_cb
    obtain ⟨K, hK⟩ := eventually_atTop.mp (κ.eventually_pos_pow_period_mul_apply_singleton j₀)
    have hK1 := hK (max K 1) (le_max_left _ _)
    refine ⟨q₀ + max K 1, ?_⟩
    rw [Kernel.subtype_pow_apply _ hC hcl, Set.image_singleton, ← pow_mul]
    change 0 < (κ ^ (p * (q₀ + max K 1))) x {y}
    have hidx : p * (q₀ + max K 1) = c + p * max K 1 + b := by
      have h1 : p * q₀ = c + b := hq₀.symm
      rw [mul_add, h1]; ring
    rw [hidx]
    exact lt_of_lt_of_le (ENNReal.mul_pos (ENNReal.mul_pos hc.ne' hK1.ne').ne' hb.ne')
      ((mul_le_mul_left (Kernel.pow_apply_singleton_mul_le_pow_add_apply κ c (p * max K 1) x j₀)
        _).trans (Kernel.pow_apply_singleton_mul_le_pow_add_apply κ (c + p * max K 1) b x j₀))
  have hap : κ_C.IsAperiodic := by
    rw [Kernel.isAperiodic_iff]
    rintro ⟨x, hx⟩
    have hpeq : κ.period x = p := by
      obtain ⟨u, hu⟩ := exists_pos_pow_apply_singleton (κ := κ) j₀ x
      obtain ⟨v, hv⟩ := exists_pos_pow_apply_singleton (κ := κ) x j₀
      exact (Kernel.period_eq_period_of_pos hu hv).symm
    obtain ⟨K, hK⟩ := eventually_atTop.mp (κ.eventually_pos_pow_period_mul_apply_singleton x)
    rw [hpeq] at hK
    have hk1 : max K 1 ∈ κ_C.returnLengths ⟨x, hx⟩ := Kernel.mem_returnLengths.mpr
      ⟨lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _), by
        rw [Kernel.subtype_pow_apply _ hC hcl, Set.image_singleton, ← pow_mul]
        exact hK (max K 1) (le_max_left _ _)⟩
    have hk2 : max K 1 + 1 ∈ κ_C.returnLengths ⟨x, hx⟩ := Kernel.mem_returnLengths.mpr
      ⟨Nat.succ_pos _, by
        rw [Kernel.subtype_pow_apply _ hC hcl, Set.image_singleton, ← pow_mul]
        exact hK (max K 1 + 1) (le_trans (le_max_left _ _) (Nat.le_succ _))⟩
    exact Nat.dvd_one.mp (Nat.dvd_trans (Nat.dvd_gcd
      (Kernel.period_dvd_of_mem_returnLengths hk1) (Kernel.period_dvd_of_mem_returnLengths hk2))
      (by simp))
  exact ⟨hirr, hap⟩

private lemma measure_kernelCyclicClass_eq_of_invariant [Countable V] [MeasurableSpace V]
    [MeasurableSingletonClass V] {κ : Kernel V V} [IsMarkovKernel κ]
    [IsIrreducible Measure.count κ] {j₀ : V} (hp : 0 < κ.period j₀) {μ : Measure V}
    (hμ : κ.Invariant μ) (u : ℕ) :
    μ (kernelCyclicClass κ j₀ (u + 1)) = μ (kernelCyclicClass κ j₀ u) := by
  have hinv : (κ ∘ₘ μ) (kernelCyclicClass κ j₀ (u + 1)) = μ (kernelCyclicClass κ j₀ (u + 1)) := by
    rw [hμ.def]
  rw [← hinv, Measure.bind_apply MeasurableSet.of_discrete κ.aemeasurable]
  have hind : (fun x : V ↦ κ x (kernelCyclicClass κ j₀ (u + 1))) =
      (kernelCyclicClass κ j₀ u).indicator (1 : V → ℝ≥0∞) := by
    ext x
    by_cases hx : x ∈ kernelCyclicClass κ j₀ u
    · rw [Set.indicator_of_mem hx]
      have hzero : κ x (kernelCyclicClass κ j₀ (u + 1))ᶜ = 0 := by
        refine measure_eq_zero_of_singleton_eq_zero _ fun y hy ↦ ?_
        by_contra hne; exact hy (kernelCyclicClass_step hx (pos_iff_ne_zero.mpr hne))
      change κ x (kernelCyclicClass κ j₀ (u + 1)) = 1
      rwa [← prob_compl_eq_zero_iff MeasurableSet.of_discrete]
    · rw [Set.indicator_of_notMem hx]
      refine measure_eq_zero_of_singleton_eq_zero _ fun y hy ↦ ?_
      by_contra hne
      obtain ⟨t, ht⟩ := mem_kernelCyclicClass_exists (κ := κ) j₀ x
      have hmod := kernelCyclicClass_mod_eq_of_mem hp
        (kernelCyclicClass_step ht (pos_iff_ne_zero.mpr hne)) hy
      apply hx; obtain ⟨m, hm, hmmod⟩ := ht
      refine ⟨m, hm, hmmod.trans ?_⟩
      exact Nat.ModEq.add_right_cancel' 1 hmod
  rw [hind, lintegral_indicator_one MeasurableSet.of_discrete]

private lemma measure_univ_eq_period_mul_kernelCyclicClass [Countable V] [MeasurableSpace V]
    [MeasurableSingletonClass V] {κ : Kernel V V} [IsMarkovKernel κ]
    [IsIrreducible Measure.count κ] {j₀ : V} (hp : 0 < κ.period j₀) {μ : Measure V}
    (hμ : κ.Invariant μ) (s : ℕ) :
    μ Set.univ = (κ.period j₀ : ℝ≥0∞) * μ (kernelCyclicClass κ j₀ s) := by
  set p := κ.period j₀
  have hconst : ∀ u : ℕ, μ (kernelCyclicClass κ j₀ u) = μ (kernelCyclicClass κ j₀ 0) := fun u ↦ by
    induction u with
    | zero => rfl
    | succ u ih => rw [measure_kernelCyclicClass_eq_of_invariant hp hμ u, ih]
  have huniv : Set.univ = ⋃ t : Fin p, kernelCyclicClass κ j₀ t.1 := by
    ext x; simp only [Set.mem_univ, Set.mem_iUnion, true_iff]
    obtain ⟨_, m, hm, _⟩ := mem_kernelCyclicClass_exists (κ := κ) j₀ x
    refine ⟨⟨m % p, Nat.mod_lt m hp⟩, m, hm, ?_⟩
    rw [Nat.mod_mod]
  have hdisj : Pairwise (Disjoint on fun t : Fin p ↦ kernelCyclicClass κ j₀ t.1) := by
    intro a b hab
    dsimp only [Function.onFun]
    rw [Set.disjoint_left]
    intro x hxa hxb
    have hmod := kernelCyclicClass_mod_eq_of_mem hp hxa hxb
    rw [Nat.mod_eq_of_lt a.2, Nat.mod_eq_of_lt b.2] at hmod
    exact hab (Fin.ext hmod)
  rw [huniv, measure_iUnion hdisj (fun _ ↦ MeasurableSet.of_discrete)]
  have hcs (t : Fin p) : μ (kernelCyclicClass κ j₀ t.1) = μ (kernelCyclicClass κ j₀ s) :=
    (hconst t.1).trans (hconst s).symm
  simp_rw [hcs]; simp [Finset.sum_const, nsmul_eq_mul]

private lemma invariant_pow_period_restrict_kernelCyclicClass [Countable V] [MeasurableSpace V]
    [MeasurableSingletonClass V] {κ : Kernel V V}
    [IsIrreducible Measure.count κ] {j₀ : V} (hp : 0 < κ.period j₀) {μ : Measure V}
    (hμ : κ.Invariant μ) (s : ℕ) :
    (κ ^ κ.period j₀).Invariant (μ.restrict (kernelCyclicClass κ j₀ s)) := by
  set p := κ.period j₀; set C := kernelCyclicClass κ j₀ s
  rw [Kernel.invariant_iff_singleton]; intro y
  by_cases hy : y ∈ C
  · have hstep : ∀ x : V, x ∉ C → (κ ^ p) x {y} = 0 := fun x hx ↦ by
      by_contra hne
      obtain ⟨t, ht⟩ := mem_kernelCyclicClass_exists (κ := κ) j₀ x
      obtain ⟨m, hm, hmmod⟩ := ht
      have hym : y ∈ kernelCyclicClass κ j₀ (t + p) := ⟨m + p,
        lt_of_lt_of_le (ENNReal.mul_pos hm.ne' (pos_iff_ne_zero.mpr hne).ne')
          (Kernel.pow_apply_singleton_mul_le_pow_add_apply κ m p j₀ x),
        by rw [Nat.add_mod_right, hmmod, Nat.add_mod_right]⟩
      rw [kernelCyclicClass_add_period] at hym
      have hmod := kernelCyclicClass_mod_eq_of_mem hp hym hy
      exact hx ⟨m, hm, hmmod.trans hmod⟩
    have hterm : (fun x : V ↦ (μ.restrict C) {x} * (κ ^ p) x {y}) =
        fun x ↦ μ {x} * (κ ^ p) x {y} := funext fun x ↦ by
      by_cases hx : x ∈ C
      · simp [Measure.restrict_apply, hx]
      · simp [Measure.restrict_apply, hx, hstep x hx]
    rw [hterm, Kernel.invariant_iff_singleton.mp (hμ.pow p) y,
      Measure.restrict_apply (measurableSet_singleton y)]
    simp [hy]
  · have hclosed := isClosedSet_kernelCyclicClass (κ := κ) j₀ s
    have hterm : (fun x : V ↦ (μ.restrict C) {x} * (κ ^ p) x {y}) = 0 := funext fun x ↦ by
      by_cases hx : x ∈ C
      · have h0 : (κ ^ p) x {y} = 0 := measure_mono_null (Set.singleton_subset_iff.mpr hy)
          ((Kernel.isClosedSet_def (κ ^ p) C).mp hclosed x hx)
        simp [h0]
      · simp [Measure.restrict_apply, hx]
    rw [hterm]; simp [hy]

private lemma meanReturnTime_subtype_kernelCyclicClass_eq_top [Countable V] [MeasurableSpace V]
    [MeasurableSingletonClass V] {κ : Kernel V V} [IsMarkovKernel κ]
    [IsIrreducible Measure.count κ] {j₀ : V} (hp : 0 < κ.period j₀) (s : ℕ) {j : V}
    (hj : j ∈ kernelCyclicClass κ j₀ s) (hrec : κ.IsRecurrent j) (hm : κ.meanReturnTime j = ⊤)
    (hC : MeasurableSet (kernelCyclicClass κ j₀ s))
    [IsMarkovKernel ((κ ^ κ.period j₀).subtype hC)] :
    ((κ ^ κ.period j₀).subtype hC).meanReturnTime ⟨j, hj⟩ = ⊤ := by
  set p := κ.period j₀; set C := kernelCyclicClass κ j₀ s
  have hcl := isClosedSet_kernelCyclicClass (κ := κ) j₀ s
  obtain ⟨hirr, _⟩ := isIrreducible_and_isAperiodic_subtype_kernelCyclicClass j₀ s hp
  set γ := κ.excursionMeasure j
  have hγ_inv : κ.Invariant γ := hrec.invariant_excursionMeasure
  set γ_C : Measure C := (γ.restrict C).comap Subtype.val
  have hγ_C_inv : ((κ ^ p).subtype hC).Invariant γ_C :=
    (Kernel.invariant_comap_subtype_iff (κ ^ p) hC hcl (γ.restrict C)
      (by rw [Measure.restrict_apply MeasurableSet.of_discrete, Set.compl_inter_self,
        measure_empty])).mpr
      (invariant_pow_period_restrict_kernelCyclicClass hp hγ_inv s)
  have hrec_C : ((κ ^ p).subtype hC).IsRecurrent ⟨j, hj⟩ := by
    rw [Kernel.isRecurrent_iff_tsum_eq_top]
    have hpeq : κ.period j = p := by
      obtain ⟨u, hu⟩ := exists_pos_pow_apply_singleton (κ := κ) j₀ j
      obtain ⟨v, hv⟩ := exists_pos_pow_apply_singleton (κ := κ) j j₀
      exact (Kernel.period_eq_period_of_pos hu hv).symm
    have hsub_eq : (∑' k : ℕ, (((κ ^ p).subtype hC) ^ k) ⟨j, hj⟩ {⟨j, hj⟩}) =
        ∑' k : ℕ, (κ ^ (p * k)) j {j} := by
      refine tsum_congr fun k ↦ ?_
      rw [Kernel.subtype_pow_apply _ hC hcl, Set.image_singleton, ← pow_mul]
    rw [hsub_eq]
    have hzero : ∀ n : ℕ, ¬ p ∣ n → (κ ^ n) j {j} = 0 := fun n hndvd ↦ by
      by_contra hne
      rcases Nat.eq_zero_or_pos n with rfl | hn0
      · exact hndvd (dvd_zero _)
      · rw [← hpeq] at hndvd
        exact hndvd (Kernel.period_dvd_of_mem_returnLengths
          (Kernel.mem_returnLengths.mpr ⟨hn0, pos_iff_ne_zero.mpr hne⟩))
    have htsum : (∑' k : ℕ, (κ ^ (p * k)) j {j}) = ∑' n : ℕ, (κ ^ n) j {j} := by
      refine Function.Injective.tsum_eq (f := fun n ↦ (κ ^ n) j {j}) (g := fun k : ℕ ↦ p * k)
        (fun a b (hab : p * a = p * b) ↦ Nat.eq_of_mul_eq_mul_left hp hab) fun n hn ↦ ?_
      by_contra hnot; apply hn
      exact hzero n fun ⟨k, hk⟩ ↦ hnot (Set.mem_range.mpr ⟨k, hk.symm⟩)
    rw [htsum]; exact Kernel.isRecurrent_iff_tsum_eq_top.mp hrec
  have hγ_C_sing : γ_C {⟨j, hj⟩} = 1 := by
    dsimp only [γ_C]
    rw [(MeasurableEmbedding.subtype_coe hC).comap_apply, Set.image_singleton,
      Measure.restrict_apply (measurableSet_singleton j)]
    simp only [Set.singleton_inter_of_mem hj, γ, Kernel.excursionMeasure_singleton_self]
  have hγ_eq := hγ_C_inv.eq_smul_excursionMeasure_of_isRecurrent hrec_C (by rw [hγ_C_sing]; simp)
  rw [hγ_C_sing, one_smul] at hγ_eq
  have huniv_C : γ_C Set.univ = ((κ ^ p).subtype hC).meanReturnTime ⟨j, hj⟩ := by
    rw [hγ_eq, Kernel.excursionMeasure_univ]
  have hγ_C_univ : γ_C Set.univ = γ C := by
    dsimp only [γ_C]
    rw [(MeasurableEmbedding.subtype_coe hC).comap_apply, Set.image_univ, Subtype.range_coe,
      Measure.restrict_apply_self]
  have hm_eq : (p : ℝ≥0∞) * ((κ ^ p).subtype hC).meanReturnTime ⟨j, hj⟩ = ⊤ := by
    rw [← huniv_C, hγ_C_univ, ← measure_univ_eq_period_mul_kernelCyclicClass hp hγ_inv s,
      Kernel.excursionMeasure_univ]
    exact hm
  by_contra hne
  have hlt : ((κ ^ p).subtype hC).meanReturnTime ⟨j, hj⟩ < ⊤ := lt_top_iff_ne_top.mpr hne
  exact (ENNReal.mul_lt_top (ENNReal.natCast_lt_top (n := p)) hlt).ne hm_eq

private lemma subtype_kernelCyclicClass_pow_comp [Countable V] [MeasurableSpace V]
    [MeasurableSingletonClass V] {κ : Kernel V V} (i : V) (s : ℕ)
    {j : V} (hj : j ∈ kernelCyclicClass κ i s) (q : ℕ)
    (hC : MeasurableSet (kernelCyclicClass κ i s)) :
    let ν : Measure (kernelCyclicClass κ i s) := ((κ ^ s) i).comap Subtype.val
    ((((κ ^ κ.period i).subtype hC) ^ q) ∘ₘ ν) {⟨j, hj⟩} = ((κ ^ (q * κ.period i + s)) i) {j} := by
  set p := κ.period i; set C := kernelCyclicClass κ i s
  have hcl := isClosedSet_kernelCyclicClass (κ := κ) i s
  have hsupp : ((κ ^ s) i) Cᶜ = 0 := by
    refine measure_eq_zero_of_singleton_eq_zero _ fun y hy ↦ ?_
    by_contra hne; exact hy ⟨s, pos_iff_ne_zero.mpr hne, rfl⟩
  let ν : Measure C := ((κ ^ s) i).comap Subtype.val
  have hν_map : ν.map Subtype.val = (κ ^ s) i := by
    rw [map_comap_subtype_coe hC, Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hsupp)]
  have hmap : ((((κ ^ p).subtype hC) ^ q) ∘ₘ ν).map Subtype.val =
      ((κ ^ p) ^ q) ∘ₘ (ν.map Subtype.val) := by
    rw [Measure.map_comp _ _ measurable_subtype_coe, Kernel.map_subtype_pow (κ ^ p) hC hcl q,
      ← Kernel.comp_deterministic_eq_comap, ← Measure.comp_assoc,
      Measure.deterministic_comp_eq_map]
  have hpre : (Subtype.val : C → V) ⁻¹' {j} = {⟨j, hj⟩} := by ext x; simp [Subtype.ext_iff]
  calc ((((κ ^ p).subtype hC) ^ q) ∘ₘ ν) {⟨j, hj⟩}
      = (((((κ ^ p).subtype hC) ^ q) ∘ₘ ν).map Subtype.val) {j} := by
          rw [Measure.map_apply measurable_subtype_coe (measurableSet_singleton j), hpre]
    _ = (((κ ^ p) ^ q) ∘ₘ ((κ ^ s) i)) {j} := by rw [hmap, hν_map]
    _ = ((κ ^ (q * p + s)) i) {j} := by
          rw [← pow_mul, mul_comm p q, ← Kernel.comp_apply, ← Kernel.pow_add]

/-- **Null-recurrent pointwise decay theorem** (all periods `p ≥ 1`): for a null-recurrent
irreducible countable matrix `F` with finite powers and Perron value `lam`,
`nonnegMatPow F n i j / lam ^ n → 0` as `n → ∞` for all states `i, j : V`. -/
theorem tendsto_nonnegMatPow_div_zero_of_isNullRecurrentMat [Countable V] {F : V → V → ℝ}
    {lam : ℝ} (hfin : HasFiniteMatPowers F) (hF : IsIrreducibleMat F)
    (hlam : HasPerronValue F lam) (hnull : IsNullRecurrentMat F lam) (i j : V) :
    Tendsto (fun n : ℕ ↦ nonnegMatPow F n i j / lam ^ n) atTop (𝓝 0) := by
  have _ : Nonempty V := ⟨i⟩
  obtain ⟨_, r, _, hr, _, hr_eig⟩ :=
    exists_left_right_perron_eigenvectors_of_isRecurrentMat hfin hF hlam hnull.isRecurrentMat
  let _ : MeasurableSpace V := ⊤
  have _ : MeasurableSingletonClass V := ⟨fun _ ↦ trivial⟩
  let _ := isMarkovKernel_hTransformKernel hF.nonneg hlam.pos hr hr_eig
  let _ := isIrreducible_hTransformKernel hfin hF hlam.pos hr
  set P := hTransformKernel F lam r
  have hp_pos : 0 < P.period i := by
    rw [period_hTransformKernel hfin hF hlam.pos hr i]
    exact one_le_matPeriod_of_isIrreducibleMat hfin hF
  set p := P.period i
  have hsub : ∀ s : Fin p,
      Tendsto (fun q : ℕ ↦ ((P ^ (q * p + s.1)) i).real {j}) atTop (𝓝 0) := by
    intro s; set C := kernelCyclicClass P i s.1
    have hC : MeasurableSet C := MeasurableSet.of_discrete
    have hcl := isClosedSet_kernelCyclicClass (κ := P) i s.1
    by_cases hj : j ∈ C
    · have hmk : IsMarkovKernel ((P ^ p).subtype hC) :=
        (Kernel.isMarkovKernel_subtype_iff_isClosedSet hC).mpr hcl
      let _ := hmk
      obtain ⟨_, hap⟩ := isIrreducible_and_isAperiodic_subtype_kernelCyclicClass i s.1 hp_pos
      have hm_sub : ((P ^ p).subtype hC).meanReturnTime ⟨j, hj⟩ = ⊤ :=
        meanReturnTime_subtype_kernelCyclicClass_eq_top hp_pos s.1 hj
          (isRecurrent_hTransformKernel hfin hF hlam.pos hr hnull.isRecurrentMat j)
          (by rw [meanReturnTime_hTransformKernel hfin hF hlam.pos hr hnull.isRecurrentMat j]
              exact hnull.2 j) hC
      have hsupp : ((P ^ s.1) i) Cᶜ = 0 := by
        refine measure_eq_zero_of_singleton_eq_zero _ fun y hy ↦ ?_
        by_contra hne; exact hy ⟨s.1, pos_iff_ne_zero.mpr hne, rfl⟩
      let ν : Measure C := ((P ^ s.1) i).comap Subtype.val
      have hν_prob : IsProbabilityMeasure ν :=
        (MeasurableEmbedding.subtype_coe hC).isProbabilityMeasure_comap
          (by simpa only [Subtype.range_coe] using (ae_iff.mpr hsupp : ∀ᵐ x ∂((P ^ s.1) i), x ∈ C))
      have hlint_eq : (∫⁻ x, (hittingAfter (fun k x ↦ x k) {⟨j, hj⟩} 1 x).recTopCoe ⊤
            (fun n ↦ (n : ℝ≥0∞)) ∂markovChainLaw (Measure.dirac ⟨j, hj⟩) ((P ^ p).subtype hC)) =
          ⊤ := by
        nth_rw 2 [← hm_sub]
        rw [Kernel.meanReturnTime_def]
        refine lintegral_congr fun x ↦ ?_
        induction hittingAfter (fun k x ↦ x k) {⟨j, hj⟩} 1 x using WithTop.recTopCoe <;> rfl
      have hlim := ((P ^ p).subtype hC)
        |>.tendsto_pow_comp_real_singleton_of_isAperiodic_of_lintegral_return_eq_top
          hap hlint_eq ν
      refine hlim.congr fun q ↦ ?_
      rw [Measure.real, Measure.real, subtype_kernelCyclicClass_pow_comp i s.1 hj q hC]
    · have hzero : ∀ q : ℕ, ((P ^ (q * p + s.1)) i).real {j} = 0 := fun q ↦ by
        have h0 : ((P ^ (q * p + s.1)) i) {j} = 0 := by
          by_contra hne; apply hj
          exact ⟨q * p + s.1, pos_iff_ne_zero.mpr hne,
            by rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod]⟩
        simp [Measure.real, h0]
      simp_rw [hzero]; exact tendsto_const_nhds
  have hP_lim : Tendsto (fun n : ℕ ↦ ((P ^ n) i).real {j}) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    have hN : ∀ s : Fin p, ∃ Q : ℕ, ∀ q ≥ Q, ((P ^ (q * p + s.1)) i).real {j} < ε := fun s ↦ by
      obtain ⟨Q, hQ⟩ := Metric.tendsto_atTop.mp (hsub s) ε hε
      exact ⟨Q, fun q hq ↦ by simpa [Real.dist_eq, abs_of_nonneg measureReal_nonneg] using hQ q hq⟩
    choose Q hQ using hN
    refine ⟨p * ((Finset.univ : Finset (Fin p)).sup Q + 1), fun n hn ↦ ?_⟩
    have hq_ge : Q ⟨n % p, Nat.mod_lt n hp_pos⟩ ≤ n / p := by
      have hle := Finset.le_sup (f := Q) (Finset.mem_univ ⟨n % p, Nat.mod_lt n hp_pos⟩)
      have hdiv : (Finset.univ : Finset (Fin p)).sup Q + 1 ≤ n / p :=
        (Nat.le_div_iff_mul_le hp_pos).mpr (by rwa [mul_comm])
      omega
    have hlt := hQ ⟨n % p, Nat.mod_lt n hp_pos⟩ (n / p) hq_ge
    rw [show n / p * p + (⟨n % p, Nat.mod_lt n hp_pos⟩ : Fin p).1 = n by
      rw [mul_comm]; exact Nat.div_add_mod n p] at hlt
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  have heq : ∀ n : ℕ, nonnegMatPow F n i j / lam ^ n = (r i / r j) * ((P ^ n) i).real {j} :=
    fun n ↦ by
      rw [Measure.real, hTransformKernel_pow_apply_singleton hF.nonneg hlam.pos hr n i j,
        ← ofReal_nonnegMatPow hfin, ← ENNReal.ofReal_inv_of_pos hlam.pos,
        ← ENNReal.ofReal_pow (inv_nonneg.mpr hlam.pos.le),
        ← ENNReal.ofReal_mul (nonnegMatPow_nonneg F n i j),
        ← ENNReal.ofReal_mul (mul_nonneg (nonnegMatPow_nonneg F n i j)
          (pow_nonneg (inv_nonneg.mpr hlam.pos.le) n)),
        ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg (nonnegMatPow_nonneg F n i j)
          (pow_nonneg (inv_nonneg.mpr hlam.pos.le) n)) (div_nonneg (hr j).le (hr i).le))]
      have hi0 : r i ≠ 0 := (hr i).ne'
      have hj0 : r j ≠ 0 := (hr j).ne'
      rw [inv_pow, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
      calc nonnegMatPow F n i j * (lam ^ n)⁻¹
          = (r i * (r i)⁻¹) * (nonnegMatPow F n i j * (lam ^ n)⁻¹ * (r j * (r j)⁻¹)) := by
            rw [mul_inv_cancel₀ hi0, mul_inv_cancel₀ hj0, mul_one, one_mul]
        _ = r i * (r j)⁻¹ * (nonnegMatPow F n i j * (lam ^ n)⁻¹ * (r j * (r i)⁻¹)) := by ring
  simp_rw [heq]; simpa using hP_lim.const_mul (r i / r j)

/-- **Positive-recurrent cyclic subsequence limit** (for all periods `p ≥ 1`): given normalized
positive left/right `lam`-eigenvectors `l, r` with `∑' i, l i * r i = 1`, along every residue
class `s` where `i` reaches `j` in time `≡ s (mod p)`,
`F^(q * p + s)_{ij} / lam^(q * p + s) → p * r i * l j`. -/
theorem tendsto_nonnegMatPow_cyclic_div_of_isPositiveRecurrentMat [Countable V] {F : V → V → ℝ}
    {lam : ℝ} (hfin : HasFiniteMatPowers F) (hF : IsIrreducibleMat F) (hlam : 0 < lam)
    {l r : V → ℝ} (hl : ∀ i, 0 < l i) (hr : ∀ i, 0 < r i)
    (hl_eig : ∀ j, Summable (fun i ↦ l i * F i j) ∧ ∑' i, l i * F i j = lam * l j)
    (hr_eig : ∀ i, Summable (fun j ↦ F i j * r j) ∧ ∑' j, F i j * r j = lam * r i)
    (hlr_sum : Summable (fun i : V ↦ l i * r i)) (hlr_one : ∑' i : V, l i * r i = 1)
    (i j : V) (s : ℕ) :
    (∃ q₀ : ℕ, 0 < nonnegMatPow F (q₀ * matPeriod F + s) i j) →
      Tendsto (fun q : ℕ ↦
        nonnegMatPow F (q * matPeriod F + s) i j / lam ^ (q * matPeriod F + s))
        atTop (𝓝 ((matPeriod F : ℝ) * r i * l j)) := by
  rintro ⟨q₀, hq₀⟩
  have _ : Nonempty V := ⟨i⟩
  let _ : MeasurableSpace V := ⊤
  have _ : MeasurableSingletonClass V := ⟨fun _ ↦ trivial⟩
  let _ := isMarkovKernel_hTransformKernel hF.nonneg hlam hr hr_eig
  let _ := isIrreducible_hTransformKernel hfin hF hlam hr
  set P := hTransformKernel F lam r; set p := matPeriod F
  have hp_pos : 0 < p := one_le_matPeriod_of_isIrreducibleMat hfin hF
  have hpeq : P.period i = p := period_hTransformKernel hfin hF hlam hr i
  set C := kernelCyclicClass P i s
  have hC : MeasurableSet C := MeasurableSet.of_discrete
  have hcl : (P ^ P.period i).IsClosedSet C := isClosedSet_kernelCyclicClass (κ := P) i s
  have hmk : IsMarkovKernel ((P ^ P.period i).subtype hC) :=
    (Kernel.isMarkovKernel_subtype_iff_isClosedSet hC).mpr hcl
  let _ := hmk
  have hpair := isIrreducible_and_isAperiodic_subtype_kernelCyclicClass i s (hpeq.symm ▸ hp_pos)
  let _ := hpair.1
  have hj : j ∈ C := by
    refine ⟨q₀ * p + s, ?_, by rw [hpeq, Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod]⟩
    rw [hTransformKernel_pow_apply_singleton hF.nonneg hlam hr]
    exact ENNReal.mul_pos (ENNReal.mul_pos ((nonnegMatPow_pos_iff_ennreal hfin _ i j).mp hq₀).ne'
      (pow_ne_zero _ (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top))).ne'
      (ENNReal.ofReal_pos.mpr (div_pos (hr j) (hr i))).ne'
  set π : Measure V := Measure.sum fun k ↦ ENNReal.ofReal (l k * r k) • Measure.dirac k
  have hπ_sing : ∀ k : V, π {k} = ENNReal.ofReal (l k * r k) := fun k ↦ by
    classical rw [Measure.sum_apply _ (measurableSet_singleton k), tsum_eq_single k]
    · simp
    · intro y hy; simp [hy]
  have hπ_prob : IsProbabilityMeasure π := ⟨by
    rw [Measure.sum_apply _ MeasurableSet.univ]
    simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, mul_one]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ (mul_pos (hl k) (hr k)).le) hlr_sum, hlr_one,
      ENNReal.ofReal_one]⟩
  have hπ_inv : P.Invariant π :=
    invariant_hTransform_sum hF.nonneg hlam hr (fun k ↦ (hl k).le) hl_eig
  set π_C : Measure C := (p : ℝ≥0∞) • (π.restrict C).comap Subtype.val
  have hπ_C_prob : IsProbabilityMeasure π_C := ⟨by
    have h := measure_univ_eq_period_mul_kernelCyclicClass (κ := P) (hpeq.symm ▸ hp_pos) hπ_inv s
    rw [hpeq, measure_univ] at h
    rw [smul_apply, smul_eq_mul, (MeasurableEmbedding.subtype_coe hC).comap_apply,
      Set.image_univ, Subtype.range_coe, Measure.restrict_apply_self, h.symm]⟩
  have hπ_C_inv : ((P ^ P.period i).subtype hC).Invariant π_C := by
    have hinv1 := (Kernel.invariant_comap_subtype_iff (P ^ P.period i) hC hcl (π.restrict C)
      (by rw [Measure.restrict_apply MeasurableSet.of_discrete, Set.compl_inter_self,
        measure_empty])).mpr
      (invariant_pow_period_restrict_kernelCyclicClass (hpeq.symm ▸ hp_pos) hπ_inv s)
    rw [Kernel.Invariant, Measure.comp_smul, hinv1.def]
  have hsupp : ((P ^ s) i) Cᶜ = 0 := by
    refine measure_eq_zero_of_singleton_eq_zero _ fun y hy ↦ ?_
    by_contra hne; exact hy ⟨s, pos_iff_ne_zero.mpr hne, by rw [hpeq]⟩
  let ν : Measure C := ((P ^ s) i).comap Subtype.val
  have hν_prob : IsProbabilityMeasure ν :=
    (MeasurableEmbedding.subtype_coe hC).isProbabilityMeasure_comap
      (by simpa only [Subtype.range_coe] using (ae_iff.mpr hsupp : ∀ᵐ x ∂((P ^ s) i), x ∈ C))
  have htv := hπ_C_inv.tendsto_tvDist_pow_comp hpair.2 ν
  have hreal_lim : Tendsto (fun q : ℕ ↦ ((((P ^ P.period i).subtype hC) ^ q) ∘ₘ ν).real {⟨j, hj⟩})
      atTop (𝓝 (π_C.real {⟨j, hj⟩})) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun q ↦ ?_) (by simpa using htv)
    rw [Real.norm_eq_abs]; exact abs_measureReal_sub_le_tvDist (measurableSet_singleton _)
  have hπ_C_val : π_C.real {⟨j, hj⟩} = (p : ℝ) * (l j * r j) := by
    rw [Measure.real, smul_apply, smul_eq_mul, (MeasurableEmbedding.subtype_coe hC).comap_apply,
      Set.image_singleton, Measure.restrict_apply (measurableSet_singleton j)]
    simp only [Set.singleton_inter_of_mem hj, hπ_sing]
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast,
      ENNReal.toReal_ofReal (mul_pos (hl j) (hr j)).le]
  have hcomp_eq : ∀ q : ℕ, ((((P ^ P.period i).subtype hC) ^ q) ∘ₘ ν) {⟨j, hj⟩} =
      ((P ^ (q * p + s)) i) {j} := fun q ↦ by
    have hsub := subtype_kernelCyclicClass_pow_comp i s hj q hC
    simpa [hpeq] using hsub
  have heq_real : ∀ q : ℕ, nonnegMatPow F (q * p + s) i j / lam ^ (q * p + s) =
      (r i / r j) * ((((P ^ P.period i).subtype hC) ^ q) ∘ₘ ν).real {⟨j, hj⟩} := fun q ↦ by
    rw [Measure.real, hcomp_eq q, hTransformKernel_pow_apply_singleton hF.nonneg hlam hr,
      ← ofReal_nonnegMatPow hfin, ← ENNReal.ofReal_inv_of_pos hlam,
      ← ENNReal.ofReal_pow (inv_nonneg.mpr hlam.le),
      ← ENNReal.ofReal_mul (nonnegMatPow_nonneg F _ i j),
      ← ENNReal.ofReal_mul (mul_nonneg (nonnegMatPow_nonneg F _ i j)
        (pow_nonneg (inv_nonneg.mpr hlam.le) _)),
      ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg (nonnegMatPow_nonneg F _ i j)
        (pow_nonneg (inv_nonneg.mpr hlam.le) _)) (div_nonneg (hr j).le (hr i).le))]
    have hi0 : r i ≠ 0 := (hr i).ne'
    have hj0 : r j ≠ 0 := (hr j).ne'
    rw [inv_pow, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
    calc nonnegMatPow F (q * p + s) i j * (lam ^ (q * p + s))⁻¹
        = (r i * (r i)⁻¹) *
            (nonnegMatPow F (q * p + s) i j * (lam ^ (q * p + s))⁻¹ * (r j * (r j)⁻¹)) := by
          rw [mul_inv_cancel₀ hi0, mul_inv_cancel₀ hj0, mul_one, one_mul]
      _ = r i * (r j)⁻¹ *
            (nonnegMatPow F (q * p + s) i j * (lam ^ (q * p + s))⁻¹ * (r j * (r i)⁻¹)) := by
          ring
  simp_rw [heq_real]
  have hprod := hreal_lim.const_mul (r i / r j)
  rw [hπ_C_val] at hprod
  convert hprod using 2; field_simp [(hr j).ne']

/-- **Cesàro positive-recurrent limit theorem** (all periods `p ≥ 1`): under normalized positive
eigenvectors `∑' i, l i * r i = 1`, the Cesàro averages of `F ^ k_{ij} / lam ^ k` converge to
`r i * l j`. -/
theorem tendsto_cesaro_nonnegMatPow_div_of_isPositiveRecurrentMat [Countable V] {F : V → V → ℝ}
    {lam : ℝ} (hfin : HasFiniteMatPowers F) (hF : IsIrreducibleMat F) (hlam : 0 < lam)
    {l r : V → ℝ} (hl : ∀ i, 0 < l i) (hr : ∀ i, 0 < r i)
    (hl_eig : ∀ j, Summable (fun i ↦ l i * F i j) ∧ ∑' i, l i * F i j = lam * l j)
    (hr_eig : ∀ i, Summable (fun j ↦ F i j * r j) ∧ ∑' j, F i j * r j = lam * r i)
    (hlr_sum : Summable (fun i : V ↦ l i * r i)) (hlr_one : ∑' i : V, l i * r i = 1)
    (i j : V) :
    Tendsto (fun N : ℕ ↦
        (1 / ((N + 1 : ℕ) : ℝ)) * ∑ k ∈ Finset.range (N + 1), nonnegMatPow F k i j / lam ^ k)
      atTop (𝓝 (r i * l j)) := by
  have _ : Nonempty V := ⟨i⟩
  set p := matPeriod F
  have hp : 0 < p := one_le_matPeriod_of_isIrreducibleMat hfin hF
  obtain ⟨m, _, hm⟩ := hF.exists_pos_pow i j
  set s₀ := m % p
  have hs₀ : s₀ < p := Nat.mod_lt m hp
  have hcyc := tendsto_nonnegMatPow_cyclic_div_of_isPositiveRecurrentMat hfin hF hlam hl hr hl_eig
    hr_eig hlr_sum hlr_one i j s₀ ⟨m / p, by
      rw [show m / p * p + s₀ = m by rw [mul_comm]; exact Nat.div_add_mod m p]; exact hm⟩
  have hzero : ∀ k : ℕ, k % p ≠ s₀ → nonnegMatPow F k i j = 0 := fun k hne ↦ by
    refine le_antisymm ?_ (nonnegMatPow_nonneg F k i j)
    by_contra hlt; push Not at hlt
    obtain ⟨u, _, hu⟩ := hF.exists_pos_pow j i
    have hpeq := matPeriod_eq_matStatePeriod hfin hF i
    have hk_dvd : p ∣ k + u := by
      change matPeriod F ∣ k + u; rw [hpeq]
      exact matStatePeriod_dvd_of_pow_pos (by omega)
        (lt_of_lt_of_le (mul_pos hlt hu) (mul_le_nonnegMatPow_add hfin k u i j i))
    have hm_dvd : p ∣ m + u := by
      change matPeriod F ∣ m + u; rw [hpeq]
      exact matStatePeriod_dvd_of_pow_pos (by omega)
        (lt_of_lt_of_le (mul_pos hm hu) (mul_le_nonnegMatPow_add hfin m u i j i))
    have h1 : (k + u) % p = 0 := Nat.mod_eq_zero_of_dvd hk_dvd
    have h2 : (m + u) % p = 0 := Nat.mod_eq_zero_of_dvd hm_dvd
    apply hne; dsimp only [s₀]
    exact Nat.ModEq.add_right_cancel' u (by change (k + u) % p = (m + u) % p; rw [h1, h2])
  set a : ℕ → ℝ := fun k ↦ nonnegMatPow F k i j / lam ^ k
  set L : ℝ := (p : ℝ) * r i * l j
  have hg_lim : Tendsto (fun k : ℕ ↦ if k % p = s₀ then a k - L else 0) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨Q, hQ⟩ := Metric.tendsto_atTop.mp hcyc ε hε
    refine ⟨Q * p, fun k hk ↦ ?_⟩
    by_cases hmod : k % p = s₀
    · simp only [hmod, ↓reduceIte]
      have hq_ge : Q ≤ k / p := (Nat.le_div_iff_mul_le hp).mpr hk
      have hdecomp : k / p * matPeriod F + s₀ = k := by
        rw [← hmod, mul_comm]; exact Nat.div_add_mod k p
      have hdist := hQ (k / p) hq_ge
      rw [Real.dist_eq, hdecomp] at hdist
      rwa [Real.dist_eq, sub_zero]
    · simpa [hmod] using hε
  have hces := (Filter.Tendsto.cesaro hg_lim).comp (tendsto_add_atTop_nat 1)
  have hcount : ∀ N : ℕ,
      ((N / p : ℕ) : ℝ) ≤ ((Finset.range (N + 1)).filter (fun k ↦ k % p = s₀)).card ∧
        (((Finset.range (N + 1)).filter (fun k ↦ k % p = s₀)).card : ℝ) ≤
          ((N / p : ℕ) : ℝ) + 1 := by
    intro N
    have hsub1 : (Finset.range (N / p)).image (fun q ↦ q * p + s₀) ⊆
        (Finset.range (N + 1)).filter (fun k ↦ k % p = s₀) := by
      intro x hx; rw [Finset.mem_image] at hx; obtain ⟨q, hq, rfl⟩ := hx
      rw [Finset.mem_filter, Finset.mem_range]
      have hq' : q < N / p := Finset.mem_range.mp hq
      have hmul : q * p + s₀ ≤ (N / p - 1) * p + s₀ :=
        Nat.add_le_add_right (Nat.mul_le_mul_right p (by omega)) _
      have hN : (N / p) * p ≤ N := by rw [mul_comm]; exact Nat.mul_div_le N p
      have hstep : (N / p - 1) * p + s₀ < N + 1 := by
        have hp1 : 1 ≤ N / p := by omega
        calc (N / p - 1) * p + s₀ < (N / p - 1) * p + p := Nat.add_lt_add_left hs₀ _
          _ = (N / p) * p := by rw [← Nat.add_one_mul, Nat.sub_add_cancel hp1]
          _ ≤ N := hN
          _ < N + 1 := Nat.lt_succ_self N
      refine ⟨lt_of_le_of_lt hmul hstep, ?_⟩
      rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hs₀]
    have hsub2 : (Finset.range (N + 1)).filter (fun k ↦ k % p = s₀) ⊆
        (Finset.range (N / p + 1)).image (fun q ↦ q * p + s₀) := by
      intro x hx; rw [Finset.mem_filter, Finset.mem_range] at hx
      rw [Finset.mem_image]
      refine ⟨x / p, Finset.mem_range.mpr ?_, ?_⟩
      · exact Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.le_of_lt_succ hx.1))
      · rw [← hx.2, mul_comm]; exact Nat.div_add_mod x p
    have hinj : Function.Injective (fun q : ℕ ↦ q * p + s₀) := fun a b h ↦ by
      dsimp only at h; exact Nat.eq_of_mul_eq_mul_right hp (by omega)
    have hcard1 := Finset.card_le_card hsub1
    have hcard2 := Finset.card_le_card hsub2
    rw [Finset.card_image_of_injective _ hinj, Finset.card_range] at hcard1 hcard2
    exact ⟨by exact_mod_cast hcard1, by exact_mod_cast hcard2⟩
  have hconst_lim : Tendsto (fun N : ℕ ↦
      (1 / ((N + 1 : ℕ) : ℝ)) *
        ∑ k ∈ Finset.range (N + 1), (if k % p = s₀ then L else 0)) atTop (𝓝 (r i * l j)) := by
    have hsum_eq : ∀ N : ℕ,
        (∑ k ∈ Finset.range (N + 1), (if k % p = s₀ then L else 0)) =
          (((Finset.range (N + 1)).filter (fun k ↦ k % p = s₀)).card : ℝ) * L := fun N ↦ by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    simp_rw [hsum_eq]
    have hlo_t : Tendsto (fun N : ℕ ↦ (1 / ((N + 1 : ℕ) : ℝ)) * ((N / p : ℕ) : ℝ) * L)
        atTop (𝓝 (r i * l j)) := by
      have hdiv : Tendsto (fun N : ℕ ↦ ((N / p : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ))
          atTop (𝓝 ((p : ℝ)⁻¹)) := by
        have h1 : ∀ N : ℕ, ((N : ℝ) - p) / (p * ((N + 1 : ℕ) : ℝ)) ≤
            ((N / p : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ) ∧
            ((N / p : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ) ≤ (N : ℝ) / (p * ((N + 1 : ℕ) : ℝ)) :=
          fun N ↦ by
            have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
            have hN1 : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos N
            have hmul_le : ((N / p : ℕ) : ℝ) * p ≤ N := by
              rw [mul_comm]; exact_mod_cast Nat.mul_div_le N p
            have hmul_gt : (N : ℝ) < ((N / p : ℕ) : ℝ) * p + p := by
              have := Nat.div_add_mod N p; have := Nat.mod_lt N hp
              have : N < (N / p) * p + p := by nlinarith
              exact_mod_cast this
            refine ⟨?_, ?_⟩
            · rw [div_le_div_iff₀ (mul_pos hp0 hN1) hN1]; nlinarith
            · rw [div_le_div_iff₀ hN1 (mul_pos hp0 hN1)]; nlinarith
        have hlo0 : Tendsto (fun N : ℕ ↦ ((N : ℝ) - p) / (p * ((N + 1 : ℕ) : ℝ)))
            atTop (𝓝 ((p : ℝ)⁻¹)) := by
          have h : Tendsto (fun N : ℕ ↦ ((1 : ℝ) - (p : ℝ) / N) / (p * (1 + (1 : ℝ) / N)))
              atTop (𝓝 ((p : ℝ)⁻¹)) := by
            have ht1 : Tendsto (fun N : ℕ ↦ (1 : ℝ) - (p : ℝ) / N) atTop (𝓝 1) := by
              simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
                ((tendsto_const_nhds (x := (p : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
            have ht2 : Tendsto (fun N : ℕ ↦ (p : ℝ) * (1 + (1 : ℝ) / N)) atTop (𝓝 (p : ℝ)) := by
              simpa using (tendsto_const_nhds (x := (p : ℝ))).mul
                ((tendsto_const_nhds (x := (1 : ℝ))).add
                  ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop))
            rw [← one_div (p : ℝ)]; exact ht1.div ht2 (Nat.cast_ne_zero.mpr hp.ne')
          refine h.congr' (eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩)
          have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
          push_cast; field_simp [hN0, hp0]
        have hhi0 : Tendsto (fun N : ℕ ↦ (N : ℝ) / (p * ((N + 1 : ℕ) : ℝ)))
            atTop (𝓝 ((p : ℝ)⁻¹)) := by
          have h : Tendsto (fun N : ℕ ↦ (1 : ℝ) / (p * (1 + (1 : ℝ) / N)))
              atTop (𝓝 ((p : ℝ)⁻¹)) := by
            have ht2 : Tendsto (fun N : ℕ ↦ (p : ℝ) * (1 + (1 : ℝ) / N)) atTop (𝓝 (p : ℝ)) := by
              simpa using (tendsto_const_nhds (x := (p : ℝ))).mul
                ((tendsto_const_nhds (x := (1 : ℝ))).add
                  ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop))
            rw [← one_div (p : ℝ)]
            exact (tendsto_const_nhds (x := (1 : ℝ))).div ht2 (Nat.cast_ne_zero.mpr hp.ne')
          refine h.congr' (eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩)
          have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
          push_cast; field_simp [hN0, hp0]
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo0 hhi0
          (Eventually.of_forall fun N ↦ (h1 N).1) (Eventually.of_forall fun N ↦ (h1 N).2)
      have hmul : Tendsto (fun N : ℕ ↦ (1 / ((N + 1 : ℕ) : ℝ)) * ((N / p : ℕ) : ℝ) * L)
          atTop (𝓝 ((p : ℝ)⁻¹ * L)) := by
        refine (hdiv.mul_const L).congr fun N ↦ ?_
        rw [div_eq_mul_inv, mul_comm ((N / p : ℕ) : ℝ), ← one_div, mul_assoc]
      have hL_eq : (p : ℝ)⁻¹ * L = r i * l j := by
        dsimp [L]; field_simp [Nat.cast_ne_zero.mpr hp.ne']
      rwa [hL_eq] at hmul
    have hhi_t : Tendsto (fun N : ℕ ↦ (1 / ((N + 1 : ℕ) : ℝ)) * (((N / p : ℕ) : ℝ) + 1) * L)
        atTop (𝓝 (r i * l j)) := by
      have h1 : Tendsto (fun N : ℕ ↦ (1 / ((N + 1 : ℕ) : ℝ)) * L) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
          (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)) |>.mul_const L
      simpa [mul_add, add_mul] using hlo_t.add h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_t hhi_t
      (Eventually.of_forall fun N ↦ ?_) (Eventually.of_forall fun N ↦ ?_)
    · have hL0 : 0 ≤ L := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hr i).le) (hl j).le
      have hN1 : (0 : ℝ) ≤ 1 / ((N + 1 : ℕ) : ℝ) := div_nonneg zero_le_one (Nat.cast_nonneg _)
      calc (1 / ((N + 1 : ℕ) : ℝ)) * ((N / p : ℕ) : ℝ) * L
          ≤ (1 / ((N + 1 : ℕ) : ℝ)) *
              (((Finset.range (N + 1)).filter (fun k ↦ k % p = s₀)).card : ℝ) * L :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hcount N).1 hN1) hL0
        _ = (1 / ((N + 1 : ℕ) : ℝ)) *
              ((((Finset.range (N + 1)).filter (fun k ↦ k % p = s₀)).card : ℝ) * L) :=
            mul_assoc _ _ _
    · have hL0 : 0 ≤ L := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hr i).le) (hl j).le
      have hN1 : (0 : ℝ) ≤ 1 / ((N + 1 : ℕ) : ℝ) := div_nonneg zero_le_one (Nat.cast_nonneg _)
      calc (1 / ((N + 1 : ℕ) : ℝ)) *
              ((((Finset.range (N + 1)).filter (fun k ↦ k % p = s₀)).card : ℝ) * L)
          = (1 / ((N + 1 : ℕ) : ℝ)) *
              (((Finset.range (N + 1)).filter (fun k ↦ k % p = s₀)).card : ℝ) * L :=
            (mul_assoc _ _ _).symm
        _ ≤ (1 / ((N + 1 : ℕ) : ℝ)) * (((N / p : ℕ) : ℝ) + 1) * L :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hcount N).2 hN1) hL0
  have hsum_split : ∀ N : ℕ,
      (1 / ((N + 1 : ℕ) : ℝ)) * ∑ k ∈ Finset.range (N + 1), a k =
        (1 / ((N + 1 : ℕ) : ℝ)) *
          ∑ k ∈ Finset.range (N + 1), (if k % p = s₀ then a k - L else 0) +
        (1 / ((N + 1 : ℕ) : ℝ)) *
          ∑ k ∈ Finset.range (N + 1), (if k % p = s₀ then L else 0) := fun N ↦ by
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hmod : k % p = s₀
    · simp [hmod]
    · simp only [hmod, ↓reduceIte, zero_add]
      dsimp [a]; rw [hzero k hmod, zero_div]
  have hrew : (fun N : ℕ ↦ (1 / ((N + 1 : ℕ) : ℝ)) *
      ∑ k ∈ Finset.range (N + 1), nonnegMatPow F k i j / lam ^ k) =
      fun N ↦ (1 / ((N + 1 : ℕ) : ℝ)) *
        ∑ k ∈ Finset.range (N + 1), (if k % p = s₀ then a k - L else 0) +
      (1 / ((N + 1 : ℕ) : ℝ)) *
        ∑ k ∈ Finset.range (N + 1), (if k % p = s₀ then L else 0) := funext hsum_split
  rw [hrew]
  have hces' : Tendsto (fun N : ℕ ↦ (1 / ((N + 1 : ℕ) : ℝ)) *
      ∑ k ∈ Finset.range (N + 1), (if k % p = s₀ then a k - L else 0)) atTop (𝓝 0) := by
    simpa [Function.comp_def, smul_eq_mul, one_div] using hces
  simpa using hces'.add hconst_lim

/-- **Aperiodic positive-recurrent limit theorem**: if `F` is irreducible with finite powers,
aperiodic, and admits positive left/right `lam`-eigenvectors normalized by `∑' i, l i * r i = 1`,
then `F ^ n_{ij} / lam ^ n → r i * l j` as `n → ∞` (proved via
`Invariant.tendsto_tvDist_pow_comp`). -/
theorem tendsto_nonnegMatPow_div_of_isPositiveRecurrentMat [Countable V] {F : V → V → ℝ}
    {lam : ℝ} (hfin : HasFiniteMatPowers F) (hF : IsIrreducibleMat F) (hap : IsAperiodicMat F)
    (hlam : 0 < lam) {l r : V → ℝ} (hl : ∀ i, 0 < l i) (hr : ∀ i, 0 < r i)
    (hl_eig : ∀ j, Summable (fun i ↦ l i * F i j) ∧ ∑' i, l i * F i j = lam * l j)
    (hr_eig : ∀ i, Summable (fun j ↦ F i j * r j) ∧ ∑' j, F i j * r j = lam * r i)
    (hlr_sum : Summable (fun i : V ↦ l i * r i)) (hlr_one : ∑' i : V, l i * r i = 1)
    (i j : V) :
    Tendsto (fun n : ℕ ↦ nonnegMatPow F n i j / lam ^ n) atTop (𝓝 (r i * l j)) := by
  have _ : Nonempty V := ⟨i⟩
  have hp1 : matPeriod F = 1 := (isAperiodicMat_iff_matPeriod_eq_one hfin hF).mp hap
  obtain ⟨m, _, hm⟩ := hF.exists_pos_pow i j
  have hcyc := tendsto_nonnegMatPow_cyclic_div_of_isPositiveRecurrentMat hfin hF hlam hl hr hl_eig
    hr_eig hlr_sum hlr_one i j 0 ⟨m, by simpa [hp1] using hm⟩
  simpa [hp1] using hcyc

/-- **Sufficiency of summable positive eigenvectors**: if an irreducible countable matrix `F`
with finite powers admits strictly positive left and right `lam`-eigenvectors `l, r` (`0 < lam`)
with `Summable (fun i ↦ l i * r i)`, then `HasPerronValue F lam` and
`IsPositiveRecurrentMat F lam`. -/
theorem hasPerronValue_and_isPositiveRecurrentMat_of_eigenvectors [Countable V] [Nonempty V]
    {F : V → V → ℝ} {lam : ℝ} (hfin : HasFiniteMatPowers F) (hF : IsIrreducibleMat F)
    (hlam : 0 < lam) {l r : V → ℝ} (hl : ∀ i, 0 < l i) (hr : ∀ i, 0 < r i)
    (hl_eig : ∀ j, Summable (fun i ↦ l i * F i j) ∧ ∑' i, l i * F i j = lam * l j)
    (hr_eig : ∀ i, Summable (fun j ↦ F i j * r j) ∧ ∑' j, F i j * r j = lam * r i)
    (hlr_sum : Summable (fun i : V ↦ l i * r i)) :
    HasPerronValue F lam ∧ IsPositiveRecurrentMat F lam := by
  obtain ⟨i₀⟩ := ‹Nonempty V›
  set S : ℝ := ∑' i : V, l i * r i
  have hS_pos : 0 < S := lt_of_lt_of_le (mul_pos (hl i₀) (hr i₀))
    (hlr_sum.le_tsum i₀ fun k _ ↦ (mul_pos (hl k) (hr k)).le)
  let l' : V → ℝ := fun i ↦ l i / S
  have hl' : ∀ i, 0 < l' i := fun i ↦ div_pos (hl i) hS_pos
  have hl'_eig : ∀ j, Summable (fun i ↦ l' i * F i j) ∧ ∑' i, l' i * F i j = lam * l' j :=
    fun j ↦ by
      have hterm : (fun i : V ↦ l' i * F i j) = fun i ↦ (l i * F i j) / S := funext fun i ↦ by
        dsimp [l']; ring
      rw [hterm]
      refine ⟨(hl_eig j).1.div_const S, ?_⟩
      rw [tsum_div_const, (hl_eig j).2]; dsimp [l']; ring
  have hl'r_sum : Summable (fun i : V ↦ l' i * r i) := by
    have hterm : (fun i : V ↦ l' i * r i) = fun i ↦ (l i * r i) / S := funext fun i ↦ by
      dsimp [l']; ring
    rw [hterm]; exact hlr_sum.div_const S
  have hl'r_one : ∑' i : V, l' i * r i = 1 := by
    have hterm : (fun i : V ↦ l' i * r i) = fun i ↦ (l i * r i) / S := funext fun i ↦ by
      dsimp [l']; ring
    rw [hterm, tsum_div_const, div_self hS_pos.ne']
  have hrec : IsRecurrentMat F lam := by
    let _ : MeasurableSpace V := ⊤
    have _ : MeasurableSingletonClass V := ⟨fun _ ↦ trivial⟩
    let _ := isMarkovKernel_hTransformKernel hF.nonneg hlam hr hr_eig
    let _ := isIrreducible_hTransformKernel hfin hF hlam hr
    set P := hTransformKernel F lam r
    set π : Measure V := Measure.sum fun k ↦ ENNReal.ofReal (l' k * r k) • Measure.dirac k
    have hπ_prob : IsProbabilityMeasure π := ⟨by
      rw [Measure.sum_apply _ MeasurableSet.univ]
      simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
        Set.indicator_univ, Pi.one_apply, mul_one]
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ (mul_pos (hl' k) (hr k)).le) hl'r_sum,
        hl'r_one, ENNReal.ofReal_one]⟩
    have hπ_inv : P.Invariant π :=
      invariant_hTransform_sum hF.nonneg hlam hr (fun k ↦ (hl' k).le) hl'_eig
    have hposP : P.IsPositiveRecurrent i₀ := hπ_inv.isPositiveRecurrent_of_isIrreducible i₀
    have hrecP : P.IsRecurrent i₀ := hposP.isRecurrent
    rw [Kernel.isRecurrent_iff_tsum_eq_top] at hrecP
    dsimp only [P] at hrecP
    simp_rw [hTransformKernel_pow_apply_singleton hF.nonneg hlam hr _ i₀ i₀,
      div_self (hr i₀).ne', ENNReal.ofReal_one, mul_one] at hrecP
    exact (isRecurrentMat_iff_tsum_zero_eq_top hfin hF hlam i₀).mpr hrecP
  have hposMat : IsPositiveRecurrentMat F lam :=
    (isPositiveRecurrentMat_iff_summable_mul hfin hF hlam hrec hl' hr hl'_eig hr_eig).mpr hl'r_sum
  have hp_pos : 0 < matPeriod F := one_le_matPeriod_of_isIrreducibleMat hfin hF
  refine ⟨⟨hlam, fun _ ↦ hp_pos, fun i ↦ ?_⟩, hposMat⟩
  have hcyc := tendsto_nonnegMatPow_cyclic_div_of_isPositiveRecurrentMat hfin hF hlam hl' hr hl'_eig
    hr_eig hl'r_sum hl'r_one i i 0 ⟨0, by simp⟩
  simp only [add_zero] at hcyc
  set c := (matPeriod F : ℝ) * r i * l' i
  have hc_pos : 0 < c := mul_pos (mul_pos (by exact_mod_cast hp_pos) (hr i)) (hl' i)
  have hexp0 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k * matPeriod F : ℕ) : ℝ)) atTop (𝓝 0) :=
    (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
      (tendsto_natCast_atTop_atTop.comp (Filter.tendsto_id.atTop_mul_const' hp_pos))
  have hrpow1 : Tendsto (fun k : ℕ ↦
      (nonnegMatPow F (k * matPeriod F) i i / lam ^ (k * matPeriod F)) ^
        ((1 : ℝ) / ((k * matPeriod F : ℕ) : ℝ))) atTop (𝓝 1) := by
    simpa [Real.rpow_zero] using hcyc.rpow hexp0 (Or.inl hc_pos.ne')
  have hmul : Tendsto (fun k : ℕ ↦
      lam * (nonnegMatPow F (k * matPeriod F) i i / lam ^ (k * matPeriod F)) ^
        ((1 : ℝ) / ((k * matPeriod F : ℕ) : ℝ))) atTop (𝓝 lam) := by
    simpa [mul_one] using hrpow1.const_mul lam
  refine hmul.congr' (eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩)
  have hkp : (0 : ℝ) < ((k * matPeriod F : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos (by omega) hp_pos
  have hdiv_eq : (nonnegMatPow F (k * matPeriod F) i i / lam ^ (k * matPeriod F)) ^
      (1 / ((k * matPeriod F : ℕ) : ℝ)) =
      nonnegMatPow F (k * matPeriod F) i i ^ (1 / ((k * matPeriod F : ℕ) : ℝ)) / lam := by
    rw [Real.div_rpow (nonnegMatPow_nonneg _ _ _ _) (pow_nonneg hlam.le _),
      ← Real.rpow_natCast lam (k * matPeriod F), ← Real.rpow_mul hlam.le,
      mul_one_div_cancel hkp.ne', Real.rpow_one]
  rw [hdiv_eq, mul_div_cancel₀ _ hlam.ne']

end LimitTheorems

end ProbabilityTheory.Kernel
