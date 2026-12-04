module

public import PaperLib.Dynamics.IntervalMap.PiecewiseC1Map

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Regular
import TauCeti.MeasureTheory.MeasurableSpace.Finpartition

/-!
# Rokhlin's Entropy Formula for Piecewise $C^1$ Measure-Preserving Interval Maps

This module proves Rokhlin's formula for the Kolmogorov–Sinai metric entropy of any piecewise $C^1$
transformation of $[0, 1]$ preserving Lebesgue probability measure
(`ProbabilityTheory.unitUniformMeasure`), under standard Lean axioms:

1. **Dyadic partition approximation**: Kolmogorov–Sinai entropy equals the supremum of dynamical
   partition entropies along refinements by dyadic partitions of $[0, 1]$.
2. **Lower bound**: approximating $\log |f'|$ from below by dyadic step functions and applying
   dominated convergence yields $\mathrm{ofReal}(\int \log |f'|) \le h_\mu(f)$.
3. **Upper bound and Rokhlin's identity**: combining the single-step dyadic pullback upper bound
   $h_\mu(f) \le \mathrm{ofReal}(\int \log |f'| + \log 2)$ with Abramov's iteration law and the
   chain rule for iterates yields $h_\mu(f) = \mathrm{ofReal}(\int \log |f'|)$.
4. **Canonical entropy witnesses**: exact evaluation on the identity map ($0$) and the symmetric
   tent map ($\log 2$).

## Main declarations

* `Dynamics.IsPiecewiseC1OnIcc.le_kolmogorovSinaiEntropy`,
  `Dynamics.IsPiecewiseC1OnIcc.kolmogorovSinaiEntropy_le_add_log_two`,
  `Dynamics.IsPiecewiseC1OnIcc.kolmogorovSinaiEntropy_eq_integral_log_abs_deriv`,
  `Dynamics.IsPiecewiseC1OnIcc.kolmogorovSinaiEntropy_toReal_eq_integral_log_abs_deriv`
* `Dynamics.IsPiecewiseC1.le_kolmogorovSinaiEntropy`,
  `Dynamics.kolmogorovSinaiEntropy_eq_integral_log_abs_deriv`,
  `Dynamics.kolmogorovSinaiEntropy_toReal_eq_integral_log_abs_deriv`
* `Dynamics.kolmogorovSinaiEntropy_id_unitUniformMeasure`,
  `Dynamics.kolmogorovSinaiEntropy_tentMap_unitUniformMeasure`,
  `Dynamics.kolmogorovSinaiEntropy_toReal_tentMap_unitUniformMeasure`
-/

public section

noncomputable section

open Filter Finset Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology unitInterval symmDiff

namespace Dynamics

/-! ### 1. Partition Entropy and Dyadic Approximation Helpers -/

private lemma sum_erase_empty_image {α X M : Type*} [AddCommMonoid M] (s : Finset α)
    (φ : α → Set X) (hdisj : (s : Set α).PairwiseDisjoint φ) (g : Set X → M) (hg : g ∅ = 0) :
    ∑ B ∈ (s.image φ).erase ∅, g B = ∑ a ∈ s, g (φ a) := by
  classical
  have heq : (s.image φ).erase ∅ = (s.filter fun a ↦ φ a ≠ ∅).image φ := by
    ext B; simp only [mem_erase, Finset.mem_image, mem_filter]
    exact ⟨fun ⟨hB, a, ha, h⟩ ↦ ⟨a, ⟨ha, h ▸ hB⟩, h⟩,
      fun ⟨a, ⟨ha, hne⟩, h⟩ ↦ ⟨h ▸ hne, a, ha, h⟩⟩
  have hinj : Set.InjOn φ ↑(s.filter fun a ↦ φ a ≠ ∅) := fun a₁ h₁ a₂ h₂ h12 ↦ by
    simp only [mem_coe, mem_filter] at h₁ h₂; by_contra hne
    have hd : Disjoint (φ a₁) (φ a₂) := hdisj h₁.1 h₂.1 hne
    rw [h12] at hd
    exact h₂.2 (Set.bot_eq_empty ▸ disjoint_self.mp hd)
  rw [heq, sum_image hinj, ← sum_filter_add_sum_filter_not s (fun a ↦ φ a ≠ ∅),
    sum_eq_zero (s := s.filter fun a ↦ ¬φ a ≠ ∅) fun a ha ↦ by
      rw [Classical.not_not.mp (mem_filter.mp ha).2, hg], add_zero]

private def finpartitionOfDisjoint {X ι : Type*} [Fintype ι] (S : ι → Set X)
    (hdisj : Pairwise (Function.onFun Disjoint S)) : Finpartition (Set.univ : Set X) := by
  classical
  refine Finpartition.ofErase (Finset.univ.image (Option.elim · (⋃ i, S i)ᶜ S)) ?_ ?_
  · refine Finset.supIndep_iff_pairwiseDisjoint.mpr fun A hA B hB hAB ↦ ?_
    obtain ⟨o₁, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hA)
    obtain ⟨o₂, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hB)
    cases o₁ <;> cases o₂
    · exact absurd rfl hAB
    · exact disjoint_compl_left.mono_right (Set.subset_iUnion S _)
    · exact disjoint_compl_right.mono_left (Set.subset_iUnion S _)
    · exact hdisj fun hij ↦ hAB (by rw [hij])
  · rw [Finset.sup_id_set_eq_sUnion]; ext x
    simp only [Set.mem_sUnion, Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and,
      Set.mem_univ, iff_true]
    by_cases hx : x ∈ ⋃ i, S i
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx; exact ⟨S i, ⟨some i, rfl⟩, hi⟩
    · exact ⟨(⋃ i, S i)ᶜ, ⟨none, rfl⟩, hx⟩

private lemma mem_parts_finpartitionOfDisjoint_iff {X ι : Type*} [Fintype ι] (S : ι → Set X)
    (hdisj : Pairwise (Function.onFun Disjoint S)) {A : Set X} :
    A ∈ (finpartitionOfDisjoint S hdisj).parts ↔
      A ≠ ∅ ∧ ((A = (⋃ i, S i)ᶜ) ∨ ∃ i, A = S i) := by
  classical
  change A ∈ (Finset.univ.image (Option.elim · (⋃ i, S i)ᶜ S)).erase ∅ ↔ _
  simp only [Finset.mem_erase, Finset.mem_image, Finset.mem_univ, true_and, ne_eq]
  refine ⟨fun ⟨h, o, ho⟩ ↦ ⟨h, ?_⟩, fun ⟨h, h'⟩ ↦ ?_⟩
  · rcases o with _ | i
    · exact Or.inl ho.symm
    · exact Or.inr ⟨i, ho.symm⟩
  · rcases h' with rfl | ⟨i, rfl⟩
    · exact ⟨h, none, rfl⟩
    · exact ⟨h, some i, rfl⟩

private lemma measurableSet_of_mem_finpartitionOfDisjoint {X ι : Type*} [MeasurableSpace X]
    [Fintype ι] {S : ι → Set X} (hdisj : Pairwise (Function.onFun Disjoint S))
    (hmeas : ∀ i, MeasurableSet (S i)) {A : Set X}
    (hA : A ∈ (finpartitionOfDisjoint S hdisj).parts) : MeasurableSet A := by
  rcases (mem_parts_finpartitionOfDisjoint_iff S hdisj).mp hA with ⟨-, rfl | ⟨i, rfl⟩⟩
  · exact (MeasurableSet.iUnion hmeas).compl
  · exact hmeas i

private lemma sum_parts_finpartitionOfDisjoint {X ι M : Type*} [Fintype ι] [AddCommMonoid M]
    (S : ι → Set X) (hdisj : Pairwise (Function.onFun Disjoint S))
    (g : Set X → M) (hg : g ∅ = 0) :
    ∑ A ∈ (finpartitionOfDisjoint S hdisj).parts, g A = g (⋃ i, S i)ᶜ + ∑ i : ι, g (S i) := by
  classical
  have hpd : ((Finset.univ : Finset (Option ι)) : Set (Option ι)).PairwiseDisjoint
      (Option.elim · (⋃ i, S i)ᶜ S) := by
    rintro (_ | i) _ (_ | j) _ hne
    · exact absurd rfl hne
    · exact disjoint_compl_left.mono_right (Set.subset_iUnion S j)
    · exact disjoint_compl_right.mono_left (Set.subset_iUnion S i)
    · exact hdisj fun hij ↦ hne (congrArg some hij)
  change ∑ A ∈ (Finset.univ.image (Option.elim · (⋃ i, S i)ᶜ S)).erase ∅, g A = _
  rw [sum_erase_empty_image Finset.univ _ hpd g hg, Fintype.sum_option]; rfl

private lemma sum_negMulLog_le_log_card' {ι : Type*} (s : Finset ι) {p : ι → ℝ}
    (hp0 : ∀ i ∈ s, 0 ≤ p i) (hp1 : ∑ i ∈ s, p i = 1) :
    ∑ i ∈ s, Real.negMulLog (p i) ≤ Real.log s.card := by
  have hpos : 0 < (s.card : ℝ) := by
    by_contra h0
    have hc : s.card = 0 := Nat.eq_zero_of_le_zero (by exact_mod_cast not_lt.mp h0)
    rw [Finset.card_eq_zero.mp hc, Finset.sum_empty] at hp1; exact zero_ne_one hp1
  have hj := Real.concaveOn_negMulLog.le_map_sum (t := s) (w := fun _ ↦ (s.card : ℝ)⁻¹) (p := p)
    (fun _ _ ↦ inv_nonneg.mpr hpos.le) (by rw [Finset.sum_const, nsmul_eq_mul,
      mul_inv_cancel₀ hpos.ne']) hp0
  simp only [smul_eq_mul, ← Finset.mul_sum, hp1, mul_one] at hj
  rw [Real.negMulLog, Real.log_inv, mul_neg, neg_mul, neg_neg] at hj
  exact (mul_le_mul_iff_of_pos_left (inv_pos.mpr hpos)).mp hj

private lemma sum_mul_negMulLog_div_le {ι : Type*} (s : Finset ι) {p q : ι → ℝ}
    (hp : ∀ i ∈ s, 0 ≤ p i) (hq : ∀ i ∈ s, 0 ≤ q i)
    (hpq0 : ∀ i ∈ s, q i = 0 → p i = 0) :
    ∑ i ∈ s, q i * Real.negMulLog (p i / q i) ≤
      (∑ i ∈ s, q i) * Real.negMulLog ((∑ i ∈ s, p i) / (∑ i ∈ s, q i)) := by
  by_cases hQ0 : ∑ i ∈ s, q i = 0
  · have hq0 : ∀ i ∈ s, q i = 0 := (Finset.sum_eq_zero_iff_of_nonneg hq).mp hQ0
    rw [Finset.sum_eq_zero fun i hi ↦ by rw [hq0 i hi, zero_mul], hQ0, zero_mul]
  · have hQ_pos : 0 < ∑ i ∈ s, q i := lt_of_le_of_ne (Finset.sum_nonneg hq) (Ne.symm hQ0)
    have hj := Real.concaveOn_negMulLog.le_map_sum (t := s) (w := fun i ↦ q i / ∑ j ∈ s, q j)
      (p := fun i ↦ p i / q i) (fun i hi ↦ div_nonneg (hq i hi) hQ_pos.le)
      (by rw [← Finset.sum_div, div_self hQ0]) (fun i hi ↦ div_nonneg (hp i hi) (hq i hi))
    have hsum_arg : ∑ i ∈ s, (q i / ∑ j ∈ s, q j) • (p i / q i) =
        (∑ i ∈ s, p i) / ∑ j ∈ s, q j := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      simp only [smul_eq_mul]; by_cases hqi : q i = 0
      · simp [hqi, hpq0 i hi hqi]
      · rw [div_mul_div_comm, mul_comm (q i) (p i), mul_div_mul_right _ _ hqi]
    rw [hsum_arg] at hj
    have hmul := mul_le_mul_of_nonneg_left hj hQ_pos.le
    rw [Finset.mul_sum] at hmul
    exact (Finset.sum_congr rfl fun i _ ↦ by
      simp only [smul_eq_mul]; rw [← mul_assoc, mul_div_cancel₀ _ hQ0]).le.trans hmul

private lemma tendsto_ofReal_sub_inv_succ (x : ℝ) :
    Tendsto (fun n : ℕ ↦ ENNReal.ofReal (x - 1 / ((n + 1 : ℕ) : ℝ))) atTop
      (𝓝 (ENNReal.ofReal x)) := by
  have h0 : Tendsto (fun n : ℕ ↦ x - 1 / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 (x - 0)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)))
  rw [sub_zero] at h0; exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp h0

private lemma sum_measureReal_inter_parts {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {P : Finpartition (Set.univ : Set X)}
    (hP : ∀ A ∈ P.parts, MeasurableSet A) {B : Set X} (hB : MeasurableSet B) :
    ∑ A ∈ P.parts, μ.real (A ∩ B) = μ.real B := by
  have hsup : (⋃ A ∈ P.parts, A) = Set.univ := by
    simpa [Finset.sup_id_set_eq_sUnion] using P.sup_parts
  have hunion : (⋃ A ∈ P.parts, A ∩ B) = B := Set.Subset.antisymm
    (Set.iUnion₂_subset fun _ _ ↦ Set.inter_subset_right) fun x hxB ↦
      let ⟨A, hA, hxA⟩ := Set.mem_iUnion₂.mp (hsup.symm ▸ Set.mem_univ x)
      Set.mem_iUnion₂.mpr ⟨A, hA, hxA, hxB⟩
  conv_rhs => rw [← hunion]
  exact (measureReal_biUnion_finset (μ := μ) (f := fun A ↦ A ∩ B)
    (fun _ h₁ _ h₂ hne ↦ (P.disjoint h₁ h₂ hne).mono Set.inter_subset_left Set.inter_subset_left)
    (fun A hA ↦ (hP A hA).inter hB)).symm

private lemma condPartitionEntropy_eq_sum {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {P Q : Finpartition (Set.univ : Set X)}
    (hP : ∀ A ∈ P.parts, MeasurableSet A) (hQ : ∀ B ∈ Q.parts, MeasurableSet B) :
    condPartitionEntropy μ P Q =
      ∑ B ∈ Q.parts, ∑ A ∈ P.parts, μ.real B * Real.negMulLog (μ.real (A ∩ B) / μ.real B) := by
  have hinf : partitionEntropy μ (P ⊓ Q) =
      ∑ B ∈ Q.parts, ∑ A ∈ P.parts, Real.negMulLog (μ.real (A ∩ B)) := by
    rw [partitionEntropy_def, Finpartition.parts_inf, Set.bot_eq_empty,
      sum_erase_empty_image (P.parts ×ˢ Q.parts) (fun bc ↦ bc.1 ∩ bc.2)
        (fun bc₁ h₁ bc₂ h₂ hne ↦ ?_) _ (by simp), Finset.sum_product, Finset.sum_comm]
    rcases ne_or_eq bc₁.1 bc₂.1 with h1 | h1
    · exact (P.disjoint (Finset.mem_product.mp h₁).1 (Finset.mem_product.mp h₂).1 h1).mono
        Set.inter_subset_left Set.inter_subset_left
    · exact (Q.disjoint (Finset.mem_product.mp h₁).2 (Finset.mem_product.mp h₂).2
        fun h2 ↦ hne (Prod.ext h1 h2)).mono Set.inter_subset_right Set.inter_subset_right
  rw [condPartitionEntropy_def, hinf, partitionEntropy_def]
  rw [Finset.sum_congr rfl fun B hB ↦ show ∑ A ∈ P.parts, Real.negMulLog (μ.real (A ∩ B)) =
      Real.negMulLog (μ.real B) +
        ∑ A ∈ P.parts, μ.real B * Real.negMulLog (μ.real (A ∩ B) / μ.real B) by
    by_cases hB0 : μ.real B = 0
    · have hA0 (A : Set X) : μ.real (A ∩ B) = 0 :=
        le_antisymm ((measureReal_mono Set.inter_subset_right).trans_eq hB0) measureReal_nonneg
      simp [hB0, hA0]
    · have hterm (A : Set X) : Real.negMulLog (μ.real (A ∩ B)) =
          (μ.real (A ∩ B) / μ.real B) * Real.negMulLog (μ.real B) +
            μ.real B * Real.negMulLog (μ.real (A ∩ B) / μ.real B) := by
        conv_lhs => rw [show μ.real (A ∩ B) = μ.real B * (μ.real (A ∩ B) / μ.real B) from
          (mul_div_cancel₀ _ hB0).symm]
        exact Real.negMulLog_mul _ _
      rw [Finset.sum_congr rfl fun A _ ↦ hterm A, Finset.sum_add_distrib, ← Finset.sum_mul,
        ← Finset.sum_div, sum_measureReal_inter_parts hP (hQ B hB), div_self hB0, one_mul],
    Finset.sum_add_distrib, add_sub_cancel_left]

private lemma dynamicalPartitionEntropy_mono {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {T : X → X} (hT : MeasurePreserving T μ μ)
    {P Q : Finpartition (Set.univ : Set X)} (hP : ∀ A ∈ P.parts, MeasurableSet A)
    (hQ : ∀ B ∈ Q.parts, MeasurableSet B) (hQP : Q ≤ P) :
    dynamicalPartitionEntropy T μ P ≤ dynamicalPartitionEntropy T μ Q := by
  have href (n : ℕ) : Q.dynamicalRefinement T n ≤ P.dynamicalRefinement T n := by
    induction n with
    | zero => simp
    | succ n ih => exact inf_le_inf hQP (Finpartition.preimage_mono ih T)
  exact le_of_tendsto_of_tendsto (hT.tendsto_partitionEntropy_div hP)
    (hT.tendsto_partitionEntropy_div hQ) ((eventually_ge_atTop 1).mono fun n _ ↦
      div_le_div_of_nonneg_right (partitionEntropy_anti
        (fun _ ↦ Q.measurableSet_of_mem_dynamicalRefinement hQ hT.measurable n) (href n))
        (Nat.cast_nonneg n))

private lemma dynamicalPartitionEntropy_le_condPartitionEntropy_preimage {X : Type*}
    [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {T : X → X}
    (hT : MeasurePreserving T μ μ) {P : Finpartition (Set.univ : Set X)}
    (hP : ∀ A ∈ P.parts, MeasurableSet A) :
    dynamicalPartitionEntropy T μ P ≤ condPartitionEntropy μ P (P.preimage T) := by
  have hrec (k : ℕ) : partitionEntropy μ (P.dynamicalRefinement T (k + 1)) ≤
      partitionEntropy μ P + (k : ℝ) * condPartitionEntropy μ P (P.preimage T) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hk_le : P.dynamicalRefinement T (k + 1) ≤ P := by
        clear ih; induction k with
        | zero => rw [P.dynamicalRefinement_one T]
        | succ m ihm => rw [P.dynamicalRefinement_add T (m + 1) 1]; exact inf_le_left.trans ihm
      rw [P.dynamicalRefinement_succ T (k + 1), partitionEntropy_inf_eq_add_condPartitionEntropy,
        hT.partitionEntropy_preimage
          (fun _ ↦ P.measurableSet_of_mem_dynamicalRefinement hP hT.measurable (k + 1)),
        Nat.cast_add, Nat.cast_one, add_mul, one_mul, ← add_assoc]
      exact add_le_add ih (condPartitionEntropy_mono_right hP
        (fun _ ↦ Finpartition.measurableSet_of_mem_preimage
          (fun _ ↦ P.measurableSet_of_mem_dynamicalRefinement hP hT.measurable (k + 1))
          hT.measurable) (Finpartition.preimage_mono hk_le T))
  have hdiv0 (a : ℝ) : Tendsto (fun k : ℕ ↦ a / ((k + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  have hrat : Tendsto (fun k : ℕ ↦ ((k : ℝ) / ((k + 1 : ℕ) : ℝ))) atTop (𝓝 1) := by
    have h1 : Tendsto (fun k : ℕ ↦ (1 : ℝ) - 1 / ((k + 1 : ℕ) : ℝ)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub (hdiv0 1)
    exact h1.congr fun k ↦ by
      rw [one_sub_div (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k))]; push_cast; ring_nf
  have hlim : Tendsto (fun k : ℕ ↦ partitionEntropy μ P / ((k + 1 : ℕ) : ℝ) +
      ((k : ℝ) / ((k + 1 : ℕ) : ℝ)) * condPartitionEntropy μ P (P.preimage T)) atTop
      (𝓝 (condPartitionEntropy μ P (P.preimage T))) := by
    simpa using (hdiv0 (partitionEntropy μ P)).add
      (hrat.mul_const (condPartitionEntropy μ P (P.preimage T)))
  refine le_of_tendsto_of_tendsto
    ((hT.tendsto_partitionEntropy_div hP).comp (tendsto_add_atTop_nat 1)) hlim
    (Eventually.of_forall fun k ↦ (div_le_div_of_nonneg_right (hrec k) (by positivity)).trans_eq
      (by dsimp only [Function.comp_apply]; rw [add_div, mul_div_right_comm]))

private def dyadicIco (m : ℕ) (k : Fin (2 ^ m)) : Set ℝ :=
  Set.Ico ((k.1 : ℝ) / (2 : ℝ) ^ m) (((k.1 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m)

private lemma dyadicIco_len (m : ℕ) (k : Fin (2 ^ m)) :
    (((k.1 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m) - ((k.1 : ℝ) / (2 : ℝ) ^ m) = (1 / 2 : ℝ) ^ m := by
  rw [← sub_div]; push_cast; simp only [add_sub_cancel_left, one_div, inv_pow]

private lemma measureReal_dyadicIco (m : ℕ) (k : Fin (2 ^ m)) :
    unitUniformMeasure.real (dyadicIco m k) = (1 / 2 : ℝ) ^ m := by
  have hp : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hsub : dyadicIco m k ⊆ Set.Icc 0 1 := fun x hx ↦
    ⟨(div_nonneg (Nat.cast_nonneg k.1) hp.le).trans hx.1,
      hx.2.le.trans ((div_le_one hp).mpr (by exact_mod_cast k.2))⟩
  rw [unitUniformMeasure_real_of_subset hsub, dyadicIco, Measure.real, Real.volume_Ico,
    dyadicIco_len, ENNReal.toReal_ofReal (by positivity)]

private lemma pairwise_disjoint_dyadicIco (m : ℕ) :
    Pairwise (Function.onFun Disjoint (dyadicIco m)) := by
  intro k₁ k₂ hne; rw [Function.onFun, Set.disjoint_left]; intro x hx₁ hx₂
  have hp : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · linarith [div_le_div_of_nonneg_right (by exact_mod_cast hlt : ((k₁.1 + 1 : ℕ) : ℝ) ≤ k₂.1)
      hp.le, hx₁.2, hx₂.1]
  · linarith [div_le_div_of_nonneg_right (by exact_mod_cast hgt : ((k₂.1 + 1 : ℕ) : ℝ) ≤ k₁.1)
      hp.le, hx₂.2, hx₁.1]

private lemma iUnion_dyadicIco (m : ℕ) :
    (⋃ k : Fin (2 ^ m), dyadicIco m k) = Set.Ico (0 : ℝ) 1 := by
  have hp : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  ext x; simp only [Set.mem_iUnion, dyadicIco, Set.mem_Ico]
  refine ⟨fun ⟨k, h1, h2⟩ ↦ ⟨(div_nonneg (Nat.cast_nonneg k.1) hp.le).trans h1,
      h2.trans_le ((div_le_one hp).mpr (by exact_mod_cast k.2))⟩, fun ⟨hx0, hx1⟩ ↦ ?_⟩
  refine ⟨⟨⌊x * (2 : ℝ) ^ m⌋₊, (Nat.floor_lt (mul_nonneg hx0 hp.le)).mpr
    (by exact_mod_cast mul_lt_of_lt_one_left hp hx1)⟩, ?_, ?_⟩
  · rw [div_le_iff₀ hp]; exact Nat.floor_le (mul_nonneg hx0 hp.le)
  · rw [lt_div_iff₀ hp]; push_cast; exact Nat.lt_floor_add_one (x * (2 : ℝ) ^ m)

private def dyadicPartition (m : ℕ) : Finpartition (Set.univ : Set ℝ) :=
  finpartitionOfDisjoint (dyadicIco m) (pairwise_disjoint_dyadicIco m)

private lemma measurableSet_of_mem_dyadicPartition (m : ℕ) {B : Set ℝ}
    (hB : B ∈ (dyadicPartition m).parts) : MeasurableSet B :=
  measurableSet_of_mem_finpartitionOfDisjoint (pairwise_disjoint_dyadicIco m)
    (fun _ ↦ measurableSet_Ico) hB

private lemma dyadicIco_succ_subset (m : ℕ) (k : Fin (2 ^ (m + 1))) :
    dyadicIco (m + 1) k ⊆
      dyadicIco m ⟨k.1 / 2, Nat.div_lt_of_lt_mul (by rw [mul_comm, ← pow_succ]; exact k.2)⟩ := by
  intro x ⟨hx1, hx2⟩
  have hp : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hp1 : (2 : ℝ) ^ (m + 1) = 2 * (2 : ℝ) ^ m := by ring
  refine ⟨le_trans ?_ hx1, hx2.trans_le ?_⟩
  · rw [hp1, div_le_div_iff₀ hp (by positivity)]
    have h : (2 : ℝ) * (k.1 / 2 : ℕ) ≤ k.1 := by exact_mod_cast Nat.mul_div_le k.1 2
    nlinarith
  · rw [hp1, div_le_div_iff₀ (by positivity) hp]
    have h : ((k.1 + 1 : ℕ) : ℝ) ≤ 2 * ((k.1 / 2 + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : k.1 + 1 ≤ 2 * (k.1 / 2 + 1))
    nlinarith

private lemma dyadicPartition_antitone : Antitone dyadicPartition := by
  refine antitone_nat_of_succ_le fun m B hB ↦ ?_
  rcases (mem_parts_finpartitionOfDisjoint_iff (dyadicIco (m + 1)) _).mp hB with
    ⟨hBne, rfl | ⟨k, rfl⟩⟩
  · exact ⟨(Set.Ico (0 : ℝ) 1)ᶜ, (mem_parts_finpartitionOfDisjoint_iff (dyadicIco m) _).mpr
      (by rw [iUnion_dyadicIco]; exact ⟨Set.nonempty_iff_ne_empty.mp ⟨-1, by simp⟩, Or.inl rfl⟩),
      by rw [iUnion_dyadicIco]⟩
  · let k' : Fin (2 ^ m) :=
      ⟨k.1 / 2, Nat.div_lt_of_lt_mul (by rw [mul_comm, ← pow_succ]; exact k.2)⟩
    have hsub := dyadicIco_succ_subset m k
    exact ⟨dyadicIco m k', (mem_parts_finpartitionOfDisjoint_iff (dyadicIco m) _).mpr
      ⟨Set.nonempty_iff_ne_empty.mp ((Set.nonempty_iff_ne_empty.mpr hBne).mono hsub),
        Or.inr ⟨k', rfl⟩⟩, hsub⟩

private lemma exists_dyadic_bipartition_symmDiff_lt {B : Set ℝ} (hB : MeasurableSet B)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (m : ℕ) (A : Set ℝ), MeasurableSet A ∧ dyadicPartition m ≤ Finpartition.bipartition A ∧
      unitUniformMeasure (B ∆ A) < ENNReal.ofReal δ := by
  classical
  let B' := B ∩ Set.Ioo (0 : ℝ) 1
  have hBB'_null : unitUniformMeasure (B ∆ B') = 0 :=
    measure_mono_null (fun x hx ↦ show x ∉ Set.Ioo (0 : ℝ) 1 from fun hx01 ↦ by
      rcases hx with ⟨hxB, hxn⟩ | ⟨⟨hxB, _⟩, hxn⟩
      · exact hxn ⟨hxB, hx01⟩
      · exact hxn hxB) (ae_iff.mp ae_mem_Ioo_unitUniformMeasure)
  have hε2 : (0 : ℝ≥0∞) < ENNReal.ofReal (δ / 2) := ENNReal.ofReal_pos.mpr (half_pos hδ)
  obtain ⟨U, hB'U, hU_open, hU_lt⟩ :=
    B'.exists_isOpen_lt_add (measure_ne_top unitUniformMeasure B') hε2.ne'
  let Um : ℕ → Set ℝ := fun m ↦
    ⋃ k ∈ (Finset.univ.filter fun k : Fin (2 ^ m) ↦ dyadicIco m k ⊆ U), dyadicIco m k
  have hUm_meas (m : ℕ) : MeasurableSet (Um m) :=
    MeasurableSet.biUnion (Finset.univ.filter _).countable_toSet fun _ _ ↦ measurableSet_Ico
  have hUm_mono : Monotone Um := monotone_nat_of_le_succ fun m x hx ↦ by
    obtain ⟨k, hk_mem, hxk⟩ := Set.mem_iUnion₂.mp hx
    obtain ⟨l, hxl⟩ := Set.mem_iUnion.mp
      ((iUnion_dyadicIco (m + 1)).symm ▸ (iUnion_dyadicIco m ▸ Set.mem_iUnion.mpr ⟨k, hxk⟩))
    have hkl' : k = ⟨l.1 / 2,
        Nat.div_lt_of_lt_mul (by rw [mul_comm, ← pow_succ]; exact l.2)⟩ := by
      by_contra hne
      exact Set.disjoint_left.mp (pairwise_disjoint_dyadicIco m hne) hxk
        (dyadicIco_succ_subset m l hxl)
    exact Set.mem_iUnion₂.mpr ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (dyadicIco_succ_subset m l).trans (hkl' ▸ (Finset.mem_filter.mp hk_mem).2)⟩, hxl⟩
  have hUm_union : (⋃ m : ℕ, Um m) = U ∩ Set.Ico (0 : ℝ) 1 := by
    refine Set.Subset.antisymm (Set.iUnion_subset fun m ↦ Set.iUnion₂_subset fun k hk ↦
      Set.subset_inter (Finset.mem_filter.mp hk).2
        (iUnion_dyadicIco m ▸ Set.subset_iUnion (dyadicIco m) k)) fun x ⟨hxU, hx01⟩ ↦ ?_
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hU_open x hxU
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hr_pos (by norm_num : (1 / 2 : ℝ) < 1)
    obtain ⟨k, hxk⟩ := Set.mem_iUnion.mp ((iUnion_dyadicIco m).symm ▸ hx01)
    exact Set.mem_iUnion.mpr ⟨m, Set.mem_iUnion₂.mpr
      ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun z hz ↦ hr_sub <| by
        rw [Metric.mem_ball, Real.dist_eq]
        exact (abs_lt.mpr ⟨by linarith [hz.1, hxk.2, dyadicIco_len m k],
          by linarith [hz.2, hxk.1, dyadicIco_len m k]⟩).trans hm⟩, hxk⟩⟩
  have htend := tendsto_measure_iUnion_atTop (μ := unitUniformMeasure) hUm_mono
  rw [hUm_union] at htend
  obtain ⟨m, hm_lt⟩ := (htend.eventually
    ((isOpen_lt continuous_const (continuous_id.add continuous_const)).mem_nhds
      (ENNReal.lt_add_right (measure_ne_top _ _) hε2.ne'))).exists
  have hsdiff_lt {S T : Set ℝ} (hT : MeasurableSet T) (hTS : T ⊆ S)
      (hlt : unitUniformMeasure S < unitUniformMeasure T + ENNReal.ofReal (δ / 2)) :
      unitUniformMeasure (S \ T) < ENNReal.ofReal (δ / 2) := by
    have hadd := measure_inter_add_sdiff (μ := unitUniformMeasure) S hT
    rw [Set.inter_eq_right.mpr hTS] at hadd
    exact (ENNReal.add_lt_add_iff_left (measure_ne_top _ _)).mp (hadd.symm ▸ hlt)
  have hdiff1 := hsdiff_lt (hUm_meas m) (hUm_union ▸ Set.subset_iUnion Um m) hm_lt
  have hdiff2 := hsdiff_lt (hB.inter measurableSet_Ioo) hB'U hU_lt
  have hsymm_lt : unitUniformMeasure (B ∆ Um m) < ENNReal.ofReal δ := by
    have htri : B ∆ Um m ⊆ (B ∆ B') ∪ (((U ∩ Set.Ico 0 1) \ Um m) ∪ (U \ B')) := fun x hx ↦ by
      by_cases hxBB' : x ∈ B ∆ B'; · exact Or.inl hxBB'
      right
      have hxiff : x ∈ B ↔ x ∈ B' := by
        simp only [Set.mem_symmDiff, not_or, not_and, Classical.not_not] at hxBB'
        exact ⟨hxBB'.1, hxBB'.2⟩
      rcases hx with ⟨hxB, hxnUm⟩ | ⟨hxUm, hxnB⟩
      · exact Or.inl ⟨⟨hB'U (hxiff.mp hxB), Set.Ioo_subset_Ico_self (hxiff.mp hxB).2⟩, hxnUm⟩
      · exact Or.inr
          ⟨(hUm_union ▸ Set.subset_iUnion Um m <| hxUm).1, fun h ↦ hxnB (hxiff.mpr h)⟩
    calc unitUniformMeasure (B ∆ Um m)
        ≤ unitUniformMeasure (B ∆ B') +
            (unitUniformMeasure ((U ∩ Set.Ico 0 1) \ Um m) + unitUniformMeasure (U \ B')) :=
          (measure_mono htri).trans ((measure_union_le _ _).trans
            (add_le_add_right (measure_union_le _ _) _))
      _ < ENNReal.ofReal (δ / 2) + ENNReal.ofReal (δ / 2) := by
          rw [hBB'_null, zero_add]; exact ENNReal.add_lt_add hdiff1 hdiff2
      _ = ENNReal.ofReal δ := by
          rw [← ENNReal.ofReal_add (half_pos hδ).le (half_pos hδ).le, add_halves]
  have hmem_compl {D : Set ℝ} (hDne : D ≠ ∅) (hsub : D ⊆ (Um m)ᶜ) :
      ∃ E ∈ (Finpartition.bipartition (Um m)).parts, D ⊆ E :=
    ⟨(Um m)ᶜ, Finpartition.parts_bipartition (Um m) ▸ Finset.mem_erase.mpr
      ⟨Set.bot_eq_empty ▸ Set.nonempty_iff_ne_empty.mp
        ((Set.nonempty_iff_ne_empty.mpr hDne).mono hsub),
        Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩, hsub⟩
  refine ⟨m, Um m, hUm_meas m, fun D hD ↦ ?_, hsymm_lt⟩
  rcases (mem_parts_finpartitionOfDisjoint_iff (dyadicIco m) _).mp hD with ⟨hDne, rfl | ⟨k, rfl⟩⟩
  · exact hmem_compl hDne
      (Set.compl_subset_compl.mpr (Set.iUnion₂_subset fun k _ ↦ Set.subset_iUnion _ k))
  · by_cases hk : dyadicIco m k ⊆ U
    · have hsub : dyadicIco m k ⊆ Um m :=
        Set.subset_iUnion₂ (s := fun k _ ↦ dyadicIco m k) k
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩)
      exact ⟨Um m, Finpartition.mem_bipartition_of_ne_bot (Set.bot_eq_empty ▸
        Set.nonempty_iff_ne_empty.mp ((Set.nonempty_iff_ne_empty.mpr hDne).mono hsub)), hsub⟩
    · exact hmem_compl hDne fun x hxk hxUm ↦ by
        obtain ⟨k', hk'_mem, hxk'⟩ := Set.mem_iUnion₂.mp hxUm
        have hkk' : k = k' := by
          by_contra hne; exact Set.disjoint_left.mp (pairwise_disjoint_dyadicIco m hne) hxk hxk'
        exact hk (hkk' ▸ (Finset.mem_filter.mp hk'_mem).2)

private lemma cond_fiber_mono {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {B : Set X} (hB : MeasurableSet B) {Q₁ Q₂ : Finpartition (Set.univ : Set X)}
    (hQ₁ : ∀ C ∈ Q₁.parts, MeasurableSet C) (hle : Q₁ ≤ Q₂) :
    ∑ C ∈ Q₁.parts, μ.real C * Real.negMulLog (μ.real (B ∩ C) / μ.real C) ≤
      ∑ E ∈ Q₂.parts, μ.real E * Real.negMulLog (μ.real (B ∩ E) / μ.real E) := by
  classical
  have hbi : Q₁.parts = Q₂.parts.biUnion fun E ↦ Q₁.parts.filter (· ⊆ E) :=
    Finset.Subset.antisymm (fun C hC ↦ let ⟨E, hE, hCE⟩ := hle hC
      Finset.mem_biUnion.mpr ⟨E, hE, Finset.mem_filter.mpr ⟨hC, hCE⟩⟩)
      (Finset.biUnion_subset.mpr fun _ _ ↦ Finset.filter_subset _ _)
  have hdisj : (Q₂.parts : Set (Set X)).PairwiseDisjoint fun E ↦ Q₁.parts.filter (· ⊆ E) :=
    fun _ h₁ _ h₂ hne ↦ Finset.disjoint_left.mpr fun C hC₁ hC₂ ↦ Q₁.ne_bot
      (Finset.mem_filter.mp hC₁).1 (Set.bot_eq_empty ▸ disjoint_self.mp
        ((Q₂.disjoint h₁ h₂ hne).mono (Finset.mem_filter.mp hC₁).2
          (Finset.mem_filter.mp hC₂).2))
  nth_rw 1 [hbi]; rw [Finset.sum_biUnion hdisj]
  refine Finset.sum_le_sum fun E hE ↦ ?_
  let S := Q₁.parts.filter (· ⊆ E)
  have hsumD (D : Set X) (hD : MeasurableSet D) : ∑ C ∈ S, μ.real (D ∩ C) = μ.real (D ∩ E) := by
    have hrest : ∑ C ∈ Q₁.parts.filter (fun C ↦ ¬C ⊆ E), μ.real (C ∩ (D ∩ E)) = 0 :=
      Finset.sum_eq_zero fun C hC ↦ by
        rcases Finpartition.inter_part_eq_self_or_eq_empty_of_le hle
          (Finset.mem_filter.mp hC).1 hE with hCE | hCE
        · exact absurd (Set.inter_eq_left.mp hCE) (Finset.mem_filter.mp hC).2
        · rw [show C ∩ (D ∩ E) = D ∩ (C ∩ E) by ac_rfl, hCE, Set.inter_empty, measureReal_empty]
    rw [← sum_measureReal_inter_parts (μ := μ) hQ₁
        (hD.inter (Finpartition.measurableSet_of_mem_of_le hQ₁ hle hE)),
      ← Finset.sum_filter_add_sum_filter_not Q₁.parts (· ⊆ E), hrest, add_zero]
    exact Finset.sum_congr rfl fun C hC ↦ by
      rw [Set.inter_left_comm, Set.inter_eq_left.mpr (Finset.mem_filter.mp hC).2]
  have hsum_q : ∑ C ∈ S, μ.real C = μ.real E := by simpa using hsumD Set.univ .univ
  rw [← hsum_q, ← hsumD B hB]
  exact sum_mul_negMulLog_div_le S (fun _ _ ↦ measureReal_nonneg) (fun _ _ ↦ measureReal_nonneg)
    fun C _ hC0 ↦ le_antisymm ((measureReal_mono Set.inter_subset_right).trans_eq hC0)
      measureReal_nonneg

private lemma cond_bipartition_symmDiff_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {B A : Set X} (hB : MeasurableSet B) :
    ∑ E ∈ (Finpartition.bipartition A).parts,
        μ.real E * Real.negMulLog (μ.real (B ∩ E) / μ.real E) ≤
      μ.real (B ∆ A) + Real.negMulLog (μ.real (B \ A)) := by
  let term (E : Set X) : ℝ := μ.real E * Real.negMulLog (μ.real (B ∩ E) / μ.real E)
  have hnn (E : Set X) : 0 ≤ term E := mul_nonneg measureReal_nonneg
    (Real.negMulLog_nonneg (div_nonneg measureReal_nonneg measureReal_nonneg)
      (div_le_one_of_le₀ (measureReal_mono Set.inter_subset_right) measureReal_nonneg))
  have hsum_le : ∑ E ∈ (Finpartition.bipartition A).parts, term E ≤ term A + term Aᶜ :=
    (Finset.sum_le_sum_of_subset_of_nonneg
      (Finpartition.parts_bipartition A ▸ Finset.erase_subset _ _)
      fun E _ _ ↦ hnn E).trans (by
        by_cases hAA : A = Aᶜ
        · simp [← hAA, hnn A]
        · rw [Finset.sum_pair hAA])
  have htA : term A ≤ μ.real (B ∆ A) := by
    by_cases hA0 : μ.real A = 0; · simp [term, hA0]
    have h1 := mul_le_mul_of_nonneg_left
      (Real.negMulLog_le_one_sub_self (div_nonneg (measureReal_nonneg (μ := μ) (s := B ∩ A))
        (measureReal_nonneg (μ := μ) (s := A)))) (measureReal_nonneg (μ := μ) (s := A))
    rw [mul_sub, mul_one, mul_div_cancel₀ _ hA0,
      show μ.real A - μ.real (B ∩ A) = μ.real (A \ B) by
        rw [← measureReal_inter_add_sdiff (μ := μ) hB (s := A), Set.inter_comm,
          add_sub_cancel_left]] at h1
    exact h1.trans (measureReal_mono (show A \ B ⊆ B ∆ A from fun _ hx ↦ Or.inr hx))
  have htAc : term Aᶜ ≤ Real.negMulLog (μ.real (B \ A)) := by
    by_cases hAc0 : μ.real Aᶜ = 0
    · have hBA0 : μ.real (B \ A) = 0 := le_antisymm
        ((measureReal_mono (show B \ A ⊆ Aᶜ from fun _ hx ↦ hx.2)).trans_eq hAc0)
        measureReal_nonneg
      simp [term, hAc0, hBA0]
    · have hexp : Real.negMulLog (μ.real (B \ A)) =
          (μ.real (B \ A) / μ.real Aᶜ) * Real.negMulLog (μ.real Aᶜ) + term Aᶜ := by
        dsimp only [term]; rw [show B ∩ Aᶜ = B \ A from rfl]
        conv_lhs => rw [show μ.real (B \ A) = μ.real Aᶜ * (μ.real (B \ A) / μ.real Aᶜ) from
          (mul_div_cancel₀ _ hAc0).symm]
        exact Real.negMulLog_mul _ _
      have hAc_le1 : μ.real Aᶜ ≤ 1 :=
        (measureReal_mono (μ := μ) (Set.subset_univ Aᶜ)).trans_eq (by simp [Measure.real])
      linarith [mul_nonneg (div_nonneg (measureReal_nonneg (μ := μ) (s := B \ A))
        (measureReal_nonneg (μ := μ) (s := Aᶜ))) (Real.negMulLog_nonneg measureReal_nonneg hAc_le1)]
  linarith

private lemma kolmogorovSinaiEntropy_eq_iSup_inf_dyadic {f : ℝ → ℝ}
    (hmp : MeasurePreserving f unitUniformMeasure unitUniformMeasure)
    {P : Finpartition (Set.univ : Set ℝ)} (hP : ∀ A ∈ P.parts, MeasurableSet A) :
    kolmogorovSinaiEntropy f unitUniformMeasure =
      ⨆ m : ℕ, ENNReal.ofReal
        (dynamicalPartitionEntropy f unitUniformMeasure (P ⊓ dyadicPartition m)) := by
  classical
  let μ := unitUniformMeasure
  have hDm (m : ℕ) : ∀ C ∈ (P ⊓ dyadicPartition m).parts, MeasurableSet C := fun _ ↦
    Finpartition.measurableSet_of_mem_inf hP (fun _ ↦ measurableSet_of_mem_dyadicPartition m)
  refine le_antisymm ?_ (iSup_le fun m ↦ by
    rw [kolmogorovSinaiEntropy_def]
    exact le_iSup₂ (f := fun (P₁ : Finpartition (Set.univ : Set ℝ))
      (_ : ∀ A ∈ P₁.parts, MeasurableSet A) ↦ ENNReal.ofReal (dynamicalPartitionEntropy f μ P₁))
      (P ⊓ dyadicPartition m) (hDm m))
  rw [kolmogorovSinaiEntropy_def]; refine iSup₂_le fun R hR ↦ ?_
  have hle_forall : ∀ ε > 0, ENNReal.ofReal (dynamicalPartitionEntropy f μ R - ε) ≤
      ⨆ m : ℕ, ENNReal.ofReal (dynamicalPartitionEntropy f μ (P ⊓ dyadicPartition m)) := by
    intro ε hε
    have huniv_ne : (Set.univ : Set ℝ) ≠ ⊥ := by simp
    have hcard_pos : 0 < (R.parts.card : ℝ) :=
      Nat.cast_pos.mpr (R.parts_nonempty huniv_ne).card_pos
    let ε' : ℝ := ε / (R.parts.card : ℝ)
    have hε' : 0 < ε' := div_pos hε hcard_pos
    obtain ⟨δ₁, hδ₁, hη⟩ := Metric.continuousAt_iff.mp
      (Real.continuous_negMulLog.continuousAt (x := 0)) (ε' / 2) (half_pos hε')
    choose mB AB _ hAB_le hAB_lt using fun B : R.parts ↦
      exists_dyadic_bipartition_symmDiff_lt (hR B.1 B.2) (lt_min (half_pos hε') hδ₁)
    let m : ℕ := Finset.univ.sup mB
    have hcond_lt : condPartitionEntropy μ R (P ⊓ dyadicPartition m) < ε := by
      rw [condPartitionEntropy_eq_sum hR (hDm m), Finset.sum_comm, ← Finset.sum_coe_sort R.parts]
      let _ : Nonempty R.parts := Finset.Nonempty.coe_sort (R.parts_nonempty huniv_ne)
      have hB_lt (B : R.parts) :
          ∑ C ∈ (P ⊓ dyadicPartition m).parts,
              μ.real C * Real.negMulLog (μ.real (B.1 ∩ C) / μ.real C) < ε' := by
        have h1 := (cond_fiber_mono (μ := μ) (hR B.1 B.2) (hDm m)
          (inf_le_right.trans ((dyadicPartition_antitone
            (Finset.le_sup (Finset.mem_univ B))).trans (hAB_le B)))).trans
          (cond_bipartition_symmDiff_le (hR B.1 B.2))
        have hreal_lt : μ.real (B.1 ∆ AB B) < min (ε' / 2) δ₁ :=
          ENNReal.toReal_lt_of_lt_ofReal (hAB_lt B)
        have hd := hη (x := μ.real (B.1 \ AB B)) (by
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (measureReal_nonneg (μ := μ))]
          exact ((measureReal_mono (show B.1 \ AB B ⊆ B.1 ∆ AB B from fun _ hx ↦ Or.inl hx)
            ).trans_lt hreal_lt).trans_le (min_le_right _ _))
        rw [Real.dist_eq, Real.negMulLog_zero, sub_zero] at hd
        linarith [(le_abs_self _).trans_lt hd, hreal_lt.trans_le (min_le_left (ε' / 2) δ₁)]
      refine (Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (g := fun _ ↦ ε')
        fun B _ ↦ hB_lt B).trans_eq ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul,
        mul_div_cancel₀ _ hcard_pos.ne']
    exact (ENNReal.ofReal_le_ofReal
      (by linarith [hmp.dynamicalPartitionEntropy_le_add (hDm m) hR])).trans
      (le_iSup (fun k ↦
        ENNReal.ofReal (dynamicalPartitionEntropy f μ (P ⊓ dyadicPartition k))) m)
  exact le_of_tendsto (tendsto_ofReal_sub_inv_succ (dynamicalPartitionEntropy f μ R))
    (Eventually.of_forall fun n ↦ hle_forall (1 / ((n + 1 : ℕ) : ℝ))
      (div_pos zero_lt_one (Nat.cast_pos.mpr (Nat.succ_pos n))))

/-! ### 2. Lower Bound, Upper Bound, and Rokhlin's Entropy Formula -/

namespace IsPiecewiseC1OnIcc

variable {f : ℝ → ℝ} {κ : ℕ} {a : Fin (κ + 1) → ℝ}

/-- Lower bound of Rokhlin's formula: `ENNReal.ofReal (∫ log |deriv f|) ≤ kolmogorovSinaiEntropy`
for every piecewise $C^1$ map preserving `unitUniformMeasure`. -/
theorem le_kolmogorovSinaiEntropy (hf : IsPiecewiseC1OnIcc f a)
    (hmp : MeasurePreserving f unitUniformMeasure unitUniformMeasure) :
    ENNReal.ofReal (∫ x, Real.log |deriv f x| ∂unitUniformMeasure) ≤
      kolmogorovSinaiEntropy f unitUniformMeasure := by
  classical
  let μ := unitUniformMeasure
  let U : Fin κ → Set ℝ := fun i ↦ Set.Ioo (a i.castSucc) (a i.succ)
  let g : ℝ → ℝ := fun x ↦ Real.log |deriv f x|
  have hint_g := hf.integrable_log_abs_deriv hmp
  let IccD (m : ℕ) (k : Fin (2 ^ m)) : Set ℝ :=
    Set.Icc ((k.1 : ℝ) / (2 : ℝ) ^ m) (((k.1 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m)
  let good (m : ℕ) : Finset (Fin (2 ^ m)) :=
    Finset.univ.filter fun k ↦ ∃ i : Fin κ, IccD m k ⊆ U i
  have hmin_spec (m : ℕ) (k : Fin (2 ^ m)) (hk : k ∈ good m) :
      ∃ c : ℝ, 1 ≤ c ∧ (∀ x ∈ dyadicIco m k, c ≤ |deriv f x|) ∧
        ∃ x₀ ∈ IccD m k, c = |deriv f x₀| := by
    obtain ⟨i, hi⟩ := (Finset.mem_filter.mp hk).2
    have hlt : (k.1 : ℝ) / (2 : ℝ) ^ m < ((k.1 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m :=
      div_lt_div_of_pos_right (by exact_mod_cast Nat.lt_succ_self k.1) (by positivity)
    obtain ⟨x₀, hx₀, hmin⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hlt.le)
      (continuous_abs.comp_continuousOn ((hf.continuousOn_deriv_Ioo i).mono hi))
    exact ⟨|deriv f x₀|, hf.one_le_abs_deriv_of_mem_Ioo hmp (hi hx₀),
      fun x hx ↦ hmin (Set.Ico_subset_Icc_self hx), x₀, hx₀, rfl⟩
  let c_val (m : ℕ) (k : Fin (2 ^ m)) : ℝ :=
    if hk : k ∈ good m then (hmin_spec m k hk).choose else 1
  let s (m : ℕ) (x : ℝ) : ℝ :=
    ∑ k ∈ good m, (dyadicIco m k).indicator (fun _ ↦ Real.log (c_val m k)) x
  have hc_ge1 (m : ℕ) (k : Fin (2 ^ m)) (hk : k ∈ good m) : 1 ≤ c_val m k := by
    dsimp only [c_val]; split_ifs; exact (hmin_spec m k hk).choose_spec.1
  have hc_le (m : ℕ) (k : Fin (2 ^ m)) (hk : k ∈ good m) {x : ℝ} (hx : x ∈ dyadicIco m k) :
      c_val m k ≤ |deriv f x| := by
    dsimp only [c_val]; split_ifs; exact (hmin_spec m k hk).choose_spec.2.1 x hx
  have hs_le_ks (m : ℕ) :
      ENNReal.ofReal (∫ x, s m x ∂μ) ≤ kolmogorovSinaiEntropy f μ := by
    have hD_meas : ∀ A ∈ (dyadicPartition m).parts, MeasurableSet A :=
      fun _ ↦ measurableSet_of_mem_dyadicPartition m
    have hint_s :
        ∫ x, s m x ∂μ = ∑ k ∈ good m, μ.real (dyadicIco m k) * Real.log (c_val m k) := by
      dsimp only [s]
      rw [integral_finsetSum (f := fun k x ↦ (dyadicIco m k).indicator
        (fun _ ↦ Real.log (c_val m k)) x) _ fun k _ ↦
        (integrable_const _).indicator (measurableSet_Ico : MeasurableSet (dyadicIco m k))]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [integral_indicator (s := dyadicIco m k) measurableSet_Ico,
        setIntegral_const, smul_eq_mul]
    have hstep {R_part : Finpartition (Set.univ : Set ℝ)}
        (hR : ∀ B ∈ R_part.parts, MeasurableSet B) :
        ∫ x, s m x ∂μ ≤ condPartitionEntropy μ (dyadicPartition m) (R_part.preimage f) := by
      have hRpre : ∀ D ∈ (R_part.preimage f).parts, MeasurableSet D :=
        fun _ ↦ Finpartition.measurableSet_of_mem_preimage hR hmp.measurable
      rw [hint_s, condPartitionEntropy_eq_sum hD_meas hRpre, Finset.sum_comm]
      change _ ≤ ∑ A ∈ (finpartitionOfDisjoint (dyadicIco m) _).parts, _
      rw [sum_parts_finpartitionOfDisjoint (dyadicIco m)
        (pairwise_disjoint_dyadicIco m) _ (by simp)]
      have hterm_nn (A : Set ℝ) :
          0 ≤ ∑ D ∈ (R_part.preimage f).parts,
            μ.real D * Real.negMulLog (μ.real (A ∩ D) / μ.real D) :=
        Finset.sum_nonneg fun D _ ↦ mul_nonneg measureReal_nonneg (Real.negMulLog_nonneg
          (div_nonneg measureReal_nonneg measureReal_nonneg)
          (div_le_one_of_le₀ (measureReal_mono Set.inter_subset_right) measureReal_nonneg))
      refine le_trans ?_ (le_add_of_nonneg_left (hterm_nn _))
      refine (Finset.sum_le_sum fun k hk ↦ ?_).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun k _ _ ↦ hterm_nn _)
      rw [← sum_measureReal_inter_parts hRpre (B := dyadicIco m k) measurableSet_Ico,
        Finset.sum_mul]
      refine Finset.sum_le_sum fun D hD ↦ ?_
      rw [Set.inter_comm]
      by_cases hp0 : μ.real (dyadicIco m k ∩ D) = 0; · simp [hp0]
      have hp_pos : 0 < μ.real (dyadicIco m k ∩ D) :=
        lt_of_le_of_ne measureReal_nonneg (Ne.symm hp0)
      obtain ⟨_, B, hB, rfl⟩ := Finpartition.mem_parts_preimage_iff.mp hD
      obtain ⟨i, hi⟩ := (Finset.mem_filter.mp hk).2
      have hIco_U : dyadicIco m k ⊆ U i := Set.Ico_subset_Icc_self.trans hi
      have hjac : c_val m k * μ.real (dyadicIco m k ∩ f ⁻¹' B) ≤ μ.real (f ⁻¹' B) := by
        have hs' : MeasurableSet (dyadicIco m k ∩ f ⁻¹' B) :=
          measurableSet_Ico.inter (hmp.measurable (hR B hB))
        have h1 := MeasureTheory.lintegral_image_eq_lintegral_abs_deriv_mul hs'
          (fun x hx ↦ (hf.differentiableAt_of_mem_Ioo (hIco_U hx.1)).hasDerivAt.hasDerivWithinAt)
          ((hf.injOn_Ioo hmp i).mono (Set.inter_subset_left.trans hIco_U)) (fun _ ↦ (1 : ℝ≥0∞))
        have hlhs : ENNReal.ofReal (c_val m k) * μ (dyadicIco m k ∩ f ⁻¹' B) ≤
            ∫⁻ x in dyadicIco m k ∩ f ⁻¹' B, ENNReal.ofReal |deriv f x| * 1 := by
          rw [show μ (dyadicIco m k ∩ f ⁻¹' B) = volume (dyadicIco m k ∩ f ⁻¹' B) from
            unitUniformMeasure_apply_of_subset
              (Set.inter_subset_left.trans (hIco_U.trans (hf.Ioo_subset_Icc i))),
            ← Measure.restrict_apply_univ, ← lintegral_const]
          exact setLIntegral_mono
            ((continuous_abs.measurable.comp (measurable_deriv f)).ennreal_ofReal.mul_const _)
            fun x hx ↦ by rw [mul_one]; exact ENNReal.ofReal_le_ofReal (hc_le m k hk hx.1)
        have hrhs : ∫⁻ _ in f '' (dyadicIco m k ∩ f ⁻¹' B), (1 : ℝ≥0∞) ≤ μ (f ⁻¹' B) := by
          rw [lintegral_const, one_mul, Measure.restrict_apply .univ, Set.univ_inter,
            hmp.measure_preimage (hR B hB).nullMeasurableSet, unitUniformMeasure_def,
            Measure.restrict_apply (hR B hB)]
          exact measure_mono fun _ ⟨x, ⟨hxI, hxB⟩, hfx⟩ ↦
            ⟨hfx ▸ hxB, hfx ▸ hf.mapsTo_Icc (hf.Ioo_subset_Icc i (hIco_U hxI))⟩
        have hreal := ENNReal.toReal_mono (measure_ne_top μ _)
          (hlhs.trans (h1.symm.trans_le hrhs))
        rwa [ENNReal.toReal_mul,
          ENNReal.toReal_ofReal (zero_le_one.trans (hc_ge1 m k hk))] at hreal
      have hc_pos : 0 < c_val m k := lt_of_lt_of_le zero_lt_one (hc_ge1 m k hk)
      have hD_pos : 0 < μ.real (f ⁻¹' B) := lt_of_lt_of_le (mul_pos hc_pos hp_pos) hjac
      have hlog_le := (Real.log_le_log (div_pos hp_pos hD_pos)
        (by rw [div_le_iff₀ hD_pos, ← div_eq_inv_mul, le_div_iff₀' hc_pos]; exact hjac)).trans_eq
        (Real.log_inv _)
      rw [Real.negMulLog, neg_mul, ← mul_neg, ← mul_assoc, mul_div_cancel₀ _ hD_pos.ne']
      exact mul_le_mul_of_nonneg_left (le_neg.mp hlog_le) hp_pos.le
    have hrec (n : ℕ) : (n : ℝ) * ∫ x, s m x ∂μ ≤
        partitionEntropy μ ((dyadicPartition m).dynamicalRefinement f n) := by
      induction n with
      | zero => simp
      | succ n ih =>
        have hmn : ∀ B ∈ ((dyadicPartition m).dynamicalRefinement f n).parts, MeasurableSet B :=
          fun _ ↦ (dyadicPartition m).measurableSet_of_mem_dynamicalRefinement
            hD_meas hmp.measurable n
        rw [(dyadicPartition m).dynamicalRefinement_succ f n,
          partitionEntropy_inf_eq_add_condPartitionEntropy, hmp.partitionEntropy_preimage hmn,
          Nat.cast_add, Nat.cast_one, add_mul, one_mul]
        exact add_le_add ih (hstep hmn)
    rw [kolmogorovSinaiEntropy_def]
    refine (ENNReal.ofReal_le_ofReal ?_).trans
      (le_iSup₂ (f := fun (P₁ : Finpartition (Set.univ : Set ℝ))
        (_ : ∀ A ∈ P₁.parts, MeasurableSet A) ↦
          ENNReal.ofReal (dynamicalPartitionEntropy f μ P₁)) (dyadicPartition m) hD_meas)
    rw [dynamicalPartitionEntropy_def]
    refine le_csInf ⟨_, ⟨1, Set.mem_Ici.mpr le_rfl, rfl⟩⟩ ?_
    rintro _ ⟨n, hn, rfl⟩; exact (le_div_iff₀' (Nat.cast_pos.mpr hn)).mpr (hrec n)
  have htend_int : Tendsto (fun m ↦ ∫ x, s m x ∂μ) atTop (𝓝 (∫ x, g x ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖g x‖)
      (fun m ↦ (Finset.measurable_sum _ fun _ _ ↦
        measurable_const.indicator measurableSet_Ico).aestronglyMeasurable) hint_g.norm
      (fun m ↦ (ae_iff.mpr hf.measure_compl_iUnion_Ioo).mono fun x hx ↦ ?_)
      ((ae_iff.mpr hf.measure_compl_iUnion_Ioo).mono fun x hx ↦ ?_)
    · obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp hx
      have hgx_nn : 0 ≤ g x := Real.log_nonneg (hf.one_le_abs_deriv_of_mem_Ioo hmp hxi)
      have hs_nn : 0 ≤ s m x := Finset.sum_nonneg fun k hk ↦
        Set.indicator_nonneg (fun _ _ ↦ Real.log_nonneg (hc_ge1 m k hk)) x
      have hs_le : s m x ≤ g x := by
        by_cases hmem : ∃ k ∈ good m, x ∈ dyadicIco m k
        · obtain ⟨k, hk, hxk⟩ := hmem
          have hs_eq : s m x = Real.log (c_val m k) := by
            dsimp only [s]
            rw [Finset.sum_eq_single k (fun k' _ hne ↦ Set.indicator_of_notMem
              (fun hx' ↦ Set.disjoint_left.mp (pairwise_disjoint_dyadicIco m hne) hx' hxk) _)
              fun h ↦ absurd hk h, Set.indicator_of_mem hxk]
          rw [hs_eq]
          exact Real.log_le_log (lt_of_lt_of_le zero_lt_one (hc_ge1 m k hk)) (hc_le m k hk hxk)
        · push Not at hmem
          have hs0 : s m x = 0 :=
            Finset.sum_eq_zero fun k hk ↦ Set.indicator_of_notMem (hmem k hk) _
          rw [hs0]; exact hgx_nn
      rw [Real.norm_eq_abs, abs_of_nonneg hs_nn, Real.norm_eq_abs, abs_of_nonneg hgx_nn]
      exact hs_le
    · obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp hx
      have hcont : ContinuousAt g x :=
        (Real.continuousAt_log (by linarith [hf.one_le_abs_deriv_of_mem_Ioo hmp hxi])).comp
          (continuous_abs.continuousAt.comp
            ((hf.continuousOn_deriv_Ioo i).continuousAt (isOpen_Ioo.mem_nhds hxi)))
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont ε hε
      obtain ⟨r, hr_pos, hr_U⟩ := Metric.isOpen_iff.mp isOpen_Ioo x hxi
      obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one (lt_min (half_pos hr_pos) (half_pos hδ_pos))
        (by norm_num : (1 / 2 : ℝ) < 1)
      refine ⟨M, fun m hm ↦ ?_⟩
      have hpow : (1 / 2 : ℝ) ^ m < min (r / 2) (δ / 2) :=
        (pow_le_pow_of_le_one (by positivity) (by norm_num) hm).trans_lt hM
      obtain ⟨k, hxk⟩ := Set.mem_iUnion.mp
        ((iUnion_dyadicIco m).symm ▸ Set.Ioo_subset_Ico_self (hf.Ioo_subset_Ioo i hxi))
      have hdist_le (z : ℝ) (hz : z ∈ IccD m k) : dist z x ≤ (1 / 2 : ℝ) ^ m := by
        rw [Real.dist_eq]
        exact abs_sub_le_iff.mpr ⟨by linarith [hz.2, hxk.1, dyadicIco_len m k],
          by linarith [hxk.2, hz.1, dyadicIco_len m k]⟩
      have hk_good : k ∈ good m := Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, fun z hz ↦
        hr_U ((hdist_le z hz).trans_lt
          ((hpow.trans_le (min_le_left _ _)).trans (half_lt_self hr_pos)))⟩
      have hs_eq : s m x = Real.log (c_val m k) := by
        dsimp only [s]
        rw [Finset.sum_eq_single k (fun k' _ hne ↦ Set.indicator_of_notMem
          (fun hx' ↦ Set.disjoint_left.mp (pairwise_disjoint_dyadicIco m hne) hx' hxk) _)
          fun h ↦ absurd hk_good h, Set.indicator_of_mem hxk]
      obtain ⟨x₀, hx₀_mem, hx₀_eq⟩ := (hmin_spec m k hk_good).choose_spec.2.2
      have hc_eq : c_val m k = |deriv f x₀| := by
        dsimp only [c_val]; split_ifs; exact hx₀_eq
      rw [hs_eq, hc_eq]
      exact hδ ((hdist_le x₀ hx₀_mem).trans_lt
        ((hpow.trans_le (min_le_right _ _)).trans (half_lt_self hδ_pos)))
  exact le_of_tendsto (ENNReal.continuous_ofReal.continuousAt.tendsto.comp htend_int)
    (Eventually.of_forall hs_le_ks)

private lemma condPartitionEntropy_dyadic_le_log_two (hf : IsPiecewiseC1OnIcc f a)
    (hmp : MeasurePreserving f unitUniformMeasure unitUniformMeasure) (m : ℕ) :
    condPartitionEntropy unitUniformMeasure (dyadicPartition m)
      (finpartitionOfDisjoint (fun i : Fin κ ↦ Set.Ioo (a i.castSucc) (a i.succ))
        hf.pairwise_disjoint_Ioo ⊓ (dyadicPartition m).preimage f) ≤ Real.log 2 := by
  classical
  let μ := unitUniformMeasure
  let U : Fin κ → Set ℝ := fun i ↦ Set.Ioo (a i.castSucc) (a i.succ)
  let R := finpartitionOfDisjoint U hf.pairwise_disjoint_Ioo ⊓ (dyadicPartition m).preimage f
  have hR_meas : ∀ C ∈ R.parts, MeasurableSet C := fun _ ↦
    Finpartition.measurableSet_of_mem_inf
      (fun _ ↦ measurableSet_of_mem_finpartitionOfDisjoint hf.pairwise_disjoint_Ioo
        fun _ ↦ measurableSet_Ioo)
      (fun _ ↦ Finpartition.measurableSet_of_mem_preimage
        (fun _ ↦ measurableSet_of_mem_dyadicPartition m) hmp.measurable)
  rw [condPartitionEntropy_eq_sum (fun _ ↦ measurableSet_of_mem_dyadicPartition m) hR_meas]
  have hC_le (C : Set ℝ) (hC : C ∈ R.parts) :
      ∑ D ∈ (dyadicPartition m).parts, μ.real C * Real.negMulLog (μ.real (D ∩ C) / μ.real C) ≤
        μ.real C * Real.log 2 := by
    by_cases hC0 : μ.real C = 0; · simp [hC0]
    rw [Finpartition.parts_inf, Set.bot_eq_empty, Finset.mem_erase, Finset.mem_image] at hC
    obtain ⟨⟨A, B_pre⟩, hbc, rfl⟩ := hC.2; obtain ⟨hA, hB_pre⟩ := Finset.mem_product.mp hbc
    rcases (mem_parts_finpartitionOfDisjoint_iff U _).mp hA with ⟨-, rfl | ⟨i, rfl⟩⟩
    · exact absurd (le_antisymm ((measureReal_mono Set.inter_subset_left).trans_eq
        (by rw [Measure.real, hf.measure_compl_iUnion_Ioo, ENNReal.toReal_zero]))
        measureReal_nonneg) hC0
    · obtain ⟨_, B, hB, rfl⟩ := Finpartition.mem_parts_preimage_iff.mp hB_pre
      rcases (mem_parts_finpartitionOfDisjoint_iff (dyadicIco m) _).mp hB with ⟨-, rfl | ⟨k, rfl⟩⟩
      · rw [iUnion_dyadicIco] at hC0
        have hsub1 : U i ∩ f ⁻¹' (Set.Ico (0 : ℝ) 1)ᶜ ⊆ U i ∩ f ⁻¹' {1} := fun x ⟨hxU, hxf⟩ ↦
          ⟨hxU, le_antisymm (hf.mapsTo_Icc (hf.Ioo_subset_Icc i hxU)).2
            (not_lt.mp fun hlt ↦ hxf ⟨(hf.mapsTo_Icc (hf.Ioo_subset_Icc i hxU)).1, hlt⟩)⟩
        have hsub_fin : (U i ∩ f ⁻¹' {1}).Subsingleton := fun x hx y hy ↦
          hf.injOn_Ioo hmp i hx.1 hy.1 (hx.2.trans hy.2.symm)
        exact absurd (le_antisymm ((measureReal_mono hsub1).trans_eq
          (by simp [Measure.real, hsub_fin.measure_zero])) measureReal_nonneg) hC0
      · let C₀ := U i ∩ f ⁻¹' dyadicIco m k
        have hC₀_ne : μ.real C₀ ≠ 0 := hC0
        let S_D := (dyadicPartition m).parts.filter fun D ↦ μ.real (D ∩ C₀) ≠ 0
        have hcard_le2 : S_D.card ≤ 2 := by
          let L := Finset.univ.filter fun l : Fin (2 ^ m) ↦ (dyadicIco m l ∩ C₀).Nonempty
          have hsub_img : S_D ⊆ L.image (dyadicIco m) := fun D hD ↦ by
            obtain ⟨hD_part, hD_ne0⟩ := Finset.mem_filter.mp hD
            have hne : (D ∩ C₀).Nonempty := Set.nonempty_iff_ne_empty.mpr fun h ↦
              hD_ne0 (by rw [h, measureReal_empty])
            rcases (mem_parts_finpartitionOfDisjoint_iff (dyadicIco m) _).mp hD_part with
              ⟨-, rfl | ⟨l, rfl⟩⟩
            · obtain ⟨x, hx1, hxU, -⟩ := hne; rw [iUnion_dyadicIco] at hx1
              exact False.elim (hx1 (Set.Ioo_subset_Ico_self (hf.Ioo_subset_Ioo i hxU)))
            · exact Finset.mem_image.mpr ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩, rfl⟩
          refine (Finset.card_le_card hsub_img).trans (Finset.card_image_le.trans ?_)
          by_cases hL : L.Nonempty
          · let l₀ := L.min' hL
            have hL_sub : L ⊆ {l₀, ⟨min (l₀.1 + 1) (2 ^ m - 1), lt_of_le_of_lt
                (min_le_right _ _) (Nat.sub_lt (by positivity) zero_lt_one)⟩} := fun l hl ↦ by
              obtain ⟨x₀, hx₀l, hx₀U, hx₀f⟩ := (Finset.mem_filter.mp (Finset.min'_mem L hL)).2
              obtain ⟨x₁, hx₁l, hx₁U, hx₁f⟩ := (Finset.mem_filter.mp hl).2
              have hx_lt : |x₁ - x₀| < (1 / 2 : ℝ) ^ m :=
                (hf.abs_sub_le_abs_apply_sub hmp hx₁U hx₀U).trans_lt (abs_lt.mpr
                  ⟨by linarith [hx₁f.1, hx₀f.2, dyadicIco_len m k],
                    by linarith [hx₁f.2, hx₀f.1, dyadicIco_len m k]⟩)
              have hl_le : l.1 ≤ l₀.1 + 1 := by
                by_contra hgt; push Not at hgt
                have hgap : (((l₀.1 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m) + (1 / 2 : ℝ) ^ m ≤
                    (l.1 : ℝ) / (2 : ℝ) ^ m := by
                  rw [one_div_pow, ← add_div]
                  exact div_le_div_of_nonneg_right (by exact_mod_cast hgt) (by positivity)
                linarith [(le_abs_self _).trans_lt hx_lt, hx₀l.2, hx₁l.1]
              rcases eq_or_lt_of_le (Finset.min'_le L l hl) with heq | hlt
              · exact Finset.mem_insert.mpr (Or.inl heq.symm)
              · refine Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Fin.ext ?_)))
                change l.1 = min (l₀.1 + 1) (2 ^ m - 1)
                have h2 : l.1 = l₀.1 + 1 := by omega
                rw [← h2, Nat.min_eq_left (Nat.le_sub_one_of_lt l.2)]
            exact (Finset.card_le_card hL_sub).trans ((Finset.card_insert_le _ _).trans (by simp))
          · rw [Finset.not_nonempty_iff_eq_empty.mp hL]; simp
        have hC_pos : 0 < μ.real C₀ := lt_of_le_of_ne measureReal_nonneg (Ne.symm hC₀_ne)
        change ∑ D ∈ (dyadicPartition m).parts,
            μ.real C₀ * Real.negMulLog (μ.real (D ∩ C₀) / μ.real C₀) ≤
          μ.real C₀ * Real.log 2
        rw [← Finset.mul_sum, ← Finset.sum_filter_add_sum_filter_not (dyadicPartition m).parts
            (fun D ↦ μ.real (D ∩ C₀) ≠ 0)]
        have hzero : ∑ D ∈ (dyadicPartition m).parts.filter (fun D ↦ ¬μ.real (D ∩ C₀) ≠ 0),
            Real.negMulLog (μ.real (D ∩ C₀) / μ.real C₀) = 0 :=
          Finset.sum_eq_zero fun D hD ↦ by
            rw [Classical.not_not.mp (Finset.mem_filter.mp hD).2, zero_div, Real.negMulLog_zero]
        rw [hzero, add_zero]
        refine mul_le_mul_of_nonneg_left ?_ hC_pos.le
        change ∑ D ∈ S_D, Real.negMulLog (μ.real (D ∩ C₀) / μ.real C₀) ≤ Real.log 2
        rcases Nat.eq_zero_or_pos S_D.card with h0 | hpos_card
        · rw [Finset.card_eq_zero.mp h0, Finset.sum_empty]; exact Real.log_nonneg (by norm_num)
        · have hsum1 : ∑ D ∈ S_D, μ.real (D ∩ C₀) / μ.real C₀ = 1 := by
            rw [← Finset.sum_div]
            have htot := sum_measureReal_inter_parts (μ := μ)
              (fun _ ↦ measurableSet_of_mem_dyadicPartition m)
              (measurableSet_Ioo.inter (hmp.measurable measurableSet_Ico)) (B := C₀)
            rw [← Finset.sum_filter_add_sum_filter_not (dyadicPartition m).parts
              (fun D ↦ μ.real (D ∩ C₀) ≠ 0),
              Finset.sum_eq_zero (s := (dyadicPartition m).parts.filter
                fun D ↦ ¬μ.real (D ∩ C₀) ≠ 0) (fun D hD ↦
                  Classical.not_not.mp (Finset.mem_filter.mp hD).2), add_zero] at htot
            rw [htot, div_self hC₀_ne]
          exact (sum_negMulLog_le_log_card' S_D
            (fun _ _ ↦ div_nonneg measureReal_nonneg hC_pos.le) hsum1).trans
            (Real.log_le_log (Nat.cast_pos.mpr hpos_card) (by exact_mod_cast hcard_le2))
  refine (Finset.sum_le_sum hC_le).trans_eq ?_
  rw [← Finset.sum_mul, show ∑ C ∈ R.parts, μ.real C = 1 by
    simpa [Measure.real] using sum_measureReal_inter_parts (μ := μ) hR_meas .univ, one_mul]

private lemma branch_dyadic_sum_le (hf : IsPiecewiseC1OnIcc f a)
    (hmp : MeasurePreserving f unitUniformMeasure unitUniformMeasure) (i : Fin κ) {ε' : ℝ}
    (hε' : 0 < ε') :
    ∃ M_i : ℕ, ∀ m ≥ M_i,
      ∑ k : Fin (2 ^ m), unitUniformMeasure.real (dyadicIco m k) * Real.negMulLog
          (unitUniformMeasure.real (Set.Ioo (a i.castSucc) (a i.succ) ∩ f ⁻¹' dyadicIco m k) /
            unitUniformMeasure.real (dyadicIco m k)) ≤
        (∫ x in Set.Ioo (a i.castSucc) (a i.succ), Real.log |deriv f x| ∂unitUniformMeasure) +
          ε' := by
  classical
  let μ := unitUniformMeasure; let U := Set.Ioo (a i.castSucc) (a i.succ)
  let g : ℝ → ℝ := fun x ↦ Real.log |deriv f x|
  have hint_g := hf.integrable_log_abs_deriv hmp
  obtain ⟨δ_nl, hδ_nl_pos, hδ_nl⟩ := Metric.continuousAt_iff.mp
    (Real.continuous_negMulLog.continuousAt (x := 0)) (ε' / 3) (by positivity)
  have hlen_pos : 0 < a i.succ - a i.castSucc := sub_pos.mpr (hf.strictMono Fin.castSucc_lt_succ)
  let r := min ((a i.succ - a i.castSucc) / 3) (δ_nl / 3)
  have hr_pos : 0 < r := lt_min (by positivity) (by positivity)
  let u := a i.castSucc + r; let v := a i.succ - r
  have huv : u < v := by linarith [min_le_left ((a i.succ - a i.castSucc) / 3) (δ_nl / 3)]
  have hK_sub : Set.Icc u v ⊆ U := fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hK_diff : μ.real (U \ Set.Icc u v) < δ_nl := by
    have hsub : U \ Set.Icc u v ⊆ Set.Ioo (a i.castSucc) u ∪ Set.Ioo v (a i.succ) := fun x hx ↦ by
      by_cases h1 : x < u
      · exact Or.inl ⟨hx.1.1, h1⟩
      · exact Or.inr ⟨lt_of_not_ge fun h2 ↦ hx.2 ⟨not_lt.mp h1, h2⟩, hx.1.2⟩
    have hm (a₀ b₀ : ℝ) (hba : b₀ - a₀ = r) : μ.real (Set.Ioo a₀ b₀) ≤ r := by
      rw [show μ = unitUniformMeasure from rfl, Measure.real, unitUniformMeasure_def,
        Measure.restrict_apply measurableSet_Ioo]
      exact (ENNReal.toReal_mono (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
        (measure_mono Set.inter_subset_left)).trans_eq
        (by rw [Real.volume_Ioo, hba, ENNReal.toReal_ofReal hr_pos.le])
    exact (measureReal_mono hsub).trans_lt ((measureReal_union_le _ _).trans_lt (by
      linarith [hm (a i.castSucc) u (by dsimp [u]; ring), hm v (a i.succ) (by dsimp [v]; ring),
        min_le_right ((a i.succ - a i.castSucc) / 3) (δ_nl / 3)]))
  obtain ⟨η, hη_pos, hη_uc⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous
      (hf.continuousOn_log_abs_deriv hmp i hK_sub)) (ε' / 3) (by positivity)
  obtain ⟨M_i, hM_i⟩ := exists_pow_lt_of_lt_one (lt_min hη_pos (by positivity : 0 < ε' / 6))
    (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨M_i, fun m hm ↦ ?_⟩
  have hpow_lt : (1 / 2 : ℝ) ^ m < min η (ε' / 6) :=
    (pow_le_pow_of_le_one (by positivity) (by norm_num) hm).trans_lt hM_i
  let c_i := min (f u) (f v); let d_i := max (f u) (f v)
  have himg_K : f '' Set.Icc u v = Set.Icc c_i d_i := by
    refine Set.Subset.antisymm (fun _ ⟨x, hx, hfx⟩ ↦ hfx ▸ ?_) ?_
    · rcases hf.strictMonoOn_or_strictAntiOn_Ioo hmp i with hmono | hanti
      · exact ⟨(min_le_left _ _).trans
            (hmono.monotoneOn (hK_sub ⟨le_rfl, huv.le⟩) (hK_sub hx) hx.1),
          (hmono.monotoneOn (hK_sub hx) (hK_sub ⟨huv.le, le_rfl⟩) hx.2).trans (le_max_right _ _)⟩
      · exact ⟨(min_le_right _ _).trans
            (hanti.antitoneOn (hK_sub hx) (hK_sub ⟨huv.le, le_rfl⟩) hx.2),
          (hanti.antitoneOn (hK_sub ⟨le_rfl, huv.le⟩) (hK_sub hx) hx.1).trans (le_max_left _ _)⟩
    · rw [show Set.Icc c_i d_i = Set.uIcc (f u) (f v) from rfl, ← Set.uIcc_of_le huv.le]
      exact intermediate_value_uIcc (by
        rw [Set.uIcc_of_le huv.le]; exact (hf.contDiffOn_Ioo i).continuousOn.mono hK_sub)
  have hc0 : 0 ≤ c_i := by
    have hmem : c_i ∈ f '' Set.Icc u v := himg_K ▸ ⟨le_rfl, min_le_max⟩
    obtain ⟨x, hx, hfx⟩ := hmem; exact hfx ▸ (hf.mapsTo_Icc (hf.Ioo_subset_Icc i (hK_sub hx))).1
  let q_m : Fin (2 ^ m) → ℝ := fun k ↦ μ.real (dyadicIco m k)
  let p_m : Fin (2 ^ m) → ℝ := fun k ↦ μ.real (U ∩ f ⁻¹' dyadicIco m k)
  let term : Fin (2 ^ m) → ℝ := fun k ↦ q_m k * Real.negMulLog (p_m k / q_m k)
  let S_good := Finset.univ.filter fun k : Fin (2 ^ m) ↦
    Set.Icc ((k.1 : ℝ) / (2 : ℝ) ^ m) (((k.1 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m) ⊆ Set.Icc c_i d_i
  let S_out := Finset.univ.filter fun k : Fin (2 ^ m) ↦ dyadicIco m k ∩ Set.Icc c_i d_i = ∅
  let S_bdry := Finset.univ \ (S_good ∪ S_out)
  have hdisj_go : Disjoint S_good S_out := Finset.disjoint_left.mpr fun k hkg hko ↦ by
    have hlt : (k.1 : ℝ) / (2 : ℝ) ^ m < ((k.1 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m :=
      div_lt_div_of_pos_right (by exact_mod_cast Nat.lt_succ_self k.1) (by positivity)
    have hmem : (k.1 : ℝ) / (2 : ℝ) ^ m ∈ dyadicIco m k ∩ Set.Icc c_i d_i :=
      ⟨⟨le_rfl, hlt⟩, (Finset.mem_filter.mp hkg).2 ⟨le_rfl, hlt.le⟩⟩
    rw [(Finset.mem_filter.mp hko).2] at hmem; exact hmem
  have hdisj_Ik (S : Finset (Fin (2 ^ m))) :
      (S : Set (Fin (2 ^ m))).PairwiseDisjoint (fun k ↦ U ∩ f ⁻¹' dyadicIco m k) :=
    fun _ _ _ _ hne ↦ ((pairwise_disjoint_dyadicIco m hne).preimage f).mono
      Set.inter_subset_right Set.inter_subset_right
  have hgood_le : ∑ k ∈ S_good, term k ≤ (∫ x in U, g x ∂μ) + (ε' / 3) * μ.real U := by
    have hk_good (k : Fin (2 ^ m)) (hk : k ∈ S_good) :
        term k ≤ (∫ x in U ∩ f ⁻¹' dyadicIco m k, g x ∂μ) + (ε' / 3) * p_m k := by
      have hlt_k : (k.1 : ℝ) / (2 : ℝ) ^ m < ((k.1 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m :=
        div_lt_div_of_pos_right (by exact_mod_cast Nat.lt_succ_self k.1) (by positivity)
      obtain ⟨w₁, hw₁K, hfw₁⟩ := himg_K.symm ▸ (Finset.mem_filter.mp hk).2 ⟨le_rfl, hlt_k.le⟩
      obtain ⟨w₂, hw₂K, hfw₂⟩ := himg_K.symm ▸ (Finset.mem_filter.mp hk).2 ⟨hlt_k.le, le_rfl⟩
      have hw_ne : w₁ ≠ w₂ := fun h ↦ by linarith [h ▸ hfw₁, hfw₂]
      have hw_uIcc_K : Set.uIcc w₁ w₂ ⊆ Set.Icc u v := Set.uIcc_subset_Icc hw₁K hw₂K
      have hmin_lt : min w₁ w₂ < max w₁ w₂ := min_lt_max.mpr hw_ne
      obtain ⟨ξ, hξ_Ioo, hslope⟩ := exists_deriv_eq_slope f hmin_lt
        ((hf.contDiffOn_Ioo i).continuousOn.mono (hw_uIcc_K.trans hK_sub))
        fun z hz ↦ (hf.differentiableAt_of_mem_Ioo
          (hK_sub (hw_uIcc_K (Set.Ioo_subset_Icc_self hz)))).differentiableWithinAt
      have hξ_K : ξ ∈ Set.Icc u v := hw_uIcc_K (Set.Ioo_subset_Icc_self hξ_Ioo)
      have hlen_mm : max w₁ w₂ - min w₁ w₂ = |w₂ - w₁| := by rw [max_sub_min_eq_abs, abs_sub_comm]
      have hpre := hf.preimage_Ico_inter_Ioo hmp i hK_sub hw₁K hw₂K hfw₁ hfw₂ hlt_k
      have hpm_eq : p_m k = |w₂ - w₁| := hpre.1
      have hpm_pos : 0 < p_m k := hpm_eq.symm ▸ abs_sub_pos.mpr hw_ne.symm
      have hqm_slope : q_m k = |deriv f ξ| * p_m k := by
        have hm_pos : 0 < max w₁ w₂ - min w₁ w₂ := sub_pos.mpr hmin_lt
        have h1 : |f (max w₁ w₂) - f (min w₁ w₂)| = |deriv f ξ| * (max w₁ w₂ - min w₁ w₂) := by
          rw [((eq_div_iff hm_pos.ne').mp hslope).symm, abs_mul, abs_of_pos hm_pos]
        have hf_mm : |f (max w₁ w₂) - f (min w₁ w₂)| = (1 / 2 : ℝ) ^ m := by
          rcases le_total w₁ w₂ with hle | hle
          · rw [min_eq_left hle, max_eq_right hle, hfw₂, hfw₁, dyadicIco_len,
              abs_of_pos (by positivity)]
          · rw [min_eq_right hle, max_eq_left hle, hfw₁, hfw₂, abs_sub_comm, dyadicIco_len,
              abs_of_pos (by positivity)]
        rw [show q_m k = (1 / 2 : ℝ) ^ m from measureReal_dyadicIco m k, ← hf_mm, h1, hlen_mm,
          hpm_eq]
      have hd_pos : 0 < |deriv f ξ| :=
        lt_of_lt_of_le zero_lt_one (hf.one_le_abs_deriv_of_mem_Ioo hmp (hK_sub hξ_K))
      have hterm_eq : term k = p_m k * g ξ := by
        dsimp [term, g]; rw [hqm_slope, div_mul_eq_div_div_swap, div_self hpm_pos.ne', one_div,
          Real.negMulLog, Real.log_inv, mul_neg, neg_mul, neg_neg]; field_simp [hd_pos.ne']
      rw [hterm_eq]
      have hw_diff : |w₂ - w₁| ≤ (1 / 2 : ℝ) ^ m :=
        (hf.abs_sub_le_abs_apply_sub hmp (hK_sub hw₂K) (hK_sub hw₁K)).trans_eq
          (by rw [hfw₂, hfw₁, dyadicIco_len, abs_of_pos (by positivity)])
      have hint_le := setIntegral_mono_on (integrable_const (g ξ)).integrableOn
        (show IntegrableOn (fun x ↦ g x + ε' / 3) (U ∩ f ⁻¹' dyadicIco m k) μ from
          hint_g.integrableOn.add (integrable_const _).integrableOn)
        (measurableSet_Ioo.inter (hmp.measurable measurableSet_Ico)) fun x hx ↦ by
          have hx_u := hpre.2 hx
          have hdist : dist ξ x < η := by
            rw [Real.dist_eq]
            exact ((abs_sub_le_iff.mpr ⟨by linarith [hξ_Ioo.2, hx_u.1],
              by linarith [hx_u.2, hξ_Ioo.1]⟩).trans_eq hlen_mm).trans_lt
              (hw_diff.trans_lt (lt_of_lt_of_le hpow_lt (min_le_left _ _)))
          have hosc := hη_uc ξ hξ_K x (hw_uIcc_K hx_u) hdist
          rw [Real.dist_eq] at hosc; linarith [(abs_lt.mp hosc).2]
      rw [integral_add hint_g.integrableOn (integrable_const _).integrableOn, setIntegral_const,
        smul_eq_mul, setIntegral_const, smul_eq_mul, mul_comm _ (ε' / 3)] at hint_le
      exact hint_le
    refine (Finset.sum_le_sum hk_good).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have hbi := (integral_biUnion_finset (μ := μ) (f := g) S_good
      (fun _ _ ↦ measurableSet_Ioo.inter (hmp.measurable measurableSet_Ico)) (hdisj_Ik S_good)
      (fun _ _ ↦ hint_g.integrableOn)).symm
    change ∑ k ∈ S_good, ∫ x in U ∩ f ⁻¹' dyadicIco m k, g x ∂μ =
        ∫ x in ⋃ k ∈ S_good, U ∩ f ⁻¹' dyadicIco m k, g x ∂μ at hbi
    refine add_le_add (hbi ▸ setIntegral_mono_set hint_g.integrableOn
      ((ae_restrict_of_ae (ae_iff.mpr hf.measure_compl_iUnion_Ioo)).mono fun x hx ↦
        let ⟨_, hj⟩ := Set.mem_iUnion.mp hx
        Real.log_nonneg (hf.one_le_abs_deriv_of_mem_Ioo hmp hj))
      (Eventually.of_forall (Set.iUnion₂_subset fun _ _ ↦ Set.inter_subset_left)))
      (mul_le_mul_of_nonneg_left (by
        rw [← measureReal_biUnion_finset (hdisj_Ik S_good)
          (fun _ _ ↦ measurableSet_Ioo.inter (hmp.measurable measurableSet_Ico))]
        exact measureReal_mono (Set.iUnion₂_subset fun _ _ ↦ Set.inter_subset_left))
        (by positivity))
  have hout_le : ∑ k ∈ S_out, term k ≤ ε' / 3 := by
    let Qs := ∑ k ∈ S_out, q_m k; let Ps := ∑ k ∈ S_out, p_m k
    have hconc := sum_mul_negMulLog_div_le S_out (p := p_m) (q := q_m)
      (fun _ _ ↦ measureReal_nonneg) (fun _ _ ↦ measureReal_nonneg) fun k _ hq0 ↦ by
        have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ m := by positivity
        exact absurd (hq0.symm.trans (measureReal_dyadicIco m k)) hpos.ne
    have hQ_le1 : Qs ≤ 1 := (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun _ _ _ ↦ measureReal_nonneg).trans (by
        rw [← measureReal_biUnion_finset (fun _ _ _ _ hne ↦ pairwise_disjoint_dyadicIco m hne)
          (fun _ _ ↦ measurableSet_Ico)]
        exact (measureReal_mono (Set.subset_univ _)).trans_eq (by simp [Measure.real]))
    have hrhs : Qs * Real.negMulLog (Ps / Qs) ≤ Real.negMulLog Ps := by
      by_cases hQ0 : Qs = 0
      · have hq0 : ∀ k ∈ S_out, q_m k = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ measureReal_nonneg).mp hQ0
        have hP0 : Ps = 0 := Finset.sum_eq_zero fun k hk ↦ by
          have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ m := by positivity
          exact absurd ((hq0 k hk).symm.trans (measureReal_dyadicIco m k)) hpos.ne
        simp [hQ0, hP0]
      by_cases hP0 : Ps = 0; · simp [hP0]
      have hQ_pos : 0 < Qs :=
        lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg) (Ne.symm hQ0)
      have hP_pos : 0 < Ps :=
        lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg) (Ne.symm hP0)
      rw [Real.negMulLog, Real.negMulLog, Real.log_div hP_pos.ne' hQ_pos.ne', ← mul_assoc,
        neg_mul, mul_neg, mul_div_cancel₀ _ hQ_pos.ne']
      nlinarith [Real.log_nonpos hQ_pos.le hQ_le1]
    have hP_lt : Ps < δ_nl := by
      rw [show Ps = μ.real (⋃ k ∈ S_out, U ∩ f ⁻¹' dyadicIco m k) from
        (measureReal_biUnion_finset (hdisj_Ik S_out)
          fun _ _ ↦ measurableSet_Ioo.inter (hmp.measurable measurableSet_Ico)).symm]
      exact (measureReal_mono fun x hx ↦ by
        obtain ⟨k, hk, hxU, hxf⟩ := Set.mem_iUnion₂.mp hx
        refine ⟨hxU, fun hxK ↦ ?_⟩
        have hm : f x ∈ dyadicIco m k ∩ Set.Icc c_i d_i := ⟨hxf, himg_K ▸ ⟨x, hxK, rfl⟩⟩
        rw [(Finset.mem_filter.mp hk).2] at hm; exact hm).trans_lt hK_diff
    have hnl := hδ_nl (x := Ps) (by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg)]
      exact hP_lt)
    rw [Real.dist_eq, Real.negMulLog_zero, sub_zero] at hnl
    exact (hconc.trans hrhs).trans ((le_abs_self _).trans_lt hnl).le
  have hbdry_le : ∑ k ∈ S_bdry, term k ≤ ε' / 3 := by
    have hcard : S_bdry.card ≤ 2 := by
      have hb (z : ℝ) : min ⌊z * (2 : ℝ) ^ m⌋₊ (2 ^ m - 1) < 2 ^ m :=
        lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt (by positivity) zero_lt_one)
      let k₁ : Fin (2 ^ m) := ⟨min ⌊c_i * (2 : ℝ) ^ m⌋₊ (2 ^ m - 1), hb c_i⟩
      let k₂ : Fin (2 ^ m) := ⟨min ⌊d_i * (2 : ℝ) ^ m⌋₊ (2 ^ m - 1), hb d_i⟩
      have hsub2 : S_bdry ⊆ {k₁, k₂} := fun k hk ↦ by
        have hnot := (Finset.mem_sdiff.mp hk).2; rw [Finset.mem_union, not_or] at hnot
        obtain ⟨y, ⟨hy1, hy2⟩, hyc, hyd⟩ := Set.nonempty_iff_ne_empty.mpr fun h ↦
          hnot.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        have hp : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
        by_cases hleft : c_i ≤ (k.1 : ℝ) / (2 : ℝ) ^ m
        · have hright : d_i < ((k.1 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m := by
            by_contra hle; push Not at hle
            exact hnot.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              fun z hz ↦ ⟨hleft.trans hz.1, hz.2.trans hle⟩⟩)
          have hfl : ⌊d_i * (2 : ℝ) ^ m⌋₊ = k.1 :=
            (Nat.floor_eq_iff (mul_nonneg (hc0.trans (hyc.trans hyd)) hp.le)).mpr
              ⟨(div_le_iff₀ hp).mp (hy1.trans hyd), by exact_mod_cast (lt_div_iff₀ hp).mp hright⟩
          refine Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Fin.ext ?_)))
          dsimp [k₂]; rw [hfl, Nat.min_eq_left (Nat.le_sub_one_of_lt k.2)]
        · push Not at hleft
          have hfl : ⌊c_i * (2 : ℝ) ^ m⌋₊ = k.1 :=
            (Nat.floor_eq_iff (mul_nonneg hc0 hp.le)).mpr
              ⟨(div_le_iff₀ hp).mp hleft.le,
                by exact_mod_cast (lt_div_iff₀ hp).mp (hyc.trans_lt hy2)⟩
          refine Finset.mem_insert.mpr (Or.inl (Fin.ext ?_))
          dsimp [k₁]; rw [hfl, Nat.min_eq_left (Nat.le_sub_one_of_lt k.2)]
      exact (Finset.card_le_card hsub2).trans ((Finset.card_insert_le _ _).trans (by simp))
    have htle (k : Fin (2 ^ m)) : term k ≤ (1 / 2 : ℝ) ^ m := by
      have hdiv_nn : 0 ≤ p_m k / q_m k := div_nonneg measureReal_nonneg measureReal_nonneg
      have h1 : Real.negMulLog (p_m k / q_m k) ≤ 1 :=
        (Real.negMulLog_le_one_sub_self hdiv_nn).trans (by linarith)
      dsimp only [term]
      rw [show q_m k = (1 / 2 : ℝ) ^ m from measureReal_dyadicIco m k] at h1 ⊢
      exact mul_le_of_le_one_right (by positivity) h1
    calc ∑ k ∈ S_bdry, term k ≤ ∑ _ ∈ S_bdry, (1 / 2 : ℝ) ^ m :=
          Finset.sum_le_sum fun k _ ↦ htle k
      _ = (S_bdry.card : ℝ) * (1 / 2 : ℝ) ^ m := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 2 * (1 / 2 : ℝ) ^ m :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
      _ ≤ ε' / 3 := by linarith [lt_of_lt_of_le hpow_lt (min_le_right _ _)]
  have hpart : (Finset.univ : Finset (Fin (2 ^ m))) = S_good ∪ S_out ∪ S_bdry := by
    ext k; simp only [S_bdry, Finset.mem_univ, Finset.mem_union, Finset.mem_sdiff, true_and]
    tauto
  have hsplit : ∑ k : Fin (2 ^ m), term k =
      (∑ k ∈ S_good, term k) + (∑ k ∈ S_out, term k) + ∑ k ∈ S_bdry, term k := by
    conv_lhs => rw [hpart]
    rw [Finset.sum_union disjoint_sdiff_self_right, Finset.sum_union hdisj_go]
  have hU_le1 : μ.real U ≤ 1 :=
    (measureReal_mono (Set.subset_univ _)).trans_eq (by simp [Measure.real])
  change ∑ k : Fin (2 ^ m), term k ≤ _; rw [hsplit]
  linarith [hgood_le, hout_le, hbdry_le,
    mul_le_of_le_one_right (by positivity : 0 ≤ ε' / 3) hU_le1]

/-- Single-step dyadic pullback upper bound:
`kolmogorovSinaiEntropy f μ ≤ ENNReal.ofReal ((∫ log |deriv f|) + Real.log 2)` for every
piecewise $C^1$ map preserving `unitUniformMeasure`. -/
theorem kolmogorovSinaiEntropy_le_add_log_two (hf : IsPiecewiseC1OnIcc f a)
    (hmp : MeasurePreserving f unitUniformMeasure unitUniformMeasure) :
    kolmogorovSinaiEntropy f unitUniformMeasure ≤
      ENNReal.ofReal ((∫ x, Real.log |deriv f x| ∂unitUniformMeasure) + Real.log 2) := by
  classical
  let μ := unitUniformMeasure
  let U : Fin κ → Set ℝ := fun i ↦ Set.Ioo (a i.castSucc) (a i.succ)
  let A_part := finpartitionOfDisjoint U hf.pairwise_disjoint_Ioo
  have hA_meas : ∀ A ∈ A_part.parts, MeasurableSet A := fun _ ↦
    measurableSet_of_mem_finpartitionOfDisjoint hf.pairwise_disjoint_Ioo fun _ ↦ measurableSet_Ioo
  have hDm (m : ℕ) : ∀ C ∈ (A_part ⊓ dyadicPartition m).parts, MeasurableSet C := fun _ ↦
    Finpartition.measurableSet_of_mem_inf hA_meas fun _ ↦ measurableSet_of_mem_dyadicPartition m
  rw [kolmogorovSinaiEntropy_eq_iSup_inf_dyadic hmp hA_meas]
  refine iSup_le fun m ↦ ENNReal.ofReal_le_ofReal (le_of_forall_pos_le_add fun ε hε ↦ ?_)
  have hκ_pos : (0 : ℝ) < κ := Nat.cast_pos.mpr hf.branches_pos
  choose M_br hM_br using fun i : Fin κ ↦ hf.branch_dyadic_sum_le hmp i (div_pos hε hκ_pos)
  let m' := max m (Finset.univ.sup M_br)
  have hterm1 : condPartitionEntropy μ A_part ((dyadicPartition m').preimage f) ≤
      (∫ x, Real.log |deriv f x| ∂μ) + ε := by
    have hpre_m : ∀ D ∈ ((dyadicPartition m').preimage f).parts, MeasurableSet D := fun _ ↦
      Finpartition.measurableSet_of_mem_preimage (fun _ ↦ measurableSet_of_mem_dyadicPartition m')
        hmp.measurable
    rw [condPartitionEntropy_eq_sum hA_meas hpre_m, Finset.sum_comm,
      sum_parts_finpartitionOfDisjoint U hf.pairwise_disjoint_Ioo _ (by simp),
      Finset.sum_eq_zero fun D _ ↦ by
        have h0 : μ.real ((⋃ i, U i)ᶜ ∩ D) = 0 := le_antisymm
          ((measureReal_mono Set.inter_subset_left).trans_eq
            (by rw [Measure.real, hf.measure_compl_iUnion_Ioo, ENNReal.toReal_zero]))
          measureReal_nonneg
        rw [h0, zero_div, Real.negMulLog_zero, mul_zero], zero_add]
    have hsum_pre (i : Fin κ) : ∑ D ∈ ((dyadicPartition m').preimage f).parts,
        μ.real D * Real.negMulLog (μ.real (U i ∩ D) / μ.real D) =
          ∑ k : Fin (2 ^ m'), μ.real (dyadicIco m' k) *
            Real.negMulLog (μ.real (U i ∩ f ⁻¹' dyadicIco m' k) / μ.real (dyadicIco m' k)) := by
      rw [Finpartition.parts_preimage, sum_erase_empty_image (dyadicPartition m').parts (f ⁻¹' ·)
        (fun _ h₁ _ h₂ hne ↦ ((dyadicPartition m').disjoint h₁ h₂ hne).preimage f) _ (by simp)]
      change ∑ A ∈ (finpartitionOfDisjoint (dyadicIco m') (pairwise_disjoint_dyadicIco m')).parts,
        _ = _
      rw [sum_parts_finpartitionOfDisjoint (dyadicIco m') (pairwise_disjoint_dyadicIco m') _
        (by simp)]
      have hc0 : μ.real (f ⁻¹' (⋃ k, dyadicIco m' k)ᶜ) = 0 := by
        rw [iUnion_dyadicIco, Measure.real,
          hmp.measure_preimage measurableSet_Ico.compl.nullMeasurableSet,
          measure_mono_null (Set.compl_subset_compl.mpr Set.Ioo_subset_Ico_self)
            (ae_iff.mp ae_mem_Ioo_unitUniformMeasure), ENNReal.toReal_zero]
      rw [hc0, zero_mul, zero_add]
      exact Finset.sum_congr rfl fun k _ ↦ by
        have hpre_eq : μ (f ⁻¹' dyadicIco m' k) = μ (dyadicIco m' k) :=
          hmp.measure_preimage measurableSet_Ico.nullMeasurableSet
        simp only [Measure.real, hpre_eq]
    rw [Finset.sum_congr rfl fun i _ ↦ hsum_pre i]
    refine (Finset.sum_le_sum fun i _ ↦
      hM_br i m' ((Finset.le_sup (Finset.mem_univ i)).trans (le_max_right m _))).trans_eq ?_
    rw [Finset.sum_add_distrib, hf.integral_iUnion_Ioo_eq (hf.integrable_log_abs_deriv hmp),
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_div_cancel₀ _ hκ_pos.ne']
  have hmono_m : dynamicalPartitionEntropy f μ (A_part ⊓ dyadicPartition m) ≤
      dynamicalPartitionEntropy f μ (A_part ⊓ dyadicPartition m') :=
    dynamicalPartitionEntropy_mono hmp (hDm m) (hDm m')
      (inf_le_inf_left _ (dyadicPartition_antitone (le_max_left m _)))
  have hchain : condPartitionEntropy μ (A_part ⊓ dyadicPartition m')
        ((dyadicPartition m').preimage f) =
      condPartitionEntropy μ A_part ((dyadicPartition m').preimage f) +
        condPartitionEntropy μ (dyadicPartition m')
          (A_part ⊓ (dyadicPartition m').preimage f) := by
    simp only [condPartitionEntropy_def]
    rw [show (A_part ⊓ dyadicPartition m') ⊓ (dyadicPartition m').preimage f =
      dyadicPartition m' ⊓ (A_part ⊓ (dyadicPartition m').preimage f) by ac_rfl]; ring
  have hstep_m' : dynamicalPartitionEntropy f μ (A_part ⊓ dyadicPartition m') ≤
      condPartitionEntropy μ (A_part ⊓ dyadicPartition m') ((dyadicPartition m').preimage f) :=
    (dynamicalPartitionEntropy_le_condPartitionEntropy_preimage hmp (hDm m')).trans
      (condPartitionEntropy_mono_right (hDm m')
        (fun _ ↦ Finpartition.measurableSet_of_mem_preimage (hDm m') hmp.measurable)
        (Finpartition.preimage_mono inf_le_right f))
  linarith [hmono_m, hstep_m', hchain, hterm1, condPartitionEntropy_dyadic_le_log_two hf hmp m']

/-- **Rokhlin's Entropy Formula** (indexed `IsPiecewiseC1OnIcc` form): for any piecewise $C^1$
map `f` on `[0, 1]` preserving `unitUniformMeasure`,
`kolmogorovSinaiEntropy f unitUniformMeasure = ENNReal.ofReal (∫ x, Real.log |deriv f x|)`. -/
theorem kolmogorovSinaiEntropy_eq_integral_log_abs_deriv (hf : IsPiecewiseC1OnIcc f a)
    (hmp : MeasurePreserving f unitUniformMeasure unitUniformMeasure) :
    kolmogorovSinaiEntropy f unitUniformMeasure =
      ENNReal.ofReal (∫ x, Real.log |deriv f x| ∂unitUniformMeasure) := by
  refine le_antisymm ?_ (hf.le_kolmogorovSinaiEntropy hmp)
  have hlt_top : kolmogorovSinaiEntropy f unitUniformMeasure < ⊤ :=
    (hf.kolmogorovSinaiEntropy_le_add_log_two hmp).trans_lt ENNReal.ofReal_lt_top
  rw [← ENNReal.toReal_le_toReal hlt_top.ne ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (hf.integral_log_abs_deriv_nonneg hmp)]
  have hq_bound (q : ℕ) (hq : 1 ≤ q) :
      (kolmogorovSinaiEntropy f unitUniformMeasure).toReal ≤
        (∫ x, Real.log |deriv f x| ∂unitUniformMeasure) + Real.log 2 / (q : ℝ) := by
    obtain ⟨hfq_pw, hq_int⟩ := hf.isPiecewiseC1.iterate hmp hq
    obtain ⟨κq, aq, hfq⟩ := isPiecewiseC1_iff.mp hfq_pw
    have hub := hfq.kolmogorovSinaiEntropy_le_add_log_two (hmp.iterate q)
    rw [hmp.kolmogorovSinaiEntropy_iterate q, nsmul_eq_mul, hq_int] at hub
    have hnn : 0 ≤ (q : ℝ) * (∫ x, Real.log |deriv f x| ∂unitUniformMeasure) + Real.log 2 :=
      add_nonneg (mul_nonneg (Nat.cast_nonneg q) (hf.integral_log_abs_deriv_nonneg hmp))
        (Real.log_nonneg (by norm_num))
    have hreal := (ENNReal.toReal_le_toReal
      (ENNReal.mul_ne_top (ENNReal.natCast_ne_top q) hlt_top.ne) ENNReal.ofReal_ne_top).mpr hub
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal hnn] at hreal
    have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
    have hdiv := (le_div_iff₀' hq_pos).mpr hreal
    rwa [add_div, mul_div_cancel_left₀ _ hq_pos.ne'] at hdiv
  have htend_q : Tendsto (fun n : ℕ ↦ (∫ x, Real.log |deriv f x| ∂unitUniformMeasure) +
      Real.log 2 / ((n + 1 : ℕ) : ℝ)) atTop
      (𝓝 (∫ x, Real.log |deriv f x| ∂unitUniformMeasure)) := by
    simpa using tendsto_const_nhds.add ((tendsto_const_nhds (x := Real.log 2)).div_atTop
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)))
  exact ge_of_tendsto htend_q
    (Eventually.of_forall fun n ↦ hq_bound (n + 1) (Nat.le_add_left 1 n))

/-- Real-valued form of Rokhlin's formula for `IsPiecewiseC1OnIcc`. -/
theorem kolmogorovSinaiEntropy_toReal_eq_integral_log_abs_deriv (hf : IsPiecewiseC1OnIcc f a)
    (hmp : MeasurePreserving f unitUniformMeasure unitUniformMeasure) :
    (kolmogorovSinaiEntropy f unitUniformMeasure).toReal =
      ∫ x, Real.log |deriv f x| ∂unitUniformMeasure := by
  rw [hf.kolmogorovSinaiEntropy_eq_integral_log_abs_deriv hmp,
    ENNReal.toReal_ofReal (hf.integral_log_abs_deriv_nonneg hmp)]

end IsPiecewiseC1OnIcc

/-- Lower bound of Rokhlin's formula for unbundled `IsPiecewiseC1` maps. -/
theorem IsPiecewiseC1.le_kolmogorovSinaiEntropy {f : ℝ → ℝ} (hf : IsPiecewiseC1 f)
    (hmp : MeasurePreserving f unitUniformMeasure unitUniformMeasure) :
    ENNReal.ofReal (∫ x, Real.log |deriv f x| ∂unitUniformMeasure) ≤
      kolmogorovSinaiEntropy f unitUniformMeasure :=
  let ⟨_, _, hfa⟩ := isPiecewiseC1_iff.mp hf; hfa.le_kolmogorovSinaiEntropy hmp

/-- **Rokhlin's Entropy Formula**: for any piecewise $C^1$ map `f : ℝ → ℝ` on `[0, 1]`
preserving `unitUniformMeasure`,
`kolmogorovSinaiEntropy f unitUniformMeasure = ENNReal.ofReal (∫ x, Real.log |deriv f x|)`. -/
theorem kolmogorovSinaiEntropy_eq_integral_log_abs_deriv {f : ℝ → ℝ} (hf : IsPiecewiseC1 f)
    (hmp : MeasurePreserving f unitUniformMeasure unitUniformMeasure) :
    kolmogorovSinaiEntropy f unitUniformMeasure =
      ENNReal.ofReal (∫ x, Real.log |deriv f x| ∂unitUniformMeasure) :=
  let ⟨_, _, hfa⟩ := isPiecewiseC1_iff.mp hf
  hfa.kolmogorovSinaiEntropy_eq_integral_log_abs_deriv hmp

/-- Real-valued **Rokhlin's Entropy Formula** for any piecewise $C^1$ map preserving
`unitUniformMeasure`. -/
theorem kolmogorovSinaiEntropy_toReal_eq_integral_log_abs_deriv {f : ℝ → ℝ}
    (hf : IsPiecewiseC1 f) (hmp : MeasurePreserving f unitUniformMeasure unitUniformMeasure) :
    (kolmogorovSinaiEntropy f unitUniformMeasure).toReal =
      ∫ x, Real.log |deriv f x| ∂unitUniformMeasure :=
  let ⟨_, _, hfa⟩ := isPiecewiseC1_iff.mp hf
  hfa.kolmogorovSinaiEntropy_toReal_eq_integral_log_abs_deriv hmp

/-! ### 3. Canonical Entropy Witnesses -/

/-- The identity map has Kolmogorov–Sinai entropy `0` with respect to `unitUniformMeasure`. -/
theorem kolmogorovSinaiEntropy_id_unitUniformMeasure :
    kolmogorovSinaiEntropy (id : ℝ → ℝ) unitUniformMeasure = 0 :=
  kolmogorovSinaiEntropy_id

/-- By Rokhlin's formula, the symmetric tent map has Kolmogorov–Sinai entropy
`ENNReal.ofReal (Real.log 2)` with respect to `unitUniformMeasure`. -/
theorem kolmogorovSinaiEntropy_tentMap_unitUniformMeasure :
    kolmogorovSinaiEntropy tentMap unitUniformMeasure = ENNReal.ofReal (Real.log 2) := by
  rw [kolmogorovSinaiEntropy_eq_integral_log_abs_deriv isPiecewiseC1_tentMap
    measurePreserving_tentMap_unitUniformMeasure]
  congr 1
  have hae : ∀ᵐ x ∂unitUniformMeasure, Real.log |deriv tentMap x| = Real.log 2 := by
    filter_upwards [ae_iff.mpr isPiecewiseC1OnIcc_tentMap.measure_compl_iUnion_Ioo] with x hx
    obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp hx; fin_cases i
    · rw [tentMapGrid_def] at hxi; change x ∈ Set.Ioo (0 : ℝ) (1 / 2) at hxi
      have hev : tentMap =ᶠ[𝓝 x] fun z : ℝ ↦ 2 * z :=
        Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hxi) fun z hz ↦ by
          rw [tentMap_apply, abs_of_neg (by linarith [hz.2])]; ring
      rw [hev.deriv_eq, deriv_const_mul _ differentiableAt_id, deriv_id'', mul_one,
        abs_of_pos (by norm_num)]
    · rw [tentMapGrid_def] at hxi; change x ∈ Set.Ioo (1 / 2 : ℝ) 1 at hxi
      have hev : tentMap =ᶠ[𝓝 x] fun z : ℝ ↦ 2 - 2 * z :=
        Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hxi) fun z hz ↦ by
          rw [tentMap_apply, abs_of_pos (by linarith [hz.1])]; ring
      rw [hev.deriv_eq, deriv_const_sub, deriv_const_mul _ differentiableAt_id, deriv_id'',
        mul_one, abs_neg, abs_of_pos (by norm_num)]
  rw [integral_congr_ae hae, integral_const, smul_eq_mul]; simp [Measure.real]

/-- Real-valued Kolmogorov–Sinai entropy
`(kolmogorovSinaiEntropy tentMap unitUniformMeasure).toReal` equals `Real.log 2`. -/
theorem kolmogorovSinaiEntropy_toReal_tentMap_unitUniformMeasure :
    (kolmogorovSinaiEntropy tentMap unitUniformMeasure).toReal = Real.log 2 := by
  rw [kolmogorovSinaiEntropy_tentMap_unitUniformMeasure,
    ENNReal.toReal_ofReal (Real.log_nonneg (by norm_num))]

end Dynamics
