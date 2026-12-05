module

public import PaperLib.Dynamics.LinearDynamics.UpperDensity.Basic
public import PaperLib.Dynamics.LinearDynamics.UpperDensity.Extraction
public import Mathlib.Combinatorics.Additive.AP.Three.Defs
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

import PaperLib.Dynamics.NilfactorGowers.FurstenbergStructure
import PaperLib.Dynamics.NilfactorGowers.HostKraSeminorm
import Mathlib.Combinatorics.Additive.Corner.Roth
import Mathlib.MeasureTheory.Measure.Prokhorov
import TauCeti.Probability.Ergodic.BirkhoffLp

/-!
# Furstenberg Multiple Recurrence, Correspondence Principle, and Szemerédi's Theorem

Dynamical multiple recurrence averages, the (under standard Lean axioms) Furstenberg multiple
recurrence theorem
`MeasureTheory.furstenberg_multiple_recurrence`, explicit base cases and hypothesis-sharpness
counterexamples, the (under standard Lean axioms) Furstenberg Correspondence Principle via Prokhorov
compactness, and
Szemerédi's theorem with finitary, van der Waerden, Roth, and `{2^n}` sharpness theorems.

## Main declarations
- `MeasureTheory.multipleRecurrenceAvg` (`_def`, `_zero_right`, `_nonneg`, `_le_one`,
  `isBoundedUnder_multipleRecurrenceAvg`, `isCoboundedUnder_multipleRecurrenceAvg`,
  `_zero_left`, `_one_left`).
- `MeasureTheory.furstenberg_multiple_recurrence` (`_zero`, `_one`, `_two`),
  `MeasureTheory.sq_measureReal_le_liminf_multipleRecurrenceAvg_two`,
  `exists_pos_measure_inter_iterate_preimage_two`,
  `not_furstenberg_multiple_recurrence_of_{measure_zero,infinite_measure,not_measurePreserving}`,
  `exists_pos_measure_iInter_iterate_preimage`, `frequently_pos_measure_iInter_iterate_preimage`.
- `Set.HasArithProg` (`hasArithProg_def`, `_iff`, `.mono`, `.anti_length`, `_zero`, `_one_iff`,
  `_two_iff`, `_three_iff_not_threeAPFree`, `exists_nontrivial_{hasArithProg,not_hasArithProg}`).
- `Dynamics.furstenberg_correspondence_principle`, `Dynamics.szemeredi_theorem` (`_one`, `_two`,
  `_three`), `szemeredi_frequently_step`, `szemeredi_finitary`, `van_der_waerden`, `powTwoSet`,
  `threeAPFree_powTwoSet`, `not_hasArithProg_powTwoSet`, `upperNaturalDensity_powTwoSet`,
  `exists_infinite_zero_density_no_three_ap`.
-/

@[expose] public section

open Filter Finset Function TauCeti.Probability
open scoped BigOperators ENNReal Topology InnerProductSpace

/-! ### 1. Multiple Recurrence Averages & Furstenberg Multiple Recurrence -/
namespace MeasureTheory

section MultipleRecurrenceAvg
variable {X : Type*} [MeasurableSpace X]

/-- The $N$-th Cesàro average $\frac{1}{N}\sum_{n=1}^{N} \mu\bigl(\bigcap_{i=0}^{k-1}
T^{-i n} A\bigr)$ of $k$-fold return measures. -/
noncomputable def multipleRecurrenceAvg (T : X → X) (μ : Measure X) (A : Set X) (k N : ℕ) :
    ℝ :=
  (∑ n ∈ Finset.Icc 1 N, μ.real (⋂ i : Fin k, T^[i.1 * n] ⁻¹' A)) / (N : ℝ)

/-- Unfolding equation for `multipleRecurrenceAvg`. -/
lemma multipleRecurrenceAvg_def (T : X → X) (μ : Measure X) (A : Set X) (k N : ℕ) :
    multipleRecurrenceAvg T μ A k N =
      (∑ n ∈ Finset.Icc 1 N, μ.real (⋂ i : Fin k, T^[i.1 * n] ⁻¹' A)) / (N : ℝ) := rfl

/-- At averaging horizon $N = 0$, `MeasureTheory.multipleRecurrenceAvg` equals $0$. -/
@[simp, grind =]
lemma multipleRecurrenceAvg_zero_right (T : X → X) (μ : Measure X) (A : Set X) (k : ℕ) :
    multipleRecurrenceAvg T μ A k 0 = 0 := by simp [multipleRecurrenceAvg_def]

/-- Every multiple recurrence average is nonnegative. -/
theorem multipleRecurrenceAvg_nonneg (T : X → X) (μ : Measure X) (A : Set X) (k N : ℕ) :
    0 ≤ multipleRecurrenceAvg T μ A k N :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg) (Nat.cast_nonneg N)

/-- On a probability space, every multiple recurrence average is at most $1$. -/
theorem multipleRecurrenceAvg_le_one {μ : Measure X} [IsProbabilityMeasure μ]
    (T : X → X) (A : Set X) (k N : ℕ) : multipleRecurrenceAvg T μ A k N ≤ 1 := by
  rw [multipleRecurrenceAvg_def]
  rcases eq_or_ne N 0 with rfl | hN
  · simp
  · rw [div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN))]
    calc ∑ n ∈ Finset.Icc 1 N, μ.real (⋂ i : Fin k, T^[i.1 * n] ⁻¹' A)
        ≤ ∑ _n ∈ Finset.Icc 1 N, (1 : ℝ) := Finset.sum_le_sum fun _ _ ↦ measureReal_le_one
      _ = (N : ℝ) := by simp [Nat.card_Icc]

/-- Explicit lower-boundedness guard for `Filter.liminf` of `multipleRecurrenceAvg`. -/
theorem isBoundedUnder_multipleRecurrenceAvg (T : X → X) (μ : Measure X) (A : Set X) (k : ℕ) :
    Filter.IsBoundedUnder (· ≥ ·) Filter.atTop (multipleRecurrenceAvg T μ A k) :=
  Filter.isBoundedUnder_of ⟨0, multipleRecurrenceAvg_nonneg T μ A k⟩

/-- Explicit coboundedness guard for `Filter.liminf` of `multipleRecurrenceAvg`. -/
theorem isCoboundedUnder_multipleRecurrenceAvg {μ : Measure X} [IsProbabilityMeasure μ]
    (T : X → X) (A : Set X) (k : ℕ) :
    Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop (multipleRecurrenceAvg T μ A k) :=
  Filter.isCoboundedUnder_ge_of_le Filter.atTop (multipleRecurrenceAvg_le_one T A k)

/-- For $k = 0$ and $N \ge 1$ on a probability space, `multipleRecurrenceAvg` equals $1$. -/
theorem multipleRecurrenceAvg_zero_left {μ : Measure X} [IsProbabilityMeasure μ]
    (T : X → X) (A : Set X) {N : ℕ} (hN : 1 ≤ N) : multipleRecurrenceAvg T μ A 0 N = 1 := by
  rw [multipleRecurrenceAvg_def]
  simp only [Set.iInter_of_empty, probReal_univ, Finset.sum_const, Nat.card_Icc,
    Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
  exact div_self (Nat.cast_pos.mpr hN).ne'

/-- For $k = 1$ and $N \ge 1$, `multipleRecurrenceAvg` equals $\mu_{\mathbb{R}}(A)$. -/
theorem multipleRecurrenceAvg_one_left (T : X → X) (μ : Measure X) (A : Set X) {N : ℕ}
    (hN : 1 ≤ N) : multipleRecurrenceAvg T μ A 1 N = μ.real A := by
  rw [multipleRecurrenceAvg_def]
  have hterm (n : ℕ) : (⋂ i : Fin 1, T^[i.1 * n] ⁻¹' A) = A := by ext x; simp
  simp only [hterm, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  exact mul_div_cancel_left₀ (μ.real A) (Nat.cast_pos.mpr hN).ne'
end MultipleRecurrenceAvg

/-- **Furstenberg Multiple Recurrence Theorem** (Furstenberg 1977, *J. Analyse Math.* 31,
204–256, Theorem 1.1): for every measure-preserving transformation $T$ on a probability space
$(X, \mu)$, every measurable set $A$ with $\mu(A) > 0$, and every $k \in \mathbb{N}$, the lower
Cesàro limit of the $k$-fold return measures is strictly positive. -/
theorem furstenberg_multiple_recurrence
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {T : X → X} (hT : MeasurePreserving T μ μ)
    {A : Set X} (hA : MeasurableSet A) (hA_pos : 0 < μ A) (k : ℕ) :
    0 < Filter.liminf (multipleRecurrenceAvg T μ A k) Filter.atTop :=
  furstenberg_multiple_recurrence_proof hT hA hA_pos k

section StandardAxiomsHelpers
private lemma frequently_pos_measure_of_pos_liminf
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {T : X → X} {A : Set X} {k : ℕ}
    (hlim : 0 < Filter.liminf (multipleRecurrenceAvg T μ A k) Filter.atTop) (M : ℕ) :
    ∃ n > M, 0 < μ (⋂ i : Fin k, T^[i.1 * n] ⁻¹' A) := by
  by_contra! hall
  have hle (N : ℕ) : multipleRecurrenceAvg T μ A k N ≤ (M : ℝ) / (N : ℝ) := by
    rw [multipleRecurrenceAvg_def]; refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg N)
    calc ∑ n ∈ Finset.Icc 1 N, μ.real (⋂ i : Fin k, T^[i.1 * n] ⁻¹' A)
        = ∑ n ∈ (Finset.Icc 1 N).filter (· ≤ M),
            μ.real (⋂ i : Fin k, T^[i.1 * n] ⁻¹' A) := by
          symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun n hn hnf ↦ ?_
          have hgt : M < n := lt_of_not_ge fun h ↦ hnf (Finset.mem_filter.mpr ⟨hn, h⟩)
          simp [measureReal_def, le_antisymm (hall n hgt) zero_le]
      _ ≤ ∑ _n ∈ (Finset.Icc 1 N).filter (· ≤ M), (1 : ℝ) :=
          Finset.sum_le_sum fun _ _ ↦ measureReal_le_one
      _ ≤ ((Finset.Icc 1 M).card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one]
          exact_mod_cast Finset.card_le_card fun n hn ↦ by
            simp only [Finset.mem_filter, Finset.mem_Icc] at hn ⊢; exact ⟨hn.1.1, hn.2⟩
      _ = (M : ℝ) := by simp [Nat.card_Icc]
  have htend := tendsto_const_div_atTop_nhds_zero_nat (M : ℝ)
  have hlim_le : Filter.liminf (multipleRecurrenceAvg T μ A k) Filter.atTop ≤ 0 :=
    (Filter.liminf_le_liminf (Filter.Eventually.of_forall hle)
      (isBoundedUnder_multipleRecurrenceAvg T μ A k) htend.isCoboundedUnder_ge).trans
      htend.liminf_eq.le
  linarith

private lemma iInter_fin_two {X : Type*} (T : X → X) (A : Set X) (n : ℕ) :
    (⋂ i : Fin 2, T^[i.1 * n] ⁻¹' A) = A ∩ T^[n] ⁻¹' A := by
  ext x; simp only [Set.mem_iInter, Fin.forall_fin_two, Fin.val_zero, zero_mul,
    Function.iterate_zero, Set.preimage_id_eq, id_eq, Fin.val_one, one_mul, Set.mem_inter_iff]

private lemma not_pos_liminf_two_of_disjoint
    {X : Type*} [MeasurableSpace X] {T : X → X} {μ : Measure X} {A : Set X}
    (hdisj : ∀ n : ℕ, 0 < n → A ∩ T^[n] ⁻¹' A = ∅) :
    ¬ (0 < Filter.liminf (multipleRecurrenceAvg T μ A 2) Filter.atTop) := by
  have hzero : multipleRecurrenceAvg T μ A 2 = fun _ ↦ 0 := by
    funext N; rw [multipleRecurrenceAvg_def]
    rw [Finset.sum_eq_zero fun n hn ↦ by
      rw [iInter_fin_two, hdisj n (Finset.mem_Icc.mp hn).1, measureReal_empty], zero_div]
  rw [hzero, Filter.liminf_const]; exact lt_irrefl 0
end StandardAxiomsHelpers

section StandardAxiomsBaseCases
variable {X : Type*} [MeasurableSpace X]

/-- Base case (under standard Lean axioms) $k = 0$ of Furstenberg multiple recurrence: `liminf`
equals $1 > 0$. -/
theorem furstenberg_multiple_recurrence_zero {μ : Measure X} [IsProbabilityMeasure μ]
    (T : X → X) (A : Set X) :
    0 < Filter.liminf (multipleRecurrenceAvg T μ A 0) Filter.atTop := by
  have hev : ∀ᶠ N : ℕ in Filter.atTop, multipleRecurrenceAvg T μ A 0 N = 1 :=
    (Filter.eventually_ge_atTop 1).mono fun _ hN ↦ multipleRecurrenceAvg_zero_left T A hN
  rw [Filter.liminf_congr hev, Filter.liminf_const]; norm_num

/-- Base case (under standard Lean axioms) $k = 1$ of Furstenberg multiple recurrence: `liminf`
equals
$\mu_{\mathbb{R}}(A) > 0$. -/
theorem furstenberg_multiple_recurrence_one {μ : Measure X} [IsProbabilityMeasure μ]
    (T : X → X) {A : Set X} (hA_pos : 0 < μ A) :
    0 < Filter.liminf (multipleRecurrenceAvg T μ A 1) Filter.atTop := by
  have hev : ∀ᶠ N : ℕ in Filter.atTop, multipleRecurrenceAvg T μ A 1 N = μ.real A :=
    (Filter.eventually_ge_atTop 1).mono fun _ hN ↦ multipleRecurrenceAvg_one_left T μ A hN
  rw [Filter.liminf_congr hev, Filter.liminf_const]
  exact ENNReal.toReal_pos hA_pos.ne' (measure_ne_top μ A)

/-- Quantitative (under standard Lean axioms) Khintchine / von Neumann mean ergodic lower bound for
$k = 2$:
$\mu(A)^2 \le \liminf_{N \to \infty} \frac{1}{N} \sum_{n=1}^{N} \mu(A \cap T^{-n} A)$ for every
measurable set $A$ in a probability-preserving system. -/
theorem sq_measureReal_le_liminf_multipleRecurrenceAvg_two {μ : Measure X}
    [IsProbabilityMeasure μ] {T : X → X} (hT : MeasurePreserving T μ μ)
    {A : Set X} (hA : MeasurableSet A) :
    (μ.real A) ^ 2 ≤ Filter.liminf (multipleRecurrenceAvg T μ A 2) Filter.atTop := by
  let f : X → ℝ := A.indicator 1
  have hf_mem : MemLp f 2 μ := (memLp_const (1 : ℝ)).indicator hA.nullMeasurableSet
  let fLp : Lp ℝ 2 μ := hf_mem.toLp f
  have hf_ae : (fLp : X → ℝ) =ᵐ[μ] f := hf_mem.coeFn_toLp
  let U : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
    (Lp.compMeasurePreservingₗᵢ ℝ T hT).toContinuousLinearMap
  let P : Lp ℝ 2 μ := metProjection (𝕜 := ℝ) T hT fLp
  have hinner_n (n : ℕ) : ⟪fLp, U^[n] fLp⟫_ℝ = μ.real (A ∩ T^[n] ⁻¹' A) := by
    have hU_eq : U^[n] fLp = (Lp.compMeasurePreserving T hT)^[n] fLp := by
      induction n with
      | zero => rfl
      | succ m ih => simp only [Function.iterate_succ_apply', ih]; rfl
    have hcomp_ae : ((U^[n] fLp : Lp ℝ 2 μ) : X → ℝ) =ᵐ[μ] f ∘ T^[n] := by
      rw [hU_eq]; exact (Lp.coeFn_iterate_compMeasurePreserving fLp hT n).trans
        ((hT.iterate n).quasiMeasurePreserving.ae_eq_comp hf_ae)
    rw [L2.inner_def]
    have hprod_ae : (fun x ↦ inner ℝ ((fLp : X → ℝ) x)
        (((U^[n] fLp : Lp ℝ 2 μ) : X → ℝ) x)) =ᵐ[μ]
        (A ∩ T^[n] ⁻¹' A).indicator (1 : X → ℝ) := by
      filter_upwards [hf_ae, hcomp_ae] with x hx1 hx2
      rw [hx1, hx2, RCLike.inner_apply, conj_trivial, Function.comp_apply]
      by_cases hxA : x ∈ A <;> by_cases hxT : T^[n] x ∈ A <;>
        simp [f, hxA, hxT, Set.mem_preimage]
    rw [integral_congr_ae hprod_ae,
      integral_indicator_one (hA.inter ((hT.iterate n).measurable hA))]
  have hinner_avg (N : ℕ) : ⟪fLp, birkhoffAverage ℝ U id N fLp⟫_ℝ =
      (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, μ.real (A ∩ T^[n] ⁻¹' A) := by
    rw [birkhoffAverage, inner_smul_right, birkhoffSum, inner_sum]; simp only [id_eq, hinner_n]
  have hmet : Filter.Tendsto (fun N : ℕ ↦ ⟪fLp, birkhoffAverage ℝ U id N fLp⟫_ℝ)
      Filter.atTop (nhds ⟪fLp, P⟫_ℝ) :=
    ((continuous_const.inner continuous_id).tendsto P).comp
      (birkhoffAverage_tendsto_metProjection T hT fLp)
  have hdiff_tend : Filter.Tendsto
      (fun N : ℕ ↦ (μ.real (A ∩ T^[N] ⁻¹' A) - μ.real A) / (N : ℝ))
      Filter.atTop (nhds 0) := by
    refine squeeze_zero_norm (fun N ↦ ?_) (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))
    have hdenom : |(N : ℝ)| = (N : ℝ) := abs_of_nonneg (Nat.cast_nonneg N)
    rw [Real.norm_eq_abs, abs_div, hdenom]
    refine div_le_div_of_nonneg_right (abs_le.mpr ⟨?_, ?_⟩) (Nat.cast_nonneg N) <;>
      linarith [measureReal_nonneg (μ := μ) (s := A ∩ T^[N] ⁻¹' A),
        measureReal_le_one (μ := μ) (s := A ∩ T^[N] ⁻¹' A),
        measureReal_nonneg (μ := μ) (s := A), measureReal_le_one (μ := μ) (s := A)]
  have havg_tend :
      Filter.Tendsto (multipleRecurrenceAvg T μ A 2) Filter.atTop (nhds ⟪fLp, P⟫_ℝ) := by
    have hsum_tend : Filter.Tendsto
        (fun N : ℕ ↦ ⟪fLp, birkhoffAverage ℝ U id N fLp⟫_ℝ +
          (μ.real (A ∩ T^[N] ⁻¹' A) - μ.real A) / (N : ℝ))
        Filter.atTop (nhds ⟪fLp, P⟫_ℝ) := by simpa only [add_zero] using hmet.add hdiff_tend
    refine hsum_tend.congr' ((Filter.eventually_ge_atTop 1).mono fun N _ ↦ ?_)
    rw [hinner_avg, multipleRecurrenceAvg_def]; simp_rw [iInter_fin_two]
    have h1 := Finset.sum_range_succ (fun n ↦ μ.real (A ∩ T^[n] ⁻¹' A)) N
    have h2 : Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) := by
      ext n; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [h2, Finset.sum_insert (by simp)] at h1
    simp only [Function.iterate_zero, Set.preimage_id_eq, id_eq, Set.inter_self] at h1
    have hsum_eq : ∑ n ∈ Finset.Icc 1 N, μ.real (A ∩ T^[n] ⁻¹' A) =
        ∑ n ∈ Finset.range N, μ.real (A ∩ T^[n] ⁻¹' A) +
          (μ.real (A ∩ T^[N] ⁻¹' A) - μ.real A) := by linarith
    rw [hsum_eq, add_div, div_eq_inv_mul, div_eq_inv_mul]
  have hP_ge : (μ.real A) ^ 2 ≤ ⟪fLp, P⟫_ℝ := by
    let oneLp : Lp ℝ 2 μ := (memLp_const (1 : ℝ)).toLp (fun _ ↦ 1)
    have hone_ae : (oneLp : X → ℝ) =ᵐ[μ] (fun _ ↦ 1) := (memLp_const (1 : ℝ)).coeFn_toLp
    have hone_fixed : oneLp ∈ fixedSpace (𝕜 := ℝ) (E := ℝ) (p := 2) T hT := by
      rw [mem_fixedSpace_iff]
      exact Lp.ext <| (Lp.coeFn_compMeasurePreserving oneLp hT).trans
        ((hT.quasiMeasurePreserving.ae_eq_comp hone_ae).trans hone_ae.symm)
    have horth := (Submodule.mem_orthogonal _ _).mp
      (sub_metProjection_mem_orthogonal (𝕜 := ℝ) T hT fLp) oneLp hone_fixed
    have hP_one : ⟪P, oneLp⟫_ℝ = μ.real A := by
      have heq : ⟪P, oneLp⟫_ℝ = ⟪fLp, oneLp⟫_ℝ := by
        rw [inner_sub_right] at horth
        rw [real_inner_comm oneLp P, real_inner_comm oneLp fLp]; linarith
      rw [heq, L2.inner_def]
      have hae : (fun x ↦ inner ℝ (fLp x) (oneLp x)) =ᵐ[μ] f := by
        filter_upwards [hf_ae, hone_ae] with x hx1 hx2; simp [hx1, hx2]
      rw [integral_congr_ae hae, integral_indicator_one hA]
    have hP_self : ⟪fLp, P⟫_ℝ = ‖P‖ ^ 2 := by
      have horthP := (Submodule.mem_orthogonal _ _).mp
        (sub_metProjection_mem_orthogonal (𝕜 := ℝ) T hT fLp) P
        (metProjection_mem_fixedSpace (𝕜 := ℝ) T hT fLp)
      rw [inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm fLp P] at horthP; linarith
    have hone_norm : ‖oneLp‖ = 1 := by
      have hsq : ‖oneLp‖ ^ 2 = 1 := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        have hae : (fun x ↦ inner ℝ ((oneLp : X → ℝ) x) ((oneLp : X → ℝ) x)) =ᵐ[μ]
            fun _ ↦ (1 : ℝ) := by filter_upwards [hone_ae] with x hx; simp [hx]
        rw [integral_congr_ae hae, integral_const, probReal_univ, smul_eq_mul, mul_one]
      nlinarith [norm_nonneg oneLp]
    have hcs : μ.real A ≤ ‖P‖ := by
      calc μ.real A = ⟪P, oneLp⟫_ℝ := hP_one.symm
        _ ≤ |⟪P, oneLp⟫_ℝ| := le_abs_self _
        _ ≤ ‖P‖ * ‖oneLp‖ := abs_real_inner_le_norm P oneLp
        _ = ‖P‖ := by rw [hone_norm, mul_one]
    rw [hP_self]
    exact pow_le_pow_left₀ measureReal_nonneg hcs 2
  rw [havg_tend.liminf_eq]; exact hP_ge

/-- Base case (under standard Lean axioms) $k = 2$ of Furstenberg multiple recurrence:
$\liminf_{N \to \infty} \frac{1}{N} \sum_{n=1}^{N} \mu(A \cap T^{-n} A) > 0$. -/
theorem furstenberg_multiple_recurrence_two {μ : Measure X} [IsProbabilityMeasure μ]
    {T : X → X} (hT : MeasurePreserving T μ μ)
    {A : Set X} (hA : MeasurableSet A) (hA_pos : 0 < μ A) :
    0 < Filter.liminf (multipleRecurrenceAvg T μ A 2) Filter.atTop :=
  lt_of_lt_of_le (sq_pos_of_pos (ENNReal.toReal_pos hA_pos.ne' (measure_ne_top μ A)))
    (sq_measureReal_le_liminf_multipleRecurrenceAvg_two hT hA)

/-- standard Lean axioms Poincaré / Khintchine recurrence for $k = 2$: there exists $n > 0$
such that
$\mu(A \cap T^{-n} A) > 0$. -/
theorem exists_pos_measure_inter_iterate_preimage_two {μ : Measure X} [IsProbabilityMeasure μ]
    {T : X → X} (hT : MeasurePreserving T μ μ)
    {A : Set X} (hA : MeasurableSet A) (hA_pos : 0 < μ A) :
    ∃ n : ℕ, 0 < n ∧ 0 < μ (A ∩ T^[n] ⁻¹' A) := by
  obtain ⟨n, hn, hpos⟩ :=
    frequently_pos_measure_of_pos_liminf (furstenberg_multiple_recurrence_two hT hA hA_pos) 0
  rw [iInter_fin_two] at hpos; exact ⟨n, hn, hpos⟩
end StandardAxiomsBaseCases

section StandardAxiomsCounterexamples
/-- Sharpness counterexample for dropping `0 < μ A` in `furstenberg_multiple_recurrence`. -/
theorem not_furstenberg_multiple_recurrence_of_measure_zero :
    ∃ (μ : Measure (ZMod 2)) (T : ZMod 2 → ZMod 2) (A : Set (ZMod 2)),
      IsProbabilityMeasure μ ∧ MeasurePreserving T μ μ ∧ MeasurableSet A ∧
      ¬ (0 < Filter.liminf (multipleRecurrenceAvg T μ A 2) Filter.atTop) :=
  ⟨ZMod.uniformMeasure 2, (· + 1), ∅, inferInstance, ZMod.measurePreserving_add_one 2,
    MeasurableSet.empty, not_pos_liminf_two_of_disjoint fun _ _ ↦ Set.empty_inter _⟩

/-- Sharpness counterexample for dropping `[IsProbabilityMeasure μ]` in
`furstenberg_multiple_recurrence`: `(· + 1)` on `(ℤ, Measure.count)` with `A = {0}`. -/
theorem not_furstenberg_multiple_recurrence_of_infinite_measure :
    ∃ (μ : Measure ℤ) (T : ℤ → ℤ) (A : Set ℤ),
      MeasurePreserving T μ μ ∧ MeasurableSet A ∧ 0 < μ A ∧
      (∀ n : ℕ, 0 < n → A ∩ T^[n] ⁻¹' A = ∅) ∧
      ¬ (0 < Filter.liminf (multipleRecurrenceAvg T μ A 2) Filter.atTop) := by
  have hmp : MeasurePreserving (fun x : ℤ ↦ x + 1) Measure.count Measure.count := by
    refine ⟨measurable_of_countable _, Measure.ext fun s _ ↦ ?_⟩
    rw [Measure.map_apply (measurable_of_countable _) MeasurableSet.of_discrete,
      Measure.count_apply MeasurableSet.of_discrete,
      Measure.count_apply MeasurableSet.of_discrete]
    exact congrArg ENat.toENNReal
      (Set.encard_preimage_of_bijective (Equiv.addRight (1 : ℤ)).bijective s)
  have hiter (n : ℕ) (x : ℤ) : (fun y : ℤ ↦ y + 1)^[n] x = x + (n : ℤ) := by
    induction n with | zero => simp | succ m ih => simp [iterate_succ_apply', ih, add_assoc]
  have hdisj (n : ℕ) (hn : 0 < n) :
      ({0} : Set ℤ) ∩ (fun y : ℤ ↦ y + 1)^[n] ⁻¹' {0} = ∅ := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_preimage,
      Set.mem_empty_iff_false, iff_false, not_and]; rintro rfl; rw [hiter]; omega
  exact ⟨Measure.count, (· + 1), {0}, hmp, MeasurableSet.of_discrete, by simp, hdisj,
    not_pos_liminf_two_of_disjoint hdisj⟩

/-- Sharpness counterexample for dropping `MeasurePreserving T μ μ` in
`furstenberg_multiple_recurrence`: `fun _ ↦ 0` on `(ZMod 2, ZMod.uniformMeasure 2)` with `{1}`. -/
theorem not_furstenberg_multiple_recurrence_of_not_measurePreserving :
    ∃ (μ : Measure (ZMod 2)) (T : ZMod 2 → ZMod 2) (A : Set (ZMod 2)),
      IsProbabilityMeasure μ ∧ MeasurableSet A ∧ 0 < μ A ∧
      (∀ n : ℕ, 0 < n → A ∩ T^[n] ⁻¹' A = ∅) ∧
      ¬ (0 < Filter.liminf (multipleRecurrenceAvg T μ A 2) Filter.atTop) := by
  have hdisj (n : ℕ) (hn : 0 < n) :
      ({1} : Set (ZMod 2)) ∩ (fun _ : ZMod 2 ↦ (0 : ZMod 2))^[n] ⁻¹' {1} = ∅ := by
    cases n with
    | zero => omega
    | succ m =>
      ext x; simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_preimage,
        Set.mem_empty_iff_false, iff_false, not_and]
      rw [Function.iterate_succ_apply']; intro _; exact zero_ne_one
  have hpos : 0 < ZMod.uniformMeasure 2 ({1} : Set (ZMod 2)) := by
    rw [ZMod.uniformMeasure_singleton]; exact ENNReal.inv_pos.mpr (by norm_num)
  exact ⟨ZMod.uniformMeasure 2, fun _ ↦ 0, {1}, inferInstance, MeasurableSet.of_discrete, hpos,
    hdisj, not_pos_liminf_two_of_disjoint hdisj⟩
end StandardAxiomsCounterexamples

section FurstenbergCorollaries
variable {X : Type*} [MeasurableSpace X]

/-- Corollary of Furstenberg multiple recurrence: for every $M, k \in \mathbb{N}$, there exists
$n > M$ with $\mu\bigl(\bigcap_{i=0}^{k-1} T^{-i n} A\bigr) > 0$. -/
theorem frequently_pos_measure_iInter_iterate_preimage
    {μ : Measure X} [IsProbabilityMeasure μ] {T : X → X} (hT : MeasurePreserving T μ μ)
    {A : Set X} (hA : MeasurableSet A) (hA_pos : 0 < μ A) (k M : ℕ) :
    ∃ n > M, 0 < μ (⋂ i : Fin k, T^[i.1 * n] ⁻¹' A) :=
  frequently_pos_measure_of_pos_liminf (furstenberg_multiple_recurrence hT hA hA_pos k) M

/-- Corollary of Furstenberg multiple recurrence: for every $k \in \mathbb{N}$, there exists
$n > 0$ with $\mu\bigl(\bigcap_{i=0}^{k-1} T^{-i n} A\bigr) > 0$. -/
theorem exists_pos_measure_iInter_iterate_preimage
    {μ : Measure X} [IsProbabilityMeasure μ] {T : X → X} (hT : MeasurePreserving T μ μ)
    {A : Set X} (hA : MeasurableSet A) (hA_pos : 0 < μ A) (k : ℕ) :
    ∃ n : ℕ, 0 < n ∧ 0 < μ (⋂ i : Fin k, T^[i.1 * n] ⁻¹' A) :=
  frequently_pos_measure_iInter_iterate_preimage hT hA hA_pos k 0
end FurstenbergCorollaries
end MeasureTheory

/-! ### 2. Arithmetic Progressions & standard Lean axioms Furstenberg Correspondence Principle
-/
namespace Set
/-- A subset $A \subseteq \mathbb{N}$ contains a nontrivial $k$-term arithmetic progression
$a, a + d, \dots, a + (k - 1) d$ with step $d > 0$. -/
def HasArithProg (A : Set ℕ) (k : ℕ) : Prop :=
  ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A

/-- Unfolding equation for `Set.HasArithProg`. -/
lemma hasArithProg_def (A : Set ℕ) (k : ℕ) :
    A.HasArithProg k = (∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A) := rfl

/-- Characterization of `Set.HasArithProg A k` by existence of a positive-step $k$-AP in `A`. -/
@[simp, grind =]
lemma hasArithProg_iff (A : Set ℕ) (k : ℕ) :
    A.HasArithProg k ↔ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A := Iff.rfl

/-- Containment of a $k$-term arithmetic progression is monotone under set inclusion. -/
theorem HasArithProg.mono {A B : Set ℕ} {k : ℕ} (hAB : A ⊆ B) (hA : A.HasArithProg k) :
    B.HasArithProg k := by
  obtain ⟨a, d, hd, h⟩ := hA; exact ⟨a, d, hd, fun i hi ↦ hAB (h i hi)⟩

/-- Containment of a $k$-term AP implies containment of an $l$-term AP for every $l \le k$. -/
theorem HasArithProg.anti_length {A : Set ℕ} {k l : ℕ} (hkl : l ≤ k) (hA : A.HasArithProg k) :
    A.HasArithProg l := by
  obtain ⟨a, d, hd, h⟩ := hA; exact ⟨a, d, hd, fun i hi ↦ h i (lt_of_lt_of_le hi hkl)⟩

/-- Every subset of $\mathbb{N}$ vacuously contains a $0$-term arithmetic progression. -/
theorem hasArithProg_zero (A : Set ℕ) : A.HasArithProg 0 :=
  ⟨0, 1, Nat.one_pos, fun _ hi ↦ absurd hi (Nat.not_lt_zero _)⟩

/-- A subset of $\mathbb{N}$ contains a $1$-term arithmetic progression iff it is nonempty. -/
theorem hasArithProg_one_iff (A : Set ℕ) : A.HasArithProg 1 ↔ A.Nonempty := by
  constructor
  · rintro ⟨a, _, _, h⟩; exact ⟨a, by simpa using h 0 Nat.one_pos⟩
  · rintro ⟨a, ha⟩
    exact ⟨a, 1, Nat.one_pos, fun i hi ↦ by obtain rfl : i = 0 := (by omega); simpa using ha⟩

/-- A subset of $\mathbb{N}$ contains a $2$-term arithmetic progression iff it is nontrivial. -/
theorem hasArithProg_two_iff (A : Set ℕ) : A.HasArithProg 2 ↔ A.Nontrivial := by
  constructor
  · rintro ⟨a, d, hd, h⟩
    exact ⟨a, by simpa using h 0 (by omega), a + d, by simpa using h 1 (by omega), by omega⟩
  · rintro ⟨x, hx, y, hy, hxy⟩
    have hlt {u v : ℕ} (hu : u ∈ A) (hv : v ∈ A) (huv : u < v) : A.HasArithProg 2 := by
      refine ⟨u, v - u, by omega, fun i hi ↦ ?_⟩
      rcases Nat.eq_zero_or_pos i with rfl | _
      · simpa using hu
      · rw [show i = 1 by omega]; simpa [Nat.add_sub_of_le huv.le] using hv
    exact (lt_or_gt_of_ne hxy).elim (hlt hx hy) (hlt hy hx)

/-- A subset $A \subseteq \mathbb{N}$ contains a $3$-term AP iff it is not `ThreeAPFree`. -/
theorem hasArithProg_three_iff_not_threeAPFree (A : Set ℕ) :
    A.HasArithProg 3 ↔ ¬ ThreeAPFree A := by
  constructor
  · rintro ⟨a, d, hd, h⟩ hfree
    have heq : a = a + d := hfree (by simpa using h 0 (by omega))
      (by simpa using h 1 (by omega)) (h 2 (by omega)) (by ring)
    omega
  · intro hnot; by_contra hno; apply hnot
    intro x hx y hy z hz hxyz; by_contra hxy; apply hno
    have h3 {u v w : ℕ} (hu : u ∈ A) (hv : v ∈ A) (hw : w ∈ A) (huv : u < v)
        (hsum : u + w = v + v) : A.HasArithProg 3 := by
      refine ⟨u, v - u, by omega, fun i hi ↦ ?_⟩
      interval_cases i
      · simpa using hu
      · rwa [show u + 1 * (v - u) = v by omega]
      · rwa [show u + 2 * (v - u) = w by omega]
    exact (lt_or_gt_of_ne hxy).elim (fun h ↦ h3 hx hy hz h hxyz)
      (fun h ↦ h3 hz hy hx (by omega) (by omega))

/-- Non-vacuity witness for `Set.HasArithProg`. -/
theorem exists_nontrivial_hasArithProg (k : ℕ) : ∃ A : Set ℕ, A.HasArithProg k :=
  ⟨Set.univ, 0, 1, Nat.one_pos, fun _ _ ↦ trivial⟩

/-- Non-tautology witness for `Set.HasArithProg` when $k \ge 2$. -/
theorem exists_nontrivial_not_hasArithProg {k : ℕ} (hk : 2 ≤ k) :
    ∃ A : Set ℕ, A.Nonempty ∧ ¬ A.HasArithProg k :=
  ⟨{0}, Set.singleton_nonempty 0, fun h ↦
    Set.not_nontrivial_singleton ((hasArithProg_two_iff {0}).mp (h.anti_length hk))⟩
end Set

namespace Dynamics

section FurstenbergCorrespondence
open MeasureTheory
private abbrev shiftMap : (ℕ → Bool) → (ℕ → Bool) := fun ω n ↦ ω (n + 1)

private lemma continuous_shiftMap : Continuous shiftMap :=
  continuous_pi fun n ↦ continuous_apply (n + 1)

private lemma iterate_shiftMap (m : ℕ) (ω : ℕ → Bool) :
    shiftMap^[m] ω = fun n ↦ ω (n + m) := by
  induction m generalizing ω with
  | zero => ext n; simp
  | succ m ih => ext n; simp only [Function.iterate_succ_apply, ih, shiftMap, add_assoc]

private noncomputable def clopenIndicatorBCF {C : Set (ℕ → Bool)} (hC : IsClopen C) :
    BoundedContinuousFunction (ℕ → Bool) ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨C.indicator (1 : (ℕ → Bool) → ℝ), continuous_indicator (by rw [hC.frontier_eq]; simp)
      continuous_const.continuousOn⟩
    1 fun x y ↦ by
      rw [Real.dist_eq]; by_cases hx : x ∈ C <;> by_cases hy : y ∈ C <;> simp [hx, hy]

private lemma clopenIndicatorBCF_apply {C : Set (ℕ → Bool)} (hC : IsClopen C) (ω) :
    clopenIndicatorBCF hC ω = C.indicator (1 : (ℕ → Bool) → ℝ) ω := rfl

private lemma integral_clopenIndicatorBCF {C : Set (ℕ → Bool)} (hC : IsClopen C)
    (μ : Measure (ℕ → Bool)) : ∫ ω, clopenIndicatorBCF hC ω ∂μ = μ.real C :=
  integral_indicator_one hC.isOpen.measurableSet

private lemma isClopen_cyl0 : IsClopen {ω : ℕ → Bool | ω 0 = true} :=
  (isClopen_discrete {true}).preimage (continuous_apply 0)

private lemma isClopen_iInter_cyl0 (k d : ℕ) :
    IsClopen (⋂ i : Fin k, shiftMap^[i.1 * d] ⁻¹' {ω : ℕ → Bool | ω 0 = true}) :=
  isClopen_iInter_of_finite fun i ↦ isClopen_cyl0.preimage (continuous_shiftMap.iterate (i.1 * d))

private noncomputable def empiricalMeasure (x₀ : ℕ → Bool) (N : ℕ) :
    Measure (ℕ → Bool) :=
  (N : ℝ≥0∞)⁻¹ • Measure.sum fun i : Fin N ↦ Measure.dirac (shiftMap^[i.1] x₀)

private lemma isProbabilityMeasure_empiricalMeasure (x₀ : ℕ → Bool) {N : ℕ} (hN : 0 < N) :
    IsProbabilityMeasure (empiricalMeasure x₀ N) := ⟨by
  rw [empiricalMeasure, smul_apply, Measure.sum_apply _ MeasurableSet.univ]
  simp only [Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
    tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    smul_eq_mul]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hN.ne') (ENNReal.natCast_ne_top N)⟩

private lemma integral_empiricalMeasure (x₀ : ℕ → Bool) (N : ℕ)
    (f : BoundedContinuousFunction (ℕ → Bool) ℝ) :
    ∫ ω, f ω ∂(empiricalMeasure x₀ N) =
      (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, f (shiftMap^[n] x₀) := by
  let ν : Measure (ℕ → Bool) :=
    Measure.sum fun i : Fin N ↦ Measure.dirac (shiftMap^[i.1] x₀)
  have hfin : IsFiniteMeasure ν := ⟨by
    rw [Measure.sum_apply _ MeasurableSet.univ]
    simp only [Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
      tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    exact ENNReal.natCast_lt_top N⟩
  rw [empiricalMeasure, integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    smul_eq_mul, integral_sum_measure (f.integrable ν), tsum_fintype,
    ← Fin.sum_univ_eq_sum_range]
  exact congrArg _ <| Finset.sum_congr rfl fun i _ ↦
    integral_dirac' f (shiftMap^[i.1] x₀) f.continuous.stronglyMeasurable

private lemma eq_of_mapClusterPt_of_tendsto {α : Type*} {F : Filter α} {u : α → ℝ}
    {x y : ℝ} (hcl : MapClusterPt x F u) (ht : Filter.Tendsto u F (nhds y)) : x = y :=
  eq_of_nhds_neBot (ClusterPt.mono hcl ht)

/-- **Furstenberg Correspondence Principle** (under standard Lean axioms): for every subset $A
\subseteq \mathbb{N}$,
there exists a shift-invariant Borel probability measure $\mu$ on $\mathbb{N} \to \mathrm{Bool}$
such that $\mu(\{\omega \mid \omega(0) = \mathrm{true}\}) = \overline{d}(A)$ and every positive
$k$-fold return measure $\mu\bigl(\bigcap_{i=0}^{k-1} S^{-i d} E\bigr) > 0$ yields an integer
$a \in \mathbb{N}$ with $a + i d \in A$ for all $i < k$. -/
theorem furstenberg_correspondence_principle (A : Set ℕ) :
    ∃ (μ : Measure (ℕ → Bool)), IsProbabilityMeasure μ ∧
      MeasurePreserving (fun ω n ↦ ω (n + 1)) μ μ ∧
      μ.real {ω : ℕ → Bool | ω 0 = true} = upperNaturalDensity A ∧
      ∀ (k d : ℕ),
        0 < μ (⋂ i : Fin k, (fun ω : ℕ → Bool ↦ fun n ↦ ω (n + 1))^[i.1 * d] ⁻¹'
          {ω | ω 0 = true}) →
        ∃ a : ℕ, ∀ i < k, a + i * d ∈ A := by
  classical
  let xA : ℕ → Bool := fun n ↦ decide (n ∈ A)
  obtain ⟨seq, hmono, hpos, hlim⟩ := exists_strictMono_pos_tendsto_upperNaturalDensity A
  let p : ℕ → ProbabilityMeasure (ℕ → Bool) := fun m ↦
    ⟨empiricalMeasure xA (seq m), isProbabilityMeasure_empiricalMeasure xA (hpos m)⟩
  obtain ⟨μP, _, hcl⟩ :=
    isCompact_univ.exists_mapClusterPt (f := Filter.atTop) (u := p) (by simp)
  let μ : Measure (ℕ → Bool) := (μP : Measure (ℕ → Bool))
  have hprob : IsProbabilityMeasure μ := μP.prop
  have hcl_int (f : BoundedContinuousFunction (ℕ → Bool) ℝ) :
      MapClusterPt (∫ ω, f ω ∂μ) Filter.atTop
        (fun m ↦ (seq m : ℝ)⁻¹ * ∑ n ∈ Finset.range (seq m), f (shiftMap^[n] xA)) := by
    have h1 := hcl.continuousAt_comp
      (ProbabilityMeasure.continuous_integral_boundedContinuousFunction f).continuousAt
    have hfun :
        (fun q : ProbabilityMeasure (ℕ → Bool) ↦ ∫ ω, f ω ∂(q : Measure _)) ∘ p =
          fun m ↦ (seq m : ℝ)⁻¹ * ∑ n ∈ Finset.range (seq m), f (shiftMap^[n] xA) := by
      ext m; exact integral_empiricalMeasure xA (seq m) f
    rwa [hfun] at h1
  have hmp : MeasurePreserving shiftMap μ μ := by
    refine ⟨continuous_shiftMap.measurable, ?_⟩
    have _ := Measure.isFiniteMeasure_map μ shiftMap
    refine MeasureTheory.ext_of_forall_integral_eq_of_IsFiniteMeasure fun f ↦ ?_
    rw [integral_map continuous_shiftMap.measurable.aemeasurable
      f.continuous.aestronglyMeasurable]
    let fS : BoundedContinuousFunction (ℕ → Bool) ℝ :=
      f.compContinuous ⟨shiftMap, continuous_shiftMap⟩
    let g : BoundedContinuousFunction (ℕ → Bool) ℝ := fS - f
    have htend_g : Filter.Tendsto
        (fun m ↦ (seq m : ℝ)⁻¹ * ∑ n ∈ Finset.range (seq m), g (shiftMap^[n] xA))
        Filter.atTop (nhds 0) := by
      have htele (m : ℕ) :
          (seq m : ℝ)⁻¹ * ∑ n ∈ Finset.range (seq m), g (shiftMap^[n] xA) =
            (f (shiftMap^[seq m] xA) - f xA) / (seq m : ℝ) := by
        have hterm (n : ℕ) :
            g (shiftMap^[n] xA) = f (shiftMap^[n + 1] xA) - f (shiftMap^[n] xA) := by
          simp [g, fS, Function.iterate_succ_apply']
        simp_rw [hterm]
        rw [Finset.sum_range_sub (fun n ↦ f (shiftMap^[n] xA)) (seq m), Function.iterate_zero,
          id_eq, div_eq_inv_mul]
      simp_rw [htele]
      refine squeeze_zero_norm (fun m ↦ ?_)
        ((tendsto_const_div_atTop_nhds_zero_nat (2 * ‖f‖)).comp hmono.tendsto_atTop)
      have hdenom : |(seq m : ℝ)| = (seq m : ℝ) := abs_of_nonneg (Nat.cast_nonneg (seq m))
      rw [Real.norm_eq_abs, abs_div, hdenom]
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg (seq m))
      calc |f (shiftMap^[seq m] xA) - f xA|
          ≤ |f (shiftMap^[seq m] xA)| + |f xA| := abs_sub _ _
        _ ≤ ‖f‖ + ‖f‖ := add_le_add (f.norm_coe_le_norm _) (f.norm_coe_le_norm _)
        _ = 2 * ‖f‖ := by ring
    have hg0 : ∫ ω, g ω ∂μ = 0 := eq_of_mapClusterPt_of_tendsto (hcl_int g) htend_g
    have hsub : ∫ ω, g ω ∂μ = (∫ ω, fS ω ∂μ) - ∫ ω, f ω ∂μ :=
      integral_sub (fS.integrable μ) (f.integrable μ)
    have hfS : ∫ ω, fS ω ∂μ = ∫ ω, f (shiftMap ω) ∂μ := rfl
    linarith
  have hdens : μ.real {ω : ℕ → Bool | ω 0 = true} = upperNaturalDensity A := by
    let f0 := clopenIndicatorBCF isClopen_cyl0
    have hcl0 := hcl_int f0
    rw [integral_clopenIndicatorBCF isClopen_cyl0] at hcl0
    have hEqSeq :
        (fun m ↦ (seq m : ℝ)⁻¹ * ∑ n ∈ Finset.range (seq m), f0 (shiftMap^[n] xA)) =
          fun m ↦ (prefixCard A (seq m) : ℝ) / (seq m : ℝ) := by
      ext m; rw [prefixCard_eq_card_filter, div_eq_inv_mul]; congr 1
      have hterm (n : ℕ) : f0 (shiftMap^[n] xA) = if n ∈ A then (1 : ℝ) else 0 := by
        simp [f0, clopenIndicatorBCF_apply, Set.indicator, iterate_shiftMap, xA]
      simp_rw [hterm]; simp
    rw [hEqSeq] at hcl0; exact eq_of_mapClusterPt_of_tendsto hcl0 hlim
  refine ⟨μ, hprob, hmp, hdens, fun k d hposC ↦ ?_⟩
  let C : Set (ℕ → Bool) :=
    ⋂ i : Fin k, shiftMap^[i.1 * d] ⁻¹' {ω : ℕ → Bool | ω 0 = true}
  have hC : IsClopen C := isClopen_iInter_cyl0 k d
  let fC := clopenIndicatorBCF hC
  have hclC := hcl_int fC; rw [integral_clopenIndicatorBCF hC] at hclC
  have hreal_pos : 0 < μ.real C := ENNReal.toReal_pos hposC.ne' (measure_ne_top μ C)
  obtain ⟨m, hm_pos⟩ := (hclC.frequently (Ioi_mem_nhds hreal_pos)).exists
  have hsum_pos : 0 < ∑ n ∈ Finset.range (seq m), fC (shiftMap^[n] xA) := by
    have : (0 : ℝ) < (seq m : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr (hpos m)); nlinarith
  have hex : ∃ a ∈ Finset.range (seq m), fC (shiftMap^[a] xA) ≠ 0 := by
    by_contra! hall; linarith [Finset.sum_eq_zero hall]
  obtain ⟨a, _, ha_ne⟩ := hex
  have haC : shiftMap^[a] xA ∈ C := by
    by_contra hnot
    exact ha_ne (by simp [fC, clopenIndicatorBCF_apply, Set.indicator_of_notMem hnot])
  refine ⟨a, fun i hi ↦ ?_⟩
  have hi_mem := Set.mem_iInter.mp haC ⟨i, hi⟩
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, iterate_shiftMap, zero_add, xA,
    decide_eq_true_eq] at hi_mem
  rwa [add_comm] at hi_mem
end FurstenbergCorrespondence

/-! ### 3. Szemerédi's Theorem, Corollaries, Base Cases, and Sharpness Counterexample -/
section SzemerediCorollaries
/-- **Szemerédi's Theorem with arbitrarily large step** (derived from
`MeasureTheory.furstenberg_multiple_recurrence` and `furstenberg_correspondence_principle`). -/
theorem szemeredi_frequently_step {A : Set ℕ} (hA : 0 < upperNaturalDensity A) (k M : ℕ) :
    ∃ a d : ℕ, M < d ∧ ∀ i < k, a + i * d ∈ A := by
  obtain ⟨μ, hprob, hmp, hdens, hret⟩ := furstenberg_correspondence_principle A
  have hE_pos : 0 < μ {ω : ℕ → Bool | ω 0 = true} := by
    by_contra! hle
    rw [MeasureTheory.measureReal_def, le_antisymm hle zero_le, ENNReal.toReal_zero] at hdens
    linarith
  obtain ⟨d, hd, hpos⟩ := MeasureTheory.frequently_pos_measure_iInter_iterate_preimage
    hmp isClopen_cyl0.isOpen.measurableSet hE_pos k M
  obtain ⟨a, ha⟩ := hret k d hpos
  exact ⟨a, d, hd, ha⟩

/-- **Szemerédi's Theorem** (Szemerédi 1975; Furstenberg 1977): every subset
$A \subseteq \mathbb{N}$ of positive upper natural density contains arithmetic progressions of
every finite length $k \in \mathbb{N}$. -/
theorem szemeredi_theorem {A : Set ℕ} (hA : 0 < upperNaturalDensity A) (k : ℕ) :
    ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A :=
  szemeredi_frequently_step hA k 0

/-- **Finitary Szemerédi's Theorem**: for every $k \in \mathbb{N}$ and $\delta > 0$, there exists
$N_0 \in \mathbb{N}$ such that every $A \subseteq \{0, \dots, N - 1\}$ with $N \ge N_0$ and
$|A| \ge \delta N$ contains a nontrivial $k$-term arithmetic progression. -/
theorem szemeredi_finitary (k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ A : Finset ℕ, A ⊆ Finset.range N →
      δ * (N : ℝ) ≤ (A.card : ℝ) →
      ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A := by
  rcases lt_or_ge k 3 with hk3 | hk3
  · interval_cases k
    · exact ⟨0, fun _ _ _ _ _ ↦ ⟨0, 1, Nat.one_pos, fun _ hi ↦ by omega⟩⟩
    · refine ⟨1, fun N hN A _ hcard ↦ ?_⟩
      obtain ⟨a, ha⟩ := Finset.card_pos.mp <|
        Nat.cast_pos.mp (lt_of_lt_of_le (mul_pos hδ (Nat.cast_pos.mpr hN)) hcard)
      exact ⟨a, 1, Nat.one_pos, fun i hi ↦ by rw [Nat.lt_one_iff.mp hi]; simpa using ha⟩
    · obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 / δ)
      refine ⟨N₀, fun N hN A _ hcard ↦ ?_⟩
      have h1 : 2 < δ * (N₀ : ℝ) := (div_lt_iff₀' hδ).mp hN₀
      have h2 : δ * (N₀ : ℝ) ≤ δ * (N : ℝ) :=
        mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hN) hδ.le
      have hcard2 : 1 < A.card := by
        have hgt : ((2 : ℕ) : ℝ) < (A.card : ℝ) := by push_cast; linarith
        exact lt_of_le_of_lt (by norm_num) (Nat.cast_lt.mp hgt)
      obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hcard2
      simpa [Set.hasArithProg_iff] using
        (Set.hasArithProg_two_iff (A : Set ℕ)).mpr ⟨x, hx, y, hy, hxy⟩
  by_contra! hbad
  choose nextN hnextN nextA hnextA_sub hnextA_card hnextA_no using fun M ↦ hbad (M + 1)
  let Nseq : ℕ → ℕ := Nat.rec (nextN 1) (fun _ prev ↦ nextN (3 * prev))
  let Aseq : ℕ → Finset ℕ := fun m ↦ match m with
    | 0 => nextA 1 | m + 1 => nextA (3 * Nseq m)
  have hN_spec (m : ℕ) : 0 < Nseq m ∧ Aseq m ⊆ Finset.range (Nseq m) ∧
      δ * Nat.cast (Nseq m) ≤ ((Aseq m).card : ℝ) ∧
      (∀ a d : ℕ, 0 < d → ∃ i < k, a + i * d ∉ Aseq m) := by
    cases m with
    | zero =>
      have := hnextN 1
      exact ⟨by change 0 < nextN 1; omega, hnextA_sub 1, hnextA_card 1, hnextA_no 1⟩
    | succ m =>
      have := hnextN (3 * Nseq m)
      exact ⟨by change 0 < nextN (3 * Nseq m); omega, hnextA_sub (3 * Nseq m),
        hnextA_card (3 * Nseq m), hnextA_no (3 * Nseq m)⟩
  have hN_step (m : ℕ) : 3 * Nseq m < Nseq (m + 1) := by
    have := hnextN (3 * Nseq m); change 3 * Nseq m < nextN (3 * Nseq m); omega
  have hN_mono : StrictMono Nseq :=
    strictMono_nat_of_lt_succ fun m ↦ by have := hN_step m; omega
  have h3N_lt {i j : ℕ} (hij : i < j) : 3 * Nseq i < Nseq j :=
    lt_of_lt_of_le (hN_step _) (hN_mono.monotone hij)
  let S : Set ℕ := ⋃ m : ℕ, (· + 2 * Nseq m) '' (Aseq m : Set ℕ)
  have hS_dens : 0 < upperNaturalDensity S := by
    have hseq_tend : Filter.Tendsto (fun m ↦ 3 * Nseq m) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_mono (fun m ↦ by omega) hN_mono.tendsto_atTop
    have hlow (m : ℕ) : δ / 3 ≤ (prefixCard S (3 * Nseq m) : ℝ) / Nat.cast (3 * Nseq m) := by
      have hsub : ((· + 2 * Nseq m) '' (Aseq m : Set ℕ)) ⊆ S ∩ Set.Iio (3 * Nseq m) := by
        rintro _ ⟨x, hx, rfl⟩
        have hxlt : x < Nseq m := Finset.mem_range.mp ((hN_spec m).2.1 hx)
        exact ⟨Set.mem_iUnion.mpr ⟨m, x, hx, rfl⟩, by simp only [Set.mem_Iio]; omega⟩
      have hcard_le : (Aseq m).card ≤ prefixCard S (3 * Nseq m) := by
        rw [prefixCard_def, ← Set.ncard_coe_finset,
          ← Set.ncard_image_of_injective _ (add_left_injective (2 * Nseq m))]
        exact Set.ncard_le_ncard hsub ((Set.finite_Iio _).subset Set.inter_subset_right)
      have hcard_real : δ * Nat.cast (Nseq m) ≤ (prefixCard S (3 * Nseq m) : ℝ) :=
        (hN_spec m).2.2.1.trans (Nat.cast_le.mpr hcard_le)
      rw [le_div_iff₀ (Nat.cast_pos.mpr (by have := (hN_spec m).1; omega))]; push_cast; linarith
    have hlim_le : δ / 3 ≤ upperNaturalDensity S :=
      le_upperNaturalDensity_of_le_liminf_subseq hseq_tend <| Filter.le_liminf_of_le
        (isCoboundedUnder_ge_prefixCard_div_comp S _) (Filter.Eventually.of_forall hlow)
    linarith
  obtain ⟨a, d, hd, hAP⟩ := szemeredi_theorem hS_dens k
  have hblock (i : ℕ) (hi : i < k) :
      ∃ m : ℕ, ∃ x ∈ Aseq m, a + i * d = x + 2 * Nseq m := by
    obtain ⟨m, x, hx, heq⟩ := Set.mem_iUnion.mp (hAP i hi); exact ⟨m, x, hx, heq.symm⟩
  have hsame_triple : ∀ {x y z mx my mz : ℕ},
      x ∈ (· + 2 * Nseq mx) '' (Aseq mx : Set ℕ) →
      y ∈ (· + 2 * Nseq my) '' (Aseq my : Set ℕ) →
      z ∈ (· + 2 * Nseq mz) '' (Aseq mz : Set ℕ) →
      x < y → y < z → x + z = 2 * y → mx = my ∧ my = mz := by
    rintro _ _ _ mx my mz ⟨x₀, hx₀, rfl⟩ ⟨y₀, hy₀, rfl⟩ ⟨z₀, hz₀, rfl⟩
    intro hxy hyz hmid; dsimp only at hxy hyz hmid
    have hxlt : x₀ < Nseq mx := Finset.mem_range.mp ((hN_spec mx).2.1 hx₀)
    have hylt : y₀ < Nseq my := Finset.mem_range.mp ((hN_spec my).2.1 hy₀)
    have hzlt : z₀ < Nseq mz := Finset.mem_range.mp ((hN_spec mz).2.1 hz₀)
    have hmx_le_my : mx ≤ my := by by_contra! hgt; have := h3N_lt hgt; omega
    have hmy_le_mz : my ≤ mz := by by_contra! hgt; have := h3N_lt hgt; omega
    have hmy_eq_mz : my = mz := by
      by_contra hne; have := h3N_lt (lt_of_le_of_ne hmy_le_mz hne); omega
    subst hmy_eq_mz
    have hmx_eq_my : mx = my := by
      by_contra hne; have := h3N_lt (lt_of_le_of_ne hmx_le_my hne); omega
    exact ⟨hmx_eq_my, rfl⟩
  obtain ⟨m0, x0, hx0, heq0⟩ := hblock 0 (by omega)
  have hall_m0 : ∀ i < k, ∃ x ∈ Aseq m0, a + i * d = x + 2 * Nseq m0 := by
    intro i; induction i using Nat.strong_induction_on with
    | ind i ih =>
      intro hi; rcases lt_or_ge i 2 with hi2 | hi2
      · interval_cases i
        · exact ⟨x0, hx0, heq0⟩
        · obtain ⟨m1, x1, hx1, heq1⟩ := hblock 1 (by omega)
          obtain ⟨m2, x2, hx2, heq2⟩ := hblock 2 (by omega)
          have h012 : m0 = m1 ∧ m1 = m2 := hsame_triple ⟨x0, hx0, heq0.symm⟩
            ⟨x1, hx1, heq1.symm⟩ ⟨x2, hx2, heq2.symm⟩ (by omega) (by omega) (by ring)
          rw [← h012.1] at hx1 heq1; exact ⟨x1, hx1, heq1⟩
      · obtain ⟨xp2, hxp2, heqp2⟩ := ih (i - 2) (by omega) (by omega)
        obtain ⟨xp1, hxp1, heqp1⟩ := ih (i - 1) (by omega) (by omega)
        obtain ⟨mi, xi, hxi, heqi⟩ := hblock i hi
        have heq_m : m0 = m0 ∧ m0 = mi := hsame_triple ⟨xp2, hxp2, heqp2.symm⟩
          ⟨xp1, hxp1, heqp1.symm⟩ ⟨xi, hxi, heqi.symm⟩
          (Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right (show i - 2 < i - 1 by omega) hd) a)
          (Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right (show i - 1 < i by omega) hd) a)
          (by have h1 : i - 2 + i = 2 * (i - 1) := by omega
              have : (i - 2) * d + i * d = 2 * ((i - 1) * d) := by rw [← add_mul, h1, mul_assoc]
              omega)
        rw [← heq_m.2] at hxi heqi; exact ⟨xi, hxi, heqi⟩
  obtain ⟨i, hik, hnot⟩ := (hN_spec m0).2.2.2 x0 d hd
  obtain ⟨xi, hxi, heqi⟩ := hall_m0 i hik
  have ha0 : a = x0 + 2 * Nseq m0 := by simpa using heq0
  have hxi_eq : xi = x0 + i * d := by omega
  rw [hxi_eq] at hxi; exact hnot hxi

/-- **van der Waerden's Theorem** (derived from `szemeredi_theorem`): every finite $r$-coloring
($r \ge 1$) of $\mathbb{N}$ contains a monochromatic arithmetic progression of every length
$k \in \mathbb{N}$. -/
theorem van_der_waerden (r k : ℕ) (hr : 1 ≤ r) (c : ℕ → Fin r) :
    ∃ (col : Fin r) (a d : ℕ), 0 < d ∧ ∀ i < k, c (a + i * d) = col := by
  have hchoice (N : ℕ) (hN : 1 ≤ N) :
      ∃ j : Fin r,
        (1 : ℝ) / (r : ℝ) ≤ (prefixCard {n : ℕ | c n = j} N : ℝ) / (N : ℝ) := by
    by_contra! hall
    have hsum_lt : ∑ j : Fin r, (prefixCard {n : ℕ | c n = j} N : ℝ) / (N : ℝ) < 1 := calc
      _ < ∑ _j : Fin r, (1 : ℝ) / (r : ℝ) := Finset.sum_lt_sum_of_nonempty
            (Finset.univ_nonempty_iff.mpr ⟨⟨0, hr⟩⟩) fun j _ ↦ hall j
      _ = 1 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, one_div]
        exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega))
    have huniv : Set.univ = ⋃ j ∈ (Finset.univ : Finset (Fin r)), {n : ℕ | c n = j} := by
      ext n; simp
    have hcard_le : N ≤ ∑ j : Fin r, prefixCard {n : ℕ | c n = j} N := by
      calc N = prefixCard Set.univ N := (prefixCard_univ N).symm
        _ = prefixCard (⋃ j ∈ (Finset.univ : Finset (Fin r)), {n : ℕ | c n = j}) N := by
            rw [huniv]
        _ ≤ ∑ j : Fin r, prefixCard {n : ℕ | c n = j} N := prefixCard_biUnion_le univ _ N
    have hsum_ge : 1 ≤ ∑ j : Fin r, (prefixCard {n : ℕ | c n = j} N : ℝ) / (N : ℝ) := by
      rw [← Finset.sum_div, one_le_div (Nat.cast_pos.mpr hN)]; exact_mod_cast hcard_le
    linarith
  have hfreq_exists : ∃ col : Fin r, ∃ᶠ N : ℕ in Filter.atTop,
      (1 : ℝ) / (r : ℝ) ≤ (prefixCard {n : ℕ | c n = col} N : ℝ) / (N : ℝ) := by
    by_contra! hall
    have hev : ∀ᶠ N : ℕ in Filter.atTop, ∀ j : Fin r,
        (prefixCard {n : ℕ | c n = j} N : ℝ) / (N : ℝ) < (1 : ℝ) / (r : ℝ) :=
      Filter.eventually_all.mpr fun j ↦ by simpa only [Filter.not_frequently, not_le] using hall j
    obtain ⟨N, hN1, hNlt⟩ := ((Filter.eventually_ge_atTop 1).and hev).exists
    obtain ⟨j, hj⟩ := hchoice N hN1; linarith [hNlt j]
  obtain ⟨col, hfreq⟩ := hfreq_exists
  have hdens_ge : (1 : ℝ) / (r : ℝ) ≤ upperNaturalDensity {n : ℕ | c n = col} := by
    rw [upperNaturalDensity_eq_limsup_prefixCard]
    exact Filter.le_limsup_of_frequently_le hfreq (isBoundedUnder_prefixCard_div _)
  obtain ⟨a, d, hd, hAP⟩ := szemeredi_theorem (lt_of_lt_of_le (by positivity) hdens_ge) k
  exact ⟨col, a, d, hd, hAP⟩
end SzemerediCorollaries

section StandardAxiomsSzemerediBaseCases
/-- Base case (under standard Lean axioms) $k = 1$ of Szemerédi's theorem. -/
theorem szemeredi_theorem_one {A : Set ℕ} (hA : 0 < upperNaturalDensity A) :
    ∃ a d : ℕ, 0 < d ∧ ∀ i < 1, a + i * d ∈ A :=
  (Set.hasArithProg_one_iff A).mpr (infinite_of_upperNaturalDensity_pos hA).nonempty

/-- Base case (under standard Lean axioms) $k = 2$ of Szemerédi's theorem. -/
theorem szemeredi_theorem_two {A : Set ℕ} (hA : 0 < upperNaturalDensity A) :
    ∃ a d : ℕ, 0 < d ∧ ∀ i < 2, a + i * d ∈ A :=
  (Set.hasArithProg_two_iff A).mpr (infinite_of_upperNaturalDensity_pos hA).nontrivial

/-- Base case (under standard Lean axioms) $k = 3$ of Szemerédi's theorem (**Roth's theorem** for
positive upper
natural density), proved unconditionally from Mathlib's `roth_3ap_theorem_nat`. -/
theorem szemeredi_theorem_three {A : Set ℕ} (hA : 0 < upperNaturalDensity A) :
    ∃ a d : ℕ, 0 < d ∧ ∀ i < 3, a + i * d ∈ A := by
  classical
  let ε : ℝ := upperNaturalDensity A / 2
  obtain ⟨seq, hmono, hpos, hlim⟩ := exists_strictMono_pos_tendsto_upperNaturalDensity A
  have hev1 : ∀ᶠ m : ℕ in Filter.atTop, cornersTheoremBound (ε / 3) ≤ seq m :=
    hmono.tendsto_atTop.eventually (Filter.eventually_ge_atTop _)
  have hev2 : ∀ᶠ m : ℕ in Filter.atTop, ε < (prefixCard A (seq m) : ℝ) / (seq m : ℝ) :=
    hlim.eventually (lt_mem_nhds (half_lt_self hA))
  obtain ⟨m, hm1, hm2⟩ := (hev1.and hev2).exists
  let F : Finset ℕ := (Finset.range (seq m)).filter (· ∈ A)
  have hcard : ε * (seq m : ℝ) ≤ (F.card : ℝ) := by
    rw [← prefixCard_eq_card_filter A (seq m)]
    exact ((lt_div_iff₀ (Nat.cast_pos.mpr (hpos m))).mp hm2).le
  have hnotA : ¬ ThreeAPFree A := fun hfree ↦
    roth_3ap_theorem_nat ε (half_pos hA) hm1 F (Finset.filter_subset _ _) hcard
      (hfree.mono fun x hx ↦ (Finset.mem_filter.mp hx).2)
  exact (Set.hasArithProg_three_iff_not_threeAPFree A).mpr hnotA
end StandardAxiomsSzemerediBaseCases

section PowTwoSharpness
/-- The set $\{2^n \mid n \in \mathbb{N}\}$ of powers of $2$, witnessing sharpness of the positive
upper density hypothesis in Szemerédi's theorem. -/
def powTwoSet : Set ℕ := Set.range (fun n : ℕ ↦ 2 ^ n)

/-- Unfolding equation for `powTwoSet`. -/
lemma powTwoSet_def : powTwoSet = Set.range (fun n : ℕ ↦ 2 ^ n) := rfl

/-- Membership in `Dynamics.powTwoSet` means being a power of $2$. -/
@[simp, grind =]
lemma mem_powTwoSet_iff (m : ℕ) : m ∈ powTwoSet ↔ ∃ n : ℕ, 2 ^ n = m := Iff.rfl

/-- The set $\{2^n \mid n \in \mathbb{N}\}$ is infinite. -/
theorem infinite_powTwoSet : powTwoSet.Infinite :=
  Set.infinite_range_of_injective (Nat.pow_right_injective (by norm_num))

private lemma pow_two_sum_ne_pow_two_of_lt {i l k : ℕ} (hilt : i < l)
    (h : 2 ^ i + 2 ^ l = 2 ^ k) : False := by
  have hlt : i < k := by
    by_contra! hge
    have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hge
    have : 0 < 2 ^ l := by positivity
    omega
  have hfactor : 2 ^ i * (1 + 2 ^ (l - i)) = 2 ^ i * 2 ^ (k - i) := by
    rw [mul_add, mul_one, ← pow_add, ← pow_add, Nat.add_sub_of_le hilt.le,
      Nat.add_sub_of_le hlt.le, h]
  have hcancel : 1 + 2 ^ (l - i) = 2 ^ (k - i) := Nat.eq_of_mul_eq_mul_left (by positivity) hfactor
  have : 2 ∣ 2 ^ (l - i) := dvd_pow_self 2 (by omega)
  have : 2 ∣ 2 ^ (k - i) := dvd_pow_self 2 (by omega)
  omega

/-- The set $\{2^n \mid n \in \mathbb{N}\}$ contains no nontrivial $3$-term AP. -/
theorem threeAPFree_powTwoSet : ThreeAPFree powTwoSet := by
  rintro a ⟨i, rfl⟩ b ⟨j, rfl⟩ c ⟨l, rfl⟩ h; dsimp only at h ⊢
  have h2 : 2 ^ i + 2 ^ l = 2 ^ (j + 1) := by rw [pow_succ]; omega
  rcases lt_trichotomy i l with hilt | rfl | hlti
  · exact (pow_two_sum_ne_pow_two_of_lt hilt h2).elim
  · omega
  · exact (pow_two_sum_ne_pow_two_of_lt hlti (by rw [add_comm]; exact h2)).elim

/-- For every $k \ge 3$, $\{2^n \mid n \in \mathbb{N}\}$ contains no $k$-term AP. -/
theorem not_hasArithProg_powTwoSet {k : ℕ} (hk : 3 ≤ k) :
    ¬ powTwoSet.HasArithProg k := fun h ↦
  (Set.hasArithProg_three_iff_not_threeAPFree powTwoSet).mp (h.anti_length hk) threeAPFree_powTwoSet

private lemma sq_add_one_le_four_mul_pow_two (m : ℕ) : (m + 1) ^ 2 ≤ 4 * 2 ^ m := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rcases lt_or_ge m 3 with hm | hm
    · interval_cases m <;> norm_num
    · rw [pow_succ 2 m]; nlinarith

/-- The set $\{2^n \mid n \in \mathbb{N}\}$ has upper natural density $0$. -/
theorem upperNaturalDensity_powTwoSet : upperNaturalDensity powTwoSet = 0 := by
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (upperNaturalDensity_nonneg _)
  rw [zero_add]; obtain ⟨N₀, hN₀⟩ := exists_nat_gt (4 / ε ^ 2)
  refine upperNaturalDensity_le_of_eventually_le_const
    ((Filter.eventually_ge_atTop (max N₀ 1)).mono fun n hn ↦ ?_)
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hn0 : N₀ ≤ n := le_trans (le_max_left _ _) hn
  let img : Finset ℕ := (Finset.range (Nat.log 2 n + 1)).image (fun m : ℕ ↦ 2 ^ m)
  have hsub : powTwoSet ∩ Set.Iio n ⊆ (img : Set ℕ) := by
    rintro _ ⟨⟨m, rfl⟩, hlt⟩; rw [Finset.mem_coe, Finset.mem_image]
    exact ⟨m, Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Nat.le_log_of_pow_le (by norm_num) hlt.le)), rfl⟩
  have hcard : prefixCard powTwoSet n ≤ Nat.log 2 n + 1 := by
    rw [prefixCard_def]
    calc (powTwoSet ∩ Set.Iio n).ncard
        ≤ (img : Set ℕ).ncard := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
      _ = img.card := Set.ncard_coe_finset _
      _ ≤ (Finset.range (Nat.log 2 n + 1)).card := Finset.card_image_le
      _ = Nat.log 2 n + 1 := Finset.card_range _
  have hsq_nat : (prefixCard powTwoSet n) ^ 2 ≤ 4 * n :=
    (Nat.pow_le_pow_left hcard 2).trans <| (sq_add_one_le_four_mul_pow_two _).trans <|
      Nat.mul_le_mul_left 4 (Nat.pow_log_le_self 2 (by omega))
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hsq_real : ((prefixCard powTwoSet n : ℝ) / (n : ℝ)) ^ 2 ≤ ε ^ 2 := by
    rw [div_pow]
    have h1 : (prefixCard powTwoSet n : ℝ) ^ 2 ≤ 4 * (n : ℝ) := by exact_mod_cast hsq_nat
    have h4 : 4 < ε ^ 2 * (N₀ : ℝ) := (div_lt_iff₀' (sq_pos_of_pos hε)).mp hN₀
    have h5 : ε ^ 2 * (N₀ : ℝ) ≤ ε ^ 2 * (n : ℝ) :=
      mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hn0) (sq_nonneg ε)
    have h2 : 4 / (n : ℝ) ≤ ε ^ 2 := (div_le_iff₀ hnpos).mpr (by linarith)
    calc (prefixCard powTwoSet n : ℝ) ^ 2 / (n : ℝ) ^ 2
        ≤ (4 * (n : ℝ)) / (n : ℝ) ^ 2 := div_le_div_of_nonneg_right h1 (sq_nonneg _)
      _ = 4 / (n : ℝ) := by field_simp
      _ ≤ ε ^ 2 := h2
  nlinarith [prefixCard_div_nonneg powTwoSet n]

/-- Combined sharpness witness for Szemerédi's theorem: an infinite zero-density subset of
$\mathbb{N}$ containing no $k$-term AP for any $k \ge 3$. -/
theorem exists_infinite_zero_density_no_three_ap :
    ∃ A : Set ℕ, A.Infinite ∧ upperNaturalDensity A = 0 ∧
      ∀ k ≥ 3, ¬ A.HasArithProg k :=
  ⟨powTwoSet, infinite_powTwoSet, upperNaturalDensity_powTwoSet,
    fun _ hk ↦ not_hasArithProg_powTwoSet hk⟩
end PowTwoSharpness
end Dynamics
end
