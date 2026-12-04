module

public import PaperLib.Combinatorics.HypergraphRegularity.LoebApproximation
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Conditional Independence in Loeb Product Spaces

This module proves the **Conditional Independence Theorem** (`integral_mul_prod_eq_condExp`) in
Loeb product spaces: for any coordinate set `e`, bounded `coordSigma e`-measurable `f`, and
finitely many bounded `coordSigma (S i)`-measurable functions `g i` with `¬ (e ⊆ S i)`, replacing
`f` by its conditional expectation `μ[f | lowerSigma e]` preserves `∫ f * ∏ g i dμ`.

## Main declarations

* `HypergraphRegularity.Loeb.unitCondExp`: `[0, 1]`-clamped version of
  `(loebMeasure hN)[f | lowerSigma e]`.
* `HypergraphRegularity.Loeb.integral_mul_prod_eq_condExp`: conditional independence under the
  Loeb measure.
-/

open Set Finset Filter MeasureTheory
open scoped ENNReal Topology

namespace HypergraphRegularity.Loeb

/-! ### Section 1: Clamped Conditional Expectation and Algebraic Helpers -/

public section

/-- Every trim of a probability measure to a sub-$\sigma$-algebra is a finite measure. -/
theorem isFiniteMeasure_trim_loeb {k : ℕ} {N : ℕ → ℕ} (hN : ∀ n, 0 < N n)
    {m : MeasurableSpace (UltraSpace k N)} (hm : m ≤ instMeasurableSpaceUltraSpace) :
    @IsFiniteMeasure (UltraSpace k N) m ((loebMeasure hN).trim hm) := by
  constructor
  rw [trim_measurableSet_eq hm MeasurableSet.univ]
  exact measure_lt_top _ _

/-- The `[0, 1]`-clamped conditional expectation of `f` given `lowerSigma e`. -/
noncomputable def unitCondExp {k : ℕ} {N : ℕ → ℕ} (hN : ∀ n, 0 < N n)
    (e : Finset (Fin k)) (f : UltraSpace k N → ℝ) (x : UltraSpace k N) : ℝ :=
  max 0 (min 1 (((loebMeasure hN)[f | lowerSigma e]) x))

theorem unitCondExp_mem_Icc {k : ℕ} {N : ℕ → ℕ} (hN : ∀ n, 0 < N n)
    (e : Finset (Fin k)) (f : UltraSpace k N → ℝ) (x : UltraSpace k N) :
    unitCondExp hN e f x ∈ Set.Icc (0 : ℝ) 1 := by
  unfold unitCondExp
  exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem measurable_unitCondExp {k : ℕ} {N : ℕ → ℕ} (hN : ∀ n, 0 < N n)
    (e : Finset (Fin k)) (f : UltraSpace k N → ℝ) :
    Measurable[lowerSigma e] (unitCondExp hN e f) := by
  have h1 : Measurable[lowerSigma e] ((loebMeasure hN)[f | lowerSigma e]) :=
    (stronglyMeasurable_condExp (μ := loebMeasure hN) (m := lowerSigma e) (f := f)).measurable
  exact measurable_const.max (measurable_const.min h1)

theorem unitCondExp_ae_eq_condExp {k : ℕ} {N : ℕ → ℕ} (hN : ∀ n, 0 < N n)
    (e : Finset (Fin k)) {f : UltraSpace k N → ℝ} (hf : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) :
    unitCondExp hN e f =ᵐ[loebMeasure hN] (loebMeasure hN)[f | lowerSigma e] := by
  have h0 : 0 ≤ᵐ[loebMeasure hN] (loebMeasure hN)[f | lowerSigma e] :=
    condExp_nonneg (Eventually.of_forall fun x ↦ (hf x).1)
  have h1 : ∀ᵐ x ∂(loebMeasure hN), ((loebMeasure hN)[f | lowerSigma e]) x ≤ 1 :=
    condExp_le_nonneg_const zero_le_one (Eventually.of_forall fun x ↦ (hf x).2)
  filter_upwards [h0, h1] with x hx0 hx1
  simp only [Pi.zero_apply] at hx0
  unfold unitCondExp
  rw [min_eq_right hx1, max_eq_right hx0]

theorem setIntegral_unitCondExp {k : ℕ} {N : ℕ → ℕ} (hN : ∀ n, 0 < N n)
    (e : Finset (Fin k)) {f : UltraSpace k N → ℝ}
    (hf_int : Integrable f (loebMeasure hN)) (hf_mem : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1)
    {U : Set (UltraSpace k N)} (hU : MeasurableSet[lowerSigma e] U) :
    ∫ x in U, unitCondExp hN e f x ∂(loebMeasure hN) = ∫ x in U, f x ∂(loebMeasure hN) := by
  have _ : IsFiniteMeasure ((loebMeasure hN).trim (lowerSigma_le_ambient e)) :=
    isFiniteMeasure_trim_loeb hN (lowerSigma_le_ambient e)
  rw [setIntegral_congr_ae (lowerSigma_le_ambient e U hU)
    ((unitCondExp_ae_eq_condExp hN e hf_mem).mono fun _ hx _ ↦ hx)]
  exact setIntegral_condExp (lowerSigma_le_ambient e) hf_int hU

/-- Product telescoping inequality for numbers in `[-1, 1]`. -/
theorem abs_prod_sub_prod_le {ι : Type*} (I : Finset ι) (a b : ι → ℝ)
    (ha : ∀ i ∈ I, |a i| ≤ 1) (hb : ∀ i ∈ I, |b i| ≤ 1) :
    |∏ i ∈ I, a i - ∏ i ∈ I, b i| ≤ ∑ i ∈ I, |a i - b i| := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.prod_insert hx, Finset.sum_insert hx]
    have hsplit : a x * ∏ i ∈ s, a i - b x * ∏ i ∈ s, b i =
        (a x - b x) * ∏ i ∈ s, a i + b x * (∏ i ∈ s, a i - ∏ i ∈ s, b i) := by ring
    rw [hsplit]
    have hpa : |∏ i ∈ s, a i| ≤ 1 := by
      rw [Finset.abs_prod]
      exact Finset.prod_le_one₀ (fun i _ ↦ abs_nonneg _)
        (fun i hi ↦ ha i (Finset.mem_insert_of_mem hi))
    have hbx : |b x| ≤ 1 := hb x (Finset.mem_insert_self x s)
    have hih : |∏ i ∈ s, a i - ∏ i ∈ s, b i| ≤ ∑ i ∈ s, |a i - b i| :=
      ih (fun i hi ↦ ha i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hb i (Finset.mem_insert_of_mem hi))
    calc |(a x - b x) * ∏ i ∈ s, a i + b x * (∏ i ∈ s, a i - ∏ i ∈ s, b i)|
        ≤ |(a x - b x) * ∏ i ∈ s, a i| + |b x * (∏ i ∈ s, a i - ∏ i ∈ s, b i)| := abs_add_le _ _
      _ = |a x - b x| * |∏ i ∈ s, a i| + |b x| * |∏ i ∈ s, a i - ∏ i ∈ s, b i| := by
          rw [abs_mul, abs_mul]
      _ ≤ |a x - b x| * 1 + 1 * ∑ i ∈ s, |a i - b i| :=
          add_le_add (mul_le_mul_of_nonneg_left hpa (abs_nonneg _))
            (mul_le_mul hbx hih (abs_nonneg _) zero_le_one)
      _ = |a x - b x| + ∑ i ∈ s, |a i - b i| := by ring

end

/-! ### Section 2: Conditional Independence Theorem -/

public section

/-- Finite maximizing-slice lemma: averaging an `e`-dependent function over an intersection of
`S i`-dependent sets is bounded in absolute value by averaging over an intersection of
`(S i ∩ e)`-dependent sets. -/
lemma fin_max_slice_abs_le {k n : ℕ} (hn : 0 < n) (e : Finset (Fin k))
    {ι : Type*} (S : ι → Finset (Fin k))
    (A : ι → Set (Fin k → Fin n)) (hA : ∀ i, IsDep (S i) (A i))
    (h : (Fin k → Fin n) → ℝ)
    (hh : ∀ x y, (∀ j ∈ e, x j = y j) → h x = h y) :
    ∃ U : ι → Set (Fin k → Fin n),
      (∀ i, IsDep (S i ∩ e) (U i)) ∧
      |∑ x : Fin k → Fin n, h x * (⋂ i, A i).indicator (fun _ ↦ (1 : ℝ)) x| ≤
        |∑ x : Fin k → Fin n, h x * (⋂ i, U i).indicator (fun _ ↦ (1 : ℝ)) x| := by
  classical
  let R : Finset (Fin k) := Finset.univ \ e
  let eSplit : (Fin k → Fin n) ≃ (e → Fin n) × (R → Fin n) :=
    { toFun := fun x ↦ (fun j ↦ x j.1, fun j ↦ x j.1)
      invFun := fun ⟨y, z⟩ j ↦
        if hj : j ∈ e then y ⟨j, hj⟩
        else z ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩⟩
      left_inv := fun x ↦ by
        funext j
        by_cases hj : j ∈ e <;> simp [hj]
      right_inv := fun ⟨y, z⟩ ↦ by
        refine Prod.ext ?_ ?_
        · funext ⟨j, hj⟩; simp [hj]
        · funext ⟨j, hj⟩
          have hnot : j ∉ e := (Finset.mem_sdiff.mp hj).2
          simp [hnot] }
  let Φ : (R → Fin n) → ℝ := fun z ↦
    ∑ y : e → Fin n, h (eSplit.symm (y, z)) *
      (⋂ i, A i).indicator (fun _ ↦ (1 : ℝ)) (eSplit.symm (y, z))
  have hneR : (Finset.univ : Finset (R → Fin n)).Nonempty :=
    ⟨fun _ ↦ ⟨0, hn⟩, Finset.mem_univ _⟩
  obtain ⟨z₀, _, hz₀⟩ := Finset.exists_max_image (Finset.univ : Finset (R → Fin n))
    (fun z ↦ |Φ z|) hneR
  let U : ι → Set (Fin k → Fin n) := fun i ↦ {x | eSplit.symm ((eSplit x).1, z₀) ∈ A i}
  refine ⟨U, ?_, ?_⟩
  · intro i x x' hxx'
    apply hA i
    intro j hjS
    by_cases hje : j ∈ e
    · simp only [eSplit, Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk, hje, ↓reduceDIte]
      exact hxx' j (Finset.mem_inter.mpr ⟨hjS, hje⟩)
    · simp only [eSplit, Equiv.coe_fn_symm_mk, hje, ↓reduceDIte]
  · have hlhs : ∑ x : Fin k → Fin n, h x * (⋂ i, A i).indicator (fun _ ↦ (1 : ℝ)) x =
        ∑ z : R → Fin n, Φ z := by
      rw [← Equiv.sum_comp eSplit.symm]
      rw [Fintype.sum_prod_type_right]
    have hrhs : ∑ x : Fin k → Fin n, h x * (⋂ i, U i).indicator (fun _ ↦ (1 : ℝ)) x =
        (Fintype.card (R → Fin n) : ℝ) * Φ z₀ := by
      rw [← Equiv.sum_comp eSplit.symm, Fintype.sum_prod_type_right]
      have hconst : ∀ z : R → Fin n,
          (∑ y : e → Fin n, h (eSplit.symm (y, z)) *
            (⋂ i, U i).indicator (fun _ ↦ (1 : ℝ)) (eSplit.symm (y, z))) = Φ z₀ := by
        intro z
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        have hh_eq : h (eSplit.symm (y, z)) = h (eSplit.symm (y, z₀)) := by
          apply hh
          intro j hj
          simp [eSplit, hj]
        have hmem_iff : eSplit.symm (y, z) ∈ ⋂ i, U i ↔ eSplit.symm (y, z₀) ∈ ⋂ i, A i := by
          simp only [Set.mem_iInter, U, Set.mem_ofPred_eq]
          have h1 : (eSplit (eSplit.symm (y, z))).1 = y := by simp
          rw [h1]
        rw [hh_eq]
        by_cases hm : eSplit.symm (y, z₀) ∈ ⋂ i, A i
        · simp [hmem_iff.mpr hm, hm]
        · simp [mt hmem_iff.mp hm, hm]
      simp_rw [hconst]
      simp [Finset.sum_const, nsmul_eq_mul]
    rw [hlhs, hrhs, abs_mul,
      abs_of_nonneg (a := (Fintype.card (R → Fin n) : ℝ)) (Nat.cast_nonneg _)]
    calc |∑ z : R → Fin n, Φ z|
        ≤ ∑ z : R → Fin n, |Φ z| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _z : R → Fin n, |Φ z₀| := Finset.sum_le_sum fun z _ ↦ hz₀ z (Finset.mem_univ z)
      _ = (Fintype.card (R → Fin n) : ℝ) * |Φ z₀| := by simp [Finset.sum_const, nsmul_eq_mul]

/-- Orthogonal vanishing against intersections of internal sets not containing `e`. -/
lemma setIntegral_eq_zero_of_ortho_lowerSigma {k : ℕ} {N : ℕ → ℕ} (hN : ∀ n, 0 < N n)
    {e : Finset (Fin k)} {h : UltraSpace k N → ℝ} {B : ℝ} (hB : 0 < B)
    (hh_meas : Measurable[coordSigma e] h) (hh_bdd : ∀ x, |h x| ≤ B)
    (hh_ortho : ∀ U, MeasurableSet[lowerSigma e] U → ∫ x in U, h x ∂(loebMeasure hN) = 0)
    {ι : Type*} [Finite ι] {S : ι → Finset (Fin k)} (hS : ∀ i, ¬ (e ⊆ S i))
    {A : ι → Set (UltraSpace k N)} (hA : ∀ i, A i ∈ internalAlgebra (S i)) :
    ∫ x in ⋂ i, A i, h x ∂(loebMeasure hN) = 0 := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  let μ : Measure (UltraSpace k N) := loebMeasure hN
  have hh_m : Measurable h := hh_meas.mono (coordSigma_le_ambient e) le_rfl
  have hh_int : Integrable h μ :=
    Integrable.of_bound hh_m.aestronglyMeasurable B (Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs]; exact hh_bdd x)
  have hA_meas : MeasurableSet (⋂ i, A i) :=
    MeasurableSet.iInter fun i ↦ measurableSet_of_mem_internalAlgebra (hA i)
  choose Aseq hAseq_dep hAseq_eq using hA
  have hA_inter_eq : (⋂ i, A i) = internalSet (fun n ↦ ⋂ i, Aseq i n) := by
    have h1 : (⋂ i, A i) = ⋂ i ∈ (Finset.univ : Finset ι), internalSet (Aseq i) := by
      ext x; simp [hAseq_eq]
    rw [h1, internalSet_biInter]
    congr 1; funext n; ext y; simp
  have hle : ∀ δ > 0, |∫ x in ⋂ i, A i, h x ∂μ| ≤ δ := by
    intro δ hδ
    obtain ⟨L, c, H, hH_mem, hH_bdd, hH_lt⟩ :=
      exists_internalSimple_l1_lt hN hB hh_meas hh_bdd (η := δ / 2) (by positivity)
    choose Hseq hHseq_dep hHseq_eq using hH_mem
    let hSmp : UltraSpace k N → ℝ :=
      fun x ↦ ∑ l : Fin L, c l * (H l).indicator (fun _ ↦ (1 : ℝ)) x
    have hH_m : ∀ l, MeasurableSet (H l) := fun l ↦
      measurableSet_of_mem_internalAlgebra ⟨Hseq l, hHseq_dep l, hHseq_eq l⟩
    have hhSmp_m : Measurable hSmp := Finset.measurable_sum _ fun l _ ↦
      measurable_const.mul (measurable_const.indicator (hH_m l))
    have hhSmp_int : Integrable hSmp μ :=
      Integrable.of_bound hhSmp_m.aestronglyMeasurable B (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs]; exact hH_bdd x)
    let hFin : ∀ n, (Fin k → Fin (N n)) → ℝ :=
      fun n y ↦ ∑ l : Fin L, c l * (Hseq l n).indicator (fun _ ↦ (1 : ℝ)) y
    have hhFin_dep : ∀ n x y, (∀ j ∈ e, x j = y j) → hFin n x = hFin n y := by
      intro n x y hxy
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      have hiff := hHseq_dep l n x y hxy
      by_cases hx : x ∈ Hseq l n
      · simp [hx, hiff.mp hx]
      · simp [hx, mt hiff.mpr hx]
    have hslice : ∀ n, ∃ U : ι → Set (Fin k → Fin (N n)),
        (∀ i, IsDep (S i ∩ e) (U i)) ∧
        |∑ y : Fin k → Fin (N n),
            hFin n y * (⋂ i, Aseq i n).indicator (fun _ ↦ (1 : ℝ)) y| ≤
          |∑ y : Fin k → Fin (N n),
            hFin n y * (⋂ i, U i).indicator (fun _ ↦ (1 : ℝ)) y| := fun n ↦
      fin_max_slice_abs_le (hN n) e S (fun i ↦ Aseq i n) (fun i ↦ hAseq_dep i n)
        (hFin n) (hhFin_dep n)
    choose Useq hUseq_dep hUseq_le using hslice
    let U : Set (UltraSpace k N) := ⋂ i, internalSet (fun n ↦ Useq n i)
    have hU_lower : MeasurableSet[lowerSigma e] U := by
      refine MeasurableSet.iInter fun i ↦ ?_
      have hss : S i ∩ e ⊂ e :=
        Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_right, fun heq ↦
          hS i (heq ▸ Finset.inter_subset_left)⟩
      exact coordSigma_le_lowerSigma hss _
        (measurableSet_coordSigma_of_mem_internalAlgebra
          ⟨fun n ↦ Useq n i, fun n ↦ hUseq_dep n i, rfl⟩)
    have hU_eq : U = internalSet (fun n ↦ ⋂ i, Useq n i) := by
      have h1 : U = ⋂ i ∈ (Finset.univ : Finset ι), internalSet (fun n ↦ Useq n i) := by
        ext x; simp [U]
      rw [h1, internalSet_biInter]
      congr 1; funext n; ext y; simp
    have hsetInt_simple : ∀ (Bseq : ∀ n, Set (Fin k → Fin (N n))),
        ∫ x in internalSet Bseq, hSmp x ∂μ =
          limUnder (ultraFilter : Filter ℕ) (fun n ↦
            ((1 : ℝ) / ((N n : ℝ) ^ k)) *
              ∑ y : Fin k → Fin (N n), hFin n y * (Bseq n).indicator (fun _ ↦ (1 : ℝ)) y) := by
      intro Bseq
      have hB_m : MeasurableSet (internalSet Bseq) :=
        measurableSet_of_mem_internalAlgebra (mem_internalAlgebra_univ Bseq)
      have hLHS : ∫ x in internalSet Bseq, hSmp x ∂μ =
          ∑ l : Fin L, c l * (μ (internalSet Bseq ∩ H l)).toReal := by
        simp only [hSmp]
        rw [integral_finsetSum Finset.univ fun l _ ↦
          (((integrable_const (1 : ℝ)).indicator (hH_m l)).const_mul _).integrableOn]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [integral_const_mul, ← integral_indicator hB_m, Set.indicator_indicator,
          integral_indicator_const (1 : ℝ) (hB_m.inter (hH_m l)), smul_eq_mul, mul_one,
          Measure.real_def]
      rw [hLHS]
      have hterm_tend : ∀ l : Fin L,
          Tendsto (fun n ↦ c l * finProb (Bseq n ∩ Hseq l n)) (ultraFilter : Filter ℕ)
            (𝓝 (c l * (μ (internalSet Bseq ∩ H l)).toReal)) := by
        intro l
        rw [hHseq_eq l, internalSet_inter, loebMeasure_internalSet_toReal hN]
        exact tendsto_const_nhds.mul
          (tendsto_limUnder_ultraFilter fun n ↦ finProb_mem_Icc (hN n) (Bseq n ∩ Hseq l n)).1
      have hsum_tend : Tendsto (fun n ↦ ∑ l : Fin L, c l * finProb (Bseq n ∩ Hseq l n))
          (ultraFilter : Filter ℕ)
          (𝓝 (∑ l : Fin L, c l * (μ (internalSet Bseq ∩ H l)).toReal)) := by
        have hind : ∀ I : Finset (Fin L),
            Tendsto (fun n ↦ ∑ l ∈ I, c l * finProb (Bseq n ∩ Hseq l n))
              (ultraFilter : Filter ℕ)
              (𝓝 (∑ l ∈ I, c l * (μ (internalSet Bseq ∩ H l)).toReal)) := fun I ↦ by
          induction I using Finset.induction_on with
          | empty => simp
          | insert a s ha ih =>
            simp_rw [Finset.sum_insert ha]
            exact (hterm_tend a).add ih
        exact hind Finset.univ
      have hfin_eq : ∀ n,
          ((1 : ℝ) / ((N n : ℝ) ^ k)) *
            ∑ y : Fin k → Fin (N n), hFin n y * (Bseq n).indicator (fun _ ↦ (1 : ℝ)) y =
          ∑ l : Fin L, c l * finProb (Bseq n ∩ Hseq l n) := by
        intro n
        simp only [hFin, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        have hsum_ind : ∑ y : Fin k → Fin (N n),
            (1 : ℝ) / ((N n : ℝ) ^ k) *
              (c l * (Hseq l n).indicator (fun _ ↦ (1 : ℝ)) y *
                (Bseq n).indicator (fun _ ↦ (1 : ℝ)) y) =
            c l * (((Bseq n ∩ Hseq l n).ncard : ℝ) / ((N n : ℝ) ^ k)) := by
          have hpt : ∀ y : Fin k → Fin (N n),
              (1 : ℝ) / ((N n : ℝ) ^ k) *
                (c l * (Hseq l n).indicator (fun _ ↦ (1 : ℝ)) y *
                  (Bseq n).indicator (fun _ ↦ (1 : ℝ)) y) =
              (c l / ((N n : ℝ) ^ k)) *
                if y ∈ Bseq n ∩ Hseq l n then (1 : ℝ) else 0 := by
            intro y
            by_cases h1 : y ∈ Bseq n <;> by_cases h2 : y ∈ Hseq l n <;>
              simp [h1, h2]; ring
          simp_rw [hpt, ← Finset.mul_sum, Finset.sum_boole]
          have hcard : ((Finset.univ.filter fun y : Fin k → Fin (N n) ↦
              y ∈ Bseq n ∩ Hseq l n).card : ℝ) = ((Bseq n ∩ Hseq l n).ncard : ℝ) := by
            congr 1
            rw [Set.ncard_eq_toFinset_card' (Bseq n ∩ Hseq l n)]
            congr 1; ext y; simp
          rw [hcard]
          ring
        exact hsum_ind
      simp_rw [hfin_eq]
      exact hsum_tend.limUnder_eq.symm
    have hcomp_simple : |∫ x in ⋂ i, A i, hSmp x ∂μ| ≤ |∫ x in U, hSmp x ∂μ| := by
      rw [hA_inter_eq, hU_eq, hsetInt_simple, hsetInt_simple]
      have hbound_n : ∀ n,
          |((1 : ℝ) / ((N n : ℝ) ^ k)) *
            ∑ y : Fin k → Fin (N n), hFin n y * (⋂ i, Aseq i n).indicator (fun _ ↦ (1 : ℝ)) y| ≤
          |((1 : ℝ) / ((N n : ℝ) ^ k)) *
            ∑ y : Fin k → Fin (N n), hFin n y * (⋂ i, Useq n i).indicator (fun _ ↦ (1 : ℝ)) y| := by
        intro n
        have hpos : (0 : ℝ) < (1 : ℝ) / ((N n : ℝ) ^ k) := by
          have := hN n; positivity
        rw [abs_mul, abs_mul, abs_of_pos hpos]
        exact mul_le_mul_of_nonneg_left (hUseq_le n) hpos.le
      have hB_tend : ∀ Bseq : ∀ n, Set (Fin k → Fin (N n)),
          Tendsto (fun n ↦ |((1 : ℝ) / ((N n : ℝ) ^ k)) *
              ∑ y : Fin k → Fin (N n), hFin n y * (Bseq n).indicator (fun _ ↦ (1 : ℝ)) y|)
            (ultraFilter : Filter ℕ)
            (𝓝 |limUnder (ultraFilter : Filter ℕ) (fun n ↦
              ((1 : ℝ) / ((N n : ℝ) ^ k)) *
                ∑ y : Fin k → Fin (N n), hFin n y * (Bseq n).indicator (fun _ ↦ (1 : ℝ)) y)|) := by
        intro Bseq
        have hC : ∃ M : ℝ, ∀ n,
            ((1 : ℝ) / ((N n : ℝ) ^ k)) *
              ∑ y : Fin k → Fin (N n), hFin n y * (Bseq n).indicator (fun _ ↦ (1 : ℝ)) y ∈
              Set.Icc (-M) M := by
          refine ⟨∑ l : Fin L, |c l|, fun n ↦ ?_⟩
          rw [Set.mem_Icc, ← abs_le]
          have hpos : (0 : ℝ) < ((N n : ℝ) ^ k) := pow_pos (Nat.cast_pos.mpr (hN n)) k
          rw [abs_mul, abs_of_pos (div_pos one_pos hpos)]
          calc (1 : ℝ) / ((N n : ℝ) ^ k) *
                |∑ y : Fin k → Fin (N n), hFin n y * (Bseq n).indicator (fun _ ↦ (1 : ℝ)) y|
              ≤ (1 : ℝ) / ((N n : ℝ) ^ k) *
                ∑ y : Fin k → Fin (N n), |hFin n y * (Bseq n).indicator (fun _ ↦ (1 : ℝ)) y| :=
                mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
            _ ≤ (1 : ℝ) / ((N n : ℝ) ^ k) *
                ∑ _y : Fin k → Fin (N n), ∑ l : Fin L, |c l| := by
                gcongr with y _
                rw [abs_mul]
                have hind : |(Bseq n).indicator (fun _ ↦ (1 : ℝ)) y| ≤ 1 := by
                  by_cases hy : y ∈ Bseq n <;> simp [hy]
                have hfy : |hFin n y| ≤ ∑ l : Fin L, |c l| := by
                  calc |hFin n y| ≤ ∑ l : Fin L, |c l * (Hseq l n).indicator (fun _ ↦ (1 : ℝ)) y| :=
                        Finset.abs_sum_le_sum_abs _ _
                    _ ≤ ∑ l : Fin L, |c l| := by
                        refine Finset.sum_le_sum fun l _ ↦ ?_
                        by_cases hy : y ∈ Hseq l n <;> simp [hy]
                calc |hFin n y| * |(Bseq n).indicator (fun _ ↦ (1 : ℝ)) y|
                    ≤ (∑ l : Fin L, |c l|) * 1 :=
                      mul_le_mul hfy hind (abs_nonneg _) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
                  _ = ∑ l : Fin L, |c l| := mul_one _
            _ = ∑ l : Fin L, |c l| := by
                simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
                  nsmul_eq_mul, Nat.cast_pow]
                field_simp [hpos.ne']
        obtain ⟨M, hM⟩ := hC
        exact (tendsto_limUnder_ultraFilter hM).1.abs
      exact le_of_tendsto_of_tendsto (hB_tend _) (hB_tend _) (Eventually.of_forall hbound_n)
    have hU_diff : |∫ x in U, hSmp x ∂μ| ≤ δ / 2 := by
      have hzero := hh_ortho U hU_lower
      have hsub : ∫ x in U, hSmp x ∂μ = ∫ x in U, (hSmp x - h x) ∂μ := by
        rw [integral_sub hhSmp_int.integrableOn hh_int.integrableOn, hzero, sub_zero]
      rw [hsub]
      calc |∫ x in U, (hSmp x - h x) ∂μ|
          ≤ ∫ x in U, |hSmp x - h x| ∂μ := abs_integral_le_integral_abs
        _ ≤ ∫ x, |hSmp x - h x| ∂μ :=
            setIntegral_le_integral (hhSmp_int.sub hh_int).abs
              (Eventually.of_forall fun _ ↦ abs_nonneg _)
        _ = ∫ x, |h x - hSmp x| ∂μ := by
            congr 1; funext x; exact abs_sub_comm _ _
        _ ≤ δ / 2 := hH_lt.le
    have hA_diff : |∫ x in ⋂ i, A i, h x ∂μ - ∫ x in ⋂ i, A i, hSmp x ∂μ| ≤ δ / 2 := by
      rw [← integral_sub hh_int.integrableOn hhSmp_int.integrableOn]
      calc |∫ x in ⋂ i, A i, (h x - hSmp x) ∂μ|
          ≤ ∫ x in ⋂ i, A i, |h x - hSmp x| ∂μ := abs_integral_le_integral_abs
        _ ≤ ∫ x, |h x - hSmp x| ∂μ :=
            setIntegral_le_integral (hh_int.sub hhSmp_int).abs
              (Eventually.of_forall fun _ ↦ abs_nonneg _)
        _ ≤ δ / 2 := hH_lt.le
    calc |∫ x in ⋂ i, A i, h x ∂μ|
        ≤ |∫ x in ⋂ i, A i, h x ∂μ - ∫ x in ⋂ i, A i, hSmp x ∂μ| +
            |∫ x in ⋂ i, A i, hSmp x ∂μ| := by
          have := abs_add_le (∫ x in ⋂ i, A i, h x ∂μ - ∫ x in ⋂ i, A i, hSmp x ∂μ)
            (∫ x in ⋂ i, A i, hSmp x ∂μ)
          simpa using this
      _ ≤ δ / 2 + |∫ x in U, hSmp x ∂μ| := add_le_add hA_diff hcomp_simple
      _ ≤ δ / 2 + δ / 2 := by linarith
      _ = δ := by ring
  by_contra hne
  have hpos : 0 < |∫ x in ⋂ i, A i, h x ∂μ| := abs_pos.mpr hne
  have h1 := hle (|∫ x in ⋂ i, A i, h x ∂μ| / 2) (by positivity)
  linarith

/-- Conditional Independence Theorem: for any `e`, bounded `coordSigma e`-measurable `f`, and
finitely many bounded `coordSigma (S i)`-measurable functions `g i` (`¬ (e ⊆ S i)`), replacing
`f` by `μ[f | lowerSigma e]` preserves `∫ f * ∏ g i dμ`. -/
theorem integral_mul_prod_eq_condExp {k : ℕ} {N : ℕ → ℕ} (hN : ∀ n, 0 < N n)
    {e : Finset (Fin k)} {f : UltraSpace k N → ℝ} {B : ℝ} (hB : 0 < B)
    (hf_meas : Measurable[coordSigma e] f) (hf_bdd : ∀ x, |f x| ≤ B)
    {ι : Type*} [Fintype ι] {S : ι → Finset (Fin k)} (hS : ∀ i, ¬ (e ⊆ S i))
    {g : ι → UltraSpace k N → ℝ}
    (hg_meas : ∀ i, Measurable[coordSigma (S i)] (g i))
    (hg_bdd : ∀ i x, |g i x| ≤ 1) :
    ∫ x, f x * ∏ i : ι, g i x ∂(loebMeasure hN) =
      ∫ x, ((loebMeasure hN)[f | lowerSigma e] x) * ∏ i : ι, g i x ∂(loebMeasure hN) := by
  classical
  let μ : Measure (UltraSpace k N) := loebMeasure hN
  have _ : IsFiniteMeasure (μ.trim (lowerSigma_le_ambient e)) :=
    isFiniteMeasure_trim_loeb hN (lowerSigma_le_ambient e)
  have hf_m : Measurable f := hf_meas.mono (coordSigma_le_ambient e) le_rfl
  have hf_int : Integrable f μ :=
    Integrable.of_bound hf_m.aestronglyMeasurable B (Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs]; exact hf_bdd x)
  -- Clamp `μ[f | lowerSigma e]` to `[-B, B]` for a bounded `coordSigma e`-measurable version.
  let fCE : UltraSpace k N → ℝ :=
    fun x ↦ max (-B) (min B ((μ[f | lowerSigma e]) x))
  have hfCE_lower : Measurable[lowerSigma e] fCE :=
    measurable_const.max (measurable_const.min
      (stronglyMeasurable_condExp (μ := μ) (m := lowerSigma e) (f := f)).measurable)
  have hfCE_ae : fCE =ᵐ[μ] (μ[f | lowerSigma e]) := by
    have hbdd_ce : ∀ᵐ x ∂μ, |(μ[f | lowerSigma e]) x| ≤ B :=
      ae_bdd_abs_condExp_of_ae_bdd_abs (Eventually.of_forall hf_bdd)
    filter_upwards [hbdd_ce] with x hx
    have hle := abs_le.mp hx
    simp only [fCE, min_eq_right hle.2, max_eq_right hle.1]
  let h : UltraSpace k N → ℝ := fun x ↦ f x - fCE x
  have hh_meas : Measurable[coordSigma e] h :=
    hf_meas.sub (hfCE_lower.mono (lowerSigma_le_coordSigma e) le_rfl)
  have hh_bdd : ∀ x, |h x| ≤ 2 * B := by
    intro x
    have hfce_bdd : |fCE x| ≤ B := by
      rw [abs_le]
      exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
    calc |f x - fCE x| ≤ |f x| + |fCE x| := abs_sub _ _
      _ ≤ B + B := add_le_add (hf_bdd x) hfce_bdd
      _ = 2 * B := by ring
  have hh_m : Measurable h := hh_meas.mono (coordSigma_le_ambient e) le_rfl
  have hh_int : Integrable h μ :=
    Integrable.of_bound hh_m.aestronglyMeasurable (2 * B) (Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs]; exact hh_bdd x)
  have hh_ortho : ∀ U, MeasurableSet[lowerSigma e] U → ∫ x in U, h x ∂μ = 0 := by
    intro U hU
    have hfCE_int : Integrable fCE μ :=
      Integrable.of_bound (hfCE_lower.mono (lowerSigma_le_ambient e) le_rfl).aestronglyMeasurable B
        (Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_le]
          exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩)
    rw [integral_sub hf_int.integrableOn hfCE_int.integrableOn]
    have heq : ∫ x in U, fCE x ∂μ = ∫ x in U, f x ∂μ := by
      rw [setIntegral_congr_ae (lowerSigma_le_ambient e U hU) (hfCE_ae.mono fun _ hx _ ↦ hx)]
      exact setIntegral_condExp (lowerSigma_le_ambient e) hf_int hU
    linarith
  -- Step 1: `∫_B h * ∏_{i ∈ I} gA i = 0` whenever each `gA i` is an internal `S i`-simple function.
  have hsimple_zero : ∀ (I : Finset ι)
      (L : ι → ℕ) (c : ∀ i, Fin (L i) → ℝ) (U : ∀ i, Fin (L i) → Set (UltraSpace k N)),
      (∀ i l, U i l ∈ internalAlgebra (S i)) →
      ∀ (m : ℕ) (T : Fin m → Finset (Fin k)) (_ : ∀ j, ¬ (e ⊆ T j))
        (W : Fin m → Set (UltraSpace k N)), (∀ j, W j ∈ internalAlgebra (T j)) →
      ∫ x in ⋂ j, W j,
        h x * ∏ i ∈ I, (∑ l : Fin (L i), c i l * (U i l).indicator (fun _ ↦ (1 : ℝ)) x) ∂μ = 0 := by
    intro I L c U hU
    induction I using Finset.induction_on with
    | empty =>
      intro m T hT W hW
      simp only [Finset.prod_empty, mul_one]
      exact setIntegral_eq_zero_of_ortho_lowerSigma hN (by positivity) hh_meas hh_bdd hh_ortho hT hW
    | insert a s ha ih =>
      intro m T hT W hW
      have hW_m : MeasurableSet (⋂ j, W j) :=
        MeasurableSet.iInter fun j ↦ measurableSet_of_mem_internalAlgebra (hW j)
      have hU_m : ∀ i l, MeasurableSet (U i l) := fun i l ↦
        measurableSet_of_mem_internalAlgebra (hU i l)
      have hprod_eq : ∀ x,
          h x * ∏ i ∈ insert a s,
            (∑ l : Fin (L i), c i l * (U i l).indicator (fun _ ↦ (1 : ℝ)) x) =
          ∑ l : Fin (L a), c a l * ((U a l).indicator (fun _ ↦ (1 : ℝ)) x *
            (h x * ∏ i ∈ s,
              ∑ l' : Fin (L i), c i l' * (U i l').indicator (fun _ ↦ (1 : ℝ)) x)) := by
        intro x
        rw [Finset.prod_insert ha, mul_left_comm, Finset.sum_mul]
        refine Finset.sum_congr rfl fun l _ ↦ by ring
      simp_rw [hprod_eq]
      have hgs_bdd : ∀ i, ∃ C : ℝ, ∀ x,
          |∑ l : Fin (L i), c i l * (U i l).indicator (fun _ ↦ (1 : ℝ)) x| ≤ C := by
        intro i
        refine ⟨∑ l : Fin (L i), |c i l|, fun x ↦ ?_⟩
        calc |∑ l : Fin (L i), c i l * (U i l).indicator (fun _ ↦ (1 : ℝ)) x|
            ≤ ∑ l : Fin (L i), |c i l * (U i l).indicator (fun _ ↦ (1 : ℝ)) x| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ l : Fin (L i), |c i l| := by
              refine Finset.sum_le_sum fun l _ ↦ ?_
              by_cases hx : x ∈ U i l <;> simp [hx]
      choose Cg hCg using hgs_bdd
      have hprod_m : Measurable (fun x ↦
          h x * ∏ i ∈ s, ∑ l' : Fin (L i), c i l' * (U i l').indicator (fun _ ↦ (1 : ℝ)) x) :=
        hh_m.mul (Finset.measurable_prod s fun i _ ↦
          Finset.measurable_sum _ fun l' _ ↦
            measurable_const.mul (measurable_const.indicator (hU_m i l')))
      have hprod_int : Integrable (fun x ↦
          h x * ∏ i ∈ s, ∑ l' : Fin (L i), c i l' * (U i l').indicator (fun _ ↦ (1 : ℝ)) x) μ := by
        refine Integrable.of_bound hprod_m.aestronglyMeasurable
          ((2 * B) * ∏ i ∈ s, max 0 (Cg i)) (Eventually.of_forall fun x ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul, Finset.abs_prod]
        refine mul_le_mul (hh_bdd x) ?_ (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) (by positivity)
        exact Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _)
          (fun i _ ↦ (hCg i x).trans (le_max_right _ _))
      rw [integral_finsetSum Finset.univ fun l _ ↦
        (((hprod_int.indicator (hU_m a l)).congr (Eventually.of_forall fun x ↦ by
          by_cases hx : x ∈ U a l <;> simp [hx])).const_mul (c a l)).integrableOn]
      apply Finset.sum_eq_zero
      intro l _
      rw [integral_const_mul]
      have hrewrite : ∫ x in ⋂ j, W j,
          (U a l).indicator (fun _ ↦ (1 : ℝ)) x *
            (h x * ∏ i ∈ s, ∑ l' : Fin (L i), c i l' * (U i l').indicator (fun _ ↦ (1 : ℝ)) x) ∂μ =
          ∫ x in (⋂ j, W j) ∩ U a l,
            h x * ∏ i ∈ s,
              ∑ l' : Fin (L i), c i l' * (U i l').indicator (fun _ ↦ (1 : ℝ)) x ∂μ := by
        rw [← setIntegral_indicator (hU_m a l)]
        refine setIntegral_congr_fun hW_m fun x _ ↦ ?_
        by_cases hx : x ∈ U a l <;> simp [hx]
      rw [hrewrite]
      let T' : Fin (m + 1) → Finset (Fin k) := Fin.cases (S a) T
      let W' : Fin (m + 1) → Set (UltraSpace k N) := Fin.cases (U a l) W
      have hT' : ∀ j, ¬ (e ⊆ T' j) := Fin.cases (hS a) hT
      have hW' : ∀ j, W' j ∈ internalAlgebra (T' j) := Fin.cases (hU a l) hW
      have hW'_eq : (⋂ j, W' j) = (⋂ j, W j) ∩ U a l := by
        ext x
        simp only [Set.mem_iInter, Set.mem_inter_iff, Fin.forall_fin_succ, W', Fin.cases_zero,
          Fin.cases_succ]
        tauto
      rw [← hW'_eq, ih (m + 1) T' hT' W' hW', mul_zero]
  -- Step 2: Approximate each `g i` in `L¹` by bounded internal `S i`-simple functions.
  have hg_m : ∀ i, Measurable (g i) := fun i ↦ (hg_meas i).mono (coordSigma_le_ambient (S i)) le_rfl
  have hprod_g_m : Measurable (fun x ↦ ∏ i : ι, g i x) :=
    Finset.measurable_prod _ fun i _ ↦ hg_m i
  have hprod_g_bdd : ∀ x, |∏ i : ι, g i x| ≤ 1 := fun x ↦ by
    rw [Finset.abs_prod]
    exact Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) (fun i _ ↦ hg_bdd i x)
  have hhint_prod : Integrable (fun x ↦ h x * ∏ i : ι, g i x) μ :=
    Integrable.of_bound (hh_m.mul hprod_g_m).aestronglyMeasurable (2 * B)
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        calc |h x| * |∏ i : ι, g i x| ≤ (2 * B) * 1 :=
              mul_le_mul (hh_bdd x) (hprod_g_bdd x) (abs_nonneg _) (by positivity)
          _ = 2 * B := mul_one _)
  have hzero : ∫ x, h x * ∏ i : ι, g i x ∂μ = 0 := by
    have hle : ∀ δ > 0, |∫ x, h x * ∏ i : ι, g i x ∂μ| ≤ δ := by
      intro δ hδ
      let K : ℝ := (Fintype.card ι : ℝ) + 1
      have hK : 0 < K := by positivity
      have hex : ∀ i : ι, ∃ (L : ℕ) (c : Fin L → ℝ) (U : Fin L → Set (UltraSpace k N)),
          (∀ l, U l ∈ internalAlgebra (S i)) ∧
          (∀ x, |∑ l : Fin L, c l * (U l).indicator (fun _ ↦ (1 : ℝ)) x| ≤ 1) ∧
          ∫ x, |g i x - ∑ l : Fin L, c l * (U l).indicator (fun _ ↦ (1 : ℝ)) x| ∂μ <
            δ / (2 * B * K) := fun i ↦
        exists_internalSimple_l1_lt hN zero_lt_one (hg_meas i) (hg_bdd i) (by positivity)
      choose L c U hU_mem hU_bdd hU_lt using hex
      let gA : ι → UltraSpace k N → ℝ :=
        fun i x ↦ ∑ l : Fin (L i), c i l * (U i l).indicator (fun _ ↦ (1 : ℝ)) x
      have hgA_m : ∀ i, Measurable (gA i) := fun i ↦
        Finset.measurable_sum _ fun l _ ↦
          measurable_const.mul
            (measurable_const.indicator (measurableSet_of_mem_internalAlgebra (hU_mem i l)))
      have hgA_int : ∀ i, Integrable (gA i) μ := fun i ↦
        Integrable.of_bound (hgA_m i).aestronglyMeasurable 1 (Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs]; exact hU_bdd i x)
      have hg_int : ∀ i, Integrable (g i) μ := fun i ↦
        Integrable.of_bound (hg_m i).aestronglyMeasurable 1 (Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs]; exact hg_bdd i x)
      have hdiff_int : ∀ i, Integrable (fun x ↦ |g i x - gA i x|) μ := fun i ↦
        ((hg_int i).sub (hgA_int i)).abs
      have hprod_gA_m : Measurable (fun x ↦ ∏ i : ι, gA i x) :=
        Finset.measurable_prod _ fun i _ ↦ hgA_m i
      have hprod_gA_int : Integrable (fun x ↦ h x * ∏ i : ι, gA i x) μ :=
        Integrable.of_bound (hh_m.mul hprod_gA_m).aestronglyMeasurable (2 * B)
          (Eventually.of_forall fun x ↦ by
            rw [Real.norm_eq_abs, abs_mul, Finset.abs_prod]
            calc |h x| * ∏ i : ι, |gA i x| ≤ (2 * B) * 1 :=
                  mul_le_mul (hh_bdd x)
                    (Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) (fun i _ ↦ hU_bdd i x))
                    (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) (by positivity)
              _ = 2 * B := mul_one _)
      have hzeroA : ∫ x, h x * ∏ i : ι, gA i x ∂μ = 0 := by
        have h1 := hsimple_zero Finset.univ L c U hU_mem 0 Fin.elim0 (fun j ↦ Fin.elim0 j)
          Fin.elim0 (fun j ↦ Fin.elim0 j)
        simpa using h1
      have hsub : ∫ x, h x * ∏ i : ι, g i x ∂μ =
          ∫ x, (h x * ∏ i : ι, g i x - h x * ∏ i : ι, gA i x) ∂μ := by
        rw [integral_sub hhint_prod hprod_gA_int, hzeroA, sub_zero]
      rw [hsub]
      calc |∫ x, (h x * ∏ i : ι, g i x - h x * ∏ i : ι, gA i x) ∂μ|
          ≤ ∫ x, |h x * ∏ i : ι, g i x - h x * ∏ i : ι, gA i x| ∂μ := abs_integral_le_integral_abs
        _ ≤ ∫ x, (2 * B) * ∑ i : ι, |g i x - gA i x| ∂μ := by
          refine integral_mono (hhint_prod.sub hprod_gA_int).abs
            ((integrable_finsetSum Finset.univ fun i _ ↦ hdiff_int i).const_mul (2 * B))
            fun x ↦ ?_
          rw [← mul_sub, abs_mul]
          exact mul_le_mul (hh_bdd x)
            (abs_prod_sub_prod_le Finset.univ (fun i ↦ g i x) (fun i ↦ gA i x)
              (fun i _ ↦ hg_bdd i x) (fun i _ ↦ hU_bdd i x))
            (abs_nonneg _) (by positivity)
        _ = (2 * B) * ∑ i : ι, ∫ x, |g i x - gA i x| ∂μ := by
          rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ hdiff_int i]
        _ ≤ (2 * B) * ∑ _i : ι, (δ / (2 * B * K)) := by
          gcongr with i _
          exact (hU_lt i).le
        _ = (2 * B) * ((Fintype.card ι : ℝ) * (δ / (2 * B * K))) := by
          simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 * B) * (K * (δ / (2 * B * K))) := by
          have hleK : (Fintype.card ι : ℝ) ≤ K := by simp [K]
          gcongr
        _ = δ := by field_simp [hB.ne', hK.ne']
    by_contra hne
    have hpos : 0 < |∫ x, h x * ∏ i : ι, g i x ∂μ| := abs_pos.mpr hne
    have h1 := hle (|∫ x, h x * ∏ i : ι, g i x ∂μ| / 2) (by positivity)
    linarith
  have hf_prod_int : Integrable (fun x ↦ f x * ∏ i : ι, g i x) μ :=
    Integrable.of_bound (hf_m.mul hprod_g_m).aestronglyMeasurable B (Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      calc |f x| * |∏ i : ι, g i x| ≤ B * 1 :=
            mul_le_mul (hf_bdd x) (hprod_g_bdd x) (abs_nonneg _) hB.le
        _ = B := mul_one _)
  have hfCE_prod_int : Integrable (fun x ↦ fCE x * ∏ i : ι, g i x) μ :=
    Integrable.of_bound
      ((hfCE_lower.mono (lowerSigma_le_ambient e) le_rfl).mul hprod_g_m).aestronglyMeasurable B
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        have hfce_bdd : |fCE x| ≤ B := by
          rw [abs_le]
          exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
        calc |fCE x| * |∏ i : ι, g i x| ≤ B * 1 :=
              mul_le_mul hfce_bdd (hprod_g_bdd x) (abs_nonneg _) hB.le
          _ = B := mul_one _)
  have hdiff_eq : ∫ x, f x * ∏ i : ι, g i x ∂μ - ∫ x, fCE x * ∏ i : ι, g i x ∂μ = 0 := by
    rw [← integral_sub hf_prod_int hfCE_prod_int]
    have hfun : (fun x ↦ f x * ∏ i : ι, g i x - fCE x * ∏ i : ι, g i x) =
        fun x ↦ h x * ∏ i : ι, g i x := funext fun x ↦ by simp [h]; ring
    rw [hfun, hzero]
  have hce_congr : ∫ x, fCE x * ∏ i : ι, g i x ∂μ =
      ∫ x, ((μ[f | lowerSigma e]) x) * ∏ i : ι, g i x ∂μ :=
    integral_congr_ae (hfCE_ae.mono fun x hx ↦ by dsimp only; rw [hx])
  linarith

/-- Unit-clamped version of `integral_mul_prod_eq_condExp` for `[0, 1]`-valued functions. -/
theorem integral_mul_prod_eq_unitCondExp {k : ℕ} {N : ℕ → ℕ} (hN : ∀ n, 0 < N n)
    {e : Finset (Fin k)} {f : UltraSpace k N → ℝ}
    (hf_meas : Measurable[coordSigma e] f) (hf_mem : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1)
    {ι : Type*} [Fintype ι] {S : ι → Finset (Fin k)} (hS : ∀ i, ¬ (e ⊆ S i))
    {g : ι → UltraSpace k N → ℝ}
    (hg_meas : ∀ i, Measurable[coordSigma (S i)] (g i))
    (hg_bdd : ∀ i x, |g i x| ≤ 1) :
    ∫ x, f x * ∏ i : ι, g i x ∂(loebMeasure hN) =
      ∫ x, unitCondExp hN e f x * ∏ i : ι, g i x ∂(loebMeasure hN) := by
  have hf_bdd : ∀ x, |f x| ≤ 1 := fun x ↦ by
    rw [abs_of_nonneg (hf_mem x).1]; exact (hf_mem x).2
  rw [integral_mul_prod_eq_condExp hN zero_lt_one hf_meas hf_bdd hS hg_meas hg_bdd]
  exact integral_congr_ae
    ((unitCondExp_ae_eq_condExp hN e hf_mem).symm.mono fun x hx ↦ by dsimp only; rw [hx])

end

end HypergraphRegularity.Loeb
