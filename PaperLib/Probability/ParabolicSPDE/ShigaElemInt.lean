module

public import PaperLib.Probability.ParabolicSPDE.BesselKernel
public import PaperLib.Probability.VariationalSPDE.CylindricalNoise
public import TauCeti.Probability.Martingale.ContinuousLimit

import TauCeti.Probability.BrownianMotion.Integral.Elementary
import TauCeti.Probability.BrownianMotion.Martingale
import TauCeti.Probability.Moments.SampleMean

/-!
# Finite-Grid and Dyadic Elementary Cylindrical Stochastic Integrals

This module develops finite-grid and dyadic elementary stochastic integrals against a cylindrical
pre-Brownian family `W : ℕ → ℝ≥0 → Ω → ℝ` on a raw filtration `ℱ`, proving:

* `ProbabilityTheory.Shiga.martingale_gridElemInt`: martingale property of `gridElemInt`.
* `ProbabilityTheory.Shiga.setIntegral_gridElemInt_sq_sub_eq`: exact conditional quadratic
  variation on any `A ∈ ℱ s`.
* `ProbabilityTheory.Shiga.setIntegral_gridElemInt_mul_W_sub_eq`: exact conditional
  cross-variation against any Brownian mode `W l`.
* `ProbabilityTheory.Shiga.integral_gridElemInt_mul_other_channel_eq_zero`: exact `L²`
  orthogonality across the two channels of `Sum.elim β w`.
* `ProbabilityTheory.Shiga.integral_mart_mul_single_cell`: exact cross-expectation between an
  `L⁴` martingale with known cross-variation and a single elementary increment.
* `ProbabilityTheory.Shiga.dyadicGrid`, `shigaElemStep`, `shigaElemInt`: nested dyadic grids,
  step integrands, and their refinement identities.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Real Set TauCeti Topology
open scoped ENNReal NNReal InnerProductSpace Topology

namespace ProbabilityTheory.Shiga

/-! ### Section 1: Finite-Grid Elementary Cylindrical Integrals -/

section GridElemIntegral

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}

/-- Clamped interval intersection identity: for `a ≤ b` and `s ≤ t`,
`(a, b] ∩ (s, t] = (max s (min t a), max s (min t b)]`. -/
lemma Ioc_inter_Ioc_eq_clamp {a b s t : ℝ≥0} :
    Set.Ioc a b ∩ Set.Ioc s t = Set.Ioc (max s (min t a)) (max s (min t b)) := by
  ext r
  simp only [Set.mem_inter_iff, Set.mem_Ioc, max_lt_iff, min_lt_iff, le_max_iff, le_min_iff]
  constructor
  · rintro ⟨⟨har, hrb⟩, ⟨hsr, hrt⟩⟩
    exact ⟨⟨hsr, Or.inr har⟩, Or.inr ⟨hrt, hrb⟩⟩
  · rintro ⟨⟨hsr, htr | har⟩, hrs | ⟨hrt, hrb⟩⟩
    · exact absurd hsr (not_lt.2 hrs)
    · exact absurd htr (not_lt.2 hrt)
    · exact absurd hsr (not_lt.2 hrs)
    · exact ⟨⟨har, hrb⟩, ⟨hsr, hrt⟩⟩

/-- Finite-grid elementary cylindrical stochastic integral with left-endpoint coefficients
`a : ℕ → ℕ → Ω → ℝ` on a time grid `τ : ℕ → ℝ≥0`. -/
def gridElemInt (W : ℕ → ℝ≥0 → Ω → ℝ) (τ : ℕ → ℝ≥0) (N K : ℕ)
    (a : ℕ → ℕ → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  ∑ j ∈ range N, ∑ k ∈ range K,
    a j k ω * (W k (min t (τ (j + 1))) ω - W k (min t (τ j)) ω)

@[simp] lemma gridElemInt_zero (W : ℕ → ℝ≥0 → Ω → ℝ) (τ : ℕ → ℝ≥0) (N K : ℕ)
    (a : ℕ → ℕ → Ω → ℝ) (ω : Ω) :
    gridElemInt W τ N K a 0 ω = 0 := by
  simp [gridElemInt]

lemma continuous_gridElemInt {W : ℕ → ℝ≥0 → Ω → ℝ}
    (hW_cont : ∀ k ω, Continuous (fun t ↦ W k t ω))
    (τ : ℕ → ℝ≥0) (N K : ℕ) (a : ℕ → ℕ → Ω → ℝ) (ω : Ω) :
    Continuous (fun t ↦ gridElemInt W τ N K a t ω) := by
  unfold gridElemInt
  refine continuous_finsetSum _ fun j _ ↦ continuous_finsetSum _ fun k _ ↦ ?_
  exact continuous_const.mul
    (((hW_cont k ω).comp (continuous_id.min continuous_const)).sub
      ((hW_cont k ω).comp (continuous_id.min continuous_const)))

/-- Clamped-grid coefficient: vanishes whenever `τ j > max s (min t (τ j))`. -/
def clampedCoeff (τ : ℕ → ℝ≥0) (s t : ℝ≥0) (a : ℕ → ℕ → Ω → ℝ)
    (j k : ℕ) (ω : Ω) : ℝ :=
  if τ j ≤ max s (min t (τ j)) then a j k ω else 0

lemma clampedCoeff_stronglyMeasurable {τ : ℕ → ℝ≥0} {s t : ℝ≥0}
    {a : ℕ → ℕ → Ω → ℝ} {j k : ℕ}
    (ha : StronglyMeasurable[ℱ (τ j)] (a j k)) :
    StronglyMeasurable[ℱ (max s (min t (τ j)))] (clampedCoeff τ s t a j k) := by
  unfold clampedCoeff
  by_cases h : τ j ≤ max s (min t (τ j))
  · simp only [h, ↓reduceIte]
    exact ha.mono (ℱ.mono h)
  · simp only [h, ↓reduceIte]
    exact stronglyMeasurable_const

lemma clampedCoeff_memLp {τ : ℕ → ℝ≥0} {s t : ℝ≥0} {a : ℕ → ℕ → Ω → ℝ} {j k : ℕ}
    (ha₂ : MemLp (a j k) 2 P) :
    MemLp (clampedCoeff τ s t a j k) 2 P := by
  unfold clampedCoeff
  by_cases h : τ j ≤ max s (min t (τ j))
  · simpa only [h, ↓reduceIte] using ha₂
  · simp only [h, ↓reduceIte]
    exact MemLp.zero

/-- Increment decomposition of `gridElemInt` between `s ≤ t` onto the clamped grid
`u j := max s (min t (τ j))`. -/
lemma gridElemInt_sub_eq {W : ℕ → ℝ≥0 → Ω → ℝ} {τ : ℕ → ℝ≥0}
    (hτ : Monotone τ) (N K : ℕ) (a : ℕ → ℕ → Ω → ℝ) {s t : ℝ≥0} (hst : s ≤ t) (ω : Ω) :
    gridElemInt W τ N K a t ω - gridElemInt W τ N K a s ω =
      ∑ j ∈ range N, ∑ k ∈ range K,
        clampedCoeff τ s t a j k ω *
          (W k (max s (min t (τ (j + 1)))) ω - W k (max s (min t (τ j))) ω) := by
  unfold gridElemInt
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hstep : τ j ≤ τ (j + 1) := hτ (Nat.le_succ j)
  unfold clampedCoeff
  by_cases h1 : τ (j + 1) ≤ s
  · have h0 : τ j ≤ s := hstep.trans h1
    have h0t : τ j ≤ t := h0.trans hst
    have h1t : τ (j + 1) ≤ t := h1.trans hst
    simp [min_eq_right h0t, min_eq_right h1t, min_eq_right h0, min_eq_right h1,
      max_eq_left h0, max_eq_left h1]
  · push Not at h1
    by_cases h2 : t ≤ τ j
    · have h21 : t ≤ τ (j + 1) := h2.trans hstep
      have hs0 : s ≤ τ j := hst.trans h2
      have hs1 : s ≤ τ (j + 1) := hst.trans h21
      simp [min_eq_left h2, min_eq_left h21, min_eq_left hs0, min_eq_left hs1,
        max_eq_right hst]
    · push Not at h2
      have hle : τ j ≤ max s (min t (τ j)) := by
        rw [min_eq_right h2.le]
        exact le_max_right _ _
      simp only [hle, ↓reduceIte]
      by_cases h3 : τ j ≤ s
      · have hs1 : s ≤ min t (τ (j + 1)) := le_min hst h1.le
        rw [min_eq_right h2.le, max_eq_left h3, max_eq_right hs1,
          min_eq_left h1.le, min_eq_right h3]
        ring
      · push Not at h3
        have hs0 : s ≤ min t (τ j) := le_min hst h3.le
        have hs1 : s ≤ min t (τ (j + 1)) := le_min hst h1.le
        rw [max_eq_right hs0, max_eq_right hs1, min_eq_left h3.le, min_eq_left h1.le]
        ring

lemma stronglyMeasurable_gridElemInt {W : ℕ → ℝ≥0 → Ω → ℝ}
    (hW : IsCylindricalPreBrownian ℱ W P) {τ : ℕ → ℝ≥0} (hτ : Monotone τ)
    (N K : ℕ) {a : ℕ → ℕ → Ω → ℝ}
    (ha : ∀ j < N, ∀ k < K, StronglyMeasurable[ℱ (τ j)] (a j k)) (t : ℝ≥0) :
    StronglyMeasurable[ℱ t] (gridElemInt W τ N K a t) := by
  have heq : gridElemInt W τ N K a t = fun ω ↦
      ∑ j ∈ range N, ∑ k ∈ range K,
        clampedCoeff τ 0 t a j k ω *
          (W k (max 0 (min t (τ (j + 1)))) ω - W k (max 0 (min t (τ j))) ω) := by
    ext ω
    have h := gridElemInt_sub_eq (W := W) hτ N K a (zero_le : (0 : ℝ≥0) ≤ t) ω
    rw [gridElemInt_zero, sub_zero] at h
    exact h
  rw [heq]
  refine Finset.stronglyMeasurable_fun_sum _ fun j hj ↦
    Finset.stronglyMeasurable_fun_sum _ fun k hk ↦ ?_
  have hj' := Finset.mem_range.1 hj
  have hk' := Finset.mem_range.1 hk
  have hu : max 0 (min t (τ j)) ≤ t := max_le (zero_le : (0 : ℝ≥0) ≤ t) (min_le_left _ _)
  have hv : max 0 (min t (τ (j + 1))) ≤ t := max_le (zero_le : (0 : ℝ≥0) ≤ t) (min_le_left _ _)
  exact ((clampedCoeff_stronglyMeasurable (ha j hj' k hk')).mono (ℱ.mono hu)).mul
    (((hW.stronglyAdapted k).stronglyMeasurable_le hv).sub
      ((hW.stronglyAdapted k).stronglyMeasurable_le hu))

lemma memLp_gridElemInt {W : ℕ → ℝ≥0 → Ω → ℝ}
    (hW : IsCylindricalPreBrownian ℱ W P) {τ : ℕ → ℝ≥0} (hτ : Monotone τ)
    (N K : ℕ) {a : ℕ → ℕ → Ω → ℝ}
    (ha : ∀ j < N, ∀ k < K, StronglyMeasurable[ℱ (τ j)] (a j k))
    (ha₂ : ∀ j < N, ∀ k < K, MemLp (a j k) 2 P) (t : ℝ≥0) :
    MemLp (gridElemInt W τ N K a t) 2 P := by
  have heq : gridElemInt W τ N K a t = fun ω ↦
      ∑ j ∈ range N, ∑ k ∈ range K,
        clampedCoeff τ 0 t a j k ω *
          (W k (max 0 (min t (τ (j + 1)))) ω - W k (max 0 (min t (τ j))) ω) := by
    ext ω
    have h := gridElemInt_sub_eq (W := W) hτ N K a (zero_le : (0 : ℝ≥0) ≤ t) ω
    rw [gridElemInt_zero, sub_zero] at h
    exact h
  rw [heq]
  refine memLp_finsetSum _ fun j hj ↦ memLp_finsetSum _ fun k hk ↦ ?_
  have hj' := Finset.mem_range.1 hj
  have hk' := Finset.mem_range.1 hk
  have hstep : max 0 (min t (τ j)) ≤ max 0 (min t (τ (j + 1))) :=
    max_le_max_left 0 (min_le_min_left t (hτ (Nat.le_succ j)))
  exact (hW.isFilteredPreBrownianReal k).memLp_mul_sub hstep
    (clampedCoeff_stronglyMeasurable (ha j hj' k hk'))
    (clampedCoeff_memLp (ha₂ j hj' k hk'))

/-- On any `ℱ s`-measurable event `A`, the increment `gridElemInt ... t - gridElemInt ... s`
has zero set-integral (`s ≤ t`). -/
lemma setIntegral_gridElemInt_sub_eq_zero [IsProbabilityMeasure P]
    {W : ℕ → ℝ≥0 → Ω → ℝ} (hW : IsCylindricalPreBrownian ℱ W P)
    {τ : ℕ → ℝ≥0} (hτ : Monotone τ) (N K : ℕ) {a : ℕ → ℕ → Ω → ℝ}
    (ha : ∀ j < N, ∀ k < K, StronglyMeasurable[ℱ (τ j)] (a j k))
    (ha₂ : ∀ j < N, ∀ k < K, MemLp (a j k) 2 P)
    {s t : ℝ≥0} (hst : s ≤ t) {A : Set Ω} (hA : MeasurableSet[ℱ s] A) :
    ∫ ω in A, (gridElemInt W τ N K a t ω - gridElemInt W τ N K a s ω) ∂P = 0 := by
  let u : ℕ → ℝ≥0 := fun j ↦ max s (min t (τ j))
  have hu_step (j : ℕ) : u j ≤ u (j + 1) :=
    max_le_max_left s (min_le_min_left t (hτ (Nat.le_succ j)))
  have hsu (j : ℕ) : s ≤ u j := le_max_left _ _
  have hrew : (fun ω ↦ gridElemInt W τ N K a t ω - gridElemInt W τ N K a s ω) =
      fun ω ↦ ∑ j ∈ range N, ∑ k ∈ range K,
        clampedCoeff τ s t a j k ω * (W k (u (j + 1)) ω - W k (u j) ω) :=
    funext fun ω ↦ gridElemInt_sub_eq hτ N K a hst ω
  rw [hrew]
  have hint (j : ℕ) (hj : j < N) (k : ℕ) (hk : k < K) :
      IntegrableOn (fun ω ↦ clampedCoeff τ s t a j k ω * (W k (u (j + 1)) ω - W k (u j) ω))
        A P :=
    (((hW.isFilteredPreBrownianReal k).memLp_mul_sub (hu_step j)
      (clampedCoeff_stronglyMeasurable (ha j hj k hk))
      (clampedCoeff_memLp (ha₂ j hj k hk))).integrable one_le_two).integrableOn
  rw [integral_finsetSum _ fun j hj ↦
    integrable_finsetSum _ fun k hk ↦ hint j (mem_range.1 hj) k (mem_range.1 hk)]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  have hj' := mem_range.1 hj
  rw [integral_finsetSum _ fun k hk ↦ hint j hj' k (mem_range.1 hk)]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  have hk' := mem_range.1 hk
  have hzero := hW.setIntegral_smul_sub_eq_zero k (hu_step j)
    (clampedCoeff_stronglyMeasurable (ha j hj' k hk'))
    (clampedCoeff_memLp (ha₂ j hj' k hk')) (ℱ.mono (hsu j) A hA)
  simpa only [smul_eq_mul, mul_comm] using hzero

lemma martingale_gridElemInt [IsProbabilityMeasure P]
    {W : ℕ → ℝ≥0 → Ω → ℝ} (hW : IsCylindricalPreBrownian ℱ W P)
    {τ : ℕ → ℝ≥0} (hτ : Monotone τ) (N K : ℕ) {a : ℕ → ℕ → Ω → ℝ}
    (ha : ∀ j < N, ∀ k < K, StronglyMeasurable[ℱ (τ j)] (a j k))
    (ha₂ : ∀ j < N, ∀ k < K, MemLp (a j k) 2 P) :
    Martingale (gridElemInt W τ N K a) ℱ P := by
  have hadapt : StronglyAdapted ℱ (gridElemInt W τ N K a) :=
    fun t ↦ stronglyMeasurable_gridElemInt hW hτ N K ha t
  have hint : ∀ t, Integrable (gridElemInt W τ N K a t) P :=
    fun t ↦ (memLp_gridElemInt hW hτ N K ha ha₂ t).integrable one_le_two
  rw [hadapt.martingale_iff_setIntegral_eq hint]
  intro s t hst A hA
  have hsub := setIntegral_gridElemInt_sub_eq_zero hW hτ N K ha ha₂ hst hA
  rw [integral_sub (hint t).integrableOn (hint s).integrableOn] at hsub
  linarith

/-- Conditional quadratic variation on any `A ∈ ℱ s` for `gridElemInt`. -/
lemma setIntegral_gridElemInt_sq_sub_eq
    {W : ℕ → ℝ≥0 → Ω → ℝ} (hW : IsCylindricalPreBrownian ℱ W P)
    {τ : ℕ → ℝ≥0} (hτ : Monotone τ) (N K : ℕ) {a : ℕ → ℕ → Ω → ℝ}
    (ha : ∀ j < N, ∀ k < K, StronglyMeasurable[ℱ (τ j)] (a j k))
    (ha₂ : ∀ j < N, ∀ k < K, MemLp (a j k) 2 P)
    {s t : ℝ≥0} (hst : s ≤ t) {A : Set Ω} (hA : MeasurableSet[ℱ s] A) :
    ∫ ω in A, ((gridElemInt W τ N K a t ω) ^ 2 - (gridElemInt W τ N K a s ω) ^ 2) ∂P =
      ∑ j ∈ range N,
        ((max s (min t (τ (j + 1))) : ℝ) - (max s (min t (τ j)) : ℝ)) *
          ∑ k ∈ range K, ∫ ω in A, (clampedCoeff τ s t a j k ω) ^ 2 ∂P := by
  let u : ℕ → ℝ≥0 := fun j ↦ max s (min t (τ j))
  have hu_mono : Monotone u := fun i j hij ↦ max_le_max_left s (min_le_min_left t (hτ hij))
  have hsu (j : ℕ) : s ≤ u j := le_max_left _ _
  have hA_m : MeasurableSet A := ℱ.le s A hA
  have hEt := memLp_gridElemInt hW hτ N K ha ha₂ t
  have hEs := memLp_gridElemInt hW hτ N K ha ha₂ s
  have hEs_sm : StronglyMeasurable[ℱ s] (gridElemInt W τ N K a s) :=
    stronglyMeasurable_gridElemInt hW hτ N K ha s
  have hdiff_l2 : MemLp (fun ω ↦ gridElemInt W τ N K a t ω - gridElemInt W τ N K a s ω) 2 P :=
    hEt.sub hEs
  -- Cross term `∫_A E_s * (E_t - E_s) = 0`
  have hcross : ∫ ω in A,
      gridElemInt W τ N K a s ω * (gridElemInt W τ N K a t ω - gridElemInt W τ N K a s ω) ∂P =
      0 := by
    have hrew : (fun ω ↦ gridElemInt W τ N K a s ω *
          (gridElemInt W τ N K a t ω - gridElemInt W τ N K a s ω)) =
        fun ω ↦ ∑ j ∈ range N, ∑ k ∈ range K,
          (gridElemInt W τ N K a s ω * clampedCoeff τ s t a j k ω) *
            (W k (u (j + 1)) ω - W k (u j) ω) := by
      ext ω
      rw [gridElemInt_sub_eq hτ N K a hst ω, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hrew]
    have hint_jk (j : ℕ) (hj : j < N) (k : ℕ) (hk : k < K) :
        IntegrableOn (fun ω ↦ (gridElemInt W τ N K a s ω * clampedCoeff τ s t a j k ω) *
          (W k (u (j + 1)) ω - W k (u j) ω)) A P := by
      have hterm_l2 := (hW.isFilteredPreBrownianReal k).memLp_mul_sub (hu_mono (Nat.le_succ j))
        (clampedCoeff_stronglyMeasurable (ha j hj k hk))
        (clampedCoeff_memLp (ha₂ j hj k hk))
      have hmul : Integrable (fun ω ↦ gridElemInt W τ N K a s ω *
          (clampedCoeff τ s t a j k ω * (W k (u (j + 1)) ω - W k (u j) ω))) P :=
        hEs.integrable_mul hterm_l2
      exact (hmul.congr (.of_forall fun ω ↦ by ring)).integrableOn
    rw [integral_finsetSum _ fun j hj ↦
      integrable_finsetSum _ fun k hk ↦ hint_jk j (mem_range.1 hj) k (mem_range.1 hk)]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hj' := mem_range.1 hj
    rw [integral_finsetSum _ fun k hk ↦ hint_jk j hj' k (mem_range.1 hk)]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hk' := mem_range.1 hk
    rw [← integral_indicator hA_m]
    have hind_eq : A.indicator (fun ω ↦ (gridElemInt W τ N K a s ω * clampedCoeff τ s t a j k ω) *
          (W k (u (j + 1)) ω - W k (u j) ω)) =
        fun ω ↦ (A.indicator (fun ω ↦ gridElemInt W τ N K a s ω *
          clampedCoeff τ s t a j k ω) ω) * (W k (u (j + 1)) ω - W k (u j) ω) := by
      ext ω; by_cases hω : ω ∈ A <;> simp [hω]
    rw [hind_eq]
    exact (hW.isFilteredPreBrownianReal k).integral_mul_sub_eq_zero (hu_mono (Nat.le_succ j))
      (((hEs_sm.mono (ℱ.mono (hsu j))).mul
        (clampedCoeff_stronglyMeasurable (ha j hj' k hk'))).indicator (ℱ.mono (hsu j) A hA))
  -- Reduce `E_t^2 - E_s^2` to `(E_t - E_s)^2` on `A`
  have hsq_red : ∫ ω in A, ((gridElemInt W τ N K a t ω) ^ 2 - (gridElemInt W τ N K a s ω) ^ 2) ∂P =
      ∫ ω in A, (gridElemInt W τ N K a t ω - gridElemInt W τ N K a s ω) ^ 2 ∂P := by
    have hpt : (fun ω ↦ (gridElemInt W τ N K a t ω) ^ 2 - (gridElemInt W τ N K a s ω) ^ 2) =
        fun ω ↦ (gridElemInt W τ N K a t ω - gridElemInt W τ N K a s ω) ^ 2 +
          2 * (gridElemInt W τ N K a s ω *
            (gridElemInt W τ N K a t ω - gridElemInt W τ N K a s ω)) := by
      ext ω; ring
    have hint1 : IntegrableOn (fun ω ↦ (gridElemInt W τ N K a t ω -
        gridElemInt W τ N K a s ω) ^ 2) A P := hdiff_l2.integrable_sq.integrableOn
    have hint2 : IntegrableOn (fun ω ↦ 2 * (gridElemInt W τ N K a s ω *
        (gridElemInt W τ N K a t ω - gridElemInt W τ N K a s ω))) A P :=
      ((hEs.integrable_mul hdiff_l2).const_mul 2).integrableOn
    rw [hpt, integral_add hint1 hint2, integral_const_mul, hcross, mul_zero, add_zero]
  rw [hsq_red, ← integral_indicator hA_m]
  -- Expand `1_A * (E_t - E_s)^2 = (∑_{j, k} Z_{j, k})^2` with pairwise orthogonal terms
  let Z : ℕ × ℕ → Ω → ℝ := fun p ω ↦
    (W p.2 (u (p.1 + 1)) ω - W p.2 (u p.1) ω) *
      (A.indicator (clampedCoeff τ s t a p.1 p.2) ω)
  have hind_sq : A.indicator (fun ω ↦ (gridElemInt W τ N K a t ω - gridElemInt W τ N K a s ω) ^ 2) =
      fun ω ↦ ‖∑ p ∈ range N ×ˢ range K, Z p ω‖ ^ 2 := by
    ext ω
    rw [Real.norm_eq_abs, sq_abs, Finset.sum_product]
    by_cases hω : ω ∈ A
    · simp only [Set.indicator_of_mem hω, Z]
      rw [gridElemInt_sub_eq hτ N K a hst ω]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    · simp [Set.indicator_of_notMem hω, Z]
  rw [hind_sq]
  have hZ_sm (p : ℕ × ℕ) (hp : p ∈ range N ×ˢ range K) :
      StronglyMeasurable[ℱ (u p.1)] (A.indicator (clampedCoeff τ s t a p.1 p.2)) := by
    rcases mem_product.1 hp with ⟨hp1, hp2⟩
    exact (clampedCoeff_stronglyMeasurable (ha p.1 (Finset.mem_range.1 hp1) p.2
      (Finset.mem_range.1 hp2))).indicator (ℱ.mono (hsu p.1) A hA)
  have hZ_l2 (p : ℕ × ℕ) (hp : p ∈ range N ×ˢ range K) :
      MemLp (A.indicator (clampedCoeff τ s t a p.1 p.2)) 2 P := by
    rcases mem_product.1 hp with ⟨hp1, hp2⟩
    exact (clampedCoeff_memLp (ha₂ p.1 (Finset.mem_range.1 hp1) p.2
      (Finset.mem_range.1 hp2))).indicator hA_m.nullMeasurableSet
  have hint_inner : ∀ p ∈ range N ×ˢ range K, ∀ q ∈ range N ×ˢ range K,
      Integrable (fun ω ↦ ⟪Z p ω, Z q ω⟫_ℝ) P := fun p hp q hq ↦ by
    simpa only [Z, smul_eq_mul] using hW.integrable_inner_smul_sub p.2 q.2
      (hu_mono (Nat.le_succ p.1)) (hu_mono (Nat.le_succ q.1))
      (hZ_sm p hp) (hZ_sm q hq) (hZ_l2 p hp) (hZ_l2 q hq)
  have horth : Set.Pairwise (↑(range N ×ˢ range K))
      fun p q ↦ ∫ ω, ⟪Z p ω, Z q ω⟫_ℝ ∂P = 0 := fun p hp q hq hpq ↦ by
    have hp' := Finset.mem_coe.1 hp
    have hq' := Finset.mem_coe.1 hq
    rcases lt_trichotomy p.1 q.1 with hij | hij | hij
    · simpa only [Z, smul_eq_mul] using hW.integral_inner_smul_sub_eq_zero_of_le p.2 q.2
        (hu_mono (Nat.le_succ p.1)) (hu_mono (Nat.succ_le_of_lt hij))
        (hu_mono (Nat.le_succ q.1)) (hZ_sm p hp') (hZ_sm q hq')
    · have hne : p.2 ≠ q.2 := fun h2 ↦ hpq (Prod.ext hij h2)
      have hq_sm : StronglyMeasurable[ℱ (u p.1)]
          (A.indicator (clampedCoeff τ s t a q.1 q.2)) := hij ▸ hZ_sm q hq'
      have hrew_q : Z q = fun ω ↦ (W q.2 (u (p.1 + 1)) ω - W q.2 (u p.1) ω) *
          (A.indicator (clampedCoeff τ s t a q.1 q.2) ω) := by
        ext ω; simp only [Z, hij]
      dsimp only
      rw [hrew_q]
      simpa only [Z, smul_eq_mul] using hW.integral_inner_smul_sub_eq_zero_of_ne hne
        (hu_mono (Nat.le_succ p.1)) (hZ_sm p hp') hq_sm (hZ_l2 p hp') (hZ_l2 q hq')
    · simp_rw [real_inner_comm (Z q _)]
      simpa only [Z, smul_eq_mul] using hW.integral_inner_smul_sub_eq_zero_of_le q.2 p.2
        (hu_mono (Nat.le_succ q.1)) (hu_mono (Nat.succ_le_of_lt hij))
        (hu_mono (Nat.le_succ p.1)) (hZ_sm q hq') (hZ_sm p hp')
  rw [TauCeti.integral_norm_sum_sq_of_pairwise_integral_inner_eq_zero hint_inner horth,
    Finset.sum_product]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hmem : (j, k) ∈ range N ×ˢ range K := mem_product.2 ⟨hj, hk⟩
  have hnorm := hW.integral_norm_sq_smul_sub k (hu_mono (Nat.le_succ j)) (hZ_sm (j, k) hmem)
  simp only [smul_eq_mul, Real.norm_eq_abs, sq_abs] at hnorm
  rw [show (fun ω ↦ ‖Z (j, k) ω‖ ^ 2) = fun ω ↦
      ((W k (u (j + 1)) ω - W k (u j) ω) *
        A.indicator (clampedCoeff τ s t a j k) ω) ^ 2 by
    ext ω; simp [Z, mul_pow, sq_abs]]
  rw [hnorm]
  congr 1
  rw [← integral_indicator hA_m]
  congr 1; ext ω; by_cases hω : ω ∈ A <;> simp [hω]

/-- One-interval cross-variation expectation: if `X` is `ℱ u`-strongly measurable and in `L²(P)`,
then `E[X * (W l v - W l u)^2] = (v - u) * E[X]` for `u ≤ v`. -/
lemma integral_mul_sub_sq [IsProbabilityMeasure P]
    {W : ℕ → ℝ≥0 → Ω → ℝ} (hW : IsCylindricalPreBrownian ℱ W P)
    (l : ℕ) {u v : ℝ≥0} (huv : u ≤ v) {X : Ω → ℝ}
    (hX : StronglyMeasurable[ℱ u] X) (hX_l2 : MemLp X 2 P) :
    ∫ ω, X ω * (W l v ω - W l u ω) ^ 2 ∂P = ((v : ℝ) - (u : ℝ)) * ∫ ω, X ω ∂P := by
  have hWl := hW.isFilteredPreBrownianReal l
  have hΔ4 : MemLp (fun ω ↦ W l v ω - W l u ω) 4 P :=
    (hWl.memLp_eval v (p := 4) (by simp)).sub (hWl.memLp_eval u (p := 4) (by simp))
  have hΔ2 : MemLp (fun ω ↦ (W l v ω - W l u ω) ^ 2) 2 P := by
    have hht : (4 : ℝ≥0∞)⁻¹ + (4 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ := by
      have h4 : (4 : ℝ≥0∞) = 2 * 2 := by norm_num
      rw [h4, ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)), ← two_mul,
        ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
    simpa only [sq] using MemLp.fun_mul (hpqr := ⟨hht⟩) hΔ4 hΔ4
  have hpull := condExp_mul_of_stronglyMeasurable_left (m := ℱ u) hX
    (hX_l2.integrable_mul hΔ2) (hΔ2.integrable one_le_two)
  have hce : P[fun ω ↦ X ω * (W l v ω - W l u ω) ^ 2 | ℱ u] =ᵐ[P]
      fun ω ↦ X ω * ((v : ℝ) - (u : ℝ)) := by
    filter_upwards [hpull, hWl.condExp_sub_sq huv] with ω hp hsq
    have hp' : P[fun ω ↦ X ω * (W l v ω - W l u ω) ^ 2 | ℱ u] ω =
        X ω * P[fun ω ↦ (W l v ω - W l u ω) ^ 2 | ℱ u] ω := hp
    rw [hp', hsq]
  rw [← integral_condExp (ℱ.le u), integral_congr_ae hce, integral_mul_const, mul_comm]

/-- Conditional cross-variation on any `A ∈ ℱ s` between `gridElemInt` and `W l`
(assuming `τ 0 = 0` and `t ≤ τ N`). -/
lemma setIntegral_gridElemInt_mul_W_sub_eq [IsProbabilityMeasure P]
    {W : ℕ → ℝ≥0 → Ω → ℝ} (hW : IsCylindricalPreBrownian ℱ W P)
    {τ : ℕ → ℝ≥0} (hτ : Monotone τ) (hτ0 : τ 0 = 0) (N K : ℕ) {a : ℕ → ℕ → Ω → ℝ}
    (ha : ∀ j < N, ∀ k < K, StronglyMeasurable[ℱ (τ j)] (a j k))
    (ha₂ : ∀ j < N, ∀ k < K, MemLp (a j k) 2 P)
    (l : ℕ) {s t : ℝ≥0} (hst : s ≤ t) (htN : t ≤ τ N)
    {A : Set Ω} (hA : MeasurableSet[ℱ s] A) :
    ∫ ω in A, (gridElemInt W τ N K a t ω * W l t ω -
        gridElemInt W τ N K a s ω * W l s ω) ∂P =
      if l < K then
        ∑ j ∈ range N,
          ((max s (min t (τ (j + 1))) : ℝ) - (max s (min t (τ j)) : ℝ)) *
            ∫ ω in A, clampedCoeff τ s t a j l ω ∂P
      else 0 := by
  let u : ℕ → ℝ≥0 := fun j ↦ max s (min t (τ j))
  have hu_mono : Monotone u := fun i j hij ↦ max_le_max_left s (min_le_min_left t (hτ hij))
  have hsu (j : ℕ) : s ≤ u j := le_max_left _ _
  have hu0 : u 0 = s := by simp [u, hτ0]
  have huN : u N = t := by simp [u, min_eq_left htN, max_eq_right hst]
  have hA_m : MeasurableSet A := ℱ.le s A hA
  have hWl := hW.isFilteredPreBrownianReal l
  have hEt := memLp_gridElemInt hW hτ N K ha ha₂ t
  have hEs := memLp_gridElemInt hW hτ N K ha ha₂ s
  have hEs_sm := stronglyMeasurable_gridElemInt hW hτ N K ha s
  have hWt := hWl.memLp_eval t (p := 2) (by simp)
  have hWs := hWl.memLp_eval s (p := 2) (by simp)
  have hdiffE := hEt.sub hEs
  have hdiffW := hWt.sub hWs
  -- Cross term 1: `∫_A E_s * (W l t - W l s) = 0`
  have hc1 : ∫ ω in A, gridElemInt W τ N K a s ω * (W l t ω - W l s ω) ∂P = 0 := by
    rw [← integral_indicator hA_m]
    have hind : A.indicator (fun ω ↦ gridElemInt W τ N K a s ω * (W l t ω - W l s ω)) =
        fun ω ↦ A.indicator (gridElemInt W τ N K a s) ω * (W l t ω - W l s ω) := by
      ext ω; by_cases hω : ω ∈ A <;> simp [hω]
    rw [hind]
    exact hWl.integral_mul_sub_eq_zero hst (hEs_sm.indicator hA)
  -- Cross term 2: `∫_A (E_t - E_s) * W l s = 0`
  have hc2 : ∫ ω in A,
      (gridElemInt W τ N K a t ω - gridElemInt W τ N K a s ω) * W l s ω ∂P = 0 := by
    have hrew : (fun ω ↦ (gridElemInt W τ N K a t ω - gridElemInt W τ N K a s ω) * W l s ω) =
        fun ω ↦ ∑ j ∈ range N, ∑ k ∈ range K,
          (W l s ω * clampedCoeff τ s t a j k ω) * (W k (u (j + 1)) ω - W k (u j) ω) := by
      ext ω
      rw [gridElemInt_sub_eq hτ N K a hst ω, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hrew]
    have hint_jk (j : ℕ) (hj : j < N) (k : ℕ) (hk : k < K) :
        IntegrableOn (fun ω ↦ (W l s ω * clampedCoeff τ s t a j k ω) *
          (W k (u (j + 1)) ω - W k (u j) ω)) A P := by
      have hterm := (hW.isFilteredPreBrownianReal k).memLp_mul_sub
        (hu_mono (Nat.le_succ j : j ≤ j + 1))
        (clampedCoeff_stronglyMeasurable (ha j hj k hk))
        (clampedCoeff_memLp (ha₂ j hj k hk))
      exact ((hWs.integrable_mul hterm).congr
        (.of_forall fun ω ↦ by dsimp only [Pi.mul_apply]; ring)).integrableOn
    rw [integral_finsetSum _ fun j hj ↦
      integrable_finsetSum _ fun k hk ↦
        hint_jk j (Finset.mem_range.1 hj) k (Finset.mem_range.1 hk)]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hj' := Finset.mem_range.1 hj
    rw [integral_finsetSum _ fun k hk ↦ hint_jk j hj' k (Finset.mem_range.1 hk)]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hk' := Finset.mem_range.1 hk
    rw [← integral_indicator hA_m]
    have hind : A.indicator (fun ω ↦ (W l s ω * clampedCoeff τ s t a j k ω) *
          (W k (u (j + 1)) ω - W k (u j) ω)) =
        fun ω ↦ A.indicator (fun ω ↦ W l s ω * clampedCoeff τ s t a j k ω) ω *
          (W k (u (j + 1)) ω - W k (u j) ω) := by
      ext ω; by_cases hω : ω ∈ A <;> simp [hω]
    rw [hind]
    exact (hW.isFilteredPreBrownianReal k).integral_mul_sub_eq_zero (hu_mono (Nat.le_succ j))
      ((((hW.stronglyAdapted l).stronglyMeasurable_le (hsu j)).mul
        (clampedCoeff_stronglyMeasurable (ha j hj' k hk'))).indicator (ℱ.mono (hsu j) A hA))
  -- Reduce to `∫_A (E_t - E_s) * (W l t - W l s)`
  have hred : ∫ ω in A, (gridElemInt W τ N K a t ω * W l t ω -
        gridElemInt W τ N K a s ω * W l s ω) ∂P =
      ∫ ω in A, (gridElemInt W τ N K a t ω - gridElemInt W τ N K a s ω) *
        (W l t ω - W l s ω) ∂P := by
    have hpt : (fun ω ↦ gridElemInt W τ N K a t ω * W l t ω -
          gridElemInt W τ N K a s ω * W l s ω) =
        fun ω ↦ ((gridElemInt W τ N K a t ω - gridElemInt W τ N K a s ω) *
            (W l t ω - W l s ω) +
          gridElemInt W τ N K a s ω * (W l t ω - W l s ω)) +
          (gridElemInt W τ N K a t ω - gridElemInt W τ N K a s ω) * W l s ω := by
      ext ω; ring
    have h1 : IntegrableOn (fun ω ↦ (gridElemInt W τ N K a t ω - gridElemInt W τ N K a s ω) *
        (W l t ω - W l s ω)) A P := (hdiffE.integrable_mul hdiffW).integrableOn
    have h2 : IntegrableOn (fun ω ↦ gridElemInt W τ N K a s ω *
        (W l t ω - W l s ω)) A P := (hEs.integrable_mul hdiffW).integrableOn
    have h3 : IntegrableOn (fun ω ↦ (gridElemInt W τ N K a t ω - gridElemInt W τ N K a s ω) *
        W l s ω) A P := (hdiffE.integrable_mul hWs).integrableOn
    have h12 : IntegrableOn (fun ω ↦
        (gridElemInt W τ N K a t ω - gridElemInt W τ N K a s ω) * (W l t ω - W l s ω) +
        gridElemInt W τ N K a s ω * (W l t ω - W l s ω)) A P := h1.add h2
    rw [hpt, integral_add h12 h3, integral_add h1 h2, hc1, hc2, add_zero, add_zero]
  rw [hred]
  -- Telescope `W l t - W l s = ∑ i < N, (W l (u (i+1)) - W l (u i))`
  have hW_tele (ω : Ω) :
      W l t ω - W l s ω = ∑ i ∈ range N, (W l (u (i + 1)) ω - W l (u i) ω) := by
    rw [Finset.sum_range_sub (fun i ↦ W l (u i) ω), huN, hu0]
  have hexpand : (fun ω ↦ (gridElemInt W τ N K a t ω - gridElemInt W τ N K a s ω) *
        (W l t ω - W l s ω)) =
      fun ω ↦ ∑ j ∈ range N, ∑ k ∈ range K, ∑ i ∈ range N,
        (clampedCoeff τ s t a j k ω * (W k (u (j + 1)) ω - W k (u j) ω)) *
          (W l (u (i + 1)) ω - W l (u i) ω) := by
    ext ω
    rw [gridElemInt_sub_eq hτ N K a hst ω, hW_tele ω, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]
  rw [hexpand]
  have hterm_l2 (j : ℕ) (hj : j < N) (k : ℕ) (hk : k < K) :
      MemLp (fun ω ↦ clampedCoeff τ s t a j k ω * (W k (u (j + 1)) ω - W k (u j) ω)) 2 P :=
    (hW.isFilteredPreBrownianReal k).memLp_mul_sub (hu_mono (Nat.le_succ j))
      (clampedCoeff_stronglyMeasurable (ha j hj k hk))
      (clampedCoeff_memLp (ha₂ j hj k hk))
  have hΔl_l2 (i : ℕ) : MemLp (fun ω ↦ W l (u (i + 1)) ω - W l (u i) ω) 2 P :=
    (hWl.memLp_eval (u (i + 1)) (p := 2) (by simp)).sub (hWl.memLp_eval (u i) (p := 2) (by simp))
  have hint_jki (j : ℕ) (hj : j < N) (k : ℕ) (hk : k < K) (i : ℕ) :
      IntegrableOn (fun ω ↦ (clampedCoeff τ s t a j k ω * (W k (u (j + 1)) ω - W k (u j) ω)) *
        (W l (u (i + 1)) ω - W l (u i) ω)) A P :=
    ((hterm_l2 j hj k hk).integrable_mul (hΔl_l2 i)).integrableOn
  rw [integral_finsetSum _ fun j hj ↦
    integrable_finsetSum _ fun k hk ↦ integrable_finsetSum _ fun i _ ↦
      hint_jki j (Finset.mem_range.1 hj) k (Finset.mem_range.1 hk) i]
  have hcell : ∀ j ∈ range N, ∀ k ∈ range K, ∀ i ∈ range N,
      ∫ ω in A, (clampedCoeff τ s t a j k ω * (W k (u (j + 1)) ω - W k (u j) ω)) *
        (W l (u (i + 1)) ω - W l (u i) ω) ∂P =
      if i = j ∧ k = l then
        ((u (j + 1) : ℝ) - (u j : ℝ)) * ∫ ω in A, clampedCoeff τ s t a j l ω ∂P
      else 0 := by
    intro j hj k hk i hi
    have hj' := Finset.mem_range.1 hj
    have hk' := Finset.mem_range.1 hk
    rw [← integral_indicator hA_m]
    have hsm_A : StronglyMeasurable[ℱ (u j)] (A.indicator (clampedCoeff τ s t a j k)) :=
      (clampedCoeff_stronglyMeasurable (ha j hj' k hk')).indicator (ℱ.mono (hsu j) A hA)
    have hl2_A : MemLp (A.indicator (clampedCoeff τ s t a j k)) 2 P :=
      (clampedCoeff_memLp (ha₂ j hj' k hk')).indicator hA_m.nullMeasurableSet
    rcases lt_trichotomy j i with hji | rfl | hij
    · have hne : ¬ (i = j ∧ k = l) := fun h ↦ hji.ne' h.1
      simp only [hne, ↓reduceIte]
      have hind : A.indicator (fun ω ↦ (clampedCoeff τ s t a j k ω *
            (W k (u (j + 1)) ω - W k (u j) ω)) * (W l (u (i + 1)) ω - W l (u i) ω)) =
          fun ω ↦ ⟪(W k (u (j + 1)) ω - W k (u j) ω) •
            A.indicator (clampedCoeff τ s t a j k) ω,
            (W l (u (i + 1)) ω - W l (u i) ω) • (1 : ℝ)⟫_ℝ := by
        ext ω; by_cases hω : ω ∈ A <;> simp [hω]; ring
      rw [hind]
      exact hW.integral_inner_smul_sub_eq_zero_of_le k l (hu_mono (Nat.le_succ j))
        (hu_mono (Nat.succ_le_of_lt hji)) (hu_mono (Nat.le_succ i)) hsm_A stronglyMeasurable_const
    · by_cases hkl : k = l
      · subst hkl
        simp only [and_self, ↓reduceIte]
        have hind : A.indicator (fun ω ↦ (clampedCoeff τ s t a j k ω *
              (W k (u (j + 1)) ω - W k (u j) ω)) * (W k (u (j + 1)) ω - W k (u j) ω)) =
            fun ω ↦ A.indicator (clampedCoeff τ s t a j k) ω *
              (W k (u (j + 1)) ω - W k (u j) ω) ^ 2 := by
          ext ω; by_cases hω : ω ∈ A <;> simp [hω]; ring
        rw [hind, integral_mul_sub_sq hW k (hu_mono (Nat.le_succ j)) hsm_A hl2_A,
          integral_indicator hA_m]
      · simp only [hkl, and_false, ↓reduceIte]
        have hind : A.indicator (fun ω ↦ (clampedCoeff τ s t a j k ω *
              (W k (u (j + 1)) ω - W k (u j) ω)) * (W l (u (j + 1)) ω - W l (u j) ω)) =
            fun ω ↦ ⟪(W k (u (j + 1)) ω - W k (u j) ω) •
              A.indicator (clampedCoeff τ s t a j k) ω,
              (W l (u (j + 1)) ω - W l (u j) ω) • (1 : ℝ)⟫_ℝ := by
          ext ω; by_cases hω : ω ∈ A <;> simp [hω]; ring
        rw [hind]
        exact hW.integral_inner_smul_sub_eq_zero_of_ne hkl (hu_mono (Nat.le_succ j))
          hsm_A stronglyMeasurable_const hl2_A (memLp_const (1 : ℝ))
    · have hne : ¬ (i = j ∧ k = l) := fun h ↦ hij.ne h.1
      simp only [hne, ↓reduceIte]
      have hind : A.indicator (fun ω ↦ (clampedCoeff τ s t a j k ω *
            (W k (u (j + 1)) ω - W k (u j) ω)) * (W l (u (i + 1)) ω - W l (u i) ω)) =
          fun ω ↦ ⟪(W l (u (i + 1)) ω - W l (u i) ω) • (1 : ℝ),
            (W k (u (j + 1)) ω - W k (u j) ω) •
              A.indicator (clampedCoeff τ s t a j k) ω⟫_ℝ := by
        ext ω
        by_cases hω : ω ∈ A
        · simp only [Set.indicator_of_mem hω, smul_eq_mul, mul_one,
            RCLike.inner_apply, conj_trivial]; ring
        · simp only [Set.indicator_of_notMem hω, smul_eq_mul, mul_zero, inner_zero_right]
      rw [hind]
      exact hW.integral_inner_smul_sub_eq_zero_of_le l k (hu_mono (Nat.le_succ i))
        (hu_mono (Nat.succ_le_of_lt hij)) (hu_mono (Nat.le_succ j)) stronglyMeasurable_const hsm_A
  have hsum_j : ∀ j ∈ range N,
      ∫ ω in A, (∑ k ∈ range K, ∑ i ∈ range N,
        (clampedCoeff τ s t a j k ω * (W k (u (j + 1)) ω - W k (u j) ω)) *
          (W l (u (i + 1)) ω - W l (u i) ω)) ∂P =
      if l < K then
        ((u (j + 1) : ℝ) - (u j : ℝ)) * ∫ ω in A, clampedCoeff τ s t a j l ω ∂P
      else 0 := fun j hj ↦ by
    have hj' := mem_range.1 hj
    rw [integral_finsetSum _ fun k hk ↦ integrable_finsetSum _ fun i _ ↦
      hint_jki j hj' k (mem_range.1 hk) i]
    have hinner : ∀ k ∈ range K,
        ∫ ω in A, (∑ i ∈ range N, (clampedCoeff τ s t a j k ω *
          (W k (u (j + 1)) ω - W k (u j) ω)) * (W l (u (i + 1)) ω - W l (u i) ω)) ∂P =
        if k = l then
          ((u (j + 1) : ℝ) - (u j : ℝ)) * ∫ ω in A, clampedCoeff τ s t a j l ω ∂P
        else 0 := fun k hk ↦ by
      rw [integral_finsetSum _ fun i _ ↦ hint_jki j hj' k (mem_range.1 hk) i]
      rw [Finset.sum_congr rfl fun i hi ↦ hcell j hj k hk i hi]
      rw [Finset.sum_eq_single j]
      · by_cases hkl : k = l <;> simp [hkl]
      · intro i _ hij; simp [hij]
      · intro hnot; exact absurd hj hnot
    rw [Finset.sum_congr rfl hinner]
    by_cases hlK : l < K
    · simp only [hlK, ↓reduceIte]
      rw [Finset.sum_eq_single l]
      · simp
      · intro k _ hkl; simp [hkl]
      · intro hnot; exact absurd (mem_range.2 hlK) hnot
    · simp only [hlK, ↓reduceIte]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hne : k ≠ l := fun h ↦ hlK (h ▸ mem_range.1 hk)
      simp [hne]
  rw [Finset.sum_congr rfl hsum_j]
  by_cases hlK : l < K
  · simp only [hlK, ↓reduceIte, u, NNReal.coe_max, NNReal.coe_min]
  · simp [hlK]

/-- **Cross-channel orthogonality**: elementary integrals driven by the two independent channels
`β` and `w` of a joint cylindrical pre-Brownian motion `Sum.elim β w` on a common grid are
`L²`-orthogonal. -/
lemma integral_gridElemInt_mul_other_channel_eq_zero
    {β w : ℕ → ℝ≥0 → Ω → ℝ} (hBW : IsCylindricalPreBrownian ℱ (Sum.elim β w) P)
    {τ : ℕ → ℝ≥0} (hτ : Monotone τ) (N K : ℕ) {a₁ a₂ : ℕ → ℕ → Ω → ℝ}
    (ha₁ : ∀ j < N, ∀ k < K, StronglyMeasurable[ℱ (τ j)] (a₁ j k))
    (ha₁₂ : ∀ j < N, ∀ k < K, MemLp (a₁ j k) 2 P)
    (ha₂ : ∀ j < N, ∀ k < K, StronglyMeasurable[ℱ (τ j)] (a₂ j k))
    (ha₂₂ : ∀ j < N, ∀ k < K, MemLp (a₂ j k) 2 P) (t : ℝ≥0) :
    ∫ ω, gridElemInt β τ N K a₁ t ω * gridElemInt w τ N K a₂ t ω ∂P = 0 := by
  let u : ℕ → ℝ≥0 := fun j ↦ max 0 (min t (τ j))
  have hu_mono : Monotone u := fun i j hij ↦ max_le_max_left 0 (min_le_min_left t (hτ hij))
  have hβ : IsCylindricalPreBrownian ℱ β P := hBW.comp_injective Sum.inl_injective
  have hw : IsCylindricalPreBrownian ℱ w P := hBW.comp_injective Sum.inr_injective
  have hexp : (fun ω ↦ gridElemInt β τ N K a₁ t ω * gridElemInt w τ N K a₂ t ω) =
      fun ω ↦ ∑ j₁ ∈ range N, ∑ k₁ ∈ range K, ∑ j₂ ∈ range N, ∑ k₂ ∈ range K,
        (clampedCoeff τ 0 t a₁ j₁ k₁ ω * (β k₁ (u (j₁ + 1)) ω - β k₁ (u j₁) ω)) *
        (clampedCoeff τ 0 t a₂ j₂ k₂ ω * (w k₂ (u (j₂ + 1)) ω - w k₂ (u j₂) ω)) := by
    ext ω
    have h1 := gridElemInt_sub_eq (W := β) hτ N K a₁ (zero_le : (0 : ℝ≥0) ≤ t) ω
    have h2 := gridElemInt_sub_eq (W := w) hτ N K a₂ (zero_le : (0 : ℝ≥0) ≤ t) ω
    rw [gridElemInt_zero, sub_zero] at h1 h2
    rw [h1, h2, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
    rw [Finset.mul_sum]
  rw [hexp]
  have ht1 (j : ℕ) (hj : j < N) (k : ℕ) (hk : k < K) :
      MemLp (fun ω ↦ clampedCoeff τ 0 t a₁ j k ω * (β k (u (j + 1)) ω - β k (u j) ω)) 2 P :=
    (hβ.isFilteredPreBrownianReal k).memLp_mul_sub (hu_mono (Nat.le_succ j))
      (clampedCoeff_stronglyMeasurable (ha₁ j hj k hk)) (clampedCoeff_memLp (ha₁₂ j hj k hk))
  have ht2 (j : ℕ) (hj : j < N) (k : ℕ) (hk : k < K) :
      MemLp (fun ω ↦ clampedCoeff τ 0 t a₂ j k ω * (w k (u (j + 1)) ω - w k (u j) ω)) 2 P :=
    (hw.isFilteredPreBrownianReal k).memLp_mul_sub (hu_mono (Nat.le_succ j))
      (clampedCoeff_stronglyMeasurable (ha₂ j hj k hk)) (clampedCoeff_memLp (ha₂₂ j hj k hk))
  have hint_4 (j₁ : ℕ) (hj₁ : j₁ < N) (k₁ : ℕ) (hk₁ : k₁ < K)
      (j₂ : ℕ) (hj₂ : j₂ < N) (k₂ : ℕ) (hk₂ : k₂ < K) :
      Integrable (fun ω ↦
        (clampedCoeff τ 0 t a₁ j₁ k₁ ω * (β k₁ (u (j₁ + 1)) ω - β k₁ (u j₁) ω)) *
        (clampedCoeff τ 0 t a₂ j₂ k₂ ω * (w k₂ (u (j₂ + 1)) ω - w k₂ (u j₂) ω))) P :=
    (ht1 j₁ hj₁ k₁ hk₁).integrable_mul (ht2 j₂ hj₂ k₂ hk₂)
  rw [integral_finsetSum _ fun j₁ hj₁ ↦ integrable_finsetSum _ fun k₁ hk₁ ↦
    integrable_finsetSum _ fun j₂ hj₂ ↦ integrable_finsetSum _ fun k₂ hk₂ ↦
      hint_4 j₁ (mem_range.1 hj₁) k₁ (mem_range.1 hk₁)
        j₂ (mem_range.1 hj₂) k₂ (mem_range.1 hk₂)]
  refine Finset.sum_eq_zero fun j₁ hj₁ ↦ ?_
  have hj₁' := mem_range.1 hj₁
  rw [integral_finsetSum _ fun k₁ hk₁ ↦ integrable_finsetSum _ fun j₂ hj₂ ↦
    integrable_finsetSum _ fun k₂ hk₂ ↦
      hint_4 j₁ hj₁' k₁ (mem_range.1 hk₁) j₂ (mem_range.1 hj₂) k₂ (mem_range.1 hk₂)]
  refine Finset.sum_eq_zero fun k₁ hk₁ ↦ ?_
  have hk₁' := mem_range.1 hk₁
  rw [integral_finsetSum _ fun j₂ hj₂ ↦ integrable_finsetSum _ fun k₂ hk₂ ↦
    hint_4 j₁ hj₁' k₁ hk₁' j₂ (mem_range.1 hj₂) k₂ (mem_range.1 hk₂)]
  refine Finset.sum_eq_zero fun j₂ hj₂ ↦ ?_
  have hj₂' := mem_range.1 hj₂
  rw [integral_finsetSum _ fun k₂ hk₂ ↦
    hint_4 j₁ hj₁' k₁ hk₁' j₂ hj₂' k₂ (mem_range.1 hk₂)]
  refine Finset.sum_eq_zero fun k₂ hk₂ ↦ ?_
  have hk₂' := mem_range.1 hk₂
  have hsm1 := clampedCoeff_stronglyMeasurable (s := 0) (t := t) (ha₁ j₁ hj₁' k₁ hk₁')
  have hsm2 := clampedCoeff_stronglyMeasurable (s := 0) (t := t) (ha₂ j₂ hj₂' k₂ hk₂')
  have hl21 := clampedCoeff_memLp (τ := τ) (s := 0) (t := t) (ha₁₂ j₁ hj₁' k₁ hk₁')
  have hl22 := clampedCoeff_memLp (τ := τ) (s := 0) (t := t) (ha₂₂ j₂ hj₂' k₂ hk₂')
  rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
  · have hrew : (fun ω ↦ (clampedCoeff τ 0 t a₁ j₁ k₁ ω * (β k₁ (u (j₁ + 1)) ω - β k₁ (u j₁) ω)) *
          (clampedCoeff τ 0 t a₂ j₂ k₂ ω * (w k₂ (u (j₂ + 1)) ω - w k₂ (u j₂) ω))) =
        fun ω ↦ ⟪(Sum.elim β w (Sum.inl k₁) (u (j₁ + 1)) ω -
            Sum.elim β w (Sum.inl k₁) (u j₁) ω) • clampedCoeff τ 0 t a₁ j₁ k₁ ω,
          (Sum.elim β w (Sum.inr k₂) (u (j₂ + 1)) ω -
            Sum.elim β w (Sum.inr k₂) (u j₂) ω) • clampedCoeff τ 0 t a₂ j₂ k₂ ω⟫_ℝ := by
      ext ω; simp [smul_eq_mul]; ring
    rw [hrew]
    exact hBW.integral_inner_smul_sub_eq_zero_of_le (Sum.inl k₁) (Sum.inr k₂)
      (hu_mono (Nat.le_succ j₁)) (hu_mono (Nat.succ_le_of_lt hlt))
      (hu_mono (Nat.le_succ j₂)) hsm1 hsm2
  · have hrew : (fun ω ↦ (clampedCoeff τ 0 t a₁ j₁ k₁ ω * (β k₁ (u (j₁ + 1)) ω - β k₁ (u j₁) ω)) *
          (clampedCoeff τ 0 t a₂ j₁ k₂ ω * (w k₂ (u (j₁ + 1)) ω - w k₂ (u j₁) ω))) =
        fun ω ↦ ⟪(Sum.elim β w (Sum.inl k₁) (u (j₁ + 1)) ω -
            Sum.elim β w (Sum.inl k₁) (u j₁) ω) • clampedCoeff τ 0 t a₁ j₁ k₁ ω,
          (Sum.elim β w (Sum.inr k₂) (u (j₁ + 1)) ω -
            Sum.elim β w (Sum.inr k₂) (u j₁) ω) • clampedCoeff τ 0 t a₂ j₁ k₂ ω⟫_ℝ := by
      ext ω; simp [smul_eq_mul]; ring
    rw [hrew]
    exact hBW.integral_inner_smul_sub_eq_zero_of_ne (Sum.inl_ne_inr)
      (hu_mono (Nat.le_succ j₁)) hsm1 hsm2 hl21 hl22
  · have hrew : (fun ω ↦ (clampedCoeff τ 0 t a₁ j₁ k₁ ω * (β k₁ (u (j₁ + 1)) ω - β k₁ (u j₁) ω)) *
          (clampedCoeff τ 0 t a₂ j₂ k₂ ω * (w k₂ (u (j₂ + 1)) ω - w k₂ (u j₂) ω))) =
        fun ω ↦ ⟪(Sum.elim β w (Sum.inr k₂) (u (j₂ + 1)) ω -
            Sum.elim β w (Sum.inr k₂) (u j₂) ω) • clampedCoeff τ 0 t a₂ j₂ k₂ ω,
          (Sum.elim β w (Sum.inl k₁) (u (j₁ + 1)) ω -
            Sum.elim β w (Sum.inl k₁) (u j₁) ω) • clampedCoeff τ 0 t a₁ j₁ k₁ ω⟫_ℝ := by
      ext ω; simp [smul_eq_mul]; ring
    rw [hrew]
    exact hBW.integral_inner_smul_sub_eq_zero_of_le (Sum.inr k₂) (Sum.inl k₁)
      (hu_mono (Nat.le_succ j₂)) (hu_mono (Nat.succ_le_of_lt hgt))
      (hu_mono (Nat.le_succ j₁)) hsm2 hsm1

/-- Single-cell cross-expectation between an `L⁴` martingale `M` with cross-variation `Φ`
against `W` and an elementary increment `X * (W k v - W k u)` (`u ≤ v ≤ t`). -/
lemma integral_mart_mul_single_cell [IsProbabilityMeasure P]
    {W : ℕ → ℝ≥0 → Ω → ℝ} (hW : IsCylindricalPreBrownian ℱ W P)
    {M : ℝ≥0 → Ω → ℝ} (hM_mart : Martingale M ℱ P) (hM_l4 : ∀ r, MemLp (M r) 4 P)
    {Φ : ℝ≥0 → Ω → ℕ → ℝ} (k : ℕ) {u v t : ℝ≥0} (huv : u ≤ v) (hvt : v ≤ t)
    (hΦ_cont : ∀ᵐ ω ∂P, Continuous (fun r ↦ Φ r ω k))
    (hΦ_int : ∀ r, MemLp (fun ω ↦ ∫ s in Set.Ioc (0 : ℝ≥0) r, Φ s ω k ∂nnvolume) 2 P)
    (hcross : P[fun ω ↦ M v ω * W k v ω - ∫ s in Set.Ioc (0 : ℝ≥0) v, Φ s ω k ∂nnvolume | ℱ u]
      =ᵐ[P] fun ω ↦ M u ω * W k u ω - ∫ s in Set.Ioc (0 : ℝ≥0) u, Φ s ω k ∂nnvolume)
    {X : Ω → ℝ} (hX_sm : StronglyMeasurable[ℱ u] X) (hX_l2 : MemLp X 2 P) :
    ∫ ω, M t ω * (X ω * (W k v ω - W k u ω)) ∂P =
      ∫ ω, X ω * (∫ r in Set.Ioc u v, Φ r ω k ∂nnvolume) ∂P := by
  have hWk := hW.isFilteredPreBrownianReal k
  have hZ_sm : StronglyMeasurable[ℱ v] (fun ω ↦ X ω * (W k v ω - W k u ω)) :=
    (hX_sm.mono (ℱ.mono huv)).mul
      (((hW.stronglyAdapted k).stronglyMeasurable_le le_rfl).sub
        ((hW.stronglyAdapted k).stronglyMeasurable_le huv))
  have hZ_l2 : MemLp (fun ω ↦ X ω * (W k v ω - W k u ω)) 2 P :=
    hWk.memLp_mul_sub huv hX_sm hX_l2
  have hMt_l2 : MemLp (M t) 2 P := (hM_l4 t).mono_exponent (by norm_num)
  have hMv_l2 : MemLp (M v) 2 P := (hM_l4 v).mono_exponent (by norm_num)
  have hMu_l2 : MemLp (M u) 2 P := (hM_l4 u).mono_exponent (by norm_num)
  -- Step 1: replace `M t` by `M v` via `P[M t | ℱ v] =ᵐ[P] M v`
  have hstep1 : ∫ ω, M t ω * (X ω * (W k v ω - W k u ω)) ∂P =
      ∫ ω, M v ω * (X ω * (W k v ω - W k u ω)) ∂P := by
    have hpull := condExp_mul_of_stronglyMeasurable_right (m := ℱ v) hZ_sm
      (hMt_l2.integrable_mul hZ_l2) (hMt_l2.integrable one_le_two)
    have hce : P[fun ω ↦ M t ω * (X ω * (W k v ω - W k u ω)) | ℱ v] =ᵐ[P]
        fun ω ↦ M v ω * (X ω * (W k v ω - W k u ω)) := by
      filter_upwards [hpull, hM_mart.condExp_ae_eq hvt] with ω hp hm
      have hp' : P[fun ω ↦ M t ω * (X ω * (W k v ω - W k u ω)) | ℱ v] ω =
          P[M t | ℱ v] ω * (X ω * (W k v ω - W k u ω)) := hp
      rw [hp', hm]
    rw [← integral_condExp (ℱ.le v), integral_congr_ae hce]
  rw [hstep1]
  -- Step 2: `L²` memberships for products `M * W` via `1/4 + 1/4 = 1/2`
  have hht : (4 : ℝ≥0∞)⁻¹ + (4 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ := by
    have h4 : (4 : ℝ≥0∞) = 2 * 2 := by norm_num
    rw [h4, ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)), ← two_mul,
      ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
  have hWkv_l4 : MemLp (W k v) 4 P := hWk.memLp_eval v (p := 4) (by simp)
  have hWku_l4 : MemLp (W k u) 4 P := hWk.memLp_eval u (p := 4) (by simp)
  have hMvWv_l2 : MemLp (fun ω ↦ M v ω * W k v ω) 2 P :=
    MemLp.fun_mul (hpqr := ⟨hht⟩) (hM_l4 v) hWkv_l4
  have hMuWu_l2 : MemLp (fun ω ↦ M u ω * W k u ω) 2 P :=
    MemLp.fun_mul (hpqr := ⟨hht⟩) (hM_l4 u) hWku_l4
  have hMvWu_l2 : MemLp (fun ω ↦ M v ω * W k u ω) 2 P :=
    MemLp.fun_mul (hpqr := ⟨hht⟩) (hM_l4 v) hWku_l4
  have hIuv_ae : (fun ω ↦ ∫ r in Set.Ioc u v, Φ r ω k ∂nnvolume) =ᵐ[P]
      fun ω ↦ (∫ r in Set.Ioc (0 : ℝ≥0) v, Φ r ω k ∂nnvolume) -
        (∫ r in Set.Ioc (0 : ℝ≥0) u, Φ r ω k ∂nnvolume) := by
    filter_upwards [hΦ_cont] with ω hω
    have hint_v : IntegrableOn (fun r ↦ Φ r ω k) (Set.Ioc (0 : ℝ≥0) v) nnvolume :=
      (hω.continuousOn.integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
    have hsplit : ∫ r in Set.Ioc (0 : ℝ≥0) u, Φ r ω k ∂nnvolume +
        ∫ r in Set.Ioc u v, Φ r ω k ∂nnvolume =
        ∫ r in Set.Ioc (0 : ℝ≥0) v, Φ r ω k ∂nnvolume := by
      have hdisj : Disjoint (Set.Ioc (0 : ℝ≥0) u) (Set.Ioc u v) :=
        Set.disjoint_left.2 fun _ h1 h2 ↦ not_lt.2 h1.2 h2.1
      rw [← setIntegral_union hdisj measurableSet_Ioc
        (hint_v.mono_set (Set.Ioc_subset_Ioc_right huv))
        (hint_v.mono_set (Set.Ioc_subset_Ioc_left (zero_le : (0 : ℝ≥0) ≤ u))),
        Set.Ioc_union_Ioc_eq_Ioc (zero_le : (0 : ℝ≥0) ≤ u) huv]
    linarith
  have hIuv_l2 : MemLp (fun ω ↦ ∫ r in Set.Ioc u v, Φ r ω k ∂nnvolume) 2 P :=
    ((hΦ_int v).sub (hΦ_int u)).ae_eq hIuv_ae.symm
  -- Term A: `∫ X * ((M v - M u) * W k u) = 0`
  have htermA : ∫ ω, X ω * ((M v ω - M u ω) * W k u ω) ∂P = 0 := by
    have hXW_sm : StronglyMeasurable[ℱ u] (fun ω ↦ X ω * W k u ω) :=
      hX_sm.mul ((hW.stronglyAdapted k).stronglyMeasurable_le le_rfl)
    have hprod_int : Integrable (fun ω ↦ (X ω * W k u ω) * (M v ω - M u ω)) P := by
      have h1 : Integrable (fun ω ↦ X ω * (M v ω * W k u ω - M u ω * W k u ω)) P :=
        hX_l2.integrable_mul (hMvWu_l2.sub hMuWu_l2)
      exact h1.congr (.of_forall fun ω ↦ by ring)
    have hrew : (fun ω ↦ X ω * ((M v ω - M u ω) * W k u ω)) =
        fun ω ↦ (X ω * W k u ω) * (M v ω - M u ω) := by ext ω; ring
    rw [hrew, ← integral_condExp (ℱ.le u)]
    have hpull := condExp_mul_of_stronglyMeasurable_left (m := ℱ u) hXW_sm hprod_int
      ((hMv_l2.sub hMu_l2).integrable one_le_two)
    have hMsub : P[fun ω ↦ M v ω - M u ω | ℱ u] =ᵐ[P] fun _ ↦ (0 : ℝ) := by
      filter_upwards [condExp_sub (m := ℱ u) (hMv_l2.integrable one_le_two)
          (hMu_l2.integrable one_le_two), hM_mart.condExp_ae_eq huv] with ω hsub hm
      have hsub' : P[fun ω ↦ M v ω - M u ω | ℱ u] ω = P[M v | ℱ u] ω - P[M u | ℱ u] ω := hsub
      rw [hsub', hm, condExp_of_stronglyMeasurable (ℱ.le u) (hM_mart.stronglyAdapted u)
        (hMu_l2.integrable one_le_two), sub_self]
    have hce0 : P[fun ω ↦ (X ω * W k u ω) * (M v ω - M u ω) | ℱ u] =ᵐ[P] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hpull, hMsub] with ω hp hm
      have hp' : P[fun ω ↦ (X ω * W k u ω) * (M v ω - M u ω) | ℱ u] ω =
          (X ω * W k u ω) * P[fun ω ↦ M v ω - M u ω | ℱ u] ω := hp
      rw [hp', hm, mul_zero]
    rw [integral_congr_ae hce0, integral_zero]
  -- Term B: `∫ X * (M v * W k v - M u * W k u - ∫_{Ioc u v} Φ) = 0`
  have htermB : ∫ ω, X ω * ((M v ω * W k v ω - M u ω * W k u ω) -
      ∫ r in Set.Ioc u v, Φ r ω k ∂nnvolume) ∂P = 0 := by
    let D : Ω → ℝ := fun ω ↦ (M v ω * W k v ω - ∫ r in Set.Ioc (0 : ℝ≥0) v, Φ r ω k ∂nnvolume) -
      (M u ω * W k u ω - ∫ r in Set.Ioc (0 : ℝ≥0) u, Φ r ω k ∂nnvolume)
    have hD_l2 : MemLp D 2 P := (hMvWv_l2.sub (hΦ_int v)).sub (hMuWu_l2.sub (hΦ_int u))
    have hD_ae : (fun ω ↦ X ω * ((M v ω * W k v ω - M u ω * W k u ω) -
          ∫ r in Set.Ioc u v, Φ r ω k ∂nnvolume)) =ᵐ[P] fun ω ↦ X ω * D ω := by
      filter_upwards [hIuv_ae] with ω hω
      dsimp only [D]; rw [hω]; ring
    rw [integral_congr_ae hD_ae, ← integral_condExp (ℱ.le u)]
    have hpull := condExp_mul_of_stronglyMeasurable_left (m := ℱ u) hX_sm
      (hX_l2.integrable_mul hD_l2) (hD_l2.integrable one_le_two)
    have hD_ce : P[D | ℱ u] =ᵐ[P] fun _ ↦ (0 : ℝ) := by
      have hsub := condExp_sub (m := ℱ u)
        ((hMvWv_l2.sub (hΦ_int v)).integrable one_le_two)
        ((hMuWu_l2.sub (hΦ_int u)).integrable one_le_two)
      have hce_u : P[fun ω ↦ M u ω * W k u ω -
            ∫ r in Set.Ioc (0 : ℝ≥0) u, Φ r ω k ∂nnvolume | ℱ u] =ᵐ[P]
          fun ω ↦ M u ω * W k u ω - ∫ r in Set.Ioc (0 : ℝ≥0) u, Φ r ω k ∂nnvolume := by
        have h1 : P[P[fun ω ↦ M v ω * W k v ω -
              ∫ r in Set.Ioc (0 : ℝ≥0) v, Φ r ω k ∂nnvolume | ℱ u] | ℱ u] =ᵐ[P]
            P[fun ω ↦ M v ω * W k v ω -
              ∫ r in Set.Ioc (0 : ℝ≥0) v, Φ r ω k ∂nnvolume | ℱ u] :=
          condExp_condExp_of_le le_rfl (ℱ.le u)
        exact ((condExp_congr_ae hcross).symm.trans h1).trans hcross
      filter_upwards [hsub, hcross, hce_u] with ω hs hc hu
      have hs' : P[D | ℱ u] ω =
          P[fun ω ↦ M v ω * W k v ω - ∫ r in Set.Ioc (0 : ℝ≥0) v, Φ r ω k ∂nnvolume | ℱ u] ω -
          P[fun ω ↦ M u ω * W k u ω - ∫ r in Set.Ioc (0 : ℝ≥0) u, Φ r ω k ∂nnvolume | ℱ u] ω := hs
      rw [hs', hc, hu, sub_self]
    have hce0 : P[fun ω ↦ X ω * D ω | ℱ u] =ᵐ[P] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hpull, hD_ce] with ω hp hd
      have hp' : P[fun ω ↦ X ω * D ω | ℱ u] ω = X ω * P[D | ℱ u] ω := hp
      rw [hp', hd, mul_zero]
    rw [integral_congr_ae hce0, integral_zero]
  -- Combine: `M v * (X * (W v - W u))` into cross-variation + bracket - martingale term
  have halg : (fun ω ↦ M v ω * (X ω * (W k v ω - W k u ω))) =
      fun ω ↦ (X ω * ((M v ω * W k v ω - M u ω * W k u ω) -
          ∫ r in Set.Ioc u v, Φ r ω k ∂nnvolume) +
        X ω * ∫ r in Set.Ioc u v, Φ r ω k ∂nnvolume) -
        X ω * ((M v ω - M u ω) * W k u ω) := by
    ext ω; ring
  have hB_int : Integrable (fun ω ↦ X ω * ((M v ω * W k v ω - M u ω * W k u ω) -
      ∫ r in Set.Ioc u v, Φ r ω k ∂nnvolume)) P :=
    hX_l2.integrable_mul ((hMvWv_l2.sub hMuWu_l2).sub hIuv_l2)
  have hI_int : Integrable (fun ω ↦ X ω * ∫ r in Set.Ioc u v, Φ r ω k ∂nnvolume) P :=
    hX_l2.integrable_mul hIuv_l2
  have hA_int : Integrable (fun ω ↦ X ω * ((M v ω - M u ω) * W k u ω)) P :=
    (hX_l2.integrable_mul (hMvWu_l2.sub hMuWu_l2)).congr
      (.of_forall fun ω ↦ by dsimp only [Pi.mul_apply, Pi.sub_apply]; ring)
  have hBI_int : Integrable (fun ω ↦
      X ω * ((M v ω * W k v ω - M u ω * W k u ω) -
        ∫ r in Set.Ioc u v, Φ r ω k ∂nnvolume) +
      X ω * ∫ r in Set.Ioc u v, Φ r ω k ∂nnvolume) P := hB_int.add hI_int
  rw [halg, integral_sub hBI_int hA_int, integral_add hB_int hI_int,
    htermB, htermA, zero_add, sub_zero]

end GridElemIntegral

/-! ### Section 2: Dyadic Grids, Step Integrands, and Refinement Identities -/

section DyadicGrid

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}

/-- Dyadic time grid `j / 2 ^ m` in `ℝ≥0`. -/
def dyadicGrid (m j : ℕ) : ℝ≥0 := (j : ℝ≥0) / ((2 : ℝ≥0) ^ m)

lemma dyadicGrid_zero (m : ℕ) : dyadicGrid m 0 = 0 := by
  simp [dyadicGrid]

lemma dyadicGrid_strictMono (m : ℕ) : StrictMono (dyadicGrid m) := by
  intro i j hij
  unfold dyadicGrid
  exact div_lt_div_of_pos_right (Nat.cast_lt.2 hij) (by positivity)

lemma dyadicGrid_mono (m : ℕ) : Monotone (dyadicGrid m) :=
  (dyadicGrid_strictMono m).monotone

lemma dyadicGrid_end (m : ℕ) : dyadicGrid m (m * 2 ^ m) = (m : ℝ≥0) := by
  unfold dyadicGrid
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_div_cancel_right₀ _ (by positivity)]

lemma dyadicGrid_refine {m m' : ℕ} (hmm' : m ≤ m') (j : ℕ) :
    dyadicGrid m j = dyadicGrid m' (j * 2 ^ (m' - m)) := by
  unfold dyadicGrid
  have hpow : (2 : ℝ≥0) ^ m' = (2 : ℝ≥0) ^ m * (2 : ℝ≥0) ^ (m' - m) := by
    rw [← pow_add, Nat.add_sub_of_le hmm']
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, hpow,
    mul_div_mul_right _ _ (by positivity)]

/-- Left-endpoint piecewise-constant dyadic step integrand on `(0, m]` and modes `k < m`. -/
def shigaElemStep (Φ : ℝ≥0 → Ω → ℕ → ℝ) (m : ℕ) (r : ℝ≥0) (ω : Ω) (k : ℕ) : ℝ :=
  if k < m then
    ∑ j ∈ range (m * 2 ^ m),
      Set.indicator (Set.Ioc (dyadicGrid m j) (dyadicGrid m (j + 1)))
        (fun _ ↦ Φ (dyadicGrid m j) ω k) r
  else 0

/-- Dyadic elementary cylindrical stochastic integral at level `m`. -/
def shigaElemInt (W : ℕ → ℝ≥0 → Ω → ℝ) (Φ : ℝ≥0 → Ω → ℕ → ℝ)
    (m : ℕ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  gridElemInt W (dyadicGrid m) (m * 2 ^ m) m (fun j k ω ↦ Φ (dyadicGrid m j) ω k) t ω

lemma shigaElemStep_eq_zero_of_ge (Φ : ℝ≥0 → Ω → ℕ → ℝ) {m k : ℕ} (hkm : m ≤ k)
    (r : ℝ≥0) (ω : Ω) :
    shigaElemStep Φ m r ω k = 0 := by
  simp [shigaElemStep, not_lt.2 hkm]

lemma dyadicGrid_Ioc_disjoint (m : ℕ) {i j : ℕ} (hij : i ≠ j) :
    Disjoint (Set.Ioc (dyadicGrid m i) (dyadicGrid m (i + 1)))
      (Set.Ioc (dyadicGrid m j) (dyadicGrid m (j + 1))) := by
  rw [Set.disjoint_left]
  intro r hri hrj
  rcases hij.lt_or_gt with h | h
  · have hle : dyadicGrid m (i + 1) ≤ dyadicGrid m j :=
      dyadicGrid_mono m (Nat.succ_le_of_lt h)
    exact not_lt.2 (hri.2.trans hle) hrj.1
  · have hle : dyadicGrid m (j + 1) ≤ dyadicGrid m i :=
      dyadicGrid_mono m (Nat.succ_le_of_lt h)
    exact not_lt.2 (hrj.2.trans hle) hri.1

lemma shigaElemStep_eq_of_mem_Ioc (Φ : ℝ≥0 → Ω → ℕ → ℝ) {m j k : ℕ}
    (hj : j < m * 2 ^ m) (hk : k < m) {r : ℝ≥0}
    (hr : r ∈ Set.Ioc (dyadicGrid m j) (dyadicGrid m (j + 1))) (ω : Ω) :
    shigaElemStep Φ m r ω k = Φ (dyadicGrid m j) ω k := by
  unfold shigaElemStep
  simp only [hk, ↓reduceIte]
  rw [Finset.sum_eq_single j]
  · simp [Set.indicator_of_mem hr]
  · intro i _ hij
    have hnot : r ∉ Set.Ioc (dyadicGrid m i) (dyadicGrid m (i + 1)) :=
      Set.disjoint_right.1 (dyadicGrid_Ioc_disjoint m hij) hr
    simp [Set.indicator_of_notMem hnot]
  · intro hnot; exact absurd (Finset.mem_range.2 hj) hnot

lemma shigaElemStep_eq_zero_of_gt_end (Φ : ℝ≥0 → Ω → ℕ → ℝ) {m : ℕ} {r : ℝ≥0}
    (hr : (m : ℝ≥0) < r) (ω : Ω) (k : ℕ) :
    shigaElemStep Φ m r ω k = 0 := by
  unfold shigaElemStep
  split_ifs with hk
  · refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hj' : j + 1 ≤ m * 2 ^ m := Nat.succ_le_of_lt (Finset.mem_range.1 hj)
    have hle : dyadicGrid m (j + 1) ≤ (m : ℝ≥0) :=
      (dyadicGrid_mono m hj').trans_eq (dyadicGrid_end m)
    have hnot : r ∉ Set.Ioc (dyadicGrid m j) (dyadicGrid m (j + 1)) :=
      fun h ↦ not_lt.2 (h.2.trans hle) hr
    simp [Set.indicator_of_notMem hnot]
  · rfl

lemma exists_dyadicGrid_mem_Ioc {m : ℕ} {r : ℝ≥0} (hr0 : 0 < r) (hrm : r ≤ (m : ℝ≥0)) :
    ∃ j < m * 2 ^ m, r ∈ Set.Ioc (dyadicGrid m j) (dyadicGrid m (j + 1)) := by
  set c : ℕ := Nat.ceil ((r : ℝ) * (2 : ℝ) ^ m)
  have hpos : (0 : ℝ) < (r : ℝ) * (2 : ℝ) ^ m := mul_pos (NNReal.coe_pos.2 hr0) (by positivity)
  have hc_pos : 0 < c := Nat.ceil_pos.2 hpos
  refine ⟨c - 1, ?_, ?_, ?_⟩
  · have hle : (r : ℝ) * (2 : ℝ) ^ m ≤ ((m * 2 ^ m : ℕ) : ℝ) := by
      push_cast
      exact mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.2 hrm) (by positivity)
    have hc_le : c ≤ m * 2 ^ m := Nat.ceil_le.2 hle
    omega
  · rw [← NNReal.coe_lt_coe]
    have hlt : ((c - 1 : ℕ) : ℝ) < (r : ℝ) * (2 : ℝ) ^ m := by
      have h1 : (c - 1 : ℕ) < c := Nat.sub_lt hc_pos zero_lt_one
      exact (Nat.lt_ceil).1 h1
    change ((c - 1 : ℕ) : ℝ) / (2 : ℝ) ^ m < (r : ℝ)
    exact (div_lt_iff₀ (by positivity)).2 hlt
  · rw [← NNReal.coe_le_coe]
    have hsucc : c - 1 + 1 = c := Nat.sub_add_cancel hc_pos
    rw [hsucc]
    change (r : ℝ) ≤ (c : ℝ) / (2 : ℝ) ^ m
    exact (le_div_iff₀ (by positivity)).2 (Nat.le_ceil _)

/-- Pointwise convergence of the dyadic step integrand at every `r > 0` for continuous `Φ · ω k`. -/
lemma tendsto_shigaElemStep_of_continuous {Φ : ℝ≥0 → Ω → ℕ → ℝ} {ω : Ω} {k : ℕ}
    (hcont : Continuous (fun s ↦ Φ s ω k)) {r : ℝ≥0} (hr0 : 0 < r) :
    Tendsto (fun m ↦ shigaElemStep Φ m r ω k) atTop (𝓝 (Φ r ω k)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.1 (hcont.continuousAt (x := r)) ε hε
  obtain ⟨M₁, hM₁⟩ := exists_nat_gt (max (r : ℝ) (k : ℝ))
  obtain ⟨M₂, hM₂⟩ := exists_nat_gt (1 / δ)
  refine ⟨max M₁ M₂, fun m hm ↦ ?_⟩
  have hm1 : M₁ ≤ m := (le_max_left _ _).trans hm
  have hm2 : M₂ ≤ m := (le_max_right _ _).trans hm
  have hrm : r ≤ (m : ℝ≥0) := by
    rw [← NNReal.coe_le_coe, NNReal.coe_natCast]
    have : (r : ℝ) < (M₁ : ℝ) := (le_max_left _ _).trans_lt hM₁
    have : (M₁ : ℝ) ≤ (m : ℝ) := Nat.cast_le.2 hm1
    linarith
  have hkm : k < m := by
    have : (k : ℝ) < (M₁ : ℝ) := (le_max_right _ _).trans_lt hM₁
    have : (M₁ : ℝ) ≤ (m : ℝ) := Nat.cast_le.2 hm1
    exact_mod_cast (show (k : ℝ) < (m : ℝ) by linarith)
  obtain ⟨j, hj, hr_mem⟩ := exists_dyadicGrid_mem_Ioc hr0 hrm
  rw [shigaElemStep_eq_of_mem_Ioc Φ hj hkm hr_mem ω]
  refine hball ?_
  rw [NNReal.dist_eq, abs_of_nonpos (sub_nonpos.2 (NNReal.coe_le_coe.2 hr_mem.1.le)), neg_sub]
  have hstep : (r : ℝ) - (dyadicGrid m j : ℝ) ≤ 1 / (2 : ℝ) ^ m := by
    have h1 : (r : ℝ) ≤ (dyadicGrid m (j + 1) : ℝ) := NNReal.coe_le_coe.2 hr_mem.2
    have h2 : (dyadicGrid m (j + 1) : ℝ) - (dyadicGrid m j : ℝ) = 1 / (2 : ℝ) ^ m := by
      change (((j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m) - ((j : ℝ) / (2 : ℝ) ^ m) = 1 / (2 : ℝ) ^ m
      push_cast; ring
    linarith
  have h2m : (m : ℝ) < (2 : ℝ) ^ m := by
    exact_mod_cast Nat.lt_two_pow_self (n := m)
  have hlt : 1 / (2 : ℝ) ^ m < δ := by
    rw [div_lt_iff₀ (by positivity)]
    have h1 : 1 / δ < (M₂ : ℝ) := hM₂
    have h2 : (M₂ : ℝ) ≤ (m : ℝ) := Nat.cast_le.2 hm2
    have h3 : 1 / δ < (2 : ℝ) ^ m := by linarith
    exact (div_lt_iff₀ hδ).1 h3 |>.trans_eq (mul_comm _ _)
  exact hstep.trans_lt hlt

/-- Exact time-integral formula for `shigaElemStep` on `(s, t]`. -/
lemma setIntegral_shigaElemStep_eq (Φ : ℝ≥0 → Ω → ℕ → ℝ) (m k : ℕ) {s t : ℝ≥0}
    (hst : s ≤ t) (ω : Ω) :
    ∫ r in Set.Ioc s t, shigaElemStep Φ m r ω k ∂nnvolume =
      if k < m then
        ∑ j ∈ range (m * 2 ^ m),
          ((max s (min t (dyadicGrid m (j + 1))) : ℝ) -
            (max s (min t (dyadicGrid m j)) : ℝ)) *
            clampedCoeff (dyadicGrid m) s t (fun j k ω ↦ Φ (dyadicGrid m j) ω k) j k ω
      else 0 := by
  unfold shigaElemStep
  split_ifs with hk
  · have hint_j (j : ℕ) : IntegrableOn
        (Set.indicator (Set.Ioc (dyadicGrid m j) (dyadicGrid m (j + 1)))
          (fun _ ↦ Φ (dyadicGrid m j) ω k)) (Set.Ioc s t) nnvolume := by
      have hmeas_lt : nnvolume (Set.Ioc s t) ≠ ⊤ := by
        rw [TauCeti.nnvolume_Ioc]; exact ENNReal.coe_ne_top
      exact (integrableOn_const (hs := hmeas_lt)).indicator measurableSet_Ioc
    rw [integral_finsetSum _ fun j _ ↦ hint_j j]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [setIntegral_indicator measurableSet_Ioc, Set.inter_comm, Ioc_inter_Ioc_eq_clamp,
      setIntegral_const, smul_eq_mul, Measure.real_def, TauCeti.nnvolume_Ioc, ENNReal.coe_toReal]
    have hstep : max s (min t (dyadicGrid m j)) ≤ max s (min t (dyadicGrid m (j + 1))) :=
      max_le_max_left s (min_le_min_left t (dyadicGrid_mono m (Nat.le_succ j)))
    rw [NNReal.coe_sub hstep]
    unfold clampedCoeff
    by_cases hle : dyadicGrid m j ≤ max s (min t (dyadicGrid m j))
    · simp only [hle, ↓reduceIte, NNReal.coe_max, NNReal.coe_min]
    · simp only [hle, ↓reduceIte, mul_zero]
      have hgt : t < dyadicGrid m j := by
        by_contra h
        push Not at h
        exact hle ((min_eq_right h).symm.trans_le (le_max_right _ _))
      have hgt1 : t ≤ dyadicGrid m (j + 1) := hgt.le.trans (dyadicGrid_mono m (Nat.le_succ j))
      simp [min_eq_left hgt.le, min_eq_left hgt1, max_eq_right hst]
  · simp

/-- Exact time-integral formula for `(shigaElemStep)^2` on `(s, t]`. -/
lemma setIntegral_shigaElemStep_sq_eq (Φ : ℝ≥0 → Ω → ℕ → ℝ) (m k : ℕ) {s t : ℝ≥0}
    (hst : s ≤ t) (ω : Ω) :
    ∫ r in Set.Ioc s t, (shigaElemStep Φ m r ω k) ^ 2 ∂nnvolume =
      if k < m then
        ∑ j ∈ range (m * 2 ^ m),
          ((max s (min t (dyadicGrid m (j + 1))) : ℝ) -
            (max s (min t (dyadicGrid m j)) : ℝ)) *
            (clampedCoeff (dyadicGrid m) s t (fun j k ω ↦ Φ (dyadicGrid m j) ω k) j k ω) ^ 2
      else 0 := by
  have hsq : (fun r ↦ (shigaElemStep Φ m r ω k) ^ 2) =
      fun r ↦ shigaElemStep (fun s ω k ↦ (Φ s ω k) ^ 2) m r ω k := by
    ext r
    unfold shigaElemStep
    split_ifs with hk
    · by_cases hex : ∃ j ∈ range (m * 2 ^ m),
          r ∈ Set.Ioc (dyadicGrid m j) (dyadicGrid m (j + 1))
      · rcases hex with ⟨j₀, hj₀, hr₀⟩
        have h1 : (∑ j ∈ range (m * 2 ^ m),
            Set.indicator (Set.Ioc (dyadicGrid m j) (dyadicGrid m (j + 1)))
              (fun _ ↦ Φ (dyadicGrid m j) ω k) r) = Φ (dyadicGrid m j₀) ω k := by
          rw [Finset.sum_eq_single j₀]
          · simp [Set.indicator_of_mem hr₀]
          · intro i _ hij
            simp [Set.indicator_of_notMem
              (Set.disjoint_right.1 (dyadicGrid_Ioc_disjoint m hij) hr₀)]
          · intro hnot; exact absurd hj₀ hnot
        have h2 : (∑ j ∈ range (m * 2 ^ m),
            Set.indicator (Set.Ioc (dyadicGrid m j) (dyadicGrid m (j + 1)))
              (fun _ ↦ (Φ (dyadicGrid m j) ω k) ^ 2) r) = (Φ (dyadicGrid m j₀) ω k) ^ 2 := by
          rw [Finset.sum_eq_single j₀]
          · simp [Set.indicator_of_mem hr₀]
          · intro i _ hij
            simp [Set.indicator_of_notMem
              (Set.disjoint_right.1 (dyadicGrid_Ioc_disjoint m hij) hr₀)]
          · intro hnot; exact absurd hj₀ hnot
        rw [h1, h2]
      · push Not at hex
        have h1 : (∑ j ∈ range (m * 2 ^ m),
            Set.indicator (Set.Ioc (dyadicGrid m j) (dyadicGrid m (j + 1)))
              (fun _ ↦ Φ (dyadicGrid m j) ω k) r) = 0 :=
          Finset.sum_eq_zero fun j hj ↦ by simp [Set.indicator_of_notMem (hex j hj)]
        have h2 : (∑ j ∈ range (m * 2 ^ m),
            Set.indicator (Set.Ioc (dyadicGrid m j) (dyadicGrid m (j + 1)))
              (fun _ ↦ (Φ (dyadicGrid m j) ω k) ^ 2) r) = 0 :=
          Finset.sum_eq_zero fun j hj ↦ by simp [Set.indicator_of_notMem (hex j hj)]
        rw [h1, h2, zero_pow (by norm_num)]
    · simp
  rw [hsq, setIntegral_shigaElemStep_eq _ m k hst ω]
  split_ifs with hk
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1
    unfold clampedCoeff
    split_ifs <;> simp
  · rfl

/-- Coefficient representing `shigaElemStep Φ m' - shigaElemStep Φ m` on the finer `m'`-dyadic
grid (`m ≤ m'`). -/
def dyadicDiffCoeff (Φ : ℝ≥0 → Ω → ℕ → ℝ) (m m' : ℕ) (j' k : ℕ) (ω : Ω) : ℝ :=
  Φ (dyadicGrid m' j') ω k -
    if k < m ∧ j' / 2 ^ (m' - m) < m * 2 ^ m then
      Φ (dyadicGrid m (j' / 2 ^ (m' - m))) ω k
    else 0

lemma dyadicDiffCoeff_stronglyMeasurable {Φ : ℝ≥0 → Ω → ℕ → ℝ}
    (hΦ_sm : ∀ r k, StronglyMeasurable[ℱ r] (fun ω ↦ Φ r ω k))
    {m m' : ℕ} (hmm' : m ≤ m') (j' k : ℕ) :
    StronglyMeasurable[ℱ (dyadicGrid m' j')] (dyadicDiffCoeff Φ m m' j' k) := by
  unfold dyadicDiffCoeff
  refine (hΦ_sm _ k).sub ?_
  split_ifs with h
  · have hle : dyadicGrid m (j' / 2 ^ (m' - m)) ≤ dyadicGrid m' j' := by
      rw [dyadicGrid_refine hmm']
      exact dyadicGrid_mono m' (Nat.div_mul_le_self j' (2 ^ (m' - m)))
    exact (hΦ_sm _ k).mono (ℱ.mono hle)
  · exact stronglyMeasurable_const

lemma dyadicDiffCoeff_memLp {Φ : ℝ≥0 → Ω → ℕ → ℝ}
    (hΦ_l2 : ∀ r k, MemLp (fun ω ↦ Φ r ω k) 2 P) (m m' j' k : ℕ) :
    MemLp (dyadicDiffCoeff Φ m m' j' k) 2 P := by
  unfold dyadicDiffCoeff
  refine (hΦ_l2 _ k).sub ?_
  split_ifs
  · exact hΦ_l2 _ k
  · exact MemLp.zero

/-- Refinement difference identity for `shigaElemInt` (`m ≤ m'`):
`shigaElemInt W Φ m' t - shigaElemInt W Φ m t` equals
`gridElemInt W (dyadicGrid m') (m' * 2^m') m' (dyadicDiffCoeff Φ m m') t`. -/
lemma shigaElemInt_sub_eq_gridElemInt
    (W : ℕ → ℝ≥0 → Ω → ℝ) (Φ : ℝ≥0 → Ω → ℕ → ℝ)
    {m m' : ℕ} (hmm' : m ≤ m') (t : ℝ≥0) (ω : Ω) :
    shigaElemInt W Φ m' t ω - shigaElemInt W Φ m t ω =
      gridElemInt W (dyadicGrid m') (m' * 2 ^ m') m' (dyadicDiffCoeff Φ m m') t ω := by
  set d : ℕ := 2 ^ (m' - m)
  have hd_pos : 0 < d := by positivity
  -- Rewrite `shigaElemInt W Φ m t ω` on the `m'`-dyadic grid
  have hcoarse : shigaElemInt W Φ m t ω =
      ∑ j' ∈ range (m' * 2 ^ m'), ∑ k ∈ range m',
        (if k < m ∧ j' / d < m * 2 ^ m then Φ (dyadicGrid m (j' / d)) ω k else 0) *
          (W k (min t (dyadicGrid m' (j' + 1))) ω - W k (min t (dyadicGrid m' j')) ω) := by
    have hprod : (m * 2 ^ m) * d = m * 2 ^ m' := by
      rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hmm']
    have hle_N : m * 2 ^ m' ≤ m' * 2 ^ m' := Nat.mul_le_mul_right _ hmm'
    unfold shigaElemInt gridElemInt
    -- Split each coarse step `q` into `d` fine steps
    have hstep_split : ∀ q ∈ range (m * 2 ^ m),
        ∑ k ∈ range m, Φ (dyadicGrid m q) ω k *
          (W k (min t (dyadicGrid m (q + 1))) ω - W k (min t (dyadicGrid m q)) ω) =
        ∑ r ∈ range d, ∑ k ∈ range m, Φ (dyadicGrid m q) ω k *
          (W k (min t (dyadicGrid m' (q * d + r + 1))) ω -
            W k (min t (dyadicGrid m' (q * d + r))) ω) := fun q _ ↦ by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Finset.mul_sum]
      congr 1
      have htele := Finset.sum_range_sub
        (fun r ↦ W k (min t (dyadicGrid m' (q * d + r))) ω) d
      rw [add_zero, show q * d + d = (q + 1) * d by ring,
        ← dyadicGrid_refine hmm' (q + 1), ← dyadicGrid_refine hmm' q] at htele
      simpa only [add_assoc] using htele.symm
    rw [Finset.sum_congr rfl hstep_split, ← Finset.sum_product']
    -- Reindex `(q, r) ∈ range (m * 2^m) ×ˢ range d` to `j' = q * d + r ∈ range (m * 2^m')`
    have hbij : ∑ p ∈ range (m * 2 ^ m) ×ˢ range d, ∑ k ∈ range m,
          Φ (dyadicGrid m p.1) ω k *
            (W k (min t (dyadicGrid m' (p.1 * d + p.2 + 1))) ω -
              W k (min t (dyadicGrid m' (p.1 * d + p.2))) ω) =
        ∑ j' ∈ range (m * 2 ^ m'), ∑ k ∈ range m,
          Φ (dyadicGrid m (j' / d)) ω k *
            (W k (min t (dyadicGrid m' (j' + 1))) ω - W k (min t (dyadicGrid m' j')) ω) := by
      refine Finset.sum_nbij (fun p ↦ p.1 * d + p.2) ?_ ?_ ?_ ?_
      · intro p hp
        rcases mem_product.1 hp with ⟨hp1, hp2⟩
        rw [Finset.mem_range] at hp1 hp2 ⊢
        have : p.1 * d + p.2 < (p.1 + 1) * d := by nlinarith
        have : (p.1 + 1) * d ≤ (m * 2 ^ m) * d := Nat.mul_le_mul_right d hp1
        omega
      · intro p₁ hp₁ p₂ hp₂ heq
        rcases mem_product.1 hp₁ with ⟨_, h1⟩
        rcases mem_product.1 hp₂ with ⟨_, h2⟩
        rw [Finset.mem_range] at h1 h2
        dsimp only at heq
        have hq : p₁.1 = p₂.1 := by
          have h1' : (p₁.1 * d + p₁.2) / d = p₁.1 := by
            rw [mul_comm p₁.1 d, Nat.mul_add_div hd_pos, Nat.div_eq_of_lt h1, add_zero]
          have h2' : (p₂.1 * d + p₂.2) / d = p₂.1 := by
            rw [mul_comm p₂.1 d, Nat.mul_add_div hd_pos, Nat.div_eq_of_lt h2, add_zero]
          rw [← h1', ← h2', heq]
        have hr : p₁.2 = p₂.2 := by nlinarith
        exact Prod.ext hq hr
      · intro j' hj'
        rw [Finset.mem_coe, Finset.mem_range] at hj'
        refine ⟨(j' / d, j' % d), ?_, ?_⟩
        · rw [Finset.mem_coe, mem_product, Finset.mem_range, Finset.mem_range]
          exact ⟨(Nat.div_lt_iff_lt_mul hd_pos).2 (by omega), Nat.mod_lt j' hd_pos⟩
        · dsimp only
          rw [mul_comm (j' / d) d, Nat.div_add_mod]
      · intro p hp
        rcases mem_product.1 hp with ⟨_, hp2⟩
        rw [Finset.mem_range] at hp2
        have hq : (p.1 * d + p.2) / d = p.1 := by
          rw [mul_comm p.1 d, Nat.mul_add_div hd_pos, Nat.div_eq_of_lt hp2, add_zero]
        rw [hq]
    rw [hbij]
    -- Extend `range (m * 2^m')` to `range (m' * 2^m')` and `range m` to `range m'`
    rw [← Finset.sum_subset (Finset.range_mono hle_N)]
    · refine Finset.sum_congr rfl fun j' hj' ↦ ?_
      have hj_div : j' / d < m * 2 ^ m :=
        (Nat.div_lt_iff_lt_mul hd_pos).2 (by rw [hprod]; exact Finset.mem_range.1 hj')
      rw [← Finset.sum_subset (Finset.range_mono hmm')]
      · refine Finset.sum_congr rfl fun k hk ↦ ?_
        simp [Finset.mem_range.1 hk, hj_div]
      · intro k _ hk_not
        have : ¬ k < m := fun h ↦ hk_not (Finset.mem_range.2 h)
        simp [this]
    · intro j' _ hj_not
      have hge : m * 2 ^ m' ≤ j' := not_lt.1 (fun h ↦ hj_not (Finset.mem_range.2 h))
      have hdiv_ge : ¬ j' / d < m * 2 ^ m := by
        rw [not_lt, Nat.le_div_iff_mul_le hd_pos, hprod]
        exact hge
      refine Finset.sum_eq_zero fun k _ ↦ by simp [hdiv_ge]
  unfold shigaElemInt gridElemInt at hcoarse ⊢
  unfold dyadicDiffCoeff
  rw [hcoarse, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j' _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ by ring

/-- Exact time-integral identity for the squared difference of two dyadic step integrands
(`m ≤ m'`). -/
lemma setIntegral_sum_sq_shigaElemStep_sub (Φ : ℝ≥0 → Ω → ℕ → ℝ) {m m' : ℕ}
    (hmm' : m ≤ m') (t : ℝ≥0) (ω : Ω) :
    ∫ r in Set.Ioc (0 : ℝ≥0) t,
      (∑ k ∈ range m', (shigaElemStep Φ m' r ω k - shigaElemStep Φ m r ω k) ^ 2) ∂nnvolume =
      ∑ j' ∈ range (m' * 2 ^ m'),
        ((max 0 (min t (dyadicGrid m' (j' + 1))) : ℝ) -
          (max 0 (min t (dyadicGrid m' j')) : ℝ)) *
          ∑ k ∈ range m',
            (clampedCoeff (dyadicGrid m') 0 t (dyadicDiffCoeff Φ m m') j' k ω) ^ 2 := by
  set d : ℕ := 2 ^ (m' - m)
  have hd_pos : 0 < d := by positivity
  -- On every `r ∈ (0, t]`, `step m' r k - step m r k` matches `shigaElemStep (dyadicDiffCoeff)`
  have hpt : ∀ k < m', ∀ r : ℝ≥0,
      shigaElemStep Φ m' r ω k - shigaElemStep Φ m r ω k =
        ∑ j' ∈ range (m' * 2 ^ m'),
          Set.indicator (Set.Ioc (dyadicGrid m' j') (dyadicGrid m' (j' + 1)))
            (fun _ ↦ dyadicDiffCoeff Φ m m' j' k ω) r := fun k hk r ↦ by
    by_cases hex : ∃ j' ∈ range (m' * 2 ^ m'),
        r ∈ Set.Ioc (dyadicGrid m' j') (dyadicGrid m' (j' + 1))
    · rcases hex with ⟨j', hj', hr'⟩
      have h1 : shigaElemStep Φ m' r ω k = Φ (dyadicGrid m' j') ω k :=
        shigaElemStep_eq_of_mem_Ioc Φ (Finset.mem_range.1 hj') hk hr' ω
      have h2 : shigaElemStep Φ m r ω k =
          if k < m ∧ j' / d < m * 2 ^ m then Φ (dyadicGrid m (j' / d)) ω k else 0 := by
        by_cases hcond : k < m ∧ j' / d < m * 2 ^ m
        · simp only [hcond]
          have hlo : dyadicGrid m (j' / d) ≤ dyadicGrid m' j' := by
            rw [dyadicGrid_refine hmm']
            exact dyadicGrid_mono m' (Nat.div_mul_le_self j' d)
          have hhi : dyadicGrid m' (j' + 1) ≤ dyadicGrid m (j' / d + 1) := by
            rw [dyadicGrid_refine hmm']
            apply dyadicGrid_mono m'
            change j' + 1 ≤ (j' / d + 1) * d
            have := Nat.lt_div_mul_add (a := j') hd_pos
            nlinarith
          exact shigaElemStep_eq_of_mem_Ioc Φ hcond.2 hcond.1
            ⟨hlo.trans_lt hr'.1, hr'.2.trans hhi⟩ ω
        · simp only [hcond, ↓reduceIte]
          by_cases hkm : k < m
          · have hge : m * 2 ^ m ≤ j' / d := not_lt.1 fun h ↦ hcond ⟨hkm, h⟩
            have hgt : (m : ℝ≥0) < r := by
              have hm_le : (m : ℝ≥0) ≤ dyadicGrid m' j' := by
                rw [← dyadicGrid_end m, dyadicGrid_refine hmm']
                exact dyadicGrid_mono m' ((Nat.le_div_iff_mul_le hd_pos).1 hge)
              exact hm_le.trans_lt hr'.1
            exact shigaElemStep_eq_zero_of_gt_end Φ hgt ω k
          · exact shigaElemStep_eq_zero_of_ge Φ (not_lt.1 hkm) r ω
      have hrhs : (∑ i ∈ range (m' * 2 ^ m'),
          Set.indicator (Set.Ioc (dyadicGrid m' i) (dyadicGrid m' (i + 1)))
            (fun _ ↦ dyadicDiffCoeff Φ m m' i k ω) r) = dyadicDiffCoeff Φ m m' j' k ω := by
        rw [Finset.sum_eq_single j']
        · simp [Set.indicator_of_mem hr']
        · intro i _ hij
          simp [Set.indicator_of_notMem
            (Set.disjoint_right.1 (dyadicGrid_Ioc_disjoint m' hij) hr')]
        · intro hnot; exact absurd hj' hnot
      rw [h1, h2, hrhs]; rfl
    · push Not at hex
      have hrhs : (∑ j' ∈ range (m' * 2 ^ m'),
          Set.indicator (Set.Ioc (dyadicGrid m' j') (dyadicGrid m' (j' + 1)))
            (fun _ ↦ dyadicDiffCoeff Φ m m' j' k ω) r) = 0 :=
        Finset.sum_eq_zero fun j' hj' ↦ by simp [Set.indicator_of_notMem (hex j' hj')]
      rw [hrhs]
      have hm'_zero : shigaElemStep Φ m' r ω k = 0 := by
        unfold shigaElemStep; simp only [hk, ↓reduceIte]
        exact Finset.sum_eq_zero fun j' hj' ↦ by simp [Set.indicator_of_notMem (hex j' hj')]
      have hm_zero : shigaElemStep Φ m r ω k = 0 := by
        rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ r) with hr0 | hr0
        · rw [← hr0]
          unfold shigaElemStep; split_ifs
          · refine Finset.sum_eq_zero fun j _ ↦ ?_
            have : (0 : ℝ≥0) ∉ Set.Ioc (dyadicGrid m j) (dyadicGrid m (j + 1)) :=
              fun h ↦ not_lt.2 (zero_le : (0 : ℝ≥0) ≤ dyadicGrid m j) h.1
            exact Set.indicator_of_notMem this _
          · rfl
        · by_cases hrm : r ≤ (m : ℝ≥0)
          · have hrm' : r ≤ (m' : ℝ≥0) := hrm.trans (Nat.cast_le.2 hmm')
            obtain ⟨j', hj', hr'⟩ := exists_dyadicGrid_mem_Ioc hr0 hrm'
            exact absurd hr' (hex j' (Finset.mem_range.2 hj'))
          · exact shigaElemStep_eq_zero_of_gt_end Φ (lt_of_not_ge hrm) ω k
      rw [hm'_zero, hm_zero, sub_self]
  -- Integrate each mode `k < m'` using pairwise disjointness of `m'`-dyadic cells
  have hmode (k : ℕ) (hk : k < m') :
      IntegrableOn (fun r ↦ (shigaElemStep Φ m' r ω k - shigaElemStep Φ m r ω k) ^ 2)
        (Set.Ioc (0 : ℝ≥0) t) nnvolume ∧
      ∫ r in Set.Ioc (0 : ℝ≥0) t,
          (shigaElemStep Φ m' r ω k - shigaElemStep Φ m r ω k) ^ 2 ∂nnvolume =
        ∑ j' ∈ range (m' * 2 ^ m'),
          ((max 0 (min t (dyadicGrid m' (j' + 1))) : ℝ) -
            (max 0 (min t (dyadicGrid m' j')) : ℝ)) *
            (clampedCoeff (dyadicGrid m') 0 t (dyadicDiffCoeff Φ m m') j' k ω) ^ 2 := by
    have hsq_eq : (fun r ↦ (shigaElemStep Φ m' r ω k - shigaElemStep Φ m r ω k) ^ 2) =
        fun r ↦ ∑ j' ∈ range (m' * 2 ^ m'),
          Set.indicator (Set.Ioc (dyadicGrid m' j') (dyadicGrid m' (j' + 1)))
            (fun _ ↦ (dyadicDiffCoeff Φ m m' j' k ω) ^ 2) r := by
      ext r
      rw [hpt k hk r]
      by_cases hex : ∃ j' ∈ range (m' * 2 ^ m'),
          r ∈ Set.Ioc (dyadicGrid m' j') (dyadicGrid m' (j' + 1))
      · rcases hex with ⟨j', hj', hr'⟩
        rw [Finset.sum_eq_single j', Finset.sum_eq_single j']
        · simp [Set.indicator_of_mem hr']
        · intro i _ hij
          simp [Set.indicator_of_notMem
            (Set.disjoint_right.1 (dyadicGrid_Ioc_disjoint m' hij) hr')]
        · intro hnot; exact absurd hj' hnot
        · intro i _ hij
          simp [Set.indicator_of_notMem
            (Set.disjoint_right.1 (dyadicGrid_Ioc_disjoint m' hij) hr')]
        · intro hnot; exact absurd hj' hnot
      · push Not at hex
        have h1 : (∑ j' ∈ range (m' * 2 ^ m'),
            Set.indicator (Set.Ioc (dyadicGrid m' j') (dyadicGrid m' (j' + 1)))
              (fun _ ↦ dyadicDiffCoeff Φ m m' j' k ω) r) = 0 :=
          Finset.sum_eq_zero fun j' hj' ↦ by simp [Set.indicator_of_notMem (hex j' hj')]
        have h2 : (∑ j' ∈ range (m' * 2 ^ m'),
            Set.indicator (Set.Ioc (dyadicGrid m' j') (dyadicGrid m' (j' + 1)))
              (fun _ ↦ (dyadicDiffCoeff Φ m m' j' k ω) ^ 2) r) = 0 :=
          Finset.sum_eq_zero fun j' hj' ↦ by simp [Set.indicator_of_notMem (hex j' hj')]
        rw [h1, h2, zero_pow (by norm_num)]
    have hmeas_lt : nnvolume (Set.Ioc (0 : ℝ≥0) t) ≠ ⊤ := by
      rw [TauCeti.nnvolume_Ioc]; exact ENNReal.coe_ne_top
    have hint_j (j' : ℕ) : IntegrableOn
        (Set.indicator (Set.Ioc (dyadicGrid m' j') (dyadicGrid m' (j' + 1)))
          (fun _ ↦ (dyadicDiffCoeff Φ m m' j' k ω) ^ 2)) (Set.Ioc (0 : ℝ≥0) t) nnvolume :=
      (integrableOn_const (hs := hmeas_lt)).indicator measurableSet_Ioc
    rw [hsq_eq]
    refine ⟨integrable_finsetSum _ fun j' _ ↦ hint_j j', ?_⟩
    rw [integral_finsetSum _ fun j' _ ↦ hint_j j']
    refine Finset.sum_congr rfl fun j' _ ↦ ?_
    rw [setIntegral_indicator measurableSet_Ioc, Set.inter_comm, Ioc_inter_Ioc_eq_clamp,
      setIntegral_const, smul_eq_mul, Measure.real_def, TauCeti.nnvolume_Ioc, ENNReal.coe_toReal]
    have hstep : max 0 (min t (dyadicGrid m' j')) ≤ max 0 (min t (dyadicGrid m' (j' + 1))) :=
      max_le_max_left 0 (min_le_min_left t (dyadicGrid_mono m' (Nat.le_succ j')))
    rw [NNReal.coe_sub hstep]
    unfold clampedCoeff
    by_cases hle : dyadicGrid m' j' ≤ max 0 (min t (dyadicGrid m' j'))
    · simp only [hle, ↓reduceIte, NNReal.coe_max, NNReal.coe_min, NNReal.coe_zero]
    · simp only [hle, ↓reduceIte, zero_pow (by norm_num : 2 ≠ 0), mul_zero]
      have hgt : t < dyadicGrid m' j' := by
        by_contra h
        push Not at h
        exact hle ((min_eq_right h).symm.trans_le (le_max_right _ _))
      have hgt1 : t ≤ dyadicGrid m' (j' + 1) := hgt.le.trans (dyadicGrid_mono m' (Nat.le_succ j'))
      simp [min_eq_left hgt.le, min_eq_left hgt1]
  rw [integral_finsetSum _ fun k hk ↦ (hmode k (Finset.mem_range.1 hk)).1]
  rw [Finset.sum_congr rfl fun k hk ↦ (hmode k (Finset.mem_range.1 hk)).2, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j' _ ↦ by rw [Finset.mul_sum]

lemma clampedCoeff_of_le {τ : ℕ → ℝ≥0} {s t : ℝ≥0} {a : ℕ → ℕ → Ω → ℝ} {j k : ℕ} {ω : Ω}
    (h : τ j ≤ max s (min t (τ j))) : clampedCoeff τ s t a j k ω = a j k ω := by
  simp [clampedCoeff, h]

lemma dyadicGrid_succ_sub (m j : ℕ) :
    (dyadicGrid m (j + 1) : ℝ) - (dyadicGrid m j : ℝ) = 1 / (2 : ℝ) ^ m := by
  simp only [dyadicGrid, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_pow,
    NNReal.coe_ofNat, Nat.cast_add, Nat.cast_one, NNReal.coe_add, NNReal.coe_one]; ring

@[simp] lemma shigaElemInt_zero (W : ℕ → ℝ≥0 → Ω → ℝ) (Φ : ℝ≥0 → Ω → ℕ → ℝ) (m : ℕ) (ω : Ω) :
    shigaElemInt W Φ m 0 ω = 0 := gridElemInt_zero _ _ _ _ _ _

@[simp] lemma shigaElemStep_zero (Φ : ℝ≥0 → Ω → ℕ → ℝ) (r : ℝ≥0) (ω : Ω) (k : ℕ) :
    shigaElemStep Φ 0 r ω k = 0 := by simp [shigaElemStep]

lemma shigaElemStep_congr {Φ₁ Φ₂ : ℝ≥0 → Ω → ℕ → ℝ} {m : ℕ} {r : ℝ≥0} {ω : Ω} {k : ℕ}
    (h : ∀ j < m * 2 ^ m, Φ₁ (dyadicGrid m j) ω k = Φ₂ (dyadicGrid m j) ω k) :
    shigaElemStep Φ₁ m r ω k = shigaElemStep Φ₂ m r ω k := by
  unfold shigaElemStep; split_ifs
  · exact Finset.sum_congr rfl fun j hj ↦ by simp [h j (Finset.mem_range.1 hj)]
  · rfl

lemma shigaElemStep_eq_zero_of_forall_notMem (Φ : ℝ≥0 → Ω → ℕ → ℝ) {m : ℕ} {r : ℝ≥0} {ω : Ω}
    {k : ℕ} (h : ∀ j ∈ range (m * 2 ^ m), r ∉ Set.Ioc (dyadicGrid m j) (dyadicGrid m (j + 1))) :
    shigaElemStep Φ m r ω k = 0 := by
  unfold shigaElemStep; split_ifs
  · exact Finset.sum_eq_zero fun j hj ↦ by simp [Set.indicator_of_notMem (h j hj)]
  · rfl

lemma measurable_shigaElemStep (Φ : ℝ≥0 → Ω → ℕ → ℝ) (m : ℕ) (ω : Ω) (k : ℕ) :
    Measurable (fun r ↦ shigaElemStep Φ m r ω k) := by
  unfold shigaElemStep; split_ifs
  · exact Finset.measurable_sum _ fun _ _ ↦ measurable_const.indicator measurableSet_Ioc
  · exact measurable_const

lemma abs_shigaElemStep_le_sum (Φ : ℝ≥0 → Ω → ℕ → ℝ) (m : ℕ) (r : ℝ≥0) (ω : Ω) (k : ℕ) :
    |shigaElemStep Φ m r ω k| ≤ ∑ j ∈ range (m * 2 ^ m), |Φ (dyadicGrid m j) ω k| := by
  unfold shigaElemStep; split_ifs
  · exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ by
      by_cases hrj : r ∈ Set.Ioc (dyadicGrid m j) (dyadicGrid m (j + 1)) <;> simp [hrj])
  · rw [abs_zero]; exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

lemma shigaElemStep_mul_eq_sum_indicator (Φ : ℝ≥0 → Ω → ℕ → ℝ) {m k : ℕ} (hk : k < m)
    (ω : Ω) (g : ℝ≥0 → ℝ) :
    (fun r ↦ shigaElemStep Φ m r ω k * g r) =
      fun r ↦ ∑ j ∈ range (m * 2 ^ m),
        Set.indicator (Set.Ioc (dyadicGrid m j) (dyadicGrid m (j + 1)))
          (fun r ↦ Φ (dyadicGrid m j) ω k * g r) r := by
  ext r; unfold shigaElemStep; simp only [hk, ↓reduceIte, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by
    by_cases hrj : r ∈ Set.Ioc (dyadicGrid m j) (dyadicGrid m (j + 1)) <;> simp [hrj]

end DyadicGrid

end ProbabilityTheory.Shiga
