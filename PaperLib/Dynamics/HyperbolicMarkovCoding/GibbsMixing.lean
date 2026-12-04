module

public import PaperLib.Dynamics.HyperbolicMarkovCoding.GibbsCorrelation
public import PaperLib.Dynamics.HyperbolicMarkovCoding.KSystem

import PaperLib.Dynamics.HyperbolicMarkovCoding.RuelleOperator
import Mathlib.MeasureTheory.Measure.MeasuredSets

/-!
# Rohlin Exactness and K-Mixing for Ruelle–Gibbs Equilibrium Measures

For a Ruelle–Gibbs equilibrium `(lam, h, m, ν, νHat)` of a one-sided $\rho$-Hölder potential
`ψ` on a finite-alphabet topological Markov shift, this module establishes:

1. **Rohlin exactness (`MeasureTheory.IsExact`) of the one-sided Gibbs shift**
   (`Dynamics.IsRuelleGibbsEquilibrium.isExact_nu`): approximating any tail-$\sigma$-algebra event
   in $L^1(\nu)$ by finite unions of fixed-length one-sided cylinders (which are $\rho$-Hölder)
   and applying `abs_cov_oneSidedHolder_le` forces the tail $\sigma$-algebra to be $\nu$-trivial.
2. **Kolmogorov mixing (`MeasureTheory.IsKMixing`) of both one-sided and two-sided Gibbs shifts**
   (`Dynamics.IsRuelleGibbsEquilibrium.isKMixing_nu`,
   `Dynamics.IsRuelleGibbsEquilibrium.isKMixing_nuHat`), obtained via `IsExact.isKMixing` and
   Rohlin–Sinai natural-extension lifting (`IsExact.isKMixing_of_naturalExtension`).
3. **Concrete `[Nontrivial]` and non-exactness / non-K-mixing separation witnesses** on binary full
   shifts and `SwapRel`.

## Main declarations
- `Dynamics.IsRuelleGibbsEquilibrium.isExact_nu`
- `Dynamics.IsRuelleGibbsEquilibrium.isKMixing_nu`
- `Dynamics.IsRuelleGibbsEquilibrium.isKMixing_nuHat`
- `Dynamics.isExact_bernoulliOneSidedFinTwo`
- `Dynamics.isKMixing_bernoulliOneSidedFinTwo`
- `Dynamics.isKMixing_bernoulliTwoSidedFinTwo`
- `Dynamics.not_isExact_bernoulliTwoSidedFinTwo`
- `Dynamics.exists_nontrivial_isExact`
- `Dynamics.exists_nontrivial_isKMixing_and_not_isExact`
- `Dynamics.exists_nontrivial_swapRel_ergodic_not_isKMixing`
-/

@[expose] public section

open Filter Finset Function MeasureTheory Set
open scoped ENNReal symmDiff Topology

namespace Dynamics

section GibbsExactAndKMixing

private lemma isOneSidedHolder_indicator_prefixSet {ι : Type*} {T : ι → ι → Prop}
    {ρ : ℝ} (hρ : 0 < ρ) {N : ℕ} (S : Finset (Fin N → ι)) :
    IsOneSidedHolder (T := T) ρ
      (({x : OneSidedMarkovSpace T | oneSidedPrefixWord N x ∈ S} : Set _).indicator
        (fun _ ↦ (1 : ℝ))) := by
  classical
  have hsum : (({x : OneSidedMarkovSpace T | oneSidedPrefixWord N x ∈ S} : Set _).indicator
        (fun _ ↦ (1 : ℝ))) =
      fun x ↦ ∑ w ∈ S, (oneSidedCylinder T w).indicator (fun _ ↦ (1 : ℝ)) x := by
    ext x
    by_cases hx : oneSidedPrefixWord N x ∈ S
    · rw [Set.indicator_of_mem (show x ∈ {x | oneSidedPrefixWord N x ∈ S} from hx),
        Finset.sum_eq_single (oneSidedPrefixWord N x)
          (fun w _ hne ↦ Set.indicator_of_notMem (fun hxw ↦ hne
            (mem_oneSidedCylinder_iff_oneSidedPrefixWord_eq.mp hxw).symm) _)
          (fun hnot ↦ absurd hx hnot),
        Set.indicator_of_mem (mem_oneSidedCylinder_oneSidedPrefixWord N x)]
    · rw [Set.indicator_of_notMem (show x ∉ {x | oneSidedPrefixWord N x ∈ S} from hx)]
      exact (Finset.sum_eq_zero fun w hw ↦ Set.indicator_of_notMem (fun hxw ↦ hx
        ((mem_oneSidedCylinder_iff_oneSidedPrefixWord_eq.mp hxw) ▸ hw)) _).symm
  rw [hsum]
  clear hsum
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact isOneSidedHolder_zero (T := T) hρ
  | @insert w S' hw ih =>
    have hadd : (fun x ↦ ∑ u ∈ insert w S', (oneSidedCylinder T u).indicator (fun _ ↦ (1 : ℝ)) x) =
        (Set.indicator {x : OneSidedMarkovSpace T | ∀ k : Fin N, x.1 k.1 = w k} (fun _ ↦ (1 : ℝ))) +
          (fun x ↦ ∑ u ∈ S', (oneSidedCylinder T u).indicator (fun _ ↦ (1 : ℝ)) x) :=
      funext fun x ↦ by rw [Finset.sum_insert hw]; rfl
    rw [hadd]
    exact (isOneSidedHolder_indicator_cylinder (T := T) hρ w).add ih

private lemma isSetRing_cylinderUnions {ι : Type*} [Finite ι] (T : ι → ι → Prop) :
    IsSetRing (⋃ N : ℕ, {A : Set (OneSidedMarkovSpace T) |
      ∃ S : Finset (Fin N → ι), A = {x | oneSidedPrefixWord N x ∈ S}}) := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  have liftSet {N M : ℕ} (hNM : N ≤ M) (S : Finset (Fin N → ι)) :
      ∃ S' : Finset (Fin M → ι),
        ({x : OneSidedMarkovSpace T | oneSidedPrefixWord N x ∈ S} : Set (OneSidedMarkovSpace T)) =
          {x | oneSidedPrefixWord M x ∈ S'} := by
    let restrict : (Fin M → ι) → (Fin N → ι) := fun w j ↦ w ⟨j.1, lt_of_lt_of_le j.2 hNM⟩
    refine ⟨Finset.univ.filter (fun w ↦ restrict w ∈ S), ?_⟩
    ext x
    simp only [Set.mem_ofPred_eq, Finset.mem_filter, Finset.mem_univ, true_and]
    have hr : restrict (oneSidedPrefixWord M x) = oneSidedPrefixWord N x := funext fun j ↦ rfl
    rw [hr]
  refine ⟨Set.mem_iUnion.mpr ⟨0, ∅, by ext x; simp⟩, ?_, ?_⟩
  · intro A₁ A₂ hA₁ hA₂
    obtain ⟨N₁, S₁, rfl⟩ := Set.mem_iUnion.mp hA₁
    obtain ⟨N₂, S₂, rfl⟩ := Set.mem_iUnion.mp hA₂
    obtain ⟨S₁', h₁⟩ := liftSet (le_max_left N₁ N₂) S₁
    obtain ⟨S₂', h₂⟩ := liftSet (le_max_right N₁ N₂) S₂
    refine Set.mem_iUnion.mpr ⟨max N₁ N₂, S₁' ∪ S₂', ?_⟩
    rw [h₁, h₂]
    ext x; simp [Finset.mem_union]
  · intro A₁ A₂ hA₁ hA₂
    obtain ⟨N₁, S₁, rfl⟩ := Set.mem_iUnion.mp hA₁
    obtain ⟨N₂, S₂, rfl⟩ := Set.mem_iUnion.mp hA₂
    obtain ⟨S₁', h₁⟩ := liftSet (le_max_left N₁ N₂) S₁
    obtain ⟨S₂', h₂⟩ := liftSet (le_max_right N₁ N₂) S₂
    refine Set.mem_iUnion.mpr ⟨max N₁ N₂, S₁' \ S₂', ?_⟩
    rw [h₁, h₂]
    ext x; simp [Finset.mem_sdiff]

private lemma abs_measureReal_sub_le_symmDiff {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] {A s : Set X}
    (hAm : MeasurableSet A) (hs_m : MeasurableSet s) :
    |μ.real A - μ.real s| ≤ μ.real (A ∆ s) := by
  rw [abs_sub_le_iff]
  constructor
  · have hdisj : Disjoint (A ∩ s) (A \ s) :=
      disjoint_sdiff_self_right.mono_left Set.inter_subset_right
    have hunion : A ∩ s ∪ A \ s = A := Set.inter_union_sdiff A s
    have hsum := measureReal_union (μ := μ) hdisj (hAm.diff hs_m)
    rw [hunion] at hsum
    have hsub : μ.real (A ∩ s) ≤ μ.real s := measureReal_mono Set.inter_subset_right
    have hle : μ.real (A \ s) ≤ μ.real (A ∆ s) :=
      measureReal_mono fun _ hx ↦ Or.inl hx
    linarith
  · have hdisj : Disjoint (A ∩ s) (s \ A) :=
      disjoint_sdiff_self_right.mono_left Set.inter_subset_left
    have hunion : A ∩ s ∪ s \ A = s := by
      rw [Set.inter_comm]; exact Set.inter_union_sdiff s A
    have hsum := measureReal_union (μ := μ) hdisj (hs_m.diff hAm)
    rw [hunion] at hsum
    have hsub : μ.real (A ∩ s) ≤ μ.real A := measureReal_mono Set.inter_subset_left
    have hle : μ.real (s \ A) ≤ μ.real (A ∆ s) :=
      measureReal_mono fun _ hx ↦ Or.inr hx
    linarith

private lemma abs_measureReal_inter_sub_le_symmDiff {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] {A s : Set X}
    (hAm : MeasurableSet A) (hs_m : MeasurableSet s) :
    |μ.real (A ∩ s) - μ.real s| ≤ μ.real (A ∆ s) := by
  have hsub : μ.real (A ∩ s) ≤ μ.real s := measureReal_mono Set.inter_subset_right
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hsub)]
  have hdisj : Disjoint (A ∩ s) (s \ A) :=
    disjoint_sdiff_self_right.mono_left Set.inter_subset_left
  have hunion : A ∩ s ∪ s \ A = s := by
    rw [Set.inter_comm]; exact Set.inter_union_sdiff s A
  have hsum := measureReal_union (μ := μ) hdisj (hs_m.diff hAm)
  rw [hunion] at hsum
  have hle : μ.real (s \ A) ≤ μ.real (A ∆ s) :=
    measureReal_mono fun _ hx ↦ Or.inr hx
  linarith

variable {ι : Type*} [Fintype ι] [MeasurableSpace ι] [TopologicalSpace ι]
  [MeasurableSingletonClass ι]
  {T : ι → ι → Prop} {ρ lam : ℝ} {ψ h : OneSidedMarkovSpace T → ℝ}
  {m ν : Measure (OneSidedMarkovSpace T)} {νHat : Measure (TwoSidedMarkovSpace T)}
  (H : IsRuelleGibbsEquilibrium T ρ ψ lam h m ν νHat)
include H

/-- **Rohlin exactness of the one-sided Ruelle–Gibbs equilibrium measure `ν`**:
`MeasureTheory.IsExact (oneSidedMarkovShift T) ν`. -/
theorem IsRuelleGibbsEquilibrium.isExact_nu :
    MeasureTheory.IsExact (oneSidedMarkovShift T) ν := by
  classical
  have := H.isProbabilityMeasure_nu
  let σ₁ := oneSidedMarkovShift T
  have hmp : MeasurePreserving σ₁ ν ν := H.measurePreserving_oneSidedMarkovShift_nu
  refine ⟨inferInstance, hmp, fun s hs ↦ ?_⟩
  have hs_m : MeasurableSet s := MeasureTheory.tailSigma_le σ₁ s hs
  let Cfam : Set (Set (OneSidedMarkovSpace T)) :=
    ⋃ N : ℕ, {A | ∃ S : Finset (Fin N → ι), A = {x | oneSidedPrefixWord N x ∈ S}}
  have hgen : (inferInstance : MeasurableSpace (OneSidedMarkovSpace T)) =
      MeasurableSpace.generateFrom Cfam := by
    refine le_antisymm ?_ (MeasurableSpace.generateFrom_le fun A hA ↦ ?_)
    · rw [generateFrom_oneSidedCylinders]
      refine MeasurableSpace.generateFrom_le fun C ⟨N, w, hC⟩ ↦ ?_
      rw [hC]
      refine @MeasurableSpace.measurableSet_generateFrom _ _ _ (Set.mem_iUnion.mpr ⟨N, {w}, ?_⟩)
      ext x
      simp only [Set.mem_ofPred_eq, Finset.mem_singleton]
      exact mem_oneSidedCylinder_iff_oneSidedPrefixWord_eq
    · obtain ⟨N, S, rfl⟩ := Set.mem_iUnion.mp hA
      have h_eq : ({x : OneSidedMarkovSpace T | oneSidedPrefixWord N x ∈ S} : Set _) =
          ⋃ w ∈ S, oneSidedCylinder T w := by
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop,
          mem_oneSidedCylinder_iff_oneSidedPrefixWord_eq]
        exact ⟨fun hx ↦ ⟨oneSidedPrefixWord N x, hx, rfl⟩, fun ⟨w, hw, hwx⟩ ↦ hwx ▸ hw⟩
      rw [h_eq]
      exact MeasurableSet.biUnion S.countable_toSet fun w _ ↦ measurableSet_oneSidedCylinder T w
  have huniv_mem : (Set.univ : Set (OneSidedMarkovSpace T)) ∈ Cfam :=
    Set.mem_iUnion.mpr ⟨0, Finset.univ, Set.ext fun _ ↦
      ⟨fun _ ↦ Set.mem_ofPred_eq.mpr (Finset.mem_univ _), fun _ ↦ Set.mem_univ _⟩⟩
  have hCcov : ∃ D : Set (Set (OneSidedMarkovSpace T)), D.Countable ∧ D ⊆ Cfam ∧ ν (⋃₀ D)ᶜ = 0 :=
    ⟨{Set.univ}, Set.countable_singleton _, Set.singleton_subset_iff.mpr huniv_mem, by simp⟩
  have hsq : ν.real s = ν.real s * ν.real s := by
    refine sub_eq_zero.mp (abs_eq_zero.mp
      (le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (abs_nonneg _)))
    rw [zero_add]
    obtain ⟨A, hAC, hlt⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing
      (isSetRing_cylinderUnions T) hCcov hgen hs_m (ε := ENNReal.ofReal (ε / 4))
      (ENNReal.ofReal_pos.mpr (by positivity))
    obtain ⟨N, S, rfl⟩ := Set.mem_iUnion.mp hAC
    let A : Set (OneSidedMarkovSpace T) := {x | oneSidedPrefixWord N x ∈ S}
    have hAm : MeasurableSet A := by
      have h_eq : A = ⋃ w ∈ S, oneSidedCylinder T w := by
        ext x
        simp only [A, Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop,
          mem_oneSidedCylinder_iff_oneSidedPrefixWord_eq]
        exact ⟨fun hx ↦ ⟨oneSidedPrefixWord N x, hx, rfl⟩, fun ⟨w, hw, hwx⟩ ↦ hwx ▸ hw⟩
      rw [h_eq]
      exact MeasurableSet.biUnion S.countable_toSet fun w _ ↦ measurableSet_oneSidedCylinder T w
    have hsym_lt : ν.real (A ∆ s) < ε / 4 := by
      simpa [A, Measure.real, ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ ε / 4)] using
        ENNReal.toReal_lt_of_lt_ofReal hlt
    have hdiff_sA : |ν.real A - ν.real s| ≤ ν.real (A ∆ s) :=
      abs_measureReal_sub_le_symmDiff ν hAm hs_m
    have hdiff_inter : |ν.real (A ∩ s) - ν.real s| ≤ ν.real (A ∆ s) :=
      abs_measureReal_inter_sub_le_symmDiff ν hAm hs_m
    obtain ⟨K, hK_pos, θ, ⟨hθ0, hθ1⟩, hcov⟩ := H.abs_cov_oneSidedHolder_le
    let f₀ : OneSidedMarkovSpace T → ℝ := A.indicator (fun _ ↦ 1)
    have hf₀ : IsOneSidedHolder ρ f₀ := isOneSidedHolder_indicator_prefixSet H.rho_pos S
    have hlim : Tendsto (fun n : ℕ ↦ K * θ ^ n * oneSidedHolderNorm ρ f₀) atTop (𝓝 0) := by
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hθ0.le hθ1).const_mul K).mul_const
        (oneSidedHolderNorm ρ f₀)
    obtain ⟨n, hn⟩ := Metric.tendsto_atTop.mp hlim (ε / 2) (by positivity)
    have hn0 := hn n le_rfl
    have hcov_bd : K * θ ^ n * oneSidedHolderNorm ρ f₀ < ε / 2 := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg
        (mul_nonneg hK_pos.le (pow_nonneg hθ0.le n))
        (oneSidedHolderNorm_nonneg H.rho_pos f₀))] at hn0
      exact hn0
    rw [MeasureTheory.measurableSet_tailSigma_iff] at hs
    obtain ⟨B, hBm, hBn⟩ := hs n
    let g : OneSidedMarkovSpace T → ℝ := B.indicator (fun _ ↦ 1)
    have hg_m : Measurable g := measurable_const.indicator hBm
    have hg_bd : ∀ x, |g x| ≤ (1 : ℝ) := fun x ↦ by by_cases hx : x ∈ B <;> simp [g, hx]
    have hcov_n := hcov f₀ hf₀ g 1 hg_m zero_le_one hg_bd n
    have hint_f : ∫ x, f₀ x ∂ν = ν.real A := by
      rw [integral_indicator hAm, setIntegral_const, smul_eq_mul, mul_one]
    have hint_g : ∫ x, g x ∂ν = ν.real s := by
      rw [integral_indicator hBm, setIntegral_const, smul_eq_mul, mul_one]
      have hmeas : ν.real B = ν.real (σ₁^[n] ⁻¹' B) := by
        simp only [Measure.real, (hmp.iterate n).measure_preimage hBm.nullMeasurableSet]
      rw [hmeas, hBn]
    have hint_fg : ∫ x, f₀ x * g (σ₁^[n] x) ∂ν = ν.real (A ∩ s) := by
      have hpt : (fun x ↦ f₀ x * g (σ₁^[n] x)) = (A ∩ s).indicator (fun _ ↦ 1) := by
        ext x
        have hxB : (σ₁^[n] x ∈ B) ↔ x ∈ s := by
          change x ∈ σ₁^[n] ⁻¹' B ↔ x ∈ s; rw [hBn]
        by_cases hxA : x ∈ A <;> by_cases hxs : x ∈ s <;> simp [f₀, g, hxA, hxs, hxB]
      rw [hpt, integral_indicator (hAm.inter hs_m), setIntegral_const, smul_eq_mul, mul_one]
    rw [hint_f, hint_g, hint_fg, mul_one] at hcov_n
    have hcov_lt : |ν.real (A ∩ s) - ν.real A * ν.real s| < ε / 2 := hcov_n.trans_lt hcov_bd
    have hs_le1 : ν.real s ≤ 1 := (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
    have hdiff_prod : |(ν.real A - ν.real s) * ν.real s| ≤ ν.real (A ∆ s) := by
      rw [abs_mul, abs_of_nonneg measureReal_nonneg]
      exact (mul_le_mul_of_nonneg_right hdiff_sA measureReal_nonneg).trans
        (mul_le_of_le_one_right measureReal_nonneg hs_le1)
    have htri : |ν.real s - ν.real s * ν.real s| ≤
        |ν.real (A ∩ s) - ν.real s| + |ν.real (A ∩ s) - ν.real A * ν.real s| +
          |(ν.real A - ν.real s) * ν.real s| := by
      have hid : ν.real s - ν.real s * ν.real s =
          -(ν.real (A ∩ s) - ν.real s) + (ν.real (A ∩ s) - ν.real A * ν.real s) +
            (ν.real A - ν.real s) * ν.real s := by ring
      rw [hid]
      have h1 := abs_add_le
        (-(ν.real (A ∩ s) - ν.real s) + (ν.real (A ∩ s) - ν.real A * ν.real s))
        ((ν.real A - ν.real s) * ν.real s)
      have h2 := abs_add_le (-(ν.real (A ∩ s) - ν.real s))
        (ν.real (A ∩ s) - ν.real A * ν.real s)
      rw [abs_neg] at h2
      linarith
    linarith
  have h01 : ν.real s = 0 ∨ ν.real s = 1 := by
    rcases eq_or_ne (ν.real s) 0 with h0 | h0
    · exact Or.inl h0
    · exact Or.inr (mul_left_cancel₀ h0 (by linarith))
  rcases h01 with h0 | h1
  · exact Or.inl ((measureReal_eq_zero_iff (measure_ne_top ν s)).mp h0)
  · refine Or.inr ((measureReal_eq_zero_iff (measure_ne_top ν sᶜ)).mp ?_)
    rw [measureReal_compl hs_m, probReal_univ, h1, sub_self]

/-- **K-mixing of the one-sided Ruelle–Gibbs equilibrium measure `ν`**. -/
theorem IsRuelleGibbsEquilibrium.isKMixing_nu :
    MeasureTheory.IsKMixing (oneSidedMarkovShift T) ν :=
  H.isExact_nu.isKMixing

/-- **K-mixing of the two-sided Ruelle–Gibbs equilibrium measure `νHat`**: obtained by lifting
Rohlin exactness of `(oneSidedMarkovShift T, ν)` across the natural-extension projection
`twoSidedToOneSided T` via `MeasureTheory.IsExact.isKMixing_of_naturalExtension`. -/
theorem IsRuelleGibbsEquilibrium.isKMixing_nuHat :
    MeasureTheory.IsKMixing ⇑(twoSidedMarkovShift T) νHat := by
  have := H.isProbabilityMeasure_nu; have := H.isProbabilityMeasure_nuHat
  let e : TwoSidedMarkovSpace T ≃ᵐ TwoSidedMarkovSpace T :=
    ⟨(twoSidedMarkovShift T).toEquiv, measurable_twoSidedMarkovShift T,
      measurable_twoSidedMarkovShift_symm T⟩
  let σ := twoSidedMarkovShift T
  let π := twoSidedToOneSided T
  have he : MeasurePreserving (⇑e) νHat νHat := H.measurePreserving_nuHat
  have hπ : MeasurePreserving π νHat ν :=
    ⟨measurable_twoSidedToOneSided T, H.map_twoSidedToOneSided_nuHat⟩
  have hconj : Function.Semiconj π (⇑e) (oneSidedMarkovShift T) :=
    fun ω ↦ twoSidedToOneSided_twoSidedMarkovShift T ω
  have hgen : (Subtype.instMeasurableSpace : MeasurableSpace (TwoSidedMarkovSpace T)) =
      ⨆ n : ℕ, ((Subtype.instMeasurableSpace : MeasurableSpace (OneSidedMarkovSpace T)).comap
        π).comap ((⇑e.symm)^[n]) := by
    refine le_antisymm ?_ (iSup_le fun n ↦ ?_)
    · conv_lhs => rw [generateFrom_twoSidedSymmCylinder T]
      refine MeasurableSpace.generateFrom_le ?_
      rintro _ ⟨N, w, rfl⟩
      have hpre : twoSidedSymmCylinder T N w =
          ((⇑e.symm)^[N]) ⁻¹' (π ⁻¹' oneSidedCylinder T w) := by
        ext ω
        simp only [mem_twoSidedSymmCylinder_iff, Set.mem_preimage, mem_oneSidedCylinder_iff,
          twoSidedToOneSided_val_apply, π, e]
        change (∀ j : Fin (2 * N + 1), ω.1 (-(N : ℤ) + (j.1 : ℤ)) = w j) ↔
          ∀ j : Fin (2 * N + 1), (((⇑(twoSidedMarkovShift T).symm)^[N] ω).1 (j.1 : ℤ)) = w j
        simp only [twoSidedMarkovShift_symm_iterate_coe_apply]
        exact forall_congr' fun j ↦ by rw [show -(N : ℤ) + (j.1 : ℤ) = (j.1 : ℤ) - (N : ℤ) by omega]
      rw [hpre]
      exact (le_iSup (fun n : ℕ ↦
        ((Subtype.instMeasurableSpace : MeasurableSpace (OneSidedMarkovSpace T)).comap π).comap
          ((⇑e.symm)^[n])) N) _
        ⟨π ⁻¹' oneSidedCylinder T w,
          ⟨oneSidedCylinder T w, measurableSet_oneSidedCylinder T w, rfl⟩, rfl⟩
    · rw [MeasurableSpace.comap_comp]
      exact ((measurable_twoSidedToOneSided T).comp
        ((measurable_twoSidedMarkovShift_symm T).iterate n)).comap_le
  exact H.isExact_nu.isKMixing_of_naturalExtension he hπ hconj hgen

end GibbsExactAndKMixing

/-! ### Concrete `[Nontrivial]` Witnesses and Exactness / K-Mixing Separation -/

/-- Rohlin exactness of `bernoulliOneSidedFinTwo` on `OneSidedMarkovSpace (FullRel (Fin 2))`. -/
theorem isExact_bernoulliOneSidedFinTwo :
    MeasureTheory.IsExact (oneSidedMarkovShift (FullRel (Fin 2))) bernoulliOneSidedFinTwo :=
  (isRuelleGibbsEquilibrium_bernoulli_fin_two (ρ := 1 / 2) (by norm_num)
    (by norm_num)).isExact_nu

/-- K-mixing of `bernoulliOneSidedFinTwo` on `OneSidedMarkovSpace (FullRel (Fin 2))`. -/
theorem isKMixing_bernoulliOneSidedFinTwo :
    MeasureTheory.IsKMixing (oneSidedMarkovShift (FullRel (Fin 2))) bernoulliOneSidedFinTwo :=
  isExact_bernoulliOneSidedFinTwo.isKMixing

/-- K-mixing of `bernoulliTwoSidedFinTwo` on `TwoSidedMarkovSpace (FullRel (Fin 2))`. -/
theorem isKMixing_bernoulliTwoSidedFinTwo :
    MeasureTheory.IsKMixing ⇑(twoSidedMarkovShift (FullRel (Fin 2))) bernoulliTwoSidedFinTwo :=
  (isRuelleGibbsEquilibrium_bernoulli_fin_two (ρ := 1 / 2) (by norm_num)
    (by norm_num)).isKMixing_nuHat

/-- Invertibility obstruction: the two-sided Bernoulli shift `twoSidedMarkovShift (FullRel (Fin 2))`
with `bernoulliTwoSidedFinTwo` is **not** Rohlin exact. -/
theorem not_isExact_bernoulliTwoSidedFinTwo :
    ¬ MeasureTheory.IsExact ⇑(twoSidedMarkovShift (FullRel (Fin 2))) bernoulliTwoSidedFinTwo := by
  let H := isRuelleGibbsEquilibrium_bernoulli_fin_two (ρ := 1 / 2) (by norm_num) (by norm_num)
  have hopen := H.isOpenPosMeasure_nuHat isPrimitive_transitionMatrix_fullRel
  let e : TwoSidedMarkovSpace (FullRel (Fin 2)) ≃ᵐ TwoSidedMarkovSpace (FullRel (Fin 2)) :=
    ⟨(twoSidedMarkovShift (FullRel (Fin 2))).toEquiv, measurable_twoSidedMarkovShift _,
      measurable_twoSidedMarkovShift_symm _⟩
  let A : Set (TwoSidedMarkovSpace (FullRel (Fin 2))) :=
    twoSidedSymmCylinder (FullRel (Fin 2)) 0 (fun _ ↦ 0)
  let B : Set (TwoSidedMarkovSpace (FullRel (Fin 2))) :=
    twoSidedSymmCylinder (FullRel (Fin 2)) 0 (fun _ ↦ 1)
  have hAm : MeasurableSet A := measurableSet_twoSidedSymmCylinder _ _ _
  have hA_open : IsOpen A := (isClopen_twoSidedSymmCylinder (FullRel (Fin 2)) _ _).isOpen
  have hB_open : IsOpen B := (isClopen_twoSidedSymmCylinder (FullRel (Fin 2)) _ _).isOpen
  have hA_ne : A.Nonempty := ⟨⟨fun _ ↦ 0, fun _ ↦ trivial⟩, fun j ↦ by fin_cases j; rfl⟩
  have hB_ne : B.Nonempty := ⟨⟨fun _ ↦ 1, fun _ ↦ trivial⟩, fun j ↦ by fin_cases j; rfl⟩
  have hBAc : B ⊆ Aᶜ := fun ω hωB hωA ↦ by
    have h0 := hωA 0; have h1 := hωB 0
    exact Fin.zero_ne_one (h0.symm.trans h1)
  have hA0 : bernoulliTwoSidedFinTwo A ≠ 0 := hA_open.measure_ne_zero _ hA_ne
  have hB0 : bernoulliTwoSidedFinTwo B ≠ 0 := hB_open.measure_ne_zero _ hB_ne
  have hAc0 : bernoulliTwoSidedFinTwo Aᶜ ≠ 0 := fun h ↦
    hB0 (le_bot_iff.mp ((measure_mono hBAc).trans_eq h))
  exact e.not_isExact_of_exists_measurableSet ⟨A, hAm, hA0, hAc0⟩

/-- Concrete `[Nontrivial]` non-identity Rohlin-exact system witness. -/
theorem exists_nontrivial_isExact :
    ∃ (X : Type) (_ : MeasurableSpace X) (T : X → X) (μ : Measure X),
      IsProbabilityMeasure μ ∧ MeasureTheory.IsExact T μ ∧
      ∃ A : Set X, MeasurableSet A ∧ μ A ≠ 0 ∧ μ Aᶜ ≠ 0 := by
  let A : Set (OneSidedMarkovSpace (FullRel (Fin 2))) :=
    oneSidedCylinder (FullRel (Fin 2)) (fun _ : Fin 1 ↦ (0 : Fin 2))
  let B : Set (OneSidedMarkovSpace (FullRel (Fin 2))) :=
    oneSidedCylinder (FullRel (Fin 2)) (fun _ : Fin 1 ↦ (1 : Fin 2))
  have hopen := isOpenPosMeasure_bernoulliOneSidedFinTwo
  have hAm : MeasurableSet A := measurableSet_oneSidedCylinder _ _
  have hA_open : IsOpen A := (isClopen_oneSidedCylinder (FullRel (Fin 2)) _).isOpen
  have hB_open : IsOpen B := (isClopen_oneSidedCylinder (FullRel (Fin 2)) _).isOpen
  have hA_ne : A.Nonempty := ⟨⟨fun _ ↦ 0, fun _ ↦ trivial⟩, fun j ↦ by fin_cases j; rfl⟩
  have hB_ne : B.Nonempty := ⟨⟨fun _ ↦ 1, fun _ ↦ trivial⟩, fun j ↦ by fin_cases j; rfl⟩
  have hBAc : B ⊆ Aᶜ := fun x hxB hxA ↦ Fin.zero_ne_one ((hxA 0).symm.trans (hxB 0))
  have hA0 : bernoulliOneSidedFinTwo A ≠ 0 := hA_open.measure_ne_zero _ hA_ne
  have hB0 : bernoulliOneSidedFinTwo B ≠ 0 := hB_open.measure_ne_zero _ hB_ne
  have hAc0 : bernoulliOneSidedFinTwo Aᶜ ≠ 0 := fun h ↦
    hB0 (le_bot_iff.mp ((measure_mono hBAc).trans_eq h))
  exact ⟨OneSidedMarkovSpace (FullRel (Fin 2)), inferInstance,
    oneSidedMarkovShift (FullRel (Fin 2)), bernoulliOneSidedFinTwo,
    inferInstance, isExact_bernoulliOneSidedFinTwo, A, hAm, hA0, hAc0⟩

/-- Concrete separation witness: two-sided Bernoulli shift is K-mixing yet not Rohlin exact. -/
theorem exists_nontrivial_isKMixing_and_not_isExact :
    ∃ (X : Type) (_ : MeasurableSpace X) (T : X → X) (μ : Measure X),
      IsProbabilityMeasure μ ∧ MeasureTheory.IsKMixing T μ ∧ ¬ MeasureTheory.IsExact T μ :=
  ⟨TwoSidedMarkovSpace (FullRel (Fin 2)), inferInstance,
    ⇑(twoSidedMarkovShift (FullRel (Fin 2))), bernoulliTwoSidedFinTwo,
    inferInstance, isKMixing_bernoulliTwoSidedFinTwo, not_isExact_bernoulliTwoSidedFinTwo⟩

/-- Non-primitive sharpness witness: on `OneSidedMarkovSpace SwapRel`, the uniform invariant
probability measure over the two alternating orbits is ergodic yet fails K-mixing. -/
theorem exists_nontrivial_swapRel_ergodic_not_isKMixing :
    ∃ μ : Measure (OneSidedMarkovSpace SwapRel),
      IsProbabilityMeasure μ ∧
      Measure.IsOpenPosMeasure μ ∧
      Ergodic (oneSidedMarkovShift SwapRel) μ ∧
      ¬ MeasureTheory.IsKMixing (oneSidedMarkovShift SwapRel) μ := by
  obtain ⟨μ, hprob, hopen, herg, hnot⟩ := exists_nontrivial_swapRel_ergodic_not_isStronglyMixing
  exact ⟨μ, hprob, hopen, herg, fun hkm ↦ hnot hkm.isStronglyMixing⟩

end Dynamics
