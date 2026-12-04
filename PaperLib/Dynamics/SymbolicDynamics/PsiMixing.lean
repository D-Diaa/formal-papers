module

public import PaperLib.Dynamics.HyperbolicMarkovCoding.BranchEntropy

import TauCeti.Probability.Ergodic.BernoulliShift

/-!
# Exponential $\psi$-Mixing, Multi-Block Factorization, and Countable Bernoulli Shifts

This module develops multiplicative $\psi$-mixing and exponential $\psi$-mixing on one-sided
topological Markov shifts `Dynamics.OneSidedMarkovSpace T` over arbitrary (in particular countable)
alphabets `ι`, lifts cylinder mixing to arbitrary countable unions of equal-length cylinders and
multi-block separated intersections (including complements), constructs countable-alphabet
Bernoulli shift probability measures on `Dynamics.OneSidedMarkovSpace (FullRel ι)`, and supplies
positive and negative sharpness witnesses.

## Main definitions
- `PaperLib.Dynamics.IsPsiMixingWith`, `PaperLib.Dynamics.IsExpPsiMixing`:
  multiplicative and exponential $\psi$-mixing predicates on one-sided Markov shifts.
- `PaperLib.Dynamics.oneSidedFullEquiv`, `PaperLib.Dynamics.oneSidedFullMeasurableEquiv`,
  `PaperLib.Dynamics.discreteSymbolMeasure`, `PaperLib.Dynamics.bernoulliShiftMeasure`:
  countable-alphabet Bernoulli shift probability measures.
- `PaperLib.Dynamics.bernoulliFinTwoWeight`, `PaperLib.Dynamics.geometricNatWeight`,
  `PaperLib.Dynamics.swapRelAltZero`, `PaperLib.Dynamics.swapRelAltOne`,
  `PaperLib.Dynamics.swapRelPeriodTwoMeasure`: concrete mixing and non-mixing witnesses.

## Main results
- `PaperLib.Dynamics.IsPsiMixingWith.measure_inter_preimage_le_of_cylinderUnion`,
  `PaperLib.Dynamics.IsPsiMixingWith.measure_iInter_shift_le_pow`,
  `PaperLib.Dynamics.IsPsiMixingWith.measure_iInter_shift_compl_le_pow`:
  countable cylinder-union lifting and multi-block separated factorization.
- `PaperLib.Dynamics.isProbabilityMeasure_bernoulliShiftMeasure`,
  `PaperLib.Dynamics.bernoulliShiftMeasure_cylinder`,
  `PaperLib.Dynamics.measurePreserving_oneSidedMarkovShift_bernoulliShiftMeasure`,
  `PaperLib.Dynamics.ergodic_oneSidedMarkovShift_bernoulliShiftMeasure`,
  `PaperLib.Dynamics.isPsiMixingWith_zero_bernoulliShiftMeasure`,
  `PaperLib.Dynamics.isExpPsiMixing_bernoulliShiftMeasure`:
  ergodicity and zero-rate exponential $\psi$-mixing of countable Bernoulli shifts.
- `PaperLib.Dynamics.isExpPsiMixing_bernoulliShiftMeasure_fin_two`,
  `PaperLib.Dynamics.isExpPsiMixing_bernoulliShiftMeasure_nat_geometric`,
  `PaperLib.Dynamics.not_isExpPsiMixing_swapRelPeriodTwoMeasure`:
  positive and negative sharpness witnesses.

## References
- R. Bowen, *Equilibrium States and the Ergodic Theory of Anosov Diffeomorphisms*,
  Lecture Notes in Mathematics 470, Springer, 1975. DOI: `10.1007/bfb0081279`.
- R. C. Bradley, *Basic Properties of Strong Mixing Conditions. A Survey and Some Open Questions*,
  Probability Surveys 2 (2005), 107–144. DOI: `10.1214/154957805100000104`.
- E. Rio, *Asymptotic Theory of Weakly Dependent Random Processes*,
  Springer, 2017. DOI: `10.1007/978-3-662-54323-8`.
-/

public section

open Dynamics Filter Function MeasureTheory Set
open scoped ENNReal Topology

namespace PaperLib.Dynamics

/-! ### 1. Multiplicative and Exponential $\psi$-Mixing on One-Sided Markov Shifts -/

section PsiMixingDefs

variable {ι : Type*} [MeasurableSpace ι]

/-- Multiplicative $\psi$-mixing of a measure `μ` on `Dynamics.OneSidedMarkovSpace T` with rate
`ψ : ℕ → ℝ`: for every pair of finite prefix cylinders `[w]` (length `n`) and `[v]` (length `m`)
separated by a gap `k`,
`|(μ ([w] ∩ σ^{-(n + k)} [v])).toReal - (μ [w]).toReal * (μ [v]).toReal| ≤
ψ k * (μ [w]).toReal * (μ [v]).toReal`. -/
def IsPsiMixingWith (T : ι → ι → Prop) (μ : Measure (OneSidedMarkovSpace T)) (ψ : ℕ → ℝ) : Prop :=
  ∀ (n m k : ℕ) (w : Fin n → ι) (v : Fin m → ι),
    |(μ (oneSidedCylinder T w ∩
        (oneSidedMarkovShift T)^[n + k] ⁻¹' oneSidedCylinder T v)).toReal -
      (μ (oneSidedCylinder T w)).toReal * (μ (oneSidedCylinder T v)).toReal| ≤
      ψ k * (μ (oneSidedCylinder T w)).toReal * (μ (oneSidedCylinder T v)).toReal

/-- Definitional unfolding of `PaperLib.Dynamics.IsPsiMixingWith`. -/
lemma isPsiMixingWith_def (T : ι → ι → Prop) (μ : Measure (OneSidedMarkovSpace T)) (ψ : ℕ → ℝ) :
    IsPsiMixingWith T μ ψ =
      (∀ (n m k : ℕ) (w : Fin n → ι) (v : Fin m → ι),
        |(μ (oneSidedCylinder T w ∩
            (oneSidedMarkovShift T)^[n + k] ⁻¹' oneSidedCylinder T v)).toReal -
          (μ (oneSidedCylinder T w)).toReal * (μ (oneSidedCylinder T v)).toReal| ≤
          ψ k * (μ (oneSidedCylinder T w)).toReal * (μ (oneSidedCylinder T v)).toReal) :=
  by rfl

/-- Logical characterization of `PaperLib.Dynamics.IsPsiMixingWith`. -/
lemma isPsiMixingWith_iff {T : ι → ι → Prop} {μ : Measure (OneSidedMarkovSpace T)}
    {ψ : ℕ → ℝ} :
    IsPsiMixingWith T μ ψ ↔
      ∀ (n m k : ℕ) (w : Fin n → ι) (v : Fin m → ι),
        |(μ (oneSidedCylinder T w ∩
            (oneSidedMarkovShift T)^[n + k] ⁻¹' oneSidedCylinder T v)).toReal -
          (μ (oneSidedCylinder T w)).toReal * (μ (oneSidedCylinder T v)).toReal| ≤
          ψ k * (μ (oneSidedCylinder T w)).toReal * (μ (oneSidedCylinder T v)).toReal :=
  Iff.rfl

/-- Monotonicity of `PaperLib.Dynamics.IsPsiMixingWith` in the mixing rate `ψ`. -/
theorem IsPsiMixingWith.mono {T : ι → ι → Prop} {μ : Measure (OneSidedMarkovSpace T)}
    {ψ ψ' : ℕ → ℝ} (hmix : IsPsiMixingWith T μ ψ) (hψ : ∀ k, ψ k ≤ ψ' k) :
    IsPsiMixingWith T μ ψ' := by
  intro n m k w v
  refine (hmix n m k w v).trans ?_
  have hnn : 0 ≤ (μ (oneSidedCylinder T w)).toReal * (μ (oneSidedCylinder T v)).toReal :=
    mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_right (hψ k) hnn

/-- Upper multiplicative factorization bound from `PaperLib.Dynamics.IsPsiMixingWith`. -/
theorem IsPsiMixingWith.measure_inter_le {T : ι → ι → Prop}
    {μ : Measure (OneSidedMarkovSpace T)} {ψ : ℕ → ℝ} (hmix : IsPsiMixingWith T μ ψ)
    {n m : ℕ} (k : ℕ) (w : Fin n → ι) (v : Fin m → ι) :
    (μ (oneSidedCylinder T w ∩
        (oneSidedMarkovShift T)^[n + k] ⁻¹' oneSidedCylinder T v)).toReal ≤
      (1 + ψ k) * (μ (oneSidedCylinder T w)).toReal * (μ (oneSidedCylinder T v)).toReal := by
  have h := (abs_le.mp (hmix n m k w v)).2
  linarith

/-- Lower multiplicative factorization bound from `PaperLib.Dynamics.IsPsiMixingWith`. -/
theorem IsPsiMixingWith.le_measure_inter {T : ι → ι → Prop}
    {μ : Measure (OneSidedMarkovSpace T)} {ψ : ℕ → ℝ} (hmix : IsPsiMixingWith T μ ψ)
    {n m : ℕ} (k : ℕ) (w : Fin n → ι) (v : Fin m → ι) :
    (1 - ψ k) * (μ (oneSidedCylinder T w)).toReal * (μ (oneSidedCylinder T v)).toReal ≤
      (μ (oneSidedCylinder T w ∩
        (oneSidedMarkovShift T)^[n + k] ⁻¹' oneSidedCylinder T v)).toReal := by
  have h := (abs_le.mp (hmix n m k w v)).1
  linarith

/-- Exponential $\psi$-mixing of a measure `μ` on `Dynamics.OneSidedMarkovSpace T`: there exist
constants `C₁ > 0`, `ρ > 0`, and a nonnegative antitone rate `ψ : ℕ → ℝ` bounded by
`C₁ * exp (-ρ * k)` such that `IsPsiMixingWith T μ ψ` holds. -/
def IsExpPsiMixing (T : ι → ι → Prop) (μ : Measure (OneSidedMarkovSpace T)) : Prop :=
  ∃ (C₁ ρ : ℝ) (ψ : ℕ → ℝ),
    0 < C₁ ∧ 0 < ρ ∧ Antitone ψ ∧ (∀ k, 0 ≤ ψ k) ∧
      (∀ k, ψ k ≤ C₁ * Real.exp (-ρ * k)) ∧ IsPsiMixingWith T μ ψ

/-- Definitional unfolding of `PaperLib.Dynamics.IsExpPsiMixing`. -/
lemma isExpPsiMixing_def (T : ι → ι → Prop) (μ : Measure (OneSidedMarkovSpace T)) :
    IsExpPsiMixing T μ =
      (∃ (C₁ ρ : ℝ) (ψ : ℕ → ℝ),
        0 < C₁ ∧ 0 < ρ ∧ Antitone ψ ∧ (∀ k, 0 ≤ ψ k) ∧
          (∀ k, ψ k ≤ C₁ * Real.exp (-ρ * k)) ∧ IsPsiMixingWith T μ ψ) :=
  by rfl

/-- Logical characterization of `PaperLib.Dynamics.IsExpPsiMixing`. -/
lemma isExpPsiMixing_iff {T : ι → ι → Prop} {μ : Measure (OneSidedMarkovSpace T)} :
    IsExpPsiMixing T μ ↔
      ∃ (C₁ ρ : ℝ) (ψ : ℕ → ℝ),
        0 < C₁ ∧ 0 < ρ ∧ Antitone ψ ∧ (∀ k, 0 ≤ ψ k) ∧
          (∀ k, ψ k ≤ C₁ * Real.exp (-ρ * k)) ∧ IsPsiMixingWith T μ ψ :=
  Iff.rfl

/-- Zero-rate $\psi$-mixing immediately implies `PaperLib.Dynamics.IsExpPsiMixing`. -/
theorem IsExpPsiMixing.of_isPsiMixingWith_zero {T : ι → ι → Prop}
    {μ : Measure (OneSidedMarkovSpace T)} (h : IsPsiMixingWith T μ (fun _ ↦ 0)) :
    IsExpPsiMixing T μ :=
  ⟨1, 1, fun _ ↦ 0, zero_lt_one, zero_lt_one, antitone_const, fun _ ↦ le_rfl,
    fun k ↦ by positivity, h⟩

end PsiMixingDefs

/-! ### 2. Countable-Union Cylinder Lifting and Multi-Block Factorization -/

section MultiBlockHelpers

variable {ι : Type*} {T : ι → ι → Prop}

private lemma pairwiseDisjoint_oneSidedCylinder (n : ℕ) :
    Pairwise (Disjoint on fun w : Fin n → ι ↦ oneSidedCylinder T w) := by
  intro w₁ w₂ hne
  refine Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ hne <| funext fun j ↦ ?_
  exact (mem_oneSidedCylinder_iff.mp hx₁ j).symm.trans (mem_oneSidedCylinder_iff.mp hx₂ j)

private lemma iInter_shift_eq_cylinderUnion {L : ℕ} (S : Set (Fin L → ι)) (k : ℕ) :
    ∀ M : ℕ, ∃ S' : Set (Fin (M * (L + k)) → ι),
      (⋂ j : Fin M, (oneSidedMarkovShift T)^[j.1 * (L + k)] ⁻¹' (⋃ w ∈ S, oneSidedCylinder T w)) =
        ⋃ u ∈ S', oneSidedCylinder T u := by
  intro M
  refine ⟨{u : Fin (M * (L + k)) → ι |
      ∀ j : Fin M, (fun i : Fin L ↦ u ⟨j.1 * (L + k) + i.1, by
        have hj : j.1 + 1 ≤ M := j.2
        have hi : i.1 < L := i.2
        nlinarith⟩) ∈ S}, ?_⟩
  ext x
  simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_iUnion, exists_prop,
    mem_oneSidedCylinder_iff, oneSidedMarkovShift_iterate_val_apply, Set.mem_ofPred_eq]
  constructor
  · intro hx
    refine ⟨fun r ↦ x.1 r.1, fun j ↦ ?_, fun _ ↦ rfl⟩
    obtain ⟨w, hw, hxw⟩ := hx j
    have hweq : (fun i : Fin L ↦ x.1 (j.1 * (L + k) + i.1)) = w :=
      funext fun i ↦ by rw [add_comm]; exact hxw i
    simpa only [hweq] using hw
  · rintro ⟨u, hu, hxu⟩ j
    refine ⟨fun i : Fin L ↦ u ⟨j.1 * (L + k) + i.1, by
      have hj : j.1 + 1 ≤ M := j.2
      have hi : i.1 < L := i.2
      nlinarith⟩, hu j, fun i ↦ ?_⟩
    rw [add_comm]
    exact hxu ⟨j.1 * (L + k) + i.1, _⟩

end MultiBlockHelpers

section MultiBlockFactorization

variable {ι : Type*} [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
  {T : ι → ι → Prop} {μ : Measure (OneSidedMarkovSpace T)}

private lemma measure_biUnion_oneSidedCylinder {n : ℕ} (S : Set (Fin n → ι)) :
    μ (⋃ w ∈ S, oneSidedCylinder T w) = ∑' w : S, μ (oneSidedCylinder T w.1) := by
  rw [biUnion_eq_iUnion]
  exact measure_iUnion (fun w₁ w₂ hne ↦ pairwiseDisjoint_oneSidedCylinder n
    (fun h ↦ hne (Subtype.ext h))) (fun w ↦ measurableSet_oneSidedCylinder T w.1)

private lemma measurableSet_biUnion_oneSidedCylinder {n : ℕ} (S : Set (Fin n → ι)) :
    MeasurableSet (⋃ w ∈ S, oneSidedCylinder T w) :=
  MeasurableSet.biUnion S.to_countable fun w _ ↦ measurableSet_oneSidedCylinder T w

private lemma measure_inter_preimage_le_of_cylinderUnion_ennreal [IsFiniteMeasure μ]
    {ψ : ℕ → ℝ} (hmix : IsPsiMixingWith T μ ψ) {k : ℕ} (hψ : 0 ≤ ψ k)
    {n m : ℕ} (S₁ : Set (Fin n → ι)) (S₂ : Set (Fin m → ι)) :
    μ ((⋃ w ∈ S₁, oneSidedCylinder T w) ∩
        (oneSidedMarkovShift T)^[n + k] ⁻¹' (⋃ v ∈ S₂, oneSidedCylinder T v)) ≤
      ENNReal.ofReal (1 + ψ k) * μ (⋃ w ∈ S₁, oneSidedCylinder T w) *
        μ (⋃ v ∈ S₂, oneSidedCylinder T v) := by
  have h1ψ : 0 ≤ 1 + ψ k := by linarith
  have hshift_m : Measurable ((oneSidedMarkovShift T)^[n + k]) :=
    (measurable_oneSidedMarkovShift T).iterate (n + k)
  have hrew : (⋃ w ∈ S₁, oneSidedCylinder T w) ∩
      (oneSidedMarkovShift T)^[n + k] ⁻¹' (⋃ v ∈ S₂, oneSidedCylinder T v) =
      ⋃ p : S₁ × S₂,
        (oneSidedCylinder T p.1.1 ∩
          (oneSidedMarkovShift T)^[n + k] ⁻¹' oneSidedCylinder T p.2.1) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_iUnion, exists_prop, Prod.exists,
      Subtype.exists]
    constructor
    · rintro ⟨⟨w, hw, hxw⟩, ⟨v, hv, hxv⟩⟩
      exact ⟨w, hw, v, hv, hxw, hxv⟩
    · rintro ⟨w, hw, v, hv, hxw, hxv⟩
      exact ⟨⟨w, hw, hxw⟩, ⟨v, hv, hxv⟩⟩
  rw [hrew, measure_iUnion]
  · calc
      ∑' p : S₁ × S₂, μ (oneSidedCylinder T p.1.1 ∩
            (oneSidedMarkovShift T)^[n + k] ⁻¹' oneSidedCylinder T p.2.1)
          ≤ ∑' p : S₁ × S₂, ENNReal.ofReal (1 + ψ k) *
              (μ (oneSidedCylinder T p.1.1) * μ (oneSidedCylinder T p.2.1)) := by
            refine tsum_le_tsum fun p ↦ ?_
            have hle := hmix.measure_inter_le k p.1.1 p.2.1
            have h1 := ENNReal.ofReal_le_ofReal hle
            rw [ENNReal.ofReal_toReal (measure_ne_top μ _),
              ENNReal.ofReal_mul (mul_nonneg h1ψ ENNReal.toReal_nonneg),
              ENNReal.ofReal_mul h1ψ, ENNReal.ofReal_toReal (measure_ne_top μ _),
              ENNReal.ofReal_toReal (measure_ne_top μ _), mul_assoc] at h1
            exact h1
      _ = ENNReal.ofReal (1 + ψ k) *
            ∑' p : S₁ × S₂, μ (oneSidedCylinder T p.1.1) * μ (oneSidedCylinder T p.2.1) :=
            ENNReal.tsum_mul_left
      _ = ENNReal.ofReal (1 + ψ k) *
            ((∑' w : S₁, μ (oneSidedCylinder T w.1)) *
              (∑' v : S₂, μ (oneSidedCylinder T v.1))) := by
            congr 1
            rw [tsum_prod']
            simp_rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
      _ = ENNReal.ofReal (1 + ψ k) * μ (⋃ w ∈ S₁, oneSidedCylinder T w) *
            μ (⋃ v ∈ S₂, oneSidedCylinder T v) := by
            rw [← measure_biUnion_oneSidedCylinder S₁, ← measure_biUnion_oneSidedCylinder S₂,
              mul_assoc]
  · intro p₁ p₂ hne
    refine Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ hne <| Prod.ext ?_ ?_
    · exact Subtype.ext <| funext fun j ↦
        (mem_oneSidedCylinder_iff.mp hx₁.1 j).symm.trans (mem_oneSidedCylinder_iff.mp hx₂.1 j)
    · exact Subtype.ext <| funext fun j ↦
        (mem_oneSidedCylinder_iff.mp hx₁.2 j).symm.trans (mem_oneSidedCylinder_iff.mp hx₂.2 j)
  · intro p
    exact (measurableSet_oneSidedCylinder T p.1.1).inter
      (hshift_m (measurableSet_oneSidedCylinder T p.2.1))

/-- **Countable-union cylinder lifting for $\psi$-mixing**: if `U` and `V` are unions of length-`n`
and length-`m` prefix cylinders respectively and `0 ≤ ψ k`, then
`(μ (U ∩ σ^{-(n + k)} V)).toReal ≤ (1 + ψ k) * (μ U).toReal * (μ V).toReal`. -/
theorem IsPsiMixingWith.measure_inter_preimage_le_of_cylinderUnion [IsFiniteMeasure μ]
    {ψ : ℕ → ℝ} (hmix : IsPsiMixingWith T μ ψ) {k : ℕ} (hψ : 0 ≤ ψ k)
    {n m : ℕ} (S₁ : Set (Fin n → ι)) (S₂ : Set (Fin m → ι)) :
    (μ ((⋃ w ∈ S₁, oneSidedCylinder T w) ∩
        (oneSidedMarkovShift T)^[n + k] ⁻¹' (⋃ v ∈ S₂, oneSidedCylinder T v))).toReal ≤
      (1 + ψ k) * (μ (⋃ w ∈ S₁, oneSidedCylinder T w)).toReal *
        (μ (⋃ v ∈ S₂, oneSidedCylinder T v)).toReal := by
  have h1ψ : 0 ≤ 1 + ψ k := by linarith
  have henn := measure_inter_preimage_le_of_cylinderUnion_ennreal hmix hψ S₁ S₂
  have hne : ENNReal.ofReal (1 + ψ k) * μ (⋃ w ∈ S₁, oneSidedCylinder T w) *
      μ (⋃ v ∈ S₂, oneSidedCylinder T v) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ _))
      (measure_ne_top μ _)
  calc
    (μ ((⋃ w ∈ S₁, oneSidedCylinder T w) ∩
        (oneSidedMarkovShift T)^[n + k] ⁻¹' (⋃ v ∈ S₂, oneSidedCylinder T v))).toReal
        ≤ (ENNReal.ofReal (1 + ψ k) * μ (⋃ w ∈ S₁, oneSidedCylinder T w) *
            μ (⋃ v ∈ S₂, oneSidedCylinder T v)).toReal := ENNReal.toReal_mono hne henn
    _ = (1 + ψ k) * (μ (⋃ w ∈ S₁, oneSidedCylinder T w)).toReal *
          (μ (⋃ v ∈ S₂, oneSidedCylinder T v)).toReal := by
          rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal h1ψ]

/-- **Multi-block separated factorization bound**: for any union `A = ⋃ w ∈ S, [w]` of length-`L`
cylinders, any probability measure `μ` with `IsPsiMixingWith T μ ψ`, and any gap `k` with
`0 ≤ ψ k`,
`(μ (⋂ j : Fin M, σ^{-(j * (L + k))} A)).toReal ≤ (1 + ψ k) ^ M * (μ A).toReal ^ M`. -/
theorem IsPsiMixingWith.measure_iInter_shift_le_pow [IsProbabilityMeasure μ]
    {ψ : ℕ → ℝ} (hmix : IsPsiMixingWith T μ ψ) {k : ℕ} (hψ : 0 ≤ ψ k)
    {L : ℕ} (S : Set (Fin L → ι)) (M : ℕ) :
    (μ (⋂ j : Fin M,
        (oneSidedMarkovShift T)^[j.1 * (L + k)] ⁻¹' (⋃ w ∈ S, oneSidedCylinder T w))).toReal ≤
      (1 + ψ k) ^ M * (μ (⋃ w ∈ S, oneSidedCylinder T w)).toReal ^ M := by
  set A : Set (OneSidedMarkovSpace T) := ⋃ w ∈ S, oneSidedCylinder T w
  have h1ψ_nn : 0 ≤ 1 + ψ k := by linarith
  induction M with
  | zero =>
    simp [measure_univ]
  | succ m ih =>
    have hsplit : (⋂ j : Fin (m + 1), (oneSidedMarkovShift T)^[j.1 * (L + k)] ⁻¹' A) =
        A ∩ (oneSidedMarkovShift T)^[L + k] ⁻¹'
          (⋂ j : Fin m, (oneSidedMarkovShift T)^[j.1 * (L + k)] ⁻¹' A) := by
      ext x
      simp only [Set.mem_iInter, Set.mem_inter_iff, Set.mem_preimage]
      constructor
      · intro hx
        refine ⟨by simpa using hx 0, fun j ↦ ?_⟩
        have h := hx j.succ
        simp only [Fin.val_succ, add_mul, one_mul] at h
        rwa [Function.iterate_add_apply] at h
      · rintro ⟨hx0, hxs⟩ j
        refine Fin.cases ?_ (fun i ↦ ?_) j
        · simpa using hx0
        · have h := hxs i
          simp only [Fin.val_succ, add_mul, one_mul]
          rwa [Function.iterate_add_apply]
    obtain ⟨S', hS'⟩ := iInter_shift_eq_cylinderUnion (T := T) S k m
    rw [hsplit]
    have hstep : (μ (A ∩ (oneSidedMarkovShift T)^[L + k] ⁻¹'
        (⋂ j : Fin m, (oneSidedMarkovShift T)^[j.1 * (L + k)] ⁻¹' A))).toReal ≤
        (1 + ψ k) * (μ A).toReal *
          (μ (⋂ j : Fin m, (oneSidedMarkovShift T)^[j.1 * (L + k)] ⁻¹' A)).toReal := by
      have hs := hmix.measure_inter_preimage_le_of_cylinderUnion hψ S S'
      rwa [← hS'] at hs
    have hA_nn : 0 ≤ (μ A).toReal := ENNReal.toReal_nonneg
    calc
      (μ (A ∩ (oneSidedMarkovShift T)^[L + k] ⁻¹'
          (⋂ j : Fin m, (oneSidedMarkovShift T)^[j.1 * (L + k)] ⁻¹' A))).toReal
          ≤ (1 + ψ k) * (μ A).toReal *
              (μ (⋂ j : Fin m, (oneSidedMarkovShift T)^[j.1 * (L + k)] ⁻¹' A)).toReal := hstep
      _ ≤ (1 + ψ k) * (μ A).toReal * ((1 + ψ k) ^ m * (μ A).toReal ^ m) :=
            mul_le_mul_of_nonneg_left ih (mul_nonneg h1ψ_nn hA_nn)
      _ = (1 + ψ k) ^ (m + 1) * (μ A).toReal ^ (m + 1) := by
            rw [pow_succ', pow_succ']; ring

/-- **Complement multi-block factorization bound**: if `B = ⋃ w ∈ S, [w]` is a union of length-`L`
cylinders, then `Bᶜ = ⋃ w ∈ Sᶜ, [w]` and therefore
`(μ (⋂ j : Fin M, σ^{-(j * (L + k))} Bᶜ)).toReal ≤ (1 + ψ k) ^ M * (1 - (μ B).toReal) ^ M`. -/
theorem IsPsiMixingWith.measure_iInter_shift_compl_le_pow [IsProbabilityMeasure μ]
    {ψ : ℕ → ℝ} (hmix : IsPsiMixingWith T μ ψ) {k : ℕ} (hψ : 0 ≤ ψ k)
    {L : ℕ} (S : Set (Fin L → ι)) (M : ℕ) :
    (μ (⋂ j : Fin M,
        (oneSidedMarkovShift T)^[j.1 * (L + k)] ⁻¹' (⋃ w ∈ S, oneSidedCylinder T w)ᶜ)).toReal ≤
      (1 + ψ k) ^ M * (1 - (μ (⋃ w ∈ S, oneSidedCylinder T w)).toReal) ^ M := by
  have hcompl : (⋃ w ∈ S, oneSidedCylinder T w)ᶜ = ⋃ w ∈ Sᶜ, oneSidedCylinder T w := by
    ext x
    simp only [Set.mem_compl_iff, Set.mem_iUnion, exists_prop, mem_oneSidedCylinder_iff]
    constructor
    · intro hx
      refine ⟨fun j : Fin L ↦ x.1 j.1, fun hmem ↦ hx ⟨_, hmem, fun _ ↦ rfl⟩, fun _ ↦ rfl⟩
    · rintro ⟨w, hw, hxw⟩ ⟨v, hv, hxv⟩
      have hwv : w = v := funext fun j ↦ (hxw j).symm.trans (hxv j)
      exact hw (hwv.symm ▸ hv)
  have hB_meas : MeasurableSet (⋃ w ∈ S, oneSidedCylinder T w) :=
    measurableSet_biUnion_oneSidedCylinder S
  have hmeas_compl : (μ (⋃ w ∈ Sᶜ, oneSidedCylinder T w)).toReal =
      1 - (μ (⋃ w ∈ S, oneSidedCylinder T w)).toReal := by
    rw [← hcompl, prob_compl_eq_one_sub hB_meas,
      ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]
  rw [hcompl, ← hmeas_compl]
  exact hmix.measure_iInter_shift_le_pow hψ Sᶜ M

end MultiBlockFactorization

/-! ### 3. Countable-Alphabet Bernoulli Shift Probability Measures -/

section OneSidedFullEquivSection

variable {ι : Type*}

/-- Canonical equivalence `(ℕ → ι) ≃ OneSidedMarkovSpace (FullRel ι)` identifying arbitrary
one-sided sequences with admissible sequences for the full transition relation. -/
def oneSidedFullEquiv (ι : Type*) : (ℕ → ι) ≃ OneSidedMarkovSpace (FullRel ι) where
  toFun x := ⟨x, fun _ ↦ trivial⟩
  invFun x := x.1
  left_inv _ := rfl
  right_inv _ := rfl

/-- Definitional formula for `PaperLib.Dynamics.oneSidedFullEquiv`. -/
lemma oneSidedFullEquiv_apply (x : ℕ → ι) :
    oneSidedFullEquiv ι x = ⟨x, fun _ ↦ trivial⟩ := by rfl

@[simp, grind =]
lemma oneSidedFullEquiv_val_apply (x : ℕ → ι) (n : ℕ) :
    (oneSidedFullEquiv ι x).1 n = x n := by rfl

@[simp, grind =]
lemma oneSidedFullEquiv_symm_apply (x : OneSidedMarkovSpace (FullRel ι)) :
    (oneSidedFullEquiv ι).symm x = x.1 := by rfl

end OneSidedFullEquivSection

/-- Measurable equivalence `(ℕ → ι) ≃ᵐ OneSidedMarkovSpace (FullRel ι)` for the full shift. -/
def oneSidedFullMeasurableEquiv (ι : Type*) [MeasurableSpace ι] :
    (ℕ → ι) ≃ᵐ OneSidedMarkovSpace (FullRel ι) where
  toEquiv := oneSidedFullEquiv ι
  measurable_toFun := Measurable.subtype_mk measurable_id
  measurable_invFun := measurable_subtype_coe

section CountableBernoulliShift

variable {ι : Type*} [MeasurableSpace ι]

@[simp, grind =]
lemma oneSidedFullMeasurableEquiv_apply (x : ℕ → ι) :
    oneSidedFullMeasurableEquiv ι x = ⟨x, fun _ ↦ trivial⟩ := by rfl

@[simp, grind =]
lemma oneSidedFullMeasurableEquiv_symm_apply (x : OneSidedMarkovSpace (FullRel ι)) :
    (oneSidedFullMeasurableEquiv ι).symm x = x.1 := by rfl

/-- Discrete symbol measure `∑' a, p a • δ_a` on an alphabet `ι`. -/
noncomputable def discreteSymbolMeasure (p : ι → ℝ≥0∞) : Measure ι :=
  Measure.sum fun a : ι ↦ p a • Measure.dirac a

/-- Definitional unfolding of `PaperLib.Dynamics.discreteSymbolMeasure`. -/
lemma discreteSymbolMeasure_def (p : ι → ℝ≥0∞) :
    discreteSymbolMeasure p = Measure.sum fun a : ι ↦ p a • Measure.dirac a := by rfl

/-- Evaluation of `PaperLib.Dynamics.discreteSymbolMeasure` on singletons. -/
@[simp]
theorem discreteSymbolMeasure_singleton [MeasurableSingletonClass ι] (p : ι → ℝ≥0∞) (a : ι) :
    discreteSymbolMeasure p {a} = p a := by
  rw [discreteSymbolMeasure_def, Measure.sum_apply _ (measurableSet_singleton a)]
  rw [tsum_eq_single a]
  · simp
  · intro b hba
    simp [Measure.dirac_apply' _ (measurableSet_singleton a), hba]

/-- `PaperLib.Dynamics.discreteSymbolMeasure p` is a probability measure whenever
`∑' a, p a = 1`. -/
theorem isProbabilityMeasure_discreteSymbolMeasure {p : ι → ℝ≥0∞} (hp : ∑' a, p a = 1) :
    IsProbabilityMeasure (discreteSymbolMeasure p) :=
  ⟨by simp [discreteSymbolMeasure_def, hp]⟩

/-- Countable-alphabet Bernoulli shift measure on `Dynamics.OneSidedMarkovSpace (FullRel ι)`,
defined as the pushforward of the i.i.d. product measure `(discreteSymbolMeasure p)^⊗ℕ` along
`PaperLib.Dynamics.oneSidedFullMeasurableEquiv ι`. -/
noncomputable def bernoulliShiftMeasure (p : ι → ℝ≥0∞) :
    Measure (OneSidedMarkovSpace (FullRel ι)) :=
  (Measure.infinitePi fun _ : ℕ ↦ discreteSymbolMeasure p).map (oneSidedFullMeasurableEquiv ι)

/-- Definitional unfolding of `PaperLib.Dynamics.bernoulliShiftMeasure`. -/
lemma bernoulliShiftMeasure_def (p : ι → ℝ≥0∞) :
    bernoulliShiftMeasure p =
      (Measure.infinitePi fun _ : ℕ ↦ discreteSymbolMeasure p).map
        (oneSidedFullMeasurableEquiv ι) :=
  by rfl

/-- `PaperLib.Dynamics.bernoulliShiftMeasure p` is a probability measure whenever
`∑' a, p a = 1`. -/
theorem isProbabilityMeasure_bernoulliShiftMeasure {p : ι → ℝ≥0∞} (hp : ∑' a, p a = 1) :
    IsProbabilityMeasure (bernoulliShiftMeasure p) := by
  have _ : ∀ _ : ℕ, IsProbabilityMeasure (discreteSymbolMeasure p) :=
    fun _ ↦ isProbabilityMeasure_discreteSymbolMeasure hp
  exact ⟨by rw [bernoulliShiftMeasure_def,
    Measure.map_apply (oneSidedFullMeasurableEquiv ι).measurable .univ, Set.preimage_univ,
    measure_univ]⟩

/-- Cylinder measure formula for `PaperLib.Dynamics.bernoulliShiftMeasure`:
`bernoulliShiftMeasure p [w] = ∏ j : Fin n, p (w j)`. -/
theorem bernoulliShiftMeasure_cylinder [MeasurableSingletonClass ι]
    {p : ι → ℝ≥0∞} (hp : ∑' a, p a = 1) {n : ℕ} (w : Fin n → ι) :
    bernoulliShiftMeasure p (oneSidedCylinder (FullRel ι) w) = ∏ j : Fin n, p (w j) := by
  classical
  have hprob : ∀ _ : ℕ, IsProbabilityMeasure (discreteSymbolMeasure p) :=
    fun _ ↦ isProbabilityMeasure_discreteSymbolMeasure hp
  rw [bernoulliShiftMeasure_def, Measure.map_apply (oneSidedFullMeasurableEquiv ι).measurable
    (measurableSet_oneSidedCylinder (FullRel ι) w)]
  have hpre : (oneSidedFullMeasurableEquiv ι) ⁻¹' oneSidedCylinder (FullRel ι) w =
      ((Finset.range n : Finset ℕ) : Set ℕ).pi
        fun k ↦ if hk : k < n then {w ⟨k, hk⟩} else Set.univ := by
    ext x
    simp only [Set.mem_preimage, oneSidedFullMeasurableEquiv_apply, mem_oneSidedCylinder_iff,
      Set.mem_pi, Finset.mem_coe, Finset.mem_range]
    constructor
    · intro hx k hk
      rw [dite_eq_left hk, Set.mem_singleton_iff]
      exact hx ⟨k, hk⟩
    · intro hx j
      have h := hx j.1 j.2
      rw [dite_eq_left j.2, Set.mem_singleton_iff] at h
      exact h
  rw [hpre, @Measure.infinitePi_pi _ _ _ (fun _ : ℕ ↦ discreteSymbolMeasure p) hprob
    (Finset.range n) _ (fun k hk ↦ by
      rw [Finset.mem_range] at hk
      rw [dite_eq_left hk]
      exact measurableSet_singleton _)]
  rw [Finset.prod_range]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [dite_eq_left j.2, discreteSymbolMeasure_singleton]

private lemma semiconj_oneSidedFull_shift :
    Function.Semiconj (oneSidedFullMeasurableEquiv ι) (TauCeti.Probability.shift ι)
      (oneSidedMarkovShift (FullRel ι)) := fun x ↦ by
  apply Subtype.ext
  funext n
  exact (TauCeti.Probability.shift_apply x n).symm

/-- `Dynamics.oneSidedMarkovShift (FullRel ι)` is ergodic (and in particular measure-preserving)
with respect to `PaperLib.Dynamics.bernoulliShiftMeasure p` whenever `∑' a, p a = 1`. -/
theorem ergodic_oneSidedMarkovShift_bernoulliShiftMeasure {p : ι → ℝ≥0∞} (hp : ∑' a, p a = 1) :
    Ergodic (oneSidedMarkovShift (FullRel ι)) (bernoulliShiftMeasure p) := by
  have _ : IsProbabilityMeasure (discreteSymbolMeasure p) :=
    isProbabilityMeasure_discreteSymbolMeasure hp
  have herg := Measure.ergodic_shift_infinitePi_const (discreteSymbolMeasure p)
  have hmp_e : MeasurePreserving (oneSidedFullMeasurableEquiv ι)
      (Measure.infinitePi fun _ : ℕ ↦ discreteSymbolMeasure p) (bernoulliShiftMeasure p) :=
    ⟨(oneSidedFullMeasurableEquiv ι).measurable, rfl⟩
  exact hmp_e.ergodic_of_ergodic_semiconj herg (measurable_oneSidedMarkovShift (FullRel ι))
    semiconj_oneSidedFull_shift

/-- `Dynamics.oneSidedMarkovShift (FullRel ι)` preserves
`PaperLib.Dynamics.bernoulliShiftMeasure p` whenever `∑' a, p a = 1`. -/
theorem measurePreserving_oneSidedMarkovShift_bernoulliShiftMeasure {p : ι → ℝ≥0∞}
    (hp : ∑' a, p a = 1) :
    MeasurePreserving (oneSidedMarkovShift (FullRel ι))
      (bernoulliShiftMeasure p) (bernoulliShiftMeasure p) :=
  (ergodic_oneSidedMarkovShift_bernoulliShiftMeasure hp).toMeasurePreserving

/-- Exact cylinder independence of `PaperLib.Dynamics.bernoulliShiftMeasure`: separated cylinders
factor with zero mixing error (`ψ ≡ 0`). -/
theorem isPsiMixingWith_zero_bernoulliShiftMeasure [MeasurableSingletonClass ι]
    {p : ι → ℝ≥0∞} (hp : ∑' a, p a = 1) :
    IsPsiMixingWith (FullRel ι) (bernoulliShiftMeasure p) (fun _ ↦ 0) := by
  classical
  have hprob : ∀ _ : ℕ, IsProbabilityMeasure (discreteSymbolMeasure p) :=
    fun _ ↦ isProbabilityMeasure_discreteSymbolMeasure hp
  have _ : IsProbabilityMeasure (bernoulliShiftMeasure p) :=
    isProbabilityMeasure_bernoulliShiftMeasure hp
  intro n m k w v
  have hinter : bernoulliShiftMeasure p (oneSidedCylinder (FullRel ι) w ∩
      (oneSidedMarkovShift (FullRel ι))^[n + k] ⁻¹' oneSidedCylinder (FullRel ι) v) =
      bernoulliShiftMeasure p (oneSidedCylinder (FullRel ι) w) *
        bernoulliShiftMeasure p (oneSidedCylinder (FullRel ι) v) := by
    rw [bernoulliShiftMeasure_cylinder hp w, bernoulliShiftMeasure_cylinder hp v,
      bernoulliShiftMeasure_def, Measure.map_apply (oneSidedFullMeasurableEquiv ι).measurable
        ((measurableSet_oneSidedCylinder (FullRel ι) w).inter
          (((measurable_oneSidedMarkovShift (FullRel ι)).iterate (n + k))
            (measurableSet_oneSidedCylinder (FullRel ι) v)))]
    let I₁ : Finset ℕ := Finset.range n
    let I₂ : Finset ℕ := Finset.Ico (n + k) (n + k + m)
    have hdisj : Disjoint I₁ I₂ := by
      rw [Finset.disjoint_left]
      intro r hr₁ hr₂
      rw [Finset.mem_range] at hr₁
      rw [Finset.mem_Ico] at hr₂
      omega
    let t : ℕ → Set ι := fun r ↦
      if hr₁ : r < n then {w ⟨r, hr₁⟩}
      else if hr₂ : n + k ≤ r ∧ r < n + k + m then {v ⟨r - (n + k), by omega⟩}
      else Set.univ
    have hpre : (oneSidedFullMeasurableEquiv ι) ⁻¹' (oneSidedCylinder (FullRel ι) w ∩
        (oneSidedMarkovShift (FullRel ι))^[n + k] ⁻¹' oneSidedCylinder (FullRel ι) v) =
        ((I₁ ∪ I₂ : Finset ℕ) : Set ℕ).pi t := by
      ext x
      simp only [Set.mem_preimage, Set.mem_inter_iff, oneSidedFullMeasurableEquiv_apply,
        mem_oneSidedCylinder_iff, oneSidedMarkovShift_iterate_val_apply, Set.mem_pi,
        Finset.coe_union, Set.mem_union, Finset.mem_coe, I₁, I₂, Finset.mem_range, Finset.mem_Ico]
      constructor
      · rintro ⟨hxw, hxv⟩ r (hr₁ | hr₂)
        · simp only [t, dite_eq_left hr₁, Set.mem_singleton_iff]
          exact hxw ⟨r, hr₁⟩
        · have hnot : ¬ r < n := by omega
          simp only [t, dite_eq_right hnot, dite_eq_left hr₂, Set.mem_singleton_iff]
          have h := hxv ⟨r - (n + k), by omega⟩
          rwa [show r - (n + k) + (n + k) = r by omega] at h
      · intro hx
        refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩
        · have h := hx j.1 (Or.inl j.2)
          simpa only [t, dite_eq_left j.2, Set.mem_singleton_iff] using h
        · have hr₂ : n + k ≤ j.1 + (n + k) ∧ j.1 + (n + k) < n + k + m := by omega
          have hnot : ¬ j.1 + (n + k) < n := by omega
          have h := hx (j.1 + (n + k)) (Or.inr hr₂)
          simp only [t, dite_eq_right hnot, dite_eq_left hr₂, Set.mem_singleton_iff] at h
          have heq : (⟨j.1 + (n + k) - (n + k), by omega⟩ : Fin m) = j :=
            Fin.ext (Nat.add_sub_cancel j.1 (n + k))
          rwa [heq] at h
    rw [hpre, @Measure.infinitePi_pi _ _ _ (fun _ : ℕ ↦ discreteSymbolMeasure p) hprob
      (I₁ ∪ I₂) t (fun r hr ↦ by
        simp only [Finset.mem_union, I₁, I₂, Finset.mem_range, Finset.mem_Ico] at hr
        rcases hr with hr₁ | hr₂
        · simp only [t, dite_eq_left hr₁]; exact measurableSet_singleton _
        · have hnot : ¬ r < n := by omega
          simp only [t, dite_eq_right hnot, dite_eq_left hr₂]; exact measurableSet_singleton _)]
    rw [Finset.prod_union hdisj]
    congr 1
    · rw [Finset.prod_range]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      simp only [t, dite_eq_left j.2, discreteSymbolMeasure_singleton]
    · let emb : ℕ ↪ ℕ := ⟨fun j ↦ j + (n + k), add_left_injective (n + k)⟩
      have hI₂ : I₂ = (Finset.range m).map emb := by
        ext r
        simp only [I₂, Finset.mem_Ico, Finset.mem_map, Finset.mem_range, emb,
          Function.Embedding.coeFn_mk]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨r - (n + k), by omega, by omega⟩,
          fun ⟨j, hj, hr⟩ ↦ by omega⟩
      rw [hI₂, Finset.prod_map, Finset.prod_range]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      have hr₂ : n + k ≤ j.1 + (n + k) ∧ j.1 + (n + k) < n + k + m := by omega
      have hnot : ¬ j.1 + (n + k) < n := by omega
      change discreteSymbolMeasure p (t (j.1 + (n + k))) = p (v j)
      simp only [t, dite_eq_right hnot, dite_eq_left hr₂, discreteSymbolMeasure_singleton]
      exact congrArg (fun idx ↦ p (v idx)) (Fin.ext (Nat.add_sub_cancel j.1 (n + k)))
  rw [hinter, ENNReal.toReal_mul, sub_self, abs_zero, zero_mul, zero_mul]

/-- Every countable-alphabet Bernoulli shift probability measure is exponentially $\psi$-mixing. -/
theorem isExpPsiMixing_bernoulliShiftMeasure [MeasurableSingletonClass ι]
    {p : ι → ℝ≥0∞} (hp : ∑' a, p a = 1) :
    IsExpPsiMixing (FullRel ι) (bernoulliShiftMeasure p) :=
  IsExpPsiMixing.of_isPsiMixingWith_zero (isPsiMixingWith_zero_bernoulliShiftMeasure hp)

end CountableBernoulliShift

/-! ### 4. Concrete Positive Witnesses and Non-Mixing Sharpness Witness -/

section ConcreteWitnesses

/-- Uniform $(1/2, 1/2)$ weight function on `Fin 2`. -/
noncomputable def bernoulliFinTwoWeight : Fin 2 → ℝ≥0∞ := fun _ ↦ (2 : ℝ≥0∞)⁻¹

lemma bernoulliFinTwoWeight_def : bernoulliFinTwoWeight = fun _ : Fin 2 ↦ (2 : ℝ≥0∞)⁻¹ := by rfl

lemma tsum_bernoulliFinTwoWeight : ∑' a : Fin 2, bernoulliFinTwoWeight a = 1 := by
  rw [tsum_fintype, Fin.sum_univ_two, bernoulliFinTwoWeight_def]
  exact ENNReal.inv_two_add_inv_two

/-- **Positive witness 1 (binary Bernoulli shift)**: the uniform $(1/2, 1/2)$ Bernoulli shift on
`OneSidedMarkovSpace (FullRel (Fin 2))` is exponentially $\psi$-mixing. -/
theorem isExpPsiMixing_bernoulliShiftMeasure_fin_two :
    IsExpPsiMixing (FullRel (Fin 2)) (bernoulliShiftMeasure bernoulliFinTwoWeight) :=
  isExpPsiMixing_bernoulliShiftMeasure tsum_bernoulliFinTwoWeight

/-- Countable geometric weight `p(n) = 2^{-(n + 1)}` on `ℕ`. -/
noncomputable def geometricNatWeight (n : ℕ) : ℝ≥0∞ := (2 : ℝ≥0∞)⁻¹ ^ (n + 1)

lemma geometricNatWeight_def (n : ℕ) : geometricNatWeight n = (2 : ℝ≥0∞)⁻¹ ^ (n + 1) := by rfl

lemma tsum_geometricNatWeight : ∑' n : ℕ, geometricNatWeight n = 1 := by
  simp_rw [geometricNatWeight_def, pow_succ', ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
  have hsub : (1 : ℝ≥0∞) - (2 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ := by
    rw [ENNReal.sub_eq_of_eq_add (ENNReal.inv_ne_top.mpr (by simp))
      ENNReal.inv_two_add_inv_two.symm]
  rw [hsub, inv_inv]
  exact ENNReal.inv_mul_cancel (by simp) (by simp)

/-- **Positive witness 2 (countable geometric Bernoulli shift)**: the Bernoulli shift on
`OneSidedMarkovSpace (FullRel ℕ)` with geometric symbol distribution `p(n) = 2^{-(n + 1)}` is
exponentially $\psi$-mixing. -/
theorem isExpPsiMixing_bernoulliShiftMeasure_nat_geometric :
    IsExpPsiMixing (FullRel ℕ) (bernoulliShiftMeasure geometricNatWeight) :=
  isExpPsiMixing_bernoulliShiftMeasure tsum_geometricNatWeight

/-- Alternating sequence `(0, 1, 0, 1, …)` in `OneSidedMarkovSpace SwapRel`. -/
def swapRelAltZero : OneSidedMarkovSpace SwapRel :=
  ⟨fun n ↦ if Even n then 0 else 1, fun n ↦ by
    by_cases hn : Even n <;> simp [hn, Nat.even_add_one]⟩

/-- Alternating sequence `(1, 0, 1, 0, …)` in `OneSidedMarkovSpace SwapRel`. -/
def swapRelAltOne : OneSidedMarkovSpace SwapRel :=
  ⟨fun n ↦ if Even n then 1 else 0, fun n ↦ by
    by_cases hn : Even n <;> simp [hn, Nat.even_add_one]⟩

/-- Period-2 shift-invariant probability measure `(1/2) (δ_{(01)^∞} + δ_{(10)^∞})` on
`OneSidedMarkovSpace SwapRel`. -/
noncomputable def swapRelPeriodTwoMeasure : Measure (OneSidedMarkovSpace SwapRel) :=
  (2 : ℝ≥0∞)⁻¹ • (Measure.dirac swapRelAltZero + Measure.dirac swapRelAltOne)

lemma swapRelPeriodTwoMeasure_def :
    swapRelPeriodTwoMeasure =
      (2 : ℝ≥0∞)⁻¹ • (Measure.dirac swapRelAltZero + Measure.dirac swapRelAltOne) := by rfl

/-- `PaperLib.Dynamics.swapRelPeriodTwoMeasure` is a probability measure. -/
theorem isProbabilityMeasure_swapRelPeriodTwoMeasure :
    IsProbabilityMeasure swapRelPeriodTwoMeasure :=
  ⟨by simp [swapRelPeriodTwoMeasure_def, ENNReal.inv_two_add_inv_two]⟩

/-- `PaperLib.Dynamics.swapRelPeriodTwoMeasure` is preserved by `oneSidedMarkovShift SwapRel`. -/
theorem measurePreserving_oneSidedMarkovShift_swapRelPeriodTwoMeasure :
    MeasurePreserving (oneSidedMarkovShift SwapRel)
      swapRelPeriodTwoMeasure swapRelPeriodTwoMeasure := by
  have hs0 : oneSidedMarkovShift SwapRel swapRelAltZero = swapRelAltOne :=
    Subtype.ext <| funext fun n ↦ by
      simp only [oneSidedMarkovShift_val_apply, swapRelAltZero, swapRelAltOne, Nat.even_add_one]
      by_cases hn : Even n <;> simp [hn]
  have hs1 : oneSidedMarkovShift SwapRel swapRelAltOne = swapRelAltZero :=
    Subtype.ext <| funext fun n ↦ by
      simp only [oneSidedMarkovShift_val_apply, swapRelAltZero, swapRelAltOne, Nat.even_add_one]
      by_cases hn : Even n <;> simp [hn]
  refine ⟨measurable_oneSidedMarkovShift SwapRel, ?_⟩
  rw [swapRelPeriodTwoMeasure_def, Measure.map_smul,
    Measure.map_add _ _ (measurable_oneSidedMarkovShift SwapRel),
    Measure.map_dirac' (measurable_oneSidedMarkovShift SwapRel),
    Measure.map_dirac' (measurable_oneSidedMarkovShift SwapRel), hs0, hs1, add_comm]
  exact (measurable_oneSidedMarkovShift SwapRel).aemeasurable

/-- **Negative sharpness witness**: the period-2 shift-invariant probability measure on the
non-primitive shift `SwapRel` is not exponentially $\psi$-mixing. -/
theorem not_isExpPsiMixing_swapRelPeriodTwoMeasure :
    ¬ IsExpPsiMixing SwapRel swapRelPeriodTwoMeasure := by
  rintro ⟨C₁, ρ, ψ, _, hρ, _, _, hψ_exp, hmix⟩
  let w : Fin 1 → Fin 2 := fun _ ↦ 0
  have hmem0 : swapRelAltZero ∈ oneSidedCylinder SwapRel w := fun j ↦ by
    fin_cases j; simp [swapRelAltZero, w]
  have hnot1 : swapRelAltOne ∉ oneSidedCylinder SwapRel w := fun h ↦ by
    have h0 := h 0; simp [swapRelAltOne, w] at h0
  have hmeas_w : swapRelPeriodTwoMeasure (oneSidedCylinder SwapRel w) = (2 : ℝ≥0∞)⁻¹ := by
    rw [swapRelPeriodTwoMeasure_def]
    simp [Measure.dirac_apply' _ (measurableSet_oneSidedCylinder SwapRel w), hmem0, hnot1]
  have hinter_even (j : ℕ) :
      oneSidedCylinder SwapRel w ∩
        (oneSidedMarkovShift SwapRel)^[1 + (2 * j)] ⁻¹' oneSidedCylinder SwapRel w = ∅ := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_preimage, mem_oneSidedCylinder_iff,
      oneSidedMarkovShift_iterate_val_apply, Set.mem_empty_iff_false, iff_false, not_and]
    intro hx0 hx1
    have ha : x.1 0 = 0 := hx0 0
    have hb : x.1 (2 * j + 1) = 0 := by simpa [w, add_comm] using hx1 0
    have hpar : ∀ r : ℕ, x.1 r = if Even r then 0 else 1 := fun r ↦ by
      induction r with
      | zero => simpa using ha
      | succ t ih =>
        have hne : x.1 t ≠ x.1 (t + 1) := (swapRel_iff _ _).mp (x.2 t)
        rw [ih] at hne
        have hcases : x.1 (t + 1) = 0 ∨ x.1 (t + 1) = 1 := by
          generalize x.1 (t + 1) = c
          fin_cases c <;> simp
        rcases hcases with hc | hc <;> by_cases ht : Even t <;>
          simp [ht, hc, Nat.even_add_one] at hne ⊢
    have hodd := hpar (2 * j + 1)
    rw [hb, ite_eq_right (by rw [Nat.even_add_one, not_not]; exact even_two_mul j)] at hodd
    exact zero_ne_one hodd
  have hbound (j : ℕ) : (1 : ℝ) ≤ ψ (2 * j) := by
    have h := hmix 1 1 (2 * j) w w
    rw [hinter_even j, measure_empty, ENNReal.toReal_zero, hmeas_w, ENNReal.toReal_inv,
      ENNReal.toReal_ofNat] at h
    norm_num at h
    linarith
  have htend : Tendsto (fun j : ℕ ↦ C₁ * Real.exp (-ρ * (2 * j : ℕ))) atTop (𝓝 0) := by
    have hlin : Tendsto (fun j : ℕ ↦ -ρ * (2 * j : ℕ)) atTop atBot := by
      have h2 : Tendsto (fun j : ℕ ↦ (2 * j : ℝ)) atTop atTop :=
        Tendsto.const_mul_atTop zero_lt_two tendsto_natCast_atTop_atTop
      have hneg : Tendsto (fun x : ℝ ↦ (-ρ) * x) atTop atBot :=
        Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hρ) tendsto_id
      exact (hneg.comp h2).congr fun j ↦ by simp
    simpa [mul_zero] using (Real.tendsto_exp_atBot.comp hlin).const_mul C₁
  obtain ⟨j, hj⟩ := (htend.eventually (gt_mem_nhds zero_lt_one)).exists
  linarith [hbound j, hψ_exp (2 * j)]

end ConcreteWitnesses

end PaperLib.Dynamics
