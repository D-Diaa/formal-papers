/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.Ergodic.KoopmanSpectrum
public import PaperLib.Dynamics.Ergodic.MixingCriterion
public import PaperLib.Dynamics.Ergodic.RokhlinAlpern.Basic

import Mathlib.MeasureTheory.Measure.MeasuredSets
import Mathlib.NumberTheory.Real.Irrational
import PaperLib.Analysis.LectureErgodicTransformations.ProductMixing
import PaperLib.Dynamics.Ergodic.HalmosMetric
import PaperLib.Dynamics.Ergodic.ProductSpectrum
import PaperLib.Dynamics.Ergodic.UniqueErgodicity

/-!
# Rigidity of Measure-Preserving Transformations

This module develops, unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), measure-theoretic rigidity along an unbounded return-time sequence `ρ : ℕ → ℕ`
for finite-measure-preserving transformations:

1. **Definitions and core API**: `MeasureTheory.IsRigidAlong` and `MeasureTheory.IsRigid`,
   including finite-measure guards, subsequence stability, `a.e.` congruence, and generating
   set-semiring approximation criteria.
2. **Koopman `L²` and spectral characterizations**: `IsRigidAlong` is equivalent to strong
   operator convergence `(U_T)^[ρ n] u → u` on `Lp ℂ 2 μ`, and for systems with discrete spectrum
   it is equivalent to `c ^ (ρ n) → 1` on the point spectrum.
3. **Factor invariance and automatic a.e. invertibility**: descent along `a.e.` semiconjugacies,
   invariance under mod-0 measurable isomorphism (`IsMeasurablyIsomorphic`), and existence of an
   `a.e.` measure-preserving inverse on standard Borel probability spaces.
4. **Rokhlin towers, weak-mixing spectrum, and circle rotations**: atomless ergodicity implies
   aperiodicity (`Ergodic.isAperiodic_of_isAtomless`) and Rokhlin towers, a self-contained spectral
   equivalence for weak mixing, incompatibility with strong mixing on nontrivial spaces, circle
   rotation criteria, and nontrivial witnesses on `UnitAddCircle` and `ℕ → Bool`.

## Main definitions

- `MeasureTheory.IsRigidAlong`: rigidity of `T` with respect to `μ` along `ρ : ℕ → ℕ`.
- `MeasureTheory.IsRigid`: existence of a rigidity sequence `ρ : ℕ → ℕ` for `T` with respect to `μ`.

## Main results

- `MeasureTheory.isRigidAlong_iff`, `MeasureTheory.isRigidAlong_def`,
  `MeasureTheory.IsRigidAlong.isFiniteMeasure`, `MeasureTheory.IsRigidAlong.measurePreserving`,
  `MeasureTheory.IsRigidAlong.tendsto_atTop`,
  `MeasureTheory.IsRigidAlong.tendsto_measureReal_symmDiff`,
  `MeasureTheory.isRigidAlong_iff_of_isFiniteMeasure`, `MeasureTheory.IsRigidAlong.comp_tendsto`,
  `MeasureTheory.IsRigidAlong.congr_ae`, `MeasureTheory.isRigidAlong_id`,
  `MeasureTheory.isRigid_iff`, `MeasureTheory.isRigid_def`, `MeasureTheory.IsRigidAlong.isRigid`,
  `MeasureTheory.IsRigid.isFiniteMeasure`, `MeasureTheory.IsRigid.measurePreserving`:
  characterizations and core API for rigidity.
- `MeasureTheory.IsRigidAlong.of_forall_approx_symmDiff`,
  `MeasureTheory.IsRigidAlong.of_generateFrom_isSetSemiring`:
  symmetric-difference approximation and generating set-semiring criteria.
- `MeasureTheory.MeasurePreserving.isRigidAlong_iff_tendsto_l2_complex`,
  `MeasureTheory.HasDiscreteSpectrum.isRigidAlong_iff_tendsto_pow_one`,
  `MeasureTheory.HasDiscreteSpectrum.isRigidAlong_iff_tendsto_pow_one_of_ergodic`:
  Koopman `L²` and discrete-spectrum characterizations.
- `MeasureTheory.MeasurePreserving.isRigidAlong_of_ae_semiconj`,
  `MeasureTheory.MeasurePreserving.isRigid_of_ae_semiconj`,
  `MeasureTheory.IsMeasurablyIsomorphic.isRigidAlong_iff`,
  `MeasureTheory.IsMeasurablyIsomorphic.isRigid_iff`,
  `MeasureTheory.IsRigidAlong.exists_ae_inv`, `MeasureTheory.IsRigid.exists_ae_inv`:
  factor descent, mod-0 isomorphism invariance, and automatic `a.e.` invertibility.
- `MeasureTheory.Ergodic.isAperiodic_of_isAtomless`,
  `MeasureTheory.Ergodic.exists_rokhlin_tower_of_isAtomless`,
  `MeasureTheory.Ergodic.isWeaklyMixing_iff_koopmanPointSpectrum_eq_singleton'`,
  `MeasureTheory.IsRigid.not_isStronglyMixing_of_exists_measurableSet`:
  atomless ergodicity, Rokhlin towers, weak-mixing spectrum, and strong-mixing obstruction.
- `AddCircle.isRigidAlong_add_left_of_tendsto_nsmul`,
  `AddCircle.isRigidAlong_unitAddCircle_of_tendsto_exp`,
  `MeasureTheory.exists_nontrivial_isRigidAlong`, `MeasureTheory.exists_nontrivial_not_isRigid`:
  circle rotation criteria and nontrivial positive/negative witnesses.

## References

- P. Walters, *An Introduction to Ergodic Theory*, Springer, New York (1982),
  DOI: `10.1007/978-1-4612-5775-2`.
- E. Glasner, *Ergodic Theory via Joinings*, Mathematical Surveys and Monographs **101**,
  American Mathematical Society, Providence, RI (2003), DOI: `10.1090/surv/101`.
- M. Einsiedler and T. Ward, *Ergodic Theory with a View Towards Number Theory*, Springer,
  London (2011), DOI: `10.1007/978-0-85729-021-2`.
- H. Furstenberg, *Recurrence in Ergodic Theory and Combinatorial Number Theory*,
  Princeton University Press, Princeton, NJ (1981), DOI: `10.1515/9781400855162`.

## Tags

ergodic theory, rigidity, Koopman operator, discrete spectrum, Rokhlin tower,
weak mixing, strong mixing
-/

public section

open Filter Finset Function Set
open scoped ENNReal symmDiff Topology InnerProductSpace

namespace MeasureTheory

/-! ### 1. Definitions and Basic Properties -/

section Defs

variable {X : Type*} [MeasurableSpace X]

/-- A transformation `T : X → X` is **rigid along** `ρ : ℕ → ℕ` with respect to `μ : Measure X`
if `μ` is a finite measure, `T` preserves `μ`, `ρ n → ∞`, and for every measurable set `A`,
`μ.real ((T^[ρ n] ⁻¹' A) ∆ A) → 0`. -/
def IsRigidAlong (T : X → X) (μ : Measure X) (ρ : ℕ → ℕ) : Prop :=
  IsFiniteMeasure μ ∧ MeasurePreserving T μ μ ∧ Tendsto ρ atTop atTop ∧
    ∀ ⦃A : Set X⦄, MeasurableSet A →
      Tendsto (fun n : ℕ ↦ μ.real ((T^[ρ n] ⁻¹' A) ∆ A)) atTop (𝓝 0)

/-- Logical characterization of `MeasureTheory.IsRigidAlong`. -/
@[simp, grind =]
theorem isRigidAlong_iff {T : X → X} {μ : Measure X} {ρ : ℕ → ℕ} :
    IsRigidAlong T μ ρ ↔
      IsFiniteMeasure μ ∧ MeasurePreserving T μ μ ∧ Tendsto ρ atTop atTop ∧
        ∀ ⦃A : Set X⦄, MeasurableSet A →
          Tendsto (fun n : ℕ ↦ μ.real ((T^[ρ n] ⁻¹' A) ∆ A)) atTop (𝓝 0) := by
  rfl

/-- Definitional equality unfolding `MeasureTheory.IsRigidAlong`. -/
theorem isRigidAlong_def (T : X → X) (μ : Measure X) (ρ : ℕ → ℕ) :
    IsRigidAlong T μ ρ =
      (IsFiniteMeasure μ ∧ MeasurePreserving T μ μ ∧ Tendsto ρ atTop atTop ∧
        ∀ ⦃A : Set X⦄, MeasurableSet A →
          Tendsto (fun n : ℕ ↦ μ.real ((T^[ρ n] ⁻¹' A) ∆ A)) atTop (𝓝 0)) :=
  propext isRigidAlong_iff

/-- A measure admitting a rigid transformation is finite. -/
theorem IsRigidAlong.isFiniteMeasure {T : X → X} {μ : Measure X} {ρ : ℕ → ℕ}
    (h : IsRigidAlong T μ ρ) : IsFiniteMeasure μ := h.1

/-- A rigid transformation is measure-preserving. -/
theorem IsRigidAlong.measurePreserving {T : X → X} {μ : Measure X} {ρ : ℕ → ℕ}
    (h : IsRigidAlong T μ ρ) : MeasurePreserving T μ μ := h.2.1

/-- The rigidity time sequence diverges to infinity. -/
theorem IsRigidAlong.tendsto_atTop {T : X → X} {μ : Measure X} {ρ : ℕ → ℕ}
    (h : IsRigidAlong T μ ρ) : Tendsto ρ atTop atTop := h.2.2.1

/-- Symmetric-difference return convergence for a measurable set under `IsRigidAlong`. -/
theorem IsRigidAlong.tendsto_measureReal_symmDiff {T : X → X} {μ : Measure X} {ρ : ℕ → ℕ}
    (h : IsRigidAlong T μ ρ) {A : Set X} (hA : MeasurableSet A) :
    Tendsto (fun n : ℕ ↦ μ.real ((T^[ρ n] ⁻¹' A) ∆ A)) atTop (𝓝 0) :=
  h.2.2.2 hA

/-- Characterization of `IsRigidAlong` on a finite measure space. -/
theorem isRigidAlong_iff_of_isFiniteMeasure {T : X → X} {μ : Measure X} [IsFiniteMeasure μ]
    {ρ : ℕ → ℕ} :
    IsRigidAlong T μ ρ ↔
      MeasurePreserving T μ μ ∧ Tendsto ρ atTop atTop ∧
        ∀ ⦃A : Set X⦄, MeasurableSet A →
          Tendsto (fun n : ℕ ↦ μ.real ((T^[ρ n] ⁻¹' A) ∆ A)) atTop (𝓝 0) :=
  ⟨fun h ↦ ⟨h.2.1, h.2.2⟩, fun h ↦ ⟨‹IsFiniteMeasure μ›, h.1, h.2⟩⟩

/-- Rigidity along `ρ` passes to reindexing `ρ ∘ ψ` whenever `ψ n → ∞`. -/
theorem IsRigidAlong.comp_tendsto {T : X → X} {μ : Measure X} {ρ : ℕ → ℕ}
    (h : IsRigidAlong T μ ρ) {ψ : ℕ → ℕ} (hψ : Tendsto ψ atTop atTop) :
    IsRigidAlong T μ (ρ ∘ ψ) :=
  ⟨h.1, h.2.1, h.2.2.1.comp hψ, fun _ hA ↦ (h.2.2.2 hA).comp hψ⟩

private lemma iterate_ae_eq_of_ae_eq {T T' : X → X} {μ : Measure X}
    (hT : MeasurePreserving T μ μ) (hTT' : T =ᵐ[μ] T') (k : ℕ) :
    T^[k] =ᵐ[μ] T'^[k] := by
  induction k with
  | zero => exact EventuallyEq.rfl
  | succ k ih =>
    have hcomp : (fun x ↦ T (T^[k] x)) =ᵐ[μ] fun x ↦ T' (T^[k] x) :=
      (hT.iterate k).quasiMeasurePreserving.ae_eq_comp hTT'
    have hstep : (fun x ↦ T' (T^[k] x)) =ᵐ[μ] fun x ↦ T' (T'^[k] x) :=
      ih.mono fun _ hx ↦ congrArg T' hx
    rw [Function.iterate_succ', Function.iterate_succ']
    filter_upwards [hcomp, hstep] with x h1 h2
    exact h1.trans h2

/-- Rigidity along `ρ` is preserved under `μ`-almost-everywhere equality of measurable maps. -/
theorem IsRigidAlong.congr_ae {T T' : X → X} {μ : Measure X} {ρ : ℕ → ℕ}
    (h : IsRigidAlong T μ ρ) (hT' : Measurable T') (hTT' : T =ᵐ[μ] T') :
    IsRigidAlong T' μ ρ := by
  have hmp : MeasurePreserving T' μ μ := h.measurePreserving.congr hT' hTT'
  refine ⟨h.1, hmp, h.2.2.1, fun A hA ↦ ?_⟩
  refine (h.2.2.2 hA).congr fun n ↦ ?_
  have hpre : (T^[ρ n] ⁻¹' A : Set X) =ᵐ[μ] T'^[ρ n] ⁻¹' A :=
    (iterate_ae_eq_of_ae_eq h.measurePreserving hTT' (ρ n)).preimage A
  exact measureReal_congr (hpre.symmDiff .rfl)

/-- The identity map is rigid along any divergent sequence on a finite measure space. -/
theorem isRigidAlong_id {μ : Measure X} [IsFiniteMeasure μ] {ρ : ℕ → ℕ}
    (hρ : Tendsto ρ atTop atTop) : IsRigidAlong (id : X → X) μ ρ :=
  ⟨‹IsFiniteMeasure μ›, MeasurePreserving.id μ, hρ, fun A _ ↦ by
    simp_rw [Function.iterate_id, Set.preimage_id, symmDiff_self, Set.bot_eq_empty,
      measureReal_empty]
    exact tendsto_const_nhds⟩

/-- A transformation `T : X → X` is **rigid** with respect to `μ` if there exists a sequence
`ρ : ℕ → ℕ` with `ρ n → ∞` along which `T` is rigid. -/
def IsRigid (T : X → X) (μ : Measure X := by volume_tac) : Prop :=
  ∃ ρ : ℕ → ℕ, IsRigidAlong T μ ρ

/-- Logical characterization of `MeasureTheory.IsRigid`. -/
@[simp, grind =]
theorem isRigid_iff {T : X → X} {μ : Measure X} :
    IsRigid T μ ↔ ∃ ρ : ℕ → ℕ, IsRigidAlong T μ ρ := by
  rfl

/-- Definitional equality unfolding `MeasureTheory.IsRigid`. -/
theorem isRigid_def (T : X → X) (μ : Measure X) :
    IsRigid T μ = ∃ ρ : ℕ → ℕ, IsRigidAlong T μ ρ :=
  propext isRigid_iff

/-- Witnessing `IsRigidAlong` implies `IsRigid`. -/
theorem IsRigidAlong.isRigid {T : X → X} {μ : Measure X} {ρ : ℕ → ℕ}
    (h : IsRigidAlong T μ ρ) : IsRigid T μ := ⟨ρ, h⟩

/-- A measure admitting a rigid transformation is finite. -/
theorem IsRigid.isFiniteMeasure {T : X → X} {μ : Measure X} (h : IsRigid T μ) :
    IsFiniteMeasure μ := let ⟨_, hρ⟩ := h; hρ.isFiniteMeasure

/-- A rigid transformation is measure-preserving. -/
theorem IsRigid.measurePreserving {T : X → X} {μ : Measure X} (h : IsRigid T μ) :
    MeasurePreserving T μ μ := let ⟨_, hρ⟩ := h; hρ.measurePreserving

end Defs

/-! ### 2. Approximation Criteria and Generating Set-Semiring Reduction -/

section Approx

variable {X : Type*} [mX : MeasurableSpace X] {T : X → X} {μ : Measure X} [IsFiniteMeasure μ]

private lemma measureReal_preimage_symmDiff_sub_le (hT : MeasurePreserving T μ μ)
    {A A' : Set X} (hA : MeasurableSet A) (hA' : MeasurableSet A') (k : ℕ) :
    μ.real ((T^[k] ⁻¹' A) ∆ A) ≤
      μ.real ((T^[k] ⁻¹' A') ∆ A') + 2 * μ.real (A ∆ A') := by
  have hTk := hT.iterate k
  have hsub : (T^[k] ⁻¹' A) ∆ A ⊆
      T^[k] ⁻¹' (A ∆ A') ∪ ((T^[k] ⁻¹' A') ∆ A') ∪ (A' ∆ A) := by
    intro x hx
    simp only [Set.mem_symmDiff, Set.mem_preimage, Set.mem_union] at hx ⊢
    tauto
  have h1 : μ.real (T^[k] ⁻¹' (A ∆ A')) = μ.real (A ∆ A') :=
    hTk.measureReal_preimage (hA.symmDiff hA').nullMeasurableSet
  have h2 : μ.real (A' ∆ A) = μ.real (A ∆ A') := by rw [symmDiff_comm]
  calc
    μ.real ((T^[k] ⁻¹' A) ∆ A)
        ≤ μ.real ((T^[k] ⁻¹' (A ∆ A') ∪ ((T^[k] ⁻¹' A') ∆ A')) ∪ (A' ∆ A)) :=
          measureReal_mono hsub
    _ ≤ μ.real (T^[k] ⁻¹' (A ∆ A') ∪ ((T^[k] ⁻¹' A') ∆ A')) + μ.real (A' ∆ A) :=
          measureReal_union_le _ _
    _ ≤ (μ.real (T^[k] ⁻¹' (A ∆ A')) + μ.real ((T^[k] ⁻¹' A') ∆ A')) + μ.real (A' ∆ A) := by
          gcongr
          exact measureReal_union_le _ _
    _ = μ.real ((T^[k] ⁻¹' A') ∆ A') + 2 * μ.real (A ∆ A') := by rw [h1, h2]; ring

/-- **Approximation criterion for rigidity:** a finite-measure-preserving transformation `T` is
rigid along `ρ` if every measurable set `A` can be approximated arbitrarily closely in
`μ.real (A ∆ A')` by measurable sets `A'` satisfying `μ.real ((T^[ρ n] ⁻¹' A') ∆ A') → 0`. -/
theorem IsRigidAlong.of_forall_approx_symmDiff (hT : MeasurePreserving T μ μ) {ρ : ℕ → ℕ}
    (hρ : Tendsto ρ atTop atTop)
    (happrox : ∀ ⦃A : Set X⦄, MeasurableSet A → ∀ ε > 0, ∃ A' : Set X, MeasurableSet A' ∧
      μ.real (A ∆ A') < ε ∧
      Tendsto (fun n : ℕ ↦ μ.real ((T^[ρ n] ⁻¹' A') ∆ A')) atTop (𝓝 0)) :
    IsRigidAlong T μ ρ := by
  refine ⟨‹IsFiniteMeasure μ›, hT, hρ, fun A hA ↦ ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨A', hA', hAA', htend⟩ := happrox hA (ε / 4) (by positivity)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn ↦ ?_⟩
  have h1 : μ.real ((T^[ρ n] ⁻¹' A') ∆ A') < ε / 2 :=
    (le_abs_self _).trans_lt (by simpa only [Real.dist_eq, sub_zero] using hN n hn)
  have hle := measureReal_preimage_symmDiff_sub_le hT hA hA' (ρ n)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  linarith

/-- **Generating set-semiring criterion for rigidity:** if `C` is a set-semiring generating the
σ-algebra and covering `X` modulo `μ`-null sets, and `μ.real ((T^[ρ n] ⁻¹' A) ∆ A) → 0` for all
`A ∈ C`, then `T` is rigid along `ρ`. -/
theorem IsRigidAlong.of_generateFrom_isSetSemiring {C : Set (Set X)}
    (hT : MeasurePreserving T μ μ) (hC : IsSetSemiring C)
    (hC_cov : ∃ D : Set (Set X), D.Countable ∧ D ⊆ C ∧ μ (⋃₀ D)ᶜ = 0)
    (hm : mX = MeasurableSpace.generateFrom C) {ρ : ℕ → ℕ} (hρ : Tendsto ρ atTop atTop)
    (hrig : ∀ ⦃A : Set X⦄, A ∈ C →
      Tendsto (fun n : ℕ ↦ μ.real ((T^[ρ n] ⁻¹' A) ∆ A)) atTop (𝓝 0)) :
    IsRigidAlong T μ ρ := by
  refine IsRigidAlong.of_forall_approx_symmDiff hT hρ fun A hA ε hε ↦ ?_
  obtain ⟨A', hA'C, hA'_lt⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetSemiring
    hC hC_cov hm hA (ENNReal.ofReal_pos.mpr hε)
  have hA'_meas : MeasurableSet A' := hm ▸ measurableSet_generateFrom_of_mem_supClosure hA'C
  have hA'_real : μ.real (A ∆ A') < ε := by
    rw [symmDiff_comm]
    exact ENNReal.toReal_lt_of_lt_ofReal hA'_lt
  refine ⟨A', hA'_meas, hA'_real, ?_⟩
  obtain ⟨P, hPC⟩ := hC.mem_supClosure_iff.mp hA'C
  have hA'_eq : A' = ⋃ a ∈ P.parts, a := by
    simpa only [Finset.sup_eq_iSup, iSup_eq_iUnion, id_eq] using P.sup_parts.symm
  have hle_sum (n : ℕ) : μ.real ((T^[ρ n] ⁻¹' A') ∆ A') ≤
      ∑ a ∈ P.parts, μ.real ((T^[ρ n] ⁻¹' a) ∆ a) := by
    have hsub : (T^[ρ n] ⁻¹' A') ∆ A' ⊆ ⋃ a ∈ P.parts, ((T^[ρ n] ⁻¹' a) ∆ a) := by
      intro x hx
      rw [hA'_eq] at hx
      simp only [Set.mem_symmDiff, Set.mem_preimage, Set.mem_iUnion, exists_prop] at hx ⊢
      rcases hx with ⟨⟨a, ha, hxa⟩, hnot⟩ | ⟨⟨a, ha, hxa⟩, hnot⟩
      · exact ⟨a, ha, Or.inl ⟨hxa, fun hxna ↦ hnot ⟨a, ha, hxna⟩⟩⟩
      · exact ⟨a, ha, Or.inr ⟨hxa, fun hxna ↦ hnot ⟨a, ha, hxna⟩⟩⟩
    exact (measureReal_mono hsub (measure_ne_top μ _)).trans
      (measureReal_biUnion_finset_le P.parts fun a ↦ (T^[ρ n] ⁻¹' a) ∆ a)
  have hsum_zero : Tendsto (fun n : ℕ ↦ ∑ a ∈ P.parts, μ.real ((T^[ρ n] ⁻¹' a) ∆ a))
      atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using
      tendsto_finsetSum P.parts fun a ha ↦ hrig (hPC ha)
  exact squeeze_zero (fun _ ↦ measureReal_nonneg) hle_sum hsum_zero

end Approx

/-! ### 3. Koopman `L²` and Discrete-Spectrum Characterizations -/

section KoopmanL2

variable {X : Type*} [MeasurableSpace X] {T : X → X} {μ : Measure X}

private lemma compMeasurePreserving_iterate_smul (hT : MeasurePreserving T μ μ)
    (c : ℂ) (u : Lp ℂ 2 μ) (k : ℕ) :
    (Lp.compMeasurePreserving (E := ℂ) (p := 2) T hT)^[k] (c • u) =
      c • (Lp.compMeasurePreserving (E := ℂ) (p := 2) T hT)^[k] u := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
      ← Lp.compMeasurePreservingₗᵢ_apply ℂ hT, map_smul, Lp.compMeasurePreservingₗᵢ_apply]

private lemma compMeasurePreserving_iterate_add (hT : MeasurePreserving T μ μ)
    (u v : Lp ℂ 2 μ) (k : ℕ) :
    (Lp.compMeasurePreserving (E := ℂ) (p := 2) T hT)^[k] (u + v) =
      (Lp.compMeasurePreserving (E := ℂ) (p := 2) T hT)^[k] u +
      (Lp.compMeasurePreserving (E := ℂ) (p := 2) T hT)^[k] v := by
  rw [Lp.compMeasurePreserving_iterate hT k, map_add,
    ← Lp.compMeasurePreserving_iterate hT k]

private lemma dist_compMeasurePreserving_iterate (hT : MeasurePreserving T μ μ)
    (u v : Lp ℂ 2 μ) (k : ℕ) :
    dist ((Lp.compMeasurePreserving (E := ℂ) (p := 2) T hT)^[k] u)
        ((Lp.compMeasurePreserving (E := ℂ) (p := 2) T hT)^[k] v) = dist u v := by
  rw [Lp.compMeasurePreserving_iterate hT k, dist_eq_norm, ← map_sub,
    Lp.norm_compMeasurePreserving, ← dist_eq_norm]

private lemma compMeasurePreserving_iterate_of_eigenvector (hT : MeasurePreserving T μ μ)
    {c : ℂ} {v : Lp ℂ 2 μ} (hv : Lp.compMeasurePreservingₗᵢ ℂ T hT v = c • v) (k : ℕ) :
    (Lp.compMeasurePreserving (E := ℂ) (p := 2) T hT)^[k] v = (c ^ k) • v := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, ← Lp.compMeasurePreservingₗᵢ_apply ℂ hT, map_smul,
      hv, smul_smul, show c ^ k * c = c ^ (k + 1) by ring]

private lemma isClosed_setOf_tendsto_comp_iterate (hT : MeasurePreserving T μ μ) (ρ : ℕ → ℕ) :
    IsClosed {u : Lp ℂ 2 μ |
      Tendsto (fun n : ℕ ↦ (Lp.compMeasurePreserving (E := ℂ) (p := 2) T hT)^[ρ n] u)
        atTop (𝓝 u)} := by
  rw [← closure_subset_iff_isClosed]
  intro u hu
  rw [Set.mem_ofPred_eq, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨v, hv_mem, hv_dist⟩ := Metric.mem_closure_iff.mp hu (ε / 3) (by positivity)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hv_mem (ε / 3) (by positivity)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hU_dist := dist_compMeasurePreserving_iterate hT u v (ρ n)
  have hvn := hN n hn
  calc
    dist ((Lp.compMeasurePreserving (E := ℂ) (p := 2) T hT)^[ρ n] u) u
        ≤ dist ((Lp.compMeasurePreserving (E := ℂ) (p := 2) T hT)^[ρ n] u)
            ((Lp.compMeasurePreserving (E := ℂ) (p := 2) T hT)^[ρ n] v) +
          dist ((Lp.compMeasurePreserving (E := ℂ) (p := 2) T hT)^[ρ n] v) v +
          dist v u := dist_triangle4 _ _ _ _
    _ < dist u v + ε / 3 + dist u v := by rw [hU_dist, dist_comm v u]; gcongr
    _ < ε / 3 + ε / 3 + ε / 3 := by gcongr
    _ = ε := by ring

section KoopmanL2Finite

variable [IsFiniteMeasure μ]

private lemma norm_sub_compMeasurePreserving_indicator (hT : MeasurePreserving T μ μ)
    {A : Set X} (hA : MeasurableSet A) (k : ℕ) :
    ‖(Lp.compMeasurePreserving (E := ℂ) (p := 2) T hT)^[k]
        (indicatorConstLp 2 hA (measure_ne_top μ A) (1 : ℂ)) -
      indicatorConstLp 2 hA (measure_ne_top μ A) (1 : ℂ)‖ ^ 2 =
      μ.real ((T^[k] ⁻¹' A) ∆ A) := by
  let u : Lp ℂ 2 μ := indicatorConstLp 2 hA (measure_ne_top μ A) (1 : ℂ)
  have hu_ae : (⇑u : X → ℂ) =ᵐ[μ] A.indicator (fun _ ↦ (1 : ℂ)) :=
    indicatorConstLp_coeFn
  have hUk : ((Lp.compMeasurePreserving (E := ℂ) (p := 2) T hT)^[k] u : Lp ℂ 2 μ) =
      indicatorConstLp 2 ((hT.iterate k).measurable hA) (measure_ne_top μ _) (1 : ℂ) := by
    rw [Lp.compMeasurePreserving_iterate hT k]
    refine Lp.ext ?_
    filter_upwards [Lp.coeFn_compMeasurePreserving u (hT.iterate k),
      (hT.iterate k).quasiMeasurePreserving.ae_eq_comp hu_ae,
      indicatorConstLp_coeFn (p := 2) (μ := μ) (s := T^[k] ⁻¹' A)
        (hs := (hT.iterate k).measurable hA) (hμs := measure_ne_top μ _) (c := (1 : ℂ))] with
      x h1 h2 h3
    rw [h1, h2, h3]
    change (A.indicator (fun _ ↦ (1 : ℂ))) (T^[k] x) =
      ((T^[k] ⁻¹' A).indicator (fun _ ↦ (1 : ℂ))) x
    by_cases hx : T^[k] x ∈ A <;> simp [hx]
  let w : Lp ℂ 2 μ := indicatorConstLp 2 (((hT.iterate k).measurable hA).symmDiff hA)
    (measure_ne_top μ _) (1 : ℂ)
  have hnorm_eq :
      ‖(Lp.compMeasurePreserving (E := ℂ) (p := 2) T hT)^[k] u - u‖ = ‖w‖ := by
    rw [Lp.norm_def, Lp.norm_def]
    congr 1
    rw [hUk]
    refine eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) ?_
    filter_upwards [Lp.coeFn_sub
        (indicatorConstLp 2 ((hT.iterate k).measurable hA) (measure_ne_top μ _) (1 : ℂ)) u,
      indicatorConstLp_coeFn (p := 2) (μ := μ) (s := T^[k] ⁻¹' A)
        (hs := (hT.iterate k).measurable hA) (hμs := measure_ne_top μ _) (c := (1 : ℂ)),
      hu_ae,
      indicatorConstLp_coeFn (p := 2) (μ := μ) (s := (T^[k] ⁻¹' A) ∆ A)
        (hs := ((hT.iterate k).measurable hA).symmDiff hA) (hμs := measure_ne_top μ _)
        (c := (1 : ℂ))] with x hs hL hR hW
    rw [hs, Pi.sub_apply, hL, hR, hW]
    by_cases hx1 : x ∈ T^[k] ⁻¹' A <;> by_cases hx2 : x ∈ A <;>
      simp [Set.mem_symmDiff, hx1, hx2]
  have hnorm_ind := norm_indicatorConstLp (μ := μ) (p := (2 : ℝ≥0∞))
    (hs := ((hT.iterate k).measurable hA).symmDiff hA)
    (hμs := measure_ne_top μ _) (c := (1 : ℂ))
    (hp_ne_zero := by norm_num) (hp_ne_top := ENNReal.ofNat_ne_top)
  rw [hnorm_eq]
  change ‖w‖ ^ 2 = _
  rw [hnorm_ind, norm_one, one_mul]
  have hpow : (1 / (2 : ℝ≥0∞).toReal) = (1 / 2 : ℝ) := by norm_num
  rw [hpow, ← Real.sqrt_eq_rpow, Real.sq_sqrt measureReal_nonneg]

/-- **Koopman `L²` characterization of rigidity:** a finite-measure-preserving map `T` is rigid
along `ρ` if and only if `ρ n → ∞` and `(U_T)^[ρ n] u → u` in `Lp ℂ 2 μ` for all `u`. -/
theorem MeasurePreserving.isRigidAlong_iff_tendsto_l2_complex
    (hT : MeasurePreserving T μ μ) {ρ : ℕ → ℕ} :
    IsRigidAlong T μ ρ ↔
      Tendsto ρ atTop atTop ∧
        ∀ u : Lp ℂ 2 μ,
          Tendsto (fun n : ℕ ↦ (Lp.compMeasurePreserving (E := ℂ) (p := 2) T hT)^[ρ n] u)
            atTop (𝓝 u) := by
  constructor
  · -- Step 1: Extend convergence from indicators to all of `Lp ℂ 2 μ` by linearity & density.
    intro hrig
    refine ⟨hrig.tendsto_atTop, Lp.induction (p := 2) ENNReal.ofNat_ne_top
      (motive := fun u ↦
        Tendsto (fun n : ℕ ↦ (Lp.compMeasurePreserving (E := ℂ) (p := 2) T hT)^[ρ n] u)
          atTop (𝓝 u)) ?_ ?_ (isClosed_setOf_tendsto_comp_iterate hT ρ)⟩
    · intro c A hA hμA
      rw [Lp.simpleFunc.coe_indicatorConst, tendsto_iff_norm_sub_tendsto_zero]
      have hsmul_ind : c • indicatorConstLp 2 hA (measure_ne_top μ A) (1 : ℂ) =
          indicatorConstLp 2 hA hμA.ne c := by
        refine Lp.ext ?_
        filter_upwards [Lp.coeFn_smul c (indicatorConstLp 2 hA (measure_ne_top μ A) (1 : ℂ)),
          indicatorConstLp_coeFn (p := 2) (μ := μ) (s := A) (hs := hA)
            (hμs := measure_ne_top μ A) (c := (1 : ℂ)),
          indicatorConstLp_coeFn (p := 2) (μ := μ) (s := A) (hs := hA) (hμs := hμA.ne) (c := c)]
          with x h1 h2 h3
        rw [h1, Pi.smul_apply, h2, h3, smul_eq_mul]
        by_cases hx : x ∈ A <;> simp [hx]
      have hsmul : ∀ n : ℕ,
          (Lp.compMeasurePreserving (E := ℂ) (p := 2) T hT)^[ρ n]
              (indicatorConstLp 2 hA hμA.ne c) -
            indicatorConstLp 2 hA hμA.ne c =
          c • ((Lp.compMeasurePreserving (E := ℂ) (p := 2) T hT)^[ρ n]
              (indicatorConstLp 2 hA (measure_ne_top μ A) (1 : ℂ)) -
            indicatorConstLp 2 hA (measure_ne_top μ A) (1 : ℂ)) := fun n ↦ by
        rw [← hsmul_ind, compMeasurePreserving_iterate_smul, smul_sub]
      have hsq : Tendsto (fun n : ℕ ↦
          ‖(Lp.compMeasurePreserving (E := ℂ) (p := 2) T hT)^[ρ n]
              (indicatorConstLp 2 hA (measure_ne_top μ A) (1 : ℂ)) -
            indicatorConstLp 2 hA (measure_ne_top μ A) (1 : ℂ)‖ ^ 2) atTop (𝓝 0) :=
        (hrig.tendsto_measureReal_symmDiff hA).congr fun n ↦
          (norm_sub_compMeasurePreserving_indicator hT hA (ρ n)).symm
      have hroot : Tendsto (fun n : ℕ ↦
          ‖(Lp.compMeasurePreserving (E := ℂ) (p := 2) T hT)^[ρ n]
              (indicatorConstLp 2 hA (measure_ne_top μ A) (1 : ℂ)) -
            indicatorConstLp 2 hA (measure_ne_top μ A) (1 : ℂ)‖) atTop (𝓝 0) := by
        simpa only [Real.sqrt_zero] using
          (hsq.sqrt).congr fun n ↦ Real.sqrt_sq (norm_nonneg _)
      simpa only [mul_zero] using (hroot.const_mul ‖c‖).congr fun n ↦ by
        rw [hsmul n, norm_smul]
    · intro f g hf hg _ hu hv
      exact (hu.add hv).congr fun n ↦
        (compMeasurePreserving_iterate_add hT (hf.toLp f) (hg.toLp g) (ρ n)).symm
  · -- Step 2: Recover measurable-set rigidity by testing on indicator functions.
    rintro ⟨hρ, hu⟩
    refine isRigidAlong_iff_of_isFiniteMeasure.mpr ⟨hT, hρ, fun A hA ↦ ?_⟩
    have hnorm := (tendsto_iff_norm_sub_tendsto_zero.mp
      (hu (indicatorConstLp 2 hA (measure_ne_top μ A) (1 : ℂ)))).pow 2
    rw [zero_pow (by norm_num)] at hnorm
    exact hnorm.congr fun n ↦ norm_sub_compMeasurePreserving_indicator hT hA (ρ n)

end KoopmanL2Finite

/-- **Spectral characterization of rigidity for discrete-spectrum systems:** a system with
discrete spectrum is rigid along `ρ` if and only if `ρ n → ∞` and `c ^ (ρ n) → 1` for every `L²`
Koopman eigenvalue `c`. -/
theorem HasDiscreteSpectrum.isRigidAlong_iff_tendsto_pow_one
    (hds : HasDiscreteSpectrum T μ) {ρ : ℕ → ℕ} :
    IsRigidAlong T μ ρ ↔
      Tendsto ρ atTop atTop ∧
        ∀ c ∈ koopmanL2PointSpectrum T μ hds.measurePreserving,
          Tendsto (fun n : ℕ ↦ c ^ ρ n) atTop (𝓝 1) := by
  have : IsFiniteMeasure μ := hds.isFiniteMeasure
  have hT := hds.measurePreserving
  rw [hT.isRigidAlong_iff_tendsto_l2_complex]
  refine and_congr_right fun _ ↦ ⟨fun hu c hc ↦ ?_, fun heig u ↦ ?_⟩
  · -- Step 1: Strong L² convergence on a nonzero eigenvector forces `c ^ ρ n → 1`.
    rcases mem_koopmanL2PointSpectrum_iff.mp hc with ⟨v, hv0, hv⟩
    have hnorm := tendsto_iff_norm_sub_tendsto_zero.mp (hu v)
    have heq : ∀ n : ℕ,
        ‖(Lp.compMeasurePreserving (E := ℂ) (p := 2) T hT)^[ρ n] v - v‖ =
          ‖c ^ ρ n - 1‖ * ‖v‖ := fun n ↦ by
      rw [compMeasurePreserving_iterate_of_eigenvector hT hv (ρ n),
        show c ^ ρ n • v - v = (c ^ ρ n - 1) • v by rw [sub_smul, one_smul], norm_smul]
    simp_rw [heq] at hnorm
    have hmul := (hnorm.div_const ‖v‖).congr fun n ↦
      mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr hv0)
    rw [zero_div] at hmul
    exact tendsto_iff_norm_sub_tendsto_zero.mpr hmul
  · -- Step 2: Eigenvalue convergence passes to the closed linear span of eigenvectors.
    have hclosed := isClosed_setOf_tendsto_comp_iterate hT ρ
    have hspan : (Submodule.span ℂ
        {v : Lp ℂ 2 μ | ∃ c : ℂ, Lp.compMeasurePreservingₗᵢ ℂ T hT v = c • v}).topologicalClosure =
        ⊤ := by
      rcases (hasDiscreteSpectrum_iff.mp hds).2 with ⟨hT', hsp⟩
      have heq : hT' = hT := Subsingleton.elim _ _
      rwa [← heq]
    have hsub : ∀ w ∈ Submodule.span ℂ
        {v : Lp ℂ 2 μ | ∃ c : ℂ, Lp.compMeasurePreservingₗᵢ ℂ T hT v = c • v},
        Tendsto (fun n : ℕ ↦ (Lp.compMeasurePreserving (E := ℂ) (p := 2) T hT)^[ρ n] w)
          atTop (𝓝 w) := by
      intro w hw
      induction hw using Submodule.span_induction with
      | mem v hv =>
        rcases hv with ⟨c, hv⟩
        by_cases hv0 : v = 0
        · subst hv0
          simp_rw [Lp.compMeasurePreserving_iterate hT, map_zero]
          exact tendsto_const_nhds
        · have hc_mem : c ∈ koopmanL2PointSpectrum T μ hT :=
            mem_koopmanL2PointSpectrum_iff.mpr ⟨v, hv0, hv⟩
          simpa only [compMeasurePreserving_iterate_of_eigenvector hT hv, one_smul] using
            (heig c hc_mem).smul_const v
      | zero =>
        simp_rw [Lp.compMeasurePreserving_iterate hT, map_zero]
        exact tendsto_const_nhds
      | add x y _ _ hx hy =>
        exact (hx.add hy).congr fun n ↦
          (compMeasurePreserving_iterate_add hT x y (ρ n)).symm
      | smul a x _ hx =>
        exact (hx.const_smul a).congr fun n ↦
          (compMeasurePreserving_iterate_smul hT a x (ρ n)).symm
    have hu_cl : u ∈ (Submodule.span ℂ
        {v : Lp ℂ 2 μ |
          ∃ c : ℂ, Lp.compMeasurePreservingₗᵢ ℂ T hT v = c • v}).topologicalClosure :=
      hspan.symm ▸ Submodule.mem_top
    exact hclosed.closure_subset_iff.mpr hsub hu_cl

/-- For an ergodic discrete-spectrum system, rigidity along `ρ` is equivalent to `ρ n → ∞` and
`c ^ (ρ n) → 1` for every eigenvalue `c ∈ koopmanPointSpectrum T μ`. -/
theorem HasDiscreteSpectrum.isRigidAlong_iff_tendsto_pow_one_of_ergodic
    (hds : HasDiscreteSpectrum T μ) (hErg : Ergodic T μ) {ρ : ℕ → ℕ} :
    IsRigidAlong T μ ρ ↔
      Tendsto ρ atTop atTop ∧
        ∀ c ∈ koopmanPointSpectrum T μ, Tendsto (fun n : ℕ ↦ c ^ ρ n) atTop (𝓝 1) := by
  have : IsFiniteMeasure μ := hds.isFiniteMeasure
  rw [hds.isRigidAlong_iff_tendsto_pow_one,
    Ergodic.koopmanPointSpectrum_eq_koopmanL2PointSpectrum hErg]

end KoopmanL2

/-! ### 4. Factor Descent, Isomorphism Invariance, and Automatic `a.e.` Invertibility -/

section FactorAndInv

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} {T : X → X} {S : Y → Y} {φ : X → Y}

/-- Rigidity along `ρ` descends along any `a.e.` measure-preserving semiconjugacy. -/
theorem MeasurePreserving.isRigidAlong_of_ae_semiconj (hφ : MeasurePreserving φ μ ν)
    {ρ : ℕ → ℕ} (hT : IsRigidAlong T μ ρ) (hS : MeasurePreserving S ν ν)
    (hsemi : φ ∘ T =ᵐ[μ] S ∘ φ) :
    IsRigidAlong S ν ρ := by
  have : IsFiniteMeasure μ := hT.isFiniteMeasure
  have : IsFiniteMeasure ν := hφ.map_eq ▸ Measure.isFiniteMeasure_map μ φ
  refine ⟨‹IsFiniteMeasure ν›, hS, hT.tendsto_atTop, fun A hA ↦ ?_⟩
  refine (hT.tendsto_measureReal_symmDiff (hφ.measurable hA)).congr fun n ↦ ?_
  have hiter : φ ∘ T^[ρ n] =ᵐ[μ] S^[ρ n] ∘ φ :=
    hT.measurePreserving.ae_semiconj_iterate hsemi (ρ n)
  have hpre : (T^[ρ n] ⁻¹' (φ ⁻¹' A) : Set X) =ᵐ[μ] φ ⁻¹' (S^[ρ n] ⁻¹' A) :=
    hiter.preimage A
  have hsymm : ((T^[ρ n] ⁻¹' (φ ⁻¹' A)) ∆ (φ ⁻¹' A) : Set X) =ᵐ[μ]
      φ ⁻¹' ((S^[ρ n] ⁻¹' A) ∆ A) :=
    (hpre.symmDiff .rfl).trans (by rw [Set.preimage_symmDiff])
  rw [measureReal_congr hsymm,
    hφ.measureReal_preimage (((hS.iterate (ρ n)).measurable hA).symmDiff hA).nullMeasurableSet]

/-- Rigidity descends along any `a.e.` measure-preserving semiconjugacy. -/
theorem MeasurePreserving.isRigid_of_ae_semiconj (hφ : MeasurePreserving φ μ ν)
    (hT : IsRigid T μ) (hS : MeasurePreserving S ν ν) (hsemi : φ ∘ T =ᵐ[μ] S ∘ φ) :
    IsRigid S ν :=
  let ⟨ρ, hρ⟩ := hT
  ⟨ρ, hφ.isRigidAlong_of_ae_semiconj hρ hS hsemi⟩

/-- Rigidity along `ρ` is invariant under mod-0 measurable isomorphism. -/
theorem IsMeasurablyIsomorphic.isRigidAlong_iff (hT : MeasurePreserving T μ μ)
    (hS : MeasurePreserving S ν ν) (h : IsMeasurablyIsomorphic T μ S ν) {ρ : ℕ → ℕ} :
    IsRigidAlong T μ ρ ↔ IsRigidAlong S ν ρ := by
  rw [isMeasurablyIsomorphic_iff] at h
  rcases h with ⟨φ, ψ, hφ, hψ, _, _, hφT, hψS⟩
  exact ⟨fun hTr ↦ hφ.isRigidAlong_of_ae_semiconj hTr hS hφT,
    fun hSr ↦ hψ.isRigidAlong_of_ae_semiconj hSr hT hψS⟩

/-- Rigidity is invariant under mod-0 measurable isomorphism. -/
theorem IsMeasurablyIsomorphic.isRigid_iff (hT : MeasurePreserving T μ μ)
    (hS : MeasurePreserving S ν ν) (h : IsMeasurablyIsomorphic T μ S ν) :
    IsRigid T μ ↔ IsRigid S ν :=
  ⟨fun ⟨ρ, hρ⟩ ↦ ⟨ρ, (h.isRigidAlong_iff hT hS).mp hρ⟩,
    fun ⟨ρ, hρ⟩ ↦ ⟨ρ, (h.isRigidAlong_iff hT hS).mpr hρ⟩⟩

private lemma measureAlgebra_pullback_iterate {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {R : Ω → Ω} (hR : MeasurePreserving R μ μ)
    (Φ : MeasureAlgebra μ → MeasureAlgebra μ)
    (hΦ : ∀ (A : Set Ω) (hA : MeasurableSet A),
      Φ (MeasureAlgebra.mk μ A hA) = MeasureAlgebra.mk μ (R ⁻¹' A) (hR.measurable hA))
    (k : ℕ) (A : Set Ω) (hA : MeasurableSet A) :
    Φ^[k] (MeasureAlgebra.mk μ A hA) =
      MeasureAlgebra.mk μ (R^[k] ⁻¹' A) ((hR.iterate k).measurable hA) := by
  induction k generalizing A with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, hΦ A hA, ih (R ⁻¹' A) (hR.measurable hA),
      MeasureAlgebra.mk_eq_mk_iff, ← Set.preimage_comp, ← Function.iterate_succ',
      symmDiff_self, Set.bot_eq_empty, measure_empty]

private noncomputable def measureAlgebraAutOfRigid {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {R : Ω → Ω} {ρ : ℕ → ℕ}
    (hR : IsRigidAlong R μ ρ) : MeasureAlgebraAut μ := by
  -- Step 1: Lift pullback along `R` to a measure-preserving symmetric-difference homomorphism.
  let Φ : MeasureAlgebra μ → MeasureAlgebra μ := Quotient.lift
    (fun A ↦ MeasureAlgebra.mk μ (R ⁻¹' A.1) (hR.measurePreserving.measurable A.2))
    (fun A B hAB ↦ by
      change μ (A.1 ∆ B.1) = 0 at hAB
      rw [MeasureAlgebra.mk_eq_mk_iff, ← Set.preimage_symmDiff,
        hR.measurePreserving.measure_preimage (A.2.symmDiff B.2).nullMeasurableSet, hAB])
  have hΦ_mk : ∀ (A : Set Ω) (hA : MeasurableSet A),
      Φ (MeasureAlgebra.mk μ A hA) =
        MeasureAlgebra.mk μ (R ⁻¹' A) (hR.measurePreserving.measurable hA) :=
    fun _ _ ↦ rfl
  have hΦ_measure : ∀ a : MeasureAlgebra μ, (Φ a).measure = a.measure := fun a ↦ by
    induction a using MeasureAlgebra.ind with | _ A hA =>
    rw [hΦ_mk, MeasureAlgebra.measure_mk, MeasureAlgebra.measure_mk,
      hR.measurePreserving.measure_preimage hA.nullMeasurableSet]
  have hΦ_symmDiff : ∀ a b : MeasureAlgebra μ, Φ (a ∆ b) = Φ a ∆ Φ b := fun a b ↦ by
    induction a using MeasureAlgebra.ind with | _ A hA =>
    induction b using MeasureAlgebra.ind with | _ B hB =>
    rw [← MeasureAlgebra.mk_symmDiff, hΦ_mk, hΦ_mk, hΦ_mk, ← MeasureAlgebra.mk_symmDiff,
      MeasureAlgebra.mk_eq_mk_iff, ← Set.preimage_symmDiff, symmDiff_self, Set.bot_eq_empty,
      measure_empty]
  -- Step 2: Show `Φ` is an isometry for the Fréchet–Nikodym metric.
  have hΦ_isom : Isometry Φ := by
    rw [isometry_iff_dist_eq]
    intro a b
    induction a using MeasureAlgebra.ind with | _ A hA =>
    induction b using MeasureAlgebra.ind with | _ B hB =>
    have hdist : ∀ x y : MeasureAlgebra μ, dist x y = (x ∆ y).measure.toReal := fun x y ↦ by
      induction x using MeasureAlgebra.ind with | _ X hX =>
      induction y using MeasureAlgebra.ind with | _ Y hY =>
      rw [← MeasureAlgebra.mk_symmDiff, MeasureAlgebra.dist_mk_mk]; rfl
    rw [hdist (Φ _) (Φ _), ← hΦ_symmDiff, hΦ_measure, ← hdist]
  -- Step 3: Prove surjectivity from `Φ^[ρ n] a → a` and closedness of `Set.range Φ`.
  have hΦ_surj : Function.Surjective Φ := by
    intro a
    induction a using MeasureAlgebra.ind with | _ A hA =>
    have hlim : Tendsto (fun n : ℕ ↦ Φ^[ρ n] (MeasureAlgebra.mk μ A hA)) atTop
        (𝓝 (MeasureAlgebra.mk μ A hA)) := by
      rw [tendsto_iff_dist_tendsto_zero]
      have hdist_eq : ∀ n : ℕ,
          dist (Φ^[ρ n] (MeasureAlgebra.mk μ A hA)) (MeasureAlgebra.mk μ A hA) =
            μ.real ((R^[ρ n] ⁻¹' A) ∆ A) := fun n ↦ by
        rw [measureAlgebra_pullback_iterate hR.measurePreserving Φ hΦ_mk (ρ n) A hA,
          MeasureAlgebra.dist_mk_mk]
      simp_rw [hdist_eq]
      exact hR.tendsto_measureReal_symmDiff hA
    have hev : ∀ᶠ n in atTop, Φ^[ρ n] (MeasureAlgebra.mk μ A hA) ∈ Set.range Φ :=
      (tendsto_atTop.mp hR.tendsto_atTop 1).mono fun n hn ↦ by
        obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn)
        rw [hk, Function.iterate_succ_apply']
        exact ⟨_, rfl⟩
    have hmem_cl : MeasureAlgebra.mk μ A hA ∈ closure (Set.range Φ) :=
      mem_closure_of_tendsto hlim hev
    have hclosed : IsClosed (Set.range Φ) := hΦ_isom.isClosedEmbedding.isClosed_range
    rwa [hclosed.closure_eq] at hmem_cl
  have hΦ_inj : Function.Injective Φ := hΦ_isom.injective
  let e : MeasureAlgebra μ ≃ MeasureAlgebra μ := Equiv.ofBijective Φ ⟨hΦ_inj, hΦ_surj⟩
  have hΦ_le : ∀ a b : MeasureAlgebra μ, Φ a ≤ Φ b ↔ a ≤ b := fun a b ↦ by
    induction a using MeasureAlgebra.ind with | _ A hA =>
    induction b using MeasureAlgebra.ind with | _ B hB =>
    rw [hΦ_mk, hΦ_mk, MeasureAlgebra.mk_le_mk_iff, MeasureAlgebra.mk_le_mk_iff,
      ← Set.preimage_sdiff,
      hR.measurePreserving.measure_preimage (hA.diff hB).nullMeasurableSet]
  exact
    { toOrderIso := { toEquiv := e, map_rel_iff' := @hΦ_le }
      measure_map := hΦ_measure }

/-- **Automatic a.e. invertibility of rigid transformations:** every rigid measure-preserving
transformation `R` on a standard Borel probability space admits a measure-preserving inverse `S`
modulo null sets (`S ∘ R =ᵐ[μ] id` and `R ∘ S =ᵐ[μ] id`). -/
theorem IsRigidAlong.exists_ae_inv {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {R : Ω → Ω} {ρ : ℕ → ℕ}
    (hR : IsRigidAlong R μ ρ) :
    ∃ S : Ω → Ω, MeasurePreserving S μ μ ∧ S ∘ R =ᵐ[μ] id ∧ R ∘ S =ᵐ[μ] id := by
  have : Nonempty Ω := nonempty_of_isProbabilityMeasure μ
  let Φ : MeasureAlgebraAut μ := measureAlgebraAutOfRigid hR
  obtain ⟨R', S, hR', hS, hSR', hR'S, hΦR'⟩ := Φ.exists_measurePreserving_realization
  have hRR' : R' =ᵐ[μ] R := by
    refine ae_eq_of_forall_preimage_ae_eq fun A hA ↦ ?_
    rw [← measure_symmDiff_eq_zero_iff,
      ← MeasureAlgebra.mk_eq_mk_iff (hA := hR'.measurable hA)
        (hB := hR.measurePreserving.measurable hA),
      hΦR' A hA]
    rfl
  refine ⟨S, hS, ?_, ?_⟩
  · filter_upwards [hRR', hSR'] with x hrx hsr
    change S (R x) = x
    rw [← hrx]
    exact hsr
  · have hcomp : (fun x ↦ R' (S x)) =ᵐ[μ] fun x ↦ R (S x) :=
      hS.quasiMeasurePreserving.ae_eq_comp hRR'
    filter_upwards [hcomp, hR'S] with x h1 h2
    change R (S x) = x
    rw [← h1]
    exact h2

/-- Every rigid transformation on a standard Borel probability space admits an `a.e.` inverse. -/
theorem IsRigid.exists_ae_inv {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {R : Ω → Ω} (hR : IsRigid R μ) :
    ∃ S : Ω → Ω, MeasurePreserving S μ μ ∧ S ∘ R =ᵐ[μ] id ∧ R ∘ S =ᵐ[μ] id :=
  let ⟨_, hρ⟩ := hR; hρ.exists_ae_inv

end FactorAndInv

/-! ### 5. Rokhlin Towers, Spectral Weak Mixing, and Strong Mixing Obstruction -/

section RokhlinAndSpectrum

variable {X : Type*} [MeasurableSpace X]

private lemma measurableSet_fixedPts_iterate_of_countablySeparated
    [MeasurableSpace.CountablySeparated X] {T : X → X} (hT : Measurable T) (n : ℕ) :
    MeasurableSet {x : X | T^[n] x = x} := by
  obtain ⟨f, hf_meas, hf_inj⟩ :=
    MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated X
  have heq : {x : X | T^[n] x = x} = ⋂ k : ℕ, {x : X | f (T^[n] x) k = f x k} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    exact ⟨fun hx k ↦ by rw [hx], fun hk ↦ hf_inj (funext hk)⟩
  rw [heq]
  refine MeasurableSet.iInter fun k ↦ ?_
  have hL : Measurable fun x : X ↦ f (T^[n] x) k :=
    (measurable_pi_apply k).comp (hf_meas.comp (hT.iterate n))
  have hR : Measurable fun x : X ↦ f x k := (measurable_pi_apply k).comp hf_meas
  exact measurableSet_eq_fun hL hR

private lemma iterate_fixedPts_ae_eq_id [MeasurableSpace.CountablySeparated X]
    {T : X → X} {μ : Measure X} [IsFiniteMeasure μ] (hT : Ergodic T μ) {n : ℕ}
    (hP0 : μ {x : X | T^[n] x = x} ≠ 0) :
    T^[n] =ᵐ[μ] id := by
  let P : Set X := {x : X | T^[n] x = x}
  have hPm : MeasurableSet P :=
    measurableSet_fixedPts_iterate_of_countablySeparated hT.measurable n
  have hP_sub : P ⊆ T ⁻¹' P := fun x hx ↦ by
    change T^[n] (T x) = T x
    rw [← Function.iterate_succ_apply, Function.iterate_succ_apply', hx]
  have hP_ae_eq : (T ⁻¹' P : Set X) =ᵐ[μ] P := by
    rw [← measure_symmDiff_eq_zero_iff]
    have hdiff : (T ⁻¹' P) ∆ P = T ⁻¹' P \ P := by
      ext x
      simp only [Set.mem_symmDiff, Set.mem_sdiff]
      exact ⟨fun h ↦ h.elim id fun ⟨hxP, hxNP⟩ ↦ absurd (hP_sub hxP) hxNP, fun h ↦ Or.inl h⟩
    rw [hdiff, measure_sdiff hP_sub hPm.nullMeasurableSet (measure_ne_top μ P),
      hT.toMeasurePreserving.measure_preimage hPm.nullMeasurableSet, tsub_self]
  rcases hT.ae_empty_or_univ hPm.nullMeasurableSet hP_ae_eq with h0 | h1
  · exact False.elim (hP0 (by simpa only [measure_empty] using measure_congr h0))
  · exact h1.mono fun x hx ↦ hx.mpr (Set.mem_univ x)

private lemma preimage_biUnion_range_ae_eq {T : X → X} {μ : Measure X} {n : ℕ} (hn : 1 ≤ n)
    {B : Set X} (hTn_id : T^[n] =ᵐ[μ] id) :
    (T ⁻¹' ⋃ k ∈ Finset.range n, T^[k] ⁻¹' B : Set X) =ᵐ[μ]
      ⋃ k ∈ Finset.range n, T^[k] ⁻¹' B := by
  let E : Set X := ⋃ k ∈ Finset.range n, T^[k] ⁻¹' B
  have h1 : T ⁻¹' E = ⋃ k ∈ Finset.range n, T^[k + 1] ⁻¹' B := by
    ext x
    simp only [E, Set.mem_preimage, Set.mem_iUnion, ← Function.iterate_succ_apply]
  have hunion_eq : (⋃ k ∈ Finset.range n, T^[k + 1] ⁻¹' B) =
      (T^[n] ⁻¹' B ∪ ⋃ k ∈ Finset.range (n - 1), T^[k + 1] ⁻¹' B) := by
    ext x
    simp only [Set.mem_union, Set.mem_iUnion, Finset.mem_range, exists_prop]
    constructor
    · rintro ⟨k, hk, hx⟩
      rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt hk) with hk' | hk'
      · have hk1 : k + 1 = n := by omega
        rw [hk1] at hx
        exact Or.inl hx
      · exact Or.inr ⟨k, hk', hx⟩
    · rintro (hx | ⟨k, hk, hx⟩)
      · refine ⟨n - 1, Nat.sub_lt hn zero_lt_one, ?_⟩
        rwa [Nat.sub_add_cancel hn]
      · exact ⟨k, Nat.lt_of_lt_of_le hk (Nat.sub_le n 1), hx⟩
  have hunion_E : (B ∪ ⋃ k ∈ Finset.range (n - 1), T^[k + 1] ⁻¹' B) = E := by
    ext x
    simp only [E, Set.mem_union, Set.mem_iUnion, Finset.mem_range, exists_prop]
    constructor
    · rintro (hx | ⟨k, hk, hx⟩)
      · exact ⟨0, hn, hx⟩
      · exact ⟨k + 1, by omega, hx⟩
    · rintro ⟨k, hk, hx⟩
      cases k with
      | zero => exact Or.inl hx
      | succ k => exact Or.inr ⟨k, by omega, hx⟩
  rw [h1, hunion_eq]
  refine ((hTn_id.preimage B).union .rfl).trans ?_
  rw [Set.preimage_id, hunion_E]

/-- **Atomless ergodicity implies aperiodicity:** on a countably separated nonzero finite
atomless measure space, every ergodic transformation is aperiodic. -/
theorem Ergodic.isAperiodic_of_isAtomless [MeasurableSpace.CountablySeparated X]
    {T : X → X} {μ : Measure X} [IsFiniteMeasure μ] [IsAtomless μ] [NeZero μ]
    (hT : Ergodic T μ) :
    IsAperiodic T μ := by
  rw [isAperiodic_iff]
  have heq_union : {x : X | ∃ n : ℕ, 1 ≤ n ∧ T^[n] x = x} =
      ⋃ n : ℕ, ⋃ (_ : 1 ≤ n), {x : X | T^[n] x = x} := by
    ext x; simp
  rw [heq_union]
  refine measure_iUnion_null fun n ↦ measure_iUnion_null fun hn ↦ ?_
  by_contra hP0
  -- Step 1: Non-null fixed points of `T^[n]` force `T^[n] =ᵐ[μ] id` by ergodicity.
  have hTn_id : T^[n] =ᵐ[μ] id := iterate_fixedPts_ae_eq_id hT hP0
  -- Step 2: Extract an atomless measurable set `B` of positive measure `≤ μ Set.univ / (n + 1)`.
  have huniv_pos : 0 < μ Set.univ := Measure.measure_univ_pos.mpr (NeZero.ne μ)
  have hε_pos : 0 < μ Set.univ / ((n + 1 : ℕ) : ℝ≥0∞) :=
    ENNReal.div_pos huniv_pos.ne' (ENNReal.natCast_ne_top _)
  obtain ⟨B, hBm, _, hBpos, _⟩ :=
    IsAtomless.exists_subset_measure_pos_le MeasurableSet.univ huniv_pos
      (measure_lt_top μ Set.univ) hε_pos
  -- Step 3: Its `n`-step orbit pullback `E` is `T`-invariant mod `μ`, forcing `μ E = μ Set.univ`.
  let E : Set X := ⋃ k ∈ Finset.range n, T^[k] ⁻¹' B
  have hEm : MeasurableSet E :=
    Finset.measurableSet_biUnion _ fun k _ ↦ (hT.measurable.iterate k) hBm
  have hTE : (T ⁻¹' E : Set X) =ᵐ[μ] E := preimage_biUnion_range_ae_eq hn hTn_id
  have hE_ne0 : μ E ≠ 0 := by
    have hBE : B ⊆ E := fun x hx ↦ Set.mem_biUnion (Finset.mem_range.mpr hn) hx
    exact (hBpos.trans_le (measure_mono hBE)).ne'
  have hE_univ : μ E = μ Set.univ := by
    rcases hT.ae_empty_or_univ hEm.nullMeasurableSet hTE with h0 | h1
    · exact False.elim (hE_ne0 (by simpa only [measure_empty] using measure_congr h0))
    · exact measure_congr h1
  have hE_le : μ E ≤ (n : ℝ≥0∞) * μ B := by
    calc
      μ E ≤ ∑ k ∈ Finset.range n, μ (T^[k] ⁻¹' B) := measure_biUnion_finset_le _ _
      _ = ∑ _k ∈ Finset.range n, μ B := Finset.sum_congr rfl fun k _ ↦
          (hT.toMeasurePreserving.iterate k).measure_preimage hBm.nullMeasurableSet
      _ = (n : ℝ≥0∞) * μ B := by simp [nsmul_eq_mul]
  have hlt : (n : ℝ≥0∞) * μ B < μ Set.univ := by
    have hfrac : (n : ℝ≥0∞) * ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ < 1 := by
      rw [← div_eq_mul_inv,
        ENNReal.div_lt_iff (Or.inl (by positivity)) (Or.inl (ENNReal.natCast_ne_top _)), one_mul]
      exact_mod_cast Nat.lt_succ_self n
    calc
      (n : ℝ≥0∞) * μ B ≤ (n : ℝ≥0∞) * (μ Set.univ / ((n + 1 : ℕ) : ℝ≥0∞)) := by gcongr
      _ = μ Set.univ * ((n : ℝ≥0∞) * ((n + 1 : ℕ) : ℝ≥0∞)⁻¹) := by
          simp only [div_eq_mul_inv]; ac_rfl
      _ < μ Set.univ * 1 :=
          ENNReal.mul_lt_mul_right huniv_pos.ne' (measure_ne_top μ Set.univ) hfrac
      _ = μ Set.univ := mul_one _
  exact absurd (hE_univ.symm ▸ hE_le) (not_le_of_gt hlt)

/-- **Rokhlin's Lemma for atomless ergodic a.e.-invertible maps:** on a standard Borel atomless
probability space `(Ω, μ)`, any ergodic transformation `T` with `a.e.` inverse `S` admits a
Rokhlin tower of any height `N ≥ 1` with residual `< ε`. -/
theorem Ergodic.exists_rokhlin_tower_of_isAtomless {Ω : Type*} [MeasurableSpace Ω]
    [StandardBorelSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] [IsAtomless μ]
    {T S : Ω → Ω} (hT : Ergodic T μ) (hS : MeasurePreserving S μ μ)
    (hST : S ∘ T =ᵐ[μ] id) (hTS : T ∘ S =ᵐ[μ] id)
    {N : ℕ} (hN : 1 ≤ N) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ B : Set Ω, MeasurableSet B ∧
      Pairwise (Disjoint on fun j : Fin N ↦ T^[j.1] '' B) ∧
      (∀ j : Fin N, MeasurableSet (T^[j.1] '' B)) ∧
      (∀ j : Fin N, μ (T^[j.1] '' B) = μ B) ∧
      (∀ j : Fin N, j.1 + 1 < N → T '' (T^[j.1] '' B) = T^[j.1 + 1] '' B) ∧
      (∀ j : Fin N, ∀ x ∈ T^[j.1] '' B, S^[j.1] x ∈ B ∧ T^[j.1] (S^[j.1] x) = x) ∧
      μ (Set.univ \ ⋃ j : Fin N, T^[j.1] '' B) < ε := by
  have : IsAperiodic T μ := Ergodic.isAperiodic_of_isAtomless hT
  let Φ : MeasureAlgebraAut μ :=
    MeasureAlgebraAut.ofMeasurePreserving T S hT.toMeasurePreserving hS hST hTS
  have : MeasureAlgebraAut.IsAperiodic Φ :=
    MeasureAlgebraAut.IsAperiodic.of_realization Φ hT.toMeasurePreserving hS hST hTS
      (MeasureAlgebraAut.ofMeasurePreserving_apply T S hT.toMeasurePreserving hS hST hTS)
  exact MeasureAlgebraAut.IsAperiodic.exists_rokhlin_tower_of_realization Φ T S
    hT.toMeasurePreserving hS hST hTS
    (MeasureAlgebraAut.ofMeasurePreserving_apply T S hT.toMeasurePreserving hS hST hTS) hN hε

/-- **Spectral characterization of weak mixing (non-invertible):** an ergodic transformation `T`
on a nonzero finite measure space `(X, μ)` is weakly mixing if and only if its Koopman point
spectrum is `{1}`. -/
theorem Ergodic.isWeaklyMixing_iff_koopmanPointSpectrum_eq_singleton'
    {T : X → X} {μ : Measure X} [IsFiniteMeasure μ] [NeZero μ] (hT : Ergodic T μ) :
    IsWeaklyMixing T μ ↔ koopmanPointSpectrum T μ = {1} := by
  rw [hT.toMeasurePreserving.isWeaklyMixing_iff_ergodic_prod_self,
    Ergodic.ergodic_prod_iff_koopmanPointSpectrum_inter_eq_singleton hT hT, inter_self]

/-- **Obstruction to strong mixing:** on a finite measure space containing a measurable set `A`
with `μ A ≠ 0` and `μ Aᶜ ≠ 0`, a rigid transformation cannot be strongly mixing. -/
theorem IsRigid.not_isStronglyMixing_of_exists_measurableSet {T : X → X} {μ : Measure X}
    (h : IsRigid T μ) (hA : ∃ A : Set X, MeasurableSet A ∧ μ A ≠ 0 ∧ μ Aᶜ ≠ 0) :
    ¬ IsStronglyMixing T μ := by
  intro hsm
  obtain ⟨ρ, hρ⟩ := h
  have : IsFiniteMeasure μ := hρ.isFiniteMeasure
  rcases hA with ⟨A, hAm, hA0, hAc0⟩
  have h1 : Tendsto (fun n : ℕ ↦ μ.real (T^[ρ n] ⁻¹' A ∩ A) * μ.real Set.univ) atTop
      (𝓝 (μ.real A * μ.real A)) :=
    (hsm.tendsto_measureReal_inter hAm hAm).comp hρ.tendsto_atTop
  have h2 : Tendsto (fun n : ℕ ↦ μ.real (T^[ρ n] ⁻¹' A ∩ A) * μ.real Set.univ) atTop
      (𝓝 (μ.real A * μ.real Set.univ)) := by
    have hdiff : Tendsto (fun n : ℕ ↦
        |μ.real (T^[ρ n] ⁻¹' A ∩ A) - μ.real A|) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ ↦ abs_nonneg _) (fun n ↦ ?_)
        (hρ.tendsto_measureReal_symmDiff hAm)
      have hinter_eq : μ.real A - μ.real (T^[ρ n] ⁻¹' A ∩ A) =
          μ.real (A \ T^[ρ n] ⁻¹' A) := by
        have hadd := measureReal_sdiff_add_inter (μ := μ) (s := A)
          ((hρ.measurePreserving.iterate (ρ n)).measurable hAm) (measure_ne_top μ A)
        rw [Set.inter_comm] at hadd
        linarith
      rw [abs_sub_comm, hinter_eq, abs_of_nonneg measureReal_nonneg]
      exact measureReal_mono fun x hx ↦ Or.inr hx
    have hA_lim : Tendsto (fun n : ℕ ↦ μ.real (T^[ρ n] ⁻¹' A ∩ A)) atTop (𝓝 (μ.real A)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      simpa only [Real.norm_eq_abs] using hdiff
    exact hA_lim.mul_const (μ.real Set.univ)
  have heq : μ.real A * μ.real A = μ.real A * μ.real Set.univ := tendsto_nhds_unique h1 h2
  have hA_pos : 0 < μ.real A :=
    ENNReal.toReal_pos hA0 (measure_ne_top μ A)
  have hA_eq_univ : μ.real A = μ.real Set.univ := mul_left_cancel₀ hA_pos.ne' heq
  have hAc_zero : μ.real Aᶜ = 0 := by
    have hadd := measureReal_add_measureReal_compl (μ := μ) hAm
    linarith
  exact hAc0 ((measureReal_eq_zero_iff (measure_ne_top μ Aᶜ)).mp hAc_zero)

end RokhlinAndSpectrum

end MeasureTheory

/-! ### 6. Circle Rotations and Nontrivial Witnesses -/

section AddCircleRotations

open MeasureTheory

namespace AddCircle

/-- A left rotation `(a + ·)` on `AddCircle p` (`p > 0`) is rigid along `ρ` whenever `ρ n → ∞`
and `(ρ n) • a → 0` in `AddCircle p`. -/
theorem isRigidAlong_add_left_of_tendsto_nsmul {p : ℝ} [hp : Fact (0 < p)]
    {a : AddCircle p} {ρ : ℕ → ℕ} (hρ : Tendsto ρ atTop atTop)
    (hconv : Tendsto (fun n : ℕ ↦ (ρ n) • a) atTop (𝓝 0)) :
    IsRigidAlong (a + ·) haarAddCircle ρ := by
  let μ : Measure (AddCircle p) := haarAddCircle
  have hmp : MeasurePreserving (a + ·) μ μ := measurePreserving_add_left μ a
  rw [hmp.isRigidAlong_iff_tendsto_l2_complex]
  refine ⟨hρ, fun u ↦ ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- Step 1: Approximate `u` in `L²` by a uniformly continuous function `f`.
  obtain ⟨f, hf_dist⟩ :=
    (ContinuousMap.toLp_denseRange (p := 2) ℂ μ ℂ ENNReal.ofNat_ne_top).exists_dist_lt
      u (ε := ε / 3) (by positivity)
  have hf_uc : UniformContinuous f := CompactSpace.uniformContinuous_of_continuous f.continuous
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuous_iff.mp hf_uc (ε / 4) (by positivity)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hconv δ hδ_pos
  refine ⟨N, fun n hn ↦ ?_⟩
  -- Step 2: Identify the `(ρ n)`-th Koopman iterate of `f` with `x ↦ f ((ρ n) • a + x)`.
  have hU_iter : ∀ (k : ℕ) (x : AddCircle p), (a + ·)^[k] x = k • a + x := fun k x ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [Function.iterate_succ', Function.comp_apply, ih, succ_nsmul', add_assoc]
  let fn : C(AddCircle p, ℂ) := f.comp ⟨fun x ↦ (ρ n) • a + x, by fun_prop⟩
  have hf_comp_eq :
      (Lp.compMeasurePreserving (E := ℂ) (p := 2) (a + ·) hmp)^[ρ n]
        (ContinuousMap.toLp 2 μ ℂ f) =
      ContinuousMap.toLp 2 μ ℂ fn := by
    rw [Lp.compMeasurePreserving_iterate hmp (ρ n)]
    refine Lp.ext ?_
    filter_upwards [Lp.coeFn_compMeasurePreserving (ContinuousMap.toLp 2 μ ℂ f)
        (hmp.iterate (ρ n)),
      ((hmp.iterate (ρ n)).quasiMeasurePreserving.ae_eq_comp
        (ContinuousMap.coeFn_toLp (p := 2) (μ := μ) (𝕜 := ℂ) f)),
      ContinuousMap.coeFn_toLp (p := 2) (μ := μ) (𝕜 := ℂ) fn] with x h1 h2 h3
    rw [h1, h2, h3]
    exact congrArg f (hU_iter (ρ n) x)
  -- Step 3: Bound `‖U^[ρ n] f - f‖_2 ≤ ε / 4 < ε / 3` and combine by the triangle inequality.
  have hU_dist := dist_compMeasurePreserving_iterate hmp u (ContinuousMap.toLp 2 μ ℂ f) (ρ n)
  have hfn : dist
      ((Lp.compMeasurePreserving (E := ℂ) (p := 2) (a + ·) hmp)^[ρ n]
        (ContinuousMap.toLp 2 μ ℂ f))
      (ContinuousMap.toLp 2 μ ℂ f) < ε / 3 := by
    rw [hf_comp_eq, dist_eq_norm, Lp.norm_def]
    have hbd : ∀ᵐ x ∂μ,
        ‖(ContinuousMap.toLp 2 μ ℂ fn - ContinuousMap.toLp 2 μ ℂ f) x‖ ≤ ε / 4 := by
      filter_upwards [Lp.coeFn_sub (ContinuousMap.toLp 2 μ ℂ fn) (ContinuousMap.toLp 2 μ ℂ f),
        ContinuousMap.coeFn_toLp (p := 2) (μ := μ) (𝕜 := ℂ) fn,
        ContinuousMap.coeFn_toLp (p := 2) (μ := μ) (𝕜 := ℂ) f] with x hs h1 h2
      rw [hs, Pi.sub_apply, h1, h2]
      change ‖f ((ρ n) • a + x) - f x‖ ≤ ε / 4
      rw [← dist_eq_norm]
      have hdx : dist ((ρ n) • a + x) x < δ := by
        simpa [dist_add_right] using hN n hn
      exact (hδ hdx).le
    have hle := eLpNorm_le_of_ae_bound (p := (2 : ℝ≥0∞)) (Lp.aestronglyMeasurable _) hbd
    have hμ1 : μ Set.univ = 1 := measure_univ
    have htoReal : (eLpNorm (⇑(ContinuousMap.toLp 2 μ ℂ fn -
        ContinuousMap.toLp 2 μ ℂ f)) 2 μ).toReal ≤ ε / 4 := by
      refine (ENNReal.toReal_mono (by rw [hμ1]; finiteness) hle).trans_eq ?_
      rw [hμ1, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
      simp
    linarith
  calc
    dist ((Lp.compMeasurePreserving (E := ℂ) (p := 2) (a + ·) hmp)^[ρ n] u) u
        ≤ dist ((Lp.compMeasurePreserving (E := ℂ) (p := 2) (a + ·) hmp)^[ρ n] u)
            ((Lp.compMeasurePreserving (E := ℂ) (p := 2) (a + ·) hmp)^[ρ n]
              (ContinuousMap.toLp 2 μ ℂ f)) +
          dist ((Lp.compMeasurePreserving (E := ℂ) (p := 2) (a + ·) hmp)^[ρ n]
              (ContinuousMap.toLp 2 μ ℂ f))
            (ContinuousMap.toLp 2 μ ℂ f) +
          dist (ContinuousMap.toLp 2 μ ℂ f) u := dist_triangle4 _ _ _ _
    _ < dist u (ContinuousMap.toLp 2 μ ℂ f) + ε / 3 +
          dist (ContinuousMap.toLp 2 μ ℂ f) u := by rw [hU_dist]; gcongr
    _ < ε / 3 + ε / 3 + ε / 3 := by rw [dist_comm (ContinuousMap.toLp 2 μ ℂ f) u]; gcongr
    _ = ε := by ring

/-- An irrational or rational rotation by `α : ℝ` on `UnitAddCircle` is rigid along `ρ` whenever
`ρ n → ∞` and `‖Complex.exp (2 * π * I * α * ρ n) - 1‖ → 0`. -/
theorem isRigidAlong_unitAddCircle_of_tendsto_exp {α : ℝ} {ρ : ℕ → ℕ}
    (hρ : Tendsto ρ atTop atTop)
    (hconv : Tendsto (fun n : ℕ ↦ ‖Complex.exp (2 * Real.pi * Complex.I * α * ρ n) - 1‖)
      atTop (𝓝 0)) :
    IsRigidAlong (((α : UnitAddCircle) + ·)) haarAddCircle ρ := by
  have h1 : (1 : ℝ) ≠ 0 := one_ne_zero
  let h : UnitAddCircle ≃ₜ Circle := homeomorphCircle h1
  have hcircle_coe :
      Tendsto (fun n : ℕ ↦ (toCircle ((ρ n) • (α : UnitAddCircle)) : ℂ))
        atTop (𝓝 (1 : ℂ)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine hconv.congr fun n ↦ ?_
    have hsm : ((ρ n) • (α : UnitAddCircle)) = (((ρ n : ℝ) * α : ℝ) : UnitAddCircle) := by
      rw [← QuotientAddGroup.mk_nsmul, nsmul_eq_mul]
    rw [hsm, toCircle_apply_mk, Circle.coe_exp,
      show (↑(2 * Real.pi / 1 * (↑(ρ n) * α)) * Complex.I : ℂ) =
        2 * Real.pi * Complex.I * α * ρ n by push_cast; ring]
  have hcircle : Tendsto (fun n : ℕ ↦ toCircle ((ρ n) • (α : UnitAddCircle)))
      atTop (𝓝 1) :=
    tendsto_subtype_rng.mpr hcircle_coe
  have hnsmul : Tendsto (fun n : ℕ ↦ (ρ n) • (α : UnitAddCircle)) atTop (𝓝 0) := by
    have h0 : h.symm 1 = 0 := h.injective (by simp [h, homeomorphCircle_apply])
    have hlim := (h.symm.continuous.tendsto 1).comp hcircle
    rw [h0] at hlim
    refine hlim.congr fun n ↦ ?_
    dsimp only [Function.comp_def]
    rw [← homeomorphCircle_apply h1]
    exact h.left_inv ((ρ n) • (α : UnitAddCircle))
  exact isRigidAlong_add_left_of_tendsto_nsmul hρ hnsmul

end AddCircle

end AddCircleRotations

namespace MeasureTheory

section CircleAndWitnesses

private lemma addOrderOf_sqrt_two_unitAddCircle :
    addOrderOf (((Real.sqrt 2 : ℝ) : UnitAddCircle)) = 0 := by
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  rw [addOrderOf_eq_zero_iff, AddCircle.not_isOfFinAddOrder_iff_forall_rat_ne_div]
  intro q hq
  rw [div_one] at hq
  exact irrational_sqrt_two ⟨q, hq⟩

private lemma exists_pigeonhole_nsmul_dist_lt {a : UnitAddCircle} (m : ℕ) (hm : 1 ≤ m) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ m ∧ dist (k • a) 0 < (1 : ℝ) / m := by
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  let f : Fin (m + 1) → Fin m := fun j ↦
    ⟨Nat.floor (m * Int.fract (AddCircle.equivIco (1 : ℝ) 0 (j.val • a) : ℝ)), by
      have hfr : Int.fract (AddCircle.equivIco (1 : ℝ) 0 (j.val • a) : ℝ) ∈ Set.Ico (0 : ℝ) 1 :=
        ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
      have hmpos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
      exact (Nat.floor_lt (mul_nonneg hmpos.le hfr.1)).mpr (by nlinarith [hfr.2])⟩
  obtain ⟨j₁, j₂, hj_ne, hj_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  wlog hlt : j₁.val < j₂.val generalizing j₁ j₂
  · exact this j₂ j₁ hj_ne.symm hj_eq.symm
      (lt_of_le_of_ne (not_lt.mp hlt) (fun h ↦ hj_ne (Fin.ext h.symm)))
  refine ⟨j₂.val - j₁.val, Nat.sub_pos_of_lt hlt, by omega, ?_⟩
  let x₁ : ℝ := (AddCircle.equivIco (1 : ℝ) 0 (j₁.val • a) : ℝ)
  let x₂ : ℝ := (AddCircle.equivIco (1 : ℝ) 0 (j₂.val • a) : ℝ)
  have hx₁_coe : (x₁ : UnitAddCircle) = j₁.val • a := AddCircle.coe_equivIco
  have hx₂_coe : (x₂ : UnitAddCircle) = j₂.val • a := AddCircle.coe_equivIco
  have hsub_coe : ((x₂ - x₁ : ℝ) : UnitAddCircle) = (j₂.val - j₁.val) • a := by
    rw [AddCircle.coe_sub, hx₁_coe, hx₂_coe]
    symm
    rw [eq_sub_iff_add_eq, ← add_nsmul, Nat.sub_add_cancel hlt.le]
  have hfl : Nat.floor (m * Int.fract x₁) = Nat.floor (m * Int.fract x₂) := congrArg Fin.val hj_eq
  have hx₁_Ico : x₁ ∈ Set.Ico (0 : ℝ) 1 := by
    simpa [x₁] using (AddCircle.equivIco (1 : ℝ) 0 (j₁.val • a)).2
  have hx₂_Ico : x₂ ∈ Set.Ico (0 : ℝ) 1 := by
    simpa [x₂] using (AddCircle.equivIco (1 : ℝ) 0 (j₂.val • a)).2
  have hfr₁ : Int.fract x₁ = x₁ := Int.fract_eq_self.mpr hx₁_Ico
  have hfr₂ : Int.fract x₂ = x₂ := Int.fract_eq_self.mpr hx₂_Ico
  rw [hfr₁, hfr₂] at hfl
  have hmpos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  let k₀ : ℕ := Nat.floor (m * x₁)
  have hk₁ : (k₀ : ℝ) ≤ m * x₁ ∧ m * x₁ < k₀ + 1 :=
    ⟨Nat.floor_le (mul_nonneg hmpos.le hx₁_Ico.1), Nat.lt_floor_add_one _⟩
  have hk₂ : (k₀ : ℝ) ≤ m * x₂ ∧ m * x₂ < k₀ + 1 := by
    rw [show k₀ = Nat.floor (m * x₂) from hfl]
    exact ⟨Nat.floor_le (mul_nonneg hmpos.le hx₂_Ico.1), Nat.lt_floor_add_one _⟩
  have hdiff : |m * (x₂ - x₁)| < 1 := by
    rw [abs_lt]; constructor <;> nlinarith
  have hdiff_div : |x₂ - x₁| < (1 : ℝ) / m := by
    rw [abs_mul, abs_of_pos hmpos] at hdiff
    exact (lt_div_iff₀' hmpos).mpr hdiff
  rw [← hsub_coe, dist_zero_right]
  exact (QuotientAddGroup.norm_mk_le_norm).trans_lt (by simpa [Real.norm_eq_abs] using hdiff_div)

private lemma exists_rigidity_seq_unitAddCircle {a : UnitAddCircle} (ha : addOrderOf a = 0) :
    ∃ ρ : ℕ → ℕ, StrictMono ρ ∧ Tendsto (fun n : ℕ ↦ (ρ n) • a) atTop (𝓝 0) := by
  have hpos_dist : ∀ j : ℕ, 1 ≤ j → 0 < dist (j • a) 0 := fun j hj ↦ by
    rw [dist_pos]
    intro h0
    exact (addOrderOf_eq_zero_iff.mp ha)
      (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨j, hj, h0⟩)
  -- Step 1: For every bound `N`, find `k > N` with `dist (k • a) 0 < 1 / (N + 1)` by pigeonhole.
  have hstep : ∀ N : ℕ, ∃ k : ℕ, N < k ∧ dist (k • a) 0 < (1 : ℝ) / (N + 1) := by
    intro N
    obtain ⟨m, hm⟩ : ∃ m : ℕ, N + 1 ≤ m ∧
        ∀ j ∈ Finset.Icc 1 N, (1 : ℝ) / m < dist (j • a) 0 := by
      by_cases hN0 : N = 0
      · subst hN0; exact ⟨1, le_rfl, fun j hj ↦ by simp at hj⟩
      · have hmin : ∃ δ > 0, ∀ j ∈ Finset.Icc 1 N, δ ≤ dist (j • a) 0 := by
          have hne : (Finset.Icc 1 N).Nonempty :=
            ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, Nat.pos_of_ne_zero hN0⟩⟩
          let s := (Finset.Icc 1 N).image (fun j ↦ dist (j • a) 0)
          refine ⟨s.min' (hne.image _), ?_,
            fun j hj ↦ Finset.min'_le _ _ (Finset.mem_image_of_mem _ hj)⟩
          rw [gt_iff_lt, Finset.lt_min'_iff]
          rintro y hy
          obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
          exact hpos_dist j (Finset.mem_Icc.mp hj).1
        obtain ⟨δ, hδ_pos, hδ_le⟩ := hmin
        obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ_pos
        exact ⟨max (m + 1) (N + 1), le_max_right _ _, fun j hj ↦
          lt_of_le_of_lt
            (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast le_max_left _ _))
            (hm.trans_le (hδ_le j hj))⟩
    obtain ⟨k, hk1, _, hk_lt⟩ := exists_pigeonhole_nsmul_dist_lt (a := a) m (by omega)
    refine ⟨k, ?_, lt_of_lt_of_le hk_lt (one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast hm.1))⟩
    by_contra hkle
    have hjk : k ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨hk1, not_lt.mp hkle⟩
    exact absurd (hk_lt.trans (hm.2 k hjk)) (lt_irrefl _)
  -- Step 2: Iterate `hstep` to build a strictly increasing rigidity sequence `ρ`.
  choose next hnext_gt hnext_lt using hstep
  let ρ : ℕ → ℕ := Nat.rec 1 (fun _ r ↦ next r)
  have hmono : StrictMono ρ := strictMono_nat_of_lt_succ fun n ↦ hnext_gt (ρ n)
  refine ⟨ρ, hmono, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  refine ⟨N + 1, fun n hn ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hle : N ≤ ρ k := by
    have hk : N ≤ k := by omega
    exact hk.trans (hmono.id_le k)
  have hlt1 : dist (ρ (k + 1) • a) 0 < (1 : ℝ) / ((Nat.cast (ρ k) : ℝ) + 1) := by
    simpa only [Nat.cast_add, Nat.cast_one] using hnext_lt (ρ k)
  have hlt2 : (1 : ℝ) / ((Nat.cast (ρ k) : ℝ) + 1) ≤ 1 / ((Nat.cast N : ℝ) + 1) := by
    gcongr
  exact (hlt1.trans_le hlt2).trans hN

/-- **Nontrivial positive witness for `IsRigidAlong`:** irrational rotation by `√2` on
`UnitAddCircle` with normalized Haar measure is ergodic and rigid along a strictly increasing
sequence `ρ : ℕ → ℕ`. -/
theorem exists_nontrivial_isRigidAlong :
    ∃ (μ : Measure UnitAddCircle) (T : UnitAddCircle → UnitAddCircle) (ρ : ℕ → ℕ),
      Nontrivial UnitAddCircle ∧ IsProbabilityMeasure μ ∧ Ergodic T μ ∧
        StrictMono ρ ∧ IsRigidAlong T μ ρ := by
  have hp : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  let a : UnitAddCircle := ((Real.sqrt 2 : ℝ) : UnitAddCircle)
  have ha_ord : addOrderOf a = 0 := addOrderOf_sqrt_two_unitAddCircle
  have ha_ne0 : a ≠ 0 := fun h0 ↦ by simp [h0] at ha_ord
  obtain ⟨ρ, hρ_mono, hρ_conv⟩ := exists_rigidity_seq_unitAddCircle ha_ord
  refine ⟨AddCircle.haarAddCircle, (a + ·), ρ, ⟨0, a, ha_ne0.symm⟩, inferInstance,
    AddCircle.ergodic_add_left_haarAddCircle.mpr ha_ord, hρ_mono,
    AddCircle.isRigidAlong_add_left_of_tendsto_nsmul hρ_mono.tendsto_atTop hρ_conv⟩

/-- **Nontrivial negative witness for `IsRigid`:** the one-sided fair binary Bernoulli shift on
`ℕ → Bool` is strongly mixing on a nontrivial probability space and therefore not rigid. -/
theorem exists_nontrivial_not_isRigid :
    ∃ (μ : Measure (ℕ → Bool)) (T : (ℕ → Bool) → (ℕ → Bool)),
      Nontrivial (ℕ → Bool) ∧ IsProbabilityMeasure μ ∧
        (∃ A : Set (ℕ → Bool), MeasurableSet A ∧ μ A ≠ 0 ∧ μ Aᶜ ≠ 0) ∧
        IsStronglyMixing T μ ∧ ¬ IsRigid T μ := by
  obtain ⟨μ, T, hprob, hA, hsm⟩ := exists_nontrivial_isStronglyMixing
  refine ⟨μ, T, inferInstance, hprob, hA, hsm, fun hrig ↦
    hrig.not_isStronglyMixing_of_exists_measurableSet hA hsm⟩

end CircleAndWitnesses

end MeasureTheory
