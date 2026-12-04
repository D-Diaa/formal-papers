/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LectureErgodicTransformations.FirstReturn
public import PaperLib.Dynamics.Ergodic.ConservativeRecurrence
public import PaperLib.Dynamics.Ergodic.HopfDecomposition
public import Mathlib.Dynamics.Ergodic.Conservative
public import Mathlib.Dynamics.Ergodic.Ergodic

/-!
# Sweep-Out Sets and Kakutani Induced-Map Conservativity and Ergodicity

This module develops sweep-out sets and Kakutani's induced transformation on arbitrary (possibly
infinite-measure and non-invertible) measurable dynamical systems, following Kesseböhmer, Munday,
and Stratmann (2016) and Aaronson (1997), proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Sweep-out sets (`PaperLib.MeasureTheory.IsSweepOutSet`)**: measurable subsets $A \subseteq X$
   of strictly finite measure $\mu(A) < \infty$ whose backward orbit sweep
   $\bigcup_{k=0}^\infty T^{-k}(A)$ has $\mu$-null complement, together with superset stability
   and existence of sweep-out sets from positive-measure finite-measure sets in conservative
   quasi-ergodic and finite-measure ergodic systems.
2. **Almost-everywhere finite return and quasi-measure-preservation**: the exact identity
   $\bigcup_{k=0}^\infty T^{-k}(A) \setminus T^{-1}\!\bigl(\bigcup_{k=0}^\infty T^{-k}(A)\bigr) =
   \{x \in A \mid \varphi_A(x) = \infty\}$, vanishing of infinite-return points whenever the
   complement of the orbit sweep is null under a quasi-measure-preserving map, and unconditional
   quasi-measure-preservation of `inducedMap T A` on `μ.restrict A`.
3. **Kakutani's induced measure-preservation and Maharam-type conservativity**: for any
   measure-preserving transformation $T$ (not assumed invertible or finite-measure),
   `inducedMap T A` preserves `μ.restrict A` whenever $A$ has finite measure and $\mu$-almost
   every point of $A$ returns to $A$; in particular, if $A$ is a sweep-out set then
   `inducedMap T A` is conservative on `μ.restrict A` and $T$ itself is conservative on $(X, \mu)$.
4. **Equivalence of ergodicity and quasi-ergodicity with the induced system**: for any conservative
   transformation $T$ and measurable set $A$ whose orbit sweep has $\mu$-null complement,
   `PreErgodic T μ` (resp. `QuasiErgodic T μ`) holds if and only if
   `PreErgodic (inducedMap T A) (μ.restrict A)` (resp. `QuasiErgodic`), and for measure-preserving
   $T$ on a sweep-out set $A$, `Ergodic T μ ↔ Ergodic (inducedMap T A) (μ.restrict A)`.
5. **Examples and hypothesis sharpness**: concrete systems on `(Bool, uniformBoolMeasure)` and
   $(\mathbb{Z}, \mu_{\mathrm{cnt}})$, plus `Nat.pred` on $(\mathbb{N}, \mu_{\mathrm{cnt}})$ with
   $A = \{0\}$, proving that `MeasurePreserving` cannot be weakened to `IsNonsingular` in deducing
   `Conservative T μ` from a sweep-out set.

## Main definitions

* `PaperLib.MeasureTheory.IsSweepOutSet`: measurable finite-measure subset whose backward orbit
  sweep has null complement.

## Main results

* `PaperLib.MeasureTheory.isSweepOutSet_def`, `PaperLib.MeasureTheory.isSweepOutSet_iff`,
  `PaperLib.MeasureTheory.IsSweepOutSet.of_superset`,
  `PaperLib.MeasureTheory.Conservative.isSweepOutSet_of_quasiErgodic`,
  `PaperLib.MeasureTheory.Conservative.isSweepOutSet_of_ergodic`,
  `PaperLib.MeasureTheory.isSweepOutSet_of_ergodic`: characterization, superset closure, and
  existence of sweep-out sets.
* `PaperLib.MeasureTheory.orbitSweep_diff_preimage_eq_firstReturnTime_eq_top`,
  `PaperLib.MeasureTheory.QuasiMeasurePreserving.measure_firstReturnTime_eq_top_of_isSweepOutSet`,
  `PaperLib.MeasureTheory.QuasiMeasurePreserving.ae_firstReturnTime_ne_top_of_isSweepOutSet` (and
  `*_of_compl_orbitSweep_null` variants),
  `PaperLib.MeasureTheory.QuasiMeasurePreserving.inducedMap_restrict`: almost-everywhere finite
  return from orbit sweeps and quasi-measure-preservation of Kakutani's induced map.
* `PaperLib.MeasureTheory.MeasurePreserving.inducedMap_restrict_of_firstReturnTime_eq_top_null`,
  `PaperLib.MeasureTheory.Conservative.measurePreserving_inducedMap_restrict`,
  `PaperLib.MeasureTheory.MeasurePreserving.inducedMap_restrict_of_isSweepOutSet`,
  `PaperLib.MeasureTheory.MeasurePreserving.conservative_inducedMap_of_isSweepOutSet`,
  `PaperLib.MeasureTheory.MeasurePreserving.conservative_of_isSweepOutSet`: Kakutani's induced
  measure-preservation theorem and Maharam-type conservativity from a sweep-out set.
* `PaperLib.MeasureTheory.Conservative.preErgodic_iff_inducedMap_restrict`,
  `PaperLib.MeasureTheory.Conservative.quasiErgodic_iff_inducedMap_restrict`,
  `PaperLib.MeasureTheory.MeasurePreserving.ergodic_iff_inducedMap_restrict_of_isSweepOutSet`,
  `PaperLib.MeasureTheory.Conservative.quasiErgodic_inducedMap_restrict`,
  `PaperLib.MeasureTheory.Conservative.ergodic_inducedMap_restrict`: transfer of pre-ergodicity,
  quasi-ergodicity, and ergodicity between `(X, μ, T)` and `(A, μ.restrict A, inducedMap T A)`.
* `PaperLib.MeasureTheory.not_isSweepOutSet_add_one_singleton_zero_int_count`,
  `PaperLib.MeasureTheory.not_conservative_pred_nat_count`,
  `PaperLib.MeasureTheory.exists_nontrivial_isSweepOutSet_ergodic`,
  `PaperLib.MeasureTheory.exists_isNonsingular_isSweepOutSet_not_conservative`: concrete
  non-triviality and sharpness separation theorems.

## References

* M. Kesseböhmer, S. Munday, and B. O. Stratmann, *Infinite Ergodic Theory of Numbers*,
  De Gruyter Graduate, Berlin, 2016, Chapter 2, doi:10.1515/9783110439427.
* J. Aaronson, *An Introduction to Infinite Ergodic Theory*, Mathematical Surveys and Monographs
  50, American Mathematical Society, Providence, RI, 1997, doi:10.1090/surv/050.
* U. Krengel, *Ergodic Theorems*, De Gruyter Studies in Mathematics 6, De Gruyter, Berlin, 1985,
  doi:10.1515/9783110844641.
* S. Kakutani, *Induced measure preserving transformations*, Proc. Imp. Acad. Tokyo **19** (1943),
  635–641, doi:10.3792/pia/1195573249.

## Tags

ergodic theory, sweep-out set, induced transformation, Kakutani, conservative, infinite ergodic
theory
-/

public section

open _root_.MeasureTheory Filter Function Set
open scoped ENNReal

namespace PaperLib.MeasureTheory

section SweepOutSets

variable {X : Type*} [MeasurableSpace X]

/-- A measurable set `A` of finite measure `μ A < ⊤` is a **sweep-out set** for `T` with respect
to `μ` if the complement of its backward orbit sweep `orbitSweep T A = ⋃ k : ℕ, T^[k] ⁻¹' A` has
`μ`-measure zero. -/
def IsSweepOutSet (T : X → X) (A : Set X) (μ : Measure X := by volume_tac) : Prop :=
  MeasurableSet A ∧ μ A < ⊤ ∧ μ (Set.univ \ orbitSweep T A) = 0

/-- Definitional equality unfolding `PaperLib.MeasureTheory.IsSweepOutSet`. -/
lemma isSweepOutSet_def (T : X → X) (A : Set X) (μ : Measure X) :
    IsSweepOutSet T A μ = (MeasurableSet A ∧ μ A < ⊤ ∧ μ (Set.univ \ orbitSweep T A) = 0) := by
  rfl

/-- Logical characterization of `PaperLib.MeasureTheory.IsSweepOutSet`. -/
lemma isSweepOutSet_iff {T : X → X} {A : Set X} {μ : Measure X} :
    IsSweepOutSet T A μ ↔ MeasurableSet A ∧ μ A < ⊤ ∧ μ (Set.univ \ orbitSweep T A) = 0 := by
  rfl

/-- A sweep-out set is measurable. -/
theorem IsSweepOutSet.measurableSet {T : X → X} {A : Set X} {μ : Measure X}
    (h : IsSweepOutSet T A μ) : MeasurableSet A :=
  h.1

/-- A sweep-out set has strictly finite measure `μ A < ⊤`. -/
theorem IsSweepOutSet.measure_lt_top {T : X → X} {A : Set X} {μ : Measure X}
    (h : IsSweepOutSet T A μ) : μ A < ⊤ :=
  h.2.1

/-- A sweep-out set has finite (`≠ ⊤`) measure. -/
theorem IsSweepOutSet.measure_ne_top {T : X → X} {A : Set X} {μ : Measure X}
    (h : IsSweepOutSet T A μ) : μ A ≠ ⊤ :=
  h.measure_lt_top.ne

/-- Restricting `μ` to a sweep-out set `A` yields a finite measure. -/
theorem IsSweepOutSet.isFiniteMeasure_restrict {T : X → X} {A : Set X} {μ : Measure X}
    (h : IsSweepOutSet T A μ) : IsFiniteMeasure (μ.restrict A) :=
  ⟨by simp [h.measure_lt_top]⟩

/-- The complement `Set.univ \ orbitSweep T A` of the backward orbit sweep of a sweep-out set has
measure zero. -/
theorem IsSweepOutSet.measure_compl_orbitSweep_eq_zero {T : X → X} {A : Set X} {μ : Measure X}
    (h : IsSweepOutSet T A μ) : μ (Set.univ \ orbitSweep T A) = 0 :=
  h.2.2

/-- The set-theoretic complement `(orbitSweep T A)ᶜ` of the backward orbit sweep of a sweep-out
set has measure zero. -/
theorem IsSweepOutSet.measure_orbitSweep_compl_eq_zero {T : X → X} {A : Set X} {μ : Measure X}
    (h : IsSweepOutSet T A μ) : μ (orbitSweep T A)ᶜ = 0 := by
  rw [Set.compl_eq_univ_sdiff]
  exact h.measure_compl_orbitSweep_eq_zero

/-- For a sweep-out set `A`, `orbitSweep T A` is `μ`-almost everywhere equal to `Set.univ`. -/
theorem IsSweepOutSet.orbitSweep_ae_eq_univ {T : X → X} {A : Set X} {μ : Measure X}
    (h : IsSweepOutSet T A μ) : orbitSweep T A =ᵐ[μ] Set.univ :=
  ae_eq_univ.mpr h.measure_orbitSweep_compl_eq_zero

/-- For a sweep-out set `A`, `μ`-almost every point belongs to `orbitSweep T A`. -/
theorem IsSweepOutSet.ae_mem_orbitSweep {T : X → X} {A : Set X} {μ : Measure X}
    (h : IsSweepOutSet T A μ) : ∀ᵐ x ∂μ, x ∈ orbitSweep T A :=
  mem_ae_iff.mpr h.measure_orbitSweep_compl_eq_zero

/-- Any finite-measure measurable superset `B` of a sweep-out set `A` is again a sweep-out set. -/
theorem IsSweepOutSet.of_superset {T : X → X} {A B : Set X} {μ : Measure X}
    (hA : IsSweepOutSet T A μ) (hAB : A ⊆ B) (hBm : MeasurableSet B) (hBfin : μ B < ⊤) :
    IsSweepOutSet T B μ := by
  refine ⟨hBm, hBfin, measure_mono_null ?_ hA.measure_compl_orbitSweep_eq_zero⟩
  intro x hx
  refine ⟨hx.1, fun hxB ↦ hx.2 ?_⟩
  rcases mem_orbitSweep_iff.mp hxB with ⟨k, hk⟩
  exact mem_orbitSweep_iff.mpr ⟨k, hAB hk⟩

/-- In a conservative quasi-ergodic system, the orbit sweep of any measurable set of positive
measure has `μ`-null complement. -/
theorem Conservative.measure_compl_orbitSweep_eq_zero_of_quasiErgodic {T : X → X} {A : Set X}
    {μ : Measure X} (hC : Conservative T μ) (hQE : QuasiErgodic T μ) (hA : MeasurableSet A)
    (hApos : 0 < μ A) : μ (Set.univ \ orbitSweep T A) = 0 := by
  have hae : ∀ᵐ x ∂μ, ∃ᶠ n in atTop, T^[n] x ∈ A :=
    (hC.toQuasiMeasurePreserving.conservative_and_quasiErgodic_iff_ae_frequently_mem.mp
      ⟨hC, hQE⟩) A hA hApos
  rw [← Set.compl_eq_univ_sdiff, ← mem_ae_iff]
  filter_upwards [hae] with x hx
  exact mem_orbitSweep_iff.mpr hx.exists

/-- In a conservative quasi-ergodic system, every measurable set `A` satisfying `0 < μ A < ⊤` is
a sweep-out set. -/
theorem Conservative.isSweepOutSet_of_quasiErgodic {T : X → X} {A : Set X} {μ : Measure X}
    (hC : Conservative T μ) (hQE : QuasiErgodic T μ) (hA : MeasurableSet A) (hApos : 0 < μ A)
    (hAfin : μ A < ⊤) : IsSweepOutSet T A μ :=
  ⟨hA, hAfin, Conservative.measure_compl_orbitSweep_eq_zero_of_quasiErgodic hC hQE hA hApos⟩

/-- In a conservative ergodic system, every measurable set `A` satisfying `0 < μ A < ⊤` is a
sweep-out set. -/
theorem Conservative.isSweepOutSet_of_ergodic {T : X → X} {A : Set X} {μ : Measure X}
    (hC : Conservative T μ) (hE : Ergodic T μ) (hA : MeasurableSet A) (hApos : 0 < μ A)
    (hAfin : μ A < ⊤) : IsSweepOutSet T A μ :=
  Conservative.isSweepOutSet_of_quasiErgodic hC hE.quasiErgodic hA hApos hAfin

/-- On a finite measure space, every measurable set of nonzero measure for an ergodic
transformation is a sweep-out set. -/
theorem isSweepOutSet_of_ergodic {T : X → X} {A : Set X} {μ : Measure X} [IsFiniteMeasure μ]
    (hE : Ergodic T μ) (hA : MeasurableSet A) (hA0 : μ A ≠ 0) : IsSweepOutSet T A μ :=
  Conservative.isSweepOutSet_of_ergodic hE.toMeasurePreserving.conservative hE hA
    (pos_iff_ne_zero.mpr hA0) (measure_lt_top μ A)

end SweepOutSets

section QuasiMeasurePreservingInduced

variable {X : Type*}

/-- Points of `orbitSweep T A` whose image under `T` leaves `orbitSweep T A` are precisely the
points of `A` that never return to `A` at positive times (`firstReturnTime T A x = ⊤`). -/
theorem orbitSweep_diff_preimage_eq_firstReturnTime_eq_top (T : X → X) (A : Set X) :
    orbitSweep T A \ T ⁻¹' orbitSweep T A = {x ∈ A | firstReturnTime T A x = ⊤} := by
  ext x
  simp only [Set.mem_sdiff, mem_preimage, mem_orbitSweep_iff, mem_ofPred_eq,
    firstReturnTime_eq_top_iff]
  constructor
  · rintro ⟨⟨k, hk⟩, hnot⟩
    cases k with
    | zero =>
      refine ⟨hk, fun n hn ↦ ?_⟩
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
      intro hmem
      apply hnot
      exact ⟨m, by simpa only [Function.iterate_succ_apply] using hmem⟩
    | succ m =>
      exfalso
      exact hnot ⟨m, by simpa only [Function.iterate_succ_apply] using hk⟩
  · rintro ⟨hxA, htop⟩
    refine ⟨⟨0, hxA⟩, fun ⟨m, hm⟩ ↦ ?_⟩
    exact htop (m + 1) (Nat.succ_le_succ (Nat.zero_le m))
      (by simpa only [Function.iterate_succ_apply] using hm)

private lemma exists_iterate_eq_inducedMap (T : X → X) (A : Set X) (x : X) :
    ∃ d : ℕ, inducedMap T A x = T^[d] x := by
  cases hφ : firstReturnTime T A x with
  | top => exact ⟨0, inducedMap_of_firstReturnTime_eq_top hφ⟩
  | coe d => exact ⟨d, inducedMap_of_firstReturnTime_eq_nat hφ⟩

private lemma exists_iterate_eq_inducedMap_iterate (T : X → X) (B : Set X) :
    ∀ (k : ℕ) (y : X), ∃ d : ℕ, (inducedMap T B)^[k] y = T^[d] y
  | 0, _ => ⟨0, rfl⟩
  | k + 1, y => by
    obtain ⟨d, hd⟩ := exists_iterate_eq_inducedMap_iterate T B k y
    obtain ⟨c, hc⟩ := exists_iterate_eq_inducedMap T B (T^[d] y)
    exact ⟨c + d, by rw [Function.iterate_succ_apply', hd, hc, Function.iterate_add_apply]⟩

private lemma exists_pos_iterate_eq_of_firstReturnTime_ne_top {T : X → X} {B : Set X} {x : X}
    (hφ : firstReturnTime T B x ≠ ⊤) {r : ℕ} (hr : 1 ≤ r) :
    ∃ M : ℕ, 1 ≤ M ∧ (inducedMap T B)^[r] x = T^[M] x := by
  cases hret : firstReturnTime T B x with
  | top => exact absurd hret hφ
  | coe m₁ =>
    have hm₁ : 1 ≤ m₁ := by
      have h1 : (1 : ℕ∞) ≤ (m₁ : ℕ∞) := hret ▸ one_le_firstReturnTime T B x
      exact_mod_cast h1
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr
    obtain ⟨d, hd⟩ := exists_iterate_eq_inducedMap_iterate T B k (T^[m₁] x)
    refine ⟨d + m₁, by omega, ?_⟩
    rw [Function.iterate_succ_apply, inducedMap_of_firstReturnTime_eq_nat hret, hd,
      Function.iterate_add_apply]

variable [MeasurableSpace X]

/-- If `T` is quasi-measure-preserving and `Set.univ \ orbitSweep T A` is `μ`-null, then the set
of points in `A` with infinite first return time has `μ`-measure zero. -/
theorem QuasiMeasurePreserving.measure_firstReturnTime_eq_top_of_compl_orbitSweep_null
    {T : X → X} {A : Set X} {μ : Measure X} (hT : QuasiMeasurePreserving T μ μ)
    (hsweep : μ (Set.univ \ orbitSweep T A) = 0) :
    μ {x ∈ A | firstReturnTime T A x = ⊤} = 0 := by
  rw [← orbitSweep_diff_preimage_eq_firstReturnTime_eq_top]
  have hcompl : μ (orbitSweep T A)ᶜ = 0 := by rwa [Set.compl_eq_univ_sdiff]
  exact measure_mono_null (fun _ hx ↦ hx.2) (hT.preimage_null hcompl)

/-- If `T` is quasi-measure-preserving and `Set.univ \ orbitSweep T A` is `μ`-null, then
`μ`-almost every point of `A` has finite first return time to `A`. -/
theorem QuasiMeasurePreserving.ae_firstReturnTime_ne_top_of_compl_orbitSweep_null
    {T : X → X} {A : Set X} {μ : Measure X} (hT : QuasiMeasurePreserving T μ μ)
    (hsweep : μ (Set.univ \ orbitSweep T A) = 0) :
    ∀ᵐ x ∂μ, x ∈ A → firstReturnTime T A x ≠ ⊤ := by
  rw [ae_iff,
    ← QuasiMeasurePreserving.measure_firstReturnTime_eq_top_of_compl_orbitSweep_null hT hsweep]
  congr 1
  ext x
  simp

/-- If `T` is quasi-measure-preserving and `A` is a sweep-out set, then the set of points in `A`
with infinite first return time has `μ`-measure zero. -/
theorem QuasiMeasurePreserving.measure_firstReturnTime_eq_top_of_isSweepOutSet
    {T : X → X} {A : Set X} {μ : Measure X} (hT : QuasiMeasurePreserving T μ μ)
    (hA : IsSweepOutSet T A μ) : μ {x ∈ A | firstReturnTime T A x = ⊤} = 0 :=
  QuasiMeasurePreserving.measure_firstReturnTime_eq_top_of_compl_orbitSweep_null hT
    hA.measure_compl_orbitSweep_eq_zero

/-- If `T` is quasi-measure-preserving and `A` is a sweep-out set, then `μ`-almost every point of
`A` has finite first return time to `A`. -/
theorem QuasiMeasurePreserving.ae_firstReturnTime_ne_top_of_isSweepOutSet
    {T : X → X} {A : Set X} {μ : Measure X} (hT : QuasiMeasurePreserving T μ μ)
    (hA : IsSweepOutSet T A μ) : ∀ᵐ x ∂μ, x ∈ A → firstReturnTime T A x ≠ ⊤ :=
  QuasiMeasurePreserving.ae_firstReturnTime_ne_top_of_compl_orbitSweep_null hT
    hA.measure_compl_orbitSweep_eq_zero

/-- For any quasi-measure-preserving transformation `T` and measurable set `A`, the Kakutani
induced transformation `inducedMap T A` is quasi-measure-preserving on `μ.restrict A`. -/
theorem QuasiMeasurePreserving.inducedMap_restrict {T : X → X} {A : Set X} {μ : Measure X}
    (hT : QuasiMeasurePreserving T μ μ) (hA : MeasurableSet A) :
    QuasiMeasurePreserving (inducedMap T A) (μ.restrict A) (μ.restrict A) := by
  let g : X → X := hT.aemeasurable.mk T
  have hgm : Measurable (inducedMap g A) :=
    measurable_inducedMap hT.aemeasurable.measurable_mk hA
  have hall : ∀ᵐ x ∂μ, ∀ k : ℕ, T (T^[k] x) = g (T^[k] x) :=
    ae_all_iff.mpr fun k ↦ (hT.iterate k).ae hT.aemeasurable.ae_eq_mk
  have hae : inducedMap T A =ᵐ[μ] inducedMap g A := by
    filter_upwards [hall] with x hx
    have hiter : ∀ n : ℕ, T^[n] x = g^[n] x := fun n ↦ by
      induction n with
      | zero => rfl
      | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hx n, ih]
    have hfrt : firstReturnTime T A x = firstReturnTime g A x := by
      simp_rw [firstReturnTime_def, hiter]
    simp_rw [inducedMap_def, hfrt, hiter]
  have hiam : AEMeasurable (inducedMap T A) (μ.restrict A) :=
    hgm.aemeasurable.congr (ae_restrict_of_ae hae.symm)
  refine ⟨hiam, Measure.AbsolutelyContinuous.mk fun B hBm hB0 ↦ ?_⟩
  rw [Measure.map_apply_of_aemeasurable hiam hBm,
    Measure.restrict_apply₀ (hiam.nullMeasurableSet_preimage hBm)]
  rw [Measure.restrict_apply hBm] at hB0
  have hsub : inducedMap T A ⁻¹' B ∩ A ⊆ ⋃ n : ℕ, T^[n] ⁻¹' (B ∩ A) := by
    rintro x ⟨hxB, hxA⟩
    obtain ⟨n, hn⟩ := exists_iterate_eq_inducedMap T A x
    refine mem_iUnion.mpr ⟨n, ?_⟩
    rw [mem_preimage, ← hn]
    exact ⟨hxB, mapsTo_inducedMap T A hxA⟩
  exact measure_mono_null hsub (measure_iUnion_null fun n ↦ (hT.iterate n).preimage_null hB0)

end QuasiMeasurePreservingInduced

section KakutaniMeasurePreservingAndConservative

variable {X : Type*}

private def firstHitIn (T : X → X) (A B : Set X) : ℕ → Set X
  | 0 => B
  | k + 1 => Aᶜ ∩ T ⁻¹' firstHitIn T A B k

private lemma mem_firstHitIn_iff {T : X → X} {A B : Set X} :
    ∀ {k : ℕ} {x : X}, x ∈ firstHitIn T A B k ↔ T^[k] x ∈ B ∧ ∀ j < k, T^[j] x ∉ A
  | 0, _ => by simp [firstHitIn]
  | k + 1, x => by
    simp only [firstHitIn, mem_inter_iff, mem_compl_iff, mem_preimage, mem_firstHitIn_iff,
      Function.iterate_succ_apply]
    constructor
    · rintro ⟨hx0, hTk, hj⟩
      refine ⟨hTk, fun m hm ↦ ?_⟩
      cases m with
      | zero => exact hx0
      | succ j => exact hj j (Nat.lt_of_succ_lt_succ hm)
    · rintro ⟨hTk, hm⟩
      exact ⟨hm 0 (Nat.succ_pos k), hTk, fun j hj ↦ hm (j + 1) (Nat.succ_lt_succ hj)⟩

private lemma inter_preimage_firstHitIn_eq {T : X → X} {A B : Set X} (hBA : B ⊆ A) (k : ℕ) :
    A ∩ T ⁻¹' firstHitIn T A B k =
      {x ∈ A | firstReturnTime T A x = ((k + 1 : ℕ) : ℕ∞) ∧ T^[k + 1] x ∈ B} := by
  ext x
  simp only [mem_inter_iff, mem_preimage, mem_firstHitIn_iff, mem_ofPred_eq,
    firstReturnTime_eq_nat_iff, Function.iterate_succ_apply]
  constructor
  · rintro ⟨hxA, hTkB, hj⟩
    refine ⟨hxA, ⟨Nat.succ_le_succ (Nat.zero_le k), hBA hTkB, fun m hm1 hmk ↦ ?_⟩, hTkB⟩
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hm1
    exact hj j (Nat.lt_of_succ_lt_succ hmk)
  · rintro ⟨hxA, ⟨_, _, hmin⟩, hTkB⟩
    exact ⟨hxA, hTkB, fun j hj ↦ hmin (j + 1) (Nat.succ_le_succ (Nat.zero_le j))
      (Nat.succ_lt_succ hj)⟩

variable [MeasurableSpace X]

private lemma measurableSet_firstHitIn {T : X → X} {A B : Set X} (hTm : Measurable T)
    (hA : MeasurableSet A) (hB : MeasurableSet B) : ∀ k : ℕ, MeasurableSet (firstHitIn T A B k)
  | 0 => hB
  | k + 1 => hA.compl.inter (hTm (measurableSet_firstHitIn hTm hA hB k))

private lemma measure_firstHitIn_eq_add {T : X → X} {A B : Set X} {μ : Measure X}
    (hT : MeasurePreserving T μ μ) (hA : MeasurableSet A) (hB : MeasurableSet B) (hBA : B ⊆ A)
    (k : ℕ) :
    μ (firstHitIn T A B k) =
      μ {x ∈ A | firstReturnTime T A x = ((k + 1 : ℕ) : ℕ∞) ∧ T^[k + 1] x ∈ B} +
        μ (firstHitIn T A B (k + 1)) := by
  have hEk : MeasurableSet (firstHitIn T A B k) := measurableSet_firstHitIn hT.measurable hA hB k
  have hpre : μ (T ⁻¹' firstHitIn T A B k) = μ (firstHitIn T A B k) :=
    hT.measure_preimage hEk.nullMeasurableSet
  have hunion :
      (A ∩ T ⁻¹' firstHitIn T A B k) ∪ firstHitIn T A B (k + 1) = T ⁻¹' firstHitIn T A B k := by
    dsimp [firstHitIn]
    rw [← union_inter_distrib_right, union_compl_self, univ_inter]
  have hdisj : Disjoint (A ∩ T ⁻¹' firstHitIn T A B k) (firstHitIn T A B (k + 1)) :=
    disjoint_left.mpr fun _ hx1 hx2 ↦ hx2.1 hx1.1
  have hm2 : MeasurableSet (firstHitIn T A B (k + 1)) :=
    measurableSet_firstHitIn hT.measurable hA hB (k + 1)
  rw [← hpre, ← hunion, measure_union hdisj hm2, inter_preimage_firstHitIn_eq hBA k]

private lemma sum_measure_return_add_firstHitIn {T : X → X} {A B : Set X} {μ : Measure X}
    (hT : MeasurePreserving T μ μ) (hA : MeasurableSet A) (hB : MeasurableSet B) (hBA : B ⊆ A) :
    ∀ N : ℕ,
      (∑ k ∈ Finset.range N,
          μ {x ∈ A | firstReturnTime T A x = ((k + 1 : ℕ) : ℕ∞) ∧ T^[k + 1] x ∈ B}) +
        μ (firstHitIn T A B N) = μ B
  | 0 => by simp [firstHitIn]
  | N + 1 => by
    rw [Finset.sum_range_succ, add_assoc, ← measure_firstHitIn_eq_add hT hA hB hBA N]
    exact sum_measure_return_add_firstHitIn hT hA hB hBA N

private lemma measure_inducedMap_preimage_le_of_subset {T : X → X} {A B : Set X} {μ : Measure X}
    (hT : MeasurePreserving T μ μ) (hA : MeasurableSet A) (hB : MeasurableSet B) (hBA : B ⊆ A)
    (hret : μ {x ∈ A | firstReturnTime T A x = ⊤} = 0) :
    μ (inducedMap T A ⁻¹' B ∩ A) ≤ μ B := by
  let R : ℕ → Set X :=
    fun k ↦ {x ∈ A | firstReturnTime T A x = ((k + 1 : ℕ) : ℕ∞) ∧ T^[k + 1] x ∈ B}
  have hRm : ∀ k : ℕ, MeasurableSet (R k) := fun k ↦
    hA.inter (((measurable_firstReturnTime hT.measurable hA) (measurableSet_singleton _)).inter
      ((hT.measurable.iterate (k + 1)) hB))
  have hRdisj : Pairwise (Disjoint on R) := fun i j hij ↦
    disjoint_left.mpr fun _ hxi hxj ↦
      hij (Nat.succ.inj (Nat.cast_injective (hxi.2.1.symm.trans hxj.2.1)))
  have htsum_le : (∑' k : ℕ, μ (R k)) ≤ μ B := by
    rw [ENNReal.tsum_eq_iSup_nat]
    refine iSup_le fun N ↦ ?_
    calc
      (∑ k ∈ Finset.range N, μ (R k)) ≤
          (∑ k ∈ Finset.range N, μ (R k)) + μ (firstHitIn T A B N) := le_self_add
      _ = μ B := sum_measure_return_add_firstHitIn hT hA hB hBA N
  have hcov :
      inducedMap T A ⁻¹' B ∩ A ⊆ (⋃ k : ℕ, R k) ∪ {x ∈ A | firstReturnTime T A x = ⊤} := by
    rintro x ⟨hxB, hxA⟩
    cases hφ : firstReturnTime T A x with
    | top => exact Or.inr ⟨hxA, hφ⟩
    | coe n =>
      have hn1 : 1 ≤ n := by
        have h1 : (1 : ℕ∞) ≤ (n : ℕ∞) := hφ ▸ one_le_firstReturnTime T A x
        exact_mod_cast h1
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn1
      refine Or.inl (mem_iUnion.mpr ⟨k, hxA, hφ, ?_⟩)
      rwa [← inducedMap_of_firstReturnTime_eq_nat hφ]
  calc
    μ (inducedMap T A ⁻¹' B ∩ A) ≤
        μ (⋃ k : ℕ, R k) + μ {x ∈ A | firstReturnTime T A x = ⊤} :=
      (measure_mono hcov).trans (measure_union_le _ _)
    _ = (∑' k : ℕ, μ (R k)) + 0 := by rw [measure_iUnion hRdisj hRm, hret]
    _ ≤ μ B := by simpa only [add_zero] using htsum_le

private lemma preimage_inducedMap_inter_eq {X : Type*} (T : X → X) (A S : Set X) :
    inducedMap T A ⁻¹' S ∩ A = inducedMap T A ⁻¹' (S ∩ A) ∩ A := by
  ext x
  exact ⟨fun ⟨hxS, hxA⟩ ↦ ⟨⟨hxS, mapsTo_inducedMap T A hxA⟩, hxA⟩,
    fun ⟨hxSA, hxA⟩ ↦ ⟨hxSA.1, hxA⟩⟩

/-- **Kakutani's Induced Measure-Preservation Theorem.** Let `T` be a measure-preserving
transformation of `(X, μ)` (not assumed invertible or finite-measure), and let `A` be a measurable
set of finite measure `μ A < ⊤` whose points of infinite first return time form a `μ`-null set.
Then `inducedMap T A` preserves the restricted measure `μ.restrict A`. -/
theorem MeasurePreserving.inducedMap_restrict_of_firstReturnTime_eq_top_null
    {T : X → X} {A : Set X} {μ : Measure X} (hT : MeasurePreserving T μ μ) (hA : MeasurableSet A)
    (hAfin : μ A < ⊤) (hret : μ {x ∈ A | firstReturnTime T A x = ⊤} = 0) :
    MeasurePreserving (inducedMap T A) (μ.restrict A) (μ.restrict A) := by
  have hgm : Measurable (inducedMap T A) := measurable_inducedMap hT.measurable hA
  refine ⟨hgm, Measure.ext fun S hSm ↦ ?_⟩
  rw [Measure.map_apply hgm hSm, Measure.restrict_apply (hgm hSm), Measure.restrict_apply hSm]
  -- Step 1: bound the induced preimage measure of both `S ∩ A` and `Sᶜ ∩ A` from above.
  let B := S ∩ A
  let B' := Sᶜ ∩ A
  have hBm : MeasurableSet B := hSm.inter hA
  have hB'm : MeasurableSet B' := hSm.compl.inter hA
  have hle1 : μ (inducedMap T A ⁻¹' S ∩ A) ≤ μ B := by
    rw [preimage_inducedMap_inter_eq]
    exact measure_inducedMap_preimage_le_of_subset hT hA hBm inter_subset_right hret
  have hle2 : μ (inducedMap T A ⁻¹' Sᶜ ∩ A) ≤ μ B' := by
    rw [preimage_inducedMap_inter_eq]
    exact measure_inducedMap_preimage_le_of_subset hT hA hB'm inter_subset_right hret
  -- Step 2: deduce equality by complementarity inside the finite-measure set `A`.
  have hsum_pre : μ (inducedMap T A ⁻¹' S ∩ A) + μ (inducedMap T A ⁻¹' Sᶜ ∩ A) = μ A := by
    have h := measure_inter_add_sdiff (μ := μ) A (hgm hSm)
    rwa [inter_comm A _, Set.sdiff_eq, inter_comm A _, ← preimage_compl] at h
  have hsum_B : μ B + μ B' = μ A := by
    have h := measure_inter_add_sdiff (μ := μ) A hSm
    rwa [inter_comm A _, Set.sdiff_eq, inter_comm A _] at h
  have hpreB'_ne_top : μ (inducedMap T A ⁻¹' Sᶜ ∩ A) ≠ ⊤ :=
    (hle2.trans_lt ((measure_mono inter_subset_right).trans_lt hAfin)).ne
  refine le_antisymm hle1 ?_
  by_contra hlt
  push Not at hlt
  have hstrict :
      μ (inducedMap T A ⁻¹' S ∩ A) + μ (inducedMap T A ⁻¹' Sᶜ ∩ A) < μ B + μ B' :=
    ENNReal.add_lt_add_of_lt_of_le hpreB'_ne_top hlt hle2
  rw [hsum_pre, hsum_B] at hstrict
  exact lt_irrefl (μ A) hstrict

/-- For any conservative measure-preserving transformation `T` and finite-measure measurable set
`A`, the Kakutani induced transformation `inducedMap T A` preserves `μ.restrict A`. -/
theorem Conservative.measurePreserving_inducedMap_restrict {T : X → X} {A : Set X}
    {μ : Measure X} (hC : Conservative T μ) (hT : MeasurePreserving T μ μ) (hA : MeasurableSet A)
    (hAfin : μ A < ⊤) :
    MeasurePreserving (inducedMap T A) (μ.restrict A) (μ.restrict A) := by
  refine MeasurePreserving.inducedMap_restrict_of_firstReturnTime_eq_top_null hT hA hAfin ?_
  have hae := hC.ae_firstReturnTime_ne_top hA.nullMeasurableSet
  rw [ae_iff] at hae
  rw [← hae]
  congr 1
  ext x
  simp

/-- For any measure-preserving transformation `T` and sweep-out set `A`, the Kakutani induced
transformation `inducedMap T A` preserves `μ.restrict A`. -/
theorem MeasurePreserving.inducedMap_restrict_of_isSweepOutSet {T : X → X} {A : Set X}
    {μ : Measure X} (hT : MeasurePreserving T μ μ) (hA : IsSweepOutSet T A μ) :
    MeasurePreserving (inducedMap T A) (μ.restrict A) (μ.restrict A) :=
  MeasurePreserving.inducedMap_restrict_of_firstReturnTime_eq_top_null hT hA.measurableSet
    hA.measure_lt_top
    (QuasiMeasurePreserving.measure_firstReturnTime_eq_top_of_isSweepOutSet
      hT.quasiMeasurePreserving hA)

/-- For any measure-preserving transformation `T` and sweep-out set `A`, the Kakutani induced
transformation `inducedMap T A` is conservative with respect to `μ.restrict A`. -/
theorem MeasurePreserving.conservative_inducedMap_of_isSweepOutSet {T : X → X} {A : Set X}
    {μ : Measure X} (hT : MeasurePreserving T μ μ) (hA : IsSweepOutSet T A μ) :
    Conservative (inducedMap T A) (μ.restrict A) := by
  have : IsFiniteMeasure (μ.restrict A) := hA.isFiniteMeasure_restrict
  exact (MeasurePreserving.inducedMap_restrict_of_isSweepOutSet hT hA).conservative

/-- **Conservativity from a Sweep-Out Set.** Every measure-preserving transformation `T` admitting
a sweep-out set `A` is conservative on `(X, μ)`. -/
theorem MeasurePreserving.conservative_of_isSweepOutSet {T : X → X} {A : Set X} {μ : Measure X}
    (hT : MeasurePreserving T μ μ) (hA : IsSweepOutSet T A μ) : Conservative T μ := by
  refine hT.quasiMeasurePreserving.conservative_of_forall_isWanderingSet_null fun W hWm hWw ↦ ?_
  -- Step 1: show `W` has null intersection with every finite backward union `⋃ j ≤ K, T^[j] ⁻¹' A`.
  have hW_inter : ∀ K : ℕ, μ (W ∩ ⋃ j ∈ Finset.range (K + 1), T^[j] ⁻¹' A) = 0 := by
    intro K
    let B : Set X := ⋃ j ∈ Finset.range (K + 1), T^[j] ⁻¹' A
    have hBm : MeasurableSet B :=
      Finset.measurableSet_biUnion _ fun j _ ↦ (hT.measurable.iterate j) hA.measurableSet
    have hBfin : μ B < ⊤ := by
      refine (measure_biUnion_finset_le _ _).trans_lt (ENNReal.sum_lt_top.mpr fun j _ ↦ ?_)
      rw [(hT.iterate j).measure_preimage hA.measurableSet.nullMeasurableSet]
      exact hA.measure_lt_top
    have hAB : A ⊆ B := fun _ hx ↦ mem_biUnion (Finset.mem_range.mpr (Nat.succ_pos K)) hx
    have hB : IsSweepOutSet T B μ := hA.of_superset hAB hBm hBfin
    have hC_B : Conservative (inducedMap T B) (μ.restrict B) :=
      MeasurePreserving.conservative_inducedMap_of_isSweepOutSet hT hB
    let F : Set X := {x ∈ B | firstReturnTime T B x = ⊤}
    have hFm : MeasurableSet F :=
      hBm.inter ((measurable_firstReturnTime hT.measurable hBm) (measurableSet_singleton _))
    have hF0 : μ F = 0 :=
      QuasiMeasurePreserving.measure_firstReturnTime_eq_top_of_isSweepOutSet
        hT.quasiMeasurePreserving hB
    let V : Set X := (W ∩ B) \ F
    have hVm : MeasurableSet V := (hWm.inter hBm).diff hFm
    have hVB : V ⊆ B := Set.sdiff_subset.trans inter_subset_right
    have hV0 : (μ.restrict B) V = 0 := by
      by_contra hVne
      obtain ⟨x, hxV, r, hr0, hxr⟩ := hC_B.exists_mem_iterate_mem hVm.nullMeasurableSet hVne
      have hxφ : firstReturnTime T B x ≠ ⊤ := fun htop ↦ hxV.2 ⟨hxV.1.2, htop⟩
      obtain ⟨M, hM1, hM_eq⟩ :=
        exists_pos_iterate_eq_of_firstReturnTime_ne_top hxφ (Nat.one_le_iff_ne_zero.mpr hr0)
      exact isWanderingSet_iff_forall_iterate_notMem.mp hWw x hxV.1.1 M hM1 (hM_eq ▸ hxr.1.1)
    rw [Measure.restrict_apply hVm, inter_eq_left.mpr hVB] at hV0
    have hcov : W ∩ B ⊆ V ∪ F := fun x hx ↦
      by_cases (fun hxF : x ∈ F ↦ Or.inr hxF) (fun hxF ↦ Or.inl ⟨hx, hxF⟩)
    exact measure_mono_null hcov (measure_union_null hV0 hF0)
  -- Step 2: cover `W ∩ orbitSweep T A` countably and combine with `μ (W \ orbitSweep T A) = 0`.
  have horbit : W ∩ orbitSweep T A ⊆ ⋃ K : ℕ, (W ∩ ⋃ j ∈ Finset.range (K + 1), T^[j] ⁻¹' A) := by
    rintro x ⟨hxW, hxS⟩
    rcases mem_orbitSweep_iff.mp hxS with ⟨j, hj⟩
    exact mem_iUnion.mpr ⟨j, hxW, mem_biUnion (Finset.mem_range.mpr (Nat.lt_succ_self j)) hj⟩
  have hW_sweep : μ (W ∩ orbitSweep T A) = 0 :=
    measure_mono_null horbit (measure_iUnion_null hW_inter)
  have hW_compl : μ (W \ orbitSweep T A) = 0 :=
    measure_mono_null (sdiff_subset_sdiff_left (subset_univ W)) hA.measure_compl_orbitSweep_eq_zero
  rw [← inter_union_sdiff W (orbitSweep T A)]
  exact measure_union_null hW_sweep hW_compl

end KakutaniMeasurePreservingAndConservative

section ErgodicityEquivalence

variable {X : Type*}

private lemma preimage_iterate_eq_of_preimage_eq {f : X → X} {S : Set X} (hS : f ⁻¹' S = S) :
    ∀ k : ℕ, f^[k] ⁻¹' S = S
  | 0 => rfl
  | k + 1 => by
    rw [Function.iterate_succ, preimage_comp, preimage_iterate_eq_of_preimage_eq hS k, hS]

private noncomputable def inducedInfiniteReturnOrbit (T : X → X) (A : Set X) : Set X :=
  ⋃ r : ℕ, (inducedMap T A)^[r] ⁻¹' {y ∈ A | firstReturnTime T A y = ⊤}

private lemma mapsTo_diff_inducedInfiniteReturnOrbit (T : X → X) (A : Set X) :
    MapsTo (inducedMap T A) (A \ inducedInfiniteReturnOrbit T A)
      (A \ inducedInfiniteReturnOrbit T A) := by
  rintro x ⟨hxA, hxZ⟩
  refine ⟨mapsTo_inducedMap T A hxA, fun hgxZ ↦ hxZ ?_⟩
  rcases mem_iUnion.mp hgxZ with ⟨r, hr⟩
  exact mem_iUnion.mpr ⟨r + 1, by simpa only [mem_preimage, Function.iterate_succ_apply] using hr⟩

private lemma firstReturnTime_ne_top_of_mem_diff_inducedInfiniteReturnOrbit {T : X → X}
    {A : Set X} {x : X} (hx : x ∈ A \ inducedInfiniteReturnOrbit T A) :
    firstReturnTime T A x ≠ ⊤ :=
  fun htop ↦ hx.2 (mem_iUnion.mpr ⟨0, hx.1, htop⟩)

private lemma exists_inducedMap_iterate_eq_of_mem_iterate (T : X → X) (A : Set X) :
    ∀ (n : ℕ) {x : X},
      x ∈ A \ inducedInfiniteReturnOrbit T A → 1 ≤ n → T^[n] x ∈ A →
        ∃ r : ℕ, (inducedMap T A)^[r] x = T^[n] x := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro x hx hn hx_hit
    have hφ_ne : firstReturnTime T A x ≠ ⊤ :=
      firstReturnTime_ne_top_of_mem_diff_inducedInfiniteReturnOrbit hx
    cases hφ : firstReturnTime T A x with
    | top => exact absurd hφ hφ_ne
    | coe m =>
      obtain ⟨hm1, _, hmin⟩ := firstReturnTime_eq_nat_iff.mp hφ
      have hmn : m ≤ n := by
        by_contra hlt
        exact hmin n hn (Nat.lt_of_not_ge hlt) hx_hit
      rcases eq_or_lt_of_le hmn with rfl | hlt
      · exact ⟨1, inducedMap_of_firstReturnTime_eq_nat hφ⟩
      · have hk1 : 1 ≤ n - m := by omega
        have hk_lt : n - m < n := by omega
        have hgx_mem : inducedMap T A x ∈ A \ inducedInfiniteReturnOrbit T A :=
          mapsTo_diff_inducedInfiniteReturnOrbit T A hx
        have hTk_hit : T^[n - m] (inducedMap T A x) ∈ A := by
          rw [inducedMap_of_firstReturnTime_eq_nat hφ, ← Function.iterate_add_apply,
            Nat.sub_add_cancel hmn]
          exact hx_hit
        obtain ⟨r, hr⟩ := ih (n - m) hk_lt hgx_mem hk1 hTk_hit
        refine ⟨r + 1, ?_⟩
        rw [Function.iterate_succ_apply, hr, inducedMap_of_firstReturnTime_eq_nat hφ,
          ← Function.iterate_add_apply, Nat.sub_add_cancel hmn]

variable [MeasurableSpace X]

private lemma measure_eq_zero_of_preimage_eq_of_restrict_null {T : X → X} {A E : Set X}
    {μ : Measure X} (hT : QuasiMeasurePreserving T μ μ) (hA : MeasurableSet A)
    (hsweep : μ (Set.univ \ orbitSweep T A) = 0) (hTE : T ⁻¹' E = E)
    (hEA : (μ.restrict A) E = 0) : μ E = 0 := by
  have hEA' : μ (E ∩ A) = 0 := (Measure.restrict_apply' hA).symm.trans hEA
  have hiter : ∀ k : ℕ, μ (E ∩ T^[k] ⁻¹' A) = 0 := fun k ↦ by
    have heq : E ∩ T^[k] ⁻¹' A = T^[k] ⁻¹' (E ∩ A) := by
      rw [preimage_inter, preimage_iterate_eq_of_preimage_eq hTE k]
    rw [heq]
    exact (hT.iterate k).preimage_null hEA'
  have hsweepE : μ (E ∩ orbitSweep T A) = 0 := by
    rw [orbitSweep_def, inter_iUnion]
    exact measure_iUnion_null hiter
  have hcomplE : μ (E \ orbitSweep T A) = 0 :=
    measure_mono_null (sdiff_subset_sdiff_left (subset_univ E)) hsweep
  rw [← inter_union_sdiff E (orbitSweep T A)]
  exact measure_union_null hsweepE hcomplE

/-- **Kakutani Induced Pre-Ergodicity Equivalence.** Let `T` be conservative with respect to `μ`,
and let `A` be a measurable set whose backward orbit sweep has `μ`-null complement. Then `T` is
pre-ergodic on `(X, μ)` if and only if `inducedMap T A` is pre-ergodic on `(X, μ.restrict A)`. -/
theorem Conservative.preErgodic_iff_inducedMap_restrict {T : X → X} {A : Set X} {μ : Measure X}
    (hC : Conservative T μ) (hA : MeasurableSet A) (hsweep : μ (Set.univ \ orbitSweep T A) = 0) :
    PreErgodic T μ ↔ PreErgodic (inducedMap T A) (μ.restrict A) := by
  have hg_qmp : QuasiMeasurePreserving (inducedMap T A) (μ.restrict A) (μ.restrict A) :=
    QuasiMeasurePreserving.inducedMap_restrict hC.toQuasiMeasurePreserving hA
  constructor
  · -- Step 1: forward direction, transporting pre-ergodicity from `T` to `inducedMap T A`.
    intro hPre
    have hQE : QuasiErgodic T μ :=
      { toQuasiMeasurePreserving := hC.toQuasiMeasurePreserving, toPreErgodic := hPre }
    refine PreErgodic.of_preimage_eq hg_qmp fun B hBm hgB ↦ ?_
    let B₀ : Set X := B ∩ A
    rcases hBm with ⟨U, hUm, hUB⟩
    have hB₀n : NullMeasurableSet B₀ μ :=
      ⟨U ∩ A, hUm.inter hA, by
        filter_upwards [(ae_restrict_iff' hA).mp hUB] with x hx
        exact and_congr_left fun hxA ↦ hx hxA⟩
    by_cases hB₀0 : μ B₀ = 0
    · exact Filter.eventuallyEmptyOrUniv_iff.mpr
        (Or.inr (compl_mem_ae_iff.mpr ((Measure.restrict_apply' hA).trans hB₀0)))
    · obtain ⟨B₁, hB₁sub, hB₁m, hB₁ae⟩ := hB₀n.exists_measurable_subset_ae_eq
      have hB₁0 : μ B₁ ≠ 0 := by rwa [measure_congr hB₁ae]
      have hae_freq₁ : ∀ᵐ x ∂μ, ∃ᶠ n in atTop, T^[n] x ∈ B₁ :=
        (hC.toQuasiMeasurePreserving.conservative_and_quasiErgodic_iff_ae_frequently_mem.mp
          ⟨hC, hQE⟩) B₁ hB₁m (pos_iff_ne_zero.mpr hB₁0)
      have hae_freq : ∀ᵐ x ∂μ, ∃ᶠ n in atTop, T^[n] x ∈ B₀ :=
        hae_freq₁.mono fun _ hx ↦ hx.mono fun _ hn ↦ hB₁sub hn
      have hF0 : (μ.restrict A) {y ∈ A | firstReturnTime T A y = ⊤} = 0 :=
        nonpos_iff_eq_zero.mp ((Measure.restrict_apply_le A _).trans_eq
          (QuasiMeasurePreserving.measure_firstReturnTime_eq_top_of_compl_orbitSweep_null
            hC.toQuasiMeasurePreserving hsweep))
      have hZ0 : (μ.restrict A) (inducedInfiniteReturnOrbit T A) = 0 :=
        measure_iUnion_null fun r ↦ (hg_qmp.iterate r).preimage_null hF0
      have hae_notZ : ∀ᵐ x ∂μ.restrict A, x ∉ inducedInfiniteReturnOrbit T A :=
        compl_mem_ae_iff.mpr hZ0
      have hae_B : ∀ᵐ x ∂μ.restrict A, x ∈ B := by
        filter_upwards [ae_restrict_mem hA, hae_notZ, ae_restrict_of_ae hae_freq] with
          x hxA hxZ hfreq
        obtain ⟨n, hn1, hxn⟩ := (frequently_atTop.mp hfreq) 1
        obtain ⟨r, hr⟩ :=
          exists_inducedMap_iterate_eq_of_mem_iterate T A n ⟨hxA, hxZ⟩ hn1 hxn.2
        have hgrB : (inducedMap T A)^[r] x ∈ B := hr.symm ▸ hxn.1
        exact (preimage_iterate_eq_of_preimage_eq hgB r) ▸ hgrB
      exact Filter.eventuallyEmptyOrUniv_iff.mpr (Or.inl hae_B)
  · -- Step 2: reverse direction, propagating `μ.restrict A`-nullness of invariant sets along `T`.
    intro hgPre
    refine PreErgodic.of_preimage_eq hC.toQuasiMeasurePreserving fun S hSm hTS ↦ ?_
    have hgS : inducedMap T A ⁻¹' S = S := by
      ext x
      obtain ⟨d, hd⟩ := exists_iterate_eq_inducedMap T A x
      change inducedMap T A x ∈ S ↔ x ∈ S
      rw [hd, ← mem_preimage, preimage_iterate_eq_of_preimage_eq hTS d]
    rcases hgPre.measure_self_or_compl_eq_zero
        (hSm.mono_ac (Measure.absolutelyContinuous_of_le Measure.restrict_le_self))
        (by rw [hgS]) with hS0 | hSc0
    · have hμS : μ S = 0 :=
        measure_eq_zero_of_preimage_eq_of_restrict_null hC.toQuasiMeasurePreserving hA hsweep hTS
          hS0
      exact Filter.eventuallyEmptyOrUniv_iff.mpr (Or.inr (compl_mem_ae_iff.mpr hμS))
    · have hTSc : T ⁻¹' Sᶜ = Sᶜ := by rw [preimage_compl, hTS]
      have hμSc : μ Sᶜ = 0 :=
        measure_eq_zero_of_preimage_eq_of_restrict_null hC.toQuasiMeasurePreserving hA hsweep hTSc
          hSc0
      exact Filter.eventuallyEmptyOrUniv_iff.mpr (Or.inl (mem_ae_iff.mpr hμSc))

/-- **Kakutani Induced Quasi-Ergodicity Equivalence.** Let `T` be conservative with respect to `μ`,
and let `A` be a measurable set whose backward orbit sweep has `μ`-null complement. Then `T` is
quasi-ergodic on `(X, μ)` if and only if `inducedMap T A` is quasi-ergodic on `(X, μ.restrict A)`.
-/
theorem Conservative.quasiErgodic_iff_inducedMap_restrict {T : X → X} {A : Set X} {μ : Measure X}
    (hC : Conservative T μ) (hA : MeasurableSet A) (hsweep : μ (Set.univ \ orbitSweep T A) = 0) :
    QuasiErgodic T μ ↔ QuasiErgodic (inducedMap T A) (μ.restrict A) := by
  have hg_qmp : QuasiMeasurePreserving (inducedMap T A) (μ.restrict A) (μ.restrict A) :=
    QuasiMeasurePreserving.inducedMap_restrict hC.toQuasiMeasurePreserving hA
  exact ⟨fun hQE ↦
    { toQuasiMeasurePreserving := hg_qmp
      toPreErgodic :=
        (Conservative.preErgodic_iff_inducedMap_restrict hC hA hsweep).mp hQE.toPreErgodic },
    fun hgQE ↦
    { toQuasiMeasurePreserving := hC.toQuasiMeasurePreserving
      toPreErgodic :=
        (Conservative.preErgodic_iff_inducedMap_restrict hC hA hsweep).mpr hgQE.toPreErgodic }⟩

/-- Pre-ergodicity equivalence between a conservative system `(X, μ, T)` and its induced system on
a sweep-out set `A`. -/
theorem Conservative.preErgodic_iff_inducedMap_restrict_of_isSweepOutSet {T : X → X} {A : Set X}
    {μ : Measure X} (hC : Conservative T μ) (hA : IsSweepOutSet T A μ) :
    PreErgodic T μ ↔ PreErgodic (inducedMap T A) (μ.restrict A) :=
  Conservative.preErgodic_iff_inducedMap_restrict hC hA.measurableSet
    hA.measure_compl_orbitSweep_eq_zero

/-- Quasi-ergodicity equivalence between a conservative system `(X, μ, T)` and its induced system
on a sweep-out set `A`. -/
theorem Conservative.quasiErgodic_iff_inducedMap_restrict_of_isSweepOutSet {T : X → X} {A : Set X}
    {μ : Measure X} (hC : Conservative T μ) (hA : IsSweepOutSet T A μ) :
    QuasiErgodic T μ ↔ QuasiErgodic (inducedMap T A) (μ.restrict A) :=
  Conservative.quasiErgodic_iff_inducedMap_restrict hC hA.measurableSet
    hA.measure_compl_orbitSweep_eq_zero

/-- **Kakutani Induced Ergodicity Equivalence on Sweep-Out Sets.** For any measure-preserving
transformation `T` of `(X, μ)` and any sweep-out set `A`, `T` is ergodic on `(X, μ)` if and only
if `inducedMap T A` is ergodic on `(X, μ.restrict A)`. -/
theorem MeasurePreserving.ergodic_iff_inducedMap_restrict_of_isSweepOutSet {T : X → X} {A : Set X}
    {μ : Measure X} (hT : MeasurePreserving T μ μ) (hA : IsSweepOutSet T A μ) :
    Ergodic T μ ↔ Ergodic (inducedMap T A) (μ.restrict A) := by
  have hC : Conservative T μ := MeasurePreserving.conservative_of_isSweepOutSet hT hA
  have hg_mp : MeasurePreserving (inducedMap T A) (μ.restrict A) (μ.restrict A) :=
    MeasurePreserving.inducedMap_restrict_of_isSweepOutSet hT hA
  exact ⟨fun hE ↦
    { toMeasurePreserving := hg_mp
      toPreErgodic :=
        (Conservative.preErgodic_iff_inducedMap_restrict_of_isSweepOutSet hC hA).mp
          hE.toPreErgodic },
    fun hgE ↦
    { toMeasurePreserving := hT
      toPreErgodic :=
        (Conservative.preErgodic_iff_inducedMap_restrict_of_isSweepOutSet hC hA).mpr
          hgE.toPreErgodic }⟩

/-- For any conservative quasi-ergodic transformation `T` and any measurable set `A`, the induced
transformation `inducedMap T A` is quasi-ergodic on `μ.restrict A`. -/
theorem Conservative.quasiErgodic_inducedMap_restrict {T : X → X} {A : Set X} {μ : Measure X}
    (hC : Conservative T μ) (hQE : QuasiErgodic T μ) (hA : MeasurableSet A) :
    QuasiErgodic (inducedMap T A) (μ.restrict A) := by
  by_cases hA0 : μ A = 0
  · rw [Measure.restrict_eq_zero.mpr hA0]
    exact QuasiErgodic.zero_measure
  · exact (Conservative.quasiErgodic_iff_inducedMap_restrict hC hA
      (Conservative.measure_compl_orbitSweep_eq_zero_of_quasiErgodic hC hQE hA
        (pos_iff_ne_zero.mpr hA0))).mp hQE

/-- For any conservative ergodic transformation `T` and any measurable set `A` of finite measure
`μ A < ⊤`, the induced transformation `inducedMap T A` is ergodic on `μ.restrict A`. -/
theorem Conservative.ergodic_inducedMap_restrict {T : X → X} {A : Set X} {μ : Measure X}
    (hC : Conservative T μ) (hE : Ergodic T μ) (hA : MeasurableSet A) (hAfin : μ A < ⊤) :
    Ergodic (inducedMap T A) (μ.restrict A) := by
  by_cases hA0 : μ A = 0
  · rw [Measure.restrict_eq_zero.mpr hA0]
    exact Ergodic.zero_measure (measurable_inducedMap hE.measurable hA)
  · exact (MeasurePreserving.ergodic_iff_inducedMap_restrict_of_isSweepOutSet hE.toMeasurePreserving
      (Conservative.isSweepOutSet_of_ergodic hC hE hA (pos_iff_ne_zero.mpr hA0) hAfin)).mp hE

end ErgodicityEquivalence

section BenchmarksAndSharpness

/-- Under `Bool.not`, the backward orbit sweep of `{false}` covers `Bool`. -/
theorem orbitSweep_not_singleton_false :
    orbitSweep Bool.not ({false} : Set Bool) = Set.univ := by
  ext b
  simp only [mem_orbitSweep_iff, mem_singleton_iff, mem_univ, iff_true]
  cases b with
  | false => exact ⟨0, rfl⟩
  | true => exact ⟨1, rfl⟩

/-- The singleton `{false}` is a sweep-out set for `Bool.not` with respect to
`uniformBoolMeasure`. -/
theorem isSweepOutSet_not_singleton_false :
    IsSweepOutSet Bool.not ({false} : Set Bool) uniformBoolMeasure := by
  refine ⟨MeasurableSet.singleton false, ?_, ?_⟩
  · rw [uniformBoolMeasure_singleton]
    exact ENNReal.inv_lt_top.mpr (by norm_num)
  · rw [orbitSweep_not_singleton_false, Set.sdiff_self, measure_empty]

/-- The Kakutani induced transformation of `Bool.not` on `{false}` is ergodic with respect to
`uniformBoolMeasure.restrict {false}`. -/
theorem ergodic_inducedMap_not_singleton_false :
    Ergodic (inducedMap Bool.not ({false} : Set Bool))
      (uniformBoolMeasure.restrict ({false} : Set Bool)) :=
  (MeasurePreserving.ergodic_iff_inducedMap_restrict_of_isSweepOutSet
    measurePreserving_not_uniformBoolMeasure isSweepOutSet_not_singleton_false).mp
      ergodic_not_uniformBoolMeasure

private lemma iterate_add_one_int_apply (n : ℕ) (x : ℤ) :
    ((· + 1 : ℤ → ℤ)^[n]) x = x + (n : ℤ) := by
  induction n generalizing x with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih]
    omega

/-- Although `(· + 1)` on `(ℤ, Measure.count)` is ergodic and `{0}` has finite nonzero measure,
`{0}` is not a sweep-out set because positive integers never visit `{0}`. -/
theorem not_isSweepOutSet_add_one_singleton_zero_int_count :
    ¬ IsSweepOutSet (· + 1 : ℤ → ℤ) ({0} : Set ℤ) Measure.count := by
  intro h
  have h1 : (1 : ℤ) ∈ Set.univ \ orbitSweep (· + 1 : ℤ → ℤ) ({0} : Set ℤ) := by
    refine ⟨mem_univ 1, ?_⟩
    rw [mem_orbitSweep_iff]
    rintro ⟨k, hk⟩
    rw [iterate_add_one_int_apply, mem_singleton_iff] at hk
    omega
  exact Measure.count_ne_zero ⟨1, h1⟩ h.measure_compl_orbitSweep_eq_zero

/-- The predecessor map `Nat.pred : ℕ → ℕ` (`0 ↦ 0`, `n + 1 ↦ n`) is nonsingular with respect to
counting measure on `ℕ`. -/
theorem isNonsingular_pred_nat_count : IsNonsingular Nat.pred (Measure.count : Measure ℕ) := by
  rw [isNonsingular_iff]
  refine ⟨measurable_of_countable Nat.pred, fun s _ ↦ ?_⟩
  simp only [Measure.count_eq_zero_iff]
  refine ⟨fun hpre ↦ ?_, fun h ↦ by rw [h]; rfl⟩
  ext n
  simp only [mem_empty_iff_false, iff_false]
  intro hn
  have hsucc : n + 1 ∈ Nat.pred ⁻¹' s := hn
  rw [hpre] at hsucc
  exact hsucc

private lemma iterate_pred_self (n : ℕ) : Nat.pred^[n] n = 0 := by
  induction n with
  | zero => rfl
  | succ _ ih => exact (Function.iterate_succ_apply _ _ _).trans ih

private lemma iterate_pred_zero (k : ℕ) : Nat.pred^[k] 0 = 0 := by
  induction k with
  | zero => rfl
  | succ _ ih => exact (Function.iterate_succ_apply _ _ _).trans ih

/-- Under `Nat.pred`, the backward orbit sweep of `{0}` is all of `ℕ`. -/
theorem orbitSweep_pred_singleton_zero :
    orbitSweep Nat.pred ({0} : Set ℕ) = Set.univ := by
  ext n
  simp only [mem_orbitSweep_iff, mem_singleton_iff, mem_univ, iff_true]
  exact ⟨n, iterate_pred_self n⟩

/-- The singleton `{0}` is a sweep-out set for `Nat.pred` with respect to `Measure.count` on `ℕ`.
-/
theorem isSweepOutSet_pred_singleton_zero_nat_count :
    IsSweepOutSet Nat.pred ({0} : Set ℕ) (Measure.count : Measure ℕ) := by
  refine ⟨MeasurableSet.singleton 0, ?_, ?_⟩
  · rw [Measure.count_singleton]
    exact ENNReal.one_lt_top
  · rw [orbitSweep_pred_singleton_zero, Set.sdiff_self, measure_empty]

/-- The Kakutani induced transformation of `Nat.pred` on `{0}` is conservative with respect to
`Measure.count.restrict {0}`. -/
theorem conservative_inducedMap_pred_singleton_zero_nat_count :
    Conservative (inducedMap Nat.pred ({0} : Set ℕ))
      ((Measure.count : Measure ℕ).restrict ({0} : Set ℕ)) := by
  have hqmp :
      QuasiMeasurePreserving (inducedMap Nat.pred ({0} : Set ℕ))
        ((Measure.count : Measure ℕ).restrict ({0} : Set ℕ))
        ((Measure.count : Measure ℕ).restrict ({0} : Set ℕ)) :=
    QuasiMeasurePreserving.inducedMap_restrict
      isNonsingular_pred_nat_count.quasiMeasurePreserving (MeasurableSet.singleton 0)
  refine ⟨hqmp, fun s hsm hs0 ↦ ?_⟩
  have h0s : (0 : ℕ) ∈ s := by
    by_contra h0
    apply hs0
    rw [Measure.restrict_apply hsm]
    have hempty : s ∩ ({0} : Set ℕ) = ∅ := by
      ext x
      simp only [mem_inter_iff, mem_singleton_iff, mem_empty_iff_false, iff_false]
      rintro ⟨hxs, rfl⟩
      exact h0 hxs
    rw [hempty, measure_empty]
  have hφ0 : firstReturnTime Nat.pred ({0} : Set ℕ) 0 = ((1 : ℕ) : ℕ∞) :=
    firstReturnTime_eq_nat_iff.mpr ⟨le_rfl, rfl, fun _ hm1 hm1' ↦ by omega⟩
  refine ⟨0, h0s, 1, one_ne_zero, ?_⟩
  rw [Function.iterate_one, inducedMap_of_firstReturnTime_eq_nat hφ0]
  exact h0s

/-- The singleton `{1}` is a wandering set for `Nat.pred` on `ℕ`. -/
theorem isWanderingSet_singleton_one_pred_nat :
    IsWanderingSet Nat.pred ({1} : Set ℕ) := by
  rw [isWanderingSet_iff_forall_iterate_notMem]
  rintro x hx n hn
  rw [mem_singleton_iff] at hx ⊢
  subst hx
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Function.iterate_succ_apply]
  change Nat.pred^[k] 0 ≠ 1
  rw [iterate_pred_zero]
  decide

/-- `Nat.pred` is not conservative with respect to counting measure on `ℕ`, despite being
nonsingular and admitting the sweep-out set `{0}` with conservative induced map. -/
theorem not_conservative_pred_nat_count :
    ¬ Conservative Nat.pred (Measure.count : Measure ℕ) := by
  intro hC
  have h0 : (Measure.count : Measure ℕ) ({1} : Set ℕ) = 0 :=
    hC.measure_eq_zero_of_isWanderingSet (MeasurableSet.singleton 1)
      isWanderingSet_singleton_one_pred_nat
  rw [Measure.count_singleton] at h0
  exact one_ne_zero h0

/-- Existence of a nontrivial measure-preserving ergodic system admitting a proper sweep-out set of
strictly positive measure. -/
theorem exists_nontrivial_isSweepOutSet_ergodic :
    ∃ (X : Type) (_ : MeasurableSpace X) (μ : Measure X) (T : X → X) (A : Set X),
      Nontrivial X ∧ MeasurePreserving T μ μ ∧ Ergodic T μ ∧ IsSweepOutSet T A μ ∧
        0 < μ A ∧ A ≠ Set.univ := by
  refine ⟨Bool, inferInstance, uniformBoolMeasure, Bool.not, {false}, inferInstance,
    measurePreserving_not_uniformBoolMeasure, ergodic_not_uniformBoolMeasure,
    isSweepOutSet_not_singleton_false, ?_, ?_⟩
  · rw [uniformBoolMeasure_singleton]
    exact ENNReal.inv_pos.mpr (by norm_num)
  · intro huniv
    have htrue : true ∈ ({false} : Set Bool) := huniv ▸ mem_univ true
    simp at htrue

/-- **Sharpness of Measure-Preservation in Conservativity from Sweep-Out Sets.** There exists a
nontrivial `σ`-finite infinite-measure nonsingular dynamical system `(X, μ, T)` admitting a
sweep-out set `A` whose Kakutani induced map is conservative on `μ.restrict A`, yet `T` itself is
not conservative on `(X, μ)`. -/
theorem exists_isNonsingular_isSweepOutSet_not_conservative :
    ∃ (X : Type) (_ : MeasurableSpace X) (μ : Measure X) (T : X → X) (A : Set X),
      Nontrivial X ∧ SigmaFinite μ ∧ μ Set.univ = ⊤ ∧ IsNonsingular T μ ∧
        IsSweepOutSet T A μ ∧ Conservative (inducedMap T A) (μ.restrict A) ∧
        ¬ Conservative T μ := by
  refine ⟨ℕ, inferInstance, Measure.count, Nat.pred, {0}, inferInstance, inferInstance,
    by simp [Measure.count_univ], isNonsingular_pred_nat_count,
    isSweepOutSet_pred_singleton_zero_nat_count,
    conservative_inducedMap_pred_singleton_zero_nat_count, not_conservative_pred_nat_count⟩

end BenchmarksAndSharpness

end PaperLib.MeasureTheory
