module

public import TauCeti.Probability.Exchangeability.PathSpace.Law.Basic
public import TauCeti.Probability.Exchangeability.PathSpace.Law.Extreme
public import TauCeti.Probability.Exchangeability.PathSpace.Law.Convex
public import TauCeti.Probability.Process.PathLaw.Mixture
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

import TauCeti.Probability.DeFinetti.Correspondence
import TauCeti.Probability.DeFinetti.Barycenter
import TauCeti.Probability.Process.PathLaw.Basic
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Convex
import Mathlib.Analysis.Convex.Extreme
import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.Measure.Dirac.Def
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProductMeasure
import Mathlib.Basic.ENNReal.Inv
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Exchangeable Extreme Laws, Convex Mixtures, and Characteristic Functions

This module bridges the convex-geometric and Fourier-analytic characterizations of exchangeable
probability measures on path space `ℕ → α` within standard Lean axioms.

## Main results

* `mem_exchangeableProbabilityMeasures_infinitePi_const`,
  `exchangeableProbabilityMeasures_convexMix`, `exchangeableProbabilityMeasures_finsetSum_smul`,
  and `not_mem_extremePoints_exchangeable_convexMix_of_ne`: closure of
  `exchangeableProbabilityMeasures α` under binary, bundled, and finite convex mixtures, and
  non-extremality of nontrivial mixtures.
* `exchangeable_extreme_iid_permInvariant_iff`, `exchangeable_extreme_eq_deFinettiDirac_iff`,
  and `mem_extremePoints_exchangeable_iff_charFun_eq_prod`: characterizations of
  `extremePoints ℝ≥0∞ (exchangeableProbabilityMeasures α)` via i.i.d. infinite product laws,
  Dirac de Finetti barycenters, and coordinatewise factorization of finite-marginal characteristic
  functions.
* `exchangeableLaw_charFun_prefixProj_perm`, `exchangeable_extreme_charFun_prefixProj_eq_prod`,
  `exchangeable_extreme_charFunDual_prefixProj_eq_prod`, and
  `exchangeable_extreme_integral_prefixProj_prod_eq_prod`: permutation invariance and extreme-point
  product factorization for finite-marginal laws, characteristic functions, and expectations.

## References

* E. Hewitt and L. J. Savage, *Symmetric Measures on Cartesian Products*, Trans. Amer. Math. Soc.
  80 (1955), 470–501, DOI `10.1090/s0002-9947-1955-0076206-8`.
* O. Kallenberg, *Probabilistic Symmetries and Invariance Principles*, Springer, 2005,
  DOI `10.1007/0-387-28861-9`.
* O. Kallenberg, *Foundations of Modern Probability*, 3rd ed., Springer, 2021,
  DOI `10.1007/978-3-030-61871-1`.
* K. R. Parthasarathy, *Introduction to Probability and Measure*, Springer, 1977,
  DOI `10.1007/978-1-349-03365-2`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory TauCeti.Probability Set Filter

open scoped ENNReal

namespace PaperLib.Probability.CharacteristicFunction

section ConvexAndExtreme

variable {α : Type*} [MeasurableSpace α]

/-- Every i.i.d. infinite product law belongs to `exchangeableProbabilityMeasures α`. -/
theorem mem_exchangeableProbabilityMeasures_infinitePi_const
    (P : ProbabilityMeasure α) :
    (Measure.infinitePi fun _ : ℕ ↦ (P : Measure α)) ∈
      exchangeableProbabilityMeasures α :=
  extremePoints_subset (infinitePi_mem_extremePoints_exchangeable P)

/-- The set `exchangeableProbabilityMeasures α` is closed under binary `ℝ≥0∞`-convex
mixtures. -/
theorem exchangeableProbabilityMeasures_convexMix
    {ρ₁ ρ₂ : Measure (ℕ → α)}
    (h₁ : ρ₁ ∈ exchangeableProbabilityMeasures α)
    (h₂ : ρ₂ ∈ exchangeableProbabilityMeasures α)
    {a b : ℝ≥0∞} (hab : a + b = 1) :
    a • ρ₁ + b • ρ₂ ∈ exchangeableProbabilityMeasures α := by
  have hx₁ := (mem_exchangeableProbabilityMeasures_iff.1 h₁).1
  have hp₁ := (mem_exchangeableProbabilityMeasures_iff.1 h₁).2
  have hx₂ := (mem_exchangeableProbabilityMeasures_iff.1 h₂).1
  have hp₂ := (mem_exchangeableProbabilityMeasures_iff.1 h₂).2
  have : IsProbabilityMeasure ρ₁ := hp₁
  have : IsProbabilityMeasure ρ₂ := hp₂
  exact mem_exchangeableProbabilityMeasures_iff.2
    ⟨hx₁.smul_add_smul hx₂ a b,
      TauCeti.MeasureTheory.isProbabilityMeasure_smul_add_smul hab ρ₁ ρ₂⟩

/-- The underlying measure of a bundled `exchangeableLawConvexComb` belongs to
`exchangeableProbabilityMeasures α`. -/
theorem exchangeableProbabilityMeasures_convexComb_mem
    {a b : ℝ≥0∞} (hab : a + b = 1)
    (ρ₁ ρ₂ : {ρ : ProbabilityMeasure (ℕ → α) //
      ExchangeableLaw (ρ : Measure (ℕ → α))}) :
    ((exchangeableLawConvexComb hab ρ₁ ρ₂ : ProbabilityMeasure (ℕ → α)) :
      Measure (ℕ → α)) ∈ exchangeableProbabilityMeasures α := by
  rw [toMeasure_exchangeableLawConvexComb]
  exact exchangeableProbabilityMeasures_convexMix
    (mem_exchangeableProbabilityMeasures_iff.2 ⟨ρ₁.2, inferInstance⟩)
    (mem_exchangeableProbabilityMeasures_iff.2 ⟨ρ₂.2, inferInstance⟩)
    hab

/-- A bundled `ProbabilityMeasure.convexComb` of two exchangeable probability measures remains
in `exchangeableProbabilityMeasures α`. -/
theorem exchangeableProbabilityMeasures_probConvexComb_mem
    {a b : ℝ≥0∞} (hab : a + b = 1)
    {P₁ P₂ : ProbabilityMeasure (ℕ → α)}
    (h₁ : (P₁ : Measure (ℕ → α)) ∈ exchangeableProbabilityMeasures α)
    (h₂ : (P₂ : Measure (ℕ → α)) ∈ exchangeableProbabilityMeasures α) :
    (ProbabilityMeasure.convexComb hab P₁ P₂ : Measure (ℕ → α)) ∈
      exchangeableProbabilityMeasures α := by
  rw [ProbabilityMeasure.toMeasure_convexComb]
  exact exchangeableProbabilityMeasures_convexMix h₁ h₂ hab

private lemma exchangeableLaw_finsetSum_smul {ι : Type*}
    (s : Finset ι) (w : ι → ℝ≥0∞) (ρ : ι → Measure (ℕ → α))
    (hρ : ∀ i ∈ s, ExchangeableLaw (ρ i)) :
    ExchangeableLaw (∑ i ∈ s, w i • ρ i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ExchangeableLaw.intro fun π ↦ by simp
  | insert a s has ih =>
    rw [Finset.sum_insert has]
    have ha : ExchangeableLaw (ρ a) := hρ a (Finset.mem_insert_self a s)
    have hs : ExchangeableLaw (∑ i ∈ s, w i • ρ i) :=
      ih fun i hi ↦ hρ i (Finset.mem_insert_of_mem hi)
    simpa [one_smul] using ha.smul_add_smul hs (w a) 1

private lemma finsetSum_smul_univ {ι : Type*}
    (s : Finset ι) (w : ι → ℝ≥0∞) (ρ : ι → Measure (ℕ → α))
    (hρ : ∀ i ∈ s, IsProbabilityMeasure (ρ i)) :
    (∑ i ∈ s, w i • ρ i) Set.univ = ∑ i ∈ s, w i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.sum_insert has, Finset.sum_insert has, add_apply,
      smul_apply, smul_eq_mul,
      (hρ a (Finset.mem_insert_self a s)).measure_univ, mul_one,
      ih fun i hi ↦ hρ i (Finset.mem_insert_of_mem hi)]

/-- Any finite convex mixture of exchangeable probability measures is an exchangeable
probability measure. -/
theorem exchangeableProbabilityMeasures_finsetSum_smul {ι : Type*}
    (s : Finset ι) (w : ι → ℝ≥0∞) (ρ : ι → Measure (ℕ → α))
    (hρ : ∀ i ∈ s, ρ i ∈ exchangeableProbabilityMeasures α)
    (hw : ∑ i ∈ s, w i = 1) :
    (∑ i ∈ s, w i • ρ i) ∈ exchangeableProbabilityMeasures α := by
  have hex : ExchangeableLaw (∑ i ∈ s, w i • ρ i) :=
    exchangeableLaw_finsetSum_smul s w ρ fun i hi ↦
      (mem_exchangeableProbabilityMeasures_iff.1 (hρ i hi)).1
  have huniv : (∑ i ∈ s, w i • ρ i) Set.univ = 1 := by
    rw [finsetSum_smul_univ s w ρ fun i hi ↦
      (mem_exchangeableProbabilityMeasures_iff.1 (hρ i hi)).2]
    exact hw
  exact mem_exchangeableProbabilityMeasures_iff.2 ⟨hex, ⟨huniv⟩⟩

/-- Any strict convex combination of two distinct exchangeable probability measures fails to be
an extreme point of `exchangeableProbabilityMeasures α`. -/
theorem not_mem_extremePoints_exchangeable_convexMix_of_ne
    {ρ₁ ρ₂ : Measure (ℕ → α)}
    (h₁ : ρ₁ ∈ exchangeableProbabilityMeasures α)
    (h₂ : ρ₂ ∈ exchangeableProbabilityMeasures α)
    (hne : ρ₁ ≠ ρ₂) {a b : ℝ≥0∞} (ha : 0 < a) (hb : 0 < b)
    (hab : a + b = 1) :
    a • ρ₁ + b • ρ₂ ∉ extremePoints ℝ≥0∞ (exchangeableProbabilityMeasures α) := by
  intro hext
  have hseg : a • ρ₁ + b • ρ₂ ∈ openSegment ℝ≥0∞ ρ₁ ρ₂ := by
    rw [openSegment_eq_image₂]
    exact ⟨(a, b), ⟨ha, hb, hab⟩, rfl⟩
  have hmem := (mem_extremePoints.1 hext).2 ρ₁ h₁ ρ₂ h₂ hseg
  exact hne (hmem.1.trans hmem.2.symm)

/-- Over a standard Borel space, `ρ` is an extreme point of `exchangeableProbabilityMeasures α`
if and only if `ρ` is an i.i.d. product law and invariant under all permutations of `ℕ`. -/
theorem exchangeable_extreme_iid_permInvariant_iff [StandardBorelSpace α]
    {ρ : Measure (ℕ → α)} :
    ρ ∈ extremePoints ℝ≥0∞ (exchangeableProbabilityMeasures α) ↔
      (∃ P : ProbabilityMeasure α,
        ρ = Measure.infinitePi fun _ : ℕ ↦ (P : Measure α)) ∧
        ∀ π : Equiv.Perm ℕ, ρ.map (permReindex (α := α) π) = ρ := by
  constructor
  · intro h
    refine ⟨exchangeable_extreme_iff_iid.1 h, ?_⟩
    exact exchangeableLaw_iff.1 (mem_exchangeableProbabilityMeasures_iff.1 h.1).1
  · rintro ⟨h_iid, _⟩
    exact exchangeable_extreme_iff_iid.2 h_iid

/-- Over a standard Borel space, `ρ` is an extreme point of `exchangeableProbabilityMeasures α`
if and only if `ρ` is the de Finetti barycenter of a Dirac mixing law. -/
theorem exchangeable_extreme_eq_deFinettiDirac_iff [StandardBorelSpace α]
    {ρ : Measure (ℕ → α)} :
    ρ ∈ extremePoints ℝ≥0∞ (exchangeableProbabilityMeasures α) ↔
      ∃ P : ProbabilityMeasure α,
        ρ = Measure.deFinettiBarycenter (Measure.dirac P) := by
  constructor
  · intro h
    have hp : IsProbabilityMeasure ρ :=
      (mem_exchangeableProbabilityMeasures_iff.1 h.1).2
    have hex : ExchangeableLaw ρ :=
      (mem_exchangeableProbabilityMeasures_iff.1 h.1).1
    obtain ⟨π, hπ, -⟩ := hex.existsUnique_mixingLaw
    have hπ_ext :
        Measure.deFinettiBarycenter (π : Measure (ProbabilityMeasure α)) ∈
          extremePoints ℝ≥0∞ (exchangeableProbabilityMeasures α) := by
      rwa [← hπ]
    obtain ⟨P, hP⟩ := deFinettiBarycenter_mem_extremePoints_iff.1 hπ_ext
    exact ⟨P, by rw [hπ, hP]⟩
  · rintro ⟨P, rfl⟩
    exact deFinettiBarycenter_mem_extremePoints_iff.2 ⟨P, rfl⟩

end ConvexAndExtreme

section FiniteMarginals

variable {α : Type*} [MeasurableSpace α]

/-- Pushing forward the `n`-coordinate prefix law of an exchangeable measure by a permutation
of `Fin n` leaves it invariant. -/
theorem exchangeableLaw_map_prefixProj_eq_perm
    {ρ : Measure (ℕ → α)} (hρ : ExchangeableLaw ρ) (n : ℕ)
    (σ : Equiv.Perm (Fin n)) :
    (ρ.map (prefixProj α n)).map (fun y : Fin n → α ↦ fun i : Fin n ↦ y (σ i)) =
      ρ.map (prefixProj α n) := by
  have hperm_meas : Measurable (fun y : Fin n → α ↦ fun i : Fin n ↦ y (σ i)) :=
    measurable_pi_iff.2 fun i ↦ measurable_pi_apply (σ i)
  rw [Measure.map_map hperm_meas (measurable_prefixProj n)]
  have hcomp :
      ((fun y : Fin n → α ↦ fun i : Fin n ↦ y (σ i)) ∘ prefixProj α n) =
        fun x : ℕ → α ↦ fun i : Fin n ↦ x (σ i).val := by
    ext x i
    simp [prefixProj_apply]
  rw [hcomp]
  exact hρ.map_prefixProj_perm n σ

/-- On an extreme exchangeable law over a standard Borel space, the `n`-prefix marginal equals
the `n`-fold product of the initial coordinate marginal. -/
theorem exchangeable_extreme_map_prefixProj_eq_pi [StandardBorelSpace α]
    {ρ : Measure (ℕ → α)}
    (hρ : ρ ∈ extremePoints ℝ≥0∞ (exchangeableProbabilityMeasures α))
    (n : ℕ) :
    ρ.map (prefixProj α n) =
      Measure.pi (fun _ : Fin n ↦ ρ.map (fun x : ℕ → α ↦ x 0)) := by
  obtain ⟨P, rfl⟩ := exchangeable_extreme_iff_iid.1 hρ
  rw [Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ (P : Measure α)) 0]
  have hpref :
      prefixProj α n = fun x : ℕ → α ↦ fun i : Fin n ↦ x i.val := by
    ext x i
    exact prefixProj_apply n x i
  rw [hpref, Measure.map_infinitePi_infinitePi_of_inj Fin.val_injective,
    Measure.infinitePi_eq_pi]

/-- On an extreme exchangeable law over a standard Borel space, any injective `n`-block marginal
equals the `n`-fold product of the initial coordinate marginal. -/
theorem exchangeable_extreme_map_block_eq_pi [StandardBorelSpace α]
    {ρ : Measure (ℕ → α)}
    (hρ : ρ ∈ extremePoints ℝ≥0∞ (exchangeableProbabilityMeasures α))
    {n : ℕ} (k : Fin n → ℕ) (hk : Function.Injective k) :
    ρ.map (fun x : ℕ → α ↦ fun i : Fin n ↦ x (k i)) =
      Measure.pi (fun _ : Fin n ↦ ρ.map (fun x : ℕ → α ↦ x 0)) := by
  have hex : ExchangeableLaw ρ :=
    (mem_exchangeableProbabilityMeasures_iff.1 hρ.1).1
  rw [hex.map_prefixProj_of_injective k hk]
  exact exchangeable_extreme_map_prefixProj_eq_pi hρ n

end FiniteMarginals

section CharacteristicFunctions

/-- Finite-marginal `charFun` of an exchangeable law on `ℕ → E` is invariant under coordinate
permutations of `Fin n`. -/
theorem exchangeableLaw_charFun_prefixProj_perm
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    {ρ : Measure (ℕ → E)} (hρ : ExchangeableLaw ρ) (n : ℕ)
    (σ : Equiv.Perm (Fin n)) (t : PiLp 2 (fun _ : Fin n ↦ E)) :
    charFun (ρ.map (fun x : ℕ → E ↦
        WithLp.toLp 2 (fun i : Fin n ↦ x (σ i).val))) t =
      charFun (ρ.map (fun x : ℕ → E ↦ WithLp.toLp 2 (prefixProj E n x))) t := by
  have hmeas_perm : Measurable (fun x : ℕ → E ↦ fun i : Fin n ↦ x (σ i).val) :=
    measurable_pi_iff.2 fun i ↦ measurable_pi_apply (σ i).val
  have h1 :
      ρ.map (fun x : ℕ → E ↦ WithLp.toLp 2 (fun i : Fin n ↦ x (σ i).val)) =
        (ρ.map (fun x : ℕ → E ↦ fun i : Fin n ↦ x (σ i).val)).map
          (WithLp.toLp 2) :=
    (Measure.map_map (WithLp.measurable_toLp 2 (Fin n → E)) hmeas_perm).symm
  have h2 :
      ρ.map (fun x : ℕ → E ↦ WithLp.toLp 2 (prefixProj E n x)) =
        (ρ.map (prefixProj E n)).map (WithLp.toLp 2) :=
    (Measure.map_map (WithLp.measurable_toLp 2 (Fin n → E)) (measurable_prefixProj n)).symm
  rw [h1, h2, hρ.map_prefixProj_perm n σ]

/-- Finite-marginal `charFun` of an injective `n`-block of an exchangeable law equals the
`n`-prefix `charFun`. -/
theorem exchangeableLaw_charFun_block_eq_prefixProj
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    {ρ : Measure (ℕ → E)} (hρ : ExchangeableLaw ρ) {n : ℕ}
    (k : Fin n → ℕ) (hk : Function.Injective k)
    (t : PiLp 2 (fun _ : Fin n ↦ E)) :
    charFun (ρ.map (fun x : ℕ → E ↦
        WithLp.toLp 2 (fun i : Fin n ↦ x (k i)))) t =
      charFun (ρ.map (fun x : ℕ → E ↦ WithLp.toLp 2 (prefixProj E n x))) t := by
  have hmeas_blk : Measurable (fun x : ℕ → E ↦ fun i : Fin n ↦ x (k i)) :=
    measurable_pi_iff.2 fun i ↦ measurable_pi_apply (k i)
  have h1 :
      ρ.map (fun x : ℕ → E ↦ WithLp.toLp 2 (fun i : Fin n ↦ x (k i))) =
        (ρ.map (fun x : ℕ → E ↦ fun i : Fin n ↦ x (k i))).map (WithLp.toLp 2) :=
    (Measure.map_map (WithLp.measurable_toLp 2 (Fin n → E)) hmeas_blk).symm
  have h2 :
      ρ.map (fun x : ℕ → E ↦ WithLp.toLp 2 (prefixProj E n x)) =
        (ρ.map (prefixProj E n)).map (WithLp.toLp 2) :=
    (Measure.map_map (WithLp.measurable_toLp 2 (Fin n → E)) (measurable_prefixProj n)).symm
  rw [h1, h2, hρ.map_prefixProj_of_injective k hk]

/-- Finite-marginal `charFunDual` of an exchangeable law on `ℕ → E` is invariant under
coordinate permutations of `Fin n`. -/
theorem exchangeableLaw_charFunDual_prefixProj_perm
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    {ρ : Measure (ℕ → E)} (hρ : ExchangeableLaw ρ) (n : ℕ)
    (σ : Equiv.Perm (Fin n)) (L : StrongDual ℝ (Fin n → E)) :
    charFunDual (ρ.map (fun x : ℕ → E ↦ fun i : Fin n ↦ x (σ i).val)) L =
      charFunDual (ρ.map (prefixProj E n)) L := by
  rw [hρ.map_prefixProj_perm n σ]

/-- On an extreme exchangeable law over a standard Borel inner product space, the `n`-prefix
characteristic function factors into the product of the 1D marginal characteristic
functions. -/
theorem exchangeable_extreme_charFun_prefixProj_eq_prod
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [StandardBorelSpace E]
    {ρ : Measure (ℕ → E)}
    (hρ : ρ ∈ extremePoints ℝ≥0∞ (exchangeableProbabilityMeasures E))
    (n : ℕ) (t : PiLp 2 (fun _ : Fin n ↦ E)) :
    charFun (ρ.map (fun x : ℕ → E ↦ WithLp.toLp 2 (prefixProj E n x))) t =
      ∏ i : Fin n, charFun (ρ.map (fun x : ℕ → E ↦ x 0)) (t i) := by
  have hp : IsProbabilityMeasure ρ :=
    (mem_exchangeableProbabilityMeasures_iff.1 hρ.1).2
  have hmap :
      ρ.map (fun x : ℕ → E ↦ WithLp.toLp 2 (prefixProj E n x)) =
        (ρ.map (prefixProj E n)).map (WithLp.toLp 2) :=
    (Measure.map_map (WithLp.measurable_toLp 2 (Fin n → E)) (measurable_prefixProj n)).symm
  rw [hmap, exchangeable_extreme_map_prefixProj_eq_pi hρ n]
  exact charFun_pi t

/-- On an extreme exchangeable law over a standard Borel inner product space, any injective
`n`-block characteristic function factors into the product of 1D marginal characteristic
functions. -/
theorem exchangeable_extreme_charFun_block_eq_prod
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [StandardBorelSpace E]
    {ρ : Measure (ℕ → E)}
    (hρ : ρ ∈ extremePoints ℝ≥0∞ (exchangeableProbabilityMeasures E))
    {n : ℕ} (k : Fin n → ℕ) (hk : Function.Injective k)
    (t : PiLp 2 (fun _ : Fin n ↦ E)) :
    charFun (ρ.map (fun x : ℕ → E ↦
        WithLp.toLp 2 (fun i : Fin n ↦ x (k i)))) t =
      ∏ i : Fin n, charFun (ρ.map (fun x : ℕ → E ↦ x 0)) (t i) := by
  have hex : ExchangeableLaw ρ :=
    (mem_exchangeableProbabilityMeasures_iff.1 hρ.1).1
  rw [exchangeableLaw_charFun_block_eq_prefixProj hex k hk t]
  exact exchangeable_extreme_charFun_prefixProj_eq_prod hρ n t

/-- On an extreme exchangeable law over a standard Borel normed space, the `n`-prefix
`charFunDual` factors into the product of 1D marginal `charFunDual` values. -/
theorem exchangeable_extreme_charFunDual_prefixProj_eq_prod
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [StandardBorelSpace E]
    {ρ : Measure (ℕ → E)}
    (hρ : ρ ∈ extremePoints ℝ≥0∞ (exchangeableProbabilityMeasures E))
    (n : ℕ) (L : StrongDual ℝ (Fin n → E)) :
    charFunDual (ρ.map (prefixProj E n)) L =
      ∏ i : Fin n,
        charFunDual (ρ.map (fun x : ℕ → E ↦ x 0))
          (L.comp (ContinuousLinearMap.single ℝ (fun _ : Fin n ↦ E) i)) := by
  have hp : IsProbabilityMeasure ρ :=
    (mem_exchangeableProbabilityMeasures_iff.1 hρ.1).2
  rw [exchangeable_extreme_map_prefixProj_eq_pi hρ n]
  exact charFunDual_pi L

/-- Full Fourier characterization of extreme exchangeable laws on a Polish inner product space:
a probability measure on `ℕ → E` is an extreme point of `exchangeableProbabilityMeasures E`
if and only if every `n`-prefix characteristic function factors as the `n`-fold product of its
first-coordinate characteristic function. -/
theorem mem_extremePoints_exchangeable_iff_charFun_eq_prod
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E]
    {ρ : Measure (ℕ → E)} [IsProbabilityMeasure ρ] :
    ρ ∈ extremePoints ℝ≥0∞ (exchangeableProbabilityMeasures E) ↔
      ∀ (n : ℕ) (t : PiLp 2 (fun _ : Fin n ↦ E)),
        charFun (ρ.map (fun x : ℕ → E ↦ WithLp.toLp 2 (prefixProj E n x))) t =
          ∏ i : Fin n, charFun (ρ.map (fun x : ℕ → E ↦ x 0)) (t i) := by
  have hsb : StandardBorelSpace E := standardBorel_of_polish
  constructor
  · intro h n t
    exact exchangeable_extreme_charFun_prefixProj_eq_prod h n t
  · intro hcf
    let μ₀ : Measure E := ρ.map (fun x : ℕ → E ↦ x 0)
    have hμ₀_prob : IsProbabilityMeasure μ₀ :=
      (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply 0).aemeasurable).2 inferInstance
    let P : ProbabilityMeasure E := ⟨μ₀, hμ₀_prob⟩
    have hpi : ∀ n : ℕ, ρ.map (prefixProj E n) = Measure.pi (fun _ : Fin n ↦ μ₀) := by
      intro n
      have hmap_lp :
          (ρ.map (prefixProj E n)).map (WithLp.toLp 2) =
            ρ.map (fun x : ℕ → E ↦ WithLp.toLp 2 (prefixProj E n x)) :=
        Measure.map_map (WithLp.measurable_toLp 2 (Fin n → E)) (measurable_prefixProj n)
      have : IsProbabilityMeasure (ρ.map (prefixProj E n)) :=
        (Measure.isProbabilityMeasure_map_iff
          (measurable_prefixProj (α := E) n).aemeasurable).2 inferInstance
      exact (charFun_eq_pi_iff (μ := fun _ : Fin n ↦ μ₀)
        (ν := ρ.map (prefixProj E n))).1 fun t ↦ by
        rw [hmap_lp]
        exact hcf n t
    have heq : ρ = Measure.infinitePi (fun _ : ℕ ↦ (P : Measure E)) := by
      refine Measure.eq_infinitePi (fun _ : ℕ ↦ (P : Measure E)) fun s t ht ↦ ?_
      let N : ℕ := s.sup id + 1
      let s' : Finset (Fin N) := Finset.univ.filter fun j : Fin N ↦ (j : ℕ) ∈ s
      have hs'_pre :
          (prefixProj E N) ⁻¹' ((s' : Set (Fin N)).pi (fun j ↦ t j.val)) =
            Set.pi s t := by
        ext x
        simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, s', Finset.mem_filter,
          Finset.mem_univ, true_and, prefixProj_apply]
        constructor
        · intro h i hi
          have hiN : i < N := Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
          exact h ⟨i, hiN⟩ hi
        · intro h j hj
          exact h j.val hj
      have hmeas_rect :
          MeasurableSet ((s' : Set (Fin N)).pi (fun j : Fin N ↦ t j.val)) :=
        MeasurableSet.pi (Finset.countable_toSet s') fun j _ ↦ ht j.val
      rw [← hs'_pre, ← Measure.map_apply (measurable_prefixProj N) hmeas_rect, hpi N,
        Measure.pi_pi_finset (fun _ : Fin N ↦ μ₀) (fun j : Fin N ↦ t j.val) s']
      refine Finset.prod_bij (fun (j : Fin N) _ ↦ (j : ℕ))
        (fun j hj ↦ (Finset.mem_filter.1 hj).2)
        (fun _ _ _ _ h ↦ Fin.ext h)
        (fun i hi ↦ ?_)
        (fun _ _ ↦ rfl)
      have hiN : i < N := Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
      exact ⟨⟨i, hiN⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩, rfl⟩
    rw [heq]
    exact infinitePi_mem_extremePoints_exchangeable P

end CharacteristicFunctions

section ProductExpectations

/-- Expectation of any function of the first `n` coordinates under an exchangeable law is
invariant under coordinate permutations of `Fin n`. -/
theorem exchangeableLaw_integral_prefixProj_perm
    {α F : Type*} [MeasurableSpace α] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ρ : Measure (ℕ → α)} (hρ : ExchangeableLaw ρ) (n : ℕ)
    (σ : Equiv.Perm (Fin n)) {g : (Fin n → α) → F}
    (hg : AEStronglyMeasurable g (ρ.map (prefixProj α n))) :
    ∫ x : ℕ → α, g (fun i : Fin n ↦ x (σ i).val) ∂ρ =
      ∫ x : ℕ → α, g (prefixProj α n x) ∂ρ := by
  have hmeas_perm : Measurable (fun x : ℕ → α ↦ fun i : Fin n ↦ x (σ i).val) :=
    measurable_pi_iff.2 fun i ↦ measurable_pi_apply (σ i).val
  have hg_perm :
      AEStronglyMeasurable g
        (ρ.map (fun x : ℕ → α ↦ fun i : Fin n ↦ x (σ i).val)) := by
    rwa [hρ.map_prefixProj_perm n σ]
  rw [← integral_map hmeas_perm.aemeasurable hg_perm, hρ.map_prefixProj_perm n σ,
    integral_map (measurable_prefixProj n).aemeasurable hg]

/-- On an extreme exchangeable law over a standard Borel space, the expectation of a product
of coordinate functions under `ρ.map (prefixProj α n)` factors into the product of 1D
marginal expectations. -/
theorem exchangeable_extreme_integral_fin_prod_eq_prod
    {α 𝕜 : Type*} [MeasurableSpace α] [StandardBorelSpace α] [RCLike 𝕜]
    {ρ : Measure (ℕ → α)}
    (hρ : ρ ∈ extremePoints ℝ≥0∞ (exchangeableProbabilityMeasures α))
    {n : ℕ} (f : Fin n → α → 𝕜) :
    ∫ y : Fin n → α, (∏ i : Fin n, f i (y i)) ∂(ρ.map (prefixProj α n)) =
      ∏ i : Fin n, ∫ x : α, f i x ∂(ρ.map (fun z : ℕ → α ↦ z 0)) := by
  have hp : IsProbabilityMeasure ρ :=
    (mem_exchangeableProbabilityMeasures_iff.1 hρ.1).2
  rw [exchangeable_extreme_map_prefixProj_eq_pi hρ n]
  exact integral_fin_nat_prod_eq_prod f

/-- On an extreme exchangeable law over a standard Borel space, the path-space expectation of
a product of the first `n` coordinate functions factors into the product of 1D marginal
expectations. -/
theorem exchangeable_extreme_integral_prefixProj_prod_eq_prod
    {α 𝕜 : Type*} [MeasurableSpace α] [StandardBorelSpace α] [RCLike 𝕜]
    {ρ : Measure (ℕ → α)}
    (hρ : ρ ∈ extremePoints ℝ≥0∞ (exchangeableProbabilityMeasures α))
    {n : ℕ} (f : Fin n → α → 𝕜)
    (hf : ∀ i : Fin n, AEStronglyMeasurable (f i) (ρ.map (fun z : ℕ → α ↦ z 0))) :
    ∫ x : ℕ → α, (∏ i : Fin n, f i (prefixProj α n x i)) ∂ρ =
      ∏ i : Fin n, ∫ y : α, f i y ∂(ρ.map (fun z : ℕ → α ↦ z 0)) := by
  have hp : IsProbabilityMeasure ρ :=
    (mem_exchangeableProbabilityMeasures_iff.1 hρ.1).2
  have hpi := exchangeable_extreme_map_prefixProj_eq_pi hρ n
  have hcoord_meas : ∀ i : Fin n,
      AEStronglyMeasurable (fun y : Fin n → α ↦ f i (y i))
        (ρ.map (prefixProj α n)) := by
    intro i
    rw [hpi]
    exact (hf i).comp_quasiMeasurePreserving
      (measurePreserving_eval (fun _ : Fin n ↦ ρ.map (fun z : ℕ →
        α ↦ z 0)) i).quasiMeasurePreserving
  have hprod_meas :
      AEStronglyMeasurable (fun y : Fin n → α ↦ ∏ i : Fin n, f i (y i))
        (ρ.map (prefixProj α n)) :=
    Finset.aestronglyMeasurable_fun_prod Finset.univ fun i _ ↦ hcoord_meas i
  rw [← integral_map (measurable_prefixProj n).aemeasurable hprod_meas]
  exact exchangeable_extreme_integral_fin_prod_eq_prod hρ f

end ProductExpectations

section Witness

private lemma charFun_smul_add_smul_real
    {μ₁ μ₂ : Measure ℝ} [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    {a b : ℝ≥0∞} (ha : a ≠ ⊤) (hb : b ≠ ⊤) (t : ℝ) :
    charFun (a • μ₁ + b • μ₂) t =
      a.toReal • charFun μ₁ t + b.toReal • charFun μ₂ t := by
  have hi₁ : Integrable (BoundedContinuousFunction.innerProbChar t) (a • μ₁) :=
    ((BoundedContinuousFunction.innerProbChar t).integrable (μ := μ₁)).smul_measure ha
  have hi₂ : Integrable (BoundedContinuousFunction.innerProbChar t) (b • μ₂) :=
    ((BoundedContinuousFunction.innerProbChar t).integrable (μ := μ₂)).smul_measure hb
  simp_rw [charFun_eq_integral_innerProbChar]
  rw [integral_add_measure hi₁ hi₂, integral_smul_measure, integral_smul_measure]

private lemma charFun_smul_add_smul_piLp
    {n : ℕ} {μ₁ μ₂ : Measure (PiLp 2 (fun _ : Fin n ↦ ℝ))}
    [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    {a b : ℝ≥0∞} (ha : a ≠ ⊤) (hb : b ≠ ⊤)
    (t : PiLp 2 (fun _ : Fin n ↦ ℝ)) :
    charFun (a • μ₁ + b • μ₂) t =
      a.toReal • charFun μ₁ t + b.toReal • charFun μ₂ t := by
  have hi₁ : Integrable (BoundedContinuousFunction.innerProbChar t) (a • μ₁) :=
    ((BoundedContinuousFunction.innerProbChar t).integrable (μ := μ₁)).smul_measure ha
  have hi₂ : Integrable (BoundedContinuousFunction.innerProbChar t) (b • μ₂) :=
    ((BoundedContinuousFunction.innerProbChar t).integrable (μ := μ₂)).smul_measure hb
  simp_rw [charFun_eq_integral_innerProbChar]
  rw [integral_add_measure hi₁ hi₂, integral_smul_measure, integral_smul_measure]

/-- Concrete non-degenerate witness on `ℕ → ℝ`: the equal mixture `ρ` of two distinct
non-Dirac Bernoulli i.i.d. laws `P₀ = (2/3) δ₀ + (1/3) δ₁` and `P₁ = (1/3) δ₀ + (2/3) δ₁`
is an exchangeable probability measure that is not an extreme point and fails two-coordinate
`charFun` factorization at `(π, π)`. -/
private theorem nonExtreme_convexMix_charFun_witness :
    ∃ (P₀ P₁ : ProbabilityMeasure ℝ) (ρ : Measure (ℕ → ℝ)),
      P₀ ≠ P₁ ∧
      (∀ x : ℝ, (P₀ : Measure ℝ) ≠ Measure.dirac x) ∧
      (∀ x : ℝ, (P₁ : Measure ℝ) ≠ Measure.dirac x) ∧
      ρ = (2⁻¹ : ℝ≥0∞) • (Measure.infinitePi fun _ : ℕ ↦ (P₀ : Measure ℝ)) +
        (2⁻¹ : ℝ≥0∞) • (Measure.infinitePi fun _ : ℕ ↦ (P₁ : Measure ℝ)) ∧
      ρ ∈ exchangeableProbabilityMeasures ℝ ∧
      ρ ∉ extremePoints ℝ≥0∞ (exchangeableProbabilityMeasures ℝ) ∧
      charFun (ρ.map (fun x : ℕ → ℝ ↦
          WithLp.toLp 2 (prefixProj ℝ 2 x)))
        (WithLp.toLp 2 (fun _ : Fin 2 ↦ Real.pi)) ≠
        ∏ i : Fin 2, charFun (ρ.map (fun x : ℕ → ℝ ↦ x 0))
          ((WithLp.toLp 2 (fun _ : Fin 2 ↦ Real.pi)) i) := by
  have h3_ne_0 : (3 : ℝ≥0∞) ≠ 0 := by norm_num
  have h3_ne_top : (3 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have hw₀ : (2 : ℝ≥0∞) / 3 + 1 / 3 = 1 := by
    rw [← ENNReal.add_div]
    norm_num [ENNReal.div_self h3_ne_0 h3_ne_top]
  have hw₁ : (1 : ℝ≥0∞) / 3 + 2 / 3 = 1 := by
    rw [← ENNReal.add_div]
    norm_num [ENNReal.div_self h3_ne_0 h3_ne_top]
  let δ₀ : ProbabilityMeasure ℝ := ⟨Measure.dirac 0, inferInstance⟩
  let δ₁ : ProbabilityMeasure ℝ := ⟨Measure.dirac 1, inferInstance⟩
  let P₀ : ProbabilityMeasure ℝ := ProbabilityMeasure.convexComb hw₀ δ₀ δ₁
  let P₁ : ProbabilityMeasure ℝ := ProbabilityMeasure.convexComb hw₁ δ₀ δ₁
  let ρ₀ : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ (P₀ : Measure ℝ)
  let ρ₁ : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ (P₁ : Measure ℝ)
  let ρ : Measure (ℕ → ℝ) := (2⁻¹ : ℝ≥0∞) • ρ₀ + (2⁻¹ : ℝ≥0∞) • ρ₁
  have hP₀_coe : (P₀ : Measure ℝ) = (2 / 3 : ℝ≥0∞) • Measure.dirac 0 +
      (1 / 3 : ℝ≥0∞) • Measure.dirac 1 :=
    ProbabilityMeasure.toMeasure_convexComb hw₀ δ₀ δ₁
  have hP₁_coe : (P₁ : Measure ℝ) = (1 / 3 : ℝ≥0∞) • Measure.dirac 0 +
      (2 / 3 : ℝ≥0∞) • Measure.dirac 1 :=
    ProbabilityMeasure.toMeasure_convexComb hw₁ δ₀ δ₁
  have hP₀_zero : (P₀ : Measure ℝ) {0} = 2 / 3 := by
    rw [hP₀_coe, add_apply, smul_apply, smul_apply,
      smul_eq_mul, smul_eq_mul, Measure.dirac_apply_of_mem (Set.mem_singleton 0),
      Measure.dirac_apply' _ (measurableSet_singleton 0),
      Set.indicator_of_notMem (by norm_num : (1 : ℝ) ∉ ({0} : Set ℝ))]
    simp
  have hP₁_zero : (P₁ : Measure ℝ) {0} = 1 / 3 := by
    rw [hP₁_coe, add_apply, smul_apply, smul_apply,
      smul_eq_mul, smul_eq_mul, Measure.dirac_apply_of_mem (Set.mem_singleton 0),
      Measure.dirac_apply' _ (measurableSet_singleton 0),
      Set.indicator_of_notMem (by norm_num : (1 : ℝ) ∉ ({0} : Set ℝ))]
    simp
  have h23_ne_13 : (2 / 3 : ℝ≥0∞) ≠ 1 / 3 := by
    intro h
    have hr := congrArg ENNReal.toReal h
    norm_num [ENNReal.toReal_div] at hr
  have h23_ne_0 : (2 / 3 : ℝ≥0∞) ≠ 0 := by norm_num
  have h23_ne_1 : (2 / 3 : ℝ≥0∞) ≠ 1 := by
    intro h
    have hr := congrArg ENNReal.toReal h
    norm_num [ENNReal.toReal_div] at hr
  have h13_ne_0 : (1 / 3 : ℝ≥0∞) ≠ 0 := by norm_num
  have h13_ne_1 : (1 / 3 : ℝ≥0∞) ≠ 1 := by
    intro h
    have hr := congrArg ENNReal.toReal h
    norm_num [ENNReal.toReal_div] at hr
  have hP_ne : P₀ ≠ P₁ := by
    intro h
    have h0 := congrArg (fun Q : ProbabilityMeasure ℝ ↦ (Q : Measure ℝ) {0}) h
    rw [hP₀_zero, hP₁_zero] at h0
    exact h23_ne_13 h0
  have hP₀_nd : ∀ x : ℝ, (P₀ : Measure ℝ) ≠ Measure.dirac x := by
    intro x h
    have h0 := congrArg (fun μ : Measure ℝ ↦ μ {0}) h
    rw [hP₀_zero] at h0
    rcases Measure.dirac_apply_eq_zero_or_one (a := x) (s := {0}) with hd | hd
    · exact h23_ne_0 (h0.trans hd)
    · exact h23_ne_1 (h0.trans hd)
  have hP₁_nd : ∀ x : ℝ, (P₁ : Measure ℝ) ≠ Measure.dirac x := by
    intro x h
    have h0 := congrArg (fun μ : Measure ℝ ↦ μ {0}) h
    rw [hP₁_zero] at h0
    rcases Measure.dirac_apply_eq_zero_or_one (a := x) (s := {0}) with hd | hd
    · exact h13_ne_0 (h0.trans hd)
    · exact h13_ne_1 (h0.trans hd)
  have hρ_ne : ρ₀ ≠ ρ₁ := by
    intro h
    have h0 := congrArg (fun μ : Measure (ℕ → ℝ) ↦ μ.map (fun x ↦ x 0) {0}) h
    dsimp only [ρ₀, ρ₁] at h0
    rw [Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ (P₀ : Measure ℝ)) 0,
      Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ (P₁ : Measure ℝ)) 0,
      hP₀_zero, hP₁_zero] at h0
    exact h23_ne_13 h0
  have hρ₀_mem : ρ₀ ∈ exchangeableProbabilityMeasures ℝ :=
    mem_exchangeableProbabilityMeasures_infinitePi_const P₀
  have hρ₁_mem : ρ₁ ∈ exchangeableProbabilityMeasures ℝ :=
    mem_exchangeableProbabilityMeasures_infinitePi_const P₁
  have hρ_mem : ρ ∈ exchangeableProbabilityMeasures ℝ :=
    exchangeableProbabilityMeasures_convexMix hρ₀_mem hρ₁_mem ENNReal.inv_two_add_inv_two
  have hhalf_pos : (0 : ℝ≥0∞) < 2⁻¹ := by norm_num
  have hρ_not_ext : ρ ∉ extremePoints ℝ≥0∞ (exchangeableProbabilityMeasures ℝ) :=
    not_mem_extremePoints_exchangeable_convexMix_of_ne hρ₀_mem hρ₁_mem hρ_ne
      hhalf_pos hhalf_pos ENNReal.inv_two_add_inv_two
  have hhalf_top : (2⁻¹ : ℝ≥0∞) ≠ ⊤ := by norm_num
  have h23_top : (2 / 3 : ℝ≥0∞) ≠ ⊤ := ENNReal.div_ne_top (by norm_num) h3_ne_0
  have h13_top : (1 / 3 : ℝ≥0∞) ≠ ⊤ := ENNReal.div_ne_top (by norm_num) h3_ne_0
  have hcf_d0 : charFun (Measure.dirac (0 : ℝ)) Real.pi = 1 := by
    rw [charFun_dirac]
    simp [Complex.exp_zero]
  have hcf_d1 : charFun (Measure.dirac (1 : ℝ)) Real.pi = -1 := by
    rw [charFun_dirac]
    simp
  have hcf_P₀ : charFun (P₀ : Measure ℝ) Real.pi = (1 / 3 : ℂ) := by
    rw [hP₀_coe, charFun_smul_add_smul_real h23_top h13_top, hcf_d0, hcf_d1]
    simp only [Complex.real_smul, ENNReal.toReal_div, ENNReal.toReal_ofNat, ENNReal.toReal_one]
    push_cast
    ring
  have hcf_P₁ : charFun (P₁ : Measure ℝ) Real.pi = (-1 / 3 : ℂ) := by
    rw [hP₁_coe, charFun_smul_add_smul_real h13_top h23_top, hcf_d0, hcf_d1]
    simp only [Complex.real_smul, ENNReal.toReal_div, ENNReal.toReal_ofNat, ENNReal.toReal_one]
    push_cast
    ring
  let t : PiLp 2 (fun _ : Fin 2 ↦ ℝ) := WithLp.toLp 2 (fun _ : Fin 2 ↦ Real.pi)
  have ht_apply : ∀ i : Fin 2, t i = Real.pi := fun _ ↦ rfl
  have hmeas0 : Measurable (fun x : ℕ → ℝ ↦ x 0) := measurable_pi_apply 0
  have hmap_0 :
      ρ.map (fun x : ℕ → ℝ ↦ x 0) =
        (2⁻¹ : ℝ≥0∞) • (P₀ : Measure ℝ) + (2⁻¹ : ℝ≥0∞) • (P₁ : Measure ℝ) := by
    dsimp only [ρ]
    rw [Measure.map_add _ _ hmeas0, Measure.map_smul _ hmeas0.aemeasurable,
      Measure.map_smul _ hmeas0.aemeasurable]
    dsimp only [ρ₀, ρ₁]
    rw [Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ (P₀ : Measure ℝ)) 0,
      Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ (P₁ : Measure ℝ)) 0]
  have hcf_rhs :
      (∏ i : Fin 2, charFun (ρ.map (fun x : ℕ → ℝ ↦ x 0)) (t i)) = 0 := by
    rw [Fin.prod_univ_two]
    simp only [ht_apply]
    rw [hmap_0, charFun_smul_add_smul_real hhalf_top hhalf_top, hcf_P₀, hcf_P₁]
    simp only [Complex.real_smul]
    ring
  have hmeas_2 : Measurable (fun x : ℕ → ℝ ↦ WithLp.toLp 2 (prefixProj ℝ 2 x)) :=
    (WithLp.measurable_toLp 2 (Fin 2 → ℝ)).comp (measurable_prefixProj 2)
  have hmap_ρ₀ :
      charFun (ρ₀.map (fun x : ℕ → ℝ ↦ WithLp.toLp 2 (prefixProj ℝ 2 x))) t =
        (1 / 9 : ℂ) := by
    have h_ext : ρ₀ ∈ extremePoints ℝ≥0∞ (exchangeableProbabilityMeasures ℝ) :=
      infinitePi_mem_extremePoints_exchangeable P₀
    rw [exchangeable_extreme_charFun_prefixProj_eq_prod h_ext 2 t, Fin.prod_univ_two]
    simp only [ht_apply]
    dsimp only [ρ₀]
    rw [Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ (P₀ : Measure ℝ)) 0, hcf_P₀]
    norm_num
  have hmap_ρ₁ :
      charFun (ρ₁.map (fun x : ℕ → ℝ ↦ WithLp.toLp 2 (prefixProj ℝ 2 x))) t =
        (1 / 9 : ℂ) := by
    have h_ext : ρ₁ ∈ extremePoints ℝ≥0∞ (exchangeableProbabilityMeasures ℝ) :=
      infinitePi_mem_extremePoints_exchangeable P₁
    rw [exchangeable_extreme_charFun_prefixProj_eq_prod h_ext 2 t, Fin.prod_univ_two]
    simp only [ht_apply]
    dsimp only [ρ₁]
    rw [Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ (P₁ : Measure ℝ)) 0, hcf_P₁]
    norm_num
  have hcf_lhs :
      charFun (ρ.map (fun x : ℕ → ℝ ↦ WithLp.toLp 2 (prefixProj ℝ 2 x))) t =
        (1 / 9 : ℂ) := by
    dsimp only [ρ]
    rw [Measure.map_add _ _ hmeas_2, Measure.map_smul _ hmeas_2.aemeasurable,
      Measure.map_smul _ hmeas_2.aemeasurable,
      charFun_smul_add_smul_piLp hhalf_top hhalf_top, hmap_ρ₀, hmap_ρ₁]
    simp only [Complex.real_smul, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
    push_cast
    ring
  refine ⟨P₀, P₁, ρ, hP_ne, hP₀_nd, hP₁_nd, rfl, hρ_mem, hρ_not_ext, ?_⟩
  change charFun (ρ.map (fun x : ℕ → ℝ ↦ WithLp.toLp 2 (prefixProj ℝ 2 x))) t ≠
      ∏ i : Fin 2, charFun (ρ.map (fun x : ℕ → ℝ ↦ x 0)) (t i)
  rw [hcf_lhs, hcf_rhs]
  norm_num

end Witness

end PaperLib.Probability.CharacteristicFunction
